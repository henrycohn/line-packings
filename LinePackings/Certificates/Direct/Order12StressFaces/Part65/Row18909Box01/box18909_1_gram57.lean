module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box01.Bounds

/-! # Gram checks for row 18909 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_1_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram19_right.bind (run row18909Orientation.signs 5 0x91749062925393519531))).map Grid.toRows)
private def box18909_1_gram57_run0 : Option (Grid 12) := box18909_1_gram57_run0Rows.map Grid.ofRows
private theorem box18909_1_gram57_run0_eq : (box18909_1_gram19_right.bind (run row18909Orientation.signs 5 0x91749062925393519531)) = box18909_1_gram57_run0 := by decide +kernel

private theorem box18909_1_gram57_run : box18909_1_gram19_right.bind (run row18909Orientation.signs 5 0x91749062925393519531) = box18909_1_gram57_run0 :=
  box18909_1_gram57_run0_eq

private def box18909_1_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram57_run0 0 0 5 9 (9705798665131) false).map Grid.toRows)
private def box18909_1_gram57_left : Option (Grid 12) := box18909_1_gram57_leftRows.map Grid.ofRows
private theorem box18909_1_gram57_left_eq : splitChild? row18909Orientation.signs box18909_1_gram57_run0 0 0 5 9 (9705798665131) false = box18909_1_gram57_left := by decide +kernel

private def box18909_1_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram57_run0 0 0 5 9 (9705798665131) true).map Grid.toRows)
private def box18909_1_gram57_right : Option (Grid 12) := box18909_1_gram57_rightRows.map Grid.ofRows
private theorem box18909_1_gram57_right_eq : splitChild? row18909Orientation.signs box18909_1_gram57_run0 0 0 5 9 (9705798665131) true = box18909_1_gram57_right := by decide +kernel

private def box18909_1_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram57_left.bind (run row18909Orientation.signs 31 0x9153536263913210937565946194649391532153639275915491539163902130321043959375925391532153609275915491539190319253915353919351))).map Grid.toRows)
private def box18909_1_gram58_run0 : Option (Grid 12) := box18909_1_gram58_run0Rows.map Grid.ofRows
private theorem box18909_1_gram58_run0_eq : (box18909_1_gram57_left.bind (run row18909Orientation.signs 31 0x9153536263913210937565946194649391532153639275915491539163902130321043959375925391532153609275915491539190319253915353919351)) = box18909_1_gram58_run0 := by decide +kernel

private theorem box18909_1_gram58_run : box18909_1_gram57_left.bind (run row18909Orientation.signs 31 0x9153536263913210937565946194649391532153639275915491539163902130321043959375925391532153609275915491539190319253915353919351) = box18909_1_gram58_run0 :=
  box18909_1_gram58_run0_eq

def box18909_1_gram58 : Tree 12 := .close 31 0x9153536263913210937565946194649391532153639275915491539163902130321043959375925391532153609275915491539190319253915353919351
private theorem box18909_1_gram58_checked : box18909_1_gram58.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram57_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram58_run (by decide +kernel)

private theorem box18909_1_gram59_run : box18909_1_gram57_right.bind (run row18909Orientation.signs 0 0x0) = box18909_1_gram57_right :=
  run_from_zero row18909Orientation.signs 0 box18909_1_gram57_right

private def box18909_1_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram57_right 0 0 3 9 (-47651889816640) false).map Grid.toRows)
private def box18909_1_gram59_left : Option (Grid 12) := box18909_1_gram59_leftRows.map Grid.ofRows
private theorem box18909_1_gram59_left_eq : splitChild? row18909Orientation.signs box18909_1_gram57_right 0 0 3 9 (-47651889816640) false = box18909_1_gram59_left := by decide +kernel

private def box18909_1_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram57_right 0 0 3 9 (-47651889816640) true).map Grid.toRows)
private def box18909_1_gram59_right : Option (Grid 12) := box18909_1_gram59_rightRows.map Grid.ofRows
private theorem box18909_1_gram59_right_eq : splitChild? row18909Orientation.signs box18909_1_gram57_right 0 0 3 9 (-47651889816640) true = box18909_1_gram59_right := by decide +kernel

private def box18909_1_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram59_left.bind (run row18909Orientation.signs 4 0x9253503153919153))).map Grid.toRows)
private def box18909_1_gram60_run0 : Option (Grid 12) := box18909_1_gram60_run0Rows.map Grid.ofRows
private theorem box18909_1_gram60_run0_eq : (box18909_1_gram59_left.bind (run row18909Orientation.signs 4 0x9253503153919153)) = box18909_1_gram60_run0 := by decide +kernel

private theorem box18909_1_gram60_run : box18909_1_gram59_left.bind (run row18909Orientation.signs 4 0x9253503153919153) = box18909_1_gram60_run0 :=
  box18909_1_gram60_run0_eq

private def box18909_1_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram60_run0 0 0 1 9 (102015008620618) false).map Grid.toRows)
private def box18909_1_gram60_left : Option (Grid 12) := box18909_1_gram60_leftRows.map Grid.ofRows
private theorem box18909_1_gram60_left_eq : splitChild? row18909Orientation.signs box18909_1_gram60_run0 0 0 1 9 (102015008620618) false = box18909_1_gram60_left := by decide +kernel

private def box18909_1_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram60_run0 0 0 1 9 (102015008620618) true).map Grid.toRows)
private def box18909_1_gram60_right : Option (Grid 12) := box18909_1_gram60_rightRows.map Grid.ofRows
private theorem box18909_1_gram60_right_eq : splitChild? row18909Orientation.signs box18909_1_gram60_run0 0 0 1 9 (102015008620618) true = box18909_1_gram60_right := by decide +kernel

private def box18909_1_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram60_left.bind (run row18909Orientation.signs 19 0x6152653265916391321061946493619321536392435163909253609254915391439190519031))).map Grid.toRows)
private def box18909_1_gram61_run0 : Option (Grid 12) := box18909_1_gram61_run0Rows.map Grid.ofRows
private theorem box18909_1_gram61_run0_eq : (box18909_1_gram60_left.bind (run row18909Orientation.signs 19 0x6152653265916391321061946493619321536392435163909253609254915391439190519031)) = box18909_1_gram61_run0 := by decide +kernel

private theorem box18909_1_gram61_run : box18909_1_gram60_left.bind (run row18909Orientation.signs 19 0x6152653265916391321061946493619321536392435163909253609254915391439190519031) = box18909_1_gram61_run0 :=
  box18909_1_gram61_run0_eq

def box18909_1_gram61 : Tree 12 := .close 19 0x6152653265916391321061946493619321536392435163909253609254915391439190519031
private theorem box18909_1_gram61_checked : box18909_1_gram61.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram60_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram61_run (by decide +kernel)

private def box18909_1_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram60_right.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_1_gram62_run0 : Option (Grid 12) := box18909_1_gram62_run0Rows.map Grid.ofRows
private theorem box18909_1_gram62_run0_eq : (box18909_1_gram60_right.bind (run row18909Orientation.signs 1 0x9531)) = box18909_1_gram62_run0 := by decide +kernel

private theorem box18909_1_gram62_run : box18909_1_gram60_right.bind (run row18909Orientation.signs 1 0x9531) = box18909_1_gram62_run0 :=
  box18909_1_gram62_run0_eq

def box18909_1_gram62 : Tree 12 := .close 1 0x9531
private theorem box18909_1_gram62_checked : box18909_1_gram62.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram60_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram62_run (by decide +kernel)

def box18909_1_gram60 : Tree 12 := .split 4 0x9253503153919153 1 9 (102015008620618) box18909_1_gram61 box18909_1_gram62
private theorem box18909_1_gram60_checked : box18909_1_gram60.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram59_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram60_run box18909_1_gram60_left_eq box18909_1_gram60_right_eq box18909_1_gram61_checked box18909_1_gram62_checked

private def box18909_1_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram59_right.bind (run row18909Orientation.signs 5 0x91747495759392535491))).map Grid.toRows)
private def box18909_1_gram63_run0 : Option (Grid 12) := box18909_1_gram63_run0Rows.map Grid.ofRows
private theorem box18909_1_gram63_run0_eq : (box18909_1_gram59_right.bind (run row18909Orientation.signs 5 0x91747495759392535491)) = box18909_1_gram63_run0 := by decide +kernel

private theorem box18909_1_gram63_run : box18909_1_gram59_right.bind (run row18909Orientation.signs 5 0x91747495759392535491) = box18909_1_gram63_run0 :=
  box18909_1_gram63_run0_eq

private def box18909_1_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram63_run0 0 0 1 9 (108057887323277) false).map Grid.toRows)
private def box18909_1_gram63_left : Option (Grid 12) := box18909_1_gram63_leftRows.map Grid.ofRows
private theorem box18909_1_gram63_left_eq : splitChild? row18909Orientation.signs box18909_1_gram63_run0 0 0 1 9 (108057887323277) false = box18909_1_gram63_left := by decide +kernel

private def box18909_1_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram63_run0 0 0 1 9 (108057887323277) true).map Grid.toRows)
private def box18909_1_gram63_right : Option (Grid 12) := box18909_1_gram63_rightRows.map Grid.ofRows
private theorem box18909_1_gram63_right_eq : splitChild? row18909Orientation.signs box18909_1_gram63_run0 0 0 1 9 (108057887323277) true = box18909_1_gram63_right := by decide +kernel

private def box18909_1_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram63_left.bind (run row18909Orientation.signs 32 0x423143212130321042962196619464936193926363526591639132106194659361932153639263916471423121303210619476936493619392532153639263916390213032107495439561949253215360927591549153919031))).map Grid.toRows)
private def box18909_1_gram64_run0 : Option (Grid 12) := box18909_1_gram64_run0Rows.map Grid.ofRows
private theorem box18909_1_gram64_run0_eq : (box18909_1_gram63_left.bind (run row18909Orientation.signs 32 0x423143212130321042962196619464936193926363526591639132106194659361932153639263916471423121303210619476936493619392532153639263916390213032107495439561949253215360927591549153919031)) = box18909_1_gram64_run0 := by decide +kernel

private def box18909_1_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram64_run0.bind (run row18909Orientation.signs 13 0x4231432121303210429621966194649361939263635265916391))).map Grid.toRows)
private def box18909_1_gram64_run32 : Option (Grid 12) := box18909_1_gram64_run32Rows.map Grid.ofRows
private theorem box18909_1_gram64_run32_eq : (box18909_1_gram64_run0.bind (run row18909Orientation.signs 13 0x4231432121303210429621966194649361939263635265916391)) = box18909_1_gram64_run32 := by decide +kernel

private theorem box18909_1_gram64_run : box18909_1_gram63_left.bind (run row18909Orientation.signs 45 0x423143212130321042962196619464936193926363526591639132106194659361932153639263916471423121303210619476936493619392532153639263916390213032107495439561949253215360927591549153919031) = box18909_1_gram64_run32 :=
  run_from_eq row18909Orientation.signs 32 13 0x423143212130321042962196619464936193926363526591639132106194659361932153639263916471423121303210619476936493619392532153639263916390213032107495439561949253215360927591549153919031 box18909_1_gram64_run0_eq (box18909_1_gram64_run32_eq)

def box18909_1_gram64 : Tree 12 := .close 45 0x423143212130321042962196619464936193926363526591639132106194659361932153639263916471423121303210619476936493619392532153639263916390213032107495439561949253215360927591549153919031
private theorem box18909_1_gram64_checked : box18909_1_gram64.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram63_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram64_run (by decide +kernel)

private def box18909_1_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram63_right.bind (run row18909Orientation.signs 25 0x4321213032104296219661949174649361939253425363926390321074954395905492532153759154915391935195319031))).map Grid.toRows)
private def box18909_1_gram65_run0 : Option (Grid 12) := box18909_1_gram65_run0Rows.map Grid.ofRows
private theorem box18909_1_gram65_run0_eq : (box18909_1_gram63_right.bind (run row18909Orientation.signs 25 0x4321213032104296219661949174649361939253425363926390321074954395905492532153759154915391935195319031)) = box18909_1_gram65_run0 := by decide +kernel

private theorem box18909_1_gram65_run : box18909_1_gram63_right.bind (run row18909Orientation.signs 25 0x4321213032104296219661949174649361939253425363926390321074954395905492532153759154915391935195319031) = box18909_1_gram65_run0 :=
  box18909_1_gram65_run0_eq

def box18909_1_gram65 : Tree 12 := .close 25 0x4321213032104296219661949174649361939253425363926390321074954395905492532153759154915391935195319031
private theorem box18909_1_gram65_checked : box18909_1_gram65.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram63_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram65_run (by decide +kernel)

def box18909_1_gram63 : Tree 12 := .split 5 0x91747495759392535491 1 9 (108057887323277) box18909_1_gram64 box18909_1_gram65
private theorem box18909_1_gram63_checked : box18909_1_gram63.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram59_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram63_run box18909_1_gram63_left_eq box18909_1_gram63_right_eq box18909_1_gram64_checked box18909_1_gram65_checked

def box18909_1_gram59 : Tree 12 := .split 0 0x0 3 9 (-47651889816640) box18909_1_gram60 box18909_1_gram63
private theorem box18909_1_gram59_checked : box18909_1_gram59.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram57_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram59_run box18909_1_gram59_left_eq box18909_1_gram59_right_eq box18909_1_gram60_checked box18909_1_gram63_checked

def box18909_1_gram57 : Tree 12 := .split 5 0x91749062925393519531 5 9 (9705798665131) box18909_1_gram58 box18909_1_gram59
theorem box18909_1_gram57_checked : box18909_1_gram57.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram19_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram57_run box18909_1_gram57_left_eq box18909_1_gram57_right_eq box18909_1_gram58_checked box18909_1_gram59_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
