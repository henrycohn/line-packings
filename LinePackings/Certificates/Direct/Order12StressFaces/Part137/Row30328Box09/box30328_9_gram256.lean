module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box09.Bounds

/-! # Gram checks for row 30328 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_9_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram255_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75))).map Grid.toRows)
private def box30328_9_gram256_run0 : Option (Grid 12) := box30328_9_gram256_run0Rows.map Grid.ofRows
private theorem box30328_9_gram256_run0_eq : (box30328_9_gram255_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75)) = box30328_9_gram256_run0 := by decide +kernel

private theorem box30328_9_gram256_run : box30328_9_gram255_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75) = box30328_9_gram256_run0 :=
  box30328_9_gram256_run0_eq

private def box30328_9_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram256_run0 0 0 0 5 (135438415910916) false).map Grid.toRows)
private def box30328_9_gram256_left : Option (Grid 12) := box30328_9_gram256_leftRows.map Grid.ofRows
private theorem box30328_9_gram256_left_eq : splitChild? row30328Orientation.signs box30328_9_gram256_run0 0 0 0 5 (135438415910916) false = box30328_9_gram256_left := by decide +kernel

private def box30328_9_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram256_run0 0 0 0 5 (135438415910916) true).map Grid.toRows)
private def box30328_9_gram256_right : Option (Grid 12) := box30328_9_gram256_rightRows.map Grid.ofRows
private theorem box30328_9_gram256_right_eq : splitChild? row30328Orientation.signs box30328_9_gram256_run0 0 0 0 5 (135438415910916) true = box30328_9_gram256_right := by decide +kernel

private def box30328_9_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram256_left.bind (run row30328Orientation.signs 1 0xb052))).map Grid.toRows)
private def box30328_9_gram257_run0 : Option (Grid 12) := box30328_9_gram257_run0Rows.map Grid.ofRows
private theorem box30328_9_gram257_run0_eq : (box30328_9_gram256_left.bind (run row30328Orientation.signs 1 0xb052)) = box30328_9_gram257_run0 := by decide +kernel

private theorem box30328_9_gram257_run : box30328_9_gram256_left.bind (run row30328Orientation.signs 1 0xb052) = box30328_9_gram257_run0 :=
  box30328_9_gram257_run0_eq

private def box30328_9_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram257_run0 0 0 0 7 (135438415910916) false).map Grid.toRows)
private def box30328_9_gram257_left : Option (Grid 12) := box30328_9_gram257_leftRows.map Grid.ofRows
private theorem box30328_9_gram257_left_eq : splitChild? row30328Orientation.signs box30328_9_gram257_run0 0 0 0 7 (135438415910916) false = box30328_9_gram257_left := by decide +kernel

private def box30328_9_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram257_run0 0 0 0 7 (135438415910916) true).map Grid.toRows)
private def box30328_9_gram257_right : Option (Grid 12) := box30328_9_gram257_rightRows.map Grid.ofRows
private theorem box30328_9_gram257_right_eq : splitChild? row30328Orientation.signs box30328_9_gram257_run0 0 0 0 7 (135438415910916) true = box30328_9_gram257_right := by decide +kernel

private def box30328_9_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram257_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_9_gram258_run0 : Option (Grid 12) := box30328_9_gram258_run0Rows.map Grid.ofRows
private theorem box30328_9_gram258_run0_eq : (box30328_9_gram257_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_9_gram258_run0 := by decide +kernel

private theorem box30328_9_gram258_run : box30328_9_gram257_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_9_gram258_run0 :=
  box30328_9_gram258_run0_eq

private def box30328_9_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram258_run0 0 0 5 7 (-183278791363246) false).map Grid.toRows)
private def box30328_9_gram258_left : Option (Grid 12) := box30328_9_gram258_leftRows.map Grid.ofRows
private theorem box30328_9_gram258_left_eq : splitChild? row30328Orientation.signs box30328_9_gram258_run0 0 0 5 7 (-183278791363246) false = box30328_9_gram258_left := by decide +kernel

private def box30328_9_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram258_run0 0 0 5 7 (-183278791363246) true).map Grid.toRows)
private def box30328_9_gram258_right : Option (Grid 12) := box30328_9_gram258_rightRows.map Grid.ofRows
private theorem box30328_9_gram258_right_eq : splitChild? row30328Orientation.signs box30328_9_gram258_run0 0 0 5 7 (-183278791363246) true = box30328_9_gram258_right := by decide +kernel

private def box30328_9_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram258_left.bind (run row30328Orientation.signs 32 0x762060737063605263b88653657265b0865063b853b772b565a2a6b0b37063708650b250b07365a2b0526052a6b0b3a0b2a0b0736572a072b0526052a051b3a072b5a1b5b2a5b0a5ba756572a372a07232707250))).map Grid.toRows)
private def box30328_9_gram259_run0 : Option (Grid 12) := box30328_9_gram259_run0Rows.map Grid.ofRows
private theorem box30328_9_gram259_run0_eq : (box30328_9_gram258_left.bind (run row30328Orientation.signs 32 0x762060737063605263b88653657265b0865063b853b772b565a2a6b0b37063708650b250b07365a2b0526052a6b0b3a0b2a0b0736572a072b0526052a051b3a072b5a1b5b2a5b0a5ba756572a372a07232707250)) = box30328_9_gram259_run0 := by decide +kernel

private def box30328_9_gram259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram259_run0.bind (run row30328Orientation.signs 10 0x762060737063605263b88653657265b0865063b8))).map Grid.toRows)
private def box30328_9_gram259_run32 : Option (Grid 12) := box30328_9_gram259_run32Rows.map Grid.ofRows
private theorem box30328_9_gram259_run32_eq : (box30328_9_gram259_run0.bind (run row30328Orientation.signs 10 0x762060737063605263b88653657265b0865063b8)) = box30328_9_gram259_run32 := by decide +kernel

private theorem box30328_9_gram259_run : box30328_9_gram258_left.bind (run row30328Orientation.signs 42 0x762060737063605263b88653657265b0865063b853b772b565a2a6b0b37063708650b250b07365a2b0526052a6b0b3a0b2a0b0736572a072b0526052a051b3a072b5a1b5b2a5b0a5ba756572a372a07232707250) = box30328_9_gram259_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x762060737063605263b88653657265b0865063b853b772b565a2a6b0b37063708650b250b07365a2b0526052a6b0b3a0b2a0b0736572a072b0526052a051b3a072b5a1b5b2a5b0a5ba756572a372a07232707250 box30328_9_gram259_run0_eq (box30328_9_gram259_run32_eq)

def box30328_9_gram259 : Tree 12 := .close 42 0x762060737063605263b88653657265b0865063b853b772b565a2a6b0b37063708650b250b07365a2b0526052a6b0b3a0b2a0b0736572a072b0526052a051b3a072b5a1b5b2a5b0a5ba756572a372a07232707250
private theorem box30328_9_gram259_checked : box30328_9_gram259.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram258_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram259_run (by decide +kernel)

private def box30328_9_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram258_right.bind (run row30328Orientation.signs 12 0xb073b3a0b073b3a2a372a072b052327072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_9_gram260_run0 : Option (Grid 12) := box30328_9_gram260_run0Rows.map Grid.ofRows
private theorem box30328_9_gram260_run0_eq : (box30328_9_gram258_right.bind (run row30328Orientation.signs 12 0xb073b3a0b073b3a2a372a072b052327072b5a1b5b2a5ba75)) = box30328_9_gram260_run0 := by decide +kernel

private theorem box30328_9_gram260_run : box30328_9_gram258_right.bind (run row30328Orientation.signs 12 0xb073b3a0b073b3a2a372a072b052327072b5a1b5b2a5ba75) = box30328_9_gram260_run0 :=
  box30328_9_gram260_run0_eq

private def box30328_9_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram260_run0 0 0 0 5 (123738974783873) false).map Grid.toRows)
private def box30328_9_gram260_left : Option (Grid 12) := box30328_9_gram260_leftRows.map Grid.ofRows
private theorem box30328_9_gram260_left_eq : splitChild? row30328Orientation.signs box30328_9_gram260_run0 0 0 0 5 (123738974783873) false = box30328_9_gram260_left := by decide +kernel

private def box30328_9_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram260_run0 0 0 0 5 (123738974783873) true).map Grid.toRows)
private def box30328_9_gram260_right : Option (Grid 12) := box30328_9_gram260_rightRows.map Grid.ofRows
private theorem box30328_9_gram260_right_eq : splitChild? row30328Orientation.signs box30328_9_gram260_run0 0 0 0 5 (123738974783873) true = box30328_9_gram260_right := by decide +kernel

private def box30328_9_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram260_left.bind (run row30328Orientation.signs 32 0x20b5b265b0656583637286b065b086505320321072b5b073805365b265726072b370b2503150531053b731b772b571a5b073a1b0b3a0b250b073a372a072a051a1b0b3a0327072b5a0b5b073b052b3a0b210b073a372b052b3a072a071203120b210a0b5a372b052a051327072502150))).map Grid.toRows)
private def box30328_9_gram261_run0 : Option (Grid 12) := box30328_9_gram261_run0Rows.map Grid.ofRows
private theorem box30328_9_gram261_run0_eq : (box30328_9_gram260_left.bind (run row30328Orientation.signs 32 0x20b5b265b0656583637286b065b086505320321072b5b073805365b265726072b370b2503150531053b731b772b571a5b073a1b0b3a0b250b073a372a072a051a1b0b3a0327072b5a0b5b073b052b3a0b210b073a372b052b3a072a071203120b210a0b5a372b052a051327072502150)) = box30328_9_gram261_run0 := by decide +kernel

private def box30328_9_gram261_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram261_run0.bind (run row30328Orientation.signs 24 0x20b5b265b0656583637286b065b086505320321072b5b073805365b265726072b370b2503150531053b731b772b571a5))).map Grid.toRows)
private def box30328_9_gram261_run32 : Option (Grid 12) := box30328_9_gram261_run32Rows.map Grid.ofRows
private theorem box30328_9_gram261_run32_eq : (box30328_9_gram261_run0.bind (run row30328Orientation.signs 24 0x20b5b265b0656583637286b065b086505320321072b5b073805365b265726072b370b2503150531053b731b772b571a5)) = box30328_9_gram261_run32 := by decide +kernel

private theorem box30328_9_gram261_run : box30328_9_gram260_left.bind (run row30328Orientation.signs 56 0x20b5b265b0656583637286b065b086505320321072b5b073805365b265726072b370b2503150531053b731b772b571a5b073a1b0b3a0b250b073a372a072a051a1b0b3a0327072b5a0b5b073b052b3a0b210b073a372b052b3a072a071203120b210a0b5a372b052a051327072502150) = box30328_9_gram261_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x20b5b265b0656583637286b065b086505320321072b5b073805365b265726072b370b2503150531053b731b772b571a5b073a1b0b3a0b250b073a372a072a051a1b0b3a0327072b5a0b5b073b052b3a0b210b073a372b052b3a072a071203120b210a0b5a372b052a051327072502150 box30328_9_gram261_run0_eq (box30328_9_gram261_run32_eq)

def box30328_9_gram261 : Tree 12 := .close 56 0x20b5b265b0656583637286b065b086505320321072b5b073805365b265726072b370b2503150531053b731b772b571a5b073a1b0b3a0b250b073a372a072a051a1b0b3a0327072b5a0b5b073b052b3a0b210b073a372b052b3a072a071203120b210a0b5a372b052a051327072502150
private theorem box30328_9_gram261_checked : box30328_9_gram261.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram260_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram261_run (by decide +kernel)

private def box30328_9_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram260_right.bind (run row30328Orientation.signs 32 0x60b880b68673807387626052865082b665838673807387538253637260525310321063b8865031508230531072b580738753657231726052b2505310321053b772b5b07365723172b3a072a032a0b250a0b571a5b073a372b052a051a1b0b3a072a032a0b210a0b5b073a372b052a051a1b0b3a0b2a032a03120a0b5b0a5a372b052327072502150))).map Grid.toRows)
private def box30328_9_gram262_run0 : Option (Grid 12) := box30328_9_gram262_run0Rows.map Grid.ofRows
private theorem box30328_9_gram262_run0_eq : (box30328_9_gram260_right.bind (run row30328Orientation.signs 32 0x60b880b68673807387626052865082b665838673807387538253637260525310321063b8865031508230531072b580738753657231726052b2505310321053b772b5b07365723172b3a072a032a0b250a0b571a5b073a372b052a051a1b0b3a072a032a0b210a0b5b073a372b052a051a1b0b3a0b2a032a03120a0b5b0a5a372b052327072502150)) = box30328_9_gram262_run0 := by decide +kernel

private def box30328_9_gram262_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram262_run0.bind (run row30328Orientation.signs 32 0x60b880b68673807387626052865082b665838673807387538253637260525310321063b8865031508230531072b580738753657231726052b2505310321053b772b5b07365723172))).map Grid.toRows)
private def box30328_9_gram262_run32 : Option (Grid 12) := box30328_9_gram262_run32Rows.map Grid.ofRows
private theorem box30328_9_gram262_run32_eq : (box30328_9_gram262_run0.bind (run row30328Orientation.signs 32 0x60b880b68673807387626052865082b665838673807387538253637260525310321063b8865031508230531072b580738753657231726052b2505310321053b772b5b07365723172)) = box30328_9_gram262_run32 := by decide +kernel

private def box30328_9_gram262_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram262_run32.bind (run row30328Orientation.signs 4 0x60b880b686738073))).map Grid.toRows)
private def box30328_9_gram262_run64 : Option (Grid 12) := box30328_9_gram262_run64Rows.map Grid.ofRows
private theorem box30328_9_gram262_run64_eq : (box30328_9_gram262_run32.bind (run row30328Orientation.signs 4 0x60b880b686738073)) = box30328_9_gram262_run64 := by decide +kernel

private theorem box30328_9_gram262_run : box30328_9_gram260_right.bind (run row30328Orientation.signs 68 0x60b880b68673807387626052865082b665838673807387538253637260525310321063b8865031508230531072b580738753657231726052b2505310321053b772b5b07365723172b3a072a032a0b250a0b571a5b073a372b052a051a1b0b3a072a032a0b210a0b5b073a372b052a051a1b0b3a0b2a032a03120a0b5b0a5a372b052327072502150) = box30328_9_gram262_run64 :=
  run_from_eq row30328Orientation.signs 32 36 0x60b880b68673807387626052865082b665838673807387538253637260525310321063b8865031508230531072b580738753657231726052b2505310321053b772b5b07365723172b3a072a032a0b250a0b571a5b073a372b052a051a1b0b3a072a032a0b210a0b5b073a372b052a051a1b0b3a0b2a032a03120a0b5b0a5a372b052327072502150 box30328_9_gram262_run0_eq (run_from_eq row30328Orientation.signs 32 4 0x60b880b68673807387626052865082b665838673807387538253637260525310321063b8865031508230531072b580738753657231726052b2505310321053b772b5b07365723172 box30328_9_gram262_run32_eq (box30328_9_gram262_run64_eq))

def box30328_9_gram262 : Tree 12 := .close 68 0x60b880b68673807387626052865082b665838673807387538253637260525310321063b8865031508230531072b580738753657231726052b2505310321053b772b5b07365723172b3a072a032a0b250a0b571a5b073a372b052a051a1b0b3a072a032a0b210a0b5b073a372b052a051a1b0b3a0b2a032a03120a0b5b0a5a372b052327072502150
private theorem box30328_9_gram262_checked : box30328_9_gram262.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram260_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram262_run (by decide +kernel)

def box30328_9_gram260 : Tree 12 := .split 12 0xb073b3a0b073b3a2a372a072b052327072b5a1b5b2a5ba75 0 5 (123738974783873) box30328_9_gram261 box30328_9_gram262
private theorem box30328_9_gram260_checked : box30328_9_gram260.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram258_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram260_run box30328_9_gram260_left_eq box30328_9_gram260_right_eq box30328_9_gram261_checked box30328_9_gram262_checked

def box30328_9_gram258 : Tree 12 := .split 2 0x63723270 5 7 (-183278791363246) box30328_9_gram259 box30328_9_gram260
private theorem box30328_9_gram258_checked : box30328_9_gram258.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram257_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram258_run box30328_9_gram258_left_eq box30328_9_gram258_right_eq box30328_9_gram259_checked box30328_9_gram260_checked

private def box30328_9_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram257_right.bind (run row30328Orientation.signs 32 0x652060b86587b08780b6b0738073607387637063756287b086b0b3a08670637087307630652063b880b6b0736073b052b3a0b2a0865063b880b6b073a3726372b0526052b3a0b2a032a08650b2a7b0a5a07380736572a372a0726072327072507230))).map Grid.toRows)
private def box30328_9_gram263_run0 : Option (Grid 12) := box30328_9_gram263_run0Rows.map Grid.ofRows
private theorem box30328_9_gram263_run0_eq : (box30328_9_gram257_right.bind (run row30328Orientation.signs 32 0x652060b86587b08780b6b0738073607387637063756287b086b0b3a08670637087307630652063b880b6b0736073b052b3a0b2a0865063b880b6b073a3726372b0526052b3a0b2a032a08650b2a7b0a5a07380736572a372a0726072327072507230)) = box30328_9_gram263_run0 := by decide +kernel

private def box30328_9_gram263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram263_run0.bind (run row30328Orientation.signs 17 0x652060b86587b08780b6b0738073607387637063756287b086b0b3a0867063708730))).map Grid.toRows)
private def box30328_9_gram263_run32 : Option (Grid 12) := box30328_9_gram263_run32Rows.map Grid.ofRows
private theorem box30328_9_gram263_run32_eq : (box30328_9_gram263_run0.bind (run row30328Orientation.signs 17 0x652060b86587b08780b6b0738073607387637063756287b086b0b3a0867063708730)) = box30328_9_gram263_run32 := by decide +kernel

private theorem box30328_9_gram263_run : box30328_9_gram257_right.bind (run row30328Orientation.signs 49 0x652060b86587b08780b6b0738073607387637063756287b086b0b3a08670637087307630652063b880b6b0736073b052b3a0b2a0865063b880b6b073a3726372b0526052b3a0b2a032a08650b2a7b0a5a07380736572a372a0726072327072507230) = box30328_9_gram263_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x652060b86587b08780b6b0738073607387637063756287b086b0b3a08670637087307630652063b880b6b0736073b052b3a0b2a0865063b880b6b073a3726372b0526052b3a0b2a032a08650b2a7b0a5a07380736572a372a0726072327072507230 box30328_9_gram263_run0_eq (box30328_9_gram263_run32_eq)

def box30328_9_gram263 : Tree 12 := .close 49 0x652060b86587b08780b6b0738073607387637063756287b086b0b3a08670637087307630652063b880b6b0736073b052b3a0b2a0865063b880b6b073a3726372b0526052b3a0b2a032a08650b2a7b0a5a07380736572a372a0726072327072507230
private theorem box30328_9_gram263_checked : box30328_9_gram263.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram257_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram263_run (by decide +kernel)

def box30328_9_gram257 : Tree 12 := .split 1 0xb052 0 7 (135438415910916) box30328_9_gram258 box30328_9_gram263
private theorem box30328_9_gram257_checked : box30328_9_gram257.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram256_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram257_run box30328_9_gram257_left_eq box30328_9_gram257_right_eq box30328_9_gram258_checked box30328_9_gram263_checked

private def box30328_9_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram256_right.bind (run row30328Orientation.signs 1 0x3270))).map Grid.toRows)
private def box30328_9_gram264_run0 : Option (Grid 12) := box30328_9_gram264_run0Rows.map Grid.ofRows
private theorem box30328_9_gram264_run0_eq : (box30328_9_gram256_right.bind (run row30328Orientation.signs 1 0x3270)) = box30328_9_gram264_run0 := by decide +kernel

private theorem box30328_9_gram264_run : box30328_9_gram256_right.bind (run row30328Orientation.signs 1 0x3270) = box30328_9_gram264_run0 :=
  box30328_9_gram264_run0_eq

private def box30328_9_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram264_run0 0 0 0 7 (135438415910916) false).map Grid.toRows)
private def box30328_9_gram264_left : Option (Grid 12) := box30328_9_gram264_leftRows.map Grid.ofRows
private theorem box30328_9_gram264_left_eq : splitChild? row30328Orientation.signs box30328_9_gram264_run0 0 0 0 7 (135438415910916) false = box30328_9_gram264_left := by decide +kernel

private def box30328_9_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram264_run0 0 0 0 7 (135438415910916) true).map Grid.toRows)
private def box30328_9_gram264_right : Option (Grid 12) := box30328_9_gram264_rightRows.map Grid.ofRows
private theorem box30328_9_gram264_right_eq : splitChild? row30328Orientation.signs box30328_9_gram264_run0 0 0 0 7 (135438415910916) true = box30328_9_gram264_right := by decide +kernel

private def box30328_9_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram264_left.bind (run row30328Orientation.signs 6 0xa37232a0a0b5a372b0527250))).map Grid.toRows)
private def box30328_9_gram265_run0 : Option (Grid 12) := box30328_9_gram265_run0Rows.map Grid.ofRows
private theorem box30328_9_gram265_run0_eq : (box30328_9_gram264_left.bind (run row30328Orientation.signs 6 0xa37232a0a0b5a372b0527250)) = box30328_9_gram265_run0 := by decide +kernel

private theorem box30328_9_gram265_run : box30328_9_gram264_left.bind (run row30328Orientation.signs 6 0xa37232a0a0b5a372b0527250) = box30328_9_gram265_run0 :=
  box30328_9_gram265_run0_eq

private def box30328_9_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram265_run0 0 0 5 7 (-183278791363246) false).map Grid.toRows)
private def box30328_9_gram265_left : Option (Grid 12) := box30328_9_gram265_leftRows.map Grid.ofRows
private theorem box30328_9_gram265_left_eq : splitChild? row30328Orientation.signs box30328_9_gram265_run0 0 0 5 7 (-183278791363246) false = box30328_9_gram265_left := by decide +kernel

private def box30328_9_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram265_run0 0 0 5 7 (-183278791363246) true).map Grid.toRows)
private def box30328_9_gram265_right : Option (Grid 12) := box30328_9_gram265_rightRows.map Grid.ofRows
private theorem box30328_9_gram265_right_eq : splitChild? row30328Orientation.signs box30328_9_gram265_run0 0 0 5 7 (-183278791363246) true = box30328_9_gram265_right := by decide +kernel

private def box30328_9_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram265_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_9_gram266_run0 : Option (Grid 12) := box30328_9_gram266_run0Rows.map Grid.ofRows
private theorem box30328_9_gram266_run0_eq : (box30328_9_gram265_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_9_gram266_run0 := by decide +kernel

private theorem box30328_9_gram266_run : box30328_9_gram265_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_9_gram266_run0 :=
  box30328_9_gram266_run0_eq

def box30328_9_gram266 : Tree 12 := .close 1 0x7150
private theorem box30328_9_gram266_checked : box30328_9_gram266.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram265_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram266_run (by decide +kernel)

private def box30328_9_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram265_right.bind (run row30328Orientation.signs 32 0x6052a1b032a0a0b571a5807387536572a372b052b2a032a053b772b5b073a372b3a0b2a032a072b5a0b5b073a372b052a051a1b0b3a0b2a032a072b5a0b5a372b052b2a032a0a0b5b0a5ba75))).map Grid.toRows)
private def box30328_9_gram267_run0 : Option (Grid 12) := box30328_9_gram267_run0Rows.map Grid.ofRows
private theorem box30328_9_gram267_run0_eq : (box30328_9_gram265_right.bind (run row30328Orientation.signs 32 0x6052a1b032a0a0b571a5807387536572a372b052b2a032a053b772b5b073a372b3a0b2a032a072b5a0b5b073a372b052a051a1b0b3a0b2a032a072b5a0b5a372b052b2a032a0a0b5b0a5ba75)) = box30328_9_gram267_run0 := by decide +kernel

private def box30328_9_gram267_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram267_run0.bind (run row30328Orientation.signs 6 0x6052a1b032a0a0b571a58073))).map Grid.toRows)
private def box30328_9_gram267_run32 : Option (Grid 12) := box30328_9_gram267_run32Rows.map Grid.ofRows
private theorem box30328_9_gram267_run32_eq : (box30328_9_gram267_run0.bind (run row30328Orientation.signs 6 0x6052a1b032a0a0b571a58073)) = box30328_9_gram267_run32 := by decide +kernel

private theorem box30328_9_gram267_run : box30328_9_gram265_right.bind (run row30328Orientation.signs 38 0x6052a1b032a0a0b571a5807387536572a372b052b2a032a053b772b5b073a372b3a0b2a032a072b5a0b5b073a372b052a051a1b0b3a0b2a032a072b5a0b5a372b052b2a032a0a0b5b0a5ba75) = box30328_9_gram267_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x6052a1b032a0a0b571a5807387536572a372b052b2a032a053b772b5b073a372b3a0b2a032a072b5a0b5b073a372b052a051a1b0b3a0b2a032a072b5a0b5a372b052b2a032a0a0b5b0a5ba75 box30328_9_gram267_run0_eq (box30328_9_gram267_run32_eq)

private def box30328_9_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram267_run32 0 0 0 5 (147137857037959) false).map Grid.toRows)
private def box30328_9_gram267_left : Option (Grid 12) := box30328_9_gram267_leftRows.map Grid.ofRows
private theorem box30328_9_gram267_left_eq : splitChild? row30328Orientation.signs box30328_9_gram267_run32 0 0 0 5 (147137857037959) false = box30328_9_gram267_left := by decide +kernel

private def box30328_9_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram267_run32 0 0 0 5 (147137857037959) true).map Grid.toRows)
private def box30328_9_gram267_right : Option (Grid 12) := box30328_9_gram267_rightRows.map Grid.ofRows
private theorem box30328_9_gram267_right_eq : splitChild? row30328Orientation.signs box30328_9_gram267_run32 0 0 0 5 (147137857037959) true = box30328_9_gram267_right := by decide +kernel

private def box30328_9_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram267_left.bind (run row30328Orientation.signs 32 0x763063b886526052865082b665838650531063b88073875382533172605232a086505310807387536572a3726372317265a032a08230531053b772b5a3723172a6b0b3a0b2a032a03120a0b5b052a0512150))).map Grid.toRows)
private def box30328_9_gram268_run0 : Option (Grid 12) := box30328_9_gram268_run0Rows.map Grid.ofRows
private theorem box30328_9_gram268_run0_eq : (box30328_9_gram267_left.bind (run row30328Orientation.signs 32 0x763063b886526052865082b665838650531063b88073875382533172605232a086505310807387536572a3726372317265a032a08230531053b772b5a3723172a6b0b3a0b2a032a03120a0b5b052a0512150)) = box30328_9_gram268_run0 := by decide +kernel

private def box30328_9_gram268_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram268_run0.bind (run row30328Orientation.signs 9 0x763063b886526052865082b6658386505310))).map Grid.toRows)
private def box30328_9_gram268_run32 : Option (Grid 12) := box30328_9_gram268_run32Rows.map Grid.ofRows
private theorem box30328_9_gram268_run32_eq : (box30328_9_gram268_run0.bind (run row30328Orientation.signs 9 0x763063b886526052865082b6658386505310)) = box30328_9_gram268_run32 := by decide +kernel

private theorem box30328_9_gram268_run : box30328_9_gram267_left.bind (run row30328Orientation.signs 41 0x763063b886526052865082b665838650531063b88073875382533172605232a086505310807387536572a3726372317265a032a08230531053b772b5a3723172a6b0b3a0b2a032a03120a0b5b052a0512150) = box30328_9_gram268_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x763063b886526052865082b665838650531063b88073875382533172605232a086505310807387536572a3726372317265a032a08230531053b772b5a3723172a6b0b3a0b2a032a03120a0b5b052a0512150 box30328_9_gram268_run0_eq (box30328_9_gram268_run32_eq)

def box30328_9_gram268 : Tree 12 := .close 41 0x763063b886526052865082b665838650531063b88073875382533172605232a086505310807387536572a3726372317265a032a08230531053b772b5a3723172a6b0b3a0b2a032a03120a0b5b052a0512150
private theorem box30328_9_gram268_checked : box30328_9_gram268.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram267_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram268_run (by decide +kernel)

private def box30328_9_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram267_right.bind (run row30328Orientation.signs 20 0x80738762805282b6825332a086506520a0b580738753a2536572a3726052a0515370725082306520))).map Grid.toRows)
private def box30328_9_gram269_run0 : Option (Grid 12) := box30328_9_gram269_run0Rows.map Grid.ofRows
private theorem box30328_9_gram269_run0_eq : (box30328_9_gram267_right.bind (run row30328Orientation.signs 20 0x80738762805282b6825332a086506520a0b580738753a2536572a3726052a0515370725082306520)) = box30328_9_gram269_run0 := by decide +kernel

private theorem box30328_9_gram269_run : box30328_9_gram267_right.bind (run row30328Orientation.signs 20 0x80738762805282b6825332a086506520a0b580738753a2536572a3726052a0515370725082306520) = box30328_9_gram269_run0 :=
  box30328_9_gram269_run0_eq

def box30328_9_gram269 : Tree 12 := .close 20 0x80738762805282b6825332a086506520a0b580738753a2536572a3726052a0515370725082306520
private theorem box30328_9_gram269_checked : box30328_9_gram269.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram267_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram269_run (by decide +kernel)

def box30328_9_gram267 : Tree 12 := .split 38 0x6052a1b032a0a0b571a5807387536572a372b052b2a032a053b772b5b073a372b3a0b2a032a072b5a0b5b073a372b052a051a1b0b3a0b2a032a072b5a0b5a372b052b2a032a0a0b5b0a5ba75 0 5 (147137857037959) box30328_9_gram268 box30328_9_gram269
private theorem box30328_9_gram267_checked : box30328_9_gram267.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram265_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram267_run box30328_9_gram267_left_eq box30328_9_gram267_right_eq box30328_9_gram268_checked box30328_9_gram269_checked

def box30328_9_gram265 : Tree 12 := .split 6 0xa37232a0a0b5a372b0527250 5 7 (-183278791363246) box30328_9_gram266 box30328_9_gram267
private theorem box30328_9_gram265_checked : box30328_9_gram265.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram264_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram265_run box30328_9_gram265_left_eq box30328_9_gram265_right_eq box30328_9_gram266_checked box30328_9_gram267_checked

private def box30328_9_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram264_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_9_gram270_run0 : Option (Grid 12) := box30328_9_gram270_run0Rows.map Grid.ofRows
private theorem box30328_9_gram270_run0_eq : (box30328_9_gram264_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_9_gram270_run0 := by decide +kernel

private theorem box30328_9_gram270_run : box30328_9_gram264_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_9_gram270_run0 :=
  box30328_9_gram270_run0_eq

def box30328_9_gram270 : Tree 12 := .close 1 0x7150
private theorem box30328_9_gram270_checked : box30328_9_gram270.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram264_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram270_run (by decide +kernel)

def box30328_9_gram264 : Tree 12 := .split 1 0x3270 0 7 (135438415910916) box30328_9_gram265 box30328_9_gram270
private theorem box30328_9_gram264_checked : box30328_9_gram264.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram256_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram264_run box30328_9_gram264_left_eq box30328_9_gram264_right_eq box30328_9_gram265_checked box30328_9_gram270_checked

def box30328_9_gram256 : Tree 12 := .split 3 0xb2a572a5ba75 0 5 (135438415910916) box30328_9_gram257 box30328_9_gram264
theorem box30328_9_gram256_checked : box30328_9_gram256.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram255_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram256_run box30328_9_gram256_left_eq box30328_9_gram256_right_eq box30328_9_gram257_checked box30328_9_gram264_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
