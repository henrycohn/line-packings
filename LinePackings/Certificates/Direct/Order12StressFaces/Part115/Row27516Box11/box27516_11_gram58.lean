module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box11.Bounds

/-! # Gram checks for row 27516 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27516_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram20_right.bind (run row27516Orientation.signs 1 0x96b1))).map Grid.toRows)
private def box27516_11_gram58_run0 : Option (Grid 12) := box27516_11_gram58_run0Rows.map Grid.ofRows
private theorem box27516_11_gram58_run0_eq : (box27516_11_gram20_right.bind (run row27516Orientation.signs 1 0x96b1)) = box27516_11_gram58_run0 := by decide +kernel

private theorem box27516_11_gram58_run : box27516_11_gram20_right.bind (run row27516Orientation.signs 1 0x96b1) = box27516_11_gram58_run0 :=
  box27516_11_gram58_run0_eq

private def box27516_11_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_11_gram58_run0 0 0 5 9 (-65084246517412) false).map Grid.toRows)
private def box27516_11_gram58_left : Option (Grid 12) := box27516_11_gram58_leftRows.map Grid.ofRows
private theorem box27516_11_gram58_left_eq : splitChild? row27516Orientation.signs box27516_11_gram58_run0 0 0 5 9 (-65084246517412) false = box27516_11_gram58_left := by decide +kernel

private def box27516_11_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_11_gram58_run0 0 0 5 9 (-65084246517412) true).map Grid.toRows)
private def box27516_11_gram58_right : Option (Grid 12) := box27516_11_gram58_rightRows.map Grid.ofRows
private theorem box27516_11_gram58_right_eq : splitChild? row27516Orientation.signs box27516_11_gram58_run0 0 0 5 9 (-65084246517412) true = box27516_11_gram58_right := by decide +kernel

private def box27516_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram58_left.bind (run row27516Orientation.signs 1 0xb195))).map Grid.toRows)
private def box27516_11_gram59_run0 : Option (Grid 12) := box27516_11_gram59_run0Rows.map Grid.ofRows
private theorem box27516_11_gram59_run0_eq : (box27516_11_gram58_left.bind (run row27516Orientation.signs 1 0xb195)) = box27516_11_gram59_run0 := by decide +kernel

private theorem box27516_11_gram59_run : box27516_11_gram58_left.bind (run row27516Orientation.signs 1 0xb195) = box27516_11_gram59_run0 :=
  box27516_11_gram59_run0_eq

private def box27516_11_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_11_gram59_run0 0 0 1 9 (152436050389862) false).map Grid.toRows)
private def box27516_11_gram59_left : Option (Grid 12) := box27516_11_gram59_leftRows.map Grid.ofRows
private theorem box27516_11_gram59_left_eq : splitChild? row27516Orientation.signs box27516_11_gram59_run0 0 0 1 9 (152436050389862) false = box27516_11_gram59_left := by decide +kernel

private def box27516_11_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_11_gram59_run0 0 0 1 9 (152436050389862) true).map Grid.toRows)
private def box27516_11_gram59_right : Option (Grid 12) := box27516_11_gram59_rightRows.map Grid.ofRows
private theorem box27516_11_gram59_right_eq : splitChild? row27516Orientation.signs box27516_11_gram59_run0 0 0 1 9 (152436050389862) true = box27516_11_gram59_right := by decide +kernel

private def box27516_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram59_left.bind (run row27516Orientation.signs 32 0xb3525361b261526165216321213061203210326565b352b36591b2615261326196316031632121606310321065b360212160631063916021216061206310609465b1403160212160612060944381403152108193439150919031))).map Grid.toRows)
private def box27516_11_gram60_run0 : Option (Grid 12) := box27516_11_gram60_run0Rows.map Grid.ofRows
private theorem box27516_11_gram60_run0_eq : (box27516_11_gram59_left.bind (run row27516Orientation.signs 32 0xb3525361b261526165216321213061203210326565b352b36591b2615261326196316031632121606310321065b360212160631063916021216061206310609465b1403160212160612060944381403152108193439150919031)) = box27516_11_gram60_run0 := by decide +kernel

private def box27516_11_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram60_run0.bind (run row27516Orientation.signs 13 0xb3525361b261526165216321213061203210326565b352b36591))).map Grid.toRows)
private def box27516_11_gram60_run32 : Option (Grid 12) := box27516_11_gram60_run32Rows.map Grid.ofRows
private theorem box27516_11_gram60_run32_eq : (box27516_11_gram60_run0.bind (run row27516Orientation.signs 13 0xb3525361b261526165216321213061203210326565b352b36591)) = box27516_11_gram60_run32 := by decide +kernel

private theorem box27516_11_gram60_run : box27516_11_gram59_left.bind (run row27516Orientation.signs 45 0xb3525361b261526165216321213061203210326565b352b36591b2615261326196316031632121606310321065b360212160631063916021216061206310609465b1403160212160612060944381403152108193439150919031) = box27516_11_gram60_run32 :=
  run_from_eq row27516Orientation.signs 32 13 0xb3525361b261526165216321213061203210326565b352b36591b2615261326196316031632121606310321065b360212160631063916021216061206310609465b1403160212160612060944381403152108193439150919031 box27516_11_gram60_run0_eq (box27516_11_gram60_run32_eq)

def box27516_11_gram60 : Tree 12 := .close 45 0xb3525361b261526165216321213061203210326565b352b36591b2615261326196316031632121606310321065b360212160631063916021216061206310609465b1403160212160612060944381403152108193439150919031
private theorem box27516_11_gram60_checked : box27516_11_gram60.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram59_left = true :=
  Tree.checkToFrom_close_eq box27516_11_gram60_run (by decide +kernel)

private def box27516_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram59_right.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_11_gram61_run0 : Option (Grid 12) := box27516_11_gram61_run0Rows.map Grid.ofRows
private theorem box27516_11_gram61_run0_eq : (box27516_11_gram59_right.bind (run row27516Orientation.signs 1 0x9051)) = box27516_11_gram61_run0 := by decide +kernel

private theorem box27516_11_gram61_run : box27516_11_gram59_right.bind (run row27516Orientation.signs 1 0x9051) = box27516_11_gram61_run0 :=
  box27516_11_gram61_run0_eq

def box27516_11_gram61 : Tree 12 := .close 1 0x9051
private theorem box27516_11_gram61_checked : box27516_11_gram61.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram59_right = true :=
  Tree.checkToFrom_close_eq box27516_11_gram61_run (by decide +kernel)

def box27516_11_gram59 : Tree 12 := .split 1 0xb195 1 9 (152436050389862) box27516_11_gram60 box27516_11_gram61
private theorem box27516_11_gram59_checked : box27516_11_gram59.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram58_left = true :=
  Tree.checkToFrom_split_eq box27516_11_gram59_run box27516_11_gram59_left_eq box27516_11_gram59_right_eq box27516_11_gram60_checked box27516_11_gram61_checked

private theorem box27516_11_gram62_run : box27516_11_gram58_right.bind (run row27516Orientation.signs 0 0x0) = box27516_11_gram58_right :=
  run_from_zero row27516Orientation.signs 0 box27516_11_gram58_right

private def box27516_11_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_11_gram58_right 0 0 1 9 (167041603046975) false).map Grid.toRows)
private def box27516_11_gram62_left : Option (Grid 12) := box27516_11_gram62_leftRows.map Grid.ofRows
private theorem box27516_11_gram62_left_eq : splitChild? row27516Orientation.signs box27516_11_gram58_right 0 0 1 9 (167041603046975) false = box27516_11_gram62_left := by decide +kernel

private def box27516_11_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_11_gram58_right 0 0 1 9 (167041603046975) true).map Grid.toRows)
private def box27516_11_gram62_right : Option (Grid 12) := box27516_11_gram62_rightRows.map Grid.ofRows
private theorem box27516_11_gram62_right_eq : splitChild? row27516Orientation.signs box27516_11_gram58_right 0 0 1 9 (167041603046975) true = box27516_11_gram62_right := by decide +kernel

private def box27516_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram62_left.bind (run row27516Orientation.signs 8 0x70627640609440314381819343919031))).map Grid.toRows)
private def box27516_11_gram63_run0 : Option (Grid 12) := box27516_11_gram63_run0Rows.map Grid.ofRows
private theorem box27516_11_gram63_run0_eq : (box27516_11_gram62_left.bind (run row27516Orientation.signs 8 0x70627640609440314381819343919031)) = box27516_11_gram63_run0 := by decide +kernel

private theorem box27516_11_gram63_run : box27516_11_gram62_left.bind (run row27516Orientation.signs 8 0x70627640609440314381819343919031) = box27516_11_gram63_run0 :=
  box27516_11_gram63_run0_eq

private def box27516_11_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_11_gram63_run0 0 0 5 9 (-45290108461255) false).map Grid.toRows)
private def box27516_11_gram63_left : Option (Grid 12) := box27516_11_gram63_leftRows.map Grid.ofRows
private theorem box27516_11_gram63_left_eq : splitChild? row27516Orientation.signs box27516_11_gram63_run0 0 0 5 9 (-45290108461255) false = box27516_11_gram63_left := by decide +kernel

private def box27516_11_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_11_gram63_run0 0 0 5 9 (-45290108461255) true).map Grid.toRows)
private def box27516_11_gram63_right : Option (Grid 12) := box27516_11_gram63_rightRows.map Grid.ofRows
private theorem box27516_11_gram63_right_eq : splitChild? row27516Orientation.signs box27516_11_gram63_run0 0 0 5 9 (-45290108461255) true = box27516_11_gram63_right := by decide +kernel

private def box27516_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram63_left.bind (run row27516Orientation.signs 2 0x32102160))).map Grid.toRows)
private def box27516_11_gram64_run0 : Option (Grid 12) := box27516_11_gram64_run0Rows.map Grid.ofRows
private theorem box27516_11_gram64_run0_eq : (box27516_11_gram63_left.bind (run row27516Orientation.signs 2 0x32102160)) = box27516_11_gram64_run0 := by decide +kernel

private theorem box27516_11_gram64_run : box27516_11_gram63_left.bind (run row27516Orientation.signs 2 0x32102160) = box27516_11_gram64_run0 :=
  box27516_11_gram64_run0_eq

private def box27516_11_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_11_gram64_run0 0 0 1 9 (148257866239367) false).map Grid.toRows)
private def box27516_11_gram64_left : Option (Grid 12) := box27516_11_gram64_leftRows.map Grid.ofRows
private theorem box27516_11_gram64_left_eq : splitChild? row27516Orientation.signs box27516_11_gram64_run0 0 0 1 9 (148257866239367) false = box27516_11_gram64_left := by decide +kernel

private def box27516_11_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_11_gram64_run0 0 0 1 9 (148257866239367) true).map Grid.toRows)
private def box27516_11_gram64_right : Option (Grid 12) := box27516_11_gram64_rightRows.map Grid.ofRows
private theorem box27516_11_gram64_right_eq : splitChild? row27516Orientation.signs box27516_11_gram64_run0 0 0 1 9 (148257866239367) true = box27516_11_gram64_right := by decide +kernel

private def box27516_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram64_left.bind (run row27516Orientation.signs 18 0x612060316321216063103210602121606120639460944031602121606120609443919031))).map Grid.toRows)
private def box27516_11_gram65_run0 : Option (Grid 12) := box27516_11_gram65_run0Rows.map Grid.ofRows
private theorem box27516_11_gram65_run0_eq : (box27516_11_gram64_left.bind (run row27516Orientation.signs 18 0x612060316321216063103210602121606120639460944031602121606120609443919031)) = box27516_11_gram65_run0 := by decide +kernel

private theorem box27516_11_gram65_run : box27516_11_gram64_left.bind (run row27516Orientation.signs 18 0x612060316321216063103210602121606120639460944031602121606120609443919031) = box27516_11_gram65_run0 :=
  box27516_11_gram65_run0_eq

def box27516_11_gram65 : Tree 12 := .close 18 0x612060316321216063103210602121606120639460944031602121606120609443919031
private theorem box27516_11_gram65_checked : box27516_11_gram65.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram64_left = true :=
  Tree.checkToFrom_close_eq box27516_11_gram65_run (by decide +kernel)

private def box27516_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram64_right.bind (run row27516Orientation.signs 26 0x6031632160212180823061203210609463b182b132b14081b26180312180827087408230b1956394619484938193804343919031))).map Grid.toRows)
private def box27516_11_gram66_run0 : Option (Grid 12) := box27516_11_gram66_run0Rows.map Grid.ofRows
private theorem box27516_11_gram66_run0_eq : (box27516_11_gram64_right.bind (run row27516Orientation.signs 26 0x6031632160212180823061203210609463b182b132b14081b26180312180827087408230b1956394619484938193804343919031)) = box27516_11_gram66_run0 := by decide +kernel

private theorem box27516_11_gram66_run : box27516_11_gram64_right.bind (run row27516Orientation.signs 26 0x6031632160212180823061203210609463b182b132b14081b26180312180827087408230b1956394619484938193804343919031) = box27516_11_gram66_run0 :=
  box27516_11_gram66_run0_eq

def box27516_11_gram66 : Tree 12 := .close 26 0x6031632160212180823061203210609463b182b132b14081b26180312180827087408230b1956394619484938193804343919031
private theorem box27516_11_gram66_checked : box27516_11_gram66.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram64_right = true :=
  Tree.checkToFrom_close_eq box27516_11_gram66_run (by decide +kernel)

def box27516_11_gram64 : Tree 12 := .split 2 0x32102160 1 9 (148257866239367) box27516_11_gram65 box27516_11_gram66
private theorem box27516_11_gram64_checked : box27516_11_gram64.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram63_left = true :=
  Tree.checkToFrom_split_eq box27516_11_gram64_run box27516_11_gram64_left_eq box27516_11_gram64_right_eq box27516_11_gram65_checked box27516_11_gram66_checked

private def box27516_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram63_right.bind (run row27516Orientation.signs 4 0x3210216085b98593))).map Grid.toRows)
private def box27516_11_gram67_run0 : Option (Grid 12) := box27516_11_gram67_run0Rows.map Grid.ofRows
private theorem box27516_11_gram67_run0_eq : (box27516_11_gram63_right.bind (run row27516Orientation.signs 4 0x3210216085b98593)) = box27516_11_gram67_run0 := by decide +kernel

private theorem box27516_11_gram67_run : box27516_11_gram63_right.bind (run row27516Orientation.signs 4 0x3210216085b98593) = box27516_11_gram67_run0 :=
  box27516_11_gram67_run0_eq

private def box27516_11_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_11_gram67_run0 0 0 1 9 (148257866239367) false).map Grid.toRows)
private def box27516_11_gram67_left : Option (Grid 12) := box27516_11_gram67_leftRows.map Grid.ofRows
private theorem box27516_11_gram67_left_eq : splitChild? row27516Orientation.signs box27516_11_gram67_run0 0 0 1 9 (148257866239367) false = box27516_11_gram67_left := by decide +kernel

private def box27516_11_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_11_gram67_run0 0 0 1 9 (148257866239367) true).map Grid.toRows)
private def box27516_11_gram67_right : Option (Grid 12) := box27516_11_gram67_rightRows.map Grid.ofRows
private theorem box27516_11_gram67_right_eq : splitChild? row27516Orientation.signs box27516_11_gram67_run0 0 0 1 9 (148257866239367) true = box27516_11_gram67_right := by decide +kernel

private def box27516_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram67_left.bind (run row27516Orientation.signs 22 0x539885a787a587907590974075a8706287909740764060947062809187418031403176406094819343919031))).map Grid.toRows)
private def box27516_11_gram68_run0 : Option (Grid 12) := box27516_11_gram68_run0Rows.map Grid.ofRows
private theorem box27516_11_gram68_run0_eq : (box27516_11_gram67_left.bind (run row27516Orientation.signs 22 0x539885a787a587907590974075a8706287909740764060947062809187418031403176406094819343919031)) = box27516_11_gram68_run0 := by decide +kernel

private theorem box27516_11_gram68_run : box27516_11_gram67_left.bind (run row27516Orientation.signs 22 0x539885a787a587907590974075a8706287909740764060947062809187418031403176406094819343919031) = box27516_11_gram68_run0 :=
  box27516_11_gram68_run0_eq

def box27516_11_gram68 : Tree 12 := .close 22 0x539885a787a587907590974075a8706287909740764060947062809187418031403176406094819343919031
private theorem box27516_11_gram68_checked : box27516_11_gram68.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram67_left = true :=
  Tree.checkToFrom_close_eq box27516_11_gram68_run (by decide +kernel)

private def box27516_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram67_right.bind (run row27516Orientation.signs 21 0x60416021218082306120609482b14081b26180312180827087408230b195619484938193804343919031))).map Grid.toRows)
private def box27516_11_gram69_run0 : Option (Grid 12) := box27516_11_gram69_run0Rows.map Grid.ofRows
private theorem box27516_11_gram69_run0_eq : (box27516_11_gram67_right.bind (run row27516Orientation.signs 21 0x60416021218082306120609482b14081b26180312180827087408230b195619484938193804343919031)) = box27516_11_gram69_run0 := by decide +kernel

private theorem box27516_11_gram69_run : box27516_11_gram67_right.bind (run row27516Orientation.signs 21 0x60416021218082306120609482b14081b26180312180827087408230b195619484938193804343919031) = box27516_11_gram69_run0 :=
  box27516_11_gram69_run0_eq

def box27516_11_gram69 : Tree 12 := .close 21 0x60416021218082306120609482b14081b26180312180827087408230b195619484938193804343919031
private theorem box27516_11_gram69_checked : box27516_11_gram69.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram67_right = true :=
  Tree.checkToFrom_close_eq box27516_11_gram69_run (by decide +kernel)

def box27516_11_gram67 : Tree 12 := .split 4 0x3210216085b98593 1 9 (148257866239367) box27516_11_gram68 box27516_11_gram69
private theorem box27516_11_gram67_checked : box27516_11_gram67.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram63_right = true :=
  Tree.checkToFrom_split_eq box27516_11_gram67_run box27516_11_gram67_left_eq box27516_11_gram67_right_eq box27516_11_gram68_checked box27516_11_gram69_checked

def box27516_11_gram63 : Tree 12 := .split 8 0x70627640609440314381819343919031 5 9 (-45290108461255) box27516_11_gram64 box27516_11_gram67
private theorem box27516_11_gram63_checked : box27516_11_gram63.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram62_left = true :=
  Tree.checkToFrom_split_eq box27516_11_gram63_run box27516_11_gram63_left_eq box27516_11_gram63_right_eq box27516_11_gram64_checked box27516_11_gram67_checked

private def box27516_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram62_right.bind (run row27516Orientation.signs 27 0x312021b632b1b26121606120b210b195609440819531b0318031849021605310b195b095609481938093804396b14391509195319031))).map Grid.toRows)
private def box27516_11_gram70_run0 : Option (Grid 12) := box27516_11_gram70_run0Rows.map Grid.ofRows
private theorem box27516_11_gram70_run0_eq : (box27516_11_gram62_right.bind (run row27516Orientation.signs 27 0x312021b632b1b26121606120b210b195609440819531b0318031849021605310b195b095609481938093804396b14391509195319031)) = box27516_11_gram70_run0 := by decide +kernel

private theorem box27516_11_gram70_run : box27516_11_gram62_right.bind (run row27516Orientation.signs 27 0x312021b632b1b26121606120b210b195609440819531b0318031849021605310b195b095609481938093804396b14391509195319031) = box27516_11_gram70_run0 :=
  box27516_11_gram70_run0_eq

def box27516_11_gram70 : Tree 12 := .close 27 0x312021b632b1b26121606120b210b195609440819531b0318031849021605310b195b095609481938093804396b14391509195319031
private theorem box27516_11_gram70_checked : box27516_11_gram70.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram62_right = true :=
  Tree.checkToFrom_close_eq box27516_11_gram70_run (by decide +kernel)

def box27516_11_gram62 : Tree 12 := .split 0 0x0 1 9 (167041603046975) box27516_11_gram63 box27516_11_gram70
private theorem box27516_11_gram62_checked : box27516_11_gram62.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram58_right = true :=
  Tree.checkToFrom_split_eq box27516_11_gram62_run box27516_11_gram62_left_eq box27516_11_gram62_right_eq box27516_11_gram63_checked box27516_11_gram70_checked

def box27516_11_gram58 : Tree 12 := .split 1 0x96b1 5 9 (-65084246517412) box27516_11_gram59 box27516_11_gram62
theorem box27516_11_gram58_checked : box27516_11_gram58.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram20_right = true :=
  Tree.checkToFrom_split_eq box27516_11_gram58_run box27516_11_gram58_left_eq box27516_11_gram58_right_eq box27516_11_gram59_checked box27516_11_gram62_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
