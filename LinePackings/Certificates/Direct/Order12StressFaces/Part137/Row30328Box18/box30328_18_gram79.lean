module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.Bounds

/-! # Gram checks for row 30328 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_18_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram59_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75))).map Grid.toRows)
private def box30328_18_gram79_run0 : Option (Grid 12) := box30328_18_gram79_run0Rows.map Grid.ofRows
private theorem box30328_18_gram79_run0_eq : (box30328_18_gram59_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75)) = box30328_18_gram79_run0 := by decide +kernel

private theorem box30328_18_gram79_run : box30328_18_gram59_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75) = box30328_18_gram79_run0 :=
  box30328_18_gram79_run0_eq

private def box30328_18_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram79_run0 0 0 0 5 (92309950884086) false).map Grid.toRows)
private def box30328_18_gram79_left : Option (Grid 12) := box30328_18_gram79_leftRows.map Grid.ofRows
private theorem box30328_18_gram79_left_eq : splitChild? row30328Orientation.signs box30328_18_gram79_run0 0 0 0 5 (92309950884086) false = box30328_18_gram79_left := by decide +kernel

private def box30328_18_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram79_run0 0 0 0 5 (92309950884086) true).map Grid.toRows)
private def box30328_18_gram79_right : Option (Grid 12) := box30328_18_gram79_rightRows.map Grid.ofRows
private theorem box30328_18_gram79_right_eq : splitChild? row30328Orientation.signs box30328_18_gram79_run0 0 0 0 5 (92309950884086) true = box30328_18_gram79_right := by decide +kernel

private def box30328_18_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram79_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_18_gram80_run0 : Option (Grid 12) := box30328_18_gram80_run0Rows.map Grid.ofRows
private theorem box30328_18_gram80_run0_eq : (box30328_18_gram79_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_18_gram80_run0 := by decide +kernel

private theorem box30328_18_gram80_run : box30328_18_gram79_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_18_gram80_run0 :=
  box30328_18_gram80_run0_eq

private def box30328_18_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram80_run0 0 0 0 7 (138304980232201) false).map Grid.toRows)
private def box30328_18_gram80_left : Option (Grid 12) := box30328_18_gram80_leftRows.map Grid.ofRows
private theorem box30328_18_gram80_left_eq : splitChild? row30328Orientation.signs box30328_18_gram80_run0 0 0 0 7 (138304980232201) false = box30328_18_gram80_left := by decide +kernel

private def box30328_18_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram80_run0 0 0 0 7 (138304980232201) true).map Grid.toRows)
private def box30328_18_gram80_right : Option (Grid 12) := box30328_18_gram80_rightRows.map Grid.ofRows
private theorem box30328_18_gram80_right_eq : splitChild? row30328Orientation.signs box30328_18_gram80_run0 0 0 0 7 (138304980232201) true = box30328_18_gram80_right := by decide +kernel

private def box30328_18_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram80_left.bind (run row30328Orientation.signs 18 0xa1b753a771a5a372a0723270712072a0a1b771a5a07272a07120a07272a0a07272a0a072))).map Grid.toRows)
private def box30328_18_gram81_run0 : Option (Grid 12) := box30328_18_gram81_run0Rows.map Grid.ofRows
private theorem box30328_18_gram81_run0_eq : (box30328_18_gram80_left.bind (run row30328Orientation.signs 18 0xa1b753a771a5a372a0723270712072a0a1b771a5a07272a07120a07272a0a07272a0a072)) = box30328_18_gram81_run0 := by decide +kernel

private theorem box30328_18_gram81_run : box30328_18_gram80_left.bind (run row30328Orientation.signs 18 0xa1b753a771a5a372a0723270712072a0a1b771a5a07272a07120a07272a0a07272a0a072) = box30328_18_gram81_run0 :=
  box30328_18_gram81_run0_eq

private def box30328_18_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram81_run0 0 0 5 7 (-143175304169175) false).map Grid.toRows)
private def box30328_18_gram81_left : Option (Grid 12) := box30328_18_gram81_leftRows.map Grid.ofRows
private theorem box30328_18_gram81_left_eq : splitChild? row30328Orientation.signs box30328_18_gram81_run0 0 0 5 7 (-143175304169175) false = box30328_18_gram81_left := by decide +kernel

private def box30328_18_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram81_run0 0 0 5 7 (-143175304169175) true).map Grid.toRows)
private def box30328_18_gram81_right : Option (Grid 12) := box30328_18_gram81_rightRows.map Grid.ofRows
private theorem box30328_18_gram81_right_eq : splitChild? row30328Orientation.signs box30328_18_gram81_run0 0 0 5 7 (-143175304169175) true = box30328_18_gram81_right := by decide +kernel

private def box30328_18_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram81_left.bind (run row30328Orientation.signs 12 0x71a5a37272a032705320a1b771a5a07272a0a07272a0ba75))).map Grid.toRows)
private def box30328_18_gram82_run0 : Option (Grid 12) := box30328_18_gram82_run0Rows.map Grid.ofRows
private theorem box30328_18_gram82_run0_eq : (box30328_18_gram81_left.bind (run row30328Orientation.signs 12 0x71a5a37272a032705320a1b771a5a07272a0a07272a0ba75)) = box30328_18_gram82_run0 := by decide +kernel

private theorem box30328_18_gram82_run : box30328_18_gram81_left.bind (run row30328Orientation.signs 12 0x71a5a37272a032705320a1b771a5a07272a0a07272a0ba75) = box30328_18_gram82_run0 :=
  box30328_18_gram82_run0_eq

private def box30328_18_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram82_run0 0 0 0 5 (80811193547057) false).map Grid.toRows)
private def box30328_18_gram82_left : Option (Grid 12) := box30328_18_gram82_leftRows.map Grid.ofRows
private theorem box30328_18_gram82_left_eq : splitChild? row30328Orientation.signs box30328_18_gram82_run0 0 0 0 5 (80811193547057) false = box30328_18_gram82_left := by decide +kernel

private def box30328_18_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram82_run0 0 0 0 5 (80811193547057) true).map Grid.toRows)
private def box30328_18_gram82_right : Option (Grid 12) := box30328_18_gram82_rightRows.map Grid.ofRows
private theorem box30328_18_gram82_right_eq : splitChild? row30328Orientation.signs box30328_18_gram82_run0 0 0 0 5 (80811193547057) true = box30328_18_gram82_right := by decide +kernel

private def box30328_18_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram82_left.bind (run row30328Orientation.signs 6 0x70a5a075a0b5b073b3a55320))).map Grid.toRows)
private def box30328_18_gram83_run0 : Option (Grid 12) := box30328_18_gram83_run0Rows.map Grid.ofRows
private theorem box30328_18_gram83_run0_eq : (box30328_18_gram82_left.bind (run row30328Orientation.signs 6 0x70a5a075a0b5b073b3a55320)) = box30328_18_gram83_run0 := by decide +kernel

private theorem box30328_18_gram83_run : box30328_18_gram82_left.bind (run row30328Orientation.signs 6 0x70a5a075a0b5b073b3a55320) = box30328_18_gram83_run0 :=
  box30328_18_gram83_run0_eq

def box30328_18_gram83 : Tree 12 := .close 6 0x70a5a075a0b5b073b3a55320
private theorem box30328_18_gram83_checked : box30328_18_gram83.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram82_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram83_run (by decide +kernel)

private def box30328_18_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram82_right.bind (run row30328Orientation.signs 12 0x705353705320321053b731b7b3a5a3727120312072102150))).map Grid.toRows)
private def box30328_18_gram84_run0 : Option (Grid 12) := box30328_18_gram84_run0Rows.map Grid.ofRows
private theorem box30328_18_gram84_run0_eq : (box30328_18_gram82_right.bind (run row30328Orientation.signs 12 0x705353705320321053b731b7b3a5a3727120312072102150)) = box30328_18_gram84_run0 := by decide +kernel

private theorem box30328_18_gram84_run : box30328_18_gram82_right.bind (run row30328Orientation.signs 12 0x705353705320321053b731b7b3a5a3727120312072102150) = box30328_18_gram84_run0 :=
  box30328_18_gram84_run0_eq

def box30328_18_gram84 : Tree 12 := .close 12 0x705353705320321053b731b7b3a5a3727120312072102150
private theorem box30328_18_gram84_checked : box30328_18_gram84.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram82_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram84_run (by decide +kernel)

def box30328_18_gram82 : Tree 12 := .split 12 0x71a5a37272a032705320a1b771a5a07272a0a07272a0ba75 0 5 (80811193547057) box30328_18_gram83 box30328_18_gram84
private theorem box30328_18_gram82_checked : box30328_18_gram82.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram81_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram82_run box30328_18_gram82_left_eq box30328_18_gram82_right_eq box30328_18_gram83_checked box30328_18_gram84_checked

private def box30328_18_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram81_right.bind (run row30328Orientation.signs 13 0x53705320321053b731b7b3a7b3a571a5ba75a37272a053203120))).map Grid.toRows)
private def box30328_18_gram85_run0 : Option (Grid 12) := box30328_18_gram85_run0Rows.map Grid.ofRows
private theorem box30328_18_gram85_run0_eq : (box30328_18_gram81_right.bind (run row30328Orientation.signs 13 0x53705320321053b731b7b3a7b3a571a5ba75a37272a053203120)) = box30328_18_gram85_run0 := by decide +kernel

private theorem box30328_18_gram85_run : box30328_18_gram81_right.bind (run row30328Orientation.signs 13 0x53705320321053b731b7b3a7b3a571a5ba75a37272a053203120) = box30328_18_gram85_run0 :=
  box30328_18_gram85_run0_eq

def box30328_18_gram85 : Tree 12 := .close 13 0x53705320321053b731b7b3a7b3a571a5ba75a37272a053203120
private theorem box30328_18_gram85_checked : box30328_18_gram85.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram81_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram85_run (by decide +kernel)

def box30328_18_gram81 : Tree 12 := .split 18 0xa1b753a771a5a372a0723270712072a0a1b771a5a07272a07120a07272a0a07272a0a072 5 7 (-143175304169175) box30328_18_gram82 box30328_18_gram85
private theorem box30328_18_gram81_checked : box30328_18_gram81.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram80_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram81_run box30328_18_gram81_left_eq box30328_18_gram81_right_eq box30328_18_gram82_checked box30328_18_gram85_checked

private def box30328_18_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram80_right.bind (run row30328Orientation.signs 32 0x763063b8b3a560738653a372637260723270726076206520532063b853b7b3a5607372a0865032506520532063b853b7b3a560738053a372a072607272a0637032708650532063b853b7b3a58053a072607272a032708650532053b7b3a580536572a372a072607272a03270532053a7a372a07272a03270a07272a0a07272a6a073a672637232707230))).map Grid.toRows)
private def box30328_18_gram86_run0 : Option (Grid 12) := box30328_18_gram86_run0Rows.map Grid.ofRows
private theorem box30328_18_gram86_run0_eq : (box30328_18_gram80_right.bind (run row30328Orientation.signs 32 0x763063b8b3a560738653a372637260723270726076206520532063b853b7b3a5607372a0865032506520532063b853b7b3a560738053a372a072607272a0637032708650532063b853b7b3a58053a072607272a032708650532053b7b3a580536572a372a072607272a03270532053a7a372a07272a03270a07272a0a07272a6a073a672637232707230)) = box30328_18_gram86_run0 := by decide +kernel

private def box30328_18_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram86_run0.bind (run row30328Orientation.signs 32 0x763063b8b3a560738653a372637260723270726076206520532063b853b7b3a5607372a0865032506520532063b853b7b3a560738053a372a072607272a0637032708650532063b853b7))).map Grid.toRows)
private def box30328_18_gram86_run32 : Option (Grid 12) := box30328_18_gram86_run32Rows.map Grid.ofRows
private theorem box30328_18_gram86_run32_eq : (box30328_18_gram86_run0.bind (run row30328Orientation.signs 32 0x763063b8b3a560738653a372637260723270726076206520532063b853b7b3a5607372a0865032506520532063b853b7b3a560738053a372a072607272a0637032708650532063b853b7)) = box30328_18_gram86_run32 := by decide +kernel

private def box30328_18_gram86_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram86_run32.bind (run row30328Orientation.signs 5 0x763063b8b3a560738653))).map Grid.toRows)
private def box30328_18_gram86_run64 : Option (Grid 12) := box30328_18_gram86_run64Rows.map Grid.ofRows
private theorem box30328_18_gram86_run64_eq : (box30328_18_gram86_run32.bind (run row30328Orientation.signs 5 0x763063b8b3a560738653)) = box30328_18_gram86_run64 := by decide +kernel

private theorem box30328_18_gram86_run : box30328_18_gram80_right.bind (run row30328Orientation.signs 69 0x763063b8b3a560738653a372637260723270726076206520532063b853b7b3a5607372a0865032506520532063b853b7b3a560738053a372a072607272a0637032708650532063b853b7b3a58053a072607272a032708650532053b7b3a580536572a372a072607272a03270532053a7a372a07272a03270a07272a0a07272a6a073a672637232707230) = box30328_18_gram86_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0x763063b8b3a560738653a372637260723270726076206520532063b853b7b3a5607372a0865032506520532063b853b7b3a560738053a372a072607272a0637032708650532063b853b7b3a58053a072607272a032708650532053b7b3a580536572a372a072607272a03270532053a7a372a07272a03270a07272a0a07272a6a073a672637232707230 box30328_18_gram86_run0_eq (run_from_eq row30328Orientation.signs 32 5 0x763063b8b3a560738653a372637260723270726076206520532063b853b7b3a5607372a0865032506520532063b853b7b3a560738053a372a072607272a0637032708650532063b853b7 box30328_18_gram86_run32_eq (box30328_18_gram86_run64_eq))

def box30328_18_gram86 : Tree 12 := .close 69 0x763063b8b3a560738653a372637260723270726076206520532063b853b7b3a5607372a0865032506520532063b853b7b3a560738053a372a072607272a0637032708650532063b853b7b3a58053a072607272a032708650532053b7b3a580536572a372a072607272a03270532053a7a372a07272a03270a07272a0a07272a6a073a672637232707230
private theorem box30328_18_gram86_checked : box30328_18_gram86.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram80_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram86_run (by decide +kernel)

def box30328_18_gram80 : Tree 12 := .split 1 0x2150 0 7 (138304980232201) box30328_18_gram81 box30328_18_gram86
private theorem box30328_18_gram80_checked : box30328_18_gram80.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram79_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram80_run box30328_18_gram80_left_eq box30328_18_gram80_right_eq box30328_18_gram81_checked box30328_18_gram86_checked

private def box30328_18_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram79_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_18_gram87_run0 : Option (Grid 12) := box30328_18_gram87_run0Rows.map Grid.ofRows
private theorem box30328_18_gram87_run0_eq : (box30328_18_gram79_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_18_gram87_run0 := by decide +kernel

private theorem box30328_18_gram87_run : box30328_18_gram79_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_18_gram87_run0 :=
  box30328_18_gram87_run0_eq

private def box30328_18_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram87_run0 0 0 0 7 (138304980232201) false).map Grid.toRows)
private def box30328_18_gram87_left : Option (Grid 12) := box30328_18_gram87_leftRows.map Grid.ofRows
private theorem box30328_18_gram87_left_eq : splitChild? row30328Orientation.signs box30328_18_gram87_run0 0 0 0 7 (138304980232201) false = box30328_18_gram87_left := by decide +kernel

private def box30328_18_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram87_run0 0 0 0 7 (138304980232201) true).map Grid.toRows)
private def box30328_18_gram87_right : Option (Grid 12) := box30328_18_gram87_rightRows.map Grid.ofRows
private theorem box30328_18_gram87_right_eq : splitChild? row30328Orientation.signs box30328_18_gram87_run0 0 0 0 7 (138304980232201) true = box30328_18_gram87_right := by decide +kernel

private def box30328_18_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram87_left.bind (run row30328Orientation.signs 5 0xa07272a0a1b7a0727120))).map Grid.toRows)
private def box30328_18_gram88_run0 : Option (Grid 12) := box30328_18_gram88_run0Rows.map Grid.ofRows
private theorem box30328_18_gram88_run0_eq : (box30328_18_gram87_left.bind (run row30328Orientation.signs 5 0xa07272a0a1b7a0727120)) = box30328_18_gram88_run0 := by decide +kernel

private theorem box30328_18_gram88_run : box30328_18_gram87_left.bind (run row30328Orientation.signs 5 0xa07272a0a1b7a0727120) = box30328_18_gram88_run0 :=
  box30328_18_gram88_run0_eq

private def box30328_18_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram88_run0 0 0 5 7 (-143175304169175) false).map Grid.toRows)
private def box30328_18_gram88_left : Option (Grid 12) := box30328_18_gram88_leftRows.map Grid.ofRows
private theorem box30328_18_gram88_left_eq : splitChild? row30328Orientation.signs box30328_18_gram88_run0 0 0 5 7 (-143175304169175) false = box30328_18_gram88_left := by decide +kernel

private def box30328_18_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram88_run0 0 0 5 7 (-143175304169175) true).map Grid.toRows)
private def box30328_18_gram88_right : Option (Grid 12) := box30328_18_gram88_rightRows.map Grid.ofRows
private theorem box30328_18_gram88_right_eq : splitChild? row30328Orientation.signs box30328_18_gram88_run0 0 0 5 7 (-143175304169175) true = box30328_18_gram88_right := by decide +kernel

private def box30328_18_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram88_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_18_gram89_run0 : Option (Grid 12) := box30328_18_gram89_run0Rows.map Grid.ofRows
private theorem box30328_18_gram89_run0_eq : (box30328_18_gram88_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75)) = box30328_18_gram89_run0 := by decide +kernel

private theorem box30328_18_gram89_run : box30328_18_gram88_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75) = box30328_18_gram89_run0 :=
  box30328_18_gram89_run0_eq

private def box30328_18_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram89_run0 0 0 0 5 (103808708221115) false).map Grid.toRows)
private def box30328_18_gram89_left : Option (Grid 12) := box30328_18_gram89_leftRows.map Grid.ofRows
private theorem box30328_18_gram89_left_eq : splitChild? row30328Orientation.signs box30328_18_gram89_run0 0 0 0 5 (103808708221115) false = box30328_18_gram89_left := by decide +kernel

private def box30328_18_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram89_run0 0 0 0 5 (103808708221115) true).map Grid.toRows)
private def box30328_18_gram89_right : Option (Grid 12) := box30328_18_gram89_rightRows.map Grid.ofRows
private theorem box30328_18_gram89_right_eq : splitChild? row30328Orientation.signs box30328_18_gram89_run0 0 0 0 5 (103808708221115) true = box30328_18_gram89_right := by decide +kernel

private def box30328_18_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram89_left.bind (run row30328Orientation.signs 18 0x70535370531053b731b7b3a553203120321053a7a37231723270721071a5a1b771202150))).map Grid.toRows)
private def box30328_18_gram90_run0 : Option (Grid 12) := box30328_18_gram90_run0Rows.map Grid.ofRows
private theorem box30328_18_gram90_run0_eq : (box30328_18_gram89_left.bind (run row30328Orientation.signs 18 0x70535370531053b731b7b3a553203120321053a7a37231723270721071a5a1b771202150)) = box30328_18_gram90_run0 := by decide +kernel

private theorem box30328_18_gram90_run : box30328_18_gram89_left.bind (run row30328Orientation.signs 18 0x70535370531053b731b7b3a553203120321053a7a37231723270721071a5a1b771202150) = box30328_18_gram90_run0 :=
  box30328_18_gram90_run0_eq

def box30328_18_gram90 : Tree 12 := .close 18 0x70535370531053b731b7b3a553203120321053a7a37231723270721071a5a1b771202150
private theorem box30328_18_gram90_checked : box30328_18_gram90.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram89_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram90_run (by decide +kernel)

private def box30328_18_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram89_right.bind (run row30328Orientation.signs 6 0x721071a5a1b77120b0522150))).map Grid.toRows)
private def box30328_18_gram91_run0 : Option (Grid 12) := box30328_18_gram91_run0Rows.map Grid.ofRows
private theorem box30328_18_gram91_run0_eq : (box30328_18_gram89_right.bind (run row30328Orientation.signs 6 0x721071a5a1b77120b0522150)) = box30328_18_gram91_run0 := by decide +kernel

private theorem box30328_18_gram91_run : box30328_18_gram89_right.bind (run row30328Orientation.signs 6 0x721071a5a1b77120b0522150) = box30328_18_gram91_run0 :=
  box30328_18_gram91_run0_eq

private def box30328_18_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram91_run0 0 0 0 7 (126806222895172) false).map Grid.toRows)
private def box30328_18_gram91_left : Option (Grid 12) := box30328_18_gram91_leftRows.map Grid.ofRows
private theorem box30328_18_gram91_left_eq : splitChild? row30328Orientation.signs box30328_18_gram91_run0 0 0 0 7 (126806222895172) false = box30328_18_gram91_left := by decide +kernel

private def box30328_18_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram91_run0 0 0 0 7 (126806222895172) true).map Grid.toRows)
private def box30328_18_gram91_right : Option (Grid 12) := box30328_18_gram91_rightRows.map Grid.ofRows
private theorem box30328_18_gram91_right_eq : splitChild? row30328Orientation.signs box30328_18_gram91_run0 0 0 0 7 (126806222895172) true = box30328_18_gram91_right := by decide +kernel

private def box30328_18_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram91_left.bind (run row30328Orientation.signs 15 0xb750751071a5b0a5a175a075b073b3a2a372a07272513270715071207210))).map Grid.toRows)
private def box30328_18_gram92_run0 : Option (Grid 12) := box30328_18_gram92_run0Rows.map Grid.ofRows
private theorem box30328_18_gram92_run0_eq : (box30328_18_gram91_left.bind (run row30328Orientation.signs 15 0xb750751071a5b0a5a175a075b073b3a2a372a07272513270715071207210)) = box30328_18_gram92_run0 := by decide +kernel

private theorem box30328_18_gram92_run : box30328_18_gram91_left.bind (run row30328Orientation.signs 15 0xb750751071a5b0a5a175a075b073b3a2a372a07272513270715071207210) = box30328_18_gram92_run0 :=
  box30328_18_gram92_run0_eq

def box30328_18_gram92 : Tree 12 := .close 15 0xb750751071a5b0a5a175a075b073b3a2a372a07272513270715071207210
private theorem box30328_18_gram92_checked : box30328_18_gram92.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram91_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram92_run (by decide +kernel)

private def box30328_18_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram91_right.bind (run row30328Orientation.signs 32 0x6583856386536372653265b05310321063b853b731b7b3a5b1a571a5a175b073b052b3a072a0865053207120b210321053a7b073a0738073b3a26572a3723172a072607232707230))).map Grid.toRows)
private def box30328_18_gram93_run0 : Option (Grid 12) := box30328_18_gram93_run0Rows.map Grid.ofRows
private theorem box30328_18_gram93_run0_eq : (box30328_18_gram91_right.bind (run row30328Orientation.signs 32 0x6583856386536372653265b05310321063b853b731b7b3a5b1a571a5a175b073b052b3a072a0865053207120b210321053a7b073a0738073b3a26572a3723172a072607232707230)) = box30328_18_gram93_run0 := by decide +kernel

private def box30328_18_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram93_run0.bind (run row30328Orientation.signs 4 0x6583856386536372))).map Grid.toRows)
private def box30328_18_gram93_run32 : Option (Grid 12) := box30328_18_gram93_run32Rows.map Grid.ofRows
private theorem box30328_18_gram93_run32_eq : (box30328_18_gram93_run0.bind (run row30328Orientation.signs 4 0x6583856386536372)) = box30328_18_gram93_run32 := by decide +kernel

private theorem box30328_18_gram93_run : box30328_18_gram91_right.bind (run row30328Orientation.signs 36 0x6583856386536372653265b05310321063b853b731b7b3a5b1a571a5a175b073b052b3a072a0865053207120b210321053a7b073a0738073b3a26572a3723172a072607232707230) = box30328_18_gram93_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x6583856386536372653265b05310321063b853b731b7b3a5b1a571a5a175b073b052b3a072a0865053207120b210321053a7b073a0738073b3a26572a3723172a072607232707230 box30328_18_gram93_run0_eq (box30328_18_gram93_run32_eq)

def box30328_18_gram93 : Tree 12 := .close 36 0x6583856386536372653265b05310321063b853b731b7b3a5b1a571a5a175b073b052b3a072a0865053207120b210321053a7b073a0738073b3a26572a3723172a072607232707230
private theorem box30328_18_gram93_checked : box30328_18_gram93.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram91_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram93_run (by decide +kernel)

def box30328_18_gram91 : Tree 12 := .split 6 0x721071a5a1b77120b0522150 0 7 (126806222895172) box30328_18_gram92 box30328_18_gram93
private theorem box30328_18_gram91_checked : box30328_18_gram91.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram89_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram91_run box30328_18_gram91_left_eq box30328_18_gram91_right_eq box30328_18_gram92_checked box30328_18_gram93_checked

def box30328_18_gram89 : Tree 12 := .split 4 0x71a5a1b5b2a5ba75 0 5 (103808708221115) box30328_18_gram90 box30328_18_gram91
private theorem box30328_18_gram89_checked : box30328_18_gram89.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram88_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram89_run box30328_18_gram89_left_eq box30328_18_gram89_right_eq box30328_18_gram90_checked box30328_18_gram91_checked

private def box30328_18_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram88_right.bind (run row30328Orientation.signs 21 0x705353705320321053b731b7b3a5a37232705320721053a7b1a571a5a3723270a1b7b3a771a5ba7572a0))).map Grid.toRows)
private def box30328_18_gram94_run0 : Option (Grid 12) := box30328_18_gram94_run0Rows.map Grid.ofRows
private theorem box30328_18_gram94_run0_eq : (box30328_18_gram88_right.bind (run row30328Orientation.signs 21 0x705353705320321053b731b7b3a5a37232705320721053a7b1a571a5a3723270a1b7b3a771a5ba7572a0)) = box30328_18_gram94_run0 := by decide +kernel

private theorem box30328_18_gram94_run : box30328_18_gram88_right.bind (run row30328Orientation.signs 21 0x705353705320321053b731b7b3a5a37232705320721053a7b1a571a5a3723270a1b7b3a771a5ba7572a0) = box30328_18_gram94_run0 :=
  box30328_18_gram94_run0_eq

def box30328_18_gram94 : Tree 12 := .close 21 0x705353705320321053b731b7b3a5a37232705320721053a7b1a571a5a3723270a1b7b3a771a5ba7572a0
private theorem box30328_18_gram94_checked : box30328_18_gram94.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram88_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram94_run (by decide +kernel)

def box30328_18_gram88 : Tree 12 := .split 5 0xa07272a0a1b7a0727120 5 7 (-143175304169175) box30328_18_gram89 box30328_18_gram94
private theorem box30328_18_gram88_checked : box30328_18_gram88.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram87_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram88_run box30328_18_gram88_left_eq box30328_18_gram88_right_eq box30328_18_gram89_checked box30328_18_gram94_checked

private def box30328_18_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram87_right.bind (run row30328Orientation.signs 24 0x53a76572a372a072607272a03270a07272a0a07272a0a07272a0a07272a0a07272a07120a07380736372a07232707230))).map Grid.toRows)
private def box30328_18_gram95_run0 : Option (Grid 12) := box30328_18_gram95_run0Rows.map Grid.ofRows
private theorem box30328_18_gram95_run0_eq : (box30328_18_gram87_right.bind (run row30328Orientation.signs 24 0x53a76572a372a072607272a03270a07272a0a07272a0a07272a0a07272a0a07272a07120a07380736372a07232707230)) = box30328_18_gram95_run0 := by decide +kernel

private theorem box30328_18_gram95_run : box30328_18_gram87_right.bind (run row30328Orientation.signs 24 0x53a76572a372a072607272a03270a07272a0a07272a0a07272a0a07272a0a07272a07120a07380736372a07232707230) = box30328_18_gram95_run0 :=
  box30328_18_gram95_run0_eq

private def box30328_18_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram95_run0 0 0 5 7 (-143175304169175) false).map Grid.toRows)
private def box30328_18_gram95_left : Option (Grid 12) := box30328_18_gram95_leftRows.map Grid.ofRows
private theorem box30328_18_gram95_left_eq : splitChild? row30328Orientation.signs box30328_18_gram95_run0 0 0 5 7 (-143175304169175) false = box30328_18_gram95_left := by decide +kernel

private def box30328_18_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram95_run0 0 0 5 7 (-143175304169175) true).map Grid.toRows)
private def box30328_18_gram95_right : Option (Grid 12) := box30328_18_gram95_rightRows.map Grid.ofRows
private theorem box30328_18_gram95_right_eq : splitChild? row30328Orientation.signs box30328_18_gram95_run0 0 0 5 7 (-143175304169175) true = box30328_18_gram95_right := by decide +kernel

private def box30328_18_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram95_left.bind (run row30328Orientation.signs 27 0x706363726072726076206320607363b88652b3a063708250823082b68053b05286505320b21053b7b073b3a26572b052b2a7b2a5ba75))).map Grid.toRows)
private def box30328_18_gram96_run0 : Option (Grid 12) := box30328_18_gram96_run0Rows.map Grid.ofRows
private theorem box30328_18_gram96_run0_eq : (box30328_18_gram95_left.bind (run row30328Orientation.signs 27 0x706363726072726076206320607363b88652b3a063708250823082b68053b05286505320b21053b7b073b3a26572b052b2a7b2a5ba75)) = box30328_18_gram96_run0 := by decide +kernel

private theorem box30328_18_gram96_run : box30328_18_gram95_left.bind (run row30328Orientation.signs 27 0x706363726072726076206320607363b88652b3a063708250823082b68053b05286505320b21053b7b073b3a26572b052b2a7b2a5ba75) = box30328_18_gram96_run0 :=
  box30328_18_gram96_run0_eq

def box30328_18_gram96 : Tree 12 := .close 27 0x706363726072726076206320607363b88652b3a063708250823082b68053b05286505320b21053b7b073b3a26572b052b2a7b2a5ba75
private theorem box30328_18_gram96_checked : box30328_18_gram96.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram95_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram96_run (by decide +kernel)

private def box30328_18_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram95_right.bind (run row30328Orientation.signs 31 0x763063b860b880b6b375b07360738653805363726072b05232505320b210321063b853b731b765a7b3a7b2a7b0a7b3a571a5ba75a37272a086505320a120))).map Grid.toRows)
private def box30328_18_gram97_run0 : Option (Grid 12) := box30328_18_gram97_run0Rows.map Grid.ofRows
private theorem box30328_18_gram97_run0_eq : (box30328_18_gram95_right.bind (run row30328Orientation.signs 31 0x763063b860b880b6b375b07360738653805363726072b05232505320b210321063b853b731b765a7b3a7b2a7b0a7b3a571a5ba75a37272a086505320a120)) = box30328_18_gram97_run0 := by decide +kernel

private theorem box30328_18_gram97_run : box30328_18_gram95_right.bind (run row30328Orientation.signs 31 0x763063b860b880b6b375b07360738653805363726072b05232505320b210321063b853b731b765a7b3a7b2a7b0a7b3a571a5ba75a37272a086505320a120) = box30328_18_gram97_run0 :=
  box30328_18_gram97_run0_eq

def box30328_18_gram97 : Tree 12 := .close 31 0x763063b860b880b6b375b07360738653805363726072b05232505320b210321063b853b731b765a7b3a7b2a7b0a7b3a571a5ba75a37272a086505320a120
private theorem box30328_18_gram97_checked : box30328_18_gram97.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram95_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram97_run (by decide +kernel)

def box30328_18_gram95 : Tree 12 := .split 24 0x53a76572a372a072607272a03270a07272a0a07272a0a07272a0a07272a0a07272a07120a07380736372a07232707230 5 7 (-143175304169175) box30328_18_gram96 box30328_18_gram97
private theorem box30328_18_gram95_checked : box30328_18_gram95.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram87_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram95_run box30328_18_gram95_left_eq box30328_18_gram95_right_eq box30328_18_gram96_checked box30328_18_gram97_checked

def box30328_18_gram87 : Tree 12 := .split 2 0x31202150 0 7 (138304980232201) box30328_18_gram88 box30328_18_gram95
private theorem box30328_18_gram87_checked : box30328_18_gram87.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram79_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram87_run box30328_18_gram87_left_eq box30328_18_gram87_right_eq box30328_18_gram88_checked box30328_18_gram95_checked

def box30328_18_gram79 : Tree 12 := .split 3 0x65a7a1b5ba75 0 5 (92309950884086) box30328_18_gram80 box30328_18_gram87
theorem box30328_18_gram79_checked : box30328_18_gram79.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram59_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram79_run box30328_18_gram79_left_eq box30328_18_gram79_right_eq box30328_18_gram80_checked box30328_18_gram87_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
