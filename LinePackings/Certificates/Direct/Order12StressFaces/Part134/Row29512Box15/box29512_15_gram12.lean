module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box15.Bounds

/-! # Gram checks for row 29512 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29512_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram11_left.bind (run row29512Orientation.signs 1 0x8340))).map Grid.toRows)
private def box29512_15_gram12_run0 : Option (Grid 12) := box29512_15_gram12_run0Rows.map Grid.ofRows
private theorem box29512_15_gram12_run0_eq : (box29512_15_gram11_left.bind (run row29512Orientation.signs 1 0x8340)) = box29512_15_gram12_run0 := by decide +kernel

private theorem box29512_15_gram12_run : box29512_15_gram11_left.bind (run row29512Orientation.signs 1 0x8340) = box29512_15_gram12_run0 :=
  box29512_15_gram12_run0_eq

private def box29512_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram12_run0 0 0 4 8 (-142265425513501) false).map Grid.toRows)
private def box29512_15_gram12_left : Option (Grid 12) := box29512_15_gram12_leftRows.map Grid.ofRows
private theorem box29512_15_gram12_left_eq : splitChild? row29512Orientation.signs box29512_15_gram12_run0 0 0 4 8 (-142265425513501) false = box29512_15_gram12_left := by decide +kernel

private def box29512_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram12_run0 0 0 4 8 (-142265425513501) true).map Grid.toRows)
private def box29512_15_gram12_right : Option (Grid 12) := box29512_15_gram12_rightRows.map Grid.ofRows
private theorem box29512_15_gram12_right_eq : splitChild? row29512Orientation.signs box29512_15_gram12_run0 0 0 4 8 (-142265425513501) true = box29512_15_gram12_right := by decide +kernel

private def box29512_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram12_left.bind (run row29512Orientation.signs 1 0xa284))).map Grid.toRows)
private def box29512_15_gram13_run0 : Option (Grid 12) := box29512_15_gram13_run0Rows.map Grid.ofRows
private theorem box29512_15_gram13_run0_eq : (box29512_15_gram12_left.bind (run row29512Orientation.signs 1 0xa284)) = box29512_15_gram13_run0 := by decide +kernel

private theorem box29512_15_gram13_run : box29512_15_gram12_left.bind (run row29512Orientation.signs 1 0xa284) = box29512_15_gram13_run0 :=
  box29512_15_gram13_run0_eq

private def box29512_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram13_run0 0 0 0 8 (143719492372233) false).map Grid.toRows)
private def box29512_15_gram13_left : Option (Grid 12) := box29512_15_gram13_leftRows.map Grid.ofRows
private theorem box29512_15_gram13_left_eq : splitChild? row29512Orientation.signs box29512_15_gram13_run0 0 0 0 8 (143719492372233) false = box29512_15_gram13_left := by decide +kernel

private def box29512_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram13_run0 0 0 0 8 (143719492372233) true).map Grid.toRows)
private def box29512_15_gram13_right : Option (Grid 12) := box29512_15_gram13_rightRows.map Grid.ofRows
private theorem box29512_15_gram13_right_eq : splitChild? row29512Orientation.signs box29512_15_gram13_run0 0 0 0 8 (143719492372233) true = box29512_15_gram13_right := by decide +kernel

private def box29512_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram13_left.bind (run row29512Orientation.signs 7 0xa48080a4a084a087a784a0828740))).map Grid.toRows)
private def box29512_15_gram14_run0 : Option (Grid 12) := box29512_15_gram14_run0Rows.map Grid.ofRows
private theorem box29512_15_gram14_run0_eq : (box29512_15_gram13_left.bind (run row29512Orientation.signs 7 0xa48080a4a084a087a784a0828740)) = box29512_15_gram14_run0 := by decide +kernel

private theorem box29512_15_gram14_run : box29512_15_gram13_left.bind (run row29512Orientation.signs 7 0xa48080a4a084a087a784a0828740) = box29512_15_gram14_run0 :=
  box29512_15_gram14_run0_eq

def box29512_15_gram14 : Tree 12 := .close 7 0xa48080a4a084a087a784a0828740
private theorem box29512_15_gram14_checked : box29512_15_gram14.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram14_run (by decide +kernel)

private def box29512_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram13_right.bind (run row29512Orientation.signs 16 0xa04161a5a184a1328140714081302130639885a3a28370828532328087408340))).map Grid.toRows)
private def box29512_15_gram15_run0 : Option (Grid 12) := box29512_15_gram15_run0Rows.map Grid.ofRows
private theorem box29512_15_gram15_run0_eq : (box29512_15_gram13_right.bind (run row29512Orientation.signs 16 0xa04161a5a184a1328140714081302130639885a3a28370828532328087408340)) = box29512_15_gram15_run0 := by decide +kernel

private theorem box29512_15_gram15_run : box29512_15_gram13_right.bind (run row29512Orientation.signs 16 0xa04161a5a184a1328140714081302130639885a3a28370828532328087408340) = box29512_15_gram15_run0 :=
  box29512_15_gram15_run0_eq

private def box29512_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram15_run0 0 0 4 8 (-153504330869491) false).map Grid.toRows)
private def box29512_15_gram15_left : Option (Grid 12) := box29512_15_gram15_leftRows.map Grid.ofRows
private theorem box29512_15_gram15_left_eq : splitChild? row29512Orientation.signs box29512_15_gram15_run0 0 0 4 8 (-153504330869491) false = box29512_15_gram15_left := by decide +kernel

private def box29512_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram15_run0 0 0 4 8 (-153504330869491) true).map Grid.toRows)
private def box29512_15_gram15_right : Option (Grid 12) := box29512_15_gram15_rightRows.map Grid.ofRows
private theorem box29512_15_gram15_right_eq : splitChild? row29512Orientation.signs box29512_15_gram15_run0 0 0 4 8 (-153504330869491) true = box29512_15_gram15_right := by decide +kernel

private def box29512_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram15_left.bind (run row29512Orientation.signs 21 0x817661a5a68587948194a184a6727681a740974071409430618581a4a0849084a2837082948187408340))).map Grid.toRows)
private def box29512_15_gram16_run0 : Option (Grid 12) := box29512_15_gram16_run0Rows.map Grid.ofRows
private theorem box29512_15_gram16_run0_eq : (box29512_15_gram15_left.bind (run row29512Orientation.signs 21 0x817661a5a68587948194a184a6727681a740974071409430618581a4a0849084a2837082948187408340)) = box29512_15_gram16_run0 := by decide +kernel

private theorem box29512_15_gram16_run : box29512_15_gram15_left.bind (run row29512Orientation.signs 21 0x817661a5a68587948194a184a6727681a740974071409430618581a4a0849084a2837082948187408340) = box29512_15_gram16_run0 :=
  box29512_15_gram16_run0_eq

def box29512_15_gram16 : Tree 12 := .close 21 0x817661a5a68587948194a184a6727681a740974071409430618581a4a0849084a2837082948187408340
private theorem box29512_15_gram16_checked : box29512_15_gram16.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram16_run (by decide +kernel)

private def box29512_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram15_right.bind (run row29512Orientation.signs 28 0x604164706170607460a3708260827681648163818671876161a5a685a672867264727681a740a340a1406187618581a4a084428087408140))).map Grid.toRows)
private def box29512_15_gram17_run0 : Option (Grid 12) := box29512_15_gram17_run0Rows.map Grid.ofRows
private theorem box29512_15_gram17_run0_eq : (box29512_15_gram15_right.bind (run row29512Orientation.signs 28 0x604164706170607460a3708260827681648163818671876161a5a685a672867264727681a740a340a1406187618581a4a084428087408140)) = box29512_15_gram17_run0 := by decide +kernel

private theorem box29512_15_gram17_run : box29512_15_gram15_right.bind (run row29512Orientation.signs 28 0x604164706170607460a3708260827681648163818671876161a5a685a672867264727681a740a340a1406187618581a4a084428087408140) = box29512_15_gram17_run0 :=
  box29512_15_gram17_run0_eq

def box29512_15_gram17 : Tree 12 := .close 28 0x604164706170607460a3708260827681648163818671876161a5a685a672867264727681a740a340a1406187618581a4a084428087408140
private theorem box29512_15_gram17_checked : box29512_15_gram17.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram17_run (by decide +kernel)

def box29512_15_gram15 : Tree 12 := .split 16 0xa04161a5a184a1328140714081302130639885a3a28370828532328087408340 4 8 (-153504330869491) box29512_15_gram16 box29512_15_gram17
private theorem box29512_15_gram15_checked : box29512_15_gram15.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram13_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram15_run box29512_15_gram15_left_eq box29512_15_gram15_right_eq box29512_15_gram16_checked box29512_15_gram17_checked

def box29512_15_gram13 : Tree 12 := .split 1 0xa284 0 8 (143719492372233) box29512_15_gram14 box29512_15_gram15
private theorem box29512_15_gram13_checked : box29512_15_gram13.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram12_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram13_run box29512_15_gram13_left_eq box29512_15_gram13_right_eq box29512_15_gram14_checked box29512_15_gram15_checked

private def box29512_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram12_right.bind (run row29512Orientation.signs 1 0xa284))).map Grid.toRows)
private def box29512_15_gram18_run0 : Option (Grid 12) := box29512_15_gram18_run0Rows.map Grid.ofRows
private theorem box29512_15_gram18_run0_eq : (box29512_15_gram12_right.bind (run row29512Orientation.signs 1 0xa284)) = box29512_15_gram18_run0 := by decide +kernel

private theorem box29512_15_gram18_run : box29512_15_gram12_right.bind (run row29512Orientation.signs 1 0xa284) = box29512_15_gram18_run0 :=
  box29512_15_gram18_run0_eq

private def box29512_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram18_run0 0 0 0 8 (143719492372233) false).map Grid.toRows)
private def box29512_15_gram18_left : Option (Grid 12) := box29512_15_gram18_leftRows.map Grid.ofRows
private theorem box29512_15_gram18_left_eq : splitChild? row29512Orientation.signs box29512_15_gram18_run0 0 0 0 8 (143719492372233) false = box29512_15_gram18_left := by decide +kernel

private def box29512_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram18_run0 0 0 0 8 (143719492372233) true).map Grid.toRows)
private def box29512_15_gram18_right : Option (Grid 12) := box29512_15_gram18_rightRows.map Grid.ofRows
private theorem box29512_15_gram18_right_eq : splitChild? row29512Orientation.signs box29512_15_gram18_run0 0 0 0 8 (143719492372233) true = box29512_15_gram18_right := by decide +kernel

private def box29512_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram18_left.bind (run row29512Orientation.signs 6 0x80a4a084a082a28332808340))).map Grid.toRows)
private def box29512_15_gram19_run0 : Option (Grid 12) := box29512_15_gram19_run0Rows.map Grid.ofRows
private theorem box29512_15_gram19_run0_eq : (box29512_15_gram18_left.bind (run row29512Orientation.signs 6 0x80a4a084a082a28332808340)) = box29512_15_gram19_run0 := by decide +kernel

private theorem box29512_15_gram19_run : box29512_15_gram18_left.bind (run row29512Orientation.signs 6 0x80a4a084a082a28332808340) = box29512_15_gram19_run0 :=
  box29512_15_gram19_run0_eq

def box29512_15_gram19 : Tree 12 := .close 6 0x80a4a084a082a28332808340
private theorem box29512_15_gram19_checked : box29512_15_gram19.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram19_run (by decide +kernel)

private def box29512_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram18_right.bind (run row29512Orientation.signs 7 0x2130a28387913280834081408130))).map Grid.toRows)
private def box29512_15_gram20_run0 : Option (Grid 12) := box29512_15_gram20_run0Rows.map Grid.ofRows
private theorem box29512_15_gram20_run0_eq : (box29512_15_gram18_right.bind (run row29512Orientation.signs 7 0x2130a28387913280834081408130)) = box29512_15_gram20_run0 := by decide +kernel

private theorem box29512_15_gram20_run : box29512_15_gram18_right.bind (run row29512Orientation.signs 7 0x2130a28387913280834081408130) = box29512_15_gram20_run0 :=
  box29512_15_gram20_run0_eq

private def box29512_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram20_run0 0 0 4 8 (-131026520157511) false).map Grid.toRows)
private def box29512_15_gram20_left : Option (Grid 12) := box29512_15_gram20_leftRows.map Grid.ofRows
private theorem box29512_15_gram20_left_eq : splitChild? row29512Orientation.signs box29512_15_gram20_run0 0 0 4 8 (-131026520157511) false = box29512_15_gram20_left := by decide +kernel

private def box29512_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram20_run0 0 0 4 8 (-131026520157511) true).map Grid.toRows)
private def box29512_15_gram20_right : Option (Grid 12) := box29512_15_gram20_rightRows.map Grid.ofRows
private theorem box29512_15_gram20_right_eq : splitChild? row29512Orientation.signs box29512_15_gram20_run0 0 0 4 8 (-131026520157511) true = box29512_15_gram20_right := by decide +kernel

private def box29512_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram20_left.bind (run row29512Orientation.signs 32 0x817661a5a672768186718761a651a7408740714061a561847082a6728672768164818761a65161a5a283a6727681a65132a06185618485a3a283647276816481538142803280a7408740a3408340a14081406187618580a4a08485a3a341a041649861a581a4a1848532a13287408340))).map Grid.toRows)
private def box29512_15_gram21_run0 : Option (Grid 12) := box29512_15_gram21_run0Rows.map Grid.ofRows
private theorem box29512_15_gram21_run0_eq : (box29512_15_gram20_left.bind (run row29512Orientation.signs 32 0x817661a5a672768186718761a651a7408740714061a561847082a6728672768164818761a65161a5a283a6727681a65132a06185618485a3a283647276816481538142803280a7408740a3408340a14081406187618580a4a08485a3a341a041649861a581a4a1848532a13287408340)) = box29512_15_gram21_run0 := by decide +kernel

private def box29512_15_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram21_run0.bind (run row29512Orientation.signs 24 0x817661a5a672768186718761a651a7408740714061a561847082a6728672768164818761a65161a5a283a6727681a651))).map Grid.toRows)
private def box29512_15_gram21_run32 : Option (Grid 12) := box29512_15_gram21_run32Rows.map Grid.ofRows
private theorem box29512_15_gram21_run32_eq : (box29512_15_gram21_run0.bind (run row29512Orientation.signs 24 0x817661a5a672768186718761a651a7408740714061a561847082a6728672768164818761a65161a5a283a6727681a651)) = box29512_15_gram21_run32 := by decide +kernel

private theorem box29512_15_gram21_run : box29512_15_gram20_left.bind (run row29512Orientation.signs 56 0x817661a5a672768186718761a651a7408740714061a561847082a6728672768164818761a65161a5a283a6727681a65132a06185618485a3a283647276816481538142803280a7408740a3408340a14081406187618580a4a08485a3a341a041649861a581a4a1848532a13287408340) = box29512_15_gram21_run32 :=
  run_from_eq row29512Orientation.signs 32 24 0x817661a5a672768186718761a651a7408740714061a561847082a6728672768164818761a65161a5a283a6727681a65132a06185618485a3a283647276816481538142803280a7408740a3408340a14081406187618580a4a08485a3a341a041649861a581a4a1848532a13287408340 box29512_15_gram21_run0_eq (box29512_15_gram21_run32_eq)

def box29512_15_gram21 : Tree 12 := .close 56 0x817661a5a672768186718761a651a7408740714061a561847082a6728672768164818761a65161a5a283a6727681a65132a06185618485a3a283647276816481538142803280a7408740a3408340a14081406187618580a4a08485a3a341a041649861a581a4a1848532a13287408340
private theorem box29512_15_gram21_checked : box29512_15_gram21.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram21_run (by decide +kernel)

private def box29512_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram20_right.bind (run row29512Orientation.signs 15 0xa740618780a4a08464727681a341a04161a5a685a184a132428087408140))).map Grid.toRows)
private def box29512_15_gram22_run0 : Option (Grid 12) := box29512_15_gram22_run0Rows.map Grid.ofRows
private theorem box29512_15_gram22_run0_eq : (box29512_15_gram20_right.bind (run row29512Orientation.signs 15 0xa740618780a4a08464727681a341a04161a5a685a184a132428087408140)) = box29512_15_gram22_run0 := by decide +kernel

private theorem box29512_15_gram22_run : box29512_15_gram20_right.bind (run row29512Orientation.signs 15 0xa740618780a4a08464727681a341a04161a5a685a184a132428087408140) = box29512_15_gram22_run0 :=
  box29512_15_gram22_run0_eq

private def box29512_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram22_run0 0 0 0 8 (157194318428970) false).map Grid.toRows)
private def box29512_15_gram22_left : Option (Grid 12) := box29512_15_gram22_leftRows.map Grid.ofRows
private theorem box29512_15_gram22_left_eq : splitChild? row29512Orientation.signs box29512_15_gram22_run0 0 0 0 8 (157194318428970) false = box29512_15_gram22_left := by decide +kernel

private def box29512_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram22_run0 0 0 0 8 (157194318428970) true).map Grid.toRows)
private def box29512_15_gram22_right : Option (Grid 12) := box29512_15_gram22_rightRows.map Grid.ofRows
private theorem box29512_15_gram22_right_eq : splitChild? row29512Orientation.signs box29512_15_gram22_run0 0 0 0 8 (157194318428970) true = box29512_15_gram22_right := by decide +kernel

private def box29512_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram22_left.bind (run row29512Orientation.signs 8 0xa165a68461846472648184a042808140))).map Grid.toRows)
private def box29512_15_gram23_run0 : Option (Grid 12) := box29512_15_gram23_run0Rows.map Grid.ofRows
private theorem box29512_15_gram23_run0_eq : (box29512_15_gram22_left.bind (run row29512Orientation.signs 8 0xa165a68461846472648184a042808140)) = box29512_15_gram23_run0 := by decide +kernel

private theorem box29512_15_gram23_run : box29512_15_gram22_left.bind (run row29512Orientation.signs 8 0xa165a68461846472648184a042808140) = box29512_15_gram23_run0 :=
  box29512_15_gram23_run0_eq

def box29512_15_gram23 : Tree 12 := .close 8 0xa165a68461846472648184a042808140
private theorem box29512_15_gram23_checked : box29512_15_gram23.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram22_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram23_run (by decide +kernel)

private def box29512_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram22_right.bind (run row29512Orientation.signs 11 0xa1656184a672a284a283647264814280328083408140))).map Grid.toRows)
private def box29512_15_gram24_run0 : Option (Grid 12) := box29512_15_gram24_run0Rows.map Grid.ofRows
private theorem box29512_15_gram24_run0_eq : (box29512_15_gram22_right.bind (run row29512Orientation.signs 11 0xa1656184a672a284a283647264814280328083408140)) = box29512_15_gram24_run0 := by decide +kernel

private theorem box29512_15_gram24_run : box29512_15_gram22_right.bind (run row29512Orientation.signs 11 0xa1656184a672a284a283647264814280328083408140) = box29512_15_gram24_run0 :=
  box29512_15_gram24_run0_eq

def box29512_15_gram24 : Tree 12 := .close 11 0xa1656184a672a284a283647264814280328083408140
private theorem box29512_15_gram24_checked : box29512_15_gram24.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram22_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram24_run (by decide +kernel)

def box29512_15_gram22 : Tree 12 := .split 15 0xa740618780a4a08464727681a341a04161a5a685a184a132428087408140 0 8 (157194318428970) box29512_15_gram23 box29512_15_gram24
private theorem box29512_15_gram22_checked : box29512_15_gram22.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram20_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram22_run box29512_15_gram22_left_eq box29512_15_gram22_right_eq box29512_15_gram23_checked box29512_15_gram24_checked

def box29512_15_gram20 : Tree 12 := .split 7 0x2130a28387913280834081408130 4 8 (-131026520157511) box29512_15_gram21 box29512_15_gram22
private theorem box29512_15_gram20_checked : box29512_15_gram20.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram18_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram20_run box29512_15_gram20_left_eq box29512_15_gram20_right_eq box29512_15_gram21_checked box29512_15_gram22_checked

def box29512_15_gram18 : Tree 12 := .split 1 0xa284 0 8 (143719492372233) box29512_15_gram19 box29512_15_gram20
private theorem box29512_15_gram18_checked : box29512_15_gram18.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram18_run box29512_15_gram18_left_eq box29512_15_gram18_right_eq box29512_15_gram19_checked box29512_15_gram20_checked

def box29512_15_gram12 : Tree 12 := .split 1 0x8340 4 8 (-142265425513501) box29512_15_gram13 box29512_15_gram18
theorem box29512_15_gram12_checked : box29512_15_gram12.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram11_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram12_run box29512_15_gram12_left_eq box29512_15_gram12_right_eq box29512_15_gram13_checked box29512_15_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
