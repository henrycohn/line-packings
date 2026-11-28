module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

/-! # Gram checks for row 30328 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_30_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram738_left.bind (run row30328Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30328_30_gram739_run0 : Option (Grid 12) := box30328_30_gram739_run0Rows.map Grid.ofRows
private theorem box30328_30_gram739_run0_eq : (box30328_30_gram738_left.bind (run row30328Orientation.signs 1 0x6052)) = box30328_30_gram739_run0 := by decide +kernel

private theorem box30328_30_gram739_run : box30328_30_gram738_left.bind (run row30328Orientation.signs 1 0x6052) = box30328_30_gram739_run0 :=
  box30328_30_gram739_run0_eq

private def box30328_30_gram739_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram739_run0 0 0 0 7 (97240534856990) false).map Grid.toRows)
private def box30328_30_gram739_left : Option (Grid 12) := box30328_30_gram739_leftRows.map Grid.ofRows
private theorem box30328_30_gram739_left_eq : splitChild? row30328Orientation.signs box30328_30_gram739_run0 0 0 0 7 (97240534856990) false = box30328_30_gram739_left := by decide +kernel

private def box30328_30_gram739_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram739_run0 0 0 0 7 (97240534856990) true).map Grid.toRows)
private def box30328_30_gram739_right : Option (Grid 12) := box30328_30_gram739_rightRows.map Grid.ofRows
private theorem box30328_30_gram739_right_eq : splitChild? row30328Orientation.signs box30328_30_gram739_run0 0 0 0 7 (97240534856990) true = box30328_30_gram739_right := by decide +kernel

private theorem box30328_30_gram740_run : box30328_30_gram739_left.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram739_left :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram739_left

private def box30328_30_gram740_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram739_left 0 0 5 7 (-111731435710591) false).map Grid.toRows)
private def box30328_30_gram740_left : Option (Grid 12) := box30328_30_gram740_leftRows.map Grid.ofRows
private theorem box30328_30_gram740_left_eq : splitChild? row30328Orientation.signs box30328_30_gram739_left 0 0 5 7 (-111731435710591) false = box30328_30_gram740_left := by decide +kernel

private def box30328_30_gram740_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram739_left 0 0 5 7 (-111731435710591) true).map Grid.toRows)
private def box30328_30_gram740_right : Option (Grid 12) := box30328_30_gram740_rightRows.map Grid.ofRows
private theorem box30328_30_gram740_right_eq : splitChild? row30328Orientation.signs box30328_30_gram739_left 0 0 5 7 (-111731435710591) true = box30328_30_gram740_right := by decide +kernel

private def box30328_30_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram740_left.bind (run row30328Orientation.signs 6 0xa2b565b7b3a7b2a672b5ba75))).map Grid.toRows)
private def box30328_30_gram741_run0 : Option (Grid 12) := box30328_30_gram741_run0Rows.map Grid.ofRows
private theorem box30328_30_gram741_run0_eq : (box30328_30_gram740_left.bind (run row30328Orientation.signs 6 0xa2b565b7b3a7b2a672b5ba75)) = box30328_30_gram741_run0 := by decide +kernel

private theorem box30328_30_gram741_run : box30328_30_gram740_left.bind (run row30328Orientation.signs 6 0xa2b565b7b3a7b2a672b5ba75) = box30328_30_gram741_run0 :=
  box30328_30_gram741_run0_eq

private def box30328_30_gram741_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram741_run0 0 0 0 5 (175832058244277) false).map Grid.toRows)
private def box30328_30_gram741_left : Option (Grid 12) := box30328_30_gram741_leftRows.map Grid.ofRows
private theorem box30328_30_gram741_left_eq : splitChild? row30328Orientation.signs box30328_30_gram741_run0 0 0 0 5 (175832058244277) false = box30328_30_gram741_left := by decide +kernel

private def box30328_30_gram741_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram741_run0 0 0 0 5 (175832058244277) true).map Grid.toRows)
private def box30328_30_gram741_right : Option (Grid 12) := box30328_30_gram741_rightRows.map Grid.ofRows
private theorem box30328_30_gram741_right_eq : splitChild? row30328Orientation.signs box30328_30_gram741_run0 0 0 0 5 (175832058244277) true = box30328_30_gram741_right := by decide +kernel

private def box30328_30_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram741_left.bind (run row30328Orientation.signs 16 0x765076206520607560a2657272a0a0b7b0a5a051a6b0a120a0b7b052a0512150))).map Grid.toRows)
private def box30328_30_gram742_run0 : Option (Grid 12) := box30328_30_gram742_run0Rows.map Grid.ofRows
private theorem box30328_30_gram742_run0_eq : (box30328_30_gram741_left.bind (run row30328Orientation.signs 16 0x765076206520607560a2657272a0a0b7b0a5a051a6b0a120a0b7b052a0512150)) = box30328_30_gram742_run0 := by decide +kernel

private theorem box30328_30_gram742_run : box30328_30_gram741_left.bind (run row30328Orientation.signs 16 0x765076206520607560a2657272a0a0b7b0a5a051a6b0a120a0b7b052a0512150) = box30328_30_gram742_run0 :=
  box30328_30_gram742_run0_eq

def box30328_30_gram742 : Tree 12 := .close 16 0x765076206520607560a2657272a0a0b7b0a5a051a6b0a120a0b7b052a0512150
private theorem box30328_30_gram742_checked : box30328_30_gram742.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram741_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram742_run (by decide +kernel)

private def box30328_30_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram741_right.bind (run row30328Orientation.signs 32 0x63b8658772858675876580736572a0728052a05182a072a08730b310a8b7658782b672858675a1758765807365723172a072b0528052b071a05171b082a032708730a8b782b672858675b275a175876580736572b052805271b082a072a08730a8b782b686758765807365728052b071a05182a072a08730a8b782b68675b275a175876580736572a0728052a05171b082a072a08730a8b782b6a1758765867380736572b0528052a05171b082a072a06370873063b8a8b782b6b275a1758765867380736572a0726072b0528052b071a05171b082a072a0b31063b8a8b782b6b275a17587658673807365723172b052b071a05171b072a063703270b31063b8b275a175876565723172a0726072b07171b072a0b310b052a0518675b275a175657263723172a072b071327071207210b1a571a5a152b0522150))).map Grid.toRows)
private def box30328_30_gram743_run0 : Option (Grid 12) := box30328_30_gram743_run0Rows.map Grid.ofRows
private theorem box30328_30_gram743_run0_eq : (box30328_30_gram741_right.bind (run row30328Orientation.signs 32 0x63b8658772858675876580736572a0728052a05182a072a08730b310a8b7658782b672858675a1758765807365723172a072b0528052b071a05171b082a032708730a8b782b672858675b275a175876580736572b052805271b082a072a08730a8b782b686758765807365728052b071a05182a072a08730a8b782b68675b275a175876580736572a0728052a05171b082a072a08730a8b782b6a1758765867380736572b0528052a05171b082a072a06370873063b8a8b782b6b275a1758765867380736572a0726072b0528052b071a05171b082a072a0b31063b8a8b782b6b275a17587658673807365723172b052b071a05171b072a063703270b31063b8b275a175876565723172a0726072b07171b072a0b310b052a0518675b275a175657263723172a072b071327071207210b1a571a5a152b0522150)) = box30328_30_gram743_run0 := by decide +kernel

private def box30328_30_gram743_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram743_run0.bind (run row30328Orientation.signs 32 0x63b8658772858675876580736572a0728052a05182a072a08730b310a8b7658782b672858675a1758765807365723172a072b0528052b071a05171b082a032708730a8b782b672858675b275a175876580736572b052805271b082a072a08730a8b782b686758765807365728052b071a05182a072a08730a8b782b68675b275a175876580736572a0728052a05171b082a072a08730a8b782b6a1758765867380736572b0528052a05171b082a072a06370873063b8a8b782b6b275a1758765867380736572a0726072b0528052b071a05171b082a072a0b31063b8a8b782b6b275a17587658673807365723172b052b071a05171b072a06370))).map Grid.toRows)
private def box30328_30_gram743_run32 : Option (Grid 12) := box30328_30_gram743_run32Rows.map Grid.ofRows
private theorem box30328_30_gram743_run32_eq : (box30328_30_gram743_run0.bind (run row30328Orientation.signs 32 0x63b8658772858675876580736572a0728052a05182a072a08730b310a8b7658782b672858675a1758765807365723172a072b0528052b071a05171b082a032708730a8b782b672858675b275a175876580736572b052805271b082a072a08730a8b782b686758765807365728052b071a05182a072a08730a8b782b68675b275a175876580736572a0728052a05171b082a072a08730a8b782b6a1758765867380736572b0528052a05171b082a072a06370873063b8a8b782b6b275a1758765867380736572a0726072b0528052b071a05171b082a072a0b31063b8a8b782b6b275a17587658673807365723172b052b071a05171b072a06370)) = box30328_30_gram743_run32 := by decide +kernel

private def box30328_30_gram743_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram743_run32.bind (run row30328Orientation.signs 32 0x63b8658772858675876580736572a0728052a05182a072a08730b310a8b7658782b672858675a1758765807365723172a072b0528052b071a05171b082a032708730a8b782b672858675b275a175876580736572b052805271b082a072a08730a8b782b686758765807365728052b071a05182a072a08730a8b782b68675b275a175876580736572a0728052a05171b082a072a08730a8b782b6a1758765867380736572b0528052a05171b082a072a06370873063b8a8b782b6))).map Grid.toRows)
private def box30328_30_gram743_run64 : Option (Grid 12) := box30328_30_gram743_run64Rows.map Grid.ofRows
private theorem box30328_30_gram743_run64_eq : (box30328_30_gram743_run32.bind (run row30328Orientation.signs 32 0x63b8658772858675876580736572a0728052a05182a072a08730b310a8b7658782b672858675a1758765807365723172a072b0528052b071a05171b082a032708730a8b782b672858675b275a175876580736572b052805271b082a072a08730a8b782b686758765807365728052b071a05182a072a08730a8b782b68675b275a175876580736572a0728052a05171b082a072a08730a8b782b6a1758765867380736572b0528052a05171b082a072a06370873063b8a8b782b6)) = box30328_30_gram743_run64 := by decide +kernel

private def box30328_30_gram743_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram743_run64.bind (run row30328Orientation.signs 32 0x63b8658772858675876580736572a0728052a05182a072a08730b310a8b7658782b672858675a1758765807365723172a072b0528052b071a05171b082a032708730a8b782b672858675b275a175876580736572b052805271b082a072a08730a8b782b686758765807365728052b071a05182a072a08730a8b7))).map Grid.toRows)
private def box30328_30_gram743_run96 : Option (Grid 12) := box30328_30_gram743_run96Rows.map Grid.ofRows
private theorem box30328_30_gram743_run96_eq : (box30328_30_gram743_run64.bind (run row30328Orientation.signs 32 0x63b8658772858675876580736572a0728052a05182a072a08730b310a8b7658782b672858675a1758765807365723172a072b0528052b071a05171b082a032708730a8b782b672858675b275a175876580736572b052805271b082a072a08730a8b782b686758765807365728052b071a05182a072a08730a8b7)) = box30328_30_gram743_run96 := by decide +kernel

private def box30328_30_gram743_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram743_run96.bind (run row30328Orientation.signs 29 0x63b8658772858675876580736572a0728052a05182a072a08730b310a8b7658782b672858675a1758765807365723172a072b0528052b071a051))).map Grid.toRows)
private def box30328_30_gram743_run128 : Option (Grid 12) := box30328_30_gram743_run128Rows.map Grid.ofRows
private theorem box30328_30_gram743_run128_eq : (box30328_30_gram743_run96.bind (run row30328Orientation.signs 29 0x63b8658772858675876580736572a0728052a05182a072a08730b310a8b7658782b672858675a1758765807365723172a072b0528052b071a051)) = box30328_30_gram743_run128 := by decide +kernel

private theorem box30328_30_gram743_run : box30328_30_gram741_right.bind (run row30328Orientation.signs 157 0x63b8658772858675876580736572a0728052a05182a072a08730b310a8b7658782b672858675a1758765807365723172a072b0528052b071a05171b082a032708730a8b782b672858675b275a175876580736572b052805271b082a072a08730a8b782b686758765807365728052b071a05182a072a08730a8b782b68675b275a175876580736572a0728052a05171b082a072a08730a8b782b6a1758765867380736572b0528052a05171b082a072a06370873063b8a8b782b6b275a1758765867380736572a0726072b0528052b071a05171b082a072a0b31063b8a8b782b6b275a17587658673807365723172b052b071a05171b072a063703270b31063b8b275a175876565723172a0726072b07171b072a0b310b052a0518675b275a175657263723172a072b071327071207210b1a571a5a152b0522150) = box30328_30_gram743_run128 :=
  run_from_eq row30328Orientation.signs 32 125 0x63b8658772858675876580736572a0728052a05182a072a08730b310a8b7658782b672858675a1758765807365723172a072b0528052b071a05171b082a032708730a8b782b672858675b275a175876580736572b052805271b082a072a08730a8b782b686758765807365728052b071a05182a072a08730a8b782b68675b275a175876580736572a0728052a05171b082a072a08730a8b782b6a1758765867380736572b0528052a05171b082a072a06370873063b8a8b782b6b275a1758765867380736572a0726072b0528052b071a05171b082a072a0b31063b8a8b782b6b275a17587658673807365723172b052b071a05171b072a063703270b31063b8b275a175876565723172a0726072b07171b072a0b310b052a0518675b275a175657263723172a072b071327071207210b1a571a5a152b0522150 box30328_30_gram743_run0_eq (run_from_eq row30328Orientation.signs 32 93 0x63b8658772858675876580736572a0728052a05182a072a08730b310a8b7658782b672858675a1758765807365723172a072b0528052b071a05171b082a032708730a8b782b672858675b275a175876580736572b052805271b082a072a08730a8b782b686758765807365728052b071a05182a072a08730a8b782b68675b275a175876580736572a0728052a05171b082a072a08730a8b782b6a1758765867380736572b0528052a05171b082a072a06370873063b8a8b782b6b275a1758765867380736572a0726072b0528052b071a05171b082a072a0b31063b8a8b782b6b275a17587658673807365723172b052b071a05171b072a06370 box30328_30_gram743_run32_eq (run_from_eq row30328Orientation.signs 32 61 0x63b8658772858675876580736572a0728052a05182a072a08730b310a8b7658782b672858675a1758765807365723172a072b0528052b071a05171b082a032708730a8b782b672858675b275a175876580736572b052805271b082a072a08730a8b782b686758765807365728052b071a05182a072a08730a8b782b68675b275a175876580736572a0728052a05171b082a072a08730a8b782b6a1758765867380736572b0528052a05171b082a072a06370873063b8a8b782b6 box30328_30_gram743_run64_eq (run_from_eq row30328Orientation.signs 32 29 0x63b8658772858675876580736572a0728052a05182a072a08730b310a8b7658782b672858675a1758765807365723172a072b0528052b071a05171b082a032708730a8b782b672858675b275a175876580736572b052805271b082a072a08730a8b782b686758765807365728052b071a05182a072a08730a8b7 box30328_30_gram743_run96_eq (box30328_30_gram743_run128_eq))))

private def box30328_30_gram743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram743_run128 0 0 0 7 (86013174373092) false).map Grid.toRows)
private def box30328_30_gram743_left : Option (Grid 12) := box30328_30_gram743_leftRows.map Grid.ofRows
private theorem box30328_30_gram743_left_eq : splitChild? row30328Orientation.signs box30328_30_gram743_run128 0 0 0 7 (86013174373092) false = box30328_30_gram743_left := by decide +kernel

private def box30328_30_gram743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram743_run128 0 0 0 7 (86013174373092) true).map Grid.toRows)
private def box30328_30_gram743_right : Option (Grid 12) := box30328_30_gram743_rightRows.map Grid.ofRows
private theorem box30328_30_gram743_right_eq : splitChild? row30328Orientation.signs box30328_30_gram743_run128 0 0 0 7 (86013174373092) true = box30328_30_gram743_right := by decide +kernel

private def box30328_30_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram743_left.bind (run row30328Orientation.signs 2 0x71507120))).map Grid.toRows)
private def box30328_30_gram744_run0 : Option (Grid 12) := box30328_30_gram744_run0Rows.map Grid.ofRows
private theorem box30328_30_gram744_run0_eq : (box30328_30_gram743_left.bind (run row30328Orientation.signs 2 0x71507120)) = box30328_30_gram744_run0 := by decide +kernel

private theorem box30328_30_gram744_run : box30328_30_gram743_left.bind (run row30328Orientation.signs 2 0x71507120) = box30328_30_gram744_run0 :=
  box30328_30_gram744_run0_eq

def box30328_30_gram744 : Tree 12 := .close 2 0x71507120
private theorem box30328_30_gram744_checked : box30328_30_gram744.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram743_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram744_run (by decide +kernel)

private def box30328_30_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram743_right.bind (run row30328Orientation.signs 11 0x763063b8b3878675876560736572607272a063708730))).map Grid.toRows)
private def box30328_30_gram745_run0 : Option (Grid 12) := box30328_30_gram745_run0Rows.map Grid.ofRows
private theorem box30328_30_gram745_run0_eq : (box30328_30_gram743_right.bind (run row30328Orientation.signs 11 0x763063b8b3878675876560736572607272a063708730)) = box30328_30_gram745_run0 := by decide +kernel

private theorem box30328_30_gram745_run : box30328_30_gram743_right.bind (run row30328Orientation.signs 11 0x763063b8b3878675876560736572607272a063708730) = box30328_30_gram745_run0 :=
  box30328_30_gram745_run0_eq

def box30328_30_gram745 : Tree 12 := .close 11 0x763063b8b3878675876560736572607272a063708730
private theorem box30328_30_gram745_checked : box30328_30_gram745.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram743_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram745_run (by decide +kernel)

def box30328_30_gram743 : Tree 12 := .split 157 0x63b8658772858675876580736572a0728052a05182a072a08730b310a8b7658782b672858675a1758765807365723172a072b0528052b071a05171b082a032708730a8b782b672858675b275a175876580736572b052805271b082a072a08730a8b782b686758765807365728052b071a05182a072a08730a8b782b68675b275a175876580736572a0728052a05171b082a072a08730a8b782b6a1758765867380736572b0528052a05171b082a072a06370873063b8a8b782b6b275a1758765867380736572a0726072b0528052b071a05171b082a072a0b31063b8a8b782b6b275a17587658673807365723172b052b071a05171b072a063703270b31063b8b275a175876565723172a0726072b07171b072a0b310b052a0518675b275a175657263723172a072b071327071207210b1a571a5a152b0522150 0 7 (86013174373092) box30328_30_gram744 box30328_30_gram745
private theorem box30328_30_gram743_checked : box30328_30_gram743.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram741_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram743_run box30328_30_gram743_left_eq box30328_30_gram743_right_eq box30328_30_gram744_checked box30328_30_gram745_checked

def box30328_30_gram741 : Tree 12 := .split 6 0xa2b565b7b3a7b2a672b5ba75 0 5 (175832058244277) box30328_30_gram742 box30328_30_gram743
private theorem box30328_30_gram741_checked : box30328_30_gram741.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram740_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram741_run box30328_30_gram741_left_eq box30328_30_gram741_right_eq box30328_30_gram742_checked box30328_30_gram743_checked

private def box30328_30_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram740_right.bind (run row30328Orientation.signs 18 0x873080b6b0a6a076a6b58675b0758765b0658073b0526052a051657065b765a7ba758765))).map Grid.toRows)
private def box30328_30_gram746_run0 : Option (Grid 12) := box30328_30_gram746_run0Rows.map Grid.ofRows
private theorem box30328_30_gram746_run0_eq : (box30328_30_gram740_right.bind (run row30328Orientation.signs 18 0x873080b6b0a6a076a6b58675b0758765b0658073b0526052a051657065b765a7ba758765)) = box30328_30_gram746_run0 := by decide +kernel

private theorem box30328_30_gram746_run : box30328_30_gram740_right.bind (run row30328Orientation.signs 18 0x873080b6b0a6a076a6b58675b0758765b0658073b0526052a051657065b765a7ba758765) = box30328_30_gram746_run0 :=
  box30328_30_gram746_run0_eq

def box30328_30_gram746 : Tree 12 := .close 18 0x873080b6b0a6a076a6b58675b0758765b0658073b0526052a051657065b765a7ba758765
private theorem box30328_30_gram746_checked : box30328_30_gram746.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram740_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram746_run (by decide +kernel)

def box30328_30_gram740 : Tree 12 := .split 0 0x0 5 7 (-111731435710591) box30328_30_gram741 box30328_30_gram746
private theorem box30328_30_gram740_checked : box30328_30_gram740.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram739_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram740_run box30328_30_gram740_left_eq box30328_30_gram740_right_eq box30328_30_gram741_checked box30328_30_gram746_checked

private def box30328_30_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram739_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_30_gram747_run0 : Option (Grid 12) := box30328_30_gram747_run0Rows.map Grid.ofRows
private theorem box30328_30_gram747_run0_eq : (box30328_30_gram739_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_30_gram747_run0 := by decide +kernel

private theorem box30328_30_gram747_run : box30328_30_gram739_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_30_gram747_run0 :=
  box30328_30_gram747_run0_eq

private def box30328_30_gram747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram747_run0 0 0 5 7 (-111731435710591) false).map Grid.toRows)
private def box30328_30_gram747_left : Option (Grid 12) := box30328_30_gram747_leftRows.map Grid.ofRows
private theorem box30328_30_gram747_left_eq : splitChild? row30328Orientation.signs box30328_30_gram747_run0 0 0 5 7 (-111731435710591) false = box30328_30_gram747_left := by decide +kernel

private def box30328_30_gram747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram747_run0 0 0 5 7 (-111731435710591) true).map Grid.toRows)
private def box30328_30_gram747_right : Option (Grid 12) := box30328_30_gram747_rightRows.map Grid.ofRows
private theorem box30328_30_gram747_right_eq : splitChild? row30328Orientation.signs box30328_30_gram747_run0 0 0 5 7 (-111731435710591) true = box30328_30_gram747_right := by decide +kernel

private def box30328_30_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram747_left.bind (run row30328Orientation.signs 32 0x87608730763063b8b38786758765807360738052605282a08730652063b8a8b782b6867587658073607380528730652063b882b6b3768675876560738052605263708730652063b882b6b37686736073805282a063b882b6b376867363b8b376807363a2a0526370a8b7a2b58675876563726052327065b7b3a7b2a672a672b5ba75))).map Grid.toRows)
private def box30328_30_gram748_run0 : Option (Grid 12) := box30328_30_gram748_run0Rows.map Grid.ofRows
private theorem box30328_30_gram748_run0_eq : (box30328_30_gram747_left.bind (run row30328Orientation.signs 32 0x87608730763063b8b38786758765807360738052605282a08730652063b8a8b782b6867587658073607380528730652063b882b6b3768675876560738052605263708730652063b882b6b37686736073805282a063b882b6b376867363b8b376807363a2a0526370a8b7a2b58675876563726052327065b7b3a7b2a672a672b5ba75)) = box30328_30_gram748_run0 := by decide +kernel

private def box30328_30_gram748_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram748_run0.bind (run row30328Orientation.signs 32 0x87608730763063b8b38786758765807360738052605282a08730652063b8a8b782b6867587658073607380528730652063b882b6b376867587656073805260526370))).map Grid.toRows)
private def box30328_30_gram748_run32 : Option (Grid 12) := box30328_30_gram748_run32Rows.map Grid.ofRows
private theorem box30328_30_gram748_run32_eq : (box30328_30_gram748_run0.bind (run row30328Orientation.signs 32 0x87608730763063b8b38786758765807360738052605282a08730652063b8a8b782b6867587658073607380528730652063b882b6b376867587656073805260526370)) = box30328_30_gram748_run32 := by decide +kernel

private def box30328_30_gram748_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram748_run32.bind (run row30328Orientation.signs 1 0x8760))).map Grid.toRows)
private def box30328_30_gram748_run64 : Option (Grid 12) := box30328_30_gram748_run64Rows.map Grid.ofRows
private theorem box30328_30_gram748_run64_eq : (box30328_30_gram748_run32.bind (run row30328Orientation.signs 1 0x8760)) = box30328_30_gram748_run64 := by decide +kernel

private theorem box30328_30_gram748_run : box30328_30_gram747_left.bind (run row30328Orientation.signs 65 0x87608730763063b8b38786758765807360738052605282a08730652063b8a8b782b6867587658073607380528730652063b882b6b3768675876560738052605263708730652063b882b6b37686736073805282a063b882b6b376867363b8b376807363a2a0526370a8b7a2b58675876563726052327065b7b3a7b2a672a672b5ba75) = box30328_30_gram748_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x87608730763063b8b38786758765807360738052605282a08730652063b8a8b782b6867587658073607380528730652063b882b6b3768675876560738052605263708730652063b882b6b37686736073805282a063b882b6b376867363b8b376807363a2a0526370a8b7a2b58675876563726052327065b7b3a7b2a672a672b5ba75 box30328_30_gram748_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x87608730763063b8b38786758765807360738052605282a08730652063b8a8b782b6867587658073607380528730652063b882b6b376867587656073805260526370 box30328_30_gram748_run32_eq (box30328_30_gram748_run64_eq))

def box30328_30_gram748 : Tree 12 := .close 65 0x87608730763063b8b38786758765807360738052605282a08730652063b8a8b782b6867587658073607380528730652063b882b6b3768675876560738052605263708730652063b882b6b37686736073805282a063b882b6b376867363b8b376807363a2a0526370a8b7a2b58675876563726052327065b7b3a7b2a672a672b5ba75
private theorem box30328_30_gram748_checked : box30328_30_gram748.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram747_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram748_run (by decide +kernel)

private def box30328_30_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram747_right.bind (run row30328Orientation.signs 30 0x80758765708380736572805282a076808670a86087608730a8b782b680b6a076a6b572b5867587658073b052a052605265b765a7b2a6a2b5ba758765))).map Grid.toRows)
private def box30328_30_gram749_run0 : Option (Grid 12) := box30328_30_gram749_run0Rows.map Grid.ofRows
private theorem box30328_30_gram749_run0_eq : (box30328_30_gram747_right.bind (run row30328Orientation.signs 30 0x80758765708380736572805282a076808670a86087608730a8b782b680b6a076a6b572b5867587658073b052a052605265b765a7b2a6a2b5ba758765)) = box30328_30_gram749_run0 := by decide +kernel

private theorem box30328_30_gram749_run : box30328_30_gram747_right.bind (run row30328Orientation.signs 30 0x80758765708380736572805282a076808670a86087608730a8b782b680b6a076a6b572b5867587658073b052a052605265b765a7b2a6a2b5ba758765) = box30328_30_gram749_run0 :=
  box30328_30_gram749_run0_eq

def box30328_30_gram749 : Tree 12 := .close 30 0x80758765708380736572805282a076808670a86087608730a8b782b680b6a076a6b572b5867587658073b052a052605265b765a7b2a6a2b5ba758765
private theorem box30328_30_gram749_checked : box30328_30_gram749.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram747_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram749_run (by decide +kernel)

def box30328_30_gram747 : Tree 12 := .split 1 0xa073 5 7 (-111731435710591) box30328_30_gram748 box30328_30_gram749
private theorem box30328_30_gram747_checked : box30328_30_gram747.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram739_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram747_run box30328_30_gram747_left_eq box30328_30_gram747_right_eq box30328_30_gram748_checked box30328_30_gram749_checked

def box30328_30_gram739 : Tree 12 := .split 1 0x6052 0 7 (97240534856990) box30328_30_gram740 box30328_30_gram747
theorem box30328_30_gram739_checked : box30328_30_gram739.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram738_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram739_run box30328_30_gram739_left_eq box30328_30_gram739_right_eq box30328_30_gram740_checked box30328_30_gram747_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
