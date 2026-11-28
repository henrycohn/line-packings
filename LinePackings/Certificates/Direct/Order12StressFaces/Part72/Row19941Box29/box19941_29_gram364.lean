module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.Bounds

/-! # Gram checks for row 19941 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_29_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram294_right.bind (run row19941Orientation.signs 5 0xa3414351a1b454b1b251))).map Grid.toRows)
private def box19941_29_gram364_run0 : Option (Grid 12) := box19941_29_gram364_run0Rows.map Grid.ofRows
private theorem box19941_29_gram364_run0_eq : (box19941_29_gram294_right.bind (run row19941Orientation.signs 5 0xa3414351a1b454b1b251)) = box19941_29_gram364_run0 := by decide +kernel

private theorem box19941_29_gram364_run : box19941_29_gram294_right.bind (run row19941Orientation.signs 5 0xa3414351a1b454b1b251) = box19941_29_gram364_run0 :=
  box19941_29_gram364_run0_eq

private def box19941_29_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram364_run0 0 0 3 11 (-96827986068340) false).map Grid.toRows)
private def box19941_29_gram364_left : Option (Grid 12) := box19941_29_gram364_leftRows.map Grid.ofRows
private theorem box19941_29_gram364_left_eq : splitChild? row19941Orientation.signs box19941_29_gram364_run0 0 0 3 11 (-96827986068340) false = box19941_29_gram364_left := by decide +kernel

private def box19941_29_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram364_run0 0 0 3 11 (-96827986068340) true).map Grid.toRows)
private def box19941_29_gram364_right : Option (Grid 12) := box19941_29_gram364_rightRows.map Grid.ofRows
private theorem box19941_29_gram364_right_eq : splitChild? row19941Orientation.signs box19941_29_gram364_run0 0 0 3 11 (-96827986068340) true = box19941_29_gram364_right := by decide +kernel

private theorem box19941_29_gram365_run : box19941_29_gram364_left.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram364_left :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram364_left

private def box19941_29_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram364_left 0 0 4 11 (51827411798673) false).map Grid.toRows)
private def box19941_29_gram365_left : Option (Grid 12) := box19941_29_gram365_leftRows.map Grid.ofRows
private theorem box19941_29_gram365_left_eq : splitChild? row19941Orientation.signs box19941_29_gram364_left 0 0 4 11 (51827411798673) false = box19941_29_gram365_left := by decide +kernel

private def box19941_29_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram364_left 0 0 4 11 (51827411798673) true).map Grid.toRows)
private def box19941_29_gram365_right : Option (Grid 12) := box19941_29_gram365_rightRows.map Grid.ofRows
private theorem box19941_29_gram365_right_eq : splitChild? row19941Orientation.signs box19941_29_gram364_left 0 0 4 11 (51827411798673) true = box19941_29_gram365_right := by decide +kernel

private def box19941_29_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram365_left.bind (run row19941Orientation.signs 28 0xa1535362321053baa5b3215353626532b341213065206320321043ba63a721536052b341a34153415041a5315431403143baa1b454b143b1))).map Grid.toRows)
private def box19941_29_gram366_run0 : Option (Grid 12) := box19941_29_gram366_run0Rows.map Grid.ofRows
private theorem box19941_29_gram366_run0_eq : (box19941_29_gram365_left.bind (run row19941Orientation.signs 28 0xa1535362321053baa5b3215353626532b341213065206320321043ba63a721536052b341a34153415041a5315431403143baa1b454b143b1)) = box19941_29_gram366_run0 := by decide +kernel

private theorem box19941_29_gram366_run : box19941_29_gram365_left.bind (run row19941Orientation.signs 28 0xa1535362321053baa5b3215353626532b341213065206320321043ba63a721536052b341a34153415041a5315431403143baa1b454b143b1) = box19941_29_gram366_run0 :=
  box19941_29_gram366_run0_eq

def box19941_29_gram366 : Tree 12 := .close 28 0xa1535362321053baa5b3215353626532b341213065206320321043ba63a721536052b341a34153415041a5315431403143baa1b454b143b1
private theorem box19941_29_gram366_checked : box19941_29_gram366.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram365_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram366_run (by decide +kernel)

private def box19941_29_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram365_right.bind (run row19941Orientation.signs 5 0x7081a251a5b487b381b3))).map Grid.toRows)
private def box19941_29_gram367_run0 : Option (Grid 12) := box19941_29_gram367_run0Rows.map Grid.ofRows
private theorem box19941_29_gram367_run0_eq : (box19941_29_gram365_right.bind (run row19941Orientation.signs 5 0x7081a251a5b487b381b3)) = box19941_29_gram367_run0 := by decide +kernel

private theorem box19941_29_gram367_run : box19941_29_gram365_right.bind (run row19941Orientation.signs 5 0x7081a251a5b487b381b3) = box19941_29_gram367_run0 :=
  box19941_29_gram367_run0_eq

private def box19941_29_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram367_run0 0 0 1 11 (108078129635756) false).map Grid.toRows)
private def box19941_29_gram367_left : Option (Grid 12) := box19941_29_gram367_leftRows.map Grid.ofRows
private theorem box19941_29_gram367_left_eq : splitChild? row19941Orientation.signs box19941_29_gram367_run0 0 0 1 11 (108078129635756) false = box19941_29_gram367_left := by decide +kernel

private def box19941_29_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram367_run0 0 0 1 11 (108078129635756) true).map Grid.toRows)
private def box19941_29_gram367_right : Option (Grid 12) := box19941_29_gram367_rightRows.map Grid.ofRows
private theorem box19941_29_gram367_right_eq : splitChild? row19941Orientation.signs box19941_29_gram367_run0 0 0 1 11 (108078129635756) true = box19941_29_gram367_right := by decide +kernel

private def box19941_29_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram367_left.bind (run row19941Orientation.signs 31 0xb6a7a6536532b67163206052653250414031632043ba60526571b341a34150414031612043ba6153605250b165714351a5b4a1b4b07354b1b051b341b731))).map Grid.toRows)
private def box19941_29_gram368_run0 : Option (Grid 12) := box19941_29_gram368_run0Rows.map Grid.ofRows
private theorem box19941_29_gram368_run0_eq : (box19941_29_gram367_left.bind (run row19941Orientation.signs 31 0xb6a7a6536532b67163206052653250414031632043ba60526571b341a34150414031612043ba6153605250b165714351a5b4a1b4b07354b1b051b341b731)) = box19941_29_gram368_run0 := by decide +kernel

private theorem box19941_29_gram368_run : box19941_29_gram367_left.bind (run row19941Orientation.signs 31 0xb6a7a6536532b67163206052653250414031632043ba60526571b341a34150414031612043ba6153605250b165714351a5b4a1b4b07354b1b051b341b731) = box19941_29_gram368_run0 :=
  box19941_29_gram368_run0_eq

private def box19941_29_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram368_run0 0 0 4 11 (63077555366089) false).map Grid.toRows)
private def box19941_29_gram368_left : Option (Grid 12) := box19941_29_gram368_leftRows.map Grid.ofRows
private theorem box19941_29_gram368_left_eq : splitChild? row19941Orientation.signs box19941_29_gram368_run0 0 0 4 11 (63077555366089) false = box19941_29_gram368_left := by decide +kernel

private def box19941_29_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram368_run0 0 0 4 11 (63077555366089) true).map Grid.toRows)
private def box19941_29_gram368_right : Option (Grid 12) := box19941_29_gram368_rightRows.map Grid.ofRows
private theorem box19941_29_gram368_right_eq : splitChild? row19941Orientation.signs box19941_29_gram368_run0 0 0 4 11 (63077555366089) true = box19941_29_gram368_right := by decide +kernel

private def box19941_29_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram368_left.bind (run row19941Orientation.signs 32 0x1053536250b1534132a0a0b4b054b0a3a263a06350626052a6326532b3415041403163b0321043ba60b421536052b6326532213063203210b6a7b253a253215360526532b251b341a3415341b0415041403164b0a63021306320321043bab6a760b4a0b3a65321536052b6714351a051b341a3415341b0415041403164b0612043baa5b4a1b454b143b1b341b041))).map Grid.toRows)
private def box19941_29_gram369_run0 : Option (Grid 12) := box19941_29_gram369_run0Rows.map Grid.ofRows
private theorem box19941_29_gram369_run0_eq : (box19941_29_gram368_left.bind (run row19941Orientation.signs 32 0x1053536250b1534132a0a0b4b054b0a3a263a06350626052a6326532b3415041403163b0321043ba60b421536052b6326532213063203210b6a7b253a253215360526532b251b341a3415341b0415041403164b0a63021306320321043bab6a760b4a0b3a65321536052b6714351a051b341a3415341b0415041403164b0612043baa5b4a1b454b143b1b341b041)) = box19941_29_gram369_run0 := by decide +kernel

private def box19941_29_gram369_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram369_run0.bind (run row19941Orientation.signs 32 0x1053536250b1534132a0a0b4b054b0a3a263a06350626052a6326532b3415041403163b0321043ba60b421536052b6326532213063203210b6a7b253a253215360526532b251b341a3415341b041))).map Grid.toRows)
private def box19941_29_gram369_run32 : Option (Grid 12) := box19941_29_gram369_run32Rows.map Grid.ofRows
private theorem box19941_29_gram369_run32_eq : (box19941_29_gram369_run0.bind (run row19941Orientation.signs 32 0x1053536250b1534132a0a0b4b054b0a3a263a06350626052a6326532b3415041403163b0321043ba60b421536052b6326532213063203210b6a7b253a253215360526532b251b341a3415341b041)) = box19941_29_gram369_run32 := by decide +kernel

private def box19941_29_gram369_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram369_run32.bind (run row19941Orientation.signs 7 0x1053536250b1534132a0a0b4b054))).map Grid.toRows)
private def box19941_29_gram369_run64 : Option (Grid 12) := box19941_29_gram369_run64Rows.map Grid.ofRows
private theorem box19941_29_gram369_run64_eq : (box19941_29_gram369_run32.bind (run row19941Orientation.signs 7 0x1053536250b1534132a0a0b4b054)) = box19941_29_gram369_run64 := by decide +kernel

private theorem box19941_29_gram369_run : box19941_29_gram368_left.bind (run row19941Orientation.signs 71 0x1053536250b1534132a0a0b4b054b0a3a263a06350626052a6326532b3415041403163b0321043ba60b421536052b6326532213063203210b6a7b253a253215360526532b251b341a3415341b0415041403164b0a63021306320321043bab6a760b4a0b3a65321536052b6714351a051b341a3415341b0415041403164b0612043baa5b4a1b454b143b1b341b041) = box19941_29_gram369_run64 :=
  run_from_eq row19941Orientation.signs 32 39 0x1053536250b1534132a0a0b4b054b0a3a263a06350626052a6326532b3415041403163b0321043ba60b421536052b6326532213063203210b6a7b253a253215360526532b251b341a3415341b0415041403164b0a63021306320321043bab6a760b4a0b3a65321536052b6714351a051b341a3415341b0415041403164b0612043baa5b4a1b454b143b1b341b041 box19941_29_gram369_run0_eq (run_from_eq row19941Orientation.signs 32 7 0x1053536250b1534132a0a0b4b054b0a3a263a06350626052a6326532b3415041403163b0321043ba60b421536052b6326532213063203210b6a7b253a253215360526532b251b341a3415341b041 box19941_29_gram369_run32_eq (box19941_29_gram369_run64_eq))

def box19941_29_gram369 : Tree 12 := .close 71 0x1053536250b1534132a0a0b4b054b0a3a263a06350626052a6326532b3415041403163b0321043ba60b421536052b6326532213063203210b6a7b253a253215360526532b251b341a3415341b0415041403164b0a63021306320321043bab6a760b4a0b3a65321536052b6714351a051b341a3415341b0415041403164b0612043baa5b4a1b454b143b1b341b041
private theorem box19941_29_gram369_checked : box19941_29_gram369.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram368_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram369_run (by decide +kernel)

private def box19941_29_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram368_right.bind (run row19941Orientation.signs 32 0x21303210b6a760b42153a632b67163206120321060b4b073b253a25321536052b67153415041403121306120321043bab6a7b3412130321043ba21536052b251b341a3415341504140312130321043ba70b3a65321534351a051b341534143baa5b4a1b454b1b341))).map Grid.toRows)
private def box19941_29_gram370_run0 : Option (Grid 12) := box19941_29_gram370_run0Rows.map Grid.ofRows
private theorem box19941_29_gram370_run0_eq : (box19941_29_gram368_right.bind (run row19941Orientation.signs 32 0x21303210b6a760b42153a632b67163206120321060b4b073b253a25321536052b67153415041403121306120321043bab6a7b3412130321043ba21536052b251b341a3415341504140312130321043ba70b3a65321534351a051b341534143baa5b4a1b454b1b341)) = box19941_29_gram370_run0 := by decide +kernel

private def box19941_29_gram370_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram370_run0.bind (run row19941Orientation.signs 20 0x21303210b6a760b42153a632b67163206120321060b4b073b253a25321536052b671534150414031))).map Grid.toRows)
private def box19941_29_gram370_run32 : Option (Grid 12) := box19941_29_gram370_run32Rows.map Grid.ofRows
private theorem box19941_29_gram370_run32_eq : (box19941_29_gram370_run0.bind (run row19941Orientation.signs 20 0x21303210b6a760b42153a632b67163206120321060b4b073b253a25321536052b671534150414031)) = box19941_29_gram370_run32 := by decide +kernel

private theorem box19941_29_gram370_run : box19941_29_gram368_right.bind (run row19941Orientation.signs 52 0x21303210b6a760b42153a632b67163206120321060b4b073b253a25321536052b67153415041403121306120321043bab6a7b3412130321043ba21536052b251b341a3415341504140312130321043ba70b3a65321534351a051b341534143baa5b4a1b454b1b341) = box19941_29_gram370_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0x21303210b6a760b42153a632b67163206120321060b4b073b253a25321536052b67153415041403121306120321043bab6a7b3412130321043ba21536052b251b341a3415341504140312130321043ba70b3a65321534351a051b341534143baa5b4a1b454b1b341 box19941_29_gram370_run0_eq (box19941_29_gram370_run32_eq)

private def box19941_29_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram370_run32 0 0 3 11 (-102608600534962) false).map Grid.toRows)
private def box19941_29_gram370_left : Option (Grid 12) := box19941_29_gram370_leftRows.map Grid.ofRows
private theorem box19941_29_gram370_left_eq : splitChild? row19941Orientation.signs box19941_29_gram370_run32 0 0 3 11 (-102608600534962) false = box19941_29_gram370_left := by decide +kernel

private def box19941_29_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram370_run32 0 0 3 11 (-102608600534962) true).map Grid.toRows)
private def box19941_29_gram370_right : Option (Grid 12) := box19941_29_gram370_rightRows.map Grid.ofRows
private theorem box19941_29_gram370_right_eq : splitChild? row19941Orientation.signs box19941_29_gram370_run32 0 0 3 11 (-102608600534962) true = box19941_29_gram370_right := by decide +kernel

private def box19941_29_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram370_left.bind (run row19941Orientation.signs 28 0x5362534132a043ba65a3a263a063a65360526532a3415041403163b0b63043ba63b8b6a7a0b460b4b63263b143b1b671b731b03164b06120))).map Grid.toRows)
private def box19941_29_gram371_run0 : Option (Grid 12) := box19941_29_gram371_run0Rows.map Grid.ofRows
private theorem box19941_29_gram371_run0_eq : (box19941_29_gram370_left.bind (run row19941Orientation.signs 28 0x5362534132a043ba65a3a263a063a65360526532a3415041403163b0b63043ba63b8b6a7a0b460b4b63263b143b1b671b731b03164b06120)) = box19941_29_gram371_run0 := by decide +kernel

private theorem box19941_29_gram371_run : box19941_29_gram370_left.bind (run row19941Orientation.signs 28 0x5362534132a043ba65a3a263a063a65360526532a3415041403163b0b63043ba63b8b6a7a0b460b4b63263b143b1b671b731b03164b06120) = box19941_29_gram371_run0 :=
  box19941_29_gram371_run0_eq

def box19941_29_gram371 : Tree 12 := .close 28 0x5362534132a043ba65a3a263a063a65360526532a3415041403163b0b63043ba63b8b6a7a0b460b4b63263b143b1b671b731b03164b06120
private theorem box19941_29_gram371_checked : box19941_29_gram371.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram370_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram371_run (by decide +kernel)

private def box19941_29_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram370_right.bind (run row19941Orientation.signs 32 0x4296928682b542b564a5b2a5a6b386b3a5b385b365b3a2b3b6a385a3b2a3a563a263b653a653b2535362653264b063b0321021b560b4a5b3b2535362b632b671213063206120321021b5b25360525341504140312130321043ba21b5a8b3b073b25321303210))).map Grid.toRows)
private def box19941_29_gram372_run0 : Option (Grid 12) := box19941_29_gram372_run0Rows.map Grid.ofRows
private theorem box19941_29_gram372_run0_eq : (box19941_29_gram370_right.bind (run row19941Orientation.signs 32 0x4296928682b542b564a5b2a5a6b386b3a5b385b365b3a2b3b6a385a3b2a3a563a263b653a653b2535362653264b063b0321021b560b4a5b3b2535362b632b671213063206120321021b5b25360525341504140312130321043ba21b5a8b3b073b25321303210)) = box19941_29_gram372_run0 := by decide +kernel

private def box19941_29_gram372_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram372_run0.bind (run row19941Orientation.signs 19 0x4296928682b542b564a5b2a5a6b386b3a5b385b365b3a2b3b6a385a3b2a3a563a263b653a653))).map Grid.toRows)
private def box19941_29_gram372_run32 : Option (Grid 12) := box19941_29_gram372_run32Rows.map Grid.ofRows
private theorem box19941_29_gram372_run32_eq : (box19941_29_gram372_run0.bind (run row19941Orientation.signs 19 0x4296928682b542b564a5b2a5a6b386b3a5b385b365b3a2b3b6a385a3b2a3a563a263b653a653)) = box19941_29_gram372_run32 := by decide +kernel

private theorem box19941_29_gram372_run : box19941_29_gram370_right.bind (run row19941Orientation.signs 51 0x4296928682b542b564a5b2a5a6b386b3a5b385b365b3a2b3b6a385a3b2a3a563a263b653a653b2535362653264b063b0321021b560b4a5b3b2535362b632b671213063206120321021b5b25360525341504140312130321043ba21b5a8b3b073b25321303210) = box19941_29_gram372_run32 :=
  run_from_eq row19941Orientation.signs 32 19 0x4296928682b542b564a5b2a5a6b386b3a5b385b365b3a2b3b6a385a3b2a3a563a263b653a653b2535362653264b063b0321021b560b4a5b3b2535362b632b671213063206120321021b5b25360525341504140312130321043ba21b5a8b3b073b25321303210 box19941_29_gram372_run0_eq (box19941_29_gram372_run32_eq)

def box19941_29_gram372 : Tree 12 := .close 51 0x4296928682b542b564a5b2a5a6b386b3a5b385b365b3a2b3b6a385a3b2a3a563a263b653a653b2535362653264b063b0321021b560b4a5b3b2535362b632b671213063206120321021b5b25360525341504140312130321043ba21b5a8b3b073b25321303210
private theorem box19941_29_gram372_checked : box19941_29_gram372.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram370_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram372_run (by decide +kernel)

def box19941_29_gram370 : Tree 12 := .split 52 0x21303210b6a760b42153a632b67163206120321060b4b073b253a25321536052b67153415041403121306120321043bab6a7b3412130321043ba21536052b251b341a3415341504140312130321043ba70b3a65321534351a051b341534143baa5b4a1b454b1b341 3 11 (-102608600534962) box19941_29_gram371 box19941_29_gram372
private theorem box19941_29_gram370_checked : box19941_29_gram370.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram368_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram370_run box19941_29_gram370_left_eq box19941_29_gram370_right_eq box19941_29_gram371_checked box19941_29_gram372_checked

def box19941_29_gram368 : Tree 12 := .split 31 0xb6a7a6536532b67163206052653250414031632043ba60526571b341a34150414031612043ba6153605250b165714351a5b4a1b4b07354b1b051b341b731 4 11 (63077555366089) box19941_29_gram369 box19941_29_gram370
private theorem box19941_29_gram368_checked : box19941_29_gram368.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram367_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram368_run box19941_29_gram368_left_eq box19941_29_gram368_right_eq box19941_29_gram369_checked box19941_29_gram370_checked

private def box19941_29_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram367_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_29_gram373_run0 : Option (Grid 12) := box19941_29_gram373_run0Rows.map Grid.ofRows
private theorem box19941_29_gram373_run0_eq : (box19941_29_gram367_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_29_gram373_run0 := by decide +kernel

private theorem box19941_29_gram373_run : box19941_29_gram367_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_29_gram373_run0 :=
  box19941_29_gram373_run0_eq

def box19941_29_gram373 : Tree 12 := .close 1 0xb031
private theorem box19941_29_gram373_checked : box19941_29_gram373.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram367_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram373_run (by decide +kernel)

def box19941_29_gram367 : Tree 12 := .split 5 0x7081a251a5b487b381b3 1 11 (108078129635756) box19941_29_gram368 box19941_29_gram373
private theorem box19941_29_gram367_checked : box19941_29_gram367.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram365_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram367_run box19941_29_gram367_left_eq box19941_29_gram367_right_eq box19941_29_gram368_checked box19941_29_gram373_checked

def box19941_29_gram365 : Tree 12 := .split 0 0x0 4 11 (51827411798673) box19941_29_gram366 box19941_29_gram367
private theorem box19941_29_gram365_checked : box19941_29_gram365.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram364_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram365_run box19941_29_gram365_left_eq box19941_29_gram365_right_eq box19941_29_gram366_checked box19941_29_gram367_checked

private def box19941_29_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram364_right.bind (run row19941Orientation.signs 7 0xa5b3a532a2b33210a2b521b5b253))).map Grid.toRows)
private def box19941_29_gram374_run0 : Option (Grid 12) := box19941_29_gram374_run0Rows.map Grid.ofRows
private theorem box19941_29_gram374_run0_eq : (box19941_29_gram364_right.bind (run row19941Orientation.signs 7 0xa5b3a532a2b33210a2b521b5b253)) = box19941_29_gram374_run0 := by decide +kernel

private theorem box19941_29_gram374_run : box19941_29_gram364_right.bind (run row19941Orientation.signs 7 0xa5b3a532a2b33210a2b521b5b253) = box19941_29_gram374_run0 :=
  box19941_29_gram374_run0_eq

private def box19941_29_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram374_run0 0 0 4 11 (51827411798673) false).map Grid.toRows)
private def box19941_29_gram374_left : Option (Grid 12) := box19941_29_gram374_leftRows.map Grid.ofRows
private theorem box19941_29_gram374_left_eq : splitChild? row19941Orientation.signs box19941_29_gram374_run0 0 0 4 11 (51827411798673) false = box19941_29_gram374_left := by decide +kernel

private def box19941_29_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram374_run0 0 0 4 11 (51827411798673) true).map Grid.toRows)
private def box19941_29_gram374_right : Option (Grid 12) := box19941_29_gram374_rightRows.map Grid.ofRows
private theorem box19941_29_gram374_right_eq : splitChild? row19941Orientation.signs box19941_29_gram374_run0 0 0 4 11 (51827411798673) true = box19941_29_gram374_right := by decide +kernel

private def box19941_29_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram374_left.bind (run row19941Orientation.signs 7 0xa54343515341a53154ba43baa1b4))).map Grid.toRows)
private def box19941_29_gram375_run0 : Option (Grid 12) := box19941_29_gram375_run0Rows.map Grid.ofRows
private theorem box19941_29_gram375_run0_eq : (box19941_29_gram374_left.bind (run row19941Orientation.signs 7 0xa54343515341a53154ba43baa1b4)) = box19941_29_gram375_run0 := by decide +kernel

private theorem box19941_29_gram375_run : box19941_29_gram374_left.bind (run row19941Orientation.signs 7 0xa54343515341a53154ba43baa1b4) = box19941_29_gram375_run0 :=
  box19941_29_gram375_run0_eq

def box19941_29_gram375 : Tree 12 := .close 7 0xa54343515341a53154ba43baa1b4
private theorem box19941_29_gram375_checked : box19941_29_gram375.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram374_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram375_run (by decide +kernel)

private def box19941_29_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram374_right.bind (run row19941Orientation.signs 8 0x657161206153a051403143baa5b4a1b4))).map Grid.toRows)
private def box19941_29_gram376_run0 : Option (Grid 12) := box19941_29_gram376_run0Rows.map Grid.ofRows
private theorem box19941_29_gram376_run0_eq : (box19941_29_gram374_right.bind (run row19941Orientation.signs 8 0x657161206153a051403143baa5b4a1b4)) = box19941_29_gram376_run0 := by decide +kernel

private theorem box19941_29_gram376_run : box19941_29_gram374_right.bind (run row19941Orientation.signs 8 0x657161206153a051403143baa5b4a1b4) = box19941_29_gram376_run0 :=
  box19941_29_gram376_run0_eq

private def box19941_29_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram376_run0 0 0 1 11 (108078129635756) false).map Grid.toRows)
private def box19941_29_gram376_left : Option (Grid 12) := box19941_29_gram376_leftRows.map Grid.ofRows
private theorem box19941_29_gram376_left_eq : splitChild? row19941Orientation.signs box19941_29_gram376_run0 0 0 1 11 (108078129635756) false = box19941_29_gram376_left := by decide +kernel

private def box19941_29_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram376_run0 0 0 1 11 (108078129635756) true).map Grid.toRows)
private def box19941_29_gram376_right : Option (Grid 12) := box19941_29_gram376_rightRows.map Grid.ofRows
private theorem box19941_29_gram376_right_eq : splitChild? row19941Orientation.signs box19941_29_gram376_run0 0 0 1 11 (108078129635756) true = box19941_29_gram376_right := by decide +kernel

private def box19941_29_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram376_left.bind (run row19941Orientation.signs 26 0xa362a6326320321021b5a2b3b253a25353626052b341504140312130321021b5b25353626532435121306320321021b5a5b154b1))).map Grid.toRows)
private def box19941_29_gram377_run0 : Option (Grid 12) := box19941_29_gram377_run0Rows.map Grid.ofRows
private theorem box19941_29_gram377_run0_eq : (box19941_29_gram376_left.bind (run row19941Orientation.signs 26 0xa362a6326320321021b5a2b3b253a25353626052b341504140312130321021b5b25353626532435121306320321021b5a5b154b1)) = box19941_29_gram377_run0 := by decide +kernel

private theorem box19941_29_gram377_run : box19941_29_gram376_left.bind (run row19941Orientation.signs 26 0xa362a6326320321021b5a2b3b253a25353626052b341504140312130321021b5b25353626532435121306320321021b5a5b154b1) = box19941_29_gram377_run0 :=
  box19941_29_gram377_run0_eq

def box19941_29_gram377 : Tree 12 := .close 26 0xa362a6326320321021b5a2b3b253a25353626052b341504140312130321021b5b25353626532435121306320321021b5a5b154b1
private theorem box19941_29_gram377_checked : box19941_29_gram377.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram376_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram377_run (by decide +kernel)

private def box19941_29_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram376_right.bind (run row19941Orientation.signs 32 0xb265b6a365a3b2a3a263b653653263b0b630b632b6a7a6306320321021b560b4b2536052b6a7a6326532b73021306320321021b5a0b470b4a6537453b253a25360526532a341b0415041403121306320321075ba21b5b25343515341a5b4a1b4a0b3605254b150b1b051b041b731))).map Grid.toRows)
private def box19941_29_gram378_run0 : Option (Grid 12) := box19941_29_gram378_run0Rows.map Grid.ofRows
private theorem box19941_29_gram378_run0_eq : (box19941_29_gram376_right.bind (run row19941Orientation.signs 32 0xb265b6a365a3b2a3a263b653653263b0b630b632b6a7a6306320321021b560b4b2536052b6a7a6326532b73021306320321021b5a0b470b4a6537453b253a25360526532a341b0415041403121306320321075ba21b5b25343515341a5b4a1b4a0b3605254b150b1b051b041b731)) = box19941_29_gram378_run0 := by decide +kernel

private def box19941_29_gram378_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram378_run0.bind (run row19941Orientation.signs 23 0xb265b6a365a3b2a3a263b653653263b0b630b632b6a7a6306320321021b560b4b2536052b6a7a6326532b7302130))).map Grid.toRows)
private def box19941_29_gram378_run32 : Option (Grid 12) := box19941_29_gram378_run32Rows.map Grid.ofRows
private theorem box19941_29_gram378_run32_eq : (box19941_29_gram378_run0.bind (run row19941Orientation.signs 23 0xb265b6a365a3b2a3a263b653653263b0b630b632b6a7a6306320321021b560b4b2536052b6a7a6326532b7302130)) = box19941_29_gram378_run32 := by decide +kernel

private theorem box19941_29_gram378_run : box19941_29_gram376_right.bind (run row19941Orientation.signs 55 0xb265b6a365a3b2a3a263b653653263b0b630b632b6a7a6306320321021b560b4b2536052b6a7a6326532b73021306320321021b5a0b470b4a6537453b253a25360526532a341b0415041403121306320321075ba21b5b25343515341a5b4a1b4a0b3605254b150b1b051b041b731) = box19941_29_gram378_run32 :=
  run_from_eq row19941Orientation.signs 32 23 0xb265b6a365a3b2a3a263b653653263b0b630b632b6a7a6306320321021b560b4b2536052b6a7a6326532b73021306320321021b5a0b470b4a6537453b253a25360526532a341b0415041403121306320321075ba21b5b25343515341a5b4a1b4a0b3605254b150b1b051b041b731 box19941_29_gram378_run0_eq (box19941_29_gram378_run32_eq)

def box19941_29_gram378 : Tree 12 := .close 55 0xb265b6a365a3b2a3a263b653653263b0b630b632b6a7a6306320321021b560b4b2536052b6a7a6326532b73021306320321021b5a0b470b4a6537453b253a25360526532a341b0415041403121306320321075ba21b5b25343515341a5b4a1b4a0b3605254b150b1b051b041b731
private theorem box19941_29_gram378_checked : box19941_29_gram378.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram376_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram378_run (by decide +kernel)

def box19941_29_gram376 : Tree 12 := .split 8 0x657161206153a051403143baa5b4a1b4 1 11 (108078129635756) box19941_29_gram377 box19941_29_gram378
private theorem box19941_29_gram376_checked : box19941_29_gram376.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram374_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram376_run box19941_29_gram376_left_eq box19941_29_gram376_right_eq box19941_29_gram377_checked box19941_29_gram378_checked

def box19941_29_gram374 : Tree 12 := .split 7 0xa5b3a532a2b33210a2b521b5b253 4 11 (51827411798673) box19941_29_gram375 box19941_29_gram376
private theorem box19941_29_gram374_checked : box19941_29_gram374.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram364_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram374_run box19941_29_gram374_left_eq box19941_29_gram374_right_eq box19941_29_gram375_checked box19941_29_gram376_checked

def box19941_29_gram364 : Tree 12 := .split 5 0xa3414351a1b454b1b251 3 11 (-96827986068340) box19941_29_gram365 box19941_29_gram374
theorem box19941_29_gram364_checked : box19941_29_gram364.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram294_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram364_run box19941_29_gram364_left_eq box19941_29_gram364_right_eq box19941_29_gram365_checked box19941_29_gram374_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
