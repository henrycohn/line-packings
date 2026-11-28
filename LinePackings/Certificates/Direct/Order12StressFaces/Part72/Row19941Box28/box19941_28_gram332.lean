module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.Bounds

/-! # Gram checks for row 19941 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_28_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram272_right.bind (run row19941Orientation.signs 6 0xa3414351a1b454b1b251b731))).map Grid.toRows)
private def box19941_28_gram332_run0 : Option (Grid 12) := box19941_28_gram332_run0Rows.map Grid.ofRows
private theorem box19941_28_gram332_run0_eq : (box19941_28_gram272_right.bind (run row19941Orientation.signs 6 0xa3414351a1b454b1b251b731)) = box19941_28_gram332_run0 := by decide +kernel

private theorem box19941_28_gram332_run : box19941_28_gram272_right.bind (run row19941Orientation.signs 6 0xa3414351a1b454b1b251b731) = box19941_28_gram332_run0 :=
  box19941_28_gram332_run0_eq

private def box19941_28_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram332_run0 0 0 3 11 (-96415740332584) false).map Grid.toRows)
private def box19941_28_gram332_left : Option (Grid 12) := box19941_28_gram332_leftRows.map Grid.ofRows
private theorem box19941_28_gram332_left_eq : splitChild? row19941Orientation.signs box19941_28_gram332_run0 0 0 3 11 (-96415740332584) false = box19941_28_gram332_left := by decide +kernel

private def box19941_28_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram332_run0 0 0 3 11 (-96415740332584) true).map Grid.toRows)
private def box19941_28_gram332_right : Option (Grid 12) := box19941_28_gram332_rightRows.map Grid.ofRows
private theorem box19941_28_gram332_right_eq : splitChild? row19941Orientation.signs box19941_28_gram332_run0 0 0 3 11 (-96415740332584) true = box19941_28_gram332_right := by decide +kernel

private theorem box19941_28_gram333_run : box19941_28_gram332_left.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram332_left :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram332_left

private def box19941_28_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram332_left 0 0 4 11 (51324154950001) false).map Grid.toRows)
private def box19941_28_gram333_left : Option (Grid 12) := box19941_28_gram333_leftRows.map Grid.ofRows
private theorem box19941_28_gram333_left_eq : splitChild? row19941Orientation.signs box19941_28_gram332_left 0 0 4 11 (51324154950001) false = box19941_28_gram333_left := by decide +kernel

private def box19941_28_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram332_left 0 0 4 11 (51324154950001) true).map Grid.toRows)
private def box19941_28_gram333_right : Option (Grid 12) := box19941_28_gram333_rightRows.map Grid.ofRows
private theorem box19941_28_gram333_right_eq : splitChild? row19941Orientation.signs box19941_28_gram332_left 0 0 4 11 (51324154950001) true = box19941_28_gram333_right := by decide +kernel

private def box19941_28_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram333_left.bind (run row19941Orientation.signs 32 0x5362321053baa5b321535362b341a5312130321053ba43ba21535362b3412130321053ba43baa5b3215353626532a5b1b3415341543165206320321043ba63a7a1b321536052b341a34153415041a5315431403143baa1b454b143b1))).map Grid.toRows)
private def box19941_28_gram334_run0 : Option (Grid 12) := box19941_28_gram334_run0Rows.map Grid.ofRows
private theorem box19941_28_gram334_run0_eq : (box19941_28_gram333_left.bind (run row19941Orientation.signs 32 0x5362321053baa5b321535362b341a5312130321053ba43ba21535362b3412130321053ba43baa5b3215353626532a5b1b3415341543165206320321043ba63a7a1b321536052b341a34153415041a5315431403143baa1b454b143b1)) = box19941_28_gram334_run0 := by decide +kernel

private def box19941_28_gram334_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram334_run0.bind (run row19941Orientation.signs 14 0x5362321053baa5b321535362b341a5312130321053ba43ba21535362))).map Grid.toRows)
private def box19941_28_gram334_run32 : Option (Grid 12) := box19941_28_gram334_run32Rows.map Grid.ofRows
private theorem box19941_28_gram334_run32_eq : (box19941_28_gram334_run0.bind (run row19941Orientation.signs 14 0x5362321053baa5b321535362b341a5312130321053ba43ba21535362)) = box19941_28_gram334_run32 := by decide +kernel

private theorem box19941_28_gram334_run : box19941_28_gram333_left.bind (run row19941Orientation.signs 46 0x5362321053baa5b321535362b341a5312130321053ba43ba21535362b3412130321053ba43baa5b3215353626532a5b1b3415341543165206320321043ba63a7a1b321536052b341a34153415041a5315431403143baa1b454b143b1) = box19941_28_gram334_run32 :=
  run_from_eq row19941Orientation.signs 32 14 0x5362321053baa5b321535362b341a5312130321053ba43ba21535362b3412130321053ba43baa5b3215353626532a5b1b3415341543165206320321043ba63a7a1b321536052b341a34153415041a5315431403143baa1b454b143b1 box19941_28_gram334_run0_eq (box19941_28_gram334_run32_eq)

def box19941_28_gram334 : Tree 12 := .close 46 0x5362321053baa5b321535362b341a5312130321053ba43ba21535362b3412130321053ba43baa5b3215353626532a5b1b3415341543165206320321043ba63a7a1b321536052b341a34153415041a5315431403143baa1b454b143b1
private theorem box19941_28_gram334_checked : box19941_28_gram334.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram333_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram334_run (by decide +kernel)

private def box19941_28_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram333_right.bind (run row19941Orientation.signs 1 0x43ba))).map Grid.toRows)
private def box19941_28_gram335_run0 : Option (Grid 12) := box19941_28_gram335_run0Rows.map Grid.ofRows
private theorem box19941_28_gram335_run0_eq : (box19941_28_gram333_right.bind (run row19941Orientation.signs 1 0x43ba)) = box19941_28_gram335_run0 := by decide +kernel

private theorem box19941_28_gram335_run : box19941_28_gram333_right.bind (run row19941Orientation.signs 1 0x43ba) = box19941_28_gram335_run0 :=
  box19941_28_gram335_run0_eq

private def box19941_28_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram335_run0 0 0 1 11 (107688636678228) false).map Grid.toRows)
private def box19941_28_gram335_left : Option (Grid 12) := box19941_28_gram335_leftRows.map Grid.ofRows
private theorem box19941_28_gram335_left_eq : splitChild? row19941Orientation.signs box19941_28_gram335_run0 0 0 1 11 (107688636678228) false = box19941_28_gram335_left := by decide +kernel

private def box19941_28_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram335_run0 0 0 1 11 (107688636678228) true).map Grid.toRows)
private def box19941_28_gram335_right : Option (Grid 12) := box19941_28_gram335_rightRows.map Grid.ofRows
private theorem box19941_28_gram335_right_eq : splitChild? row19941Orientation.signs box19941_28_gram335_run0 0 0 1 11 (107688636678228) true = box19941_28_gram335_right := by decide +kernel

private def box19941_28_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram335_left.bind (run row19941Orientation.signs 32 0x653263206052653250b1b073b341632043ba70b3b0736052b34143ba6571b34150414031612043ba6052708165714351b3415041403143ba87b381b354b1b051b341b731))).map Grid.toRows)
private def box19941_28_gram336_run0 : Option (Grid 12) := box19941_28_gram336_run0Rows.map Grid.ofRows
private theorem box19941_28_gram336_run0_eq : (box19941_28_gram335_left.bind (run row19941Orientation.signs 32 0x653263206052653250b1b073b341632043ba70b3b0736052b34143ba6571b34150414031612043ba6052708165714351b3415041403143ba87b381b354b1b051b341b731)) = box19941_28_gram336_run0 := by decide +kernel

private def box19941_28_gram336_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram336_run0.bind (run row19941Orientation.signs 2 0x65326320))).map Grid.toRows)
private def box19941_28_gram336_run32 : Option (Grid 12) := box19941_28_gram336_run32Rows.map Grid.ofRows
private theorem box19941_28_gram336_run32_eq : (box19941_28_gram336_run0.bind (run row19941Orientation.signs 2 0x65326320)) = box19941_28_gram336_run32 := by decide +kernel

private theorem box19941_28_gram336_run : box19941_28_gram335_left.bind (run row19941Orientation.signs 34 0x653263206052653250b1b073b341632043ba70b3b0736052b34143ba6571b34150414031612043ba6052708165714351b3415041403143ba87b381b354b1b051b341b731) = box19941_28_gram336_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x653263206052653250b1b073b341632043ba70b3b0736052b34143ba6571b34150414031612043ba6052708165714351b3415041403143ba87b381b354b1b051b341b731 box19941_28_gram336_run0_eq (box19941_28_gram336_run32_eq)

private def box19941_28_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram336_run32 0 0 4 11 (62597051295646) false).map Grid.toRows)
private def box19941_28_gram336_left : Option (Grid 12) := box19941_28_gram336_leftRows.map Grid.ofRows
private theorem box19941_28_gram336_left_eq : splitChild? row19941Orientation.signs box19941_28_gram336_run32 0 0 4 11 (62597051295646) false = box19941_28_gram336_left := by decide +kernel

private def box19941_28_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram336_run32 0 0 4 11 (62597051295646) true).map Grid.toRows)
private def box19941_28_gram336_right : Option (Grid 12) := box19941_28_gram336_rightRows.map Grid.ofRows
private theorem box19941_28_gram336_right_eq : splitChild? row19941Orientation.signs box19941_28_gram336_run32 0 0 4 11 (62597051295646) true = box19941_28_gram336_right := by decide +kernel

private def box19941_28_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram336_left.bind (run row19941Orientation.signs 32 0xb2a3a263a653b253a25353626532b341534163a032a060a3a263a063a653a253605265325041403163b0b6306320321043bab6a760b4a0b3a263215360526532b671b3415341b04150414031a630213063206120321043ba60b4215360526532b671b341a3415341b0415041403164b0213063206120321043bab6a7a0b3a653215360524351a051b341a34153415041403143baa5b4a1b454b1b341))).map Grid.toRows)
private def box19941_28_gram337_run0 : Option (Grid 12) := box19941_28_gram337_run0Rows.map Grid.ofRows
private theorem box19941_28_gram337_run0_eq : (box19941_28_gram336_left.bind (run row19941Orientation.signs 32 0xb2a3a263a653b253a25353626532b341534163a032a060a3a263a063a653a253605265325041403163b0b6306320321043bab6a760b4a0b3a263215360526532b671b3415341b04150414031a630213063206120321043ba60b4215360526532b671b341a3415341b0415041403164b0213063206120321043bab6a7a0b3a653215360524351a051b341a34153415041403143baa5b4a1b454b1b341)) = box19941_28_gram337_run0 := by decide +kernel

private def box19941_28_gram337_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram337_run0.bind (run row19941Orientation.signs 32 0xb2a3a263a653b253a25353626532b341534163a032a060a3a263a063a653a253605265325041403163b0b6306320321043bab6a760b4a0b3a263215360526532b671b3415341b04150414031a630213063206120321043ba60b42153))).map Grid.toRows)
private def box19941_28_gram337_run32 : Option (Grid 12) := box19941_28_gram337_run32Rows.map Grid.ofRows
private theorem box19941_28_gram337_run32_eq : (box19941_28_gram337_run0.bind (run row19941Orientation.signs 32 0xb2a3a263a653b253a25353626532b341534163a032a060a3a263a063a653a253605265325041403163b0b6306320321043bab6a760b4a0b3a263215360526532b671b3415341b04150414031a630213063206120321043ba60b42153)) = box19941_28_gram337_run32 := by decide +kernel

private def box19941_28_gram337_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram337_run32.bind (run row19941Orientation.signs 14 0xb2a3a263a653b253a25353626532b341534163a032a060a3a263a063))).map Grid.toRows)
private def box19941_28_gram337_run64 : Option (Grid 12) := box19941_28_gram337_run64Rows.map Grid.ofRows
private theorem box19941_28_gram337_run64_eq : (box19941_28_gram337_run32.bind (run row19941Orientation.signs 14 0xb2a3a263a653b253a25353626532b341534163a032a060a3a263a063)) = box19941_28_gram337_run64 := by decide +kernel

private theorem box19941_28_gram337_run : box19941_28_gram336_left.bind (run row19941Orientation.signs 78 0xb2a3a263a653b253a25353626532b341534163a032a060a3a263a063a653a253605265325041403163b0b6306320321043bab6a760b4a0b3a263215360526532b671b3415341b04150414031a630213063206120321043ba60b4215360526532b671b341a3415341b0415041403164b0213063206120321043bab6a7a0b3a653215360524351a051b341a34153415041403143baa5b4a1b454b1b341) = box19941_28_gram337_run64 :=
  run_from_eq row19941Orientation.signs 32 46 0xb2a3a263a653b253a25353626532b341534163a032a060a3a263a063a653a253605265325041403163b0b6306320321043bab6a760b4a0b3a263215360526532b671b3415341b04150414031a630213063206120321043ba60b4215360526532b671b341a3415341b0415041403164b0213063206120321043bab6a7a0b3a653215360524351a051b341a34153415041403143baa5b4a1b454b1b341 box19941_28_gram337_run0_eq (run_from_eq row19941Orientation.signs 32 14 0xb2a3a263a653b253a25353626532b341534163a032a060a3a263a063a653a253605265325041403163b0b6306320321043bab6a760b4a0b3a263215360526532b671b3415341b04150414031a630213063206120321043ba60b42153 box19941_28_gram337_run32_eq (box19941_28_gram337_run64_eq))

def box19941_28_gram337 : Tree 12 := .close 78 0xb2a3a263a653b253a25353626532b341534163a032a060a3a263a063a653a253605265325041403163b0b6306320321043bab6a760b4a0b3a263215360526532b671b3415341b04150414031a630213063206120321043ba60b4215360526532b671b341a3415341b0415041403164b0213063206120321043bab6a7a0b3a653215360524351a051b341a34153415041403143baa5b4a1b454b1b341
private theorem box19941_28_gram337_checked : box19941_28_gram337.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram336_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram337_run (by decide +kernel)

private def box19941_28_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram336_right.bind (run row19941Orientation.signs 32 0x215361526532b671213063203210215361526532213063203210215321303210b6a7215384b021303210807321536052504140312130321043ba87b3b0732153b34153412130321043bab34143bab251b3412130321043ba2153b34153412130321043baa65321534351a051b341a341534143ba71baa5b4a1b454b1b341))).map Grid.toRows)
private def box19941_28_gram338_run0 : Option (Grid 12) := box19941_28_gram338_run0Rows.map Grid.ofRows
private theorem box19941_28_gram338_run0_eq : (box19941_28_gram336_right.bind (run row19941Orientation.signs 32 0x215361526532b671213063203210215361526532213063203210215321303210b6a7215384b021303210807321536052504140312130321043ba87b3b0732153b34153412130321043bab34143bab251b3412130321043ba2153b34153412130321043baa65321534351a051b341a341534143ba71baa5b4a1b454b1b341)) = box19941_28_gram338_run0 := by decide +kernel

private def box19941_28_gram338_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram338_run0.bind (run row19941Orientation.signs 31 0x215361526532b671213063203210215361526532213063203210215321303210b6a7215384b021303210807321536052504140312130321043ba87b3b073))).map Grid.toRows)
private def box19941_28_gram338_run32 : Option (Grid 12) := box19941_28_gram338_run32Rows.map Grid.ofRows
private theorem box19941_28_gram338_run32_eq : (box19941_28_gram338_run0.bind (run row19941Orientation.signs 31 0x215361526532b671213063203210215361526532213063203210215321303210b6a7215384b021303210807321536052504140312130321043ba87b3b073)) = box19941_28_gram338_run32 := by decide +kernel

private theorem box19941_28_gram338_run : box19941_28_gram336_right.bind (run row19941Orientation.signs 63 0x215361526532b671213063203210215361526532213063203210215321303210b6a7215384b021303210807321536052504140312130321043ba87b3b0732153b34153412130321043bab34143bab251b3412130321043ba2153b34153412130321043baa65321534351a051b341a341534143ba71baa5b4a1b454b1b341) = box19941_28_gram338_run32 :=
  run_from_eq row19941Orientation.signs 32 31 0x215361526532b671213063203210215361526532213063203210215321303210b6a7215384b021303210807321536052504140312130321043ba87b3b0732153b34153412130321043bab34143bab251b3412130321043ba2153b34153412130321043baa65321534351a051b341a341534143ba71baa5b4a1b454b1b341 box19941_28_gram338_run0_eq (box19941_28_gram338_run32_eq)

private def box19941_28_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram338_run32 0 0 3 11 (-102874142555700) false).map Grid.toRows)
private def box19941_28_gram338_left : Option (Grid 12) := box19941_28_gram338_leftRows.map Grid.ofRows
private theorem box19941_28_gram338_left_eq : splitChild? row19941Orientation.signs box19941_28_gram338_run32 0 0 3 11 (-102874142555700) false = box19941_28_gram338_left := by decide +kernel

private def box19941_28_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram338_run32 0 0 3 11 (-102874142555700) true).map Grid.toRows)
private def box19941_28_gram338_right : Option (Grid 12) := box19941_28_gram338_rightRows.map Grid.ofRows
private theorem box19941_28_gram338_right_eq : splitChild? row19941Orientation.signs box19941_28_gram338_run32 0 0 3 11 (-102874142555700) true = box19941_28_gram338_right := by decide +kernel

private def box19941_28_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram338_left.bind (run row19941Orientation.signs 32 0x84b08490409880948073b0639062605292b19081b3415041403184b063b0b9802130321043bab6a7907660b4b974917487b370b3b0738073a653b25321536052b63243b197816381b341a341534190415041403164b021306120321074ba43bab6a761b460b4918487b381b3b073b2532153a3b143b1b671b731b03164b021303210))).map Grid.toRows)
private def box19941_28_gram339_run0 : Option (Grid 12) := box19941_28_gram339_run0Rows.map Grid.ofRows
private theorem box19941_28_gram339_run0_eq : (box19941_28_gram338_left.bind (run row19941Orientation.signs 32 0x84b08490409880948073b0639062605292b19081b3415041403184b063b0b9802130321043bab6a7907660b4b974917487b370b3b0738073a653b25321536052b63243b197816381b341a341534190415041403164b021306120321074ba43bab6a761b460b4918487b381b3b073b2532153a3b143b1b671b731b03164b021303210)) = box19941_28_gram339_run0 := by decide +kernel

private def box19941_28_gram339_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram339_run0.bind (run row19941Orientation.signs 32 0x84b08490409880948073b0639062605292b19081b3415041403184b063b0b9802130321043bab6a7907660b4b974917487b370b3b0738073a653b25321536052b632))).map Grid.toRows)
private def box19941_28_gram339_run32 : Option (Grid 12) := box19941_28_gram339_run32Rows.map Grid.ofRows
private theorem box19941_28_gram339_run32_eq : (box19941_28_gram339_run0.bind (run row19941Orientation.signs 32 0x84b08490409880948073b0639062605292b19081b3415041403184b063b0b9802130321043bab6a7907660b4b974917487b370b3b0738073a653b25321536052b632)) = box19941_28_gram339_run32 := by decide +kernel

private def box19941_28_gram339_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram339_run32.bind (run row19941Orientation.signs 1 0x84b0))).map Grid.toRows)
private def box19941_28_gram339_run64 : Option (Grid 12) := box19941_28_gram339_run64Rows.map Grid.ofRows
private theorem box19941_28_gram339_run64_eq : (box19941_28_gram339_run32.bind (run row19941Orientation.signs 1 0x84b0)) = box19941_28_gram339_run64 := by decide +kernel

private theorem box19941_28_gram339_run : box19941_28_gram338_left.bind (run row19941Orientation.signs 65 0x84b08490409880948073b0639062605292b19081b3415041403184b063b0b9802130321043bab6a7907660b4b974917487b370b3b0738073a653b25321536052b63243b197816381b341a341534190415041403164b021306120321074ba43bab6a761b460b4918487b381b3b073b2532153a3b143b1b671b731b03164b021303210) = box19941_28_gram339_run64 :=
  run_from_eq row19941Orientation.signs 32 33 0x84b08490409880948073b0639062605292b19081b3415041403184b063b0b9802130321043bab6a7907660b4b974917487b370b3b0738073a653b25321536052b63243b197816381b341a341534190415041403164b021306120321074ba43bab6a761b460b4918487b381b3b073b2532153a3b143b1b671b731b03164b021303210 box19941_28_gram339_run0_eq (run_from_eq row19941Orientation.signs 32 1 0x84b08490409880948073b0639062605292b19081b3415041403184b063b0b9802130321043bab6a7907660b4b974917487b370b3b0738073a653b25321536052b632 box19941_28_gram339_run32_eq (box19941_28_gram339_run64_eq))

def box19941_28_gram339 : Tree 12 := .close 65 0x84b08490409880948073b0639062605292b19081b3415041403184b063b0b9802130321043bab6a7907660b4b974917487b370b3b0738073a653b25321536052b63243b197816381b341a341534190415041403164b021306120321074ba43bab6a761b460b4918487b381b3b073b2532153a3b143b1b671b731b03164b021303210
private theorem box19941_28_gram339_checked : box19941_28_gram339.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram338_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram339_run (by decide +kernel)

private def box19941_28_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram338_right.bind (run row19941Orientation.signs 32 0xa36263b03210a2b360b3b253a25321535362b63263203210b6a7a27621b5a5b372b3b2535362b671a630213063206120321021b560b4b25353412130321043ba21b5b073b253))).map Grid.toRows)
private def box19941_28_gram340_run0 : Option (Grid 12) := box19941_28_gram340_run0Rows.map Grid.ofRows
private theorem box19941_28_gram340_run0_eq : (box19941_28_gram338_right.bind (run row19941Orientation.signs 32 0xa36263b03210a2b360b3b253a25321535362b63263203210b6a7a27621b5a5b372b3b2535362b671a630213063206120321021b560b4b25353412130321043ba21b5b073b253)) = box19941_28_gram340_run0 := by decide +kernel

private def box19941_28_gram340_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram340_run0.bind (run row19941Orientation.signs 3 0xa36263b03210))).map Grid.toRows)
private def box19941_28_gram340_run32 : Option (Grid 12) := box19941_28_gram340_run32Rows.map Grid.ofRows
private theorem box19941_28_gram340_run32_eq : (box19941_28_gram340_run0.bind (run row19941Orientation.signs 3 0xa36263b03210)) = box19941_28_gram340_run32 := by decide +kernel

private theorem box19941_28_gram340_run : box19941_28_gram338_right.bind (run row19941Orientation.signs 35 0xa36263b03210a2b360b3b253a25321535362b63263203210b6a7a27621b5a5b372b3b2535362b671a630213063206120321021b560b4b25353412130321043ba21b5b073b253) = box19941_28_gram340_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0xa36263b03210a2b360b3b253a25321535362b63263203210b6a7a27621b5a5b372b3b2535362b671a630213063206120321021b560b4b25353412130321043ba21b5b073b253 box19941_28_gram340_run0_eq (box19941_28_gram340_run32_eq)

def box19941_28_gram340 : Tree 12 := .close 35 0xa36263b03210a2b360b3b253a25321535362b63263203210b6a7a27621b5a5b372b3b2535362b671a630213063206120321021b560b4b25353412130321043ba21b5b073b253
private theorem box19941_28_gram340_checked : box19941_28_gram340.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram338_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram340_run (by decide +kernel)

def box19941_28_gram338 : Tree 12 := .split 63 0x215361526532b671213063203210215361526532213063203210215321303210b6a7215384b021303210807321536052504140312130321043ba87b3b0732153b34153412130321043bab34143bab251b3412130321043ba2153b34153412130321043baa65321534351a051b341a341534143ba71baa5b4a1b454b1b341 3 11 (-102874142555700) box19941_28_gram339 box19941_28_gram340
private theorem box19941_28_gram338_checked : box19941_28_gram338.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram336_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram338_run box19941_28_gram338_left_eq box19941_28_gram338_right_eq box19941_28_gram339_checked box19941_28_gram340_checked

def box19941_28_gram336 : Tree 12 := .split 34 0x653263206052653250b1b073b341632043ba70b3b0736052b34143ba6571b34150414031612043ba6052708165714351b3415041403143ba87b381b354b1b051b341b731 4 11 (62597051295646) box19941_28_gram337 box19941_28_gram338
private theorem box19941_28_gram336_checked : box19941_28_gram336.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram335_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram336_run box19941_28_gram336_left_eq box19941_28_gram336_right_eq box19941_28_gram337_checked box19941_28_gram338_checked

private def box19941_28_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram335_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_28_gram341_run0 : Option (Grid 12) := box19941_28_gram341_run0Rows.map Grid.ofRows
private theorem box19941_28_gram341_run0_eq : (box19941_28_gram335_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_28_gram341_run0 := by decide +kernel

private theorem box19941_28_gram341_run : box19941_28_gram335_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_28_gram341_run0 :=
  box19941_28_gram341_run0_eq

def box19941_28_gram341 : Tree 12 := .close 1 0xb031
private theorem box19941_28_gram341_checked : box19941_28_gram341.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram335_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram341_run (by decide +kernel)

def box19941_28_gram335 : Tree 12 := .split 1 0x43ba 1 11 (107688636678228) box19941_28_gram336 box19941_28_gram341
private theorem box19941_28_gram335_checked : box19941_28_gram335.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram333_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram335_run box19941_28_gram335_left_eq box19941_28_gram335_right_eq box19941_28_gram336_checked box19941_28_gram341_checked

def box19941_28_gram333 : Tree 12 := .split 0 0x0 4 11 (51324154950001) box19941_28_gram334 box19941_28_gram335
private theorem box19941_28_gram333_checked : box19941_28_gram333.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram332_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram333_run box19941_28_gram333_left_eq box19941_28_gram333_right_eq box19941_28_gram334_checked box19941_28_gram335_checked

private def box19941_28_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram332_right.bind (run row19941Orientation.signs 23 0xb2532130321021b521303210b2532130321021b5a5b3b253a5322130321021b5a2b3b25321303210a2b521b5b253))).map Grid.toRows)
private def box19941_28_gram342_run0 : Option (Grid 12) := box19941_28_gram342_run0Rows.map Grid.ofRows
private theorem box19941_28_gram342_run0_eq : (box19941_28_gram332_right.bind (run row19941Orientation.signs 23 0xb2532130321021b521303210b2532130321021b5a5b3b253a5322130321021b5a2b3b25321303210a2b521b5b253)) = box19941_28_gram342_run0 := by decide +kernel

private theorem box19941_28_gram342_run : box19941_28_gram332_right.bind (run row19941Orientation.signs 23 0xb2532130321021b521303210b2532130321021b5a5b3b253a5322130321021b5a2b3b25321303210a2b521b5b253) = box19941_28_gram342_run0 :=
  box19941_28_gram342_run0_eq

private def box19941_28_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram342_run0 0 0 4 11 (51324154950001) false).map Grid.toRows)
private def box19941_28_gram342_left : Option (Grid 12) := box19941_28_gram342_leftRows.map Grid.ofRows
private theorem box19941_28_gram342_left_eq : splitChild? row19941Orientation.signs box19941_28_gram342_run0 0 0 4 11 (51324154950001) false = box19941_28_gram342_left := by decide +kernel

private def box19941_28_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram342_run0 0 0 4 11 (51324154950001) true).map Grid.toRows)
private def box19941_28_gram342_right : Option (Grid 12) := box19941_28_gram342_rightRows.map Grid.ofRows
private theorem box19941_28_gram342_right_eq : splitChild? row19941Orientation.signs box19941_28_gram342_run0 0 0 4 11 (51324154950001) true = box19941_28_gram342_right := by decide +kernel

private def box19941_28_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram342_left.bind (run row19941Orientation.signs 6 0xa143a351435154ba43baa1b4))).map Grid.toRows)
private def box19941_28_gram343_run0 : Option (Grid 12) := box19941_28_gram343_run0Rows.map Grid.ofRows
private theorem box19941_28_gram343_run0_eq : (box19941_28_gram342_left.bind (run row19941Orientation.signs 6 0xa143a351435154ba43baa1b4)) = box19941_28_gram343_run0 := by decide +kernel

private theorem box19941_28_gram343_run : box19941_28_gram342_left.bind (run row19941Orientation.signs 6 0xa143a351435154ba43baa1b4) = box19941_28_gram343_run0 :=
  box19941_28_gram343_run0_eq

def box19941_28_gram343 : Tree 12 := .close 6 0xa143a351435154ba43baa1b4
private theorem box19941_28_gram343_checked : box19941_28_gram343.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram342_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram343_run (by decide +kernel)

private def box19941_28_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram342_right.bind (run row19941Orientation.signs 8 0x657140317430435175ba43baa5b454b1))).map Grid.toRows)
private def box19941_28_gram344_run0 : Option (Grid 12) := box19941_28_gram344_run0Rows.map Grid.ofRows
private theorem box19941_28_gram344_run0_eq : (box19941_28_gram342_right.bind (run row19941Orientation.signs 8 0x657140317430435175ba43baa5b454b1)) = box19941_28_gram344_run0 := by decide +kernel

private theorem box19941_28_gram344_run : box19941_28_gram342_right.bind (run row19941Orientation.signs 8 0x657140317430435175ba43baa5b454b1) = box19941_28_gram344_run0 :=
  box19941_28_gram344_run0_eq

private def box19941_28_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram344_run0 0 0 1 11 (107688636678228) false).map Grid.toRows)
private def box19941_28_gram344_left : Option (Grid 12) := box19941_28_gram344_leftRows.map Grid.ofRows
private theorem box19941_28_gram344_left_eq : splitChild? row19941Orientation.signs box19941_28_gram344_run0 0 0 1 11 (107688636678228) false = box19941_28_gram344_left := by decide +kernel

private def box19941_28_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram344_run0 0 0 1 11 (107688636678228) true).map Grid.toRows)
private def box19941_28_gram344_right : Option (Grid 12) := box19941_28_gram344_rightRows.map Grid.ofRows
private theorem box19941_28_gram344_right_eq : splitChild? row19941Orientation.signs box19941_28_gram344_run0 0 0 1 11 (107688636678228) true = box19941_28_gram344_right := by decide +kernel

private def box19941_28_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram344_left.bind (run row19941Orientation.signs 32 0xb38663a5a675a5b3b653a6535362b6326532a5b1b671a351b251b3417531213063206120321075baa1b521b5b754a5b37453b2535362605265326032a5b143515341504121306320321075baa1b521b5a5b4a1b4b75454b1))).map Grid.toRows)
private def box19941_28_gram345_run0 : Option (Grid 12) := box19941_28_gram345_run0Rows.map Grid.ofRows
private theorem box19941_28_gram345_run0_eq : (box19941_28_gram344_left.bind (run row19941Orientation.signs 32 0xb38663a5a675a5b3b653a6535362b6326532a5b1b671a351b251b3417531213063206120321075baa1b521b5b754a5b37453b2535362605265326032a5b143515341504121306320321075baa1b521b5a5b4a1b4b75454b1)) = box19941_28_gram345_run0 := by decide +kernel

private def box19941_28_gram345_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram345_run0.bind (run row19941Orientation.signs 12 0xb38663a5a675a5b3b653a6535362b6326532a5b1b671a351))).map Grid.toRows)
private def box19941_28_gram345_run32 : Option (Grid 12) := box19941_28_gram345_run32Rows.map Grid.ofRows
private theorem box19941_28_gram345_run32_eq : (box19941_28_gram345_run0.bind (run row19941Orientation.signs 12 0xb38663a5a675a5b3b653a6535362b6326532a5b1b671a351)) = box19941_28_gram345_run32 := by decide +kernel

private theorem box19941_28_gram345_run : box19941_28_gram344_left.bind (run row19941Orientation.signs 44 0xb38663a5a675a5b3b653a6535362b6326532a5b1b671a351b251b3417531213063206120321075baa1b521b5b754a5b37453b2535362605265326032a5b143515341504121306320321075baa1b521b5a5b4a1b4b75454b1) = box19941_28_gram345_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0xb38663a5a675a5b3b653a6535362b6326532a5b1b671a351b251b3417531213063206120321075baa1b521b5b754a5b37453b2535362605265326032a5b143515341504121306320321075baa1b521b5a5b4a1b4b75454b1 box19941_28_gram345_run0_eq (box19941_28_gram345_run32_eq)

def box19941_28_gram345 : Tree 12 := .close 44 0xb38663a5a675a5b3b653a6535362b6326532a5b1b671a351b251b3417531213063206120321075baa1b521b5b754a5b37453b2535362605265326032a5b143515341504121306320321075baa1b521b5a5b4a1b4b75454b1
private theorem box19941_28_gram345_checked : box19941_28_gram345.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram344_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram345_run (by decide +kernel)

private def box19941_28_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram344_right.bind (run row19941Orientation.signs 32 0x206565b360b3b6a3a362653263b063b8b63263203210b6a721b5a2536052a6326532b730213063203210a653b253a25360526532a341b0415041403121306320321021b570b4b754a5b37453b25343515341a5b4a1b4605254b150b1b051b041))).map Grid.toRows)
private def box19941_28_gram346_run0 : Option (Grid 12) := box19941_28_gram346_run0Rows.map Grid.ofRows
private theorem box19941_28_gram346_run0_eq : (box19941_28_gram344_right.bind (run row19941Orientation.signs 32 0x206565b360b3b6a3a362653263b063b8b63263203210b6a721b5a2536052a6326532b730213063203210a653b253a25360526532a341b0415041403121306320321021b570b4b754a5b37453b25343515341a5b4a1b4605254b150b1b051b041)) = box19941_28_gram346_run0 := by decide +kernel

private def box19941_28_gram346_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram346_run0.bind (run row19941Orientation.signs 16 0x206565b360b3b6a3a362653263b063b8b63263203210b6a721b5a2536052a632))).map Grid.toRows)
private def box19941_28_gram346_run32 : Option (Grid 12) := box19941_28_gram346_run32Rows.map Grid.ofRows
private theorem box19941_28_gram346_run32_eq : (box19941_28_gram346_run0.bind (run row19941Orientation.signs 16 0x206565b360b3b6a3a362653263b063b8b63263203210b6a721b5a2536052a632)) = box19941_28_gram346_run32 := by decide +kernel

private theorem box19941_28_gram346_run : box19941_28_gram344_right.bind (run row19941Orientation.signs 48 0x206565b360b3b6a3a362653263b063b8b63263203210b6a721b5a2536052a6326532b730213063203210a653b253a25360526532a341b0415041403121306320321021b570b4b754a5b37453b25343515341a5b4a1b4605254b150b1b051b041) = box19941_28_gram346_run32 :=
  run_from_eq row19941Orientation.signs 32 16 0x206565b360b3b6a3a362653263b063b8b63263203210b6a721b5a2536052a6326532b730213063203210a653b253a25360526532a341b0415041403121306320321021b570b4b754a5b37453b25343515341a5b4a1b4605254b150b1b051b041 box19941_28_gram346_run0_eq (box19941_28_gram346_run32_eq)

def box19941_28_gram346 : Tree 12 := .close 48 0x206565b360b3b6a3a362653263b063b8b63263203210b6a721b5a2536052a6326532b730213063203210a653b253a25360526532a341b0415041403121306320321021b570b4b754a5b37453b25343515341a5b4a1b4605254b150b1b051b041
private theorem box19941_28_gram346_checked : box19941_28_gram346.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram344_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram346_run (by decide +kernel)

def box19941_28_gram344 : Tree 12 := .split 8 0x657140317430435175ba43baa5b454b1 1 11 (107688636678228) box19941_28_gram345 box19941_28_gram346
private theorem box19941_28_gram344_checked : box19941_28_gram344.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram342_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram344_run box19941_28_gram344_left_eq box19941_28_gram344_right_eq box19941_28_gram345_checked box19941_28_gram346_checked

def box19941_28_gram342 : Tree 12 := .split 23 0xb2532130321021b521303210b2532130321021b5a5b3b253a5322130321021b5a2b3b25321303210a2b521b5b253 4 11 (51324154950001) box19941_28_gram343 box19941_28_gram344
private theorem box19941_28_gram342_checked : box19941_28_gram342.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram332_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram342_run box19941_28_gram342_left_eq box19941_28_gram342_right_eq box19941_28_gram343_checked box19941_28_gram344_checked

def box19941_28_gram332 : Tree 12 := .split 6 0xa3414351a1b454b1b251b731 3 11 (-96415740332584) box19941_28_gram333 box19941_28_gram342
theorem box19941_28_gram332_checked : box19941_28_gram332.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram272_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram332_run box19941_28_gram332_left_eq box19941_28_gram332_right_eq box19941_28_gram333_checked box19941_28_gram342_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
