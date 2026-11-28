module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

/-! # Gram checks for row 19941 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_30_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram306_right.bind (run row19941Orientation.signs 3 0x435154b1b251))).map Grid.toRows)
private def box19941_30_gram382_run0 : Option (Grid 12) := box19941_30_gram382_run0Rows.map Grid.ofRows
private theorem box19941_30_gram382_run0_eq : (box19941_30_gram306_right.bind (run row19941Orientation.signs 3 0x435154b1b251)) = box19941_30_gram382_run0 := by decide +kernel

private theorem box19941_30_gram382_run : box19941_30_gram306_right.bind (run row19941Orientation.signs 3 0x435154b1b251) = box19941_30_gram382_run0 :=
  box19941_30_gram382_run0_eq

private def box19941_30_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram382_run0 0 0 3 11 (-97240534856991) false).map Grid.toRows)
private def box19941_30_gram382_left : Option (Grid 12) := box19941_30_gram382_leftRows.map Grid.ofRows
private theorem box19941_30_gram382_left_eq : splitChild? row19941Orientation.signs box19941_30_gram382_run0 0 0 3 11 (-97240534856991) false = box19941_30_gram382_left := by decide +kernel

private def box19941_30_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram382_run0 0 0 3 11 (-97240534856991) true).map Grid.toRows)
private def box19941_30_gram382_right : Option (Grid 12) := box19941_30_gram382_rightRows.map Grid.ofRows
private theorem box19941_30_gram382_right_eq : splitChild? row19941Orientation.signs box19941_30_gram382_run0 0 0 3 11 (-97240534856991) true = box19941_30_gram382_right := by decide +kernel

private def box19941_30_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram382_left.bind (run row19941Orientation.signs 2 0xa1b3b731))).map Grid.toRows)
private def box19941_30_gram383_run0 : Option (Grid 12) := box19941_30_gram383_run0Rows.map Grid.ofRows
private theorem box19941_30_gram383_run0_eq : (box19941_30_gram382_left.bind (run row19941Orientation.signs 2 0xa1b3b731)) = box19941_30_gram383_run0 := by decide +kernel

private theorem box19941_30_gram383_run : box19941_30_gram382_left.bind (run row19941Orientation.signs 2 0xa1b3b731) = box19941_30_gram383_run0 :=
  box19941_30_gram383_run0_eq

private def box19941_30_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram383_run0 0 0 4 11 (52331092921398) false).map Grid.toRows)
private def box19941_30_gram383_left : Option (Grid 12) := box19941_30_gram383_leftRows.map Grid.ofRows
private theorem box19941_30_gram383_left_eq : splitChild? row19941Orientation.signs box19941_30_gram383_run0 0 0 4 11 (52331092921398) false = box19941_30_gram383_left := by decide +kernel

private def box19941_30_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram383_run0 0 0 4 11 (52331092921398) true).map Grid.toRows)
private def box19941_30_gram383_right : Option (Grid 12) := box19941_30_gram383_rightRows.map Grid.ofRows
private theorem box19941_30_gram383_right_eq : splitChild? row19941Orientation.signs box19941_30_gram383_run0 0 0 4 11 (52331092921398) true = box19941_30_gram383_right := by decide +kernel

private def box19941_30_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram383_left.bind (run row19941Orientation.signs 31 0x543154ba53ba43bab4a5b3a5a5b353626532b34154316520321053ba43ba63b8b6a763a7b7a32153a5b1b341a34153415041a531403143baa1b454b143b1))).map Grid.toRows)
private def box19941_30_gram384_run0 : Option (Grid 12) := box19941_30_gram384_run0Rows.map Grid.ofRows
private theorem box19941_30_gram384_run0_eq : (box19941_30_gram383_left.bind (run row19941Orientation.signs 31 0x543154ba53ba43bab4a5b3a5a5b353626532b34154316520321053ba43ba63b8b6a763a7b7a32153a5b1b341a34153415041a531403143baa1b454b143b1)) = box19941_30_gram384_run0 := by decide +kernel

private theorem box19941_30_gram384_run : box19941_30_gram383_left.bind (run row19941Orientation.signs 31 0x543154ba53ba43bab4a5b3a5a5b353626532b34154316520321053ba43ba63b8b6a763a7b7a32153a5b1b341a34153415041a531403143baa1b454b143b1) = box19941_30_gram384_run0 :=
  box19941_30_gram384_run0_eq

def box19941_30_gram384 : Tree 12 := .close 31 0x543154ba53ba43bab4a5b3a5a5b353626532b34154316520321053ba43ba63b8b6a763a7b7a32153a5b1b341a34153415041a531403143baa1b454b143b1
private theorem box19941_30_gram384_checked : box19941_30_gram384.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram383_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram384_run (by decide +kernel)

private def box19941_30_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram383_right.bind (run row19941Orientation.signs 8 0xb07361537081b34187b381b3a2b5a5b4))).map Grid.toRows)
private def box19941_30_gram385_run0 : Option (Grid 12) := box19941_30_gram385_run0Rows.map Grid.ofRows
private theorem box19941_30_gram385_run0_eq : (box19941_30_gram383_right.bind (run row19941Orientation.signs 8 0xb07361537081b34187b381b3a2b5a5b4)) = box19941_30_gram385_run0 := by decide +kernel

private theorem box19941_30_gram385_run : box19941_30_gram383_right.bind (run row19941Orientation.signs 8 0xb07361537081b34187b381b3a2b5a5b4) = box19941_30_gram385_run0 :=
  box19941_30_gram385_run0_eq

private def box19941_30_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram385_run0 0 0 1 11 (108467895340888) false).map Grid.toRows)
private def box19941_30_gram385_left : Option (Grid 12) := box19941_30_gram385_leftRows.map Grid.ofRows
private theorem box19941_30_gram385_left_eq : splitChild? row19941Orientation.signs box19941_30_gram385_run0 0 0 1 11 (108467895340888) false = box19941_30_gram385_left := by decide +kernel

private def box19941_30_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram385_run0 0 0 1 11 (108467895340888) true).map Grid.toRows)
private def box19941_30_gram385_right : Option (Grid 12) := box19941_30_gram385_rightRows.map Grid.ofRows
private theorem box19941_30_gram385_right_eq : splitChild? row19941Orientation.signs box19941_30_gram385_run0 0 0 1 11 (108467895340888) true = box19941_30_gram385_right := by decide +kernel

private def box19941_30_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram385_left.bind (run row19941Orientation.signs 26 0xb6a7a65365326320605265325041403163b8b671b341a34143ba65714351b341612043baa5b4a1b4605254b150b16571b051b731))).map Grid.toRows)
private def box19941_30_gram386_run0 : Option (Grid 12) := box19941_30_gram386_run0Rows.map Grid.ofRows
private theorem box19941_30_gram386_run0_eq : (box19941_30_gram385_left.bind (run row19941Orientation.signs 26 0xb6a7a65365326320605265325041403163b8b671b341a34143ba65714351b341612043baa5b4a1b4605254b150b16571b051b731)) = box19941_30_gram386_run0 := by decide +kernel

private theorem box19941_30_gram386_run : box19941_30_gram385_left.bind (run row19941Orientation.signs 26 0xb6a7a65365326320605265325041403163b8b671b341a34143ba65714351b341612043baa5b4a1b4605254b150b16571b051b731) = box19941_30_gram386_run0 :=
  box19941_30_gram386_run0_eq

private def box19941_30_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram386_run0 0 0 4 11 (63558453405296) false).map Grid.toRows)
private def box19941_30_gram386_left : Option (Grid 12) := box19941_30_gram386_leftRows.map Grid.ofRows
private theorem box19941_30_gram386_left_eq : splitChild? row19941Orientation.signs box19941_30_gram386_run0 0 0 4 11 (63558453405296) false = box19941_30_gram386_left := by decide +kernel

private def box19941_30_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram386_run0 0 0 4 11 (63558453405296) true).map Grid.toRows)
private def box19941_30_gram386_right : Option (Grid 12) := box19941_30_gram386_rightRows.map Grid.ofRows
private theorem box19941_30_gram386_right_eq : splitChild? row19941Orientation.signs box19941_30_gram386_run0 0 0 4 11 (63558453405296) true = box19941_30_gram386_right := by decide +kernel

private def box19941_30_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram386_left.bind (run row19941Orientation.signs 32 0x6053536250626052653250b1534163b032a043ba60b4a0b3b6a3b0a3a263a063a653a25360526532b3415041403164b063b0b6306320321043bab6a760b4215360526532b671b341a3415341b0415041403164b0a630213063206120321043bab6a760b4a0b3a653215360524351a051b341a3415341b0415041403164b043baa5b4a1b454b143b1b041))).map Grid.toRows)
private def box19941_30_gram387_run0 : Option (Grid 12) := box19941_30_gram387_run0Rows.map Grid.ofRows
private theorem box19941_30_gram387_run0_eq : (box19941_30_gram386_left.bind (run row19941Orientation.signs 32 0x6053536250626052653250b1534163b032a043ba60b4a0b3b6a3b0a3a263a063a653a25360526532b3415041403164b063b0b6306320321043bab6a760b4215360526532b671b341a3415341b0415041403164b0a630213063206120321043bab6a760b4a0b3a653215360524351a051b341a3415341b0415041403164b043baa5b4a1b454b143b1b041)) = box19941_30_gram387_run0 := by decide +kernel

private def box19941_30_gram387_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram387_run0.bind (run row19941Orientation.signs 32 0x6053536250626052653250b1534163b032a043ba60b4a0b3b6a3b0a3a263a063a653a25360526532b3415041403164b063b0b6306320321043bab6a760b4215360526532b671b341a341))).map Grid.toRows)
private def box19941_30_gram387_run32 : Option (Grid 12) := box19941_30_gram387_run32Rows.map Grid.ofRows
private theorem box19941_30_gram387_run32_eq : (box19941_30_gram387_run0.bind (run row19941Orientation.signs 32 0x6053536250626052653250b1534163b032a043ba60b4a0b3b6a3b0a3a263a063a653a25360526532b3415041403164b063b0b6306320321043bab6a760b4215360526532b671b341a341)) = box19941_30_gram387_run32 := by decide +kernel

private def box19941_30_gram387_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram387_run32.bind (run row19941Orientation.signs 5 0x60535362506260526532))).map Grid.toRows)
private def box19941_30_gram387_run64 : Option (Grid 12) := box19941_30_gram387_run64Rows.map Grid.ofRows
private theorem box19941_30_gram387_run64_eq : (box19941_30_gram387_run32.bind (run row19941Orientation.signs 5 0x60535362506260526532)) = box19941_30_gram387_run64 := by decide +kernel

private theorem box19941_30_gram387_run : box19941_30_gram386_left.bind (run row19941Orientation.signs 69 0x6053536250626052653250b1534163b032a043ba60b4a0b3b6a3b0a3a263a063a653a25360526532b3415041403164b063b0b6306320321043bab6a760b4215360526532b671b341a3415341b0415041403164b0a630213063206120321043bab6a760b4a0b3a653215360524351a051b341a3415341b0415041403164b043baa5b4a1b454b143b1b041) = box19941_30_gram387_run64 :=
  run_from_eq row19941Orientation.signs 32 37 0x6053536250626052653250b1534163b032a043ba60b4a0b3b6a3b0a3a263a063a653a25360526532b3415041403164b063b0b6306320321043bab6a760b4215360526532b671b341a3415341b0415041403164b0a630213063206120321043bab6a760b4a0b3a653215360524351a051b341a3415341b0415041403164b043baa5b4a1b454b143b1b041 box19941_30_gram387_run0_eq (run_from_eq row19941Orientation.signs 32 5 0x6053536250626052653250b1534163b032a043ba60b4a0b3b6a3b0a3a263a063a653a25360526532b3415041403164b063b0b6306320321043bab6a760b4215360526532b671b341a341 box19941_30_gram387_run32_eq (box19941_30_gram387_run64_eq))

def box19941_30_gram387 : Tree 12 := .close 69 0x6053536250626052653250b1534163b032a043ba60b4a0b3b6a3b0a3a263a063a653a25360526532b3415041403164b063b0b6306320321043bab6a760b4215360526532b671b341a3415341b0415041403164b0a630213063206120321043bab6a760b4a0b3a653215360524351a051b341a3415341b0415041403164b043baa5b4a1b454b143b1b041
private theorem box19941_30_gram387_checked : box19941_30_gram387.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram386_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram387_run (by decide +kernel)

private def box19941_30_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram386_right.bind (run row19941Orientation.signs 32 0x2130321060b4a25321536052b6715341b0415041403121306120321043ba60b421536052b671b341a3415341b0415041403121306120321043bab6a7a65321534351b341534143baa5b4a1b454b1b341))).map Grid.toRows)
private def box19941_30_gram388_run0 : Option (Grid 12) := box19941_30_gram388_run0Rows.map Grid.ofRows
private theorem box19941_30_gram388_run0_eq : (box19941_30_gram386_right.bind (run row19941Orientation.signs 32 0x2130321060b4a25321536052b6715341b0415041403121306120321043ba60b421536052b671b341a3415341b0415041403121306120321043bab6a7a65321534351b341534143baa5b4a1b454b1b341)) = box19941_30_gram388_run0 := by decide +kernel

private def box19941_30_gram388_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram388_run0.bind (run row19941Orientation.signs 8 0x2130321060b4a25321536052b6715341))).map Grid.toRows)
private def box19941_30_gram388_run32 : Option (Grid 12) := box19941_30_gram388_run32Rows.map Grid.ofRows
private theorem box19941_30_gram388_run32_eq : (box19941_30_gram388_run0.bind (run row19941Orientation.signs 8 0x2130321060b4a25321536052b6715341)) = box19941_30_gram388_run32 := by decide +kernel

private theorem box19941_30_gram388_run : box19941_30_gram386_right.bind (run row19941Orientation.signs 40 0x2130321060b4a25321536052b6715341b0415041403121306120321043ba60b421536052b671b341a3415341b0415041403121306120321043bab6a7a65321534351b341534143baa5b4a1b454b1b341) = box19941_30_gram388_run32 :=
  run_from_eq row19941Orientation.signs 32 8 0x2130321060b4a25321536052b6715341b0415041403121306120321043ba60b421536052b671b341a3415341b0415041403121306120321043bab6a7a65321534351b341534143baa5b4a1b454b1b341 box19941_30_gram388_run0_eq (box19941_30_gram388_run32_eq)

private def box19941_30_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram388_run32 0 0 1 11 (102854215098939) false).map Grid.toRows)
private def box19941_30_gram388_left : Option (Grid 12) := box19941_30_gram388_leftRows.map Grid.ofRows
private theorem box19941_30_gram388_left_eq : splitChild? row19941Orientation.signs box19941_30_gram388_run32 0 0 1 11 (102854215098939) false = box19941_30_gram388_left := by decide +kernel

private def box19941_30_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram388_run32 0 0 1 11 (102854215098939) true).map Grid.toRows)
private def box19941_30_gram388_right : Option (Grid 12) := box19941_30_gram388_rightRows.map Grid.ofRows
private theorem box19941_30_gram388_right_eq : splitChild? row19941Orientation.signs box19941_30_gram388_run32 0 0 1 11 (102854215098939) true = box19941_30_gram388_right := by decide +kernel

private def box19941_30_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram388_left.bind (run row19941Orientation.signs 32 0xb6a3b653a65353626532b341534132a043ba63a5a365a263a063a653536260526532a3415041403163b0b630321021b560b4b2536052b632b6714351b251a051b341534150414031213063206120321043ba71bab6a721b5a5b4a1b460b4b253a63254b1b671b251b051b341b73164b02130632061203210))).map Grid.toRows)
private def box19941_30_gram389_run0 : Option (Grid 12) := box19941_30_gram389_run0Rows.map Grid.ofRows
private theorem box19941_30_gram389_run0_eq : (box19941_30_gram388_left.bind (run row19941Orientation.signs 32 0xb6a3b653a65353626532b341534132a043ba63a5a365a263a063a653536260526532a3415041403163b0b630321021b560b4b2536052b632b6714351b251a051b341534150414031213063206120321043ba71bab6a721b5a5b4a1b460b4b253a63254b1b671b251b051b341b73164b02130632061203210)) = box19941_30_gram389_run0 := by decide +kernel

private def box19941_30_gram389_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram389_run0.bind (run row19941Orientation.signs 28 0xb6a3b653a65353626532b341534132a043ba63a5a365a263a063a653536260526532a3415041403163b0b630321021b560b4b2536052b632))).map Grid.toRows)
private def box19941_30_gram389_run32 : Option (Grid 12) := box19941_30_gram389_run32Rows.map Grid.ofRows
private theorem box19941_30_gram389_run32_eq : (box19941_30_gram389_run0.bind (run row19941Orientation.signs 28 0xb6a3b653a65353626532b341534132a043ba63a5a365a263a063a653536260526532a3415041403163b0b630321021b560b4b2536052b632)) = box19941_30_gram389_run32 := by decide +kernel

private theorem box19941_30_gram389_run : box19941_30_gram388_left.bind (run row19941Orientation.signs 60 0xb6a3b653a65353626532b341534132a043ba63a5a365a263a063a653536260526532a3415041403163b0b630321021b560b4b2536052b632b6714351b251a051b341534150414031213063206120321043ba71bab6a721b5a5b4a1b460b4b253a63254b1b671b251b051b341b73164b02130632061203210) = box19941_30_gram389_run32 :=
  run_from_eq row19941Orientation.signs 32 28 0xb6a3b653a65353626532b341534132a043ba63a5a365a263a063a653536260526532a3415041403163b0b630321021b560b4b2536052b632b6714351b251a051b341534150414031213063206120321043ba71bab6a721b5a5b4a1b460b4b253a63254b1b671b251b051b341b73164b02130632061203210 box19941_30_gram389_run0_eq (box19941_30_gram389_run32_eq)

def box19941_30_gram389 : Tree 12 := .close 60 0xb6a3b653a65353626532b341534132a043ba63a5a365a263a063a653536260526532a3415041403163b0b630321021b560b4b2536052b632b6714351b251a051b341534150414031213063206120321043ba71bab6a721b5a5b4a1b460b4b253a63254b1b671b251b051b341b73164b02130632061203210
private theorem box19941_30_gram389_checked : box19941_30_gram389.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram388_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram389_run (by decide +kernel)

private def box19941_30_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram388_right.bind (run row19941Orientation.signs 28 0xa063a653a043a362605265325041a031403163b0b630321043ba63b8b6a721b5b253a253a632a5b154b1a3b153b143b1b671b341b731b031))).map Grid.toRows)
private def box19941_30_gram390_run0 : Option (Grid 12) := box19941_30_gram390_run0Rows.map Grid.ofRows
private theorem box19941_30_gram390_run0_eq : (box19941_30_gram388_right.bind (run row19941Orientation.signs 28 0xa063a653a043a362605265325041a031403163b0b630321043ba63b8b6a721b5b253a253a632a5b154b1a3b153b143b1b671b341b731b031)) = box19941_30_gram390_run0 := by decide +kernel

private theorem box19941_30_gram390_run : box19941_30_gram388_right.bind (run row19941Orientation.signs 28 0xa063a653a043a362605265325041a031403163b0b630321043ba63b8b6a721b5b253a253a632a5b154b1a3b153b143b1b671b341b731b031) = box19941_30_gram390_run0 :=
  box19941_30_gram390_run0_eq

def box19941_30_gram390 : Tree 12 := .close 28 0xa063a653a043a362605265325041a031403163b0b630321043ba63b8b6a721b5b253a253a632a5b154b1a3b153b143b1b671b341b731b031
private theorem box19941_30_gram390_checked : box19941_30_gram390.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram388_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram390_run (by decide +kernel)

def box19941_30_gram388 : Tree 12 := .split 40 0x2130321060b4a25321536052b6715341b0415041403121306120321043ba60b421536052b671b341a3415341b0415041403121306120321043bab6a7a65321534351b341534143baa5b4a1b454b1b341 1 11 (102854215098939) box19941_30_gram389 box19941_30_gram390
private theorem box19941_30_gram388_checked : box19941_30_gram388.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram386_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram388_run box19941_30_gram388_left_eq box19941_30_gram388_right_eq box19941_30_gram389_checked box19941_30_gram390_checked

def box19941_30_gram386 : Tree 12 := .split 26 0xb6a7a65365326320605265325041403163b8b671b341a34143ba65714351b341612043baa5b4a1b4605254b150b16571b051b731 4 11 (63558453405296) box19941_30_gram387 box19941_30_gram388
private theorem box19941_30_gram386_checked : box19941_30_gram386.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram385_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram386_run box19941_30_gram386_left_eq box19941_30_gram386_right_eq box19941_30_gram387_checked box19941_30_gram388_checked

private def box19941_30_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram385_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_30_gram391_run0 : Option (Grid 12) := box19941_30_gram391_run0Rows.map Grid.ofRows
private theorem box19941_30_gram391_run0_eq : (box19941_30_gram385_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_30_gram391_run0 := by decide +kernel

private theorem box19941_30_gram391_run : box19941_30_gram385_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_30_gram391_run0 :=
  box19941_30_gram391_run0_eq

def box19941_30_gram391 : Tree 12 := .close 1 0xb031
private theorem box19941_30_gram391_checked : box19941_30_gram391.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram385_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram391_run (by decide +kernel)

def box19941_30_gram385 : Tree 12 := .split 8 0xb07361537081b34187b381b3a2b5a5b4 1 11 (108467895340888) box19941_30_gram386 box19941_30_gram391
private theorem box19941_30_gram385_checked : box19941_30_gram385.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram383_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram385_run box19941_30_gram385_left_eq box19941_30_gram385_right_eq box19941_30_gram386_checked box19941_30_gram391_checked

def box19941_30_gram383 : Tree 12 := .split 2 0xa1b3b731 4 11 (52331092921398) box19941_30_gram384 box19941_30_gram385
private theorem box19941_30_gram383_checked : box19941_30_gram383.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram382_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram383_run box19941_30_gram383_left_eq box19941_30_gram383_right_eq box19941_30_gram384_checked box19941_30_gram385_checked

private def box19941_30_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram382_right.bind (run row19941Orientation.signs 2 0xa2b5b253))).map Grid.toRows)
private def box19941_30_gram392_run0 : Option (Grid 12) := box19941_30_gram392_run0Rows.map Grid.ofRows
private theorem box19941_30_gram392_run0_eq : (box19941_30_gram382_right.bind (run row19941Orientation.signs 2 0xa2b5b253)) = box19941_30_gram392_run0 := by decide +kernel

private theorem box19941_30_gram392_run : box19941_30_gram382_right.bind (run row19941Orientation.signs 2 0xa2b5b253) = box19941_30_gram392_run0 :=
  box19941_30_gram392_run0_eq

private def box19941_30_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram392_run0 0 0 4 11 (52331092921398) false).map Grid.toRows)
private def box19941_30_gram392_left : Option (Grid 12) := box19941_30_gram392_leftRows.map Grid.ofRows
private theorem box19941_30_gram392_left_eq : splitChild? row19941Orientation.signs box19941_30_gram392_run0 0 0 4 11 (52331092921398) false = box19941_30_gram392_left := by decide +kernel

private def box19941_30_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram392_run0 0 0 4 11 (52331092921398) true).map Grid.toRows)
private def box19941_30_gram392_right : Option (Grid 12) := box19941_30_gram392_rightRows.map Grid.ofRows
private theorem box19941_30_gram392_right_eq : splitChild? row19941Orientation.signs box19941_30_gram392_run0 0 0 4 11 (52331092921398) true = box19941_30_gram392_right := by decide +kernel

private def box19941_30_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram392_left.bind (run row19941Orientation.signs 8 0xa5b3a5b1a3415341a53143baa1b454b1))).map Grid.toRows)
private def box19941_30_gram393_run0 : Option (Grid 12) := box19941_30_gram393_run0Rows.map Grid.ofRows
private theorem box19941_30_gram393_run0_eq : (box19941_30_gram392_left.bind (run row19941Orientation.signs 8 0xa5b3a5b1a3415341a53143baa1b454b1)) = box19941_30_gram393_run0 := by decide +kernel

private theorem box19941_30_gram393_run : box19941_30_gram392_left.bind (run row19941Orientation.signs 8 0xa5b3a5b1a3415341a53143baa1b454b1) = box19941_30_gram393_run0 :=
  box19941_30_gram393_run0_eq

def box19941_30_gram393 : Tree 12 := .close 8 0xa5b3a5b1a3415341a53143baa1b454b1
private theorem box19941_30_gram393_checked : box19941_30_gram393.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram392_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram393_run (by decide +kernel)

private def box19941_30_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram392_right.bind (run row19941Orientation.signs 8 0xa054a5b3a051a341403143baa5b4a1b4))).map Grid.toRows)
private def box19941_30_gram394_run0 : Option (Grid 12) := box19941_30_gram394_run0Rows.map Grid.ofRows
private theorem box19941_30_gram394_run0_eq : (box19941_30_gram392_right.bind (run row19941Orientation.signs 8 0xa054a5b3a051a341403143baa5b4a1b4)) = box19941_30_gram394_run0 := by decide +kernel

private theorem box19941_30_gram394_run : box19941_30_gram392_right.bind (run row19941Orientation.signs 8 0xa054a5b3a051a341403143baa5b4a1b4) = box19941_30_gram394_run0 :=
  box19941_30_gram394_run0_eq

private def box19941_30_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram394_run0 0 0 1 11 (108467895340888) false).map Grid.toRows)
private def box19941_30_gram394_left : Option (Grid 12) := box19941_30_gram394_leftRows.map Grid.ofRows
private theorem box19941_30_gram394_left_eq : splitChild? row19941Orientation.signs box19941_30_gram394_run0 0 0 1 11 (108467895340888) false = box19941_30_gram394_left := by decide +kernel

private def box19941_30_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram394_run0 0 0 1 11 (108467895340888) true).map Grid.toRows)
private def box19941_30_gram394_right : Option (Grid 12) := box19941_30_gram394_rightRows.map Grid.ofRows
private theorem box19941_30_gram394_right_eq : splitChild? row19941Orientation.signs box19941_30_gram394_run0 0 0 1 11 (108467895340888) true = box19941_30_gram394_right := by decide +kernel

private def box19941_30_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram394_left.bind (run row19941Orientation.signs 32 0xa165a5b365a3a653a1536153536261526532a5b1a351213063203210a1b521b5a5b3b253536260522130321021b5b25353626532657153415041213063206120321021b554b1))).map Grid.toRows)
private def box19941_30_gram395_run0 : Option (Grid 12) := box19941_30_gram395_run0Rows.map Grid.ofRows
private theorem box19941_30_gram395_run0_eq : (box19941_30_gram394_left.bind (run row19941Orientation.signs 32 0xa165a5b365a3a653a1536153536261526532a5b1a351213063203210a1b521b5a5b3b253536260522130321021b5b25353626532657153415041213063206120321021b554b1)) = box19941_30_gram395_run0 := by decide +kernel

private def box19941_30_gram395_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram395_run0.bind (run row19941Orientation.signs 3 0xa165a5b365a3))).map Grid.toRows)
private def box19941_30_gram395_run32 : Option (Grid 12) := box19941_30_gram395_run32Rows.map Grid.ofRows
private theorem box19941_30_gram395_run32_eq : (box19941_30_gram395_run0.bind (run row19941Orientation.signs 3 0xa165a5b365a3)) = box19941_30_gram395_run32 := by decide +kernel

private theorem box19941_30_gram395_run : box19941_30_gram394_left.bind (run row19941Orientation.signs 35 0xa165a5b365a3a653a1536153536261526532a5b1a351213063203210a1b521b5a5b3b253536260522130321021b5b25353626532657153415041213063206120321021b554b1) = box19941_30_gram395_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0xa165a5b365a3a653a1536153536261526532a5b1a351213063203210a1b521b5a5b3b253536260522130321021b5b25353626532657153415041213063206120321021b554b1 box19941_30_gram395_run0_eq (box19941_30_gram395_run32_eq)

def box19941_30_gram395 : Tree 12 := .close 35 0xa165a5b365a3a653a1536153536261526532a5b1a351213063203210a1b521b5a5b3b253536260522130321021b5b25353626532657153415041213063206120321021b554b1
private theorem box19941_30_gram395_checked : box19941_30_gram395.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram394_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram395_run (by decide +kernel)

private def box19941_30_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram394_right.bind (run row19941Orientation.signs 32 0xb2a5b265b6a365a3b2a3a563a263b653a653653263b0b630b632b6a7a63060b363203210b6a760b421536052a632653263203210b6a721536052a6326532b730a63021306320321070b47453a253215360526532a341b04150414031632060524351a0515341652075baa5b4a1b4a0b354b150b1b051b041b731))).map Grid.toRows)
private def box19941_30_gram396_run0 : Option (Grid 12) := box19941_30_gram396_run0Rows.map Grid.ofRows
private theorem box19941_30_gram396_run0_eq : (box19941_30_gram394_right.bind (run row19941Orientation.signs 32 0xb2a5b265b6a365a3b2a3a563a263b653a653653263b0b630b632b6a7a63060b363203210b6a760b421536052a632653263203210b6a721536052a6326532b730a63021306320321070b47453a253215360526532a341b04150414031632060524351a0515341652075baa5b4a1b4a0b354b150b1b051b041b731)) = box19941_30_gram396_run0 := by decide +kernel

private def box19941_30_gram396_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram396_run0.bind (run row19941Orientation.signs 29 0xb2a5b265b6a365a3b2a3a563a263b653a653653263b0b630b632b6a7a63060b363203210b6a760b421536052a632653263203210b6a721536052))).map Grid.toRows)
private def box19941_30_gram396_run32 : Option (Grid 12) := box19941_30_gram396_run32Rows.map Grid.ofRows
private theorem box19941_30_gram396_run32_eq : (box19941_30_gram396_run0.bind (run row19941Orientation.signs 29 0xb2a5b265b6a365a3b2a3a563a263b653a653653263b0b630b632b6a7a63060b363203210b6a760b421536052a632653263203210b6a721536052)) = box19941_30_gram396_run32 := by decide +kernel

private theorem box19941_30_gram396_run : box19941_30_gram394_right.bind (run row19941Orientation.signs 61 0xb2a5b265b6a365a3b2a3a563a263b653a653653263b0b630b632b6a7a63060b363203210b6a760b421536052a632653263203210b6a721536052a6326532b730a63021306320321070b47453a253215360526532a341b04150414031632060524351a0515341652075baa5b4a1b4a0b354b150b1b051b041b731) = box19941_30_gram396_run32 :=
  run_from_eq row19941Orientation.signs 32 29 0xb2a5b265b6a365a3b2a3a563a263b653a653653263b0b630b632b6a7a63060b363203210b6a760b421536052a632653263203210b6a721536052a6326532b730a63021306320321070b47453a253215360526532a341b04150414031632060524351a0515341652075baa5b4a1b4a0b354b150b1b051b041b731 box19941_30_gram396_run0_eq (box19941_30_gram396_run32_eq)

def box19941_30_gram396 : Tree 12 := .close 61 0xb2a5b265b6a365a3b2a3a563a263b653a653653263b0b630b632b6a7a63060b363203210b6a760b421536052a632653263203210b6a721536052a6326532b730a63021306320321070b47453a253215360526532a341b04150414031632060524351a0515341652075baa5b4a1b4a0b354b150b1b051b041b731
private theorem box19941_30_gram396_checked : box19941_30_gram396.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram394_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram396_run (by decide +kernel)

def box19941_30_gram394 : Tree 12 := .split 8 0xa054a5b3a051a341403143baa5b4a1b4 1 11 (108467895340888) box19941_30_gram395 box19941_30_gram396
private theorem box19941_30_gram394_checked : box19941_30_gram394.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram392_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram394_run box19941_30_gram394_left_eq box19941_30_gram394_right_eq box19941_30_gram395_checked box19941_30_gram396_checked

def box19941_30_gram392 : Tree 12 := .split 2 0xa2b5b253 4 11 (52331092921398) box19941_30_gram393 box19941_30_gram394
private theorem box19941_30_gram392_checked : box19941_30_gram392.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram382_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram392_run box19941_30_gram392_left_eq box19941_30_gram392_right_eq box19941_30_gram393_checked box19941_30_gram394_checked

def box19941_30_gram382 : Tree 12 := .split 3 0x435154b1b251 3 11 (-97240534856991) box19941_30_gram383 box19941_30_gram392
theorem box19941_30_gram382_checked : box19941_30_gram382.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram306_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram382_run box19941_30_gram382_left_eq box19941_30_gram382_right_eq box19941_30_gram383_checked box19941_30_gram392_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
