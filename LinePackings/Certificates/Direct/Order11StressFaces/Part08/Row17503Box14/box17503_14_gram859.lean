module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram858_left.bind (run row17503Orientation.signs 8 0x90414031431091a4a983a3414031438170818731))).map Grid.toRows)
private def box17503_14_gram859_run0 : Option (Grid 11) := box17503_14_gram859_run0Rows.map Grid.ofRows
private theorem box17503_14_gram859_run0_eq : (box17503_14_gram858_left.bind (run row17503Orientation.signs 8 0x90414031431091a4a983a3414031438170818731)) = box17503_14_gram859_run0 := by decide +kernel

private def box17503_14_gram859_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram859_run0.bind (run row17503Orientation.signs 2 0x90414031))).map Grid.toRows)
private def box17503_14_gram859_run8 : Option (Grid 11) := box17503_14_gram859_run8Rows.map Grid.ofRows
private theorem box17503_14_gram859_run8_eq : (box17503_14_gram859_run0.bind (run row17503Orientation.signs 2 0x90414031)) = box17503_14_gram859_run8 := by decide +kernel

private theorem box17503_14_gram859_run : box17503_14_gram858_left.bind (run row17503Orientation.signs 10 0x90414031431091a4a983a3414031438170818731) = box17503_14_gram859_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x90414031431091a4a983a3414031438170818731 box17503_14_gram859_run0_eq (box17503_14_gram859_run8_eq)

private def box17503_14_gram859_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram859_run8 0 0 1 10 (176009099206376) false).map Grid.toRows)
private def box17503_14_gram859_left : Option (Grid 11) := box17503_14_gram859_leftRows.map Grid.ofRows
private theorem box17503_14_gram859_left_eq : splitChild? row17503Orientation.signs box17503_14_gram859_run8 0 0 1 10 (176009099206376) false = box17503_14_gram859_left := by decide +kernel

private def box17503_14_gram859_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram859_run8 0 0 1 10 (176009099206376) true).map Grid.toRows)
private def box17503_14_gram859_right : Option (Grid 11) := box17503_14_gram859_rightRows.map Grid.ofRows
private theorem box17503_14_gram859_right_eq : splitChild? row17503Orientation.signs box17503_14_gram859_run8 0 0 1 10 (176009099206376) true = box17503_14_gram859_right := by decide +kernel

private def box17503_14_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram859_left.bind (run row17503Orientation.signs 1 0xa071))).map Grid.toRows)
private def box17503_14_gram860_run0 : Option (Grid 11) := box17503_14_gram860_run0Rows.map Grid.ofRows
private theorem box17503_14_gram860_run0_eq : (box17503_14_gram859_left.bind (run row17503Orientation.signs 1 0xa071)) = box17503_14_gram860_run0 := by decide +kernel

private theorem box17503_14_gram860_run : box17503_14_gram859_left.bind (run row17503Orientation.signs 1 0xa071) = box17503_14_gram860_run0 :=
  box17503_14_gram860_run0_eq

private def box17503_14_gram860_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram860_run0 0 0 8 10 (-126695877778564) false).map Grid.toRows)
private def box17503_14_gram860_left : Option (Grid 11) := box17503_14_gram860_leftRows.map Grid.ofRows
private theorem box17503_14_gram860_left_eq : splitChild? row17503Orientation.signs box17503_14_gram860_run0 0 0 8 10 (-126695877778564) false = box17503_14_gram860_left := by decide +kernel

private def box17503_14_gram860_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram860_run0 0 0 8 10 (-126695877778564) true).map Grid.toRows)
private def box17503_14_gram860_right : Option (Grid 11) := box17503_14_gram860_rightRows.map Grid.ofRows
private theorem box17503_14_gram860_right_eq : splitChild? row17503Orientation.signs box17503_14_gram860_run0 0 0 8 10 (-126695877778564) true = box17503_14_gram860_right := by decide +kernel

private def box17503_14_gram861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram860_left.bind (run row17503Orientation.signs 5 0x91a46194a980a28591a4))).map Grid.toRows)
private def box17503_14_gram861_run0 : Option (Grid 11) := box17503_14_gram861_run0Rows.map Grid.ofRows
private theorem box17503_14_gram861_run0_eq : (box17503_14_gram860_left.bind (run row17503Orientation.signs 5 0x91a46194a980a28591a4)) = box17503_14_gram861_run0 := by decide +kernel

private theorem box17503_14_gram861_run : box17503_14_gram860_left.bind (run row17503Orientation.signs 5 0x91a46194a980a28591a4) = box17503_14_gram861_run0 :=
  box17503_14_gram861_run0_eq

private def box17503_14_gram861_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram861_run0 0 0 1 8 (32967693274492) false).map Grid.toRows)
private def box17503_14_gram861_left : Option (Grid 11) := box17503_14_gram861_leftRows.map Grid.ofRows
private theorem box17503_14_gram861_left_eq : splitChild? row17503Orientation.signs box17503_14_gram861_run0 0 0 1 8 (32967693274492) false = box17503_14_gram861_left := by decide +kernel

private def box17503_14_gram861_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram861_run0 0 0 1 8 (32967693274492) true).map Grid.toRows)
private def box17503_14_gram861_right : Option (Grid 11) := box17503_14_gram861_rightRows.map Grid.ofRows
private theorem box17503_14_gram861_right_eq : splitChild? row17503Orientation.signs box17503_14_gram861_run0 0 0 1 8 (32967693274492) true = box17503_14_gram861_right := by decide +kernel

private def box17503_14_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram861_left.bind (run row17503Orientation.signs 7 0x10838041403184a043104381a081))).map Grid.toRows)
private def box17503_14_gram862_run0 : Option (Grid 11) := box17503_14_gram862_run0Rows.map Grid.ofRows
private theorem box17503_14_gram862_run0_eq : (box17503_14_gram861_left.bind (run row17503Orientation.signs 7 0x10838041403184a043104381a081)) = box17503_14_gram862_run0 := by decide +kernel

private theorem box17503_14_gram862_run : box17503_14_gram861_left.bind (run row17503Orientation.signs 7 0x10838041403184a043104381a081) = box17503_14_gram862_run0 :=
  box17503_14_gram862_run0_eq

def box17503_14_gram862 : Tree 11 := .close 7 0x10838041403184a043104381a081
private theorem box17503_14_gram862_checked : box17503_14_gram862.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram861_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram862_run (by decide +kernel)

private def box17503_14_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram861_right.bind (run row17503Orientation.signs 8 0x429692a042a064204296a285608492a14081867184a082a042a021a064806120a28591a460524081867184a082a0a98050a8a081908187318031))).map Grid.toRows)
private def box17503_14_gram863_run0 : Option (Grid 11) := box17503_14_gram863_run0Rows.map Grid.ofRows
private theorem box17503_14_gram863_run0_eq : (box17503_14_gram861_right.bind (run row17503Orientation.signs 8 0x429692a042a064204296a285608492a14081867184a082a042a021a064806120a28591a460524081867184a082a0a98050a8a081908187318031)) = box17503_14_gram863_run0 := by decide +kernel

private def box17503_14_gram863_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram863_run0.bind (run row17503Orientation.signs 8 0x429692a042a064204296a285608492a14081867184a082a042a021a064806120a28591a4605240818671))).map Grid.toRows)
private def box17503_14_gram863_run8 : Option (Grid 11) := box17503_14_gram863_run8Rows.map Grid.ofRows
private theorem box17503_14_gram863_run8_eq : (box17503_14_gram863_run0.bind (run row17503Orientation.signs 8 0x429692a042a064204296a285608492a14081867184a082a042a021a064806120a28591a4605240818671)) = box17503_14_gram863_run8 := by decide +kernel

private def box17503_14_gram863_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram863_run8.bind (run row17503Orientation.signs 8 0x429692a042a064204296a285608492a14081867184a082a042a0))).map Grid.toRows)
private def box17503_14_gram863_run16 : Option (Grid 11) := box17503_14_gram863_run16Rows.map Grid.ofRows
private theorem box17503_14_gram863_run16_eq : (box17503_14_gram863_run8.bind (run row17503Orientation.signs 8 0x429692a042a064204296a285608492a14081867184a082a042a0)) = box17503_14_gram863_run16 := by decide +kernel

private def box17503_14_gram863_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram863_run16.bind (run row17503Orientation.signs 5 0x429692a042a064204296))).map Grid.toRows)
private def box17503_14_gram863_run24 : Option (Grid 11) := box17503_14_gram863_run24Rows.map Grid.ofRows
private theorem box17503_14_gram863_run24_eq : (box17503_14_gram863_run16.bind (run row17503Orientation.signs 5 0x429692a042a064204296)) = box17503_14_gram863_run24 := by decide +kernel

private theorem box17503_14_gram863_run : box17503_14_gram861_right.bind (run row17503Orientation.signs 29 0x429692a042a064204296a285608492a14081867184a082a042a021a064806120a28591a460524081867184a082a0a98050a8a081908187318031) = box17503_14_gram863_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x429692a042a064204296a285608492a14081867184a082a042a021a064806120a28591a460524081867184a082a0a98050a8a081908187318031 box17503_14_gram863_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x429692a042a064204296a285608492a14081867184a082a042a021a064806120a28591a4605240818671 box17503_14_gram863_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x429692a042a064204296a285608492a14081867184a082a042a0 box17503_14_gram863_run16_eq (box17503_14_gram863_run24_eq)))

def box17503_14_gram863 : Tree 11 := .close 29 0x429692a042a064204296a285608492a14081867184a082a042a021a064806120a28591a460524081867184a082a0a98050a8a081908187318031
private theorem box17503_14_gram863_checked : box17503_14_gram863.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram861_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram863_run (by decide +kernel)

def box17503_14_gram861 : Tree 11 := .split 5 0x91a46194a980a28591a4 1 8 (32967693274492) box17503_14_gram862 box17503_14_gram863
private theorem box17503_14_gram861_checked : box17503_14_gram861.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram860_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram861_run box17503_14_gram861_left_eq box17503_14_gram861_right_eq box17503_14_gram862_checked box17503_14_gram863_checked

private def box17503_14_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram860_right.bind (run row17503Orientation.signs 8 0x20966094908490626052927180418431403184a0648021304310321050a89184608460529781438186718041403184a021a0431050a8619491844381a081804184a040a1a081))).map Grid.toRows)
private def box17503_14_gram864_run0 : Option (Grid 11) := box17503_14_gram864_run0Rows.map Grid.ofRows
private theorem box17503_14_gram864_run0_eq : (box17503_14_gram860_right.bind (run row17503Orientation.signs 8 0x20966094908490626052927180418431403184a0648021304310321050a89184608460529781438186718041403184a021a0431050a8619491844381a081804184a040a1a081)) = box17503_14_gram864_run0 := by decide +kernel

private def box17503_14_gram864_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram864_run0.bind (run row17503Orientation.signs 8 0x20966094908490626052927180418431403184a0648021304310321050a89184608460529781438186718041403184a021a0431050a8))).map Grid.toRows)
private def box17503_14_gram864_run8 : Option (Grid 11) := box17503_14_gram864_run8Rows.map Grid.ofRows
private theorem box17503_14_gram864_run8_eq : (box17503_14_gram864_run0.bind (run row17503Orientation.signs 8 0x20966094908490626052927180418431403184a0648021304310321050a89184608460529781438186718041403184a021a0431050a8)) = box17503_14_gram864_run8 := by decide +kernel

private def box17503_14_gram864_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram864_run8.bind (run row17503Orientation.signs 8 0x20966094908490626052927180418431403184a0648021304310321050a89184608460529781))).map Grid.toRows)
private def box17503_14_gram864_run16 : Option (Grid 11) := box17503_14_gram864_run16Rows.map Grid.ofRows
private theorem box17503_14_gram864_run16_eq : (box17503_14_gram864_run8.bind (run row17503Orientation.signs 8 0x20966094908490626052927180418431403184a0648021304310321050a89184608460529781)) = box17503_14_gram864_run16 := by decide +kernel

private def box17503_14_gram864_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram864_run16.bind (run row17503Orientation.signs 8 0x20966094908490626052927180418431403184a06480))).map Grid.toRows)
private def box17503_14_gram864_run24 : Option (Grid 11) := box17503_14_gram864_run24Rows.map Grid.ofRows
private theorem box17503_14_gram864_run24_eq : (box17503_14_gram864_run16.bind (run row17503Orientation.signs 8 0x20966094908490626052927180418431403184a06480)) = box17503_14_gram864_run24 := by decide +kernel

private def box17503_14_gram864_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram864_run24.bind (run row17503Orientation.signs 3 0x209660949084))).map Grid.toRows)
private def box17503_14_gram864_run32 : Option (Grid 11) := box17503_14_gram864_run32Rows.map Grid.ofRows
private theorem box17503_14_gram864_run32_eq : (box17503_14_gram864_run24.bind (run row17503Orientation.signs 3 0x209660949084)) = box17503_14_gram864_run32 := by decide +kernel

private theorem box17503_14_gram864_run : box17503_14_gram860_right.bind (run row17503Orientation.signs 35 0x20966094908490626052927180418431403184a0648021304310321050a89184608460529781438186718041403184a021a0431050a8619491844381a081804184a040a1a081) = box17503_14_gram864_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x20966094908490626052927180418431403184a0648021304310321050a89184608460529781438186718041403184a021a0431050a8619491844381a081804184a040a1a081 box17503_14_gram864_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x20966094908490626052927180418431403184a0648021304310321050a89184608460529781438186718041403184a021a0431050a8 box17503_14_gram864_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x20966094908490626052927180418431403184a0648021304310321050a89184608460529781 box17503_14_gram864_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x20966094908490626052927180418431403184a06480 box17503_14_gram864_run24_eq (box17503_14_gram864_run32_eq))))

def box17503_14_gram864 : Tree 11 := .close 35 0x20966094908490626052927180418431403184a0648021304310321050a89184608460529781438186718041403184a021a0431050a8619491844381a081804184a040a1a081
private theorem box17503_14_gram864_checked : box17503_14_gram864.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram860_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram864_run (by decide +kernel)

def box17503_14_gram860 : Tree 11 := .split 1 0xa071 8 10 (-126695877778564) box17503_14_gram861 box17503_14_gram864
private theorem box17503_14_gram860_checked : box17503_14_gram860.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram859_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram860_run box17503_14_gram860_left_eq box17503_14_gram860_right_eq box17503_14_gram861_checked box17503_14_gram864_checked

private def box17503_14_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram859_right.bind (run row17503Orientation.signs 6 0x84314310a071a04140314310))).map Grid.toRows)
private def box17503_14_gram865_run0 : Option (Grid 11) := box17503_14_gram865_run0Rows.map Grid.ofRows
private theorem box17503_14_gram865_run0_eq : (box17503_14_gram859_right.bind (run row17503Orientation.signs 6 0x84314310a071a04140314310)) = box17503_14_gram865_run0 := by decide +kernel

private theorem box17503_14_gram865_run : box17503_14_gram859_right.bind (run row17503Orientation.signs 6 0x84314310a071a04140314310) = box17503_14_gram865_run0 :=
  box17503_14_gram865_run0_eq

private def box17503_14_gram865_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram865_run0 0 0 8 10 (-126695877778564) false).map Grid.toRows)
private def box17503_14_gram865_left : Option (Grid 11) := box17503_14_gram865_leftRows.map Grid.ofRows
private theorem box17503_14_gram865_left_eq : splitChild? row17503Orientation.signs box17503_14_gram865_run0 0 0 8 10 (-126695877778564) false = box17503_14_gram865_left := by decide +kernel

private def box17503_14_gram865_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram865_run0 0 0 8 10 (-126695877778564) true).map Grid.toRows)
private def box17503_14_gram865_right : Option (Grid 11) := box17503_14_gram865_rightRows.map Grid.ofRows
private theorem box17503_14_gram865_right_eq : splitChild? row17503Orientation.signs box17503_14_gram865_run0 0 0 8 10 (-126695877778564) true = box17503_14_gram865_right := by decide +kernel

private def box17503_14_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram865_left.bind (run row17503Orientation.signs 8 0x908191a4a9806194908182a5a28591a4a980))).map Grid.toRows)
private def box17503_14_gram866_run0 : Option (Grid 11) := box17503_14_gram866_run0Rows.map Grid.ofRows
private theorem box17503_14_gram866_run0_eq : (box17503_14_gram865_left.bind (run row17503Orientation.signs 8 0x908191a4a9806194908182a5a28591a4a980)) = box17503_14_gram866_run0 := by decide +kernel

private def box17503_14_gram866_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram866_run0.bind (run row17503Orientation.signs 1 0x9081))).map Grid.toRows)
private def box17503_14_gram866_run8 : Option (Grid 11) := box17503_14_gram866_run8Rows.map Grid.ofRows
private theorem box17503_14_gram866_run8_eq : (box17503_14_gram866_run0.bind (run row17503Orientation.signs 1 0x9081)) = box17503_14_gram866_run8 := by decide +kernel

private theorem box17503_14_gram866_run : box17503_14_gram865_left.bind (run row17503Orientation.signs 9 0x908191a4a9806194908182a5a28591a4a980) = box17503_14_gram866_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x908191a4a9806194908182a5a28591a4a980 box17503_14_gram866_run0_eq (box17503_14_gram866_run8_eq)

private def box17503_14_gram866_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram866_run8 0 0 1 8 (32967693274492) false).map Grid.toRows)
private def box17503_14_gram866_left : Option (Grid 11) := box17503_14_gram866_leftRows.map Grid.ofRows
private theorem box17503_14_gram866_left_eq : splitChild? row17503Orientation.signs box17503_14_gram866_run8 0 0 1 8 (32967693274492) false = box17503_14_gram866_left := by decide +kernel

private def box17503_14_gram866_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram866_run8 0 0 1 8 (32967693274492) true).map Grid.toRows)
private def box17503_14_gram866_right : Option (Grid 11) := box17503_14_gram866_rightRows.map Grid.ofRows
private theorem box17503_14_gram866_right_eq : splitChild? row17503Orientation.signs box17503_14_gram866_run8 0 0 1 8 (32967693274492) true = box17503_14_gram866_right := by decide +kernel

private def box17503_14_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram866_left.bind (run row17503Orientation.signs 8 0xa532a341a2403240431053a84296a28582a3a253648192814281408186719271a3418041843184a082a042a032a061802180431053a891a4608461839781a3814381a08140818671804187318431a980))).map Grid.toRows)
private def box17503_14_gram867_run0 : Option (Grid 11) := box17503_14_gram867_run0Rows.map Grid.ofRows
private theorem box17503_14_gram867_run0_eq : (box17503_14_gram866_left.bind (run row17503Orientation.signs 8 0xa532a341a2403240431053a84296a28582a3a253648192814281408186719271a3418041843184a082a042a032a061802180431053a891a4608461839781a3814381a08140818671804187318431a980)) = box17503_14_gram867_run0 := by decide +kernel

private def box17503_14_gram867_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram867_run0.bind (run row17503Orientation.signs 8 0xa532a341a2403240431053a84296a28582a3a253648192814281408186719271a3418041843184a082a042a032a061802180431053a891a4608461839781a381))).map Grid.toRows)
private def box17503_14_gram867_run8 : Option (Grid 11) := box17503_14_gram867_run8Rows.map Grid.ofRows
private theorem box17503_14_gram867_run8_eq : (box17503_14_gram867_run0.bind (run row17503Orientation.signs 8 0xa532a341a2403240431053a84296a28582a3a253648192814281408186719271a3418041843184a082a042a032a061802180431053a891a4608461839781a381)) = box17503_14_gram867_run8 := by decide +kernel

private def box17503_14_gram867_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram867_run8.bind (run row17503Orientation.signs 8 0xa532a341a2403240431053a84296a28582a3a253648192814281408186719271a3418041843184a082a042a032a06180))).map Grid.toRows)
private def box17503_14_gram867_run16 : Option (Grid 11) := box17503_14_gram867_run16Rows.map Grid.ofRows
private theorem box17503_14_gram867_run16_eq : (box17503_14_gram867_run8.bind (run row17503Orientation.signs 8 0xa532a341a2403240431053a84296a28582a3a253648192814281408186719271a3418041843184a082a042a032a06180)) = box17503_14_gram867_run16 := by decide +kernel

private def box17503_14_gram867_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram867_run16.bind (run row17503Orientation.signs 8 0xa532a341a2403240431053a84296a28582a3a253648192814281408186719271))).map Grid.toRows)
private def box17503_14_gram867_run24 : Option (Grid 11) := box17503_14_gram867_run24Rows.map Grid.ofRows
private theorem box17503_14_gram867_run24_eq : (box17503_14_gram867_run16.bind (run row17503Orientation.signs 8 0xa532a341a2403240431053a84296a28582a3a253648192814281408186719271)) = box17503_14_gram867_run24 := by decide +kernel

private def box17503_14_gram867_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram867_run24.bind (run row17503Orientation.signs 8 0xa532a341a2403240431053a84296a285))).map Grid.toRows)
private def box17503_14_gram867_run32 : Option (Grid 11) := box17503_14_gram867_run32Rows.map Grid.ofRows
private theorem box17503_14_gram867_run32_eq : (box17503_14_gram867_run24.bind (run row17503Orientation.signs 8 0xa532a341a2403240431053a84296a285)) = box17503_14_gram867_run32 := by decide +kernel

private theorem box17503_14_gram867_run : box17503_14_gram866_left.bind (run row17503Orientation.signs 40 0xa532a341a2403240431053a84296a28582a3a253648192814281408186719271a3418041843184a082a042a032a061802180431053a891a4608461839781a3814381a08140818671804187318431a980) = box17503_14_gram867_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0xa532a341a2403240431053a84296a28582a3a253648192814281408186719271a3418041843184a082a042a032a061802180431053a891a4608461839781a3814381a08140818671804187318431a980 box17503_14_gram867_run0_eq (run_from_eq row17503Orientation.signs 8 24 0xa532a341a2403240431053a84296a28582a3a253648192814281408186719271a3418041843184a082a042a032a061802180431053a891a4608461839781a381 box17503_14_gram867_run8_eq (run_from_eq row17503Orientation.signs 8 16 0xa532a341a2403240431053a84296a28582a3a253648192814281408186719271a3418041843184a082a042a032a06180 box17503_14_gram867_run16_eq (run_from_eq row17503Orientation.signs 8 8 0xa532a341a2403240431053a84296a28582a3a253648192814281408186719271 box17503_14_gram867_run24_eq (box17503_14_gram867_run32_eq))))

def box17503_14_gram867 : Tree 11 := .close 40 0xa532a341a2403240431053a84296a28582a3a253648192814281408186719271a3418041843184a082a042a032a061802180431053a891a4608461839781a3814381a08140818671804187318431a980
private theorem box17503_14_gram867_checked : box17503_14_gram867.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram866_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram867_run (by decide +kernel)

private def box17503_14_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram866_right.bind (run row17503Orientation.signs 8 0xa2404296a2859281824064204296608464809281428140818671612042109271a07184312180431087a38073978170814081a3418431431091a470a46194408184318490a9807430431070a487a3438190814081a341843184907430431091a4908140818431a980431091a443819081708140818031a980))).map Grid.toRows)
private def box17503_14_gram868_run0 : Option (Grid 11) := box17503_14_gram868_run0Rows.map Grid.ofRows
private theorem box17503_14_gram868_run0_eq : (box17503_14_gram866_right.bind (run row17503Orientation.signs 8 0xa2404296a2859281824064204296608464809281428140818671612042109271a07184312180431087a38073978170814081a3418431431091a470a46194408184318490a9807430431070a487a3438190814081a341843184907430431091a4908140818431a980431091a443819081708140818031a980)) = box17503_14_gram868_run0 := by decide +kernel

private def box17503_14_gram868_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram868_run0.bind (run row17503Orientation.signs 8 0xa2404296a2859281824064204296608464809281428140818671612042109271a07184312180431087a38073978170814081a3418431431091a470a46194408184318490a9807430431070a487a3438190814081a341843184907430431091a4908140818431a980))).map Grid.toRows)
private def box17503_14_gram868_run8 : Option (Grid 11) := box17503_14_gram868_run8Rows.map Grid.ofRows
private theorem box17503_14_gram868_run8_eq : (box17503_14_gram868_run0.bind (run row17503Orientation.signs 8 0xa2404296a2859281824064204296608464809281428140818671612042109271a07184312180431087a38073978170814081a3418431431091a470a46194408184318490a9807430431070a487a3438190814081a341843184907430431091a4908140818431a980)) = box17503_14_gram868_run8 := by decide +kernel

private def box17503_14_gram868_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram868_run8.bind (run row17503Orientation.signs 8 0xa2404296a2859281824064204296608464809281428140818671612042109271a07184312180431087a38073978170814081a3418431431091a470a46194408184318490a9807430431070a487a3438190814081a3418431))).map Grid.toRows)
private def box17503_14_gram868_run16 : Option (Grid 11) := box17503_14_gram868_run16Rows.map Grid.ofRows
private theorem box17503_14_gram868_run16_eq : (box17503_14_gram868_run8.bind (run row17503Orientation.signs 8 0xa2404296a2859281824064204296608464809281428140818671612042109271a07184312180431087a38073978170814081a3418431431091a470a46194408184318490a9807430431070a487a3438190814081a3418431)) = box17503_14_gram868_run16 := by decide +kernel

private def box17503_14_gram868_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram868_run16.bind (run row17503Orientation.signs 8 0xa2404296a2859281824064204296608464809281428140818671612042109271a07184312180431087a38073978170814081a3418431431091a470a46194408184318490a9807430))).map Grid.toRows)
private def box17503_14_gram868_run24 : Option (Grid 11) := box17503_14_gram868_run24Rows.map Grid.ofRows
private theorem box17503_14_gram868_run24_eq : (box17503_14_gram868_run16.bind (run row17503Orientation.signs 8 0xa2404296a2859281824064204296608464809281428140818671612042109271a07184312180431087a38073978170814081a3418431431091a470a46194408184318490a9807430)) = box17503_14_gram868_run24 := by decide +kernel

private def box17503_14_gram868_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram868_run24.bind (run row17503Orientation.signs 8 0xa2404296a2859281824064204296608464809281428140818671612042109271a07184312180431087a38073978170814081a34184314310))).map Grid.toRows)
private def box17503_14_gram868_run32 : Option (Grid 11) := box17503_14_gram868_run32Rows.map Grid.ofRows
private theorem box17503_14_gram868_run32_eq : (box17503_14_gram868_run24.bind (run row17503Orientation.signs 8 0xa2404296a2859281824064204296608464809281428140818671612042109271a07184312180431087a38073978170814081a34184314310)) = box17503_14_gram868_run32 := by decide +kernel

private def box17503_14_gram868_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram868_run32.bind (run row17503Orientation.signs 8 0xa2404296a2859281824064204296608464809281428140818671612042109271a071843121804310))).map Grid.toRows)
private def box17503_14_gram868_run40 : Option (Grid 11) := box17503_14_gram868_run40Rows.map Grid.ofRows
private theorem box17503_14_gram868_run40_eq : (box17503_14_gram868_run32.bind (run row17503Orientation.signs 8 0xa2404296a2859281824064204296608464809281428140818671612042109271a071843121804310)) = box17503_14_gram868_run40 := by decide +kernel

private def box17503_14_gram868_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram868_run40.bind (run row17503Orientation.signs 8 0xa2404296a285928182406420429660846480928142814081))).map Grid.toRows)
private def box17503_14_gram868_run48 : Option (Grid 11) := box17503_14_gram868_run48Rows.map Grid.ofRows
private theorem box17503_14_gram868_run48_eq : (box17503_14_gram868_run40.bind (run row17503Orientation.signs 8 0xa2404296a285928182406420429660846480928142814081)) = box17503_14_gram868_run48 := by decide +kernel

private def box17503_14_gram868_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram868_run48.bind (run row17503Orientation.signs 4 0xa2404296a2859281))).map Grid.toRows)
private def box17503_14_gram868_run56 : Option (Grid 11) := box17503_14_gram868_run56Rows.map Grid.ofRows
private theorem box17503_14_gram868_run56_eq : (box17503_14_gram868_run48.bind (run row17503Orientation.signs 4 0xa2404296a2859281)) = box17503_14_gram868_run56 := by decide +kernel

private theorem box17503_14_gram868_run : box17503_14_gram866_right.bind (run row17503Orientation.signs 60 0xa2404296a2859281824064204296608464809281428140818671612042109271a07184312180431087a38073978170814081a3418431431091a470a46194408184318490a9807430431070a487a3438190814081a341843184907430431091a4908140818431a980431091a443819081708140818031a980) = box17503_14_gram868_run56 :=
  run_from_eq row17503Orientation.signs 8 52 0xa2404296a2859281824064204296608464809281428140818671612042109271a07184312180431087a38073978170814081a3418431431091a470a46194408184318490a9807430431070a487a3438190814081a341843184907430431091a4908140818431a980431091a443819081708140818031a980 box17503_14_gram868_run0_eq (run_from_eq row17503Orientation.signs 8 44 0xa2404296a2859281824064204296608464809281428140818671612042109271a07184312180431087a38073978170814081a3418431431091a470a46194408184318490a9807430431070a487a3438190814081a341843184907430431091a4908140818431a980 box17503_14_gram868_run8_eq (run_from_eq row17503Orientation.signs 8 36 0xa2404296a2859281824064204296608464809281428140818671612042109271a07184312180431087a38073978170814081a3418431431091a470a46194408184318490a9807430431070a487a3438190814081a3418431 box17503_14_gram868_run16_eq (run_from_eq row17503Orientation.signs 8 28 0xa2404296a2859281824064204296608464809281428140818671612042109271a07184312180431087a38073978170814081a3418431431091a470a46194408184318490a9807430 box17503_14_gram868_run24_eq (run_from_eq row17503Orientation.signs 8 20 0xa2404296a2859281824064204296608464809281428140818671612042109271a07184312180431087a38073978170814081a34184314310 box17503_14_gram868_run32_eq (run_from_eq row17503Orientation.signs 8 12 0xa2404296a2859281824064204296608464809281428140818671612042109271a071843121804310 box17503_14_gram868_run40_eq (run_from_eq row17503Orientation.signs 8 4 0xa2404296a285928182406420429660846480928142814081 box17503_14_gram868_run48_eq (box17503_14_gram868_run56_eq)))))))

def box17503_14_gram868 : Tree 11 := .close 60 0xa2404296a2859281824064204296608464809281428140818671612042109271a07184312180431087a38073978170814081a3418431431091a470a46194408184318490a9807430431070a487a3438190814081a341843184907430431091a4908140818431a980431091a443819081708140818031a980
private theorem box17503_14_gram868_checked : box17503_14_gram868.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram866_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram868_run (by decide +kernel)

def box17503_14_gram866 : Tree 11 := .split 9 0x908191a4a9806194908182a5a28591a4a980 1 8 (32967693274492) box17503_14_gram867 box17503_14_gram868
private theorem box17503_14_gram866_checked : box17503_14_gram866.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram865_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram866_run box17503_14_gram866_left_eq box17503_14_gram866_right_eq box17503_14_gram867_checked box17503_14_gram868_checked

private def box17503_14_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram865_right.bind (run row17503Orientation.signs 8 0xa2404296a28582a3a341403192a0a9403240642043104296a28592a4908460849062605243818671927190418431403184a082a042a021a0a98064806120431050a8a28591a4608472a38073605297814381a081867190418431403184a082a032a021a0a9806120431050a8a28570a461947483807360524381a081a34190418431403184a082a0431050a8a28591a470a480734031a98070a47483438184a082a0a081))).map Grid.toRows)
private def box17503_14_gram869_run0 : Option (Grid 11) := box17503_14_gram869_run0Rows.map Grid.ofRows
private theorem box17503_14_gram869_run0_eq : (box17503_14_gram865_right.bind (run row17503Orientation.signs 8 0xa2404296a28582a3a341403192a0a9403240642043104296a28592a4908460849062605243818671927190418431403184a082a042a021a0a98064806120431050a8a28591a4608472a38073605297814381a081867190418431403184a082a032a021a0a9806120431050a8a28570a461947483807360524381a081a34190418431403184a082a0431050a8a28591a470a480734031a98070a47483438184a082a0a081)) = box17503_14_gram869_run0 := by decide +kernel

private def box17503_14_gram869_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram869_run0.bind (run row17503Orientation.signs 8 0xa2404296a28582a3a341403192a0a9403240642043104296a28592a4908460849062605243818671927190418431403184a082a042a021a0a98064806120431050a8a28591a4608472a38073605297814381a081867190418431403184a082a032a021a0a9806120431050a8a28570a461947483807360524381a081a34190418431403184a082a0431050a8a28591a470a48073))).map Grid.toRows)
private def box17503_14_gram869_run8 : Option (Grid 11) := box17503_14_gram869_run8Rows.map Grid.ofRows
private theorem box17503_14_gram869_run8_eq : (box17503_14_gram869_run0.bind (run row17503Orientation.signs 8 0xa2404296a28582a3a341403192a0a9403240642043104296a28592a4908460849062605243818671927190418431403184a082a042a021a0a98064806120431050a8a28591a4608472a38073605297814381a081867190418431403184a082a032a021a0a9806120431050a8a28570a461947483807360524381a081a34190418431403184a082a0431050a8a28591a470a48073)) = box17503_14_gram869_run8 := by decide +kernel

private def box17503_14_gram869_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram869_run8.bind (run row17503Orientation.signs 8 0xa2404296a28582a3a341403192a0a9403240642043104296a28592a4908460849062605243818671927190418431403184a082a042a021a0a98064806120431050a8a28591a4608472a38073605297814381a081867190418431403184a082a032a021a0a9806120431050a8a28570a461947483807360524381a081a341904184314031))).map Grid.toRows)
private def box17503_14_gram869_run16 : Option (Grid 11) := box17503_14_gram869_run16Rows.map Grid.ofRows
private theorem box17503_14_gram869_run16_eq : (box17503_14_gram869_run8.bind (run row17503Orientation.signs 8 0xa2404296a28582a3a341403192a0a9403240642043104296a28592a4908460849062605243818671927190418431403184a082a042a021a0a98064806120431050a8a28591a4608472a38073605297814381a081867190418431403184a082a032a021a0a9806120431050a8a28570a461947483807360524381a081a341904184314031)) = box17503_14_gram869_run16 := by decide +kernel

private def box17503_14_gram869_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram869_run16.bind (run row17503Orientation.signs 8 0xa2404296a28582a3a341403192a0a9403240642043104296a28592a4908460849062605243818671927190418431403184a082a042a021a0a98064806120431050a8a28591a4608472a38073605297814381a081867190418431403184a082a032a021a0a9806120431050a8a28570a461947483))).map Grid.toRows)
private def box17503_14_gram869_run24 : Option (Grid 11) := box17503_14_gram869_run24Rows.map Grid.ofRows
private theorem box17503_14_gram869_run24_eq : (box17503_14_gram869_run16.bind (run row17503Orientation.signs 8 0xa2404296a28582a3a341403192a0a9403240642043104296a28592a4908460849062605243818671927190418431403184a082a042a021a0a98064806120431050a8a28591a4608472a38073605297814381a081867190418431403184a082a032a021a0a9806120431050a8a28570a461947483)) = box17503_14_gram869_run24 := by decide +kernel

private def box17503_14_gram869_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram869_run24.bind (run row17503Orientation.signs 8 0xa2404296a28582a3a341403192a0a9403240642043104296a28592a4908460849062605243818671927190418431403184a082a042a021a0a98064806120431050a8a28591a4608472a38073605297814381a081867190418431403184a082a032a021a0))).map Grid.toRows)
private def box17503_14_gram869_run32 : Option (Grid 11) := box17503_14_gram869_run32Rows.map Grid.ofRows
private theorem box17503_14_gram869_run32_eq : (box17503_14_gram869_run24.bind (run row17503Orientation.signs 8 0xa2404296a28582a3a341403192a0a9403240642043104296a28592a4908460849062605243818671927190418431403184a082a042a021a0a98064806120431050a8a28591a4608472a38073605297814381a081867190418431403184a082a032a021a0)) = box17503_14_gram869_run32 := by decide +kernel

private def box17503_14_gram869_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram869_run32.bind (run row17503Orientation.signs 8 0xa2404296a28582a3a341403192a0a9403240642043104296a28592a4908460849062605243818671927190418431403184a082a042a021a0a98064806120431050a8a28591a4608472a38073605297814381a081))).map Grid.toRows)
private def box17503_14_gram869_run40 : Option (Grid 11) := box17503_14_gram869_run40Rows.map Grid.ofRows
private theorem box17503_14_gram869_run40_eq : (box17503_14_gram869_run32.bind (run row17503Orientation.signs 8 0xa2404296a28582a3a341403192a0a9403240642043104296a28592a4908460849062605243818671927190418431403184a082a042a021a0a98064806120431050a8a28591a4608472a38073605297814381a081)) = box17503_14_gram869_run40 := by decide +kernel

private def box17503_14_gram869_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram869_run40.bind (run row17503Orientation.signs 8 0xa2404296a28582a3a341403192a0a9403240642043104296a28592a4908460849062605243818671927190418431403184a082a042a021a0a98064806120431050a8a285))).map Grid.toRows)
private def box17503_14_gram869_run48 : Option (Grid 11) := box17503_14_gram869_run48Rows.map Grid.ofRows
private theorem box17503_14_gram869_run48_eq : (box17503_14_gram869_run40.bind (run row17503Orientation.signs 8 0xa2404296a28582a3a341403192a0a9403240642043104296a28592a4908460849062605243818671927190418431403184a082a042a021a0a98064806120431050a8a285)) = box17503_14_gram869_run48 := by decide +kernel

private def box17503_14_gram869_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram869_run48.bind (run row17503Orientation.signs 8 0xa2404296a28582a3a341403192a0a9403240642043104296a28592a4908460849062605243818671927190418431403184a082a0))).map Grid.toRows)
private def box17503_14_gram869_run56 : Option (Grid 11) := box17503_14_gram869_run56Rows.map Grid.ofRows
private theorem box17503_14_gram869_run56_eq : (box17503_14_gram869_run48.bind (run row17503Orientation.signs 8 0xa2404296a28582a3a341403192a0a9403240642043104296a28592a4908460849062605243818671927190418431403184a082a0)) = box17503_14_gram869_run56 := by decide +kernel

private def box17503_14_gram869_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram869_run56.bind (run row17503Orientation.signs 8 0xa2404296a28582a3a341403192a0a9403240642043104296a28592a49084608490626052))).map Grid.toRows)
private def box17503_14_gram869_run64 : Option (Grid 11) := box17503_14_gram869_run64Rows.map Grid.ofRows
private theorem box17503_14_gram869_run64_eq : (box17503_14_gram869_run56.bind (run row17503Orientation.signs 8 0xa2404296a28582a3a341403192a0a9403240642043104296a28592a49084608490626052)) = box17503_14_gram869_run64 := by decide +kernel

private def box17503_14_gram869_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram869_run64.bind (run row17503Orientation.signs 8 0xa2404296a28582a3a341403192a0a94032406420))).map Grid.toRows)
private def box17503_14_gram869_run72 : Option (Grid 11) := box17503_14_gram869_run72Rows.map Grid.ofRows
private theorem box17503_14_gram869_run72_eq : (box17503_14_gram869_run64.bind (run row17503Orientation.signs 8 0xa2404296a28582a3a341403192a0a94032406420)) = box17503_14_gram869_run72 := by decide +kernel

private def box17503_14_gram869_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram869_run72.bind (run row17503Orientation.signs 2 0xa2404296))).map Grid.toRows)
private def box17503_14_gram869_run80 : Option (Grid 11) := box17503_14_gram869_run80Rows.map Grid.ofRows
private theorem box17503_14_gram869_run80_eq : (box17503_14_gram869_run72.bind (run row17503Orientation.signs 2 0xa2404296)) = box17503_14_gram869_run80 := by decide +kernel

private theorem box17503_14_gram869_run : box17503_14_gram865_right.bind (run row17503Orientation.signs 82 0xa2404296a28582a3a341403192a0a9403240642043104296a28592a4908460849062605243818671927190418431403184a082a042a021a0a98064806120431050a8a28591a4608472a38073605297814381a081867190418431403184a082a032a021a0a9806120431050a8a28570a461947483807360524381a081a34190418431403184a082a0431050a8a28591a470a480734031a98070a47483438184a082a0a081) = box17503_14_gram869_run80 :=
  run_from_eq row17503Orientation.signs 8 74 0xa2404296a28582a3a341403192a0a9403240642043104296a28592a4908460849062605243818671927190418431403184a082a042a021a0a98064806120431050a8a28591a4608472a38073605297814381a081867190418431403184a082a032a021a0a9806120431050a8a28570a461947483807360524381a081a34190418431403184a082a0431050a8a28591a470a480734031a98070a47483438184a082a0a081 box17503_14_gram869_run0_eq (run_from_eq row17503Orientation.signs 8 66 0xa2404296a28582a3a341403192a0a9403240642043104296a28592a4908460849062605243818671927190418431403184a082a042a021a0a98064806120431050a8a28591a4608472a38073605297814381a081867190418431403184a082a032a021a0a9806120431050a8a28570a461947483807360524381a081a34190418431403184a082a0431050a8a28591a470a48073 box17503_14_gram869_run8_eq (run_from_eq row17503Orientation.signs 8 58 0xa2404296a28582a3a341403192a0a9403240642043104296a28592a4908460849062605243818671927190418431403184a082a042a021a0a98064806120431050a8a28591a4608472a38073605297814381a081867190418431403184a082a032a021a0a9806120431050a8a28570a461947483807360524381a081a341904184314031 box17503_14_gram869_run16_eq (run_from_eq row17503Orientation.signs 8 50 0xa2404296a28582a3a341403192a0a9403240642043104296a28592a4908460849062605243818671927190418431403184a082a042a021a0a98064806120431050a8a28591a4608472a38073605297814381a081867190418431403184a082a032a021a0a9806120431050a8a28570a461947483 box17503_14_gram869_run24_eq (run_from_eq row17503Orientation.signs 8 42 0xa2404296a28582a3a341403192a0a9403240642043104296a28592a4908460849062605243818671927190418431403184a082a042a021a0a98064806120431050a8a28591a4608472a38073605297814381a081867190418431403184a082a032a021a0 box17503_14_gram869_run32_eq (run_from_eq row17503Orientation.signs 8 34 0xa2404296a28582a3a341403192a0a9403240642043104296a28592a4908460849062605243818671927190418431403184a082a042a021a0a98064806120431050a8a28591a4608472a38073605297814381a081 box17503_14_gram869_run40_eq (run_from_eq row17503Orientation.signs 8 26 0xa2404296a28582a3a341403192a0a9403240642043104296a28592a4908460849062605243818671927190418431403184a082a042a021a0a98064806120431050a8a285 box17503_14_gram869_run48_eq (run_from_eq row17503Orientation.signs 8 18 0xa2404296a28582a3a341403192a0a9403240642043104296a28592a4908460849062605243818671927190418431403184a082a0 box17503_14_gram869_run56_eq (run_from_eq row17503Orientation.signs 8 10 0xa2404296a28582a3a341403192a0a9403240642043104296a28592a49084608490626052 box17503_14_gram869_run64_eq (run_from_eq row17503Orientation.signs 8 2 0xa2404296a28582a3a341403192a0a94032406420 box17503_14_gram869_run72_eq (box17503_14_gram869_run80_eq))))))))))

def box17503_14_gram869 : Tree 11 := .close 82 0xa2404296a28582a3a341403192a0a9403240642043104296a28592a4908460849062605243818671927190418431403184a082a042a021a0a98064806120431050a8a28591a4608472a38073605297814381a081867190418431403184a082a032a021a0a9806120431050a8a28570a461947483807360524381a081a34190418431403184a082a0431050a8a28591a470a480734031a98070a47483438184a082a0a081
private theorem box17503_14_gram869_checked : box17503_14_gram869.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram865_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram869_run (by decide +kernel)

def box17503_14_gram865 : Tree 11 := .split 6 0x84314310a071a04140314310 8 10 (-126695877778564) box17503_14_gram866 box17503_14_gram869
private theorem box17503_14_gram865_checked : box17503_14_gram865.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram859_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram865_run box17503_14_gram865_left_eq box17503_14_gram865_right_eq box17503_14_gram866_checked box17503_14_gram869_checked

def box17503_14_gram859 : Tree 11 := .split 10 0x90414031431091a4a983a3414031438170818731 1 10 (176009099206376) box17503_14_gram860 box17503_14_gram865
theorem box17503_14_gram859_checked : box17503_14_gram859.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram858_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram859_run box17503_14_gram859_left_eq box17503_14_gram859_right_eq box17503_14_gram860_checked box17503_14_gram865_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
