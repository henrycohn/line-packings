module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box04.Bounds

/-! # Gram checks for row 29424 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29424_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_4_gram7_left.bind (run row29424Orientation.signs 1 0x8420))).map Grid.toRows)
private def box29424_4_gram8_run0 : Option (Grid 12) := box29424_4_gram8_run0Rows.map Grid.ofRows
private theorem box29424_4_gram8_run0_eq : (box29424_4_gram7_left.bind (run row29424Orientation.signs 1 0x8420)) = box29424_4_gram8_run0 := by decide +kernel

private theorem box29424_4_gram8_run : box29424_4_gram7_left.bind (run row29424Orientation.signs 1 0x8420) = box29424_4_gram8_run0 :=
  box29424_4_gram8_run0_eq

private def box29424_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_4_gram8_run0 0 0 2 4 (-140343515282127) false).map Grid.toRows)
private def box29424_4_gram8_left : Option (Grid 12) := box29424_4_gram8_leftRows.map Grid.ofRows
private theorem box29424_4_gram8_left_eq : splitChild? row29424Orientation.signs box29424_4_gram8_run0 0 0 2 4 (-140343515282127) false = box29424_4_gram8_left := by decide +kernel

private def box29424_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_4_gram8_run0 0 0 2 4 (-140343515282127) true).map Grid.toRows)
private def box29424_4_gram8_right : Option (Grid 12) := box29424_4_gram8_rightRows.map Grid.ofRows
private theorem box29424_4_gram8_right_eq : splitChild? row29424Orientation.signs box29424_4_gram8_run0 0 0 2 4 (-140343515282127) true = box29424_4_gram8_right := by decide +kernel

private def box29424_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_4_gram8_left.bind (run row29424Orientation.signs 1 0x4120))).map Grid.toRows)
private def box29424_4_gram9_run0 : Option (Grid 12) := box29424_4_gram9_run0Rows.map Grid.ofRows
private theorem box29424_4_gram9_run0_eq : (box29424_4_gram8_left.bind (run row29424Orientation.signs 1 0x4120)) = box29424_4_gram9_run0 := by decide +kernel

private theorem box29424_4_gram9_run : box29424_4_gram8_left.bind (run row29424Orientation.signs 1 0x4120) = box29424_4_gram9_run0 :=
  box29424_4_gram9_run0_eq

def box29424_4_gram9 : Tree 12 := .close 1 0x4120
private theorem box29424_4_gram9_checked : box29424_4_gram9.checkToFrom row29424Orientation.signs (fun _ => false) box29424_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box29424_4_gram9_run (by decide +kernel)

private def box29424_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_4_gram8_right.bind (run row29424Orientation.signs 11 0x70828472834187408140847281202174876484727642))).map Grid.toRows)
private def box29424_4_gram10_run0 : Option (Grid 12) := box29424_4_gram10_run0Rows.map Grid.ofRows
private theorem box29424_4_gram10_run0_eq : (box29424_4_gram8_right.bind (run row29424Orientation.signs 11 0x70828472834187408140847281202174876484727642)) = box29424_4_gram10_run0 := by decide +kernel

private theorem box29424_4_gram10_run : box29424_4_gram8_right.bind (run row29424Orientation.signs 11 0x70828472834187408140847281202174876484727642) = box29424_4_gram10_run0 :=
  box29424_4_gram10_run0_eq

private def box29424_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_4_gram10_run0 0 0 0 8 (138271268604618) false).map Grid.toRows)
private def box29424_4_gram10_left : Option (Grid 12) := box29424_4_gram10_leftRows.map Grid.ofRows
private theorem box29424_4_gram10_left_eq : splitChild? row29424Orientation.signs box29424_4_gram10_run0 0 0 0 8 (138271268604618) false = box29424_4_gram10_left := by decide +kernel

private def box29424_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_4_gram10_run0 0 0 0 8 (138271268604618) true).map Grid.toRows)
private def box29424_4_gram10_right : Option (Grid 12) := box29424_4_gram10_rightRows.map Grid.ofRows
private theorem box29424_4_gram10_right_eq : splitChild? row29424Orientation.signs box29424_4_gram10_run0 0 0 0 8 (138271268604618) true = box29424_4_gram10_right := by decide +kernel

private def box29424_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_4_gram10_left.bind (run row29424Orientation.signs 27 0xa084a470a471a098a186a6846174217450739043a082a672867276219780948032808470734081407140a28790837082874083408420))).map Grid.toRows)
private def box29424_4_gram11_run0 : Option (Grid 12) := box29424_4_gram11_run0Rows.map Grid.ofRows
private theorem box29424_4_gram11_run0_eq : (box29424_4_gram10_left.bind (run row29424Orientation.signs 27 0xa084a470a471a098a186a6846174217450739043a082a672867276219780948032808470734081407140a28790837082874083408420)) = box29424_4_gram11_run0 := by decide +kernel

private theorem box29424_4_gram11_run : box29424_4_gram10_left.bind (run row29424Orientation.signs 27 0xa084a470a471a098a186a6846174217450739043a082a672867276219780948032808470734081407140a28790837082874083408420) = box29424_4_gram11_run0 :=
  box29424_4_gram11_run0_eq

private def box29424_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_4_gram11_run0 0 0 2 4 (-121076355051708) false).map Grid.toRows)
private def box29424_4_gram11_left : Option (Grid 12) := box29424_4_gram11_leftRows.map Grid.ofRows
private theorem box29424_4_gram11_left_eq : splitChild? row29424Orientation.signs box29424_4_gram11_run0 0 0 2 4 (-121076355051708) false = box29424_4_gram11_left := by decide +kernel

private def box29424_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_4_gram11_run0 0 0 2 4 (-121076355051708) true).map Grid.toRows)
private def box29424_4_gram11_right : Option (Grid 12) := box29424_4_gram11_rightRows.map Grid.ofRows
private theorem box29424_4_gram11_right_eq : splitChild? row29424Orientation.signs box29424_4_gram11_run0 0 0 2 4 (-121076355051708) true = box29424_4_gram11_right := by decide +kernel

private def box29424_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_4_gram11_left.bind (run row29424Orientation.signs 32 0x21b552a35273b19291329281b2617541a321a3703270734052a8a398a287a187a087a186b165617421748764768270828672847271627062764281426042913265819281862187408340324081408420))).map Grid.toRows)
private def box29424_4_gram12_run0 : Option (Grid 12) := box29424_4_gram12_run0Rows.map Grid.ofRows
private theorem box29424_4_gram12_run0_eq : (box29424_4_gram11_left.bind (run row29424Orientation.signs 32 0x21b552a35273b19291329281b2617541a321a3703270734052a8a398a287a187a087a186b165617421748764768270828672847271627062764281426042913265819281862187408340324081408420)) = box29424_4_gram12_run0 := by decide +kernel

private def box29424_4_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_4_gram12_run0.bind (run row29424Orientation.signs 8 0x21b552a35273b19291329281b2617541))).map Grid.toRows)
private def box29424_4_gram12_run32 : Option (Grid 12) := box29424_4_gram12_run32Rows.map Grid.ofRows
private theorem box29424_4_gram12_run32_eq : (box29424_4_gram12_run0.bind (run row29424Orientation.signs 8 0x21b552a35273b19291329281b2617541)) = box29424_4_gram12_run32 := by decide +kernel

private theorem box29424_4_gram12_run : box29424_4_gram11_left.bind (run row29424Orientation.signs 40 0x21b552a35273b19291329281b2617541a321a3703270734052a8a398a287a187a087a186b165617421748764768270828672847271627062764281426042913265819281862187408340324081408420) = box29424_4_gram12_run32 :=
  run_from_eq row29424Orientation.signs 32 8 0x21b552a35273b19291329281b2617541a321a3703270734052a8a398a287a187a087a186b165617421748764768270828672847271627062764281426042913265819281862187408340324081408420 box29424_4_gram12_run0_eq (box29424_4_gram12_run32_eq)

def box29424_4_gram12 : Tree 12 := .close 40 0x21b552a35273b19291329281b2617541a321a3703270734052a8a398a287a187a087a186b165617421748764768270828672847271627062764281426042913265819281862187408340324081408420
private theorem box29424_4_gram12_checked : box29424_4_gram12.checkToFrom row29424Orientation.signs (fun _ => false) box29424_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box29424_4_gram12_run (by decide +kernel)

private def box29424_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_4_gram11_right.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73ba63b763b39296819281b2616321a670a370734021303210a398b396b165a0846174b19270828732913265b19281a971a0519621842160219780a470734071402130832081203210a386a186a6849043b1927082973291329281b261862163219480a670a470874083408140213081203210b1656584a084a674617486728472b76276426042913292816021a470974032402140))).map Grid.toRows)
private def box29424_4_gram13_run0 : Option (Grid 12) := box29424_4_gram13_run0Rows.map Grid.ofRows
private theorem box29424_4_gram13_run0_eq : (box29424_4_gram11_right.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73ba63b763b39296819281b2616321a670a370734021303210a398b396b165a0846174b19270828732913265b19281a971a0519621842160219780a470734071402130832081203210a386a186a6849043b1927082973291329281b261862163219480a670a470874083408140213081203210b1656584a084a674617486728472b76276426042913292816021a470974032402140)) = box29424_4_gram13_run0 := by decide +kernel

private def box29424_4_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_4_gram13_run0.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73ba63b763b39296819281b2616321a670a370734021303210a398b396b165a0846174b19270828732913265b19281a971a0519621842160219780a470734071402130832081203210a386a186a6849043b1927082))).map Grid.toRows)
private def box29424_4_gram13_run32 : Option (Grid 12) := box29424_4_gram13_run32Rows.map Grid.ofRows
private theorem box29424_4_gram13_run32_eq : (box29424_4_gram13_run0.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73ba63b763b39296819281b2616321a670a370734021303210a398b396b165a0846174b19270828732913265b19281a971a0519621842160219780a470734071402130832081203210a386a186a6849043b1927082)) = box29424_4_gram13_run32 := by decide +kernel

private def box29424_4_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_4_gram13_run32.bind (run row29424Orientation.signs 13 0x91b6b1a5ba73ba63b763b39296819281b2616321a670a3707340))).map Grid.toRows)
private def box29424_4_gram13_run64 : Option (Grid 12) := box29424_4_gram13_run64Rows.map Grid.ofRows
private theorem box29424_4_gram13_run64_eq : (box29424_4_gram13_run32.bind (run row29424Orientation.signs 13 0x91b6b1a5ba73ba63b763b39296819281b2616321a670a3707340)) = box29424_4_gram13_run64 := by decide +kernel

private theorem box29424_4_gram13_run : box29424_4_gram11_right.bind (run row29424Orientation.signs 77 0x91b6b1a5ba73ba63b763b39296819281b2616321a670a370734021303210a398b396b165a0846174b19270828732913265b19281a971a0519621842160219780a470734071402130832081203210a386a186a6849043b1927082973291329281b261862163219480a670a470874083408140213081203210b1656584a084a674617486728472b76276426042913292816021a470974032402140) = box29424_4_gram13_run64 :=
  run_from_eq row29424Orientation.signs 32 45 0x91b6b1a5ba73ba63b763b39296819281b2616321a670a370734021303210a398b396b165a0846174b19270828732913265b19281a971a0519621842160219780a470734071402130832081203210a386a186a6849043b1927082973291329281b261862163219480a670a470874083408140213081203210b1656584a084a674617486728472b76276426042913292816021a470974032402140 box29424_4_gram13_run0_eq (run_from_eq row29424Orientation.signs 32 13 0x91b6b1a5ba73ba63b763b39296819281b2616321a670a370734021303210a398b396b165a0846174b19270828732913265b19281a971a0519621842160219780a470734071402130832081203210a386a186a6849043b1927082 box29424_4_gram13_run32_eq (box29424_4_gram13_run64_eq))

def box29424_4_gram13 : Tree 12 := .close 77 0x91b6b1a5ba73ba63b763b39296819281b2616321a670a370734021303210a398b396b165a0846174b19270828732913265b19281a971a0519621842160219780a470734071402130832081203210a386a186a6849043b1927082973291329281b261862163219480a670a470874083408140213081203210b1656584a084a674617486728472b76276426042913292816021a470974032402140
private theorem box29424_4_gram13_checked : box29424_4_gram13.checkToFrom row29424Orientation.signs (fun _ => false) box29424_4_gram11_right = true :=
  Tree.checkToFrom_close_eq box29424_4_gram13_run (by decide +kernel)

def box29424_4_gram11 : Tree 12 := .split 27 0xa084a470a471a098a186a6846174217450739043a082a672867276219780948032808470734081407140a28790837082874083408420 2 4 (-121076355051708) box29424_4_gram12 box29424_4_gram13
private theorem box29424_4_gram11_checked : box29424_4_gram11.checkToFrom row29424Orientation.signs (fun _ => false) box29424_4_gram10_left = true :=
  Tree.checkToFrom_split_eq box29424_4_gram11_run box29424_4_gram11_left_eq box29424_4_gram11_right_eq box29424_4_gram12_checked box29424_4_gram13_checked

private def box29424_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_4_gram10_right.bind (run row29424Orientation.signs 8 0x61742174973176213270734071407082))).map Grid.toRows)
private def box29424_4_gram14_run0 : Option (Grid 12) := box29424_4_gram14_run0Rows.map Grid.ofRows
private theorem box29424_4_gram14_run0_eq : (box29424_4_gram10_right.bind (run row29424Orientation.signs 8 0x61742174973176213270734071407082)) = box29424_4_gram14_run0 := by decide +kernel

private theorem box29424_4_gram14_run : box29424_4_gram10_right.bind (run row29424Orientation.signs 8 0x61742174973176213270734071407082) = box29424_4_gram14_run0 :=
  box29424_4_gram14_run0_eq

private def box29424_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_4_gram14_run0 0 0 2 4 (-121076355051708) false).map Grid.toRows)
private def box29424_4_gram14_left : Option (Grid 12) := box29424_4_gram14_leftRows.map Grid.ofRows
private theorem box29424_4_gram14_left_eq : splitChild? row29424Orientation.signs box29424_4_gram14_run0 0 0 2 4 (-121076355051708) false = box29424_4_gram14_left := by decide +kernel

private def box29424_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_4_gram14_run0 0 0 2 4 (-121076355051708) true).map Grid.toRows)
private def box29424_4_gram14_right : Option (Grid 12) := box29424_4_gram14_rightRows.map Grid.ofRows
private theorem box29424_4_gram14_right_eq : splitChild? row29424Orientation.signs box29424_4_gram14_run0 0 0 2 4 (-121076355051708) true = box29424_4_gram14_right := by decide +kernel

private def box29424_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_4_gram14_left.bind (run row29424Orientation.signs 32 0x81b585a4b1929132b891b29192815471b861b261a4707140a09885a7a087b1659043b192a07270629132903265819281b2617541942187408140a287b165617421746074867284727162706287427642604291329281324081408420))).map Grid.toRows)
private def box29424_4_gram15_run0 : Option (Grid 12) := box29424_4_gram15_run0Rows.map Grid.ofRows
private theorem box29424_4_gram15_run0_eq : (box29424_4_gram14_left.bind (run row29424Orientation.signs 32 0x81b585a4b1929132b891b29192815471b861b261a4707140a09885a7a087b1659043b192a07270629132903265819281b2617541942187408140a287b165617421746074867284727162706287427642604291329281324081408420)) = box29424_4_gram15_run0 := by decide +kernel

private def box29424_4_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_4_gram15_run0.bind (run row29424Orientation.signs 14 0x81b585a4b1929132b891b29192815471b861b261a4707140a09885a7))).map Grid.toRows)
private def box29424_4_gram15_run32 : Option (Grid 12) := box29424_4_gram15_run32Rows.map Grid.ofRows
private theorem box29424_4_gram15_run32_eq : (box29424_4_gram15_run0.bind (run row29424Orientation.signs 14 0x81b585a4b1929132b891b29192815471b861b261a4707140a09885a7)) = box29424_4_gram15_run32 := by decide +kernel

private theorem box29424_4_gram15_run : box29424_4_gram14_left.bind (run row29424Orientation.signs 46 0x81b585a4b1929132b891b29192815471b861b261a4707140a09885a7a087b1659043b192a07270629132903265819281b2617541942187408140a287b165617421746074867284727162706287427642604291329281324081408420) = box29424_4_gram15_run32 :=
  run_from_eq row29424Orientation.signs 32 14 0x81b585a4b1929132b891b29192815471b861b261a4707140a09885a7a087b1659043b192a07270629132903265819281b2617541942187408140a287b165617421746074867284727162706287427642604291329281324081408420 box29424_4_gram15_run0_eq (box29424_4_gram15_run32_eq)

def box29424_4_gram15 : Tree 12 := .close 46 0x81b585a4b1929132b891b29192815471b861b261a4707140a09885a7a087b1659043b192a07270629132903265819281b2617541942187408140a287b165617421746074867284727162706287427642604291329281324081408420
private theorem box29424_4_gram15_checked : box29424_4_gram15.checkToFrom row29424Orientation.signs (fun _ => false) box29424_4_gram14_left = true :=
  Tree.checkToFrom_close_eq box29424_4_gram15_run (by decide +kernel)

private def box29424_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_4_gram14_right.bind (run row29424Orientation.signs 32 0xb1a5ba73b763b753b392b192a182913292815361b261a2516321213081203210a398a198b16565b352b35273b392b192913265b19281a971a186a684a67475b3b763b392b192973291329281a471b261526163212130832081203210b396b196b16565846174b76276429132968192819621862163213240814021408420))).map Grid.toRows)
private def box29424_4_gram16_run0 : Option (Grid 12) := box29424_4_gram16_run0Rows.map Grid.ofRows
private theorem box29424_4_gram16_run0_eq : (box29424_4_gram14_right.bind (run row29424Orientation.signs 32 0xb1a5ba73b763b753b392b192a182913292815361b261a2516321213081203210a398a198b16565b352b35273b392b192913265b19281a971a186a684a67475b3b763b392b192973291329281a471b261526163212130832081203210b396b196b16565846174b76276429132968192819621862163213240814021408420)) = box29424_4_gram16_run0 := by decide +kernel

private def box29424_4_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_4_gram16_run0.bind (run row29424Orientation.signs 31 0xb1a5ba73b763b753b392b192a182913292815361b261a2516321213081203210a398a198b16565b352b35273b392b192913265b19281a971a186a684a674))).map Grid.toRows)
private def box29424_4_gram16_run32 : Option (Grid 12) := box29424_4_gram16_run32Rows.map Grid.ofRows
private theorem box29424_4_gram16_run32_eq : (box29424_4_gram16_run0.bind (run row29424Orientation.signs 31 0xb1a5ba73b763b753b392b192a182913292815361b261a2516321213081203210a398a198b16565b352b35273b392b192913265b19281a971a186a684a674)) = box29424_4_gram16_run32 := by decide +kernel

private theorem box29424_4_gram16_run : box29424_4_gram14_right.bind (run row29424Orientation.signs 63 0xb1a5ba73b763b753b392b192a182913292815361b261a2516321213081203210a398a198b16565b352b35273b392b192913265b19281a971a186a684a67475b3b763b392b192973291329281a471b261526163212130832081203210b396b196b16565846174b76276429132968192819621862163213240814021408420) = box29424_4_gram16_run32 :=
  run_from_eq row29424Orientation.signs 32 31 0xb1a5ba73b763b753b392b192a182913292815361b261a2516321213081203210a398a198b16565b352b35273b392b192913265b19281a971a186a684a67475b3b763b392b192973291329281a471b261526163212130832081203210b396b196b16565846174b76276429132968192819621862163213240814021408420 box29424_4_gram16_run0_eq (box29424_4_gram16_run32_eq)

def box29424_4_gram16 : Tree 12 := .close 63 0xb1a5ba73b763b753b392b192a182913292815361b261a2516321213081203210a398a198b16565b352b35273b392b192913265b19281a971a186a684a67475b3b763b392b192973291329281a471b261526163212130832081203210b396b196b16565846174b76276429132968192819621862163213240814021408420
private theorem box29424_4_gram16_checked : box29424_4_gram16.checkToFrom row29424Orientation.signs (fun _ => false) box29424_4_gram14_right = true :=
  Tree.checkToFrom_close_eq box29424_4_gram16_run (by decide +kernel)

def box29424_4_gram14 : Tree 12 := .split 8 0x61742174973176213270734071407082 2 4 (-121076355051708) box29424_4_gram15 box29424_4_gram16
private theorem box29424_4_gram14_checked : box29424_4_gram14.checkToFrom row29424Orientation.signs (fun _ => false) box29424_4_gram10_right = true :=
  Tree.checkToFrom_split_eq box29424_4_gram14_run box29424_4_gram14_left_eq box29424_4_gram14_right_eq box29424_4_gram15_checked box29424_4_gram16_checked

def box29424_4_gram10 : Tree 12 := .split 11 0x70828472834187408140847281202174876484727642 0 8 (138271268604618) box29424_4_gram11 box29424_4_gram14
private theorem box29424_4_gram10_checked : box29424_4_gram10.checkToFrom row29424Orientation.signs (fun _ => false) box29424_4_gram8_right = true :=
  Tree.checkToFrom_split_eq box29424_4_gram10_run box29424_4_gram10_left_eq box29424_4_gram10_right_eq box29424_4_gram11_checked box29424_4_gram14_checked

def box29424_4_gram8 : Tree 12 := .split 1 0x8420 2 4 (-140343515282127) box29424_4_gram9 box29424_4_gram10
theorem box29424_4_gram8_checked : box29424_4_gram8.checkToFrom row29424Orientation.signs (fun _ => false) box29424_4_gram7_left = true :=
  Tree.checkToFrom_split_eq box29424_4_gram8_run box29424_4_gram8_left_eq box29424_4_gram8_right_eq box29424_4_gram9_checked box29424_4_gram10_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
