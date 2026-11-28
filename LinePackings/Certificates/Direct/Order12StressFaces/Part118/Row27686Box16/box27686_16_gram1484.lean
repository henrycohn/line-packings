module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_16_gram1484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1416_right.bind (run row27686Orientation.signs 6 0x321021303210213032a7a351))).map Grid.toRows)
private def box27686_16_gram1484_run0 : Option (Grid 12) := box27686_16_gram1484_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1484_run0_eq : (box27686_16_gram1416_right.bind (run row27686Orientation.signs 6 0x321021303210213032a7a351)) = box27686_16_gram1484_run0 := by decide +kernel

private theorem box27686_16_gram1484_run : box27686_16_gram1416_right.bind (run row27686Orientation.signs 6 0x321021303210213032a7a351) = box27686_16_gram1484_run0 :=
  box27686_16_gram1484_run0_eq

private def box27686_16_gram1484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1484_run0 0 0 1 7 (-85039339134659) false).map Grid.toRows)
private def box27686_16_gram1484_left : Option (Grid 12) := box27686_16_gram1484_leftRows.map Grid.ofRows
private theorem box27686_16_gram1484_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1484_run0 0 0 1 7 (-85039339134659) false = box27686_16_gram1484_left := by decide +kernel

private def box27686_16_gram1484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1484_run0 0 0 1 7 (-85039339134659) true).map Grid.toRows)
private def box27686_16_gram1484_right : Option (Grid 12) := box27686_16_gram1484_rightRows.map Grid.ofRows
private theorem box27686_16_gram1484_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1484_run0 0 0 1 7 (-85039339134659) true = box27686_16_gram1484_right := by decide +kernel

private def box27686_16_gram1485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1484_left.bind (run row27686Orientation.signs 3 0x71a571327531))).map Grid.toRows)
private def box27686_16_gram1485_run0 : Option (Grid 12) := box27686_16_gram1485_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1485_run0_eq : (box27686_16_gram1484_left.bind (run row27686Orientation.signs 3 0x71a571327531)) = box27686_16_gram1485_run0 := by decide +kernel

private theorem box27686_16_gram1485_run : box27686_16_gram1484_left.bind (run row27686Orientation.signs 3 0x71a571327531) = box27686_16_gram1485_run0 :=
  box27686_16_gram1485_run0_eq

def box27686_16_gram1485 : Tree 12 := .close 3 0x71a571327531
private theorem box27686_16_gram1485_checked : box27686_16_gram1485.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1484_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1485_run (by decide +kernel)

private theorem box27686_16_gram1486_run : box27686_16_gram1484_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram1484_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram1484_right

private def box27686_16_gram1486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1484_right 0 0 3 7 (159178235740855) false).map Grid.toRows)
private def box27686_16_gram1486_left : Option (Grid 12) := box27686_16_gram1486_leftRows.map Grid.ofRows
private theorem box27686_16_gram1486_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1484_right 0 0 3 7 (159178235740855) false = box27686_16_gram1486_left := by decide +kernel

private def box27686_16_gram1486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1484_right 0 0 3 7 (159178235740855) true).map Grid.toRows)
private def box27686_16_gram1486_right : Option (Grid 12) := box27686_16_gram1486_rightRows.map Grid.ofRows
private theorem box27686_16_gram1486_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1484_right 0 0 3 7 (159178235740855) true = box27686_16_gram1486_right := by decide +kernel

private theorem box27686_16_gram1487_run : box27686_16_gram1486_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram1486_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram1486_left

private def box27686_16_gram1487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1486_left 0 0 1 10 (160753824860104) false).map Grid.toRows)
private def box27686_16_gram1487_left : Option (Grid 12) := box27686_16_gram1487_leftRows.map Grid.ofRows
private theorem box27686_16_gram1487_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1486_left 0 0 1 10 (160753824860104) false = box27686_16_gram1487_left := by decide +kernel

private def box27686_16_gram1487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1486_left 0 0 1 10 (160753824860104) true).map Grid.toRows)
private def box27686_16_gram1487_right : Option (Grid 12) := box27686_16_gram1487_rightRows.map Grid.ofRows
private theorem box27686_16_gram1487_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1486_left 0 0 1 10 (160753824860104) true = box27686_16_gram1487_right := by decide +kernel

private theorem box27686_16_gram1488_run : box27686_16_gram1487_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram1487_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram1487_left

private def box27686_16_gram1488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1487_left 0 0 1 7 (-53635186766376) false).map Grid.toRows)
private def box27686_16_gram1488_left : Option (Grid 12) := box27686_16_gram1488_leftRows.map Grid.ofRows
private theorem box27686_16_gram1488_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1487_left 0 0 1 7 (-53635186766376) false = box27686_16_gram1488_left := by decide +kernel

private def box27686_16_gram1488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1487_left 0 0 1 7 (-53635186766376) true).map Grid.toRows)
private def box27686_16_gram1488_right : Option (Grid 12) := box27686_16_gram1488_rightRows.map Grid.ofRows
private theorem box27686_16_gram1488_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1487_left 0 0 1 7 (-53635186766376) true = box27686_16_gram1488_right := by decide +kernel

private def box27686_16_gram1489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1488_left.bind (run row27686Orientation.signs 7 0xa17575a1753171a5a17575a17531))).map Grid.toRows)
private def box27686_16_gram1489_run0 : Option (Grid 12) := box27686_16_gram1489_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1489_run0_eq : (box27686_16_gram1488_left.bind (run row27686Orientation.signs 7 0xa17575a1753171a5a17575a17531)) = box27686_16_gram1489_run0 := by decide +kernel

private theorem box27686_16_gram1489_run : box27686_16_gram1488_left.bind (run row27686Orientation.signs 7 0xa17575a1753171a5a17575a17531) = box27686_16_gram1489_run0 :=
  box27686_16_gram1489_run0_eq

def box27686_16_gram1489 : Tree 12 := .close 7 0xa17575a1753171a5a17575a17531
private theorem box27686_16_gram1489_checked : box27686_16_gram1489.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1488_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1489_run (by decide +kernel)

private theorem box27686_16_gram1490_run : box27686_16_gram1488_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram1488_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram1488_right

private def box27686_16_gram1490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1488_right 0 0 3 7 (135303309437561) false).map Grid.toRows)
private def box27686_16_gram1490_left : Option (Grid 12) := box27686_16_gram1490_leftRows.map Grid.ofRows
private theorem box27686_16_gram1490_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1488_right 0 0 3 7 (135303309437561) false = box27686_16_gram1490_left := by decide +kernel

private def box27686_16_gram1490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1488_right 0 0 3 7 (135303309437561) true).map Grid.toRows)
private def box27686_16_gram1490_right : Option (Grid 12) := box27686_16_gram1490_rightRows.map Grid.ofRows
private theorem box27686_16_gram1490_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1488_right 0 0 3 7 (135303309437561) true = box27686_16_gram1490_right := by decide +kernel

private def box27686_16_gram1491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1490_left.bind (run row27686Orientation.signs 1 0xa273))).map Grid.toRows)
private def box27686_16_gram1491_run0 : Option (Grid 12) := box27686_16_gram1491_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1491_run0_eq : (box27686_16_gram1490_left.bind (run row27686Orientation.signs 1 0xa273)) = box27686_16_gram1491_run0 := by decide +kernel

private theorem box27686_16_gram1491_run : box27686_16_gram1490_left.bind (run row27686Orientation.signs 1 0xa273) = box27686_16_gram1491_run0 :=
  box27686_16_gram1491_run0_eq

private def box27686_16_gram1491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1491_run0 0 0 1 10 (137666693116435) false).map Grid.toRows)
private def box27686_16_gram1491_left : Option (Grid 12) := box27686_16_gram1491_leftRows.map Grid.ofRows
private theorem box27686_16_gram1491_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1491_run0 0 0 1 10 (137666693116435) false = box27686_16_gram1491_left := by decide +kernel

private def box27686_16_gram1491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1491_run0 0 0 1 10 (137666693116435) true).map Grid.toRows)
private def box27686_16_gram1491_right : Option (Grid 12) := box27686_16_gram1491_rightRows.map Grid.ofRows
private theorem box27686_16_gram1491_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1491_run0 0 0 1 10 (137666693116435) true = box27686_16_gram1491_right := by decide +kernel

private theorem box27686_16_gram1492_run : box27686_16_gram1491_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram1491_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram1491_left

private def box27686_16_gram1492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1491_left 0 0 1 7 (-37933110582234) false).map Grid.toRows)
private def box27686_16_gram1492_left : Option (Grid 12) := box27686_16_gram1492_leftRows.map Grid.ofRows
private theorem box27686_16_gram1492_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1491_left 0 0 1 7 (-37933110582234) false = box27686_16_gram1492_left := by decide +kernel

private def box27686_16_gram1492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1491_left 0 0 1 7 (-37933110582234) true).map Grid.toRows)
private def box27686_16_gram1492_right : Option (Grid 12) := box27686_16_gram1492_rightRows.map Grid.ofRows
private theorem box27686_16_gram1492_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1491_left 0 0 1 7 (-37933110582234) true = box27686_16_gram1492_right := by decide +kernel

private def box27686_16_gram1493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1492_left.bind (run row27686Orientation.signs 19 0xa2713210213032104351a051405150312130321054715371213032a7504375a1a471a3714371))).map Grid.toRows)
private def box27686_16_gram1493_run0 : Option (Grid 12) := box27686_16_gram1493_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1493_run0_eq : (box27686_16_gram1492_left.bind (run row27686Orientation.signs 19 0xa2713210213032104351a051405150312130321054715371213032a7504375a1a471a3714371)) = box27686_16_gram1493_run0 := by decide +kernel

private theorem box27686_16_gram1493_run : box27686_16_gram1492_left.bind (run row27686Orientation.signs 19 0xa2713210213032104351a051405150312130321054715371213032a7504375a1a471a3714371) = box27686_16_gram1493_run0 :=
  box27686_16_gram1493_run0_eq

private def box27686_16_gram1493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1493_run0 0 0 3 7 (123365846285914) false).map Grid.toRows)
private def box27686_16_gram1493_left : Option (Grid 12) := box27686_16_gram1493_leftRows.map Grid.ofRows
private theorem box27686_16_gram1493_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1493_run0 0 0 3 7 (123365846285914) false = box27686_16_gram1493_left := by decide +kernel

private def box27686_16_gram1493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1493_run0 0 0 3 7 (123365846285914) true).map Grid.toRows)
private def box27686_16_gram1493_right : Option (Grid 12) := box27686_16_gram1493_rightRows.map Grid.ofRows
private theorem box27686_16_gram1493_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1493_run0 0 0 3 7 (123365846285914) true = box27686_16_gram1493_right := by decide +kernel

private def box27686_16_gram1494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1493_left.bind (run row27686Orientation.signs 10 0x2130321021303210213032a78073a37153717031))).map Grid.toRows)
private def box27686_16_gram1494_run0 : Option (Grid 12) := box27686_16_gram1494_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1494_run0_eq : (box27686_16_gram1493_left.bind (run row27686Orientation.signs 10 0x2130321021303210213032a78073a37153717031)) = box27686_16_gram1494_run0 := by decide +kernel

private theorem box27686_16_gram1494_run : box27686_16_gram1493_left.bind (run row27686Orientation.signs 10 0x2130321021303210213032a78073a37153717031) = box27686_16_gram1494_run0 :=
  box27686_16_gram1494_run0_eq

private def box27686_16_gram1494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1494_run0 0 0 1 10 (126123127244601) false).map Grid.toRows)
private def box27686_16_gram1494_left : Option (Grid 12) := box27686_16_gram1494_leftRows.map Grid.ofRows
private theorem box27686_16_gram1494_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1494_run0 0 0 1 10 (126123127244601) false = box27686_16_gram1494_left := by decide +kernel

private def box27686_16_gram1494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1494_run0 0 0 1 10 (126123127244601) true).map Grid.toRows)
private def box27686_16_gram1494_right : Option (Grid 12) := box27686_16_gram1494_rightRows.map Grid.ofRows
private theorem box27686_16_gram1494_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1494_run0 0 0 1 10 (126123127244601) true = box27686_16_gram1494_right := by decide +kernel

private def box27686_16_gram1495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1494_left.bind (run row27686Orientation.signs 32 0x108381a280a2826182a086b9967561757621984061a580439571a62184a0213061a597538043a271a05195415031a62184a03270213084938073914361525471537170515431403198a032a0a94043a787a35273a07376a275a152a1a471a371a271a051))).map Grid.toRows)
private def box27686_16_gram1495_run0 : Option (Grid 12) := box27686_16_gram1495_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1495_run0_eq : (box27686_16_gram1494_left.bind (run row27686Orientation.signs 32 0x108381a280a2826182a086b9967561757621984061a580439571a62184a0213061a597538043a271a05195415031a62184a03270213084938073914361525471537170515431403198a032a0a94043a787a35273a07376a275a152a1a471a371a271a051)) = box27686_16_gram1495_run0 := by decide +kernel

private def box27686_16_gram1495_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1495_run0.bind (run row27686Orientation.signs 18 0x108381a280a2826182a086b9967561757621984061a580439571a62184a0213061a59753))).map Grid.toRows)
private def box27686_16_gram1495_run32 : Option (Grid 12) := box27686_16_gram1495_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1495_run32_eq : (box27686_16_gram1495_run0.bind (run row27686Orientation.signs 18 0x108381a280a2826182a086b9967561757621984061a580439571a62184a0213061a59753)) = box27686_16_gram1495_run32 := by decide +kernel

private theorem box27686_16_gram1495_run : box27686_16_gram1494_left.bind (run row27686Orientation.signs 50 0x108381a280a2826182a086b9967561757621984061a580439571a62184a0213061a597538043a271a05195415031a62184a03270213084938073914361525471537170515431403198a032a0a94043a787a35273a07376a275a152a1a471a371a271a051) = box27686_16_gram1495_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x108381a280a2826182a086b9967561757621984061a580439571a62184a0213061a597538043a271a05195415031a62184a03270213084938073914361525471537170515431403198a032a0a94043a787a35273a07376a275a152a1a471a371a271a051 box27686_16_gram1495_run0_eq (box27686_16_gram1495_run32_eq)

def box27686_16_gram1495 : Tree 12 := .close 50 0x108381a280a2826182a086b9967561757621984061a580439571a62184a0213061a597538043a271a05195415031a62184a03270213084938073914361525471537170515431403198a032a0a94043a787a35273a07376a275a152a1a471a371a271a051
private theorem box27686_16_gram1495_checked : box27686_16_gram1495.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1494_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1495_run (by decide +kernel)

private def box27686_16_gram1496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1494_right.bind (run row27686Orientation.signs 9 0x312021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_16_gram1496_run0 : Option (Grid 12) := box27686_16_gram1496_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1496_run0_eq : (box27686_16_gram1494_right.bind (run row27686Orientation.signs 9 0x312021a7a2712130321032a721a7a371a271)) = box27686_16_gram1496_run0 := by decide +kernel

private theorem box27686_16_gram1496_run : box27686_16_gram1494_right.bind (run row27686Orientation.signs 9 0x312021a7a2712130321032a721a7a371a271) = box27686_16_gram1496_run0 :=
  box27686_16_gram1496_run0_eq

def box27686_16_gram1496 : Tree 12 := .close 9 0x312021a7a2712130321032a721a7a371a271
private theorem box27686_16_gram1496_checked : box27686_16_gram1496.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1494_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1496_run (by decide +kernel)

def box27686_16_gram1494 : Tree 12 := .split 10 0x2130321021303210213032a78073a37153717031 1 10 (126123127244601) box27686_16_gram1495 box27686_16_gram1496
private theorem box27686_16_gram1494_checked : box27686_16_gram1494.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1493_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1494_run box27686_16_gram1494_left_eq box27686_16_gram1494_right_eq box27686_16_gram1495_checked box27686_16_gram1496_checked

private def box27686_16_gram1497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1493_right.bind (run row27686Orientation.signs 32 0x98b686a598a385a3a983857387a2a382a372a27187618261a62198a082a0a9402130321086b996756175a983a0738073a472a372a2714271762198402130321042a787a380739753904387a276a261529571a2715271a4514051954154315231503184a082a08490983082304230213043a732a7a3758493a07380739143a372a3715371437175317031))).map Grid.toRows)
private def box27686_16_gram1497_run0 : Option (Grid 12) := box27686_16_gram1497_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1497_run0_eq : (box27686_16_gram1493_right.bind (run row27686Orientation.signs 32 0x98b686a598a385a3a983857387a2a382a372a27187618261a62198a082a0a9402130321086b996756175a983a0738073a472a372a2714271762198402130321042a787a380739753904387a276a261529571a2715271a4514051954154315231503184a082a08490983082304230213043a732a7a3758493a07380739143a372a3715371437175317031)) = box27686_16_gram1497_run0 := by decide +kernel

private def box27686_16_gram1497_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1497_run0.bind (run row27686Orientation.signs 32 0x98b686a598a385a3a983857387a2a382a372a27187618261a62198a082a0a9402130321086b996756175a983a0738073a472a372a2714271762198402130321042a787a3807397539043))).map Grid.toRows)
private def box27686_16_gram1497_run32 : Option (Grid 12) := box27686_16_gram1497_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1497_run32_eq : (box27686_16_gram1497_run0.bind (run row27686Orientation.signs 32 0x98b686a598a385a3a983857387a2a382a372a27187618261a62198a082a0a9402130321086b996756175a983a0738073a472a372a2714271762198402130321042a787a3807397539043)) = box27686_16_gram1497_run32 := by decide +kernel

private def box27686_16_gram1497_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1497_run32.bind (run row27686Orientation.signs 5 0x98b686a598a385a3a983))).map Grid.toRows)
private def box27686_16_gram1497_run64 : Option (Grid 12) := box27686_16_gram1497_run64Rows.map Grid.ofRows
private theorem box27686_16_gram1497_run64_eq : (box27686_16_gram1497_run32.bind (run row27686Orientation.signs 5 0x98b686a598a385a3a983)) = box27686_16_gram1497_run64 := by decide +kernel

private theorem box27686_16_gram1497_run : box27686_16_gram1493_right.bind (run row27686Orientation.signs 69 0x98b686a598a385a3a983857387a2a382a372a27187618261a62198a082a0a9402130321086b996756175a983a0738073a472a372a2714271762198402130321042a787a380739753904387a276a261529571a2715271a4514051954154315231503184a082a08490983082304230213043a732a7a3758493a07380739143a372a3715371437175317031) = box27686_16_gram1497_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x98b686a598a385a3a983857387a2a382a372a27187618261a62198a082a0a9402130321086b996756175a983a0738073a472a372a2714271762198402130321042a787a380739753904387a276a261529571a2715271a4514051954154315231503184a082a08490983082304230213043a732a7a3758493a07380739143a372a3715371437175317031 box27686_16_gram1497_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x98b686a598a385a3a983857387a2a382a372a27187618261a62198a082a0a9402130321086b996756175a983a0738073a472a372a2714271762198402130321042a787a3807397539043 box27686_16_gram1497_run32_eq (box27686_16_gram1497_run64_eq))

def box27686_16_gram1497 : Tree 12 := .close 69 0x98b686a598a385a3a983857387a2a382a372a27187618261a62198a082a0a9402130321086b996756175a983a0738073a472a372a2714271762198402130321042a787a380739753904387a276a261529571a2715271a4514051954154315231503184a082a08490983082304230213043a732a7a3758493a07380739143a372a3715371437175317031
private theorem box27686_16_gram1497_checked : box27686_16_gram1497.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1493_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1497_run (by decide +kernel)

def box27686_16_gram1493 : Tree 12 := .split 19 0xa2713210213032104351a051405150312130321054715371213032a7504375a1a471a3714371 3 7 (123365846285914) box27686_16_gram1494 box27686_16_gram1497
private theorem box27686_16_gram1493_checked : box27686_16_gram1493.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1492_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1493_run box27686_16_gram1493_left_eq box27686_16_gram1493_right_eq box27686_16_gram1494_checked box27686_16_gram1497_checked

private def box27686_16_gram1498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1492_right.bind (run row27686Orientation.signs 13 0x10a3a372a271321021a7a2712130321021a7a271213032a7a371))).map Grid.toRows)
private def box27686_16_gram1498_run0 : Option (Grid 12) := box27686_16_gram1498_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1498_run0_eq : (box27686_16_gram1492_right.bind (run row27686Orientation.signs 13 0x10a3a372a271321021a7a2712130321021a7a271213032a7a371)) = box27686_16_gram1498_run0 := by decide +kernel

private theorem box27686_16_gram1498_run : box27686_16_gram1492_right.bind (run row27686Orientation.signs 13 0x10a3a372a271321021a7a2712130321021a7a271213032a7a371) = box27686_16_gram1498_run0 :=
  box27686_16_gram1498_run0_eq

def box27686_16_gram1498 : Tree 12 := .close 13 0x10a3a372a271321021a7a2712130321021a7a271213032a7a371
private theorem box27686_16_gram1498_checked : box27686_16_gram1498.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1492_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1498_run (by decide +kernel)

def box27686_16_gram1492 : Tree 12 := .split 0 0x0 1 7 (-37933110582234) box27686_16_gram1493 box27686_16_gram1498
private theorem box27686_16_gram1492_checked : box27686_16_gram1492.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1491_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1492_run box27686_16_gram1492_left_eq box27686_16_gram1492_right_eq box27686_16_gram1493_checked box27686_16_gram1498_checked

private def box27686_16_gram1499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1491_right.bind (run row27686Orientation.signs 32 0x32a7a35153412130321043a732a7a372a271a35153412130321043a7a372a2712130321032a7a35153412130321043a732a7a372a271a35153412130321043a732a7a372a271a35153412130321043a7213032a754a1a471a351))).map Grid.toRows)
private def box27686_16_gram1499_run0 : Option (Grid 12) := box27686_16_gram1499_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1499_run0_eq : (box27686_16_gram1491_right.bind (run row27686Orientation.signs 32 0x32a7a35153412130321043a732a7a372a271a35153412130321043a7a372a2712130321032a7a35153412130321043a732a7a372a271a35153412130321043a732a7a372a271a35153412130321043a7213032a754a1a471a351)) = box27686_16_gram1499_run0 := by decide +kernel

private def box27686_16_gram1499_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1499_run0.bind (run row27686Orientation.signs 13 0x32a7a35153412130321043a732a7a372a271a351534121303210))).map Grid.toRows)
private def box27686_16_gram1499_run32 : Option (Grid 12) := box27686_16_gram1499_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1499_run32_eq : (box27686_16_gram1499_run0.bind (run row27686Orientation.signs 13 0x32a7a35153412130321043a732a7a372a271a351534121303210)) = box27686_16_gram1499_run32 := by decide +kernel

private theorem box27686_16_gram1499_run : box27686_16_gram1491_right.bind (run row27686Orientation.signs 45 0x32a7a35153412130321043a732a7a372a271a35153412130321043a7a372a2712130321032a7a35153412130321043a732a7a372a271a35153412130321043a732a7a372a271a35153412130321043a7213032a754a1a471a351) = box27686_16_gram1499_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x32a7a35153412130321043a732a7a372a271a35153412130321043a7a372a2712130321032a7a35153412130321043a732a7a372a271a35153412130321043a732a7a372a271a35153412130321043a7213032a754a1a471a351 box27686_16_gram1499_run0_eq (box27686_16_gram1499_run32_eq)

private def box27686_16_gram1499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1499_run32 0 0 1 7 (-37933110582234) false).map Grid.toRows)
private def box27686_16_gram1499_left : Option (Grid 12) := box27686_16_gram1499_leftRows.map Grid.ofRows
private theorem box27686_16_gram1499_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1499_run32 0 0 1 7 (-37933110582234) false = box27686_16_gram1499_left := by decide +kernel

private def box27686_16_gram1499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1499_run32 0 0 1 7 (-37933110582234) true).map Grid.toRows)
private def box27686_16_gram1499_right : Option (Grid 12) := box27686_16_gram1499_rightRows.map Grid.ofRows
private theorem box27686_16_gram1499_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1499_run32 0 0 1 7 (-37933110582234) true = box27686_16_gram1499_right := by decide +kernel

private def box27686_16_gram1500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1499_left.bind (run row27686Orientation.signs 7 0x321032a721a7a371a27121303210))).map Grid.toRows)
private def box27686_16_gram1500_run0 : Option (Grid 12) := box27686_16_gram1500_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1500_run0_eq : (box27686_16_gram1499_left.bind (run row27686Orientation.signs 7 0x321032a721a7a371a27121303210)) = box27686_16_gram1500_run0 := by decide +kernel

private theorem box27686_16_gram1500_run : box27686_16_gram1499_left.bind (run row27686Orientation.signs 7 0x321032a721a7a371a27121303210) = box27686_16_gram1500_run0 :=
  box27686_16_gram1500_run0_eq

def box27686_16_gram1500 : Tree 12 := .close 7 0x321032a721a7a371a27121303210
private theorem box27686_16_gram1500_checked : box27686_16_gram1500.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1499_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1500_run (by decide +kernel)

private def box27686_16_gram1501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1499_right.bind (run row27686Orientation.signs 2 0x321021a7))).map Grid.toRows)
private def box27686_16_gram1501_run0 : Option (Grid 12) := box27686_16_gram1501_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1501_run0_eq : (box27686_16_gram1499_right.bind (run row27686Orientation.signs 2 0x321021a7)) = box27686_16_gram1501_run0 := by decide +kernel

private theorem box27686_16_gram1501_run : box27686_16_gram1499_right.bind (run row27686Orientation.signs 2 0x321021a7) = box27686_16_gram1501_run0 :=
  box27686_16_gram1501_run0_eq

def box27686_16_gram1501 : Tree 12 := .close 2 0x321021a7
private theorem box27686_16_gram1501_checked : box27686_16_gram1501.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1499_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1501_run (by decide +kernel)

def box27686_16_gram1499 : Tree 12 := .split 45 0x32a7a35153412130321043a732a7a372a271a35153412130321043a7a372a2712130321032a7a35153412130321043a732a7a372a271a35153412130321043a732a7a372a271a35153412130321043a7213032a754a1a471a351 1 7 (-37933110582234) box27686_16_gram1500 box27686_16_gram1501
private theorem box27686_16_gram1499_checked : box27686_16_gram1499.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1491_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1499_run box27686_16_gram1499_left_eq box27686_16_gram1499_right_eq box27686_16_gram1500_checked box27686_16_gram1501_checked

def box27686_16_gram1491 : Tree 12 := .split 1 0xa273 1 10 (137666693116435) box27686_16_gram1492 box27686_16_gram1499
private theorem box27686_16_gram1491_checked : box27686_16_gram1491.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1490_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1491_run box27686_16_gram1491_left_eq box27686_16_gram1491_right_eq box27686_16_gram1492_checked box27686_16_gram1499_checked

private def box27686_16_gram1502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1490_right.bind (run row27686Orientation.signs 30 0xa372a271a25152312130321032a7a3212130321032a7a271a3212130321032a7a3212130321032a7a271a32121303210a271213032a7a273a3713271))).map Grid.toRows)
private def box27686_16_gram1502_run0 : Option (Grid 12) := box27686_16_gram1502_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1502_run0_eq : (box27686_16_gram1490_right.bind (run row27686Orientation.signs 30 0xa372a271a25152312130321032a7a3212130321032a7a271a3212130321032a7a3212130321032a7a271a32121303210a271213032a7a273a3713271)) = box27686_16_gram1502_run0 := by decide +kernel

private theorem box27686_16_gram1502_run : box27686_16_gram1490_right.bind (run row27686Orientation.signs 30 0xa372a271a25152312130321032a7a3212130321032a7a271a3212130321032a7a3212130321032a7a271a32121303210a271213032a7a273a3713271) = box27686_16_gram1502_run0 :=
  box27686_16_gram1502_run0_eq

def box27686_16_gram1502 : Tree 12 := .close 30 0xa372a271a25152312130321032a7a3212130321032a7a271a3212130321032a7a3212130321032a7a271a32121303210a271213032a7a273a3713271
private theorem box27686_16_gram1502_checked : box27686_16_gram1502.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1490_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1502_run (by decide +kernel)

def box27686_16_gram1490 : Tree 12 := .split 0 0x0 3 7 (135303309437561) box27686_16_gram1491 box27686_16_gram1502
private theorem box27686_16_gram1490_checked : box27686_16_gram1490.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1488_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1490_run box27686_16_gram1490_left_eq box27686_16_gram1490_right_eq box27686_16_gram1491_checked box27686_16_gram1502_checked

def box27686_16_gram1488 : Tree 12 := .split 0 0x0 1 7 (-53635186766376) box27686_16_gram1489 box27686_16_gram1490
private theorem box27686_16_gram1488_checked : box27686_16_gram1488.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1487_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1488_run box27686_16_gram1488_left_eq box27686_16_gram1488_right_eq box27686_16_gram1489_checked box27686_16_gram1490_checked

private def box27686_16_gram1503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1487_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351))).map Grid.toRows)
private def box27686_16_gram1503_run0 : Option (Grid 12) := box27686_16_gram1503_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1503_run0_eq : (box27686_16_gram1487_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351)) = box27686_16_gram1503_run0 := by decide +kernel

private theorem box27686_16_gram1503_run : box27686_16_gram1487_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351) = box27686_16_gram1503_run0 :=
  box27686_16_gram1503_run0_eq

def box27686_16_gram1503 : Tree 12 := .close 11 0xa372a25152312130321032a7a273213032a7a273a351
private theorem box27686_16_gram1503_checked : box27686_16_gram1503.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1487_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1503_run (by decide +kernel)

def box27686_16_gram1487 : Tree 12 := .split 0 0x0 1 10 (160753824860104) box27686_16_gram1488 box27686_16_gram1503
private theorem box27686_16_gram1487_checked : box27686_16_gram1487.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1486_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1487_run box27686_16_gram1487_left_eq box27686_16_gram1487_right_eq box27686_16_gram1488_checked box27686_16_gram1503_checked

private def box27686_16_gram1504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1486_right.bind (run row27686Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27686_16_gram1504_run0 : Option (Grid 12) := box27686_16_gram1504_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1504_run0_eq : (box27686_16_gram1486_right.bind (run row27686Orientation.signs 1 0x7043)) = box27686_16_gram1504_run0 := by decide +kernel

private theorem box27686_16_gram1504_run : box27686_16_gram1486_right.bind (run row27686Orientation.signs 1 0x7043) = box27686_16_gram1504_run0 :=
  box27686_16_gram1504_run0_eq

def box27686_16_gram1504 : Tree 12 := .close 1 0x7043
private theorem box27686_16_gram1504_checked : box27686_16_gram1504.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1486_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1504_run (by decide +kernel)

def box27686_16_gram1486 : Tree 12 := .split 0 0x0 3 7 (159178235740855) box27686_16_gram1487 box27686_16_gram1504
private theorem box27686_16_gram1486_checked : box27686_16_gram1486.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1484_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1486_run box27686_16_gram1486_left_eq box27686_16_gram1486_right_eq box27686_16_gram1487_checked box27686_16_gram1504_checked

def box27686_16_gram1484 : Tree 12 := .split 6 0x321021303210213032a7a351 1 7 (-85039339134659) box27686_16_gram1485 box27686_16_gram1486
theorem box27686_16_gram1484_checked : box27686_16_gram1484.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1416_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1484_run box27686_16_gram1484_left_eq box27686_16_gram1484_right_eq box27686_16_gram1485_checked box27686_16_gram1486_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
