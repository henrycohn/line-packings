module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_17_gram1552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1480_right.bind (run row27686Orientation.signs 4 0x3210213032a7a351))).map Grid.toRows)
private def box27686_17_gram1552_run0 : Option (Grid 12) := box27686_17_gram1552_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1552_run0_eq : (box27686_17_gram1480_right.bind (run row27686Orientation.signs 4 0x3210213032a7a351)) = box27686_17_gram1552_run0 := by decide +kernel

private theorem box27686_17_gram1552_run : box27686_17_gram1480_right.bind (run row27686Orientation.signs 4 0x3210213032a7a351) = box27686_17_gram1552_run0 :=
  box27686_17_gram1552_run0_eq

private def box27686_17_gram1552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1552_run0 0 0 1 7 (-84620288259222) false).map Grid.toRows)
private def box27686_17_gram1552_left : Option (Grid 12) := box27686_17_gram1552_leftRows.map Grid.ofRows
private theorem box27686_17_gram1552_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1552_run0 0 0 1 7 (-84620288259222) false = box27686_17_gram1552_left := by decide +kernel

private def box27686_17_gram1552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1552_run0 0 0 1 7 (-84620288259222) true).map Grid.toRows)
private def box27686_17_gram1552_right : Option (Grid 12) := box27686_17_gram1552_rightRows.map Grid.ofRows
private theorem box27686_17_gram1552_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1552_run0 0 0 1 7 (-84620288259222) true = box27686_17_gram1552_right := by decide +kernel

private def box27686_17_gram1553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1552_left.bind (run row27686Orientation.signs 3 0x71a571327531))).map Grid.toRows)
private def box27686_17_gram1553_run0 : Option (Grid 12) := box27686_17_gram1553_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1553_run0_eq : (box27686_17_gram1552_left.bind (run row27686Orientation.signs 3 0x71a571327531)) = box27686_17_gram1553_run0 := by decide +kernel

private theorem box27686_17_gram1553_run : box27686_17_gram1552_left.bind (run row27686Orientation.signs 3 0x71a571327531) = box27686_17_gram1553_run0 :=
  box27686_17_gram1553_run0_eq

def box27686_17_gram1553 : Tree 12 := .close 3 0x71a571327531
private theorem box27686_17_gram1553_checked : box27686_17_gram1553.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1552_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1553_run (by decide +kernel)

private theorem box27686_17_gram1554_run : box27686_17_gram1552_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram1552_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram1552_right

private def box27686_17_gram1554_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1552_right 0 0 3 7 (159420029128343) false).map Grid.toRows)
private def box27686_17_gram1554_left : Option (Grid 12) := box27686_17_gram1554_leftRows.map Grid.ofRows
private theorem box27686_17_gram1554_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1552_right 0 0 3 7 (159420029128343) false = box27686_17_gram1554_left := by decide +kernel

private def box27686_17_gram1554_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1552_right 0 0 3 7 (159420029128343) true).map Grid.toRows)
private def box27686_17_gram1554_right : Option (Grid 12) := box27686_17_gram1554_rightRows.map Grid.ofRows
private theorem box27686_17_gram1554_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1552_right 0 0 3 7 (159420029128343) true = box27686_17_gram1554_right := by decide +kernel

private theorem box27686_17_gram1555_run : box27686_17_gram1554_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram1554_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram1554_left

private def box27686_17_gram1555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1554_left 0 0 1 10 (161028099272603) false).map Grid.toRows)
private def box27686_17_gram1555_left : Option (Grid 12) := box27686_17_gram1555_leftRows.map Grid.ofRows
private theorem box27686_17_gram1555_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1554_left 0 0 1 10 (161028099272603) false = box27686_17_gram1555_left := by decide +kernel

private def box27686_17_gram1555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1554_left 0 0 1 10 (161028099272603) true).map Grid.toRows)
private def box27686_17_gram1555_right : Option (Grid 12) := box27686_17_gram1555_rightRows.map Grid.ofRows
private theorem box27686_17_gram1555_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1554_left 0 0 1 10 (161028099272603) true = box27686_17_gram1555_right := by decide +kernel

private theorem box27686_17_gram1556_run : box27686_17_gram1555_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram1555_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram1555_left

private def box27686_17_gram1556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1555_left 0 0 1 7 (-53697133223456) false).map Grid.toRows)
private def box27686_17_gram1556_left : Option (Grid 12) := box27686_17_gram1556_leftRows.map Grid.ofRows
private theorem box27686_17_gram1556_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1555_left 0 0 1 7 (-53697133223456) false = box27686_17_gram1556_left := by decide +kernel

private def box27686_17_gram1556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1555_left 0 0 1 7 (-53697133223456) true).map Grid.toRows)
private def box27686_17_gram1556_right : Option (Grid 12) := box27686_17_gram1556_rightRows.map Grid.ofRows
private theorem box27686_17_gram1556_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1555_left 0 0 1 7 (-53697133223456) true = box27686_17_gram1556_right := by decide +kernel

private def box27686_17_gram1557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1556_left.bind (run row27686Orientation.signs 5 0xa17575a1753171a57531))).map Grid.toRows)
private def box27686_17_gram1557_run0 : Option (Grid 12) := box27686_17_gram1557_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1557_run0_eq : (box27686_17_gram1556_left.bind (run row27686Orientation.signs 5 0xa17575a1753171a57531)) = box27686_17_gram1557_run0 := by decide +kernel

private theorem box27686_17_gram1557_run : box27686_17_gram1556_left.bind (run row27686Orientation.signs 5 0xa17575a1753171a57531) = box27686_17_gram1557_run0 :=
  box27686_17_gram1557_run0_eq

def box27686_17_gram1557 : Tree 12 := .close 5 0xa17575a1753171a57531
private theorem box27686_17_gram1557_checked : box27686_17_gram1557.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1556_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1557_run (by decide +kernel)

private theorem box27686_17_gram1558_run : box27686_17_gram1556_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram1556_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram1556_right

private def box27686_17_gram1558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1556_right 0 0 3 7 (135573640542060) false).map Grid.toRows)
private def box27686_17_gram1558_left : Option (Grid 12) := box27686_17_gram1558_leftRows.map Grid.ofRows
private theorem box27686_17_gram1558_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1556_right 0 0 3 7 (135573640542060) false = box27686_17_gram1558_left := by decide +kernel

private def box27686_17_gram1558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1556_right 0 0 3 7 (135573640542060) true).map Grid.toRows)
private def box27686_17_gram1558_right : Option (Grid 12) := box27686_17_gram1558_rightRows.map Grid.ofRows
private theorem box27686_17_gram1558_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1556_right 0 0 3 7 (135573640542060) true = box27686_17_gram1558_right := by decide +kernel

private def box27686_17_gram1559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1558_left.bind (run row27686Orientation.signs 1 0xa273))).map Grid.toRows)
private def box27686_17_gram1559_run0 : Option (Grid 12) := box27686_17_gram1559_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1559_run0_eq : (box27686_17_gram1558_left.bind (run row27686Orientation.signs 1 0xa273)) = box27686_17_gram1559_run0 := by decide +kernel

private theorem box27686_17_gram1559_run : box27686_17_gram1558_left.bind (run row27686Orientation.signs 1 0xa273) = box27686_17_gram1559_run0 :=
  box27686_17_gram1559_run0_eq

private def box27686_17_gram1559_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1559_run0 0 0 1 10 (137985745758451) false).map Grid.toRows)
private def box27686_17_gram1559_left : Option (Grid 12) := box27686_17_gram1559_leftRows.map Grid.ofRows
private theorem box27686_17_gram1559_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1559_run0 0 0 1 10 (137985745758451) false = box27686_17_gram1559_left := by decide +kernel

private def box27686_17_gram1559_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1559_run0 0 0 1 10 (137985745758451) true).map Grid.toRows)
private def box27686_17_gram1559_right : Option (Grid 12) := box27686_17_gram1559_rightRows.map Grid.ofRows
private theorem box27686_17_gram1559_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1559_run0 0 0 1 10 (137985745758451) true = box27686_17_gram1559_right := by decide +kernel

private theorem box27686_17_gram1560_run : box27686_17_gram1559_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram1559_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram1559_left

private def box27686_17_gram1560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1559_left 0 0 1 7 (-38235555705573) false).map Grid.toRows)
private def box27686_17_gram1560_left : Option (Grid 12) := box27686_17_gram1560_leftRows.map Grid.ofRows
private theorem box27686_17_gram1560_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1559_left 0 0 1 7 (-38235555705573) false = box27686_17_gram1560_left := by decide +kernel

private def box27686_17_gram1560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1559_left 0 0 1 7 (-38235555705573) true).map Grid.toRows)
private def box27686_17_gram1560_right : Option (Grid 12) := box27686_17_gram1560_rightRows.map Grid.ofRows
private theorem box27686_17_gram1560_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1559_left 0 0 1 7 (-38235555705573) true = box27686_17_gram1560_right := by decide +kernel

private def box27686_17_gram1561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1560_left.bind (run row27686Orientation.signs 16 0x3210a271a051405150312130321054715371213032a7504375a1a471a3714371))).map Grid.toRows)
private def box27686_17_gram1561_run0 : Option (Grid 12) := box27686_17_gram1561_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1561_run0_eq : (box27686_17_gram1560_left.bind (run row27686Orientation.signs 16 0x3210a271a051405150312130321054715371213032a7504375a1a471a3714371)) = box27686_17_gram1561_run0 := by decide +kernel

private theorem box27686_17_gram1561_run : box27686_17_gram1560_left.bind (run row27686Orientation.signs 16 0x3210a271a051405150312130321054715371213032a7504375a1a471a3714371) = box27686_17_gram1561_run0 :=
  box27686_17_gram1561_run0_eq

private def box27686_17_gram1561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1561_run0 0 0 3 7 (123650446248919) false).map Grid.toRows)
private def box27686_17_gram1561_left : Option (Grid 12) := box27686_17_gram1561_leftRows.map Grid.ofRows
private theorem box27686_17_gram1561_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1561_run0 0 0 3 7 (123650446248919) false = box27686_17_gram1561_left := by decide +kernel

private def box27686_17_gram1561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1561_run0 0 0 3 7 (123650446248919) true).map Grid.toRows)
private def box27686_17_gram1561_right : Option (Grid 12) := box27686_17_gram1561_rightRows.map Grid.ofRows
private theorem box27686_17_gram1561_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1561_run0 0 0 3 7 (123650446248919) true = box27686_17_gram1561_right := by decide +kernel

private def box27686_17_gram1562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1561_left.bind (run row27686Orientation.signs 11 0x21303210213032108230213032a78073a37153717031))).map Grid.toRows)
private def box27686_17_gram1562_run0 : Option (Grid 12) := box27686_17_gram1562_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1562_run0_eq : (box27686_17_gram1561_left.bind (run row27686Orientation.signs 11 0x21303210213032108230213032a78073a37153717031)) = box27686_17_gram1562_run0 := by decide +kernel

private theorem box27686_17_gram1562_run : box27686_17_gram1561_left.bind (run row27686Orientation.signs 11 0x21303210213032108230213032a78073a37153717031) = box27686_17_gram1562_run0 :=
  box27686_17_gram1562_run0_eq

private def box27686_17_gram1562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1562_run0 0 0 1 10 (126464569001375) false).map Grid.toRows)
private def box27686_17_gram1562_left : Option (Grid 12) := box27686_17_gram1562_leftRows.map Grid.ofRows
private theorem box27686_17_gram1562_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1562_run0 0 0 1 10 (126464569001375) false = box27686_17_gram1562_left := by decide +kernel

private def box27686_17_gram1562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1562_run0 0 0 1 10 (126464569001375) true).map Grid.toRows)
private def box27686_17_gram1562_right : Option (Grid 12) := box27686_17_gram1562_rightRows.map Grid.ofRows
private theorem box27686_17_gram1562_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1562_run0 0 0 1 10 (126464569001375) true = box27686_17_gram1562_right := by decide +kernel

private def box27686_17_gram1563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1562_left.bind (run row27686Orientation.signs 32 0x81628132826182a086b996b898b69675617580438621762184a082a0984061a580439571a62184a0213061a5975391438043a2714351a051405195415031a62184a03270213084938073914361525471537170515431403198a032a0a94043a787a35273a07375a152a1a471a371a271a051))).map Grid.toRows)
private def box27686_17_gram1563_run0 : Option (Grid 12) := box27686_17_gram1563_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1563_run0_eq : (box27686_17_gram1562_left.bind (run row27686Orientation.signs 32 0x81628132826182a086b996b898b69675617580438621762184a082a0984061a580439571a62184a0213061a5975391438043a2714351a051405195415031a62184a03270213084938073914361525471537170515431403198a032a0a94043a787a35273a07375a152a1a471a371a271a051)) = box27686_17_gram1563_run0 := by decide +kernel

private def box27686_17_gram1563_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1563_run0.bind (run row27686Orientation.signs 25 0x81628132826182a086b996b898b69675617580438621762184a082a0984061a580439571a62184a0213061a5975391438043))).map Grid.toRows)
private def box27686_17_gram1563_run32 : Option (Grid 12) := box27686_17_gram1563_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1563_run32_eq : (box27686_17_gram1563_run0.bind (run row27686Orientation.signs 25 0x81628132826182a086b996b898b69675617580438621762184a082a0984061a580439571a62184a0213061a5975391438043)) = box27686_17_gram1563_run32 := by decide +kernel

private theorem box27686_17_gram1563_run : box27686_17_gram1562_left.bind (run row27686Orientation.signs 57 0x81628132826182a086b996b898b69675617580438621762184a082a0984061a580439571a62184a0213061a5975391438043a2714351a051405195415031a62184a03270213084938073914361525471537170515431403198a032a0a94043a787a35273a07375a152a1a471a371a271a051) = box27686_17_gram1563_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x81628132826182a086b996b898b69675617580438621762184a082a0984061a580439571a62184a0213061a5975391438043a2714351a051405195415031a62184a03270213084938073914361525471537170515431403198a032a0a94043a787a35273a07375a152a1a471a371a271a051 box27686_17_gram1563_run0_eq (box27686_17_gram1563_run32_eq)

def box27686_17_gram1563 : Tree 12 := .close 57 0x81628132826182a086b996b898b69675617580438621762184a082a0984061a580439571a62184a0213061a5975391438043a2714351a051405195415031a62184a03270213084938073914361525471537170515431403198a032a0a94043a787a35273a07375a152a1a471a371a271a051
private theorem box27686_17_gram1563_checked : box27686_17_gram1563.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1562_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1563_run (by decide +kernel)

private def box27686_17_gram1564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1562_right.bind (run row27686Orientation.signs 11 0x321032a721a7a271a3212130321032a721a7a371a271))).map Grid.toRows)
private def box27686_17_gram1564_run0 : Option (Grid 12) := box27686_17_gram1564_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1564_run0_eq : (box27686_17_gram1562_right.bind (run row27686Orientation.signs 11 0x321032a721a7a271a3212130321032a721a7a371a271)) = box27686_17_gram1564_run0 := by decide +kernel

private theorem box27686_17_gram1564_run : box27686_17_gram1562_right.bind (run row27686Orientation.signs 11 0x321032a721a7a271a3212130321032a721a7a371a271) = box27686_17_gram1564_run0 :=
  box27686_17_gram1564_run0_eq

def box27686_17_gram1564 : Tree 12 := .close 11 0x321032a721a7a271a3212130321032a721a7a371a271
private theorem box27686_17_gram1564_checked : box27686_17_gram1564.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1562_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1564_run (by decide +kernel)

def box27686_17_gram1562 : Tree 12 := .split 11 0x21303210213032108230213032a78073a37153717031 1 10 (126464569001375) box27686_17_gram1563 box27686_17_gram1564
private theorem box27686_17_gram1562_checked : box27686_17_gram1562.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1561_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1562_run box27686_17_gram1562_left_eq box27686_17_gram1562_right_eq box27686_17_gram1563_checked box27686_17_gram1564_checked

private def box27686_17_gram1565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1561_right.bind (run row27686Orientation.signs 32 0x98b698a3a983a382a3729671a2718261862198a082a0a9402130321086b996756175a983a0738073a472a3729571a2714271762198402130321042a787a361525271a4514051954154315231503184a08490983082304230213043a732a7a375a07380739143a3728471a371537143713271973175317031))).map Grid.toRows)
private def box27686_17_gram1565_run0 : Option (Grid 12) := box27686_17_gram1565_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1565_run0_eq : (box27686_17_gram1561_right.bind (run row27686Orientation.signs 32 0x98b698a3a983a382a3729671a2718261862198a082a0a9402130321086b996756175a983a0738073a472a3729571a2714271762198402130321042a787a361525271a4514051954154315231503184a08490983082304230213043a732a7a375a07380739143a3728471a371537143713271973175317031)) = box27686_17_gram1565_run0 := by decide +kernel

private def box27686_17_gram1565_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1565_run0.bind (run row27686Orientation.signs 28 0x98b698a3a983a382a3729671a2718261862198a082a0a9402130321086b996756175a983a0738073a472a3729571a2714271762198402130))).map Grid.toRows)
private def box27686_17_gram1565_run32 : Option (Grid 12) := box27686_17_gram1565_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1565_run32_eq : (box27686_17_gram1565_run0.bind (run row27686Orientation.signs 28 0x98b698a3a983a382a3729671a2718261862198a082a0a9402130321086b996756175a983a0738073a472a3729571a2714271762198402130)) = box27686_17_gram1565_run32 := by decide +kernel

private theorem box27686_17_gram1565_run : box27686_17_gram1561_right.bind (run row27686Orientation.signs 60 0x98b698a3a983a382a3729671a2718261862198a082a0a9402130321086b996756175a983a0738073a472a3729571a2714271762198402130321042a787a361525271a4514051954154315231503184a08490983082304230213043a732a7a375a07380739143a3728471a371537143713271973175317031) = box27686_17_gram1565_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x98b698a3a983a382a3729671a2718261862198a082a0a9402130321086b996756175a983a0738073a472a3729571a2714271762198402130321042a787a361525271a4514051954154315231503184a08490983082304230213043a732a7a375a07380739143a3728471a371537143713271973175317031 box27686_17_gram1565_run0_eq (box27686_17_gram1565_run32_eq)

def box27686_17_gram1565 : Tree 12 := .close 60 0x98b698a3a983a382a3729671a2718261862198a082a0a9402130321086b996756175a983a0738073a472a3729571a2714271762198402130321042a787a361525271a4514051954154315231503184a08490983082304230213043a732a7a375a07380739143a3728471a371537143713271973175317031
private theorem box27686_17_gram1565_checked : box27686_17_gram1565.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1561_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1565_run (by decide +kernel)

def box27686_17_gram1561 : Tree 12 := .split 16 0x3210a271a051405150312130321054715371213032a7504375a1a471a3714371 3 7 (123650446248919) box27686_17_gram1562 box27686_17_gram1565
private theorem box27686_17_gram1561_checked : box27686_17_gram1561.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1560_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1561_run box27686_17_gram1561_left_eq box27686_17_gram1561_right_eq box27686_17_gram1562_checked box27686_17_gram1565_checked

private def box27686_17_gram1566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1560_right.bind (run row27686Orientation.signs 14 0x10a3a372a2712130321021a7a2712130321021a7a271213032a7a371))).map Grid.toRows)
private def box27686_17_gram1566_run0 : Option (Grid 12) := box27686_17_gram1566_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1566_run0_eq : (box27686_17_gram1560_right.bind (run row27686Orientation.signs 14 0x10a3a372a2712130321021a7a2712130321021a7a271213032a7a371)) = box27686_17_gram1566_run0 := by decide +kernel

private theorem box27686_17_gram1566_run : box27686_17_gram1560_right.bind (run row27686Orientation.signs 14 0x10a3a372a2712130321021a7a2712130321021a7a271213032a7a371) = box27686_17_gram1566_run0 :=
  box27686_17_gram1566_run0_eq

def box27686_17_gram1566 : Tree 12 := .close 14 0x10a3a372a2712130321021a7a2712130321021a7a271213032a7a371
private theorem box27686_17_gram1566_checked : box27686_17_gram1566.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1560_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1566_run (by decide +kernel)

def box27686_17_gram1560 : Tree 12 := .split 0 0x0 1 7 (-38235555705573) box27686_17_gram1561 box27686_17_gram1566
private theorem box27686_17_gram1560_checked : box27686_17_gram1560.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1559_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1560_run box27686_17_gram1560_left_eq box27686_17_gram1560_right_eq box27686_17_gram1561_checked box27686_17_gram1566_checked

private def box27686_17_gram1567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1559_right.bind (run row27686Orientation.signs 32 0x32a7a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a321a271213032102130321032a7a35153412130321043a732a7a372a271a35153412130321043a7a372a27121303210213032a754a1a351))).map Grid.toRows)
private def box27686_17_gram1567_run0 : Option (Grid 12) := box27686_17_gram1567_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1567_run0_eq : (box27686_17_gram1559_right.bind (run row27686Orientation.signs 32 0x32a7a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a321a271213032102130321032a7a35153412130321043a732a7a372a271a35153412130321043a7a372a27121303210213032a754a1a351)) = box27686_17_gram1567_run0 := by decide +kernel

private def box27686_17_gram1567_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1567_run0.bind (run row27686Orientation.signs 16 0x32a7a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271))).map Grid.toRows)
private def box27686_17_gram1567_run32 : Option (Grid 12) := box27686_17_gram1567_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1567_run32_eq : (box27686_17_gram1567_run0.bind (run row27686Orientation.signs 16 0x32a7a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271)) = box27686_17_gram1567_run32 := by decide +kernel

private theorem box27686_17_gram1567_run : box27686_17_gram1559_right.bind (run row27686Orientation.signs 48 0x32a7a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a321a271213032102130321032a7a35153412130321043a732a7a372a271a35153412130321043a7a372a27121303210213032a754a1a351) = box27686_17_gram1567_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x32a7a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a321a271213032102130321032a7a35153412130321043a732a7a372a271a35153412130321043a7a372a27121303210213032a754a1a351 box27686_17_gram1567_run0_eq (box27686_17_gram1567_run32_eq)

private def box27686_17_gram1567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1567_run32 0 0 1 7 (-38235555705573) false).map Grid.toRows)
private def box27686_17_gram1567_left : Option (Grid 12) := box27686_17_gram1567_leftRows.map Grid.ofRows
private theorem box27686_17_gram1567_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1567_run32 0 0 1 7 (-38235555705573) false = box27686_17_gram1567_left := by decide +kernel

private def box27686_17_gram1567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1567_run32 0 0 1 7 (-38235555705573) true).map Grid.toRows)
private def box27686_17_gram1567_right : Option (Grid 12) := box27686_17_gram1567_rightRows.map Grid.ofRows
private theorem box27686_17_gram1567_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1567_run32 0 0 1 7 (-38235555705573) true = box27686_17_gram1567_right := by decide +kernel

private def box27686_17_gram1568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1567_left.bind (run row27686Orientation.signs 3 0x321021a7a271))).map Grid.toRows)
private def box27686_17_gram1568_run0 : Option (Grid 12) := box27686_17_gram1568_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1568_run0_eq : (box27686_17_gram1567_left.bind (run row27686Orientation.signs 3 0x321021a7a271)) = box27686_17_gram1568_run0 := by decide +kernel

private theorem box27686_17_gram1568_run : box27686_17_gram1567_left.bind (run row27686Orientation.signs 3 0x321021a7a271) = box27686_17_gram1568_run0 :=
  box27686_17_gram1568_run0_eq

def box27686_17_gram1568 : Tree 12 := .close 3 0x321021a7a271
private theorem box27686_17_gram1568_checked : box27686_17_gram1568.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1567_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1568_run (by decide +kernel)

private def box27686_17_gram1569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1567_right.bind (run row27686Orientation.signs 4 0x21a7a27121303210))).map Grid.toRows)
private def box27686_17_gram1569_run0 : Option (Grid 12) := box27686_17_gram1569_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1569_run0_eq : (box27686_17_gram1567_right.bind (run row27686Orientation.signs 4 0x21a7a27121303210)) = box27686_17_gram1569_run0 := by decide +kernel

private theorem box27686_17_gram1569_run : box27686_17_gram1567_right.bind (run row27686Orientation.signs 4 0x21a7a27121303210) = box27686_17_gram1569_run0 :=
  box27686_17_gram1569_run0_eq

def box27686_17_gram1569 : Tree 12 := .close 4 0x21a7a27121303210
private theorem box27686_17_gram1569_checked : box27686_17_gram1569.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1567_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1569_run (by decide +kernel)

def box27686_17_gram1567 : Tree 12 := .split 48 0x32a7a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a321a271213032102130321032a7a35153412130321043a732a7a372a271a35153412130321043a7a372a27121303210213032a754a1a351 1 7 (-38235555705573) box27686_17_gram1568 box27686_17_gram1569
private theorem box27686_17_gram1567_checked : box27686_17_gram1567.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1559_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1567_run box27686_17_gram1567_left_eq box27686_17_gram1567_right_eq box27686_17_gram1568_checked box27686_17_gram1569_checked

def box27686_17_gram1559 : Tree 12 := .split 1 0xa273 1 10 (137985745758451) box27686_17_gram1560 box27686_17_gram1567
private theorem box27686_17_gram1559_checked : box27686_17_gram1559.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1558_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1559_run box27686_17_gram1559_left_eq box27686_17_gram1559_right_eq box27686_17_gram1560_checked box27686_17_gram1567_checked

private def box27686_17_gram1570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1558_right.bind (run row27686Orientation.signs 32 0xa072a0327032a271a2515231a3212130321032a7a132a3212130321032a7a372a271a3212130321032a7a271a3212130321032a7a073a271a32121303210a2712130321032a7a2732173a3713271))).map Grid.toRows)
private def box27686_17_gram1570_run0 : Option (Grid 12) := box27686_17_gram1570_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1570_run0_eq : (box27686_17_gram1558_right.bind (run row27686Orientation.signs 32 0xa072a0327032a271a2515231a3212130321032a7a132a3212130321032a7a372a271a3212130321032a7a271a3212130321032a7a073a271a32121303210a2712130321032a7a2732173a3713271)) = box27686_17_gram1570_run0 := by decide +kernel

private def box27686_17_gram1570_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1570_run0.bind (run row27686Orientation.signs 7 0xa072a0327032a271a2515231a321))).map Grid.toRows)
private def box27686_17_gram1570_run32 : Option (Grid 12) := box27686_17_gram1570_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1570_run32_eq : (box27686_17_gram1570_run0.bind (run row27686Orientation.signs 7 0xa072a0327032a271a2515231a321)) = box27686_17_gram1570_run32 := by decide +kernel

private theorem box27686_17_gram1570_run : box27686_17_gram1558_right.bind (run row27686Orientation.signs 39 0xa072a0327032a271a2515231a3212130321032a7a132a3212130321032a7a372a271a3212130321032a7a271a3212130321032a7a073a271a32121303210a2712130321032a7a2732173a3713271) = box27686_17_gram1570_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xa072a0327032a271a2515231a3212130321032a7a132a3212130321032a7a372a271a3212130321032a7a271a3212130321032a7a073a271a32121303210a2712130321032a7a2732173a3713271 box27686_17_gram1570_run0_eq (box27686_17_gram1570_run32_eq)

def box27686_17_gram1570 : Tree 12 := .close 39 0xa072a0327032a271a2515231a3212130321032a7a132a3212130321032a7a372a271a3212130321032a7a271a3212130321032a7a073a271a32121303210a2712130321032a7a2732173a3713271
private theorem box27686_17_gram1570_checked : box27686_17_gram1570.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1558_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1570_run (by decide +kernel)

def box27686_17_gram1558 : Tree 12 := .split 0 0x0 3 7 (135573640542060) box27686_17_gram1559 box27686_17_gram1570
private theorem box27686_17_gram1558_checked : box27686_17_gram1558.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1556_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1558_run box27686_17_gram1558_left_eq box27686_17_gram1558_right_eq box27686_17_gram1559_checked box27686_17_gram1570_checked

def box27686_17_gram1556 : Tree 12 := .split 0 0x0 1 7 (-53697133223456) box27686_17_gram1557 box27686_17_gram1558
private theorem box27686_17_gram1556_checked : box27686_17_gram1556.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1555_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1556_run box27686_17_gram1556_left_eq box27686_17_gram1556_right_eq box27686_17_gram1557_checked box27686_17_gram1558_checked

private def box27686_17_gram1571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1555_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351))).map Grid.toRows)
private def box27686_17_gram1571_run0 : Option (Grid 12) := box27686_17_gram1571_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1571_run0_eq : (box27686_17_gram1555_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351)) = box27686_17_gram1571_run0 := by decide +kernel

private theorem box27686_17_gram1571_run : box27686_17_gram1555_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351) = box27686_17_gram1571_run0 :=
  box27686_17_gram1571_run0_eq

def box27686_17_gram1571 : Tree 12 := .close 11 0xa372a25152312130321032a7a273213032a7a273a351
private theorem box27686_17_gram1571_checked : box27686_17_gram1571.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1555_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1571_run (by decide +kernel)

def box27686_17_gram1555 : Tree 12 := .split 0 0x0 1 10 (161028099272603) box27686_17_gram1556 box27686_17_gram1571
private theorem box27686_17_gram1555_checked : box27686_17_gram1555.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1554_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1555_run box27686_17_gram1555_left_eq box27686_17_gram1555_right_eq box27686_17_gram1556_checked box27686_17_gram1571_checked

private def box27686_17_gram1572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1554_right.bind (run row27686Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27686_17_gram1572_run0 : Option (Grid 12) := box27686_17_gram1572_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1572_run0_eq : (box27686_17_gram1554_right.bind (run row27686Orientation.signs 1 0x7043)) = box27686_17_gram1572_run0 := by decide +kernel

private theorem box27686_17_gram1572_run : box27686_17_gram1554_right.bind (run row27686Orientation.signs 1 0x7043) = box27686_17_gram1572_run0 :=
  box27686_17_gram1572_run0_eq

def box27686_17_gram1572 : Tree 12 := .close 1 0x7043
private theorem box27686_17_gram1572_checked : box27686_17_gram1572.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1554_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1572_run (by decide +kernel)

def box27686_17_gram1554 : Tree 12 := .split 0 0x0 3 7 (159420029128343) box27686_17_gram1555 box27686_17_gram1572
private theorem box27686_17_gram1554_checked : box27686_17_gram1554.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1552_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1554_run box27686_17_gram1554_left_eq box27686_17_gram1554_right_eq box27686_17_gram1555_checked box27686_17_gram1572_checked

def box27686_17_gram1552 : Tree 12 := .split 4 0x3210213032a7a351 1 7 (-84620288259222) box27686_17_gram1553 box27686_17_gram1554
theorem box27686_17_gram1552_checked : box27686_17_gram1552.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1480_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1552_run box27686_17_gram1552_left_eq box27686_17_gram1552_right_eq box27686_17_gram1553_checked box27686_17_gram1554_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
