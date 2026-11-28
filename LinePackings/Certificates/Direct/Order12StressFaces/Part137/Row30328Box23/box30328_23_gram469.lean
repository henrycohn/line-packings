module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

/-! # Gram checks for row 30328 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_23_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram459_right.bind (run row30328Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30328_23_gram469_run0 : Option (Grid 12) := box30328_23_gram469_run0Rows.map Grid.ofRows
private theorem box30328_23_gram469_run0_eq : (box30328_23_gram459_right.bind (run row30328Orientation.signs 1 0x6052)) = box30328_23_gram469_run0 := by decide +kernel

private theorem box30328_23_gram469_run : box30328_23_gram459_right.bind (run row30328Orientation.signs 1 0x6052) = box30328_23_gram469_run0 :=
  box30328_23_gram469_run0_eq

private def box30328_23_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram469_run0 0 0 0 7 (71586646132273) false).map Grid.toRows)
private def box30328_23_gram469_left : Option (Grid 12) := box30328_23_gram469_leftRows.map Grid.ofRows
private theorem box30328_23_gram469_left_eq : splitChild? row30328Orientation.signs box30328_23_gram469_run0 0 0 0 7 (71586646132273) false = box30328_23_gram469_left := by decide +kernel

private def box30328_23_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram469_run0 0 0 0 7 (71586646132273) true).map Grid.toRows)
private def box30328_23_gram469_right : Option (Grid 12) := box30328_23_gram469_rightRows.map Grid.ofRows
private theorem box30328_23_gram469_right_eq : splitChild? row30328Orientation.signs box30328_23_gram469_run0 0 0 0 7 (71586646132273) true = box30328_23_gram469_right := by decide +kernel

private theorem box30328_23_gram470_run : box30328_23_gram469_left.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram469_left :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram469_left

private def box30328_23_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram469_left 0 0 5 7 (-86948049968411) false).map Grid.toRows)
private def box30328_23_gram470_left : Option (Grid 12) := box30328_23_gram470_leftRows.map Grid.ofRows
private theorem box30328_23_gram470_left_eq : splitChild? row30328Orientation.signs box30328_23_gram469_left 0 0 5 7 (-86948049968411) false = box30328_23_gram470_left := by decide +kernel

private def box30328_23_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram469_left 0 0 5 7 (-86948049968411) true).map Grid.toRows)
private def box30328_23_gram470_right : Option (Grid 12) := box30328_23_gram470_rightRows.map Grid.ofRows
private theorem box30328_23_gram470_right_eq : splitChild? row30328Orientation.signs box30328_23_gram469_left 0 0 5 7 (-86948049968411) true = box30328_23_gram470_right := by decide +kernel

private def box30328_23_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram470_left.bind (run row30328Orientation.signs 7 0x72b5b2a672a66052a6b765b7ba75))).map Grid.toRows)
private def box30328_23_gram471_run0 : Option (Grid 12) := box30328_23_gram471_run0Rows.map Grid.ofRows
private theorem box30328_23_gram471_run0_eq : (box30328_23_gram470_left.bind (run row30328Orientation.signs 7 0x72b5b2a672a66052a6b765b7ba75)) = box30328_23_gram471_run0 := by decide +kernel

private theorem box30328_23_gram471_run : box30328_23_gram470_left.bind (run row30328Orientation.signs 7 0x72b5b2a672a66052a6b765b7ba75) = box30328_23_gram471_run0 :=
  box30328_23_gram471_run0_eq

private def box30328_23_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram471_run0 0 0 0 5 (185448702706801) false).map Grid.toRows)
private def box30328_23_gram471_left : Option (Grid 12) := box30328_23_gram471_leftRows.map Grid.ofRows
private theorem box30328_23_gram471_left_eq : splitChild? row30328Orientation.signs box30328_23_gram471_run0 0 0 0 5 (185448702706801) false = box30328_23_gram471_left := by decide +kernel

private def box30328_23_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram471_run0 0 0 0 5 (185448702706801) true).map Grid.toRows)
private def box30328_23_gram471_right : Option (Grid 12) := box30328_23_gram471_rightRows.map Grid.ofRows
private theorem box30328_23_gram471_right_eq : splitChild? row30328Orientation.signs box30328_23_gram471_run0 0 0 0 5 (185448702706801) true = box30328_23_gram471_right := by decide +kernel

private def box30328_23_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram471_left.bind (run row30328Orientation.signs 11 0x6051657061707650652071a5a1656152605265702150))).map Grid.toRows)
private def box30328_23_gram472_run0 : Option (Grid 12) := box30328_23_gram472_run0Rows.map Grid.ofRows
private theorem box30328_23_gram472_run0_eq : (box30328_23_gram471_left.bind (run row30328Orientation.signs 11 0x6051657061707650652071a5a1656152605265702150)) = box30328_23_gram472_run0 := by decide +kernel

private theorem box30328_23_gram472_run : box30328_23_gram471_left.bind (run row30328Orientation.signs 11 0x6051657061707650652071a5a1656152605265702150) = box30328_23_gram472_run0 :=
  box30328_23_gram472_run0_eq

def box30328_23_gram472 : Tree 12 := .close 11 0x6051657061707650652071a5a1656152605265702150
private theorem box30328_23_gram472_checked : box30328_23_gram472.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram471_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram472_run (by decide +kernel)

private def box30328_23_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram471_right.bind (run row30328Orientation.signs 3 0x71a5a1522150))).map Grid.toRows)
private def box30328_23_gram473_run0 : Option (Grid 12) := box30328_23_gram473_run0Rows.map Grid.ofRows
private theorem box30328_23_gram473_run0_eq : (box30328_23_gram471_right.bind (run row30328Orientation.signs 3 0x71a5a1522150)) = box30328_23_gram473_run0 := by decide +kernel

private theorem box30328_23_gram473_run : box30328_23_gram471_right.bind (run row30328Orientation.signs 3 0x71a5a1522150) = box30328_23_gram473_run0 :=
  box30328_23_gram473_run0_eq

private def box30328_23_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram473_run0 0 0 0 7 (48814234817367) false).map Grid.toRows)
private def box30328_23_gram473_left : Option (Grid 12) := box30328_23_gram473_leftRows.map Grid.ofRows
private theorem box30328_23_gram473_left_eq : splitChild? row30328Orientation.signs box30328_23_gram473_run0 0 0 0 7 (48814234817367) false = box30328_23_gram473_left := by decide +kernel

private def box30328_23_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram473_run0 0 0 0 7 (48814234817367) true).map Grid.toRows)
private def box30328_23_gram473_right : Option (Grid 12) := box30328_23_gram473_rightRows.map Grid.ofRows
private theorem box30328_23_gram473_right_eq : splitChild? row30328Orientation.signs box30328_23_gram473_run0 0 0 0 7 (48814234817367) true = box30328_23_gram473_right := by decide +kernel

private def box30328_23_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram473_left.bind (run row30328Orientation.signs 7 0x5210506250216570217072507120))).map Grid.toRows)
private def box30328_23_gram474_run0 : Option (Grid 12) := box30328_23_gram474_run0Rows.map Grid.ofRows
private theorem box30328_23_gram474_run0_eq : (box30328_23_gram473_left.bind (run row30328Orientation.signs 7 0x5210506250216570217072507120)) = box30328_23_gram474_run0 := by decide +kernel

private theorem box30328_23_gram474_run : box30328_23_gram473_left.bind (run row30328Orientation.signs 7 0x5210506250216570217072507120) = box30328_23_gram474_run0 :=
  box30328_23_gram474_run0_eq

def box30328_23_gram474 : Tree 12 := .close 7 0x5210506250216570217072507120
private theorem box30328_23_gram474_checked : box30328_23_gram474.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram473_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram474_run (by decide +kernel)

private theorem box30328_23_gram475_run : box30328_23_gram473_right.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram473_right :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram473_right

private def box30328_23_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram473_right 0 0 5 7 (-106055121461776) false).map Grid.toRows)
private def box30328_23_gram475_left : Option (Grid 12) := box30328_23_gram475_leftRows.map Grid.ofRows
private theorem box30328_23_gram475_left_eq : splitChild? row30328Orientation.signs box30328_23_gram473_right 0 0 5 7 (-106055121461776) false = box30328_23_gram475_left := by decide +kernel

private def box30328_23_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram473_right 0 0 5 7 (-106055121461776) true).map Grid.toRows)
private def box30328_23_gram475_right : Option (Grid 12) := box30328_23_gram475_rightRows.map Grid.ofRows
private theorem box30328_23_gram475_right_eq : splitChild? row30328Orientation.signs box30328_23_gram473_right 0 0 5 7 (-106055121461776) true = box30328_23_gram475_right := by decide +kernel

private def box30328_23_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram475_left.bind (run row30328Orientation.signs 32 0x82b68673807380a28752a05182a072a06370873063b8a8b7a1b782b68673807380a2a0726072875271b082a072a08730b31063b882b6b3768673807380a23172b052a05182a0327063b8a8b782b68675b275a17587658073657271b072a06370b31063723172a0726072b052b071a05132708675b275a1758765657271b072a0b052b071a051b275a17571b072a0b052b071b251a05121707120a2b572b5b1a571a5a072a1522170b2a672a6a2b572b571a5b0a5a072a152a6b765b7b3a7b2a6a6b5a2b5ba75))).map Grid.toRows)
private def box30328_23_gram476_run0 : Option (Grid 12) := box30328_23_gram476_run0Rows.map Grid.ofRows
private theorem box30328_23_gram476_run0_eq : (box30328_23_gram475_left.bind (run row30328Orientation.signs 32 0x82b68673807380a28752a05182a072a06370873063b8a8b7a1b782b68673807380a2a0726072875271b082a072a08730b31063b882b6b3768673807380a23172b052a05182a0327063b8a8b782b68675b275a17587658073657271b072a06370b31063723172a0726072b052b071a05132708675b275a1758765657271b072a0b052b071a051b275a17571b072a0b052b071b251a05121707120a2b572b5b1a571a5a072a1522170b2a672a6a2b572b571a5b0a5a072a152a6b765b7b3a7b2a6a6b5a2b5ba75)) = box30328_23_gram476_run0 := by decide +kernel

private def box30328_23_gram476_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram476_run0.bind (run row30328Orientation.signs 32 0x82b68673807380a28752a05182a072a06370873063b8a8b7a1b782b68673807380a2a0726072875271b082a072a08730b31063b882b6b3768673807380a23172b052a05182a0327063b8a8b782b68675b275a17587658073657271b072a06370b31063723172a0726072b052b071a05132708675b275a1758765657271b072a0b052b071a051))).map Grid.toRows)
private def box30328_23_gram476_run32 : Option (Grid 12) := box30328_23_gram476_run32Rows.map Grid.ofRows
private theorem box30328_23_gram476_run32_eq : (box30328_23_gram476_run0.bind (run row30328Orientation.signs 32 0x82b68673807380a28752a05182a072a06370873063b8a8b7a1b782b68673807380a2a0726072875271b082a072a08730b31063b882b6b3768673807380a23172b052a05182a0327063b8a8b782b68675b275a17587658073657271b072a06370b31063723172a0726072b052b071a05132708675b275a1758765657271b072a0b052b071a051)) = box30328_23_gram476_run32 := by decide +kernel

private def box30328_23_gram476_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram476_run32.bind (run row30328Orientation.signs 32 0x82b68673807380a28752a05182a072a06370873063b8a8b7a1b782b68673807380a2a0726072875271b082a072a08730b31063b882b6b3768673807380a23172b052a05182a0))).map Grid.toRows)
private def box30328_23_gram476_run64 : Option (Grid 12) := box30328_23_gram476_run64Rows.map Grid.ofRows
private theorem box30328_23_gram476_run64_eq : (box30328_23_gram476_run32.bind (run row30328Orientation.signs 32 0x82b68673807380a28752a05182a072a06370873063b8a8b7a1b782b68673807380a2a0726072875271b082a072a08730b31063b882b6b3768673807380a23172b052a05182a0)) = box30328_23_gram476_run64 := by decide +kernel

private def box30328_23_gram476_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram476_run64.bind (run row30328Orientation.signs 3 0x82b686738073))).map Grid.toRows)
private def box30328_23_gram476_run96 : Option (Grid 12) := box30328_23_gram476_run96Rows.map Grid.ofRows
private theorem box30328_23_gram476_run96_eq : (box30328_23_gram476_run64.bind (run row30328Orientation.signs 3 0x82b686738073)) = box30328_23_gram476_run96 := by decide +kernel

private theorem box30328_23_gram476_run : box30328_23_gram475_left.bind (run row30328Orientation.signs 99 0x82b68673807380a28752a05182a072a06370873063b8a8b7a1b782b68673807380a2a0726072875271b082a072a08730b31063b882b6b3768673807380a23172b052a05182a0327063b8a8b782b68675b275a17587658073657271b072a06370b31063723172a0726072b052b071a05132708675b275a1758765657271b072a0b052b071a051b275a17571b072a0b052b071b251a05121707120a2b572b5b1a571a5a072a1522170b2a672a6a2b572b571a5b0a5a072a152a6b765b7b3a7b2a6a6b5a2b5ba75) = box30328_23_gram476_run96 :=
  run_from_eq row30328Orientation.signs 32 67 0x82b68673807380a28752a05182a072a06370873063b8a8b7a1b782b68673807380a2a0726072875271b082a072a08730b31063b882b6b3768673807380a23172b052a05182a0327063b8a8b782b68675b275a17587658073657271b072a06370b31063723172a0726072b052b071a05132708675b275a1758765657271b072a0b052b071a051b275a17571b072a0b052b071b251a05121707120a2b572b5b1a571a5a072a1522170b2a672a6a2b572b571a5b0a5a072a152a6b765b7b3a7b2a6a6b5a2b5ba75 box30328_23_gram476_run0_eq (run_from_eq row30328Orientation.signs 32 35 0x82b68673807380a28752a05182a072a06370873063b8a8b7a1b782b68673807380a2a0726072875271b082a072a08730b31063b882b6b3768673807380a23172b052a05182a0327063b8a8b782b68675b275a17587658073657271b072a06370b31063723172a0726072b052b071a05132708675b275a1758765657271b072a0b052b071a051 box30328_23_gram476_run32_eq (run_from_eq row30328Orientation.signs 32 3 0x82b68673807380a28752a05182a072a06370873063b8a8b7a1b782b68673807380a2a0726072875271b082a072a08730b31063b882b6b3768673807380a23172b052a05182a0 box30328_23_gram476_run64_eq (box30328_23_gram476_run96_eq)))

private def box30328_23_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram476_run96 0 0 0 5 (196834908364254) false).map Grid.toRows)
private def box30328_23_gram476_left : Option (Grid 12) := box30328_23_gram476_leftRows.map Grid.ofRows
private theorem box30328_23_gram476_left_eq : splitChild? row30328Orientation.signs box30328_23_gram476_run96 0 0 0 5 (196834908364254) false = box30328_23_gram476_left := by decide +kernel

private def box30328_23_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram476_run96 0 0 0 5 (196834908364254) true).map Grid.toRows)
private def box30328_23_gram476_right : Option (Grid 12) := box30328_23_gram476_rightRows.map Grid.ofRows
private theorem box30328_23_gram476_right_eq : splitChild? row30328Orientation.signs box30328_23_gram476_run96 0 0 0 5 (196834908364254) true = box30328_23_gram476_right := by decide +kernel

private def box30328_23_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram476_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_23_gram477_run0 : Option (Grid 12) := box30328_23_gram477_run0Rows.map Grid.ofRows
private theorem box30328_23_gram477_run0_eq : (box30328_23_gram476_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_23_gram477_run0 := by decide +kernel

private theorem box30328_23_gram477_run : box30328_23_gram476_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_23_gram477_run0 :=
  box30328_23_gram477_run0_eq

def box30328_23_gram477 : Tree 12 := .close 1 0x7150
private theorem box30328_23_gram477_checked : box30328_23_gram477.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram476_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram477_run (by decide +kernel)

private def box30328_23_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram476_right.bind (run row30328Orientation.signs 8 0x807387a280a2a87282a072a08730a820))).map Grid.toRows)
private def box30328_23_gram478_run0 : Option (Grid 12) := box30328_23_gram478_run0Rows.map Grid.ofRows
private theorem box30328_23_gram478_run0_eq : (box30328_23_gram476_right.bind (run row30328Orientation.signs 8 0x807387a280a2a87282a072a08730a820)) = box30328_23_gram478_run0 := by decide +kernel

private theorem box30328_23_gram478_run : box30328_23_gram476_right.bind (run row30328Orientation.signs 8 0x807387a280a2a87282a072a08730a820) = box30328_23_gram478_run0 :=
  box30328_23_gram478_run0_eq

def box30328_23_gram478 : Tree 12 := .close 8 0x807387a280a2a87282a072a08730a820
private theorem box30328_23_gram478_checked : box30328_23_gram478.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram476_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram478_run (by decide +kernel)

def box30328_23_gram476 : Tree 12 := .split 99 0x82b68673807380a28752a05182a072a06370873063b8a8b7a1b782b68673807380a2a0726072875271b082a072a08730b31063b882b6b3768673807380a23172b052a05182a0327063b8a8b782b68675b275a17587658073657271b072a06370b31063723172a0726072b052b071a05132708675b275a1758765657271b072a0b052b071a051b275a17571b072a0b052b071b251a05121707120a2b572b5b1a571a5a072a1522170b2a672a6a2b572b571a5b0a5a072a152a6b765b7b3a7b2a6a6b5a2b5ba75 0 5 (196834908364254) box30328_23_gram477 box30328_23_gram478
private theorem box30328_23_gram476_checked : box30328_23_gram476.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram475_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram476_run box30328_23_gram476_left_eq box30328_23_gram476_right_eq box30328_23_gram477_checked box30328_23_gram478_checked

private def box30328_23_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram475_right.bind (run row30328Orientation.signs 5 0x76506520607550626570))).map Grid.toRows)
private def box30328_23_gram479_run0 : Option (Grid 12) := box30328_23_gram479_run0Rows.map Grid.ofRows
private theorem box30328_23_gram479_run0_eq : (box30328_23_gram475_right.bind (run row30328Orientation.signs 5 0x76506520607550626570)) = box30328_23_gram479_run0 := by decide +kernel

private theorem box30328_23_gram479_run : box30328_23_gram475_right.bind (run row30328Orientation.signs 5 0x76506520607550626570) = box30328_23_gram479_run0 :=
  box30328_23_gram479_run0_eq

def box30328_23_gram479 : Tree 12 := .close 5 0x76506520607550626570
private theorem box30328_23_gram479_checked : box30328_23_gram479.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram475_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram479_run (by decide +kernel)

def box30328_23_gram475 : Tree 12 := .split 0 0x0 5 7 (-106055121461776) box30328_23_gram476 box30328_23_gram479
private theorem box30328_23_gram475_checked : box30328_23_gram475.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram473_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram475_run box30328_23_gram475_left_eq box30328_23_gram475_right_eq box30328_23_gram476_checked box30328_23_gram479_checked

def box30328_23_gram473 : Tree 12 := .split 3 0x71a5a1522150 0 7 (48814234817367) box30328_23_gram474 box30328_23_gram475
private theorem box30328_23_gram473_checked : box30328_23_gram473.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram471_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram473_run box30328_23_gram473_left_eq box30328_23_gram473_right_eq box30328_23_gram474_checked box30328_23_gram475_checked

def box30328_23_gram471 : Tree 12 := .split 7 0x72b5b2a672a66052a6b765b7ba75 0 5 (185448702706801) box30328_23_gram472 box30328_23_gram473
private theorem box30328_23_gram471_checked : box30328_23_gram471.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram470_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram471_run box30328_23_gram471_left_eq box30328_23_gram471_right_eq box30328_23_gram472_checked box30328_23_gram473_checked

private def box30328_23_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram470_right.bind (run row30328Orientation.signs 3 0x607550626570))).map Grid.toRows)
private def box30328_23_gram480_run0 : Option (Grid 12) := box30328_23_gram480_run0Rows.map Grid.ofRows
private theorem box30328_23_gram480_run0_eq : (box30328_23_gram470_right.bind (run row30328Orientation.signs 3 0x607550626570)) = box30328_23_gram480_run0 := by decide +kernel

private theorem box30328_23_gram480_run : box30328_23_gram470_right.bind (run row30328Orientation.signs 3 0x607550626570) = box30328_23_gram480_run0 :=
  box30328_23_gram480_run0_eq

def box30328_23_gram480 : Tree 12 := .close 3 0x607550626570
private theorem box30328_23_gram480_checked : box30328_23_gram480.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram470_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram480_run (by decide +kernel)

def box30328_23_gram470 : Tree 12 := .split 0 0x0 5 7 (-86948049968411) box30328_23_gram471 box30328_23_gram480
private theorem box30328_23_gram470_checked : box30328_23_gram470.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram469_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram470_run box30328_23_gram470_left_eq box30328_23_gram470_right_eq box30328_23_gram471_checked box30328_23_gram480_checked

private def box30328_23_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram469_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_23_gram481_run0 : Option (Grid 12) := box30328_23_gram481_run0Rows.map Grid.ofRows
private theorem box30328_23_gram481_run0_eq : (box30328_23_gram469_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_23_gram481_run0 := by decide +kernel

private theorem box30328_23_gram481_run : box30328_23_gram469_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_23_gram481_run0 :=
  box30328_23_gram481_run0_eq

private def box30328_23_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram481_run0 0 0 5 7 (-86948049968411) false).map Grid.toRows)
private def box30328_23_gram481_left : Option (Grid 12) := box30328_23_gram481_leftRows.map Grid.ofRows
private theorem box30328_23_gram481_left_eq : splitChild? row30328Orientation.signs box30328_23_gram481_run0 0 0 5 7 (-86948049968411) false = box30328_23_gram481_left := by decide +kernel

private def box30328_23_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram481_run0 0 0 5 7 (-86948049968411) true).map Grid.toRows)
private def box30328_23_gram481_right : Option (Grid 12) := box30328_23_gram481_rightRows.map Grid.ofRows
private theorem box30328_23_gram481_right_eq : splitChild? row30328Orientation.signs box30328_23_gram481_run0 0 0 5 7 (-86948049968411) true = box30328_23_gram481_right := by decide +kernel

private def box30328_23_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram481_left.bind (run row30328Orientation.signs 8 0xb2a672a672b5a6b7b2a687b5a6b5ba75))).map Grid.toRows)
private def box30328_23_gram482_run0 : Option (Grid 12) := box30328_23_gram482_run0Rows.map Grid.ofRows
private theorem box30328_23_gram482_run0_eq : (box30328_23_gram481_left.bind (run row30328Orientation.signs 8 0xb2a672a672b5a6b7b2a687b5a6b5ba75)) = box30328_23_gram482_run0 := by decide +kernel

private theorem box30328_23_gram482_run : box30328_23_gram481_left.bind (run row30328Orientation.signs 8 0xb2a672a672b5a6b7b2a687b5a6b5ba75) = box30328_23_gram482_run0 :=
  box30328_23_gram482_run0_eq

private def box30328_23_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram482_run0 0 0 0 5 (185448702706801) false).map Grid.toRows)
private def box30328_23_gram482_left : Option (Grid 12) := box30328_23_gram482_leftRows.map Grid.ofRows
private theorem box30328_23_gram482_left_eq : splitChild? row30328Orientation.signs box30328_23_gram482_run0 0 0 0 5 (185448702706801) false = box30328_23_gram482_left := by decide +kernel

private def box30328_23_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram482_run0 0 0 0 5 (185448702706801) true).map Grid.toRows)
private def box30328_23_gram482_right : Option (Grid 12) := box30328_23_gram482_rightRows.map Grid.ofRows
private theorem box30328_23_gram482_right_eq : splitChild? row30328Orientation.signs box30328_23_gram482_run0 0 0 0 5 (185448702706801) true = box30328_23_gram482_right := by decide +kernel

private def box30328_23_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram482_left.bind (run row30328Orientation.signs 3 0xb05260522150))).map Grid.toRows)
private def box30328_23_gram483_run0 : Option (Grid 12) := box30328_23_gram483_run0Rows.map Grid.ofRows
private theorem box30328_23_gram483_run0_eq : (box30328_23_gram482_left.bind (run row30328Orientation.signs 3 0xb05260522150)) = box30328_23_gram483_run0 := by decide +kernel

private theorem box30328_23_gram483_run : box30328_23_gram482_left.bind (run row30328Orientation.signs 3 0xb05260522150) = box30328_23_gram483_run0 :=
  box30328_23_gram483_run0_eq

private def box30328_23_gram483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram483_run0 0 0 0 7 (94359057447178) false).map Grid.toRows)
private def box30328_23_gram483_left : Option (Grid 12) := box30328_23_gram483_leftRows.map Grid.ofRows
private theorem box30328_23_gram483_left_eq : splitChild? row30328Orientation.signs box30328_23_gram483_run0 0 0 0 7 (94359057447178) false = box30328_23_gram483_left := by decide +kernel

private def box30328_23_gram483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram483_run0 0 0 0 7 (94359057447178) true).map Grid.toRows)
private def box30328_23_gram483_right : Option (Grid 12) := box30328_23_gram483_rightRows.map Grid.ofRows
private theorem box30328_23_gram483_right_eq : splitChild? row30328Orientation.signs box30328_23_gram483_run0 0 0 0 7 (94359057447178) true = box30328_23_gram483_right := by decide +kernel

private def box30328_23_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram483_left.bind (run row30328Orientation.signs 1 0xa072))).map Grid.toRows)
private def box30328_23_gram484_run0 : Option (Grid 12) := box30328_23_gram484_run0Rows.map Grid.ofRows
private theorem box30328_23_gram484_run0_eq : (box30328_23_gram483_left.bind (run row30328Orientation.signs 1 0xa072)) = box30328_23_gram484_run0 := by decide +kernel

private theorem box30328_23_gram484_run : box30328_23_gram483_left.bind (run row30328Orientation.signs 1 0xa072) = box30328_23_gram484_run0 :=
  box30328_23_gram484_run0_eq

private def box30328_23_gram484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram484_run0 0 0 5 7 (-106055121461776) false).map Grid.toRows)
private def box30328_23_gram484_left : Option (Grid 12) := box30328_23_gram484_leftRows.map Grid.ofRows
private theorem box30328_23_gram484_left_eq : splitChild? row30328Orientation.signs box30328_23_gram484_run0 0 0 5 7 (-106055121461776) false = box30328_23_gram484_left := by decide +kernel

private def box30328_23_gram484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram484_run0 0 0 5 7 (-106055121461776) true).map Grid.toRows)
private def box30328_23_gram484_right : Option (Grid 12) := box30328_23_gram484_rightRows.map Grid.ofRows
private theorem box30328_23_gram484_right_eq : splitChild? row30328Orientation.signs box30328_23_gram484_run0 0 0 5 7 (-106055121461776) true = box30328_23_gram484_right := by decide +kernel

private def box30328_23_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram484_left.bind (run row30328Orientation.signs 32 0x76507620652060b8b0a7807360728752b0528052a05182a072a08730a8b7a0b782b680b68675b275a17587658073657260728752b052b271a05171b082a072a0a0b7b0a7a2b572b5b1a571a5a175b052a05171b08230a1207120a0b7b0a782b6b2a6a2b572b5b1a571a586758073b052a0513270a120a8b7a6b765b7a0b7b2a687b5a2b572b5ba75))).map Grid.toRows)
private def box30328_23_gram485_run0 : Option (Grid 12) := box30328_23_gram485_run0Rows.map Grid.ofRows
private theorem box30328_23_gram485_run0_eq : (box30328_23_gram484_left.bind (run row30328Orientation.signs 32 0x76507620652060b8b0a7807360728752b0528052a05182a072a08730a8b7a0b782b680b68675b275a17587658073657260728752b052b271a05171b082a072a0a0b7b0a7a2b572b5b1a571a5a175b052a05171b08230a1207120a0b7b0a782b6b2a6a2b572b5b1a571a586758073b052a0513270a120a8b7a6b765b7a0b7b2a687b5a2b572b5ba75)) = box30328_23_gram485_run0 := by decide +kernel

private def box30328_23_gram485_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram485_run0.bind (run row30328Orientation.signs 32 0x76507620652060b8b0a7807360728752b0528052a05182a072a08730a8b7a0b782b680b68675b275a17587658073657260728752b052b271a05171b082a072a0a0b7b0a7a2b572b5))).map Grid.toRows)
private def box30328_23_gram485_run32 : Option (Grid 12) := box30328_23_gram485_run32Rows.map Grid.ofRows
private theorem box30328_23_gram485_run32_eq : (box30328_23_gram485_run0.bind (run row30328Orientation.signs 32 0x76507620652060b8b0a7807360728752b0528052a05182a072a08730a8b7a0b782b680b68675b275a17587658073657260728752b052b271a05171b082a072a0a0b7b0a7a2b572b5)) = box30328_23_gram485_run32 := by decide +kernel

private def box30328_23_gram485_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram485_run32.bind (run row30328Orientation.signs 4 0x76507620652060b8))).map Grid.toRows)
private def box30328_23_gram485_run64 : Option (Grid 12) := box30328_23_gram485_run64Rows.map Grid.ofRows
private theorem box30328_23_gram485_run64_eq : (box30328_23_gram485_run32.bind (run row30328Orientation.signs 4 0x76507620652060b8)) = box30328_23_gram485_run64 := by decide +kernel

private theorem box30328_23_gram485_run : box30328_23_gram484_left.bind (run row30328Orientation.signs 68 0x76507620652060b8b0a7807360728752b0528052a05182a072a08730a8b7a0b782b680b68675b275a17587658073657260728752b052b271a05171b082a072a0a0b7b0a7a2b572b5b1a571a5a175b052a05171b08230a1207120a0b7b0a782b6b2a6a2b572b5b1a571a586758073b052a0513270a120a8b7a6b765b7a0b7b2a687b5a2b572b5ba75) = box30328_23_gram485_run64 :=
  run_from_eq row30328Orientation.signs 32 36 0x76507620652060b8b0a7807360728752b0528052a05182a072a08730a8b7a0b782b680b68675b275a17587658073657260728752b052b271a05171b082a072a0a0b7b0a7a2b572b5b1a571a5a175b052a05171b08230a1207120a0b7b0a782b6b2a6a2b572b5b1a571a586758073b052a0513270a120a8b7a6b765b7a0b7b2a687b5a2b572b5ba75 box30328_23_gram485_run0_eq (run_from_eq row30328Orientation.signs 32 4 0x76507620652060b8b0a7807360728752b0528052a05182a072a08730a8b7a0b782b680b68675b275a17587658073657260728752b052b271a05171b082a072a0a0b7b0a7a2b572b5 box30328_23_gram485_run32_eq (box30328_23_gram485_run64_eq))

def box30328_23_gram485 : Tree 12 := .close 68 0x76507620652060b8b0a7807360728752b0528052a05182a072a08730a8b7a0b782b680b68675b275a17587658073657260728752b052b271a05171b082a072a0a0b7b0a7a2b572b5b1a571a5a175b052a05171b08230a1207120a0b7b0a782b6b2a6a2b572b5b1a571a586758073b052a0513270a120a8b7a6b765b7a0b7b2a687b5a2b572b5ba75
private theorem box30328_23_gram485_checked : box30328_23_gram485.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram484_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram485_run (by decide +kernel)

private def box30328_23_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram484_right.bind (run row30328Orientation.signs 16 0x7150712050b672a6b0a6a076a6b576a571a5ba75b075a165b065615260526570))).map Grid.toRows)
private def box30328_23_gram486_run0 : Option (Grid 12) := box30328_23_gram486_run0Rows.map Grid.ofRows
private theorem box30328_23_gram486_run0_eq : (box30328_23_gram484_right.bind (run row30328Orientation.signs 16 0x7150712050b672a6b0a6a076a6b576a571a5ba75b075a165b065615260526570)) = box30328_23_gram486_run0 := by decide +kernel

private theorem box30328_23_gram486_run : box30328_23_gram484_right.bind (run row30328Orientation.signs 16 0x7150712050b672a6b0a6a076a6b576a571a5ba75b075a165b065615260526570) = box30328_23_gram486_run0 :=
  box30328_23_gram486_run0_eq

def box30328_23_gram486 : Tree 12 := .close 16 0x7150712050b672a6b0a6a076a6b576a571a5ba75b075a165b065615260526570
private theorem box30328_23_gram486_checked : box30328_23_gram486.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram484_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram486_run (by decide +kernel)

def box30328_23_gram484 : Tree 12 := .split 1 0xa072 5 7 (-106055121461776) box30328_23_gram485 box30328_23_gram486
private theorem box30328_23_gram484_checked : box30328_23_gram484.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram483_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram484_run box30328_23_gram484_left_eq box30328_23_gram484_right_eq box30328_23_gram485_checked box30328_23_gram486_checked

private def box30328_23_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram483_right.bind (run row30328Orientation.signs 4 0x8230a07380733270))).map Grid.toRows)
private def box30328_23_gram487_run0 : Option (Grid 12) := box30328_23_gram487_run0Rows.map Grid.ofRows
private theorem box30328_23_gram487_run0_eq : (box30328_23_gram483_right.bind (run row30328Orientation.signs 4 0x8230a07380733270)) = box30328_23_gram487_run0 := by decide +kernel

private theorem box30328_23_gram487_run : box30328_23_gram483_right.bind (run row30328Orientation.signs 4 0x8230a07380733270) = box30328_23_gram487_run0 :=
  box30328_23_gram487_run0_eq

private def box30328_23_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram487_run0 0 0 5 7 (-106055121461776) false).map Grid.toRows)
private def box30328_23_gram487_left : Option (Grid 12) := box30328_23_gram487_leftRows.map Grid.ofRows
private theorem box30328_23_gram487_left_eq : splitChild? row30328Orientation.signs box30328_23_gram487_run0 0 0 5 7 (-106055121461776) false = box30328_23_gram487_left := by decide +kernel

private def box30328_23_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram487_run0 0 0 5 7 (-106055121461776) true).map Grid.toRows)
private def box30328_23_gram487_right : Option (Grid 12) := box30328_23_gram487_rightRows.map Grid.ofRows
private theorem box30328_23_gram487_right_eq : splitChild? row30328Orientation.signs box30328_23_gram487_run0 0 0 5 7 (-106055121461776) true = box30328_23_gram487_right := by decide +kernel

private def box30328_23_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram487_left.bind (run row30328Orientation.signs 32 0x8752873282a032707260763063b8a8b782b6b37686758765b2656073605263708730652063b8b37686736073805282a063b8b376a2b572b5807363a263706372a072605272a03270a8b765b7b3a782b6b2a6a8b587b5a2b572b5a0b5ba758675))).map Grid.toRows)
private def box30328_23_gram488_run0 : Option (Grid 12) := box30328_23_gram488_run0Rows.map Grid.ofRows
private theorem box30328_23_gram488_run0_eq : (box30328_23_gram487_left.bind (run row30328Orientation.signs 32 0x8752873282a032707260763063b8a8b782b6b37686758765b2656073605263708730652063b8b37686736073805282a063b8b376a2b572b5807363a263706372a072605272a03270a8b765b7b3a782b6b2a6a8b587b5a2b572b5a0b5ba758675)) = box30328_23_gram488_run0 := by decide +kernel

private def box30328_23_gram488_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram488_run0.bind (run row30328Orientation.signs 16 0x8752873282a032707260763063b8a8b782b6b37686758765b265607360526370))).map Grid.toRows)
private def box30328_23_gram488_run32 : Option (Grid 12) := box30328_23_gram488_run32Rows.map Grid.ofRows
private theorem box30328_23_gram488_run32_eq : (box30328_23_gram488_run0.bind (run row30328Orientation.signs 16 0x8752873282a032707260763063b8a8b782b6b37686758765b265607360526370)) = box30328_23_gram488_run32 := by decide +kernel

private theorem box30328_23_gram488_run : box30328_23_gram487_left.bind (run row30328Orientation.signs 48 0x8752873282a032707260763063b8a8b782b6b37686758765b2656073605263708730652063b8b37686736073805282a063b8b376a2b572b5807363a263706372a072605272a03270a8b765b7b3a782b6b2a6a8b587b5a2b572b5a0b5ba758675) = box30328_23_gram488_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x8752873282a032707260763063b8a8b782b6b37686758765b2656073605263708730652063b8b37686736073805282a063b8b376a2b572b5807363a263706372a072605272a03270a8b765b7b3a782b6b2a6a8b587b5a2b572b5a0b5ba758675 box30328_23_gram488_run0_eq (box30328_23_gram488_run32_eq)

def box30328_23_gram488 : Tree 12 := .close 48 0x8752873282a032707260763063b8a8b782b6b37686758765b2656073605263708730652063b8b37686736073805282a063b8b376a2b572b5807363a263706372a072605272a03270a8b765b7b3a782b6b2a6a8b587b5a2b572b5a0b5ba758675
private theorem box30328_23_gram488_checked : box30328_23_gram488.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram487_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram488_run (by decide +kernel)

private def box30328_23_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram487_right.bind (run row30328Orientation.signs 12 0x7680873080b686758073b052605265b765a7b2a687b5ba75))).map Grid.toRows)
private def box30328_23_gram489_run0 : Option (Grid 12) := box30328_23_gram489_run0Rows.map Grid.ofRows
private theorem box30328_23_gram489_run0_eq : (box30328_23_gram487_right.bind (run row30328Orientation.signs 12 0x7680873080b686758073b052605265b765a7b2a687b5ba75)) = box30328_23_gram489_run0 := by decide +kernel

private theorem box30328_23_gram489_run : box30328_23_gram487_right.bind (run row30328Orientation.signs 12 0x7680873080b686758073b052605265b765a7b2a687b5ba75) = box30328_23_gram489_run0 :=
  box30328_23_gram489_run0_eq

def box30328_23_gram489 : Tree 12 := .close 12 0x7680873080b686758073b052605265b765a7b2a687b5ba75
private theorem box30328_23_gram489_checked : box30328_23_gram489.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram487_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram489_run (by decide +kernel)

def box30328_23_gram487 : Tree 12 := .split 4 0x8230a07380733270 5 7 (-106055121461776) box30328_23_gram488 box30328_23_gram489
private theorem box30328_23_gram487_checked : box30328_23_gram487.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram483_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram487_run box30328_23_gram487_left_eq box30328_23_gram487_right_eq box30328_23_gram488_checked box30328_23_gram489_checked

def box30328_23_gram483 : Tree 12 := .split 3 0xb05260522150 0 7 (94359057447178) box30328_23_gram484 box30328_23_gram487
private theorem box30328_23_gram483_checked : box30328_23_gram483.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram482_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram483_run box30328_23_gram483_left_eq box30328_23_gram483_right_eq box30328_23_gram484_checked box30328_23_gram487_checked

private theorem box30328_23_gram490_run : box30328_23_gram482_right.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram482_right :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram482_right

private def box30328_23_gram490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram482_right 0 0 0 7 (94359057447178) false).map Grid.toRows)
private def box30328_23_gram490_left : Option (Grid 12) := box30328_23_gram490_leftRows.map Grid.ofRows
private theorem box30328_23_gram490_left_eq : splitChild? row30328Orientation.signs box30328_23_gram482_right 0 0 0 7 (94359057447178) false = box30328_23_gram490_left := by decide +kernel

private def box30328_23_gram490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram482_right 0 0 0 7 (94359057447178) true).map Grid.toRows)
private def box30328_23_gram490_right : Option (Grid 12) := box30328_23_gram490_rightRows.map Grid.ofRows
private theorem box30328_23_gram490_right_eq : splitChild? row30328Orientation.signs box30328_23_gram482_right 0 0 0 7 (94359057447178) true = box30328_23_gram490_right := by decide +kernel

private theorem box30328_23_gram491_run : box30328_23_gram490_left.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram490_left :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram490_left

private def box30328_23_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram490_left 0 0 5 7 (-106055121461776) false).map Grid.toRows)
private def box30328_23_gram491_left : Option (Grid 12) := box30328_23_gram491_leftRows.map Grid.ofRows
private theorem box30328_23_gram491_left_eq : splitChild? row30328Orientation.signs box30328_23_gram490_left 0 0 5 7 (-106055121461776) false = box30328_23_gram491_left := by decide +kernel

private def box30328_23_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram490_left 0 0 5 7 (-106055121461776) true).map Grid.toRows)
private def box30328_23_gram491_right : Option (Grid 12) := box30328_23_gram491_rightRows.map Grid.ofRows
private theorem box30328_23_gram491_right_eq : splitChild? row30328Orientation.signs box30328_23_gram490_left 0 0 5 7 (-106055121461776) true = box30328_23_gram491_right := by decide +kernel

private def box30328_23_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram491_left.bind (run row30328Orientation.signs 7 0xa2b572b5b2a6a6b765b7b3a7ba75))).map Grid.toRows)
private def box30328_23_gram492_run0 : Option (Grid 12) := box30328_23_gram492_run0Rows.map Grid.ofRows
private theorem box30328_23_gram492_run0_eq : (box30328_23_gram491_left.bind (run row30328Orientation.signs 7 0xa2b572b5b2a6a6b765b7b3a7ba75)) = box30328_23_gram492_run0 := by decide +kernel

private theorem box30328_23_gram492_run : box30328_23_gram491_left.bind (run row30328Orientation.signs 7 0xa2b572b5b2a6a6b765b7b3a7ba75) = box30328_23_gram492_run0 :=
  box30328_23_gram492_run0_eq

private def box30328_23_gram492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram492_run0 0 0 0 5 (196834908364254) false).map Grid.toRows)
private def box30328_23_gram492_left : Option (Grid 12) := box30328_23_gram492_leftRows.map Grid.ofRows
private theorem box30328_23_gram492_left_eq : splitChild? row30328Orientation.signs box30328_23_gram492_run0 0 0 0 5 (196834908364254) false = box30328_23_gram492_left := by decide +kernel

private def box30328_23_gram492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram492_run0 0 0 0 5 (196834908364254) true).map Grid.toRows)
private def box30328_23_gram492_right : Option (Grid 12) := box30328_23_gram492_rightRows.map Grid.ofRows
private theorem box30328_23_gram492_right_eq : splitChild? row30328Orientation.signs box30328_23_gram492_run0 0 0 0 5 (196834908364254) true = box30328_23_gram492_right := by decide +kernel

private def box30328_23_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram492_left.bind (run row30328Orientation.signs 32 0x63b86587b387728586758765607363708730652063b860736072805282a072a06370b31063b882b67285a87586753172a0726072b071a051327087307120b3107285a17531728052b07182a032708730712082b67285a8758675805282a0873082b6a8758675805282a0873082b6a8758673805282a0873063b8a8b782b6b37686738052873063b882b68673805282a0b31063b88073b052a0516370b310a8b782b68675b275a1758765657263723172a0726072b052b071b251b051327071207210b1a571a5a1522150))).map Grid.toRows)
private def box30328_23_gram493_run0 : Option (Grid 12) := box30328_23_gram493_run0Rows.map Grid.ofRows
private theorem box30328_23_gram493_run0_eq : (box30328_23_gram492_left.bind (run row30328Orientation.signs 32 0x63b86587b387728586758765607363708730652063b860736072805282a072a06370b31063b882b67285a87586753172a0726072b071a051327087307120b3107285a17531728052b07182a032708730712082b67285a8758675805282a0873082b6a8758675805282a0873082b6a8758673805282a0873063b8a8b782b6b37686738052873063b882b68673805282a0b31063b88073b052a0516370b310a8b782b68675b275a1758765657263723172a0726072b052b071b251b051327071207210b1a571a5a1522150)) = box30328_23_gram493_run0 := by decide +kernel

private def box30328_23_gram493_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram493_run0.bind (run row30328Orientation.signs 32 0x63b86587b387728586758765607363708730652063b860736072805282a072a06370b31063b882b67285a87586753172a0726072b071a051327087307120b3107285a17531728052b07182a032708730712082b67285a8758675805282a0873082b6a8758675805282a0873082b6a8758673805282a0873063b8a8b782b6b37686738052873063b882b6))).map Grid.toRows)
private def box30328_23_gram493_run32 : Option (Grid 12) := box30328_23_gram493_run32Rows.map Grid.ofRows
private theorem box30328_23_gram493_run32_eq : (box30328_23_gram493_run0.bind (run row30328Orientation.signs 32 0x63b86587b387728586758765607363708730652063b860736072805282a072a06370b31063b882b67285a87586753172a0726072b071a051327087307120b3107285a17531728052b07182a032708730712082b67285a8758675805282a0873082b6a8758675805282a0873082b6a8758673805282a0873063b8a8b782b6b37686738052873063b882b6)) = box30328_23_gram493_run32 := by decide +kernel

private def box30328_23_gram493_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram493_run32.bind (run row30328Orientation.signs 32 0x63b86587b387728586758765607363708730652063b860736072805282a072a06370b31063b882b67285a87586753172a0726072b071a051327087307120b3107285a17531728052b071))).map Grid.toRows)
private def box30328_23_gram493_run64 : Option (Grid 12) := box30328_23_gram493_run64Rows.map Grid.ofRows
private theorem box30328_23_gram493_run64_eq : (box30328_23_gram493_run32.bind (run row30328Orientation.signs 32 0x63b86587b387728586758765607363708730652063b860736072805282a072a06370b31063b882b67285a87586753172a0726072b071a051327087307120b3107285a17531728052b071)) = box30328_23_gram493_run64 := by decide +kernel

private def box30328_23_gram493_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram493_run64.bind (run row30328Orientation.signs 5 0x63b86587b38772858675))).map Grid.toRows)
private def box30328_23_gram493_run96 : Option (Grid 12) := box30328_23_gram493_run96Rows.map Grid.ofRows
private theorem box30328_23_gram493_run96_eq : (box30328_23_gram493_run64.bind (run row30328Orientation.signs 5 0x63b86587b38772858675)) = box30328_23_gram493_run96 := by decide +kernel

private theorem box30328_23_gram493_run : box30328_23_gram492_left.bind (run row30328Orientation.signs 101 0x63b86587b387728586758765607363708730652063b860736072805282a072a06370b31063b882b67285a87586753172a0726072b071a051327087307120b3107285a17531728052b07182a032708730712082b67285a8758675805282a0873082b6a8758675805282a0873082b6a8758673805282a0873063b8a8b782b6b37686738052873063b882b68673805282a0b31063b88073b052a0516370b310a8b782b68675b275a1758765657263723172a0726072b052b071b251b051327071207210b1a571a5a1522150) = box30328_23_gram493_run96 :=
  run_from_eq row30328Orientation.signs 32 69 0x63b86587b387728586758765607363708730652063b860736072805282a072a06370b31063b882b67285a87586753172a0726072b071a051327087307120b3107285a17531728052b07182a032708730712082b67285a8758675805282a0873082b6a8758675805282a0873082b6a8758673805282a0873063b8a8b782b6b37686738052873063b882b68673805282a0b31063b88073b052a0516370b310a8b782b68675b275a1758765657263723172a0726072b052b071b251b051327071207210b1a571a5a1522150 box30328_23_gram493_run0_eq (run_from_eq row30328Orientation.signs 32 37 0x63b86587b387728586758765607363708730652063b860736072805282a072a06370b31063b882b67285a87586753172a0726072b071a051327087307120b3107285a17531728052b07182a032708730712082b67285a8758675805282a0873082b6a8758675805282a0873082b6a8758673805282a0873063b8a8b782b6b37686738052873063b882b6 box30328_23_gram493_run32_eq (run_from_eq row30328Orientation.signs 32 5 0x63b86587b387728586758765607363708730652063b860736072805282a072a06370b31063b882b67285a87586753172a0726072b071a051327087307120b3107285a17531728052b071 box30328_23_gram493_run64_eq (box30328_23_gram493_run96_eq)))

private def box30328_23_gram493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram493_run96 0 0 0 7 (82972851789725) false).map Grid.toRows)
private def box30328_23_gram493_left : Option (Grid 12) := box30328_23_gram493_leftRows.map Grid.ofRows
private theorem box30328_23_gram493_left_eq : splitChild? row30328Orientation.signs box30328_23_gram493_run96 0 0 0 7 (82972851789725) false = box30328_23_gram493_left := by decide +kernel

private def box30328_23_gram493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram493_run96 0 0 0 7 (82972851789725) true).map Grid.toRows)
private def box30328_23_gram493_right : Option (Grid 12) := box30328_23_gram493_rightRows.map Grid.ofRows
private theorem box30328_23_gram493_right_eq : splitChild? row30328Orientation.signs box30328_23_gram493_run96 0 0 0 7 (82972851789725) true = box30328_23_gram493_right := by decide +kernel

private def box30328_23_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram493_left.bind (run row30328Orientation.signs 3 0x765076206520))).map Grid.toRows)
private def box30328_23_gram494_run0 : Option (Grid 12) := box30328_23_gram494_run0Rows.map Grid.ofRows
private theorem box30328_23_gram494_run0_eq : (box30328_23_gram493_left.bind (run row30328Orientation.signs 3 0x765076206520)) = box30328_23_gram494_run0 := by decide +kernel

private theorem box30328_23_gram494_run : box30328_23_gram493_left.bind (run row30328Orientation.signs 3 0x765076206520) = box30328_23_gram494_run0 :=
  box30328_23_gram494_run0_eq

def box30328_23_gram494 : Tree 12 := .close 3 0x765076206520
private theorem box30328_23_gram494_checked : box30328_23_gram494.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram493_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram494_run (by decide +kernel)

private def box30328_23_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram493_right.bind (run row30328Orientation.signs 3 0x706360526370))).map Grid.toRows)
private def box30328_23_gram495_run0 : Option (Grid 12) := box30328_23_gram495_run0Rows.map Grid.ofRows
private theorem box30328_23_gram495_run0_eq : (box30328_23_gram493_right.bind (run row30328Orientation.signs 3 0x706360526370)) = box30328_23_gram495_run0 := by decide +kernel

private theorem box30328_23_gram495_run : box30328_23_gram493_right.bind (run row30328Orientation.signs 3 0x706360526370) = box30328_23_gram495_run0 :=
  box30328_23_gram495_run0_eq

def box30328_23_gram495 : Tree 12 := .close 3 0x706360526370
private theorem box30328_23_gram495_checked : box30328_23_gram495.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram493_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram495_run (by decide +kernel)

def box30328_23_gram493 : Tree 12 := .split 101 0x63b86587b387728586758765607363708730652063b860736072805282a072a06370b31063b882b67285a87586753172a0726072b071a051327087307120b3107285a17531728052b07182a032708730712082b67285a8758675805282a0873082b6a8758675805282a0873082b6a8758673805282a0873063b8a8b782b6b37686738052873063b882b68673805282a0b31063b88073b052a0516370b310a8b782b68675b275a1758765657263723172a0726072b052b071b251b051327071207210b1a571a5a1522150 0 7 (82972851789725) box30328_23_gram494 box30328_23_gram495
private theorem box30328_23_gram493_checked : box30328_23_gram493.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram492_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram493_run box30328_23_gram493_left_eq box30328_23_gram493_right_eq box30328_23_gram494_checked box30328_23_gram495_checked

private def box30328_23_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram492_right.bind (run row30328Orientation.signs 32 0x63b8b3768765867360526370652063b8b3768765867360526370652063b8b3768765867360526370652063b8b37687656052652063b8b376637060526372a05132706520721071a58675a152605221506520))).map Grid.toRows)
private def box30328_23_gram496_run0 : Option (Grid 12) := box30328_23_gram496_run0Rows.map Grid.ofRows
private theorem box30328_23_gram496_run0_eq : (box30328_23_gram492_right.bind (run row30328Orientation.signs 32 0x63b8b3768765867360526370652063b8b3768765867360526370652063b8b3768765867360526370652063b8b37687656052652063b8b376637060526372a05132706520721071a58675a152605221506520)) = box30328_23_gram496_run0 := by decide +kernel

private def box30328_23_gram496_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram496_run0.bind (run row30328Orientation.signs 9 0x63b8b3768765867360526370652063b8b376))).map Grid.toRows)
private def box30328_23_gram496_run32 : Option (Grid 12) := box30328_23_gram496_run32Rows.map Grid.ofRows
private theorem box30328_23_gram496_run32_eq : (box30328_23_gram496_run0.bind (run row30328Orientation.signs 9 0x63b8b3768765867360526370652063b8b376)) = box30328_23_gram496_run32 := by decide +kernel

private theorem box30328_23_gram496_run : box30328_23_gram492_right.bind (run row30328Orientation.signs 41 0x63b8b3768765867360526370652063b8b3768765867360526370652063b8b3768765867360526370652063b8b37687656052652063b8b376637060526372a05132706520721071a58675a152605221506520) = box30328_23_gram496_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x63b8b3768765867360526370652063b8b3768765867360526370652063b8b3768765867360526370652063b8b37687656052652063b8b376637060526372a05132706520721071a58675a152605221506520 box30328_23_gram496_run0_eq (box30328_23_gram496_run32_eq)

private def box30328_23_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram496_run32 0 0 0 7 (82972851789725) false).map Grid.toRows)
private def box30328_23_gram496_left : Option (Grid 12) := box30328_23_gram496_leftRows.map Grid.ofRows
private theorem box30328_23_gram496_left_eq : splitChild? row30328Orientation.signs box30328_23_gram496_run32 0 0 0 7 (82972851789725) false = box30328_23_gram496_left := by decide +kernel

private def box30328_23_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram496_run32 0 0 0 7 (82972851789725) true).map Grid.toRows)
private def box30328_23_gram496_right : Option (Grid 12) := box30328_23_gram496_rightRows.map Grid.ofRows
private theorem box30328_23_gram496_right_eq : splitChild? row30328Orientation.signs box30328_23_gram496_run32 0 0 0 7 (82972851789725) true = box30328_23_gram496_right := by decide +kernel

private def box30328_23_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram496_left.bind (run row30328Orientation.signs 32 0x60838673807380a26052a83282a06370326087307620652063b8a8b7a3b782b6b376876586738073607380a26370652063b8a8b782b6b37687658673607382a06370652063b8a8b782b6b37686738073a072607263707210))).map Grid.toRows)
private def box30328_23_gram497_run0 : Option (Grid 12) := box30328_23_gram497_run0Rows.map Grid.ofRows
private theorem box30328_23_gram497_run0_eq : (box30328_23_gram496_left.bind (run row30328Orientation.signs 32 0x60838673807380a26052a83282a06370326087307620652063b8a8b7a3b782b6b376876586738073607380a26370652063b8a8b782b6b37687658673607382a06370652063b8a8b782b6b37686738073a072607263707210)) = box30328_23_gram497_run0 := by decide +kernel

private def box30328_23_gram497_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram497_run0.bind (run row30328Orientation.signs 12 0x60838673807380a26052a83282a063703260873076206520))).map Grid.toRows)
private def box30328_23_gram497_run32 : Option (Grid 12) := box30328_23_gram497_run32Rows.map Grid.ofRows
private theorem box30328_23_gram497_run32_eq : (box30328_23_gram497_run0.bind (run row30328Orientation.signs 12 0x60838673807380a26052a83282a063703260873076206520)) = box30328_23_gram497_run32 := by decide +kernel

private theorem box30328_23_gram497_run : box30328_23_gram496_left.bind (run row30328Orientation.signs 44 0x60838673807380a26052a83282a06370326087307620652063b8a8b7a3b782b6b376876586738073607380a26370652063b8a8b782b6b37687658673607382a06370652063b8a8b782b6b37686738073a072607263707210) = box30328_23_gram497_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x60838673807380a26052a83282a06370326087307620652063b8a8b7a3b782b6b376876586738073607380a26370652063b8a8b782b6b37687658673607382a06370652063b8a8b782b6b37686738073a072607263707210 box30328_23_gram497_run0_eq (box30328_23_gram497_run32_eq)

def box30328_23_gram497 : Tree 12 := .close 44 0x60838673807380a26052a83282a06370326087307620652063b8a8b7a3b782b6b376876586738073607380a26370652063b8a8b782b6b37687658673607382a06370652063b8a8b782b6b37686738073a072607263707210
private theorem box30328_23_gram497_checked : box30328_23_gram497.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram496_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram497_run (by decide +kernel)

private def box30328_23_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram496_right.bind (run row30328Orientation.signs 26 0x8532827032705360726087307620652063b8b3768765867360738052605282a0652063b8a8b782b6b3768673a073807360736370))).map Grid.toRows)
private def box30328_23_gram498_run0 : Option (Grid 12) := box30328_23_gram498_run0Rows.map Grid.ofRows
private theorem box30328_23_gram498_run0_eq : (box30328_23_gram496_right.bind (run row30328Orientation.signs 26 0x8532827032705360726087307620652063b8b3768765867360738052605282a0652063b8a8b782b6b3768673a073807360736370)) = box30328_23_gram498_run0 := by decide +kernel

private theorem box30328_23_gram498_run : box30328_23_gram496_right.bind (run row30328Orientation.signs 26 0x8532827032705360726087307620652063b8b3768765867360738052605282a0652063b8a8b782b6b3768673a073807360736370) = box30328_23_gram498_run0 :=
  box30328_23_gram498_run0_eq

def box30328_23_gram498 : Tree 12 := .close 26 0x8532827032705360726087307620652063b8b3768765867360738052605282a0652063b8a8b782b6b3768673a073807360736370
private theorem box30328_23_gram498_checked : box30328_23_gram498.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram496_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram498_run (by decide +kernel)

def box30328_23_gram496 : Tree 12 := .split 41 0x63b8b3768765867360526370652063b8b3768765867360526370652063b8b3768765867360526370652063b8b37687656052652063b8b376637060526372a05132706520721071a58675a152605221506520 0 7 (82972851789725) box30328_23_gram497 box30328_23_gram498
private theorem box30328_23_gram496_checked : box30328_23_gram496.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram492_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram496_run box30328_23_gram496_left_eq box30328_23_gram496_right_eq box30328_23_gram497_checked box30328_23_gram498_checked

def box30328_23_gram492 : Tree 12 := .split 7 0xa2b572b5b2a6a6b765b7b3a7ba75 0 5 (196834908364254) box30328_23_gram493 box30328_23_gram496
private theorem box30328_23_gram492_checked : box30328_23_gram492.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram491_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram492_run box30328_23_gram492_left_eq box30328_23_gram492_right_eq box30328_23_gram493_checked box30328_23_gram496_checked

private def box30328_23_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram491_right.bind (run row30328Orientation.signs 32 0x807387637063805282a08760763063b8a8b782b6b376807386706370876063b7b3a780736372a370327072a6a076a6b572b586758765a072605265b765a7b2a6ba75))).map Grid.toRows)
private def box30328_23_gram499_run0 : Option (Grid 12) := box30328_23_gram499_run0Rows.map Grid.ofRows
private theorem box30328_23_gram499_run0_eq : (box30328_23_gram491_right.bind (run row30328Orientation.signs 32 0x807387637063805282a08760763063b8a8b782b6b376807386706370876063b7b3a780736372a370327072a6a076a6b572b586758765a072605265b765a7b2a6ba75)) = box30328_23_gram499_run0 := by decide +kernel

private def box30328_23_gram499_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram499_run0.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
private def box30328_23_gram499_run32 : Option (Grid 12) := box30328_23_gram499_run32Rows.map Grid.ofRows
private theorem box30328_23_gram499_run32_eq : (box30328_23_gram499_run0.bind (run row30328Orientation.signs 1 0x8073)) = box30328_23_gram499_run32 := by decide +kernel

private theorem box30328_23_gram499_run : box30328_23_gram491_right.bind (run row30328Orientation.signs 33 0x807387637063805282a08760763063b8a8b782b6b376807386706370876063b7b3a780736372a370327072a6a076a6b572b586758765a072605265b765a7b2a6ba75) = box30328_23_gram499_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x807387637063805282a08760763063b8a8b782b6b376807386706370876063b7b3a780736372a370327072a6a076a6b572b586758765a072605265b765a7b2a6ba75 box30328_23_gram499_run0_eq (box30328_23_gram499_run32_eq)

def box30328_23_gram499 : Tree 12 := .close 33 0x807387637063805282a08760763063b8a8b782b6b376807386706370876063b7b3a780736372a370327072a6a076a6b572b586758765a072605265b765a7b2a6ba75
private theorem box30328_23_gram499_checked : box30328_23_gram499.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram491_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram499_run (by decide +kernel)

def box30328_23_gram491 : Tree 12 := .split 0 0x0 5 7 (-106055121461776) box30328_23_gram492 box30328_23_gram499
private theorem box30328_23_gram491_checked : box30328_23_gram491.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram490_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram491_run box30328_23_gram491_left_eq box30328_23_gram491_right_eq box30328_23_gram492_checked box30328_23_gram499_checked

private def box30328_23_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram490_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_23_gram500_run0 : Option (Grid 12) := box30328_23_gram500_run0Rows.map Grid.ofRows
private theorem box30328_23_gram500_run0_eq : (box30328_23_gram490_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_23_gram500_run0 := by decide +kernel

private theorem box30328_23_gram500_run : box30328_23_gram490_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_23_gram500_run0 :=
  box30328_23_gram500_run0_eq

private def box30328_23_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram500_run0 0 0 5 7 (-106055121461776) false).map Grid.toRows)
private def box30328_23_gram500_left : Option (Grid 12) := box30328_23_gram500_leftRows.map Grid.ofRows
private theorem box30328_23_gram500_left_eq : splitChild? row30328Orientation.signs box30328_23_gram500_run0 0 0 5 7 (-106055121461776) false = box30328_23_gram500_left := by decide +kernel

private def box30328_23_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram500_run0 0 0 5 7 (-106055121461776) true).map Grid.toRows)
private def box30328_23_gram500_right : Option (Grid 12) := box30328_23_gram500_rightRows.map Grid.ofRows
private theorem box30328_23_gram500_right_eq : splitChild? row30328Orientation.signs box30328_23_gram500_run0 0 0 5 7 (-106055121461776) true = box30328_23_gram500_right := by decide +kernel

private def box30328_23_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram500_left.bind (run row30328Orientation.signs 32 0x873080b68765b065867380736073b06260526370652063b8b3768765867360736052652063b8b3768673607363b8b37663708675876563a26372605272a0327065b7b3a7b2a6a2b572b5a0b5ba75))).map Grid.toRows)
private def box30328_23_gram501_run0 : Option (Grid 12) := box30328_23_gram501_run0Rows.map Grid.ofRows
private theorem box30328_23_gram501_run0_eq : (box30328_23_gram500_left.bind (run row30328Orientation.signs 32 0x873080b68765b065867380736073b06260526370652063b8b3768765867360736052652063b8b3768673607363b8b37663708675876563a26372605272a0327065b7b3a7b2a6a2b572b5a0b5ba75)) = box30328_23_gram501_run0 := by decide +kernel

private def box30328_23_gram501_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram501_run0.bind (run row30328Orientation.signs 7 0x873080b68765b065867380736073))).map Grid.toRows)
private def box30328_23_gram501_run32 : Option (Grid 12) := box30328_23_gram501_run32Rows.map Grid.ofRows
private theorem box30328_23_gram501_run32_eq : (box30328_23_gram501_run0.bind (run row30328Orientation.signs 7 0x873080b68765b065867380736073)) = box30328_23_gram501_run32 := by decide +kernel

private theorem box30328_23_gram501_run : box30328_23_gram500_left.bind (run row30328Orientation.signs 39 0x873080b68765b065867380736073b06260526370652063b8b3768765867360736052652063b8b3768673607363b8b37663708675876563a26372605272a0327065b7b3a7b2a6a2b572b5a0b5ba75) = box30328_23_gram501_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x873080b68765b065867380736073b06260526370652063b8b3768765867360736052652063b8b3768673607363b8b37663708675876563a26372605272a0327065b7b3a7b2a6a2b572b5a0b5ba75 box30328_23_gram501_run0_eq (box30328_23_gram501_run32_eq)

def box30328_23_gram501 : Tree 12 := .close 39 0x873080b68765b065867380736073b06260526370652063b8b3768765867360736052652063b8b3768673607363b8b37663708675876563a26372605272a0327065b7b3a7b2a6a2b572b5a0b5ba75
private theorem box30328_23_gram501_checked : box30328_23_gram501.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram500_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram501_run (by decide +kernel)

private def box30328_23_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram500_right.bind (run row30328Orientation.signs 27 0x60b8b0a7a07670838073b052805282a0a8608760a8b782b680b6b2a6a076867587658073b052a0526052a6b765b765a7b2a687b5ba75))).map Grid.toRows)
private def box30328_23_gram502_run0 : Option (Grid 12) := box30328_23_gram502_run0Rows.map Grid.ofRows
private theorem box30328_23_gram502_run0_eq : (box30328_23_gram500_right.bind (run row30328Orientation.signs 27 0x60b8b0a7a07670838073b052805282a0a8608760a8b782b680b6b2a6a076867587658073b052a0526052a6b765b765a7b2a687b5ba75)) = box30328_23_gram502_run0 := by decide +kernel

private theorem box30328_23_gram502_run : box30328_23_gram500_right.bind (run row30328Orientation.signs 27 0x60b8b0a7a07670838073b052805282a0a8608760a8b782b680b6b2a6a076867587658073b052a0526052a6b765b765a7b2a687b5ba75) = box30328_23_gram502_run0 :=
  box30328_23_gram502_run0_eq

def box30328_23_gram502 : Tree 12 := .close 27 0x60b8b0a7a07670838073b052805282a0a8608760a8b782b680b6b2a6a076867587658073b052a0526052a6b765b765a7b2a687b5ba75
private theorem box30328_23_gram502_checked : box30328_23_gram502.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram500_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram502_run (by decide +kernel)

def box30328_23_gram500 : Tree 12 := .split 1 0xa073 5 7 (-106055121461776) box30328_23_gram501 box30328_23_gram502
private theorem box30328_23_gram500_checked : box30328_23_gram500.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram490_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram500_run box30328_23_gram500_left_eq box30328_23_gram500_right_eq box30328_23_gram501_checked box30328_23_gram502_checked

def box30328_23_gram490 : Tree 12 := .split 0 0x0 0 7 (94359057447178) box30328_23_gram491 box30328_23_gram500
private theorem box30328_23_gram490_checked : box30328_23_gram490.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram482_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram490_run box30328_23_gram490_left_eq box30328_23_gram490_right_eq box30328_23_gram491_checked box30328_23_gram500_checked

def box30328_23_gram482 : Tree 12 := .split 8 0xb2a672a672b5a6b7b2a687b5a6b5ba75 0 5 (185448702706801) box30328_23_gram483 box30328_23_gram490
private theorem box30328_23_gram482_checked : box30328_23_gram482.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram481_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram482_run box30328_23_gram482_left_eq box30328_23_gram482_right_eq box30328_23_gram483_checked box30328_23_gram490_checked

private def box30328_23_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram481_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_23_gram503_run0 : Option (Grid 12) := box30328_23_gram503_run0Rows.map Grid.ofRows
private theorem box30328_23_gram503_run0_eq : (box30328_23_gram481_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_23_gram503_run0 := by decide +kernel

private theorem box30328_23_gram503_run : box30328_23_gram481_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_23_gram503_run0 :=
  box30328_23_gram503_run0_eq

def box30328_23_gram503 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_23_gram503_checked : box30328_23_gram503.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram481_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram503_run (by decide +kernel)

def box30328_23_gram481 : Tree 12 := .split 1 0xa073 5 7 (-86948049968411) box30328_23_gram482 box30328_23_gram503
private theorem box30328_23_gram481_checked : box30328_23_gram481.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram469_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram481_run box30328_23_gram481_left_eq box30328_23_gram481_right_eq box30328_23_gram482_checked box30328_23_gram503_checked

def box30328_23_gram469 : Tree 12 := .split 1 0x6052 0 7 (71586646132273) box30328_23_gram470 box30328_23_gram481
theorem box30328_23_gram469_checked : box30328_23_gram469.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram459_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram469_run box30328_23_gram469_left_eq box30328_23_gram469_right_eq box30328_23_gram470_checked box30328_23_gram481_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
