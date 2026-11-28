module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

/-! # Gram checks for row 30328 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_31_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram474_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_31_gram475_run0 : Option (Grid 12) := box30328_31_gram475_run0Rows.map Grid.ofRows
private theorem box30328_31_gram475_run0_eq : (box30328_31_gram474_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75)) = box30328_31_gram475_run0 := by decide +kernel

private theorem box30328_31_gram475_run : box30328_31_gram474_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75) = box30328_31_gram475_run0 :=
  box30328_31_gram475_run0_eq

private def box30328_31_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram475_run0 0 0 0 5 (131267027983804) false).map Grid.toRows)
private def box30328_31_gram475_left : Option (Grid 12) := box30328_31_gram475_leftRows.map Grid.ofRows
private theorem box30328_31_gram475_left_eq : splitChild? row30328Orientation.signs box30328_31_gram475_run0 0 0 0 5 (131267027983804) false = box30328_31_gram475_left := by decide +kernel

private def box30328_31_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram475_run0 0 0 0 5 (131267027983804) true).map Grid.toRows)
private def box30328_31_gram475_right : Option (Grid 12) := box30328_31_gram475_rightRows.map Grid.ofRows
private theorem box30328_31_gram475_right_eq : splitChild? row30328Orientation.signs box30328_31_gram475_run0 0 0 0 5 (131267027983804) true = box30328_31_gram475_right := by decide +kernel

private def box30328_31_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram475_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_31_gram476_run0 : Option (Grid 12) := box30328_31_gram476_run0Rows.map Grid.ofRows
private theorem box30328_31_gram476_run0_eq : (box30328_31_gram475_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_31_gram476_run0 := by decide +kernel

private theorem box30328_31_gram476_run : box30328_31_gram475_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_31_gram476_run0 :=
  box30328_31_gram476_run0_eq

private def box30328_31_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram476_run0 0 0 0 7 (108857933793623) false).map Grid.toRows)
private def box30328_31_gram476_left : Option (Grid 12) := box30328_31_gram476_leftRows.map Grid.ofRows
private theorem box30328_31_gram476_left_eq : splitChild? row30328Orientation.signs box30328_31_gram476_run0 0 0 0 7 (108857933793623) false = box30328_31_gram476_left := by decide +kernel

private def box30328_31_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram476_run0 0 0 0 7 (108857933793623) true).map Grid.toRows)
private def box30328_31_gram476_right : Option (Grid 12) := box30328_31_gram476_rightRows.map Grid.ofRows
private theorem box30328_31_gram476_right_eq : splitChild? row30328Orientation.signs box30328_31_gram476_run0 0 0 0 7 (108857933793623) true = box30328_31_gram476_right := by decide +kernel

private def box30328_31_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram476_left.bind (run row30328Orientation.signs 32 0x865385625362635285326532657063b882b6658386538253605263b853b765838673827363a263725320b3105310321087656572b071317071207210a2b572b571a5b275a172317232707210b0a772b571a5a172b052b271a0513120721071a5a17271207210))).map Grid.toRows)
private def box30328_31_gram477_run0 : Option (Grid 12) := box30328_31_gram477_run0Rows.map Grid.ofRows
private theorem box30328_31_gram477_run0_eq : (box30328_31_gram476_left.bind (run row30328Orientation.signs 32 0x865385625362635285326532657063b882b6658386538253605263b853b765838673827363a263725320b3105310321087656572b071317071207210a2b572b571a5b275a172317232707210b0a772b571a5a172b052b271a0513120721071a5a17271207210)) = box30328_31_gram477_run0 := by decide +kernel

private def box30328_31_gram477_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram477_run0.bind (run row30328Orientation.signs 19 0x865385625362635285326532657063b882b6658386538253605263b853b765838673827363a2))).map Grid.toRows)
private def box30328_31_gram477_run32 : Option (Grid 12) := box30328_31_gram477_run32Rows.map Grid.ofRows
private theorem box30328_31_gram477_run32_eq : (box30328_31_gram477_run0.bind (run row30328Orientation.signs 19 0x865385625362635285326532657063b882b6658386538253605263b853b765838673827363a2)) = box30328_31_gram477_run32 := by decide +kernel

private theorem box30328_31_gram477_run : box30328_31_gram476_left.bind (run row30328Orientation.signs 51 0x865385625362635285326532657063b882b6658386538253605263b853b765838673827363a263725320b3105310321087656572b071317071207210a2b572b571a5b275a172317232707210b0a772b571a5a172b052b271a0513120721071a5a17271207210) = box30328_31_gram477_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x865385625362635285326532657063b882b6658386538253605263b853b765838673827363a263725320b3105310321087656572b071317071207210a2b572b571a5b275a172317232707210b0a772b571a5a172b052b271a0513120721071a5a17271207210 box30328_31_gram477_run0_eq (box30328_31_gram477_run32_eq)

def box30328_31_gram477 : Tree 12 := .close 51 0x865385625362635285326532657063b882b6658386538253605263b853b765838673827363a263725320b3105310321087656572b071317071207210a2b572b571a5b275a172317232707210b0a772b571a5a172b052b271a0513120721071a5a17271207210
private theorem box30328_31_gram477_checked : box30328_31_gram477.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram476_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram477_run (by decide +kernel)

private def box30328_31_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram476_right.bind (run row30328Orientation.signs 32 0xb073a372b3a032a0b052b210b073a372b3a032a0a372b052b210b073b3a032a0b073a372b3a032a0a372a072b052b271a0513270721071a5b0a5a172721071a5a172721071a5a17272a071203120a073a07272507230))).map Grid.toRows)
private def box30328_31_gram478_run0 : Option (Grid 12) := box30328_31_gram478_run0Rows.map Grid.ofRows
private theorem box30328_31_gram478_run0_eq : (box30328_31_gram476_right.bind (run row30328Orientation.signs 32 0xb073a372b3a032a0b052b210b073a372b3a032a0a372b052b210b073b3a032a0b073a372b3a032a0a372a072b052b271a0513270721071a5b0a5a172721071a5a172721071a5a17272a071203120a073a07272507230)) = box30328_31_gram478_run0 := by decide +kernel

private def box30328_31_gram478_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram478_run0.bind (run row30328Orientation.signs 11 0xb073a372b3a032a0b052b210b073a372b3a032a0a372))).map Grid.toRows)
private def box30328_31_gram478_run32 : Option (Grid 12) := box30328_31_gram478_run32Rows.map Grid.ofRows
private theorem box30328_31_gram478_run32_eq : (box30328_31_gram478_run0.bind (run row30328Orientation.signs 11 0xb073a372b3a032a0b052b210b073a372b3a032a0a372)) = box30328_31_gram478_run32 := by decide +kernel

private theorem box30328_31_gram478_run : box30328_31_gram476_right.bind (run row30328Orientation.signs 43 0xb073a372b3a032a0b052b210b073a372b3a032a0a372b052b210b073b3a032a0b073a372b3a032a0a372a072b052b271a0513270721071a5b0a5a172721071a5a172721071a5a17272a071203120a073a07272507230) = box30328_31_gram478_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0xb073a372b3a032a0b052b210b073a372b3a032a0a372b052b210b073b3a032a0b073a372b3a032a0a372a072b052b271a0513270721071a5b0a5a172721071a5a172721071a5a17272a071203120a073a07272507230 box30328_31_gram478_run0_eq (box30328_31_gram478_run32_eq)

private def box30328_31_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram478_run32 0 0 5 7 (-160472443225627) false).map Grid.toRows)
private def box30328_31_gram478_left : Option (Grid 12) := box30328_31_gram478_leftRows.map Grid.ofRows
private theorem box30328_31_gram478_left_eq : splitChild? row30328Orientation.signs box30328_31_gram478_run32 0 0 5 7 (-160472443225627) false = box30328_31_gram478_left := by decide +kernel

private def box30328_31_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram478_run32 0 0 5 7 (-160472443225627) true).map Grid.toRows)
private def box30328_31_gram478_right : Option (Grid 12) := box30328_31_gram478_rightRows.map Grid.ofRows
private theorem box30328_31_gram478_right_eq : splitChild? row30328Orientation.signs box30328_31_gram478_run32 0 0 5 7 (-160472443225627) true = box30328_31_gram478_right := by decide +kernel

private def box30328_31_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram478_left.bind (run row30328Orientation.signs 32 0x60b880b66085658380738653876286526052653263b853b782b66583b07382536372b35286a082305320321063b853b78073a8538753a372b3a03170865053103210a8b753b7b07380738753a3723172b3a05310321053b7b073a6726572a3723172a0726072b052b271b3a03270721065a771a5ba75b073a372b052b3a032a0b210))).map Grid.toRows)
private def box30328_31_gram479_run0 : Option (Grid 12) := box30328_31_gram479_run0Rows.map Grid.ofRows
private theorem box30328_31_gram479_run0_eq : (box30328_31_gram478_left.bind (run row30328Orientation.signs 32 0x60b880b66085658380738653876286526052653263b853b782b66583b07382536372b35286a082305320321063b853b78073a8538753a372b3a03170865053103210a8b753b7b07380738753a3723172b3a05310321053b7b073a6726572a3723172a0726072b052b271b3a03270721065a771a5ba75b073a372b052b3a032a0b210)) = box30328_31_gram479_run0 := by decide +kernel

private def box30328_31_gram479_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram479_run0.bind (run row30328Orientation.signs 32 0x60b880b66085658380738653876286526052653263b853b782b66583b07382536372b35286a082305320321063b853b78073a8538753a372b3a03170865053103210))).map Grid.toRows)
private def box30328_31_gram479_run32 : Option (Grid 12) := box30328_31_gram479_run32Rows.map Grid.ofRows
private theorem box30328_31_gram479_run32_eq : (box30328_31_gram479_run0.bind (run row30328Orientation.signs 32 0x60b880b66085658380738653876286526052653263b853b782b66583b07382536372b35286a082305320321063b853b78073a8538753a372b3a03170865053103210)) = box30328_31_gram479_run32 := by decide +kernel

private def box30328_31_gram479_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram479_run32.bind (run row30328Orientation.signs 1 0x60b8))).map Grid.toRows)
private def box30328_31_gram479_run64 : Option (Grid 12) := box30328_31_gram479_run64Rows.map Grid.ofRows
private theorem box30328_31_gram479_run64_eq : (box30328_31_gram479_run32.bind (run row30328Orientation.signs 1 0x60b8)) = box30328_31_gram479_run64 := by decide +kernel

private theorem box30328_31_gram479_run : box30328_31_gram478_left.bind (run row30328Orientation.signs 65 0x60b880b66085658380738653876286526052653263b853b782b66583b07382536372b35286a082305320321063b853b78073a8538753a372b3a03170865053103210a8b753b7b07380738753a3723172b3a05310321053b7b073a6726572a3723172a0726072b052b271b3a03270721065a771a5ba75b073a372b052b3a032a0b210) = box30328_31_gram479_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x60b880b66085658380738653876286526052653263b853b782b66583b07382536372b35286a082305320321063b853b78073a8538753a372b3a03170865053103210a8b753b7b07380738753a3723172b3a05310321053b7b073a6726572a3723172a0726072b052b271b3a03270721065a771a5ba75b073a372b052b3a032a0b210 box30328_31_gram479_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x60b880b66085658380738653876286526052653263b853b782b66583b07382536372b35286a082305320321063b853b78073a8538753a372b3a03170865053103210 box30328_31_gram479_run32_eq (box30328_31_gram479_run64_eq))

def box30328_31_gram479 : Tree 12 := .close 65 0x60b880b66085658380738653876286526052653263b853b782b66583b07382536372b35286a082305320321063b853b78073a8538753a372b3a03170865053103210a8b753b7b07380738753a3723172b3a05310321053b7b073a6726572a3723172a0726072b052b271b3a03270721065a771a5ba75b073a372b052b3a032a0b210
private theorem box30328_31_gram479_checked : box30328_31_gram479.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram478_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram479_run (by decide +kernel)

private def box30328_31_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram478_right.bind (run row30328Orientation.signs 20 0x8276867587538253725353708230532032108073317053b731b765a7b3a7b1a571a5ba75a1756572))).map Grid.toRows)
private def box30328_31_gram480_run0 : Option (Grid 12) := box30328_31_gram480_run0Rows.map Grid.ofRows
private theorem box30328_31_gram480_run0_eq : (box30328_31_gram478_right.bind (run row30328Orientation.signs 20 0x8276867587538253725353708230532032108073317053b731b765a7b3a7b1a571a5ba75a1756572)) = box30328_31_gram480_run0 := by decide +kernel

private theorem box30328_31_gram480_run : box30328_31_gram478_right.bind (run row30328Orientation.signs 20 0x8276867587538253725353708230532032108073317053b731b765a7b3a7b1a571a5ba75a1756572) = box30328_31_gram480_run0 :=
  box30328_31_gram480_run0_eq

def box30328_31_gram480 : Tree 12 := .close 20 0x8276867587538253725353708230532032108073317053b731b765a7b3a7b1a571a5ba75a1756572
private theorem box30328_31_gram480_checked : box30328_31_gram480.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram478_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram480_run (by decide +kernel)

def box30328_31_gram478 : Tree 12 := .split 43 0xb073a372b3a032a0b052b210b073a372b3a032a0a372b052b210b073b3a032a0b073a372b3a032a0a372a072b052b271a0513270721071a5b0a5a172721071a5a172721071a5a17272a071203120a073a07272507230 5 7 (-160472443225627) box30328_31_gram479 box30328_31_gram480
private theorem box30328_31_gram478_checked : box30328_31_gram478.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram476_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram478_run box30328_31_gram478_left_eq box30328_31_gram478_right_eq box30328_31_gram479_checked box30328_31_gram480_checked

def box30328_31_gram476 : Tree 12 := .split 1 0x2150 0 7 (108857933793623) box30328_31_gram477 box30328_31_gram478
private theorem box30328_31_gram476_checked : box30328_31_gram476.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram475_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram476_run box30328_31_gram476_left_eq box30328_31_gram476_right_eq box30328_31_gram477_checked box30328_31_gram478_checked

private def box30328_31_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram475_right.bind (run row30328Orientation.signs 4 0xa0b5b052a0512150))).map Grid.toRows)
private def box30328_31_gram481_run0 : Option (Grid 12) := box30328_31_gram481_run0Rows.map Grid.ofRows
private theorem box30328_31_gram481_run0_eq : (box30328_31_gram475_right.bind (run row30328Orientation.signs 4 0xa0b5b052a0512150)) = box30328_31_gram481_run0 := by decide +kernel

private theorem box30328_31_gram481_run : box30328_31_gram475_right.bind (run row30328Orientation.signs 4 0xa0b5b052a0512150) = box30328_31_gram481_run0 :=
  box30328_31_gram481_run0_eq

private def box30328_31_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram481_run0 0 0 0 7 (108857933793623) false).map Grid.toRows)
private def box30328_31_gram481_left : Option (Grid 12) := box30328_31_gram481_leftRows.map Grid.ofRows
private theorem box30328_31_gram481_left_eq : splitChild? row30328Orientation.signs box30328_31_gram481_run0 0 0 0 7 (108857933793623) false = box30328_31_gram481_left := by decide +kernel

private def box30328_31_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram481_run0 0 0 0 7 (108857933793623) true).map Grid.toRows)
private def box30328_31_gram481_right : Option (Grid 12) := box30328_31_gram481_rightRows.map Grid.ofRows
private theorem box30328_31_gram481_right_eq : splitChild? row30328Orientation.signs box30328_31_gram481_run0 0 0 0 7 (108857933793623) true = box30328_31_gram481_right := by decide +kernel

private def box30328_31_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram481_left.bind (run row30328Orientation.signs 32 0x71a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a05172a071a5a172a07272a0a072a051a17272a07120))).map Grid.toRows)
private def box30328_31_gram482_run0 : Option (Grid 12) := box30328_31_gram482_run0Rows.map Grid.ofRows
private theorem box30328_31_gram482_run0_eq : (box30328_31_gram481_left.bind (run row30328Orientation.signs 32 0x71a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a05172a071a5a172a07272a0a072a051a17272a07120)) = box30328_31_gram482_run0 := by decide +kernel

private def box30328_31_gram482_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram482_run0.bind (run row30328Orientation.signs 21 0x71a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5))).map Grid.toRows)
private def box30328_31_gram482_run32 : Option (Grid 12) := box30328_31_gram482_run32Rows.map Grid.ofRows
private theorem box30328_31_gram482_run32_eq : (box30328_31_gram482_run0.bind (run row30328Orientation.signs 21 0x71a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5)) = box30328_31_gram482_run32 := by decide +kernel

private theorem box30328_31_gram482_run : box30328_31_gram481_left.bind (run row30328Orientation.signs 53 0x71a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a05172a071a5a172a07272a0a072a051a17272a07120) = box30328_31_gram482_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x71a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a05172a071a5a172a07272a0a072a051a17272a07120 box30328_31_gram482_run0_eq (box30328_31_gram482_run32_eq)

private def box30328_31_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram482_run32 0 0 5 7 (-160472443225627) false).map Grid.toRows)
private def box30328_31_gram482_left : Option (Grid 12) := box30328_31_gram482_leftRows.map Grid.ofRows
private theorem box30328_31_gram482_left_eq : splitChild? row30328Orientation.signs box30328_31_gram482_run32 0 0 5 7 (-160472443225627) false = box30328_31_gram482_left := by decide +kernel

private def box30328_31_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram482_run32 0 0 5 7 (-160472443225627) true).map Grid.toRows)
private def box30328_31_gram482_right : Option (Grid 12) := box30328_31_gram482_rightRows.map Grid.ofRows
private theorem box30328_31_gram482_right_eq : splitChild? row30328Orientation.signs box30328_31_gram482_run32 0 0 5 7 (-160472443225627) true = box30328_31_gram482_right := by decide +kernel

private def box30328_31_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram482_left.bind (run row30328Orientation.signs 32 0x652060b8658780b6b086867565838073607387628052605287327632653263b882b6658386536532b07163b8b1a5a17586738753825363a26372b37082307130b31053103210807387536572317071205310721053b7a2b572b571a5b2753172a1b0b3a0a37032707210a0b7b0a772b571a5b052a051a1b0b2a03120a0b7b0a7b052a051a1b0b2a0a0b7b0a7ba75b052b271a05172a0))).map Grid.toRows)
private def box30328_31_gram483_run0 : Option (Grid 12) := box30328_31_gram483_run0Rows.map Grid.ofRows
private theorem box30328_31_gram483_run0_eq : (box30328_31_gram482_left.bind (run row30328Orientation.signs 32 0x652060b8658780b6b086867565838073607387628052605287327632653263b882b6658386536532b07163b8b1a5a17586738753825363a26372b37082307130b31053103210807387536572317071205310721053b7a2b572b571a5b2753172a1b0b3a0a37032707210a0b7b0a772b571a5b052a051a1b0b2a03120a0b7b0a7b052a051a1b0b2a0a0b7b0a7ba75b052b271a05172a0)) = box30328_31_gram483_run0 := by decide +kernel

private def box30328_31_gram483_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram483_run0.bind (run row30328Orientation.signs 32 0x652060b8658780b6b086867565838073607387628052605287327632653263b882b6658386536532b07163b8b1a5a17586738753825363a26372b37082307130b31053103210807387536572317071205310721053b7))).map Grid.toRows)
private def box30328_31_gram483_run32 : Option (Grid 12) := box30328_31_gram483_run32Rows.map Grid.ofRows
private theorem box30328_31_gram483_run32_eq : (box30328_31_gram483_run0.bind (run row30328Orientation.signs 32 0x652060b8658780b6b086867565838073607387628052605287327632653263b882b6658386536532b07163b8b1a5a17586738753825363a26372b37082307130b31053103210807387536572317071205310721053b7)) = box30328_31_gram483_run32 := by decide +kernel

private def box30328_31_gram483_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram483_run32.bind (run row30328Orientation.signs 11 0x652060b8658780b6b086867565838073607387628052))).map Grid.toRows)
private def box30328_31_gram483_run64 : Option (Grid 12) := box30328_31_gram483_run64Rows.map Grid.ofRows
private theorem box30328_31_gram483_run64_eq : (box30328_31_gram483_run32.bind (run row30328Orientation.signs 11 0x652060b8658780b6b086867565838073607387628052)) = box30328_31_gram483_run64 := by decide +kernel

private theorem box30328_31_gram483_run : box30328_31_gram482_left.bind (run row30328Orientation.signs 75 0x652060b8658780b6b086867565838073607387628052605287327632653263b882b6658386536532b07163b8b1a5a17586738753825363a26372b37082307130b31053103210807387536572317071205310721053b7a2b572b571a5b2753172a1b0b3a0a37032707210a0b7b0a772b571a5b052a051a1b0b2a03120a0b7b0a7b052a051a1b0b2a0a0b7b0a7ba75b052b271a05172a0) = box30328_31_gram483_run64 :=
  run_from_eq row30328Orientation.signs 32 43 0x652060b8658780b6b086867565838073607387628052605287327632653263b882b6658386536532b07163b8b1a5a17586738753825363a26372b37082307130b31053103210807387536572317071205310721053b7a2b572b571a5b2753172a1b0b3a0a37032707210a0b7b0a772b571a5b052a051a1b0b2a03120a0b7b0a7b052a051a1b0b2a0a0b7b0a7ba75b052b271a05172a0 box30328_31_gram483_run0_eq (run_from_eq row30328Orientation.signs 32 11 0x652060b8658780b6b086867565838073607387628052605287327632653263b882b6658386536532b07163b8b1a5a17586738753825363a26372b37082307130b31053103210807387536572317071205310721053b7 box30328_31_gram483_run32_eq (box30328_31_gram483_run64_eq))

def box30328_31_gram483 : Tree 12 := .close 75 0x652060b8658780b6b086867565838073607387628052605287327632653263b882b6658386536532b07163b8b1a5a17586738753825363a26372b37082307130b31053103210807387536572317071205310721053b7a2b572b571a5b2753172a1b0b3a0a37032707210a0b7b0a772b571a5b052a051a1b0b2a03120a0b7b0a7b052a051a1b0b2a0a0b7b0a7ba75b052b271a05172a0
private theorem box30328_31_gram483_checked : box30328_31_gram483.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram482_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram483_run (by decide +kernel)

private def box30328_31_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram482_right.bind (run row30328Orientation.signs 32 0x765353826532321063b853b782b686538253637231708230b3105310321063b853b731b7b1a58675a1758073657287b0b3a0a37071207210a0b7b0a772b571a5b052a051a1203120b210a0b7b3a7b0a7ba75b052b271))).map Grid.toRows)
private def box30328_31_gram484_run0 : Option (Grid 12) := box30328_31_gram484_run0Rows.map Grid.ofRows
private theorem box30328_31_gram484_run0_eq : (box30328_31_gram482_right.bind (run row30328Orientation.signs 32 0x765353826532321063b853b782b686538253637231708230b3105310321063b853b731b7b1a58675a1758073657287b0b3a0a37071207210a0b7b0a772b571a5b052a051a1203120b210a0b7b3a7b0a7ba75b052b271)) = box30328_31_gram484_run0 := by decide +kernel

private def box30328_31_gram484_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram484_run0.bind (run row30328Orientation.signs 11 0x765353826532321063b853b782b68653825363723170))).map Grid.toRows)
private def box30328_31_gram484_run32 : Option (Grid 12) := box30328_31_gram484_run32Rows.map Grid.ofRows
private theorem box30328_31_gram484_run32_eq : (box30328_31_gram484_run0.bind (run row30328Orientation.signs 11 0x765353826532321063b853b782b68653825363723170)) = box30328_31_gram484_run32 := by decide +kernel

private theorem box30328_31_gram484_run : box30328_31_gram482_right.bind (run row30328Orientation.signs 43 0x765353826532321063b853b782b686538253637231708230b3105310321063b853b731b7b1a58675a1758073657287b0b3a0a37071207210a0b7b0a772b571a5b052a051a1203120b210a0b7b3a7b0a7ba75b052b271) = box30328_31_gram484_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x765353826532321063b853b782b686538253637231708230b3105310321063b853b731b7b1a58675a1758073657287b0b3a0a37071207210a0b7b0a772b571a5b052a051a1203120b210a0b7b3a7b0a7ba75b052b271 box30328_31_gram484_run0_eq (box30328_31_gram484_run32_eq)

def box30328_31_gram484 : Tree 12 := .close 43 0x765353826532321063b853b782b686538253637231708230b3105310321063b853b731b7b1a58675a1758073657287b0b3a0a37071207210a0b7b0a772b571a5b052a051a1203120b210a0b7b3a7b0a7ba75b052b271
private theorem box30328_31_gram484_checked : box30328_31_gram484.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram482_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram484_run (by decide +kernel)

def box30328_31_gram482 : Tree 12 := .split 53 0x71a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a05172a071a5a172a07272a0a072a051a17272a07120 5 7 (-160472443225627) box30328_31_gram483 box30328_31_gram484
private theorem box30328_31_gram482_checked : box30328_31_gram482.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram481_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram482_run box30328_31_gram482_left_eq box30328_31_gram482_right_eq box30328_31_gram483_checked box30328_31_gram484_checked

private def box30328_31_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram481_right.bind (run row30328Orientation.signs 6 0x7120a0736372327072507230))).map Grid.toRows)
private def box30328_31_gram485_run0 : Option (Grid 12) := box30328_31_gram485_run0Rows.map Grid.ofRows
private theorem box30328_31_gram485_run0_eq : (box30328_31_gram481_right.bind (run row30328Orientation.signs 6 0x7120a0736372327072507230)) = box30328_31_gram485_run0 := by decide +kernel

private theorem box30328_31_gram485_run : box30328_31_gram481_right.bind (run row30328Orientation.signs 6 0x7120a0736372327072507230) = box30328_31_gram485_run0 :=
  box30328_31_gram485_run0_eq

private def box30328_31_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram485_run0 0 0 5 7 (-160472443225627) false).map Grid.toRows)
private def box30328_31_gram485_left : Option (Grid 12) := box30328_31_gram485_leftRows.map Grid.ofRows
private theorem box30328_31_gram485_left_eq : splitChild? row30328Orientation.signs box30328_31_gram485_run0 0 0 5 7 (-160472443225627) false = box30328_31_gram485_left := by decide +kernel

private def box30328_31_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram485_run0 0 0 5 7 (-160472443225627) true).map Grid.toRows)
private def box30328_31_gram485_right : Option (Grid 12) := box30328_31_gram485_rightRows.map Grid.ofRows
private theorem box30328_31_gram485_right_eq : splitChild? row30328Orientation.signs box30328_31_gram485_run0 0 0 5 7 (-160472443225627) true = box30328_31_gram485_right := by decide +kernel

private def box30328_31_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram485_left.bind (run row30328Orientation.signs 32 0xa3b753b7b3a0a8b7a3b78753b3a0a3b7b3a0a3b753b7b3a071a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a03270a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052b210b0a5ba75))).map Grid.toRows)
private def box30328_31_gram486_run0 : Option (Grid 12) := box30328_31_gram486_run0Rows.map Grid.ofRows
private theorem box30328_31_gram486_run0_eq : (box30328_31_gram485_left.bind (run row30328Orientation.signs 32 0xa3b753b7b3a0a8b7a3b78753b3a0a3b7b3a0a3b753b7b3a071a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a03270a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052b210b0a5ba75)) = box30328_31_gram486_run0 := by decide +kernel

private def box30328_31_gram486_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram486_run0.bind (run row30328Orientation.signs 20 0xa3b753b7b3a0a8b7a3b78753b3a0a3b7b3a0a3b753b7b3a071a5a372b052a051a1b0b2a072a032a0))).map Grid.toRows)
private def box30328_31_gram486_run32 : Option (Grid 12) := box30328_31_gram486_run32Rows.map Grid.ofRows
private theorem box30328_31_gram486_run32_eq : (box30328_31_gram486_run0.bind (run row30328Orientation.signs 20 0xa3b753b7b3a0a8b7a3b78753b3a0a3b7b3a0a3b753b7b3a071a5a372b052a051a1b0b2a072a032a0)) = box30328_31_gram486_run32 := by decide +kernel

private theorem box30328_31_gram486_run : box30328_31_gram485_left.bind (run row30328Orientation.signs 52 0xa3b753b7b3a0a8b7a3b78753b3a0a3b7b3a0a3b753b7b3a071a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a03270a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052b210b0a5ba75) = box30328_31_gram486_run32 :=
  run_from_eq row30328Orientation.signs 32 20 0xa3b753b7b3a0a8b7a3b78753b3a0a3b7b3a0a3b753b7b3a071a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a03270a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052b210b0a5ba75 box30328_31_gram486_run0_eq (box30328_31_gram486_run32_eq)

private def box30328_31_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram486_run32 0 0 0 5 (136869301531349) false).map Grid.toRows)
private def box30328_31_gram486_left : Option (Grid 12) := box30328_31_gram486_leftRows.map Grid.ofRows
private theorem box30328_31_gram486_left_eq : splitChild? row30328Orientation.signs box30328_31_gram486_run32 0 0 0 5 (136869301531349) false = box30328_31_gram486_left := by decide +kernel

private def box30328_31_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram486_run32 0 0 0 5 (136869301531349) true).map Grid.toRows)
private def box30328_31_gram486_right : Option (Grid 12) := box30328_31_gram486_rightRows.map Grid.ofRows
private theorem box30328_31_gram486_right_eq : splitChild? row30328Orientation.signs box30328_31_gram486_run32 0 0 0 5 (136869301531349) true = box30328_31_gram486_right := by decide +kernel

private def box30328_31_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram486_left.bind (run row30328Orientation.signs 32 0x806565838073637287625362605276328532653263b882b66583865382536372653282305310321063b853b786a0b370637031708073a8538753a67231726072a8b0b3a053207120312072103210a3b753b7a0b5b0a5807387533172b052a051b3a032a021505320))).map Grid.toRows)
private def box30328_31_gram487_run0 : Option (Grid 12) := box30328_31_gram487_run0Rows.map Grid.ofRows
private theorem box30328_31_gram487_run0_eq : (box30328_31_gram486_left.bind (run row30328Orientation.signs 32 0x806565838073637287625362605276328532653263b882b66583865382536372653282305310321063b853b786a0b370637031708073a8538753a67231726072a8b0b3a053207120312072103210a3b753b7a0b5b0a5807387533172b052a051b3a032a021505320)) = box30328_31_gram487_run0 := by decide +kernel

private def box30328_31_gram487_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram487_run0.bind (run row30328Orientation.signs 20 0x806565838073637287625362605276328532653263b882b665838653825363726532823053103210))).map Grid.toRows)
private def box30328_31_gram487_run32 : Option (Grid 12) := box30328_31_gram487_run32Rows.map Grid.ofRows
private theorem box30328_31_gram487_run32_eq : (box30328_31_gram487_run0.bind (run row30328Orientation.signs 20 0x806565838073637287625362605276328532653263b882b665838653825363726532823053103210)) = box30328_31_gram487_run32 := by decide +kernel

private theorem box30328_31_gram487_run : box30328_31_gram486_left.bind (run row30328Orientation.signs 52 0x806565838073637287625362605276328532653263b882b66583865382536372653282305310321063b853b786a0b370637031708073a8538753a67231726072a8b0b3a053207120312072103210a3b753b7a0b5b0a5807387533172b052a051b3a032a021505320) = box30328_31_gram487_run32 :=
  run_from_eq row30328Orientation.signs 32 20 0x806565838073637287625362605276328532653263b882b66583865382536372653282305310321063b853b786a0b370637031708073a8538753a67231726072a8b0b3a053207120312072103210a3b753b7a0b5b0a5807387533172b052a051b3a032a021505320 box30328_31_gram487_run0_eq (box30328_31_gram487_run32_eq)

def box30328_31_gram487 : Tree 12 := .close 52 0x806565838073637287625362605276328532653263b882b66583865382536372653282305310321063b853b786a0b370637031708073a8538753a67231726072a8b0b3a053207120312072103210a3b753b7a0b5b0a5807387533172b052a051b3a032a021505320
private theorem box30328_31_gram487_checked : box30328_31_gram487.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram486_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram487_run (by decide +kernel)

private def box30328_31_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram486_right.bind (run row30328Orientation.signs 32 0x6073605263b865838653637265325310321063b886a031708073a8538753a6723172605232a0a3b753b7657272a0b37071203120a0b5b0a5b052a051b3a02150))).map Grid.toRows)
private def box30328_31_gram488_run0 : Option (Grid 12) := box30328_31_gram488_run0Rows.map Grid.ofRows
private theorem box30328_31_gram488_run0_eq : (box30328_31_gram486_right.bind (run row30328Orientation.signs 32 0x6073605263b865838653637265325310321063b886a031708073a8538753a6723172605232a0a3b753b7657272a0b37071203120a0b5b0a5b052a051b3a02150)) = box30328_31_gram488_run0 := by decide +kernel

private theorem box30328_31_gram488_run : box30328_31_gram486_right.bind (run row30328Orientation.signs 32 0x6073605263b865838653637265325310321063b886a031708073a8538753a6723172605232a0a3b753b7657272a0b37071203120a0b5b0a5b052a051b3a02150) = box30328_31_gram488_run0 :=
  box30328_31_gram488_run0_eq

def box30328_31_gram488 : Tree 12 := .close 32 0x6073605263b865838653637265325310321063b886a031708073a8538753a6723172605232a0a3b753b7657272a0b37071203120a0b5b0a5b052a051b3a02150
private theorem box30328_31_gram488_checked : box30328_31_gram488.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram486_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram488_run (by decide +kernel)

def box30328_31_gram486 : Tree 12 := .split 52 0xa3b753b7b3a0a8b7a3b78753b3a0a3b7b3a0a3b753b7b3a071a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a03270a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052b210b0a5ba75 0 5 (136869301531349) box30328_31_gram487 box30328_31_gram488
private theorem box30328_31_gram486_checked : box30328_31_gram486.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram485_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram486_run box30328_31_gram486_left_eq box30328_31_gram486_right_eq box30328_31_gram487_checked box30328_31_gram488_checked

private def box30328_31_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram485_right.bind (run row30328Orientation.signs 32 0xa3b7a0b7b052a051b3a0b2a0a3b7a0b7a172b052a051b3a0b2a07210a3b7a0b7b0a771a5a172b052a051b3a0b2a07210a3b7a0b771a5a172b052b3a0b2a07210a0b7b0a771a5b052b271a051a372a1723270721071a5a172721071a5a172721071a5a172721071a5a172721071a53120a1b7b3a7ba75))).map Grid.toRows)
private def box30328_31_gram489_run0 : Option (Grid 12) := box30328_31_gram489_run0Rows.map Grid.ofRows
private theorem box30328_31_gram489_run0_eq : (box30328_31_gram485_right.bind (run row30328Orientation.signs 32 0xa3b7a0b7b052a051b3a0b2a0a3b7a0b7a172b052a051b3a0b2a07210a3b7a0b7b0a771a5a172b052a051b3a0b2a07210a3b7a0b771a5a172b052b3a0b2a07210a0b7b0a771a5b052b271a051a372a1723270721071a5a172721071a5a172721071a5a172721071a5a172721071a53120a1b7b3a7ba75)) = box30328_31_gram489_run0 := by decide +kernel

private def box30328_31_gram489_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram489_run0.bind (run row30328Orientation.signs 27 0xa3b7a0b7b052a051b3a0b2a0a3b7a0b7a172b052a051b3a0b2a07210a3b7a0b7b0a771a5a172b052a051b3a0b2a07210a3b7a0b771a5))).map Grid.toRows)
private def box30328_31_gram489_run32 : Option (Grid 12) := box30328_31_gram489_run32Rows.map Grid.ofRows
private theorem box30328_31_gram489_run32_eq : (box30328_31_gram489_run0.bind (run row30328Orientation.signs 27 0xa3b7a0b7b052a051b3a0b2a0a3b7a0b7a172b052a051b3a0b2a07210a3b7a0b7b0a771a5a172b052a051b3a0b2a07210a3b7a0b771a5)) = box30328_31_gram489_run32 := by decide +kernel

private theorem box30328_31_gram489_run : box30328_31_gram485_right.bind (run row30328Orientation.signs 59 0xa3b7a0b7b052a051b3a0b2a0a3b7a0b7a172b052a051b3a0b2a07210a3b7a0b7b0a771a5a172b052a051b3a0b2a07210a3b7a0b771a5a172b052b3a0b2a07210a0b7b0a771a5b052b271a051a372a1723270721071a5a172721071a5a172721071a5a172721071a5a172721071a53120a1b7b3a7ba75) = box30328_31_gram489_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0xa3b7a0b7b052a051b3a0b2a0a3b7a0b7a172b052a051b3a0b2a07210a3b7a0b7b0a771a5a172b052a051b3a0b2a07210a3b7a0b771a5a172b052b3a0b2a07210a0b7b0a771a5b052b271a051a372a1723270721071a5a172721071a5a172721071a5a172721071a5a172721071a53120a1b7b3a7ba75 box30328_31_gram489_run0_eq (box30328_31_gram489_run32_eq)

private def box30328_31_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram489_run32 0 0 0 5 (136869301531349) false).map Grid.toRows)
private def box30328_31_gram489_left : Option (Grid 12) := box30328_31_gram489_leftRows.map Grid.ofRows
private theorem box30328_31_gram489_left_eq : splitChild? row30328Orientation.signs box30328_31_gram489_run32 0 0 0 5 (136869301531349) false = box30328_31_gram489_left := by decide +kernel

private def box30328_31_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram489_run32 0 0 0 5 (136869301531349) true).map Grid.toRows)
private def box30328_31_gram489_right : Option (Grid 12) := box30328_31_gram489_rightRows.map Grid.ofRows
private theorem box30328_31_gram489_right_eq : splitChild? row30328Orientation.signs box30328_31_gram489_run32 0 0 0 5 (136869301531349) true = box30328_31_gram489_right := by decide +kernel

private def box30328_31_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram489_left.bind (run row30328Orientation.signs 32 0x653263b86583865363725310321086ba53b7b3a5a85363a2a672a372317053103210a8b7a2b5b275875365723172532031207210321053b771a5a175a17231722150))).map Grid.toRows)
private def box30328_31_gram490_run0 : Option (Grid 12) := box30328_31_gram490_run0Rows.map Grid.ofRows
private theorem box30328_31_gram490_run0_eq : (box30328_31_gram489_left.bind (run row30328Orientation.signs 32 0x653263b86583865363725310321086ba53b7b3a5a85363a2a672a372317053103210a8b7a2b5b275875365723172532031207210321053b771a5a175a17231722150)) = box30328_31_gram490_run0 := by decide +kernel

private def box30328_31_gram490_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram490_run0.bind (run row30328Orientation.signs 1 0x6532))).map Grid.toRows)
private def box30328_31_gram490_run32 : Option (Grid 12) := box30328_31_gram490_run32Rows.map Grid.ofRows
private theorem box30328_31_gram490_run32_eq : (box30328_31_gram490_run0.bind (run row30328Orientation.signs 1 0x6532)) = box30328_31_gram490_run32 := by decide +kernel

private theorem box30328_31_gram490_run : box30328_31_gram489_left.bind (run row30328Orientation.signs 33 0x653263b86583865363725310321086ba53b7b3a5a85363a2a672a372317053103210a8b7a2b5b275875365723172532031207210321053b771a5a175a17231722150) = box30328_31_gram490_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x653263b86583865363725310321086ba53b7b3a5a85363a2a672a372317053103210a8b7a2b5b275875365723172532031207210321053b771a5a175a17231722150 box30328_31_gram490_run0_eq (box30328_31_gram490_run32_eq)

def box30328_31_gram490 : Tree 12 := .close 33 0x653263b86583865363725310321086ba53b7b3a5a85363a2a672a372317053103210a8b7a2b5b275875365723172532031207210321053b771a5a175a17231722150
private theorem box30328_31_gram490_checked : box30328_31_gram490.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram489_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram490_run (by decide +kernel)

private def box30328_31_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram489_right.bind (run row30328Orientation.signs 32 0x80b6608565838073876286526052653263b853b782b66583b07382536372b35286a05310321053b78073a853875363a2a672a372b3a03170823053103210a8b7a3b753b7a2b5a0b5b27580738753657231726072b052b271a051b3a032a0312053107210a3b753b7a2b5a0b571a5b0a5a175a1723172b052b271a051b3a032a02150))).map Grid.toRows)
private def box30328_31_gram491_run0 : Option (Grid 12) := box30328_31_gram491_run0Rows.map Grid.ofRows
private theorem box30328_31_gram491_run0_eq : (box30328_31_gram489_right.bind (run row30328Orientation.signs 32 0x80b6608565838073876286526052653263b853b782b66583b07382536372b35286a05310321053b78073a853875363a2a672a372b3a03170823053103210a8b7a3b753b7a2b5a0b5b27580738753657231726072b052b271a051b3a032a0312053107210a3b753b7a2b5a0b571a5b0a5a175a1723172b052b271a051b3a032a02150)) = box30328_31_gram491_run0 := by decide +kernel

private def box30328_31_gram491_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram491_run0.bind (run row30328Orientation.signs 32 0x80b6608565838073876286526052653263b853b782b66583b07382536372b35286a05310321053b78073a853875363a2a672a372b3a03170823053103210a8b7a3b7))).map Grid.toRows)
private def box30328_31_gram491_run32 : Option (Grid 12) := box30328_31_gram491_run32Rows.map Grid.ofRows
private theorem box30328_31_gram491_run32_eq : (box30328_31_gram491_run0.bind (run row30328Orientation.signs 32 0x80b6608565838073876286526052653263b853b782b66583b07382536372b35286a05310321053b78073a853875363a2a672a372b3a03170823053103210a8b7a3b7)) = box30328_31_gram491_run32 := by decide +kernel

private def box30328_31_gram491_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram491_run32.bind (run row30328Orientation.signs 1 0x80b6))).map Grid.toRows)
private def box30328_31_gram491_run64 : Option (Grid 12) := box30328_31_gram491_run64Rows.map Grid.ofRows
private theorem box30328_31_gram491_run64_eq : (box30328_31_gram491_run32.bind (run row30328Orientation.signs 1 0x80b6)) = box30328_31_gram491_run64 := by decide +kernel

private theorem box30328_31_gram491_run : box30328_31_gram489_right.bind (run row30328Orientation.signs 65 0x80b6608565838073876286526052653263b853b782b66583b07382536372b35286a05310321053b78073a853875363a2a672a372b3a03170823053103210a8b7a3b753b7a2b5a0b5b27580738753657231726072b052b271a051b3a032a0312053107210a3b753b7a2b5a0b571a5b0a5a175a1723172b052b271a051b3a032a02150) = box30328_31_gram491_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x80b6608565838073876286526052653263b853b782b66583b07382536372b35286a05310321053b78073a853875363a2a672a372b3a03170823053103210a8b7a3b753b7a2b5a0b5b27580738753657231726072b052b271a051b3a032a0312053107210a3b753b7a2b5a0b571a5b0a5a175a1723172b052b271a051b3a032a02150 box30328_31_gram491_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x80b6608565838073876286526052653263b853b782b66583b07382536372b35286a05310321053b78073a853875363a2a672a372b3a03170823053103210a8b7a3b7 box30328_31_gram491_run32_eq (box30328_31_gram491_run64_eq))

def box30328_31_gram491 : Tree 12 := .close 65 0x80b6608565838073876286526052653263b853b782b66583b07382536372b35286a05310321053b78073a853875363a2a672a372b3a03170823053103210a8b7a3b753b7a2b5a0b5b27580738753657231726072b052b271a051b3a032a0312053107210a3b753b7a2b5a0b571a5b0a5a175a1723172b052b271a051b3a032a02150
private theorem box30328_31_gram491_checked : box30328_31_gram491.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram489_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram491_run (by decide +kernel)

def box30328_31_gram489 : Tree 12 := .split 59 0xa3b7a0b7b052a051b3a0b2a0a3b7a0b7a172b052a051b3a0b2a07210a3b7a0b7b0a771a5a172b052a051b3a0b2a07210a3b7a0b771a5a172b052b3a0b2a07210a0b7b0a771a5b052b271a051a372a1723270721071a5a172721071a5a172721071a5a172721071a5a172721071a53120a1b7b3a7ba75 0 5 (136869301531349) box30328_31_gram490 box30328_31_gram491
private theorem box30328_31_gram489_checked : box30328_31_gram489.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram485_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram489_run box30328_31_gram489_left_eq box30328_31_gram489_right_eq box30328_31_gram490_checked box30328_31_gram491_checked

def box30328_31_gram485 : Tree 12 := .split 6 0x7120a0736372327072507230 5 7 (-160472443225627) box30328_31_gram486 box30328_31_gram489
private theorem box30328_31_gram485_checked : box30328_31_gram485.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram481_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram485_run box30328_31_gram485_left_eq box30328_31_gram485_right_eq box30328_31_gram486_checked box30328_31_gram489_checked

def box30328_31_gram481 : Tree 12 := .split 4 0xa0b5b052a0512150 0 7 (108857933793623) box30328_31_gram482 box30328_31_gram485
private theorem box30328_31_gram481_checked : box30328_31_gram481.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram475_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram481_run box30328_31_gram481_left_eq box30328_31_gram481_right_eq box30328_31_gram482_checked box30328_31_gram485_checked

def box30328_31_gram475 : Tree 12 := .split 4 0x71a5a1b5b2a5ba75 0 5 (131267027983804) box30328_31_gram476 box30328_31_gram481
theorem box30328_31_gram475_checked : box30328_31_gram475.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram474_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram475_run box30328_31_gram475_left_eq box30328_31_gram475_right_eq box30328_31_gram476_checked box30328_31_gram481_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
