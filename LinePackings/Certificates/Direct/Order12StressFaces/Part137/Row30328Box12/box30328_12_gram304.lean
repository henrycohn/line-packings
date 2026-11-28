module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.Bounds

/-! # Gram checks for row 30328 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_12_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram303_left.bind (run row30328Orientation.signs 2 0xb2a5ba75))).map Grid.toRows)
private def box30328_12_gram304_run0 : Option (Grid 12) := box30328_12_gram304_run0Rows.map Grid.ofRows
private theorem box30328_12_gram304_run0_eq : (box30328_12_gram303_left.bind (run row30328Orientation.signs 2 0xb2a5ba75)) = box30328_12_gram304_run0 := by decide +kernel

private theorem box30328_12_gram304_run : box30328_12_gram303_left.bind (run row30328Orientation.signs 2 0xb2a5ba75) = box30328_12_gram304_run0 :=
  box30328_12_gram304_run0_eq

private def box30328_12_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram304_run0 0 0 0 5 (136392300865726) false).map Grid.toRows)
private def box30328_12_gram304_left : Option (Grid 12) := box30328_12_gram304_leftRows.map Grid.ofRows
private theorem box30328_12_gram304_left_eq : splitChild? row30328Orientation.signs box30328_12_gram304_run0 0 0 0 5 (136392300865726) false = box30328_12_gram304_left := by decide +kernel

private def box30328_12_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram304_run0 0 0 0 5 (136392300865726) true).map Grid.toRows)
private def box30328_12_gram304_right : Option (Grid 12) := box30328_12_gram304_rightRows.map Grid.ofRows
private theorem box30328_12_gram304_right_eq : splitChild? row30328Orientation.signs box30328_12_gram304_run0 0 0 0 5 (136392300865726) true = box30328_12_gram304_right := by decide +kernel

private def box30328_12_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram304_left.bind (run row30328Orientation.signs 2 0xb0522150))).map Grid.toRows)
private def box30328_12_gram305_run0 : Option (Grid 12) := box30328_12_gram305_run0Rows.map Grid.ofRows
private theorem box30328_12_gram305_run0_eq : (box30328_12_gram304_left.bind (run row30328Orientation.signs 2 0xb0522150)) = box30328_12_gram305_run0 := by decide +kernel

private theorem box30328_12_gram305_run : box30328_12_gram304_left.bind (run row30328Orientation.signs 2 0xb0522150) = box30328_12_gram305_run0 :=
  box30328_12_gram305_run0_eq

private def box30328_12_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram305_run0 0 0 0 7 (136392300865726) false).map Grid.toRows)
private def box30328_12_gram305_left : Option (Grid 12) := box30328_12_gram305_leftRows.map Grid.ofRows
private theorem box30328_12_gram305_left_eq : splitChild? row30328Orientation.signs box30328_12_gram305_run0 0 0 0 7 (136392300865726) false = box30328_12_gram305_left := by decide +kernel

private def box30328_12_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram305_run0 0 0 0 7 (136392300865726) true).map Grid.toRows)
private def box30328_12_gram305_right : Option (Grid 12) := box30328_12_gram305_rightRows.map Grid.ofRows
private theorem box30328_12_gram305_right_eq : splitChild? row30328Orientation.signs box30328_12_gram305_run0 0 0 0 7 (136392300865726) true = box30328_12_gram305_right := by decide +kernel

private theorem box30328_12_gram306_run : box30328_12_gram305_left.bind (run row30328Orientation.signs 0 0x0) = box30328_12_gram305_left :=
  run_from_zero row30328Orientation.signs 0 box30328_12_gram305_left

private def box30328_12_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram305_left 0 0 5 7 (-184144349647361) false).map Grid.toRows)
private def box30328_12_gram306_left : Option (Grid 12) := box30328_12_gram306_leftRows.map Grid.ofRows
private theorem box30328_12_gram306_left_eq : splitChild? row30328Orientation.signs box30328_12_gram305_left 0 0 5 7 (-184144349647361) false = box30328_12_gram306_left := by decide +kernel

private def box30328_12_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram305_left 0 0 5 7 (-184144349647361) true).map Grid.toRows)
private def box30328_12_gram306_right : Option (Grid 12) := box30328_12_gram306_rightRows.map Grid.ofRows
private theorem box30328_12_gram306_right_eq : splitChild? row30328Orientation.signs box30328_12_gram305_left 0 0 5 7 (-184144349647361) true = box30328_12_gram306_right := by decide +kernel

private def box30328_12_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram306_left.bind (run row30328Orientation.signs 32 0x8520821080b6827680736073876387b063708730763063b882b680b6865365b0637063b8865053b772b565a2a6b0b370b073b052a051a1b0b3a0b2a0b073b0526052b3a0b2a5b0a5ba756572a3726372a07232707250))).map Grid.toRows)
private def box30328_12_gram307_run0 : Option (Grid 12) := box30328_12_gram307_run0Rows.map Grid.ofRows
private theorem box30328_12_gram307_run0_eq : (box30328_12_gram306_left.bind (run row30328Orientation.signs 32 0x8520821080b6827680736073876387b063708730763063b882b680b6865365b0637063b8865053b772b565a2a6b0b370b073b052a051a1b0b3a0b2a0b073b0526052b3a0b2a5b0a5ba756572a3726372a07232707250)) = box30328_12_gram307_run0 := by decide +kernel

private def box30328_12_gram307_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram307_run0.bind (run row30328Orientation.signs 11 0x8520821080b6827680736073876387b0637087307630))).map Grid.toRows)
private def box30328_12_gram307_run32 : Option (Grid 12) := box30328_12_gram307_run32Rows.map Grid.ofRows
private theorem box30328_12_gram307_run32_eq : (box30328_12_gram307_run0.bind (run row30328Orientation.signs 11 0x8520821080b6827680736073876387b0637087307630)) = box30328_12_gram307_run32 := by decide +kernel

private theorem box30328_12_gram307_run : box30328_12_gram306_left.bind (run row30328Orientation.signs 43 0x8520821080b6827680736073876387b063708730763063b882b680b6865365b0637063b8865053b772b565a2a6b0b370b073b052a051a1b0b3a0b2a0b073b0526052b3a0b2a5b0a5ba756572a3726372a07232707250) = box30328_12_gram307_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x8520821080b6827680736073876387b063708730763063b882b680b6865365b0637063b8865053b772b565a2a6b0b370b073b052a051a1b0b3a0b2a0b073b0526052b3a0b2a5b0a5ba756572a3726372a07232707250 box30328_12_gram307_run0_eq (box30328_12_gram307_run32_eq)

def box30328_12_gram307 : Tree 12 := .close 43 0x8520821080b6827680736073876387b063708730763063b882b680b6865365b0637063b8865053b772b565a2a6b0b370b073b052a051a1b0b3a0b2a0b073b0526052b3a0b2a5b0a5ba756572a3726372a07232707250
private theorem box30328_12_gram307_checked : box30328_12_gram307.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram306_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram307_run (by decide +kernel)

private def box30328_12_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram306_right.bind (run row30328Orientation.signs 3 0xb2a5b0a5ba75))).map Grid.toRows)
private def box30328_12_gram308_run0 : Option (Grid 12) := box30328_12_gram308_run0Rows.map Grid.ofRows
private theorem box30328_12_gram308_run0_eq : (box30328_12_gram306_right.bind (run row30328Orientation.signs 3 0xb2a5b0a5ba75)) = box30328_12_gram308_run0 := by decide +kernel

private theorem box30328_12_gram308_run : box30328_12_gram306_right.bind (run row30328Orientation.signs 3 0xb2a5b0a5ba75) = box30328_12_gram308_run0 :=
  box30328_12_gram308_run0_eq

private def box30328_12_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram308_run0 0 0 0 5 (124759481587751) false).map Grid.toRows)
private def box30328_12_gram308_left : Option (Grid 12) := box30328_12_gram308_leftRows.map Grid.ofRows
private theorem box30328_12_gram308_left_eq : splitChild? row30328Orientation.signs box30328_12_gram308_run0 0 0 0 5 (124759481587751) false = box30328_12_gram308_left := by decide +kernel

private def box30328_12_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram308_run0 0 0 0 5 (124759481587751) true).map Grid.toRows)
private def box30328_12_gram308_right : Option (Grid 12) := box30328_12_gram308_rightRows.map Grid.ofRows
private theorem box30328_12_gram308_right_eq : splitChild? row30328Orientation.signs box30328_12_gram308_run0 0 0 0 5 (124759481587751) true = box30328_12_gram308_right := by decide +kernel

private def box30328_12_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram308_left.bind (run row30328Orientation.signs 32 0x8562653263b882b665838253637286505320321063b88053865031508230531053b731726072b3a0321031b772b571a56572a372a172a072b3a0b25072b5a0b571a5b073a372b052a051a1b0b3a03270b250b21072b5a0b5b073a372b052a051a1b0b3a03270b21072b5a0b5b073b052b3a0b210a0b5b073b3a071203120a372a072b052327072502150))).map Grid.toRows)
private def box30328_12_gram309_run0 : Option (Grid 12) := box30328_12_gram309_run0Rows.map Grid.ofRows
private theorem box30328_12_gram309_run0_eq : (box30328_12_gram308_left.bind (run row30328Orientation.signs 32 0x8562653263b882b665838253637286505320321063b88053865031508230531053b731726072b3a0321031b772b571a56572a372a172a072b3a0b25072b5a0b571a5b073a372b052a051a1b0b3a03270b250b21072b5a0b5b073a372b052a051a1b0b3a03270b21072b5a0b5b073b052b3a0b210a0b5b073b3a071203120a372a072b052327072502150)) = box30328_12_gram309_run0 := by decide +kernel

private def box30328_12_gram309_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram309_run0.bind (run row30328Orientation.signs 32 0x8562653263b882b665838253637286505320321063b88053865031508230531053b731726072b3a0321031b772b571a56572a372a172a072b3a0b25072b5a0b571a5b073a372b052a051))).map Grid.toRows)
private def box30328_12_gram309_run32 : Option (Grid 12) := box30328_12_gram309_run32Rows.map Grid.ofRows
private theorem box30328_12_gram309_run32_eq : (box30328_12_gram309_run0.bind (run row30328Orientation.signs 32 0x8562653263b882b665838253637286505320321063b88053865031508230531053b731726072b3a0321031b772b571a56572a372a172a072b3a0b25072b5a0b571a5b073a372b052a051)) = box30328_12_gram309_run32 := by decide +kernel

private def box30328_12_gram309_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram309_run32.bind (run row30328Orientation.signs 5 0x8562653263b882b66583))).map Grid.toRows)
private def box30328_12_gram309_run64 : Option (Grid 12) := box30328_12_gram309_run64Rows.map Grid.ofRows
private theorem box30328_12_gram309_run64_eq : (box30328_12_gram309_run32.bind (run row30328Orientation.signs 5 0x8562653263b882b66583)) = box30328_12_gram309_run64 := by decide +kernel

private theorem box30328_12_gram309_run : box30328_12_gram308_left.bind (run row30328Orientation.signs 69 0x8562653263b882b665838253637286505320321063b88053865031508230531053b731726072b3a0321031b772b571a56572a372a172a072b3a0b25072b5a0b571a5b073a372b052a051a1b0b3a03270b250b21072b5a0b5b073a372b052a051a1b0b3a03270b21072b5a0b5b073b052b3a0b210a0b5b073b3a071203120a372a072b052327072502150) = box30328_12_gram309_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0x8562653263b882b665838253637286505320321063b88053865031508230531053b731726072b3a0321031b772b571a56572a372a172a072b3a0b25072b5a0b571a5b073a372b052a051a1b0b3a03270b250b21072b5a0b5b073a372b052a051a1b0b3a03270b21072b5a0b5b073b052b3a0b210a0b5b073b3a071203120a372a072b052327072502150 box30328_12_gram309_run0_eq (run_from_eq row30328Orientation.signs 32 5 0x8562653263b882b665838253637286505320321063b88053865031508230531053b731726072b3a0321031b772b571a56572a372a172a072b3a0b25072b5a0b571a5b073a372b052a051 box30328_12_gram309_run32_eq (box30328_12_gram309_run64_eq))

def box30328_12_gram309 : Tree 12 := .close 69 0x8562653263b882b665838253637286505320321063b88053865031508230531053b731726072b3a0321031b772b571a56572a372a172a072b3a0b25072b5a0b571a5b073a372b052a051a1b0b3a03270b250b21072b5a0b5b073a372b052a051a1b0b3a03270b21072b5a0b5b073b052b3a0b210a0b5b073b3a071203120a372a072b052327072502150
private theorem box30328_12_gram309_checked : box30328_12_gram309.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram308_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram309_run (by decide +kernel)

private def box30328_12_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram308_right.bind (run row30328Orientation.signs 32 0x7063605263b865838652865082b66583807387536372605286505310321063b8658386503150531063b88073875382536372317260528650823053103210807387536572317260525310321072b56572317232a0b25053b772b571a5b073a372a051a1b0b3a072a032a0b250a0b5b073a372b052a051a1b0b3a032a0b210b073b052b3a03120b210a0b5b0a5a372b052327072502150))).map Grid.toRows)
private def box30328_12_gram310_run0 : Option (Grid 12) := box30328_12_gram310_run0Rows.map Grid.ofRows
private theorem box30328_12_gram310_run0_eq : (box30328_12_gram308_right.bind (run row30328Orientation.signs 32 0x7063605263b865838652865082b66583807387536372605286505310321063b8658386503150531063b88073875382536372317260528650823053103210807387536572317260525310321072b56572317232a0b25053b772b571a5b073a372a051a1b0b3a072a032a0b250a0b5b073a372b052a051a1b0b3a032a0b210b073b052b3a03120b210a0b5b0a5a372b052327072502150)) = box30328_12_gram310_run0 := by decide +kernel

private def box30328_12_gram310_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram310_run0.bind (run row30328Orientation.signs 32 0x7063605263b865838652865082b66583807387536372605286505310321063b8658386503150531063b88073875382536372317260528650823053103210807387536572317260525310321072b56572317232a0b250))).map Grid.toRows)
private def box30328_12_gram310_run32 : Option (Grid 12) := box30328_12_gram310_run32Rows.map Grid.ofRows
private theorem box30328_12_gram310_run32_eq : (box30328_12_gram310_run0.bind (run row30328Orientation.signs 32 0x7063605263b865838652865082b66583807387536372605286505310321063b8658386503150531063b88073875382536372317260528650823053103210807387536572317260525310321072b56572317232a0b250)) = box30328_12_gram310_run32 := by decide +kernel

private def box30328_12_gram310_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram310_run32.bind (run row30328Orientation.signs 11 0x7063605263b865838652865082b66583807387536372))).map Grid.toRows)
private def box30328_12_gram310_run64 : Option (Grid 12) := box30328_12_gram310_run64Rows.map Grid.ofRows
private theorem box30328_12_gram310_run64_eq : (box30328_12_gram310_run32.bind (run row30328Orientation.signs 11 0x7063605263b865838652865082b66583807387536372)) = box30328_12_gram310_run64 := by decide +kernel

private theorem box30328_12_gram310_run : box30328_12_gram308_right.bind (run row30328Orientation.signs 75 0x7063605263b865838652865082b66583807387536372605286505310321063b8658386503150531063b88073875382536372317260528650823053103210807387536572317260525310321072b56572317232a0b25053b772b571a5b073a372a051a1b0b3a072a032a0b250a0b5b073a372b052a051a1b0b3a032a0b210b073b052b3a03120b210a0b5b0a5a372b052327072502150) = box30328_12_gram310_run64 :=
  run_from_eq row30328Orientation.signs 32 43 0x7063605263b865838652865082b66583807387536372605286505310321063b8658386503150531063b88073875382536372317260528650823053103210807387536572317260525310321072b56572317232a0b25053b772b571a5b073a372a051a1b0b3a072a032a0b250a0b5b073a372b052a051a1b0b3a032a0b210b073b052b3a03120b210a0b5b0a5a372b052327072502150 box30328_12_gram310_run0_eq (run_from_eq row30328Orientation.signs 32 11 0x7063605263b865838652865082b66583807387536372605286505310321063b8658386503150531063b88073875382536372317260528650823053103210807387536572317260525310321072b56572317232a0b250 box30328_12_gram310_run32_eq (box30328_12_gram310_run64_eq))

def box30328_12_gram310 : Tree 12 := .close 75 0x7063605263b865838652865082b66583807387536372605286505310321063b8658386503150531063b88073875382536372317260528650823053103210807387536572317260525310321072b56572317232a0b25053b772b571a5b073a372a051a1b0b3a072a032a0b250a0b5b073a372b052a051a1b0b3a032a0b210b073b052b3a03120b210a0b5b0a5a372b052327072502150
private theorem box30328_12_gram310_checked : box30328_12_gram310.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram308_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram310_run (by decide +kernel)

def box30328_12_gram308 : Tree 12 := .split 3 0xb2a5b0a5ba75 0 5 (124759481587751) box30328_12_gram309 box30328_12_gram310
private theorem box30328_12_gram308_checked : box30328_12_gram308.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram306_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram308_run box30328_12_gram308_left_eq box30328_12_gram308_right_eq box30328_12_gram309_checked box30328_12_gram310_checked

def box30328_12_gram306 : Tree 12 := .split 0 0x0 5 7 (-184144349647361) box30328_12_gram307 box30328_12_gram308
private theorem box30328_12_gram306_checked : box30328_12_gram306.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram305_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram306_run box30328_12_gram306_left_eq box30328_12_gram306_right_eq box30328_12_gram307_checked box30328_12_gram308_checked

private def box30328_12_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram305_right.bind (run row30328Orientation.signs 32 0x80b6b07380736073706387b0863063b880b6b0736073b052b3a0b2a06370865063b880b6b073b0526052b3a0b2a08650b2a7b0a5a07380736572a3726372a0726072327072507230))).map Grid.toRows)
private def box30328_12_gram311_run0 : Option (Grid 12) := box30328_12_gram311_run0Rows.map Grid.ofRows
private theorem box30328_12_gram311_run0_eq : (box30328_12_gram305_right.bind (run row30328Orientation.signs 32 0x80b6b07380736073706387b0863063b880b6b0736073b052b3a0b2a06370865063b880b6b073b0526052b3a0b2a08650b2a7b0a5a07380736572a3726372a0726072327072507230)) = box30328_12_gram311_run0 := by decide +kernel

private def box30328_12_gram311_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram311_run0.bind (run row30328Orientation.signs 4 0x80b6b07380736073))).map Grid.toRows)
private def box30328_12_gram311_run32 : Option (Grid 12) := box30328_12_gram311_run32Rows.map Grid.ofRows
private theorem box30328_12_gram311_run32_eq : (box30328_12_gram311_run0.bind (run row30328Orientation.signs 4 0x80b6b07380736073)) = box30328_12_gram311_run32 := by decide +kernel

private theorem box30328_12_gram311_run : box30328_12_gram305_right.bind (run row30328Orientation.signs 36 0x80b6b07380736073706387b0863063b880b6b0736073b052b3a0b2a06370865063b880b6b073b0526052b3a0b2a08650b2a7b0a5a07380736572a3726372a0726072327072507230) = box30328_12_gram311_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x80b6b07380736073706387b0863063b880b6b0736073b052b3a0b2a06370865063b880b6b073b0526052b3a0b2a08650b2a7b0a5a07380736572a3726372a0726072327072507230 box30328_12_gram311_run0_eq (box30328_12_gram311_run32_eq)

def box30328_12_gram311 : Tree 12 := .close 36 0x80b6b07380736073706387b0863063b880b6b0736073b052b3a0b2a06370865063b880b6b073b0526052b3a0b2a08650b2a7b0a5a07380736572a3726372a0726072327072507230
private theorem box30328_12_gram311_checked : box30328_12_gram311.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram305_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram311_run (by decide +kernel)

def box30328_12_gram305 : Tree 12 := .split 2 0xb0522150 0 7 (136392300865726) box30328_12_gram306 box30328_12_gram311
private theorem box30328_12_gram305_checked : box30328_12_gram305.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram304_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram305_run box30328_12_gram305_left_eq box30328_12_gram305_right_eq box30328_12_gram306_checked box30328_12_gram311_checked

private def box30328_12_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram304_right.bind (run row30328Orientation.signs 3 0xb0a532707250))).map Grid.toRows)
private def box30328_12_gram312_run0 : Option (Grid 12) := box30328_12_gram312_run0Rows.map Grid.ofRows
private theorem box30328_12_gram312_run0_eq : (box30328_12_gram304_right.bind (run row30328Orientation.signs 3 0xb0a532707250)) = box30328_12_gram312_run0 := by decide +kernel

private theorem box30328_12_gram312_run : box30328_12_gram304_right.bind (run row30328Orientation.signs 3 0xb0a532707250) = box30328_12_gram312_run0 :=
  box30328_12_gram312_run0_eq

private def box30328_12_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram312_run0 0 0 0 7 (136392300865726) false).map Grid.toRows)
private def box30328_12_gram312_left : Option (Grid 12) := box30328_12_gram312_leftRows.map Grid.ofRows
private theorem box30328_12_gram312_left_eq : splitChild? row30328Orientation.signs box30328_12_gram312_run0 0 0 0 7 (136392300865726) false = box30328_12_gram312_left := by decide +kernel

private def box30328_12_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram312_run0 0 0 0 7 (136392300865726) true).map Grid.toRows)
private def box30328_12_gram312_right : Option (Grid 12) := box30328_12_gram312_rightRows.map Grid.ofRows
private theorem box30328_12_gram312_right_eq : splitChild? row30328Orientation.signs box30328_12_gram312_run0 0 0 0 7 (136392300865726) true = box30328_12_gram312_right := by decide +kernel

private def box30328_12_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram312_left.bind (run row30328Orientation.signs 10 0xa372b052b2a032a0a37232a0a0b5a372b0527250))).map Grid.toRows)
private def box30328_12_gram313_run0 : Option (Grid 12) := box30328_12_gram313_run0Rows.map Grid.ofRows
private theorem box30328_12_gram313_run0_eq : (box30328_12_gram312_left.bind (run row30328Orientation.signs 10 0xa372b052b2a032a0a37232a0a0b5a372b0527250)) = box30328_12_gram313_run0 := by decide +kernel

private theorem box30328_12_gram313_run : box30328_12_gram312_left.bind (run row30328Orientation.signs 10 0xa372b052b2a032a0a37232a0a0b5a372b0527250) = box30328_12_gram313_run0 :=
  box30328_12_gram313_run0_eq

private def box30328_12_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram313_run0 0 0 5 7 (-184144349647361) false).map Grid.toRows)
private def box30328_12_gram313_left : Option (Grid 12) := box30328_12_gram313_leftRows.map Grid.ofRows
private theorem box30328_12_gram313_left_eq : splitChild? row30328Orientation.signs box30328_12_gram313_run0 0 0 5 7 (-184144349647361) false = box30328_12_gram313_left := by decide +kernel

private def box30328_12_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram313_run0 0 0 5 7 (-184144349647361) true).map Grid.toRows)
private def box30328_12_gram313_right : Option (Grid 12) := box30328_12_gram313_rightRows.map Grid.ofRows
private theorem box30328_12_gram313_right_eq : splitChild? row30328Orientation.signs box30328_12_gram313_run0 0 0 5 7 (-184144349647361) true = box30328_12_gram313_right := by decide +kernel

private def box30328_12_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram313_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_12_gram314_run0 : Option (Grid 12) := box30328_12_gram314_run0Rows.map Grid.ofRows
private theorem box30328_12_gram314_run0_eq : (box30328_12_gram313_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_12_gram314_run0 := by decide +kernel

private theorem box30328_12_gram314_run : box30328_12_gram313_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_12_gram314_run0 :=
  box30328_12_gram314_run0_eq

def box30328_12_gram314 : Tree 12 := .close 1 0x7150
private theorem box30328_12_gram314_checked : box30328_12_gram314.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram313_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram314_run (by decide +kernel)

private def box30328_12_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram313_right.bind (run row30328Orientation.signs 26 0x53b7a6b0b3a072b5a67260526572a372b2a032a072b5a0b571a5b073b052a1b0b3a0b2a0a0b5a372b052b2a032a0a0b5b0a5ba75))).map Grid.toRows)
private def box30328_12_gram315_run0 : Option (Grid 12) := box30328_12_gram315_run0Rows.map Grid.ofRows
private theorem box30328_12_gram315_run0_eq : (box30328_12_gram313_right.bind (run row30328Orientation.signs 26 0x53b7a6b0b3a072b5a67260526572a372b2a032a072b5a0b571a5b073b052a1b0b3a0b2a0a0b5a372b052b2a032a0a0b5b0a5ba75)) = box30328_12_gram315_run0 := by decide +kernel

private theorem box30328_12_gram315_run : box30328_12_gram313_right.bind (run row30328Orientation.signs 26 0x53b7a6b0b3a072b5a67260526572a372b2a032a072b5a0b571a5b073b052a1b0b3a0b2a0a0b5a372b052b2a032a0a0b5b0a5ba75) = box30328_12_gram315_run0 :=
  box30328_12_gram315_run0_eq

private def box30328_12_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram315_run0 0 0 0 5 (148025120143701) false).map Grid.toRows)
private def box30328_12_gram315_left : Option (Grid 12) := box30328_12_gram315_leftRows.map Grid.ofRows
private theorem box30328_12_gram315_left_eq : splitChild? row30328Orientation.signs box30328_12_gram315_run0 0 0 0 5 (148025120143701) false = box30328_12_gram315_left := by decide +kernel

private def box30328_12_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram315_run0 0 0 0 5 (148025120143701) true).map Grid.toRows)
private def box30328_12_gram315_right : Option (Grid 12) := box30328_12_gram315_rightRows.map Grid.ofRows
private theorem box30328_12_gram315_right_eq : splitChild? row30328Orientation.signs box30328_12_gram315_run0 0 0 0 5 (148025120143701) true = box30328_12_gram315_right := by decide +kernel

private def box30328_12_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram315_left.bind (run row30328Orientation.signs 32 0x7063605263b865838652865082b680b665838073875382536372605286508230531063b8807387536572317265a032a08650531072b580738753a3723172a6b086a065a0b2a032a031205310a8b7a0b58073a85387533172b052a05132a02150))).map Grid.toRows)
private def box30328_12_gram316_run0 : Option (Grid 12) := box30328_12_gram316_run0Rows.map Grid.ofRows
private theorem box30328_12_gram316_run0_eq : (box30328_12_gram315_left.bind (run row30328Orientation.signs 32 0x7063605263b865838652865082b680b665838073875382536372605286508230531063b8807387536572317265a032a08650531072b580738753a3723172a6b086a065a0b2a032a031205310a8b7a0b58073a85387533172b052a05132a02150)) = box30328_12_gram316_run0 := by decide +kernel

private def box30328_12_gram316_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram316_run0.bind (run row30328Orientation.signs 16 0x7063605263b865838652865082b680b665838073875382536372605286508230))).map Grid.toRows)
private def box30328_12_gram316_run32 : Option (Grid 12) := box30328_12_gram316_run32Rows.map Grid.ofRows
private theorem box30328_12_gram316_run32_eq : (box30328_12_gram316_run0.bind (run row30328Orientation.signs 16 0x7063605263b865838652865082b680b665838073875382536372605286508230)) = box30328_12_gram316_run32 := by decide +kernel

private theorem box30328_12_gram316_run : box30328_12_gram315_left.bind (run row30328Orientation.signs 48 0x7063605263b865838652865082b680b665838073875382536372605286508230531063b8807387536572317265a032a08650531072b580738753a3723172a6b086a065a0b2a032a031205310a8b7a0b58073a85387533172b052a05132a02150) = box30328_12_gram316_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x7063605263b865838652865082b680b665838073875382536372605286508230531063b8807387536572317265a032a08650531072b580738753a3723172a6b086a065a0b2a032a031205310a8b7a0b58073a85387533172b052a05132a02150 box30328_12_gram316_run0_eq (box30328_12_gram316_run32_eq)

def box30328_12_gram316 : Tree 12 := .close 48 0x7063605263b865838652865082b680b665838073875382536372605286508230531063b8807387536572317265a032a08650531072b580738753a3723172a6b086a065a0b2a032a031205310a8b7a0b58073a85387533172b052a05132a02150
private theorem box30328_12_gram316_checked : box30328_12_gram316.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram315_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram316_run (by decide +kernel)

private def box30328_12_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram315_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_12_gram317_run0 : Option (Grid 12) := box30328_12_gram317_run0Rows.map Grid.ofRows
private theorem box30328_12_gram317_run0_eq : (box30328_12_gram315_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_12_gram317_run0 := by decide +kernel

private theorem box30328_12_gram317_run : box30328_12_gram315_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_12_gram317_run0 :=
  box30328_12_gram317_run0_eq

def box30328_12_gram317 : Tree 12 := .close 1 0x7150
private theorem box30328_12_gram317_checked : box30328_12_gram317.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram315_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram317_run (by decide +kernel)

def box30328_12_gram315 : Tree 12 := .split 26 0x53b7a6b0b3a072b5a67260526572a372b2a032a072b5a0b571a5b073b052a1b0b3a0b2a0a0b5a372b052b2a032a0a0b5b0a5ba75 0 5 (148025120143701) box30328_12_gram316 box30328_12_gram317
private theorem box30328_12_gram315_checked : box30328_12_gram315.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram313_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram315_run box30328_12_gram315_left_eq box30328_12_gram315_right_eq box30328_12_gram316_checked box30328_12_gram317_checked

def box30328_12_gram313 : Tree 12 := .split 10 0xa372b052b2a032a0a37232a0a0b5a372b0527250 5 7 (-184144349647361) box30328_12_gram314 box30328_12_gram315
private theorem box30328_12_gram313_checked : box30328_12_gram313.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram312_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram313_run box30328_12_gram313_left_eq box30328_12_gram313_right_eq box30328_12_gram314_checked box30328_12_gram315_checked

private def box30328_12_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram312_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_12_gram318_run0 : Option (Grid 12) := box30328_12_gram318_run0Rows.map Grid.ofRows
private theorem box30328_12_gram318_run0_eq : (box30328_12_gram312_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_12_gram318_run0 := by decide +kernel

private theorem box30328_12_gram318_run : box30328_12_gram312_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_12_gram318_run0 :=
  box30328_12_gram318_run0_eq

def box30328_12_gram318 : Tree 12 := .close 1 0x7150
private theorem box30328_12_gram318_checked : box30328_12_gram318.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram312_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram318_run (by decide +kernel)

def box30328_12_gram312 : Tree 12 := .split 3 0xb0a532707250 0 7 (136392300865726) box30328_12_gram313 box30328_12_gram318
private theorem box30328_12_gram312_checked : box30328_12_gram312.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram304_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram312_run box30328_12_gram312_left_eq box30328_12_gram312_right_eq box30328_12_gram313_checked box30328_12_gram318_checked

def box30328_12_gram304 : Tree 12 := .split 2 0xb2a5ba75 0 5 (136392300865726) box30328_12_gram305 box30328_12_gram312
theorem box30328_12_gram304_checked : box30328_12_gram304.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram303_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram304_run box30328_12_gram304_left_eq box30328_12_gram304_right_eq box30328_12_gram305_checked box30328_12_gram312_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
