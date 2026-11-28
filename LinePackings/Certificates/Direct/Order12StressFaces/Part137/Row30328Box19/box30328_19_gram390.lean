module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.Bounds

/-! # Gram checks for row 30328 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_19_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram389_left.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_19_gram390_run0 : Option (Grid 12) := box30328_19_gram390_run0Rows.map Grid.ofRows
private theorem box30328_19_gram390_run0_eq : (box30328_19_gram389_left.bind (run row30328Orientation.signs 1 0xba75)) = box30328_19_gram390_run0 := by decide +kernel

private theorem box30328_19_gram390_run : box30328_19_gram389_left.bind (run row30328Orientation.signs 1 0xba75) = box30328_19_gram390_run0 :=
  box30328_19_gram390_run0_eq

private def box30328_19_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram390_run0 0 0 0 5 (138624396537688) false).map Grid.toRows)
private def box30328_19_gram390_left : Option (Grid 12) := box30328_19_gram390_leftRows.map Grid.ofRows
private theorem box30328_19_gram390_left_eq : splitChild? row30328Orientation.signs box30328_19_gram390_run0 0 0 0 5 (138624396537688) false = box30328_19_gram390_left := by decide +kernel

private def box30328_19_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram390_run0 0 0 0 5 (138624396537688) true).map Grid.toRows)
private def box30328_19_gram390_right : Option (Grid 12) := box30328_19_gram390_rightRows.map Grid.ofRows
private theorem box30328_19_gram390_right_eq : splitChild? row30328Orientation.signs box30328_19_gram390_run0 0 0 0 5 (138624396537688) true = box30328_19_gram390_right := by decide +kernel

private def box30328_19_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram390_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_19_gram391_run0 : Option (Grid 12) := box30328_19_gram391_run0Rows.map Grid.ofRows
private theorem box30328_19_gram391_run0_eq : (box30328_19_gram390_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_19_gram391_run0 := by decide +kernel

private theorem box30328_19_gram391_run : box30328_19_gram390_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_19_gram391_run0 :=
  box30328_19_gram391_run0_eq

private def box30328_19_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram391_run0 0 0 0 7 (138624396537688) false).map Grid.toRows)
private def box30328_19_gram391_left : Option (Grid 12) := box30328_19_gram391_leftRows.map Grid.ofRows
private theorem box30328_19_gram391_left_eq : splitChild? row30328Orientation.signs box30328_19_gram391_run0 0 0 0 7 (138624396537688) false = box30328_19_gram391_left := by decide +kernel

private def box30328_19_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram391_run0 0 0 0 7 (138624396537688) true).map Grid.toRows)
private def box30328_19_gram391_right : Option (Grid 12) := box30328_19_gram391_rightRows.map Grid.ofRows
private theorem box30328_19_gram391_right_eq : splitChild? row30328Orientation.signs box30328_19_gram391_run0 0 0 0 7 (138624396537688) true = box30328_19_gram391_right := by decide +kernel

private def box30328_19_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram391_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_19_gram392_run0 : Option (Grid 12) := box30328_19_gram392_run0Rows.map Grid.ofRows
private theorem box30328_19_gram392_run0_eq : (box30328_19_gram391_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_19_gram392_run0 := by decide +kernel

private theorem box30328_19_gram392_run : box30328_19_gram391_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_19_gram392_run0 :=
  box30328_19_gram392_run0_eq

private def box30328_19_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram392_run0 0 0 5 7 (-186226320703543) false).map Grid.toRows)
private def box30328_19_gram392_left : Option (Grid 12) := box30328_19_gram392_leftRows.map Grid.ofRows
private theorem box30328_19_gram392_left_eq : splitChild? row30328Orientation.signs box30328_19_gram392_run0 0 0 5 7 (-186226320703543) false = box30328_19_gram392_left := by decide +kernel

private def box30328_19_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram392_run0 0 0 5 7 (-186226320703543) true).map Grid.toRows)
private def box30328_19_gram392_right : Option (Grid 12) := box30328_19_gram392_rightRows.map Grid.ofRows
private theorem box30328_19_gram392_right_eq : splitChild? row30328Orientation.signs box30328_19_gram392_run0 0 0 5 7 (-186226320703543) true = box30328_19_gram392_right := by decide +kernel

private def box30328_19_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram392_left.bind (run row30328Orientation.signs 24 0x607363b8865365b065706370865063b853b7b0736052b3a08650ba75b07580736572a372a07260725370327087507250))).map Grid.toRows)
private def box30328_19_gram393_run0 : Option (Grid 12) := box30328_19_gram393_run0Rows.map Grid.ofRows
private theorem box30328_19_gram393_run0_eq : (box30328_19_gram392_left.bind (run row30328Orientation.signs 24 0x607363b8865365b065706370865063b853b7b0736052b3a08650ba75b07580736572a372a07260725370327087507250)) = box30328_19_gram393_run0 := by decide +kernel

private theorem box30328_19_gram393_run : box30328_19_gram392_left.bind (run row30328Orientation.signs 24 0x607363b8865365b065706370865063b853b7b0736052b3a08650ba75b07580736572a372a07260725370327087507250) = box30328_19_gram393_run0 :=
  box30328_19_gram393_run0_eq

def box30328_19_gram393 : Tree 12 := .close 24 0x607363b8865365b065706370865063b853b7b0736052b3a08650ba75b07580736572a372a07260725370327087507250
private theorem box30328_19_gram393_checked : box30328_19_gram393.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram392_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram393_run (by decide +kernel)

private def box30328_19_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram392_right.bind (run row30328Orientation.signs 3 0xb2a5b0a5ba75))).map Grid.toRows)
private def box30328_19_gram394_run0 : Option (Grid 12) := box30328_19_gram394_run0Rows.map Grid.ofRows
private theorem box30328_19_gram394_run0_eq : (box30328_19_gram392_right.bind (run row30328Orientation.signs 3 0xb2a5b0a5ba75)) = box30328_19_gram394_run0 := by decide +kernel

private theorem box30328_19_gram394_run : box30328_19_gram392_right.bind (run row30328Orientation.signs 3 0xb2a5b0a5ba75) = box30328_19_gram394_run0 :=
  box30328_19_gram394_run0_eq

private def box30328_19_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram394_run0 0 0 0 5 (127148088925996) false).map Grid.toRows)
private def box30328_19_gram394_left : Option (Grid 12) := box30328_19_gram394_leftRows.map Grid.ofRows
private theorem box30328_19_gram394_left_eq : splitChild? row30328Orientation.signs box30328_19_gram394_run0 0 0 0 5 (127148088925996) false = box30328_19_gram394_left := by decide +kernel

private def box30328_19_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram394_run0 0 0 0 5 (127148088925996) true).map Grid.toRows)
private def box30328_19_gram394_right : Option (Grid 12) := box30328_19_gram394_rightRows.map Grid.ofRows
private theorem box30328_19_gram394_right_eq : splitChild? row30328Orientation.signs box30328_19_gram394_run0 0 0 0 5 (127148088925996) true = box30328_19_gram394_right := by decide +kernel

private def box30328_19_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram394_left.bind (run row30328Orientation.signs 32 0x72b571a580738753a17231726052b25071305310321053b771a5b0736572a1723172b3a07130321072b571a5a372a1723172b250321072b571a5b073a1723172a072a051a1b0b3a032a0b25072b571a5b073a372a172a072b3a03270b25072b5a0b571a5b073a372b052a1b0b3a032a0b250b210b073a372b3a072b5a0b5b073a372b052b3a03270b21072b5a0b5b073b052b3a0b210a0b5b073b052b3a0b210b073b3a071203120a0b5a372b052327072502150))).map Grid.toRows)
private def box30328_19_gram395_run0 : Option (Grid 12) := box30328_19_gram395_run0Rows.map Grid.ofRows
private theorem box30328_19_gram395_run0_eq : (box30328_19_gram394_left.bind (run row30328Orientation.signs 32 0x72b571a580738753a17231726052b25071305310321053b771a5b0736572a1723172b3a07130321072b571a5a372a1723172b250321072b571a5b073a1723172a072a051a1b0b3a032a0b25072b571a5b073a372a172a072b3a03270b25072b5a0b571a5b073a372b052a1b0b3a032a0b250b210b073a372b3a072b5a0b5b073a372b052b3a03270b21072b5a0b5b073b052b3a0b210a0b5b073b052b3a0b210b073b3a071203120a0b5a372b052327072502150)) = box30328_19_gram395_run0 := by decide +kernel

private def box30328_19_gram395_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram395_run0.bind (run row30328Orientation.signs 32 0x72b571a580738753a17231726052b25071305310321053b771a5b0736572a1723172b3a07130321072b571a5a372a1723172b250321072b571a5b073a1723172a072a051a1b0b3a032a0b25072b571a5b073a372a172a072b3a03270b25072b5a0b571a5b073a372b052a1b0b3a032a0b250b210))).map Grid.toRows)
private def box30328_19_gram395_run32 : Option (Grid 12) := box30328_19_gram395_run32Rows.map Grid.ofRows
private theorem box30328_19_gram395_run32_eq : (box30328_19_gram395_run0.bind (run row30328Orientation.signs 32 0x72b571a580738753a17231726052b25071305310321053b771a5b0736572a1723172b3a07130321072b571a5a372a1723172b250321072b571a5b073a1723172a072a051a1b0b3a032a0b25072b571a5b073a372a172a072b3a03270b25072b5a0b571a5b073a372b052a1b0b3a032a0b250b210)) = box30328_19_gram395_run32 := by decide +kernel

private def box30328_19_gram395_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram395_run32.bind (run row30328Orientation.signs 26 0x72b571a580738753a17231726052b25071305310321053b771a5b0736572a1723172b3a07130321072b571a5a372a1723172b250))).map Grid.toRows)
private def box30328_19_gram395_run64 : Option (Grid 12) := box30328_19_gram395_run64Rows.map Grid.ofRows
private theorem box30328_19_gram395_run64_eq : (box30328_19_gram395_run32.bind (run row30328Orientation.signs 26 0x72b571a580738753a17231726052b25071305310321053b771a5b0736572a1723172b3a07130321072b571a5a372a1723172b250)) = box30328_19_gram395_run64 := by decide +kernel

private theorem box30328_19_gram395_run : box30328_19_gram394_left.bind (run row30328Orientation.signs 90 0x72b571a580738753a17231726052b25071305310321053b771a5b0736572a1723172b3a07130321072b571a5a372a1723172b250321072b571a5b073a1723172a072a051a1b0b3a032a0b25072b571a5b073a372a172a072b3a03270b25072b5a0b571a5b073a372b052a1b0b3a032a0b250b210b073a372b3a072b5a0b5b073a372b052b3a03270b21072b5a0b5b073b052b3a0b210a0b5b073b052b3a0b210b073b3a071203120a0b5a372b052327072502150) = box30328_19_gram395_run64 :=
  run_from_eq row30328Orientation.signs 32 58 0x72b571a580738753a17231726052b25071305310321053b771a5b0736572a1723172b3a07130321072b571a5a372a1723172b250321072b571a5b073a1723172a072a051a1b0b3a032a0b25072b571a5b073a372a172a072b3a03270b25072b5a0b571a5b073a372b052a1b0b3a032a0b250b210b073a372b3a072b5a0b5b073a372b052b3a03270b21072b5a0b5b073b052b3a0b210a0b5b073b052b3a0b210b073b3a071203120a0b5a372b052327072502150 box30328_19_gram395_run0_eq (run_from_eq row30328Orientation.signs 32 26 0x72b571a580738753a17231726052b25071305310321053b771a5b0736572a1723172b3a07130321072b571a5a372a1723172b250321072b571a5b073a1723172a072a051a1b0b3a032a0b25072b571a5b073a372a172a072b3a03270b25072b5a0b571a5b073a372b052a1b0b3a032a0b250b210 box30328_19_gram395_run32_eq (box30328_19_gram395_run64_eq))

private def box30328_19_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram395_run64 0 0 0 7 (127148088925996) false).map Grid.toRows)
private def box30328_19_gram395_left : Option (Grid 12) := box30328_19_gram395_leftRows.map Grid.ofRows
private theorem box30328_19_gram395_left_eq : splitChild? row30328Orientation.signs box30328_19_gram395_run64 0 0 0 7 (127148088925996) false = box30328_19_gram395_left := by decide +kernel

private def box30328_19_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram395_run64 0 0 0 7 (127148088925996) true).map Grid.toRows)
private def box30328_19_gram395_right : Option (Grid 12) := box30328_19_gram395_rightRows.map Grid.ofRows
private theorem box30328_19_gram395_right_eq : splitChild? row30328Orientation.signs box30328_19_gram395_run64 0 0 0 7 (127148088925996) true = box30328_19_gram395_right := by decide +kernel

private def box30328_19_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram395_left.bind (run row30328Orientation.signs 22 0x7063637260527632321063b872b565838653317265b06370b2505310321063b8b07331726072b37086503210))).map Grid.toRows)
private def box30328_19_gram396_run0 : Option (Grid 12) := box30328_19_gram396_run0Rows.map Grid.ofRows
private theorem box30328_19_gram396_run0_eq : (box30328_19_gram395_left.bind (run row30328Orientation.signs 22 0x7063637260527632321063b872b565838653317265b06370b2505310321063b8b07331726072b37086503210)) = box30328_19_gram396_run0 := by decide +kernel

private theorem box30328_19_gram396_run : box30328_19_gram395_left.bind (run row30328Orientation.signs 22 0x7063637260527632321063b872b565838653317265b06370b2505310321063b8b07331726072b37086503210) = box30328_19_gram396_run0 :=
  box30328_19_gram396_run0_eq

def box30328_19_gram396 : Tree 12 := .close 22 0x7063637260527632321063b872b565838653317265b06370b2505310321063b8b07331726072b37086503210
private theorem box30328_19_gram396_checked : box30328_19_gram396.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram395_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram396_run (by decide +kernel)

private def box30328_19_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram395_right.bind (run row30328Orientation.signs 15 0x763063b886536372605265b065a05310321063b86572a072607286507230))).map Grid.toRows)
private def box30328_19_gram397_run0 : Option (Grid 12) := box30328_19_gram397_run0Rows.map Grid.ofRows
private theorem box30328_19_gram397_run0_eq : (box30328_19_gram395_right.bind (run row30328Orientation.signs 15 0x763063b886536372605265b065a05310321063b86572a072607286507230)) = box30328_19_gram397_run0 := by decide +kernel

private theorem box30328_19_gram397_run : box30328_19_gram395_right.bind (run row30328Orientation.signs 15 0x763063b886536372605265b065a05310321063b86572a072607286507230) = box30328_19_gram397_run0 :=
  box30328_19_gram397_run0_eq

def box30328_19_gram397 : Tree 12 := .close 15 0x763063b886536372605265b065a05310321063b86572a072607286507230
private theorem box30328_19_gram397_checked : box30328_19_gram397.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram395_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram397_run (by decide +kernel)

def box30328_19_gram395 : Tree 12 := .split 90 0x72b571a580738753a17231726052b25071305310321053b771a5b0736572a1723172b3a07130321072b571a5a372a1723172b250321072b571a5b073a1723172a072a051a1b0b3a032a0b25072b571a5b073a372a172a072b3a03270b25072b5a0b571a5b073a372b052a1b0b3a032a0b250b210b073a372b3a072b5a0b5b073a372b052b3a03270b21072b5a0b5b073b052b3a0b210a0b5b073b052b3a0b210b073b3a071203120a0b5a372b052327072502150 0 7 (127148088925996) box30328_19_gram396 box30328_19_gram397
private theorem box30328_19_gram395_checked : box30328_19_gram395.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram394_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram395_run box30328_19_gram395_left_eq box30328_19_gram395_right_eq box30328_19_gram396_checked box30328_19_gram397_checked

private def box30328_19_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram394_right.bind (run row30328Orientation.signs 32 0x63b8865080738753605253106572317265a032a053b772b5a0b571a5a372b052a051a1b0b3a032a0b250b210a0b5b073a372b052b3a0b2a032a0a0b5a372b0526052b2a032a03120a0b5b0a56572a372b05272502150))).map Grid.toRows)
private def box30328_19_gram398_run0 : Option (Grid 12) := box30328_19_gram398_run0Rows.map Grid.ofRows
private theorem box30328_19_gram398_run0_eq : (box30328_19_gram394_right.bind (run row30328Orientation.signs 32 0x63b8865080738753605253106572317265a032a053b772b5a0b571a5a372b052a051a1b0b3a032a0b250b210a0b5b073a372b052b3a0b2a032a0a0b5a372b0526052b2a032a03120a0b5b0a56572a372b05272502150)) = box30328_19_gram398_run0 := by decide +kernel

private def box30328_19_gram398_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram398_run0.bind (run row30328Orientation.signs 11 0x63b8865080738753605253106572317265a032a053b7))).map Grid.toRows)
private def box30328_19_gram398_run32 : Option (Grid 12) := box30328_19_gram398_run32Rows.map Grid.ofRows
private theorem box30328_19_gram398_run32_eq : (box30328_19_gram398_run0.bind (run row30328Orientation.signs 11 0x63b8865080738753605253106572317265a032a053b7)) = box30328_19_gram398_run32 := by decide +kernel

private theorem box30328_19_gram398_run : box30328_19_gram394_right.bind (run row30328Orientation.signs 43 0x63b8865080738753605253106572317265a032a053b772b5a0b571a5a372b052a051a1b0b3a032a0b250b210a0b5b073a372b052b3a0b2a032a0a0b5a372b0526052b2a032a03120a0b5b0a56572a372b05272502150) = box30328_19_gram398_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x63b8865080738753605253106572317265a032a053b772b5a0b571a5a372b052a051a1b0b3a032a0b250b210a0b5b073a372b052b3a0b2a032a0a0b5a372b0526052b2a032a03120a0b5b0a56572a372b05272502150 box30328_19_gram398_run0_eq (box30328_19_gram398_run32_eq)

private def box30328_19_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram398_run32 0 0 0 7 (127148088925996) false).map Grid.toRows)
private def box30328_19_gram398_left : Option (Grid 12) := box30328_19_gram398_leftRows.map Grid.ofRows
private theorem box30328_19_gram398_left_eq : splitChild? row30328Orientation.signs box30328_19_gram398_run32 0 0 0 7 (127148088925996) false = box30328_19_gram398_left := by decide +kernel

private def box30328_19_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram398_run32 0 0 0 7 (127148088925996) true).map Grid.toRows)
private def box30328_19_gram398_right : Option (Grid 12) := box30328_19_gram398_rightRows.map Grid.ofRows
private theorem box30328_19_gram398_right_eq : splitChild? row30328Orientation.signs box30328_19_gram398_run32 0 0 0 7 (127148088925996) true = box30328_19_gram398_right := by decide +kernel

private def box30328_19_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram398_left.bind (run row30328Orientation.signs 14 0x7063605263b8658386536370865053b765b065a0b370b073a07272a0))).map Grid.toRows)
private def box30328_19_gram399_run0 : Option (Grid 12) := box30328_19_gram399_run0Rows.map Grid.ofRows
private theorem box30328_19_gram399_run0_eq : (box30328_19_gram398_left.bind (run row30328Orientation.signs 14 0x7063605263b8658386536370865053b765b065a0b370b073a07272a0)) = box30328_19_gram399_run0 := by decide +kernel

private theorem box30328_19_gram399_run : box30328_19_gram398_left.bind (run row30328Orientation.signs 14 0x7063605263b8658386536370865053b765b065a0b370b073a07272a0) = box30328_19_gram399_run0 :=
  box30328_19_gram399_run0_eq

def box30328_19_gram399 : Tree 12 := .close 14 0x7063605263b8658386536370865053b765b065a0b370b073a07272a0
private theorem box30328_19_gram399_checked : box30328_19_gram399.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram398_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram399_run (by decide +kernel)

private def box30328_19_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram398_right.bind (run row30328Orientation.signs 31 0x7286827676b5658387638653825363725372653287b032a0873063b880b68673b073a07380738753a253a37263725372a072607253703270725082307230))).map Grid.toRows)
private def box30328_19_gram400_run0 : Option (Grid 12) := box30328_19_gram400_run0Rows.map Grid.ofRows
private theorem box30328_19_gram400_run0_eq : (box30328_19_gram398_right.bind (run row30328Orientation.signs 31 0x7286827676b5658387638653825363725372653287b032a0873063b880b68673b073a07380738753a253a37263725372a072607253703270725082307230)) = box30328_19_gram400_run0 := by decide +kernel

private theorem box30328_19_gram400_run : box30328_19_gram398_right.bind (run row30328Orientation.signs 31 0x7286827676b5658387638653825363725372653287b032a0873063b880b68673b073a07380738753a253a37263725372a072607253703270725082307230) = box30328_19_gram400_run0 :=
  box30328_19_gram400_run0_eq

def box30328_19_gram400 : Tree 12 := .close 31 0x7286827676b5658387638653825363725372653287b032a0873063b880b68673b073a07380738753a253a37263725372a072607253703270725082307230
private theorem box30328_19_gram400_checked : box30328_19_gram400.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram398_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram400_run (by decide +kernel)

def box30328_19_gram398 : Tree 12 := .split 43 0x63b8865080738753605253106572317265a032a053b772b5a0b571a5a372b052a051a1b0b3a032a0b250b210a0b5b073a372b052b3a0b2a032a0a0b5a372b0526052b2a032a03120a0b5b0a56572a372b05272502150 0 7 (127148088925996) box30328_19_gram399 box30328_19_gram400
private theorem box30328_19_gram398_checked : box30328_19_gram398.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram394_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram398_run box30328_19_gram398_left_eq box30328_19_gram398_right_eq box30328_19_gram399_checked box30328_19_gram400_checked

def box30328_19_gram394 : Tree 12 := .split 3 0xb2a5b0a5ba75 0 5 (127148088925996) box30328_19_gram395 box30328_19_gram398
private theorem box30328_19_gram394_checked : box30328_19_gram394.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram392_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram394_run box30328_19_gram394_left_eq box30328_19_gram394_right_eq box30328_19_gram395_checked box30328_19_gram398_checked

def box30328_19_gram392 : Tree 12 := .split 2 0x63723270 5 7 (-186226320703543) box30328_19_gram393 box30328_19_gram394
private theorem box30328_19_gram392_checked : box30328_19_gram392.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram391_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram392_run box30328_19_gram392_left_eq box30328_19_gram392_right_eq box30328_19_gram393_checked box30328_19_gram394_checked

private def box30328_19_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram391_right.bind (run row30328Orientation.signs 32 0xb086b0838073607386b086a0b3a08750a83063b880b6b073b0526052b271b3a0a85086507120b2a7b0a7b0a5a0738073a6726572a3726372a07260727152327072507230))).map Grid.toRows)
private def box30328_19_gram401_run0 : Option (Grid 12) := box30328_19_gram401_run0Rows.map Grid.ofRows
private theorem box30328_19_gram401_run0_eq : (box30328_19_gram391_right.bind (run row30328Orientation.signs 32 0xb086b0838073607386b086a0b3a08750a83063b880b6b073b0526052b271b3a0a85086507120b2a7b0a7b0a5a0738073a6726572a3726372a07260727152327072507230)) = box30328_19_gram401_run0 := by decide +kernel

private def box30328_19_gram401_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram401_run0.bind (run row30328Orientation.signs 2 0xb086b083))).map Grid.toRows)
private def box30328_19_gram401_run32 : Option (Grid 12) := box30328_19_gram401_run32Rows.map Grid.ofRows
private theorem box30328_19_gram401_run32_eq : (box30328_19_gram401_run0.bind (run row30328Orientation.signs 2 0xb086b083)) = box30328_19_gram401_run32 := by decide +kernel

private theorem box30328_19_gram401_run : box30328_19_gram391_right.bind (run row30328Orientation.signs 34 0xb086b0838073607386b086a0b3a08750a83063b880b6b073b0526052b271b3a0a85086507120b2a7b0a7b0a5a0738073a6726572a3726372a07260727152327072507230) = box30328_19_gram401_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0xb086b0838073607386b086a0b3a08750a83063b880b6b073b0526052b271b3a0a85086507120b2a7b0a7b0a5a0738073a6726572a3726372a07260727152327072507230 box30328_19_gram401_run0_eq (box30328_19_gram401_run32_eq)

def box30328_19_gram401 : Tree 12 := .close 34 0xb086b0838073607386b086a0b3a08750a83063b880b6b073b0526052b271b3a0a85086507120b2a7b0a7b0a5a0738073a6726572a3726372a07260727152327072507230
private theorem box30328_19_gram401_checked : box30328_19_gram401.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram391_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram401_run (by decide +kernel)

def box30328_19_gram391 : Tree 12 := .split 1 0x2150 0 7 (138624396537688) box30328_19_gram392 box30328_19_gram401
private theorem box30328_19_gram391_checked : box30328_19_gram391.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram390_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram391_run box30328_19_gram391_left_eq box30328_19_gram391_right_eq box30328_19_gram392_checked box30328_19_gram401_checked

private def box30328_19_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram390_right.bind (run row30328Orientation.signs 4 0x6372327072502150))).map Grid.toRows)
private def box30328_19_gram402_run0 : Option (Grid 12) := box30328_19_gram402_run0Rows.map Grid.ofRows
private theorem box30328_19_gram402_run0_eq : (box30328_19_gram390_right.bind (run row30328Orientation.signs 4 0x6372327072502150)) = box30328_19_gram402_run0 := by decide +kernel

private theorem box30328_19_gram402_run : box30328_19_gram390_right.bind (run row30328Orientation.signs 4 0x6372327072502150) = box30328_19_gram402_run0 :=
  box30328_19_gram402_run0_eq

private def box30328_19_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram402_run0 0 0 0 7 (138624396537688) false).map Grid.toRows)
private def box30328_19_gram402_left : Option (Grid 12) := box30328_19_gram402_leftRows.map Grid.ofRows
private theorem box30328_19_gram402_left_eq : splitChild? row30328Orientation.signs box30328_19_gram402_run0 0 0 0 7 (138624396537688) false = box30328_19_gram402_left := by decide +kernel

private def box30328_19_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram402_run0 0 0 0 7 (138624396537688) true).map Grid.toRows)
private def box30328_19_gram402_right : Option (Grid 12) := box30328_19_gram402_rightRows.map Grid.ofRows
private theorem box30328_19_gram402_right_eq : splitChild? row30328Orientation.signs box30328_19_gram402_run0 0 0 0 7 (138624396537688) true = box30328_19_gram402_right := by decide +kernel

private def box30328_19_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram402_left.bind (run row30328Orientation.signs 6 0xa372b052b271712072507150))).map Grid.toRows)
private def box30328_19_gram403_run0 : Option (Grid 12) := box30328_19_gram403_run0Rows.map Grid.ofRows
private theorem box30328_19_gram403_run0_eq : (box30328_19_gram402_left.bind (run row30328Orientation.signs 6 0xa372b052b271712072507150)) = box30328_19_gram403_run0 := by decide +kernel

private theorem box30328_19_gram403_run : box30328_19_gram402_left.bind (run row30328Orientation.signs 6 0xa372b052b271712072507150) = box30328_19_gram403_run0 :=
  box30328_19_gram403_run0_eq

private def box30328_19_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram403_run0 0 0 5 7 (-186226320703543) false).map Grid.toRows)
private def box30328_19_gram403_left : Option (Grid 12) := box30328_19_gram403_leftRows.map Grid.ofRows
private theorem box30328_19_gram403_left_eq : splitChild? row30328Orientation.signs box30328_19_gram403_run0 0 0 5 7 (-186226320703543) false = box30328_19_gram403_left := by decide +kernel

private def box30328_19_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram403_run0 0 0 5 7 (-186226320703543) true).map Grid.toRows)
private def box30328_19_gram403_right : Option (Grid 12) := box30328_19_gram403_rightRows.map Grid.ofRows
private theorem box30328_19_gram403_right_eq : splitChild? row30328Orientation.signs box30328_19_gram403_run0 0 0 5 7 (-186226320703543) true = box30328_19_gram403_right := by decide +kernel

private def box30328_19_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram403_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_19_gram404_run0 : Option (Grid 12) := box30328_19_gram404_run0Rows.map Grid.ofRows
private theorem box30328_19_gram404_run0_eq : (box30328_19_gram403_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_19_gram404_run0 := by decide +kernel

private theorem box30328_19_gram404_run : box30328_19_gram403_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_19_gram404_run0 :=
  box30328_19_gram404_run0_eq

def box30328_19_gram404 : Tree 12 := .close 1 0x7150
private theorem box30328_19_gram404_checked : box30328_19_gram404.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram403_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram404_run (by decide +kernel)

private def box30328_19_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram403_right.bind (run row30328Orientation.signs 22 0x86a065a08073a8538753a6b0a1b053b7b3a06370a0b5a372b0526052b2a032a0a8b5a0b5b0a5ba7565725370))).map Grid.toRows)
private def box30328_19_gram405_run0 : Option (Grid 12) := box30328_19_gram405_run0Rows.map Grid.ofRows
private theorem box30328_19_gram405_run0_eq : (box30328_19_gram403_right.bind (run row30328Orientation.signs 22 0x86a065a08073a8538753a6b0a1b053b7b3a06370a0b5a372b0526052b2a032a0a8b5a0b5b0a5ba7565725370)) = box30328_19_gram405_run0 := by decide +kernel

private theorem box30328_19_gram405_run : box30328_19_gram403_right.bind (run row30328Orientation.signs 22 0x86a065a08073a8538753a6b0a1b053b7b3a06370a0b5a372b0526052b2a032a0a8b5a0b5b0a5ba7565725370) = box30328_19_gram405_run0 :=
  box30328_19_gram405_run0_eq

private def box30328_19_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram405_run0 0 0 0 5 (150100704149380) false).map Grid.toRows)
private def box30328_19_gram405_left : Option (Grid 12) := box30328_19_gram405_leftRows.map Grid.ofRows
private theorem box30328_19_gram405_left_eq : splitChild? row30328Orientation.signs box30328_19_gram405_run0 0 0 0 5 (150100704149380) false = box30328_19_gram405_left := by decide +kernel

private def box30328_19_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram405_run0 0 0 0 5 (150100704149380) true).map Grid.toRows)
private def box30328_19_gram405_right : Option (Grid 12) := box30328_19_gram405_rightRows.map Grid.ofRows
private theorem box30328_19_gram405_right_eq : splitChild? row30328Orientation.signs box30328_19_gram405_run0 0 0 0 5 (150100704149380) true = box30328_19_gram405_right := by decide +kernel

private def box30328_19_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram405_left.bind (run row30328Orientation.signs 18 0x7063605263b88653865063b8658365b0865063b8b0a580738753b052a05165a053708650))).map Grid.toRows)
private def box30328_19_gram406_run0 : Option (Grid 12) := box30328_19_gram406_run0Rows.map Grid.ofRows
private theorem box30328_19_gram406_run0_eq : (box30328_19_gram405_left.bind (run row30328Orientation.signs 18 0x7063605263b88653865063b8658365b0865063b8b0a580738753b052a05165a053708650)) = box30328_19_gram406_run0 := by decide +kernel

private theorem box30328_19_gram406_run : box30328_19_gram405_left.bind (run row30328Orientation.signs 18 0x7063605263b88653865063b8658365b0865063b8b0a580738753b052a05165a053708650) = box30328_19_gram406_run0 :=
  box30328_19_gram406_run0_eq

def box30328_19_gram406 : Tree 12 := .close 18 0x7063605263b88653865063b8658365b0865063b8b0a580738753b052a05165a053708650
private theorem box30328_19_gram406_checked : box30328_19_gram406.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram405_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram406_run (by decide +kernel)

private def box30328_19_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram405_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_19_gram407_run0 : Option (Grid 12) := box30328_19_gram407_run0Rows.map Grid.ofRows
private theorem box30328_19_gram407_run0_eq : (box30328_19_gram405_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_19_gram407_run0 := by decide +kernel

private theorem box30328_19_gram407_run : box30328_19_gram405_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_19_gram407_run0 :=
  box30328_19_gram407_run0_eq

def box30328_19_gram407 : Tree 12 := .close 1 0x7150
private theorem box30328_19_gram407_checked : box30328_19_gram407.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram405_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram407_run (by decide +kernel)

def box30328_19_gram405 : Tree 12 := .split 22 0x86a065a08073a8538753a6b0a1b053b7b3a06370a0b5a372b0526052b2a032a0a8b5a0b5b0a5ba7565725370 0 5 (150100704149380) box30328_19_gram406 box30328_19_gram407
private theorem box30328_19_gram405_checked : box30328_19_gram405.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram403_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram405_run box30328_19_gram405_left_eq box30328_19_gram405_right_eq box30328_19_gram406_checked box30328_19_gram407_checked

def box30328_19_gram403 : Tree 12 := .split 6 0xa372b052b271712072507150 5 7 (-186226320703543) box30328_19_gram404 box30328_19_gram405
private theorem box30328_19_gram403_checked : box30328_19_gram403.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram402_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram403_run box30328_19_gram403_left_eq box30328_19_gram403_right_eq box30328_19_gram404_checked box30328_19_gram405_checked

private def box30328_19_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram402_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_19_gram408_run0 : Option (Grid 12) := box30328_19_gram408_run0Rows.map Grid.ofRows
private theorem box30328_19_gram408_run0_eq : (box30328_19_gram402_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_19_gram408_run0 := by decide +kernel

private theorem box30328_19_gram408_run : box30328_19_gram402_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_19_gram408_run0 :=
  box30328_19_gram408_run0_eq

def box30328_19_gram408 : Tree 12 := .close 1 0x7150
private theorem box30328_19_gram408_checked : box30328_19_gram408.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram402_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram408_run (by decide +kernel)

def box30328_19_gram402 : Tree 12 := .split 4 0x6372327072502150 0 7 (138624396537688) box30328_19_gram403 box30328_19_gram408
private theorem box30328_19_gram402_checked : box30328_19_gram402.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram390_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram402_run box30328_19_gram402_left_eq box30328_19_gram402_right_eq box30328_19_gram403_checked box30328_19_gram408_checked

def box30328_19_gram390 : Tree 12 := .split 1 0xba75 0 5 (138624396537688) box30328_19_gram391 box30328_19_gram402
theorem box30328_19_gram390_checked : box30328_19_gram390.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram389_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram390_run box30328_19_gram390_left_eq box30328_19_gram390_right_eq box30328_19_gram391_checked box30328_19_gram402_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
