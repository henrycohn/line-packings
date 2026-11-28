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
private theorem box17503_14_gram2388_run : box17503_14_gram2387_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram2387_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram2387_left

private def box17503_14_gram2388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2387_left 0 0 1 8 (128795131357800) false).map Grid.toRows)
private def box17503_14_gram2388_left : Option (Grid 11) := box17503_14_gram2388_leftRows.map Grid.ofRows
private theorem box17503_14_gram2388_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2387_left 0 0 1 8 (128795131357800) false = box17503_14_gram2388_left := by decide +kernel

private def box17503_14_gram2388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2387_left 0 0 1 8 (128795131357800) true).map Grid.toRows)
private def box17503_14_gram2388_right : Option (Grid 11) := box17503_14_gram2388_rightRows.map Grid.ofRows
private theorem box17503_14_gram2388_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2387_left 0 0 1 8 (128795131357800) true = box17503_14_gram2388_right := by decide +kernel

private def box17503_14_gram2389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2388_left.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_14_gram2389_run0 : Option (Grid 11) := box17503_14_gram2389_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2389_run0_eq : (box17503_14_gram2388_left.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_14_gram2389_run0 := by decide +kernel

private theorem box17503_14_gram2389_run : box17503_14_gram2388_left.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_14_gram2389_run0 :=
  box17503_14_gram2389_run0_eq

private def box17503_14_gram2389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2389_run0 0 0 1 10 (188337404563329) false).map Grid.toRows)
private def box17503_14_gram2389_left : Option (Grid 11) := box17503_14_gram2389_leftRows.map Grid.ofRows
private theorem box17503_14_gram2389_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2389_run0 0 0 1 10 (188337404563329) false = box17503_14_gram2389_left := by decide +kernel

private def box17503_14_gram2389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2389_run0 0 0 1 10 (188337404563329) true).map Grid.toRows)
private def box17503_14_gram2389_right : Option (Grid 11) := box17503_14_gram2389_rightRows.map Grid.ofRows
private theorem box17503_14_gram2389_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2389_run0 0 0 1 10 (188337404563329) true = box17503_14_gram2389_right := by decide +kernel

private def box17503_14_gram2390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2389_left.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a2859084904184a082a0a3104310918484a140a1a081))).map Grid.toRows)
private def box17503_14_gram2390_run0 : Option (Grid 11) := box17503_14_gram2390_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2390_run0_eq : (box17503_14_gram2389_left.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a2859084904184a082a0a3104310918484a140a1a081)) = box17503_14_gram2390_run0 := by decide +kernel

private def box17503_14_gram2390_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2390_run0.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a28590849041))).map Grid.toRows)
private def box17503_14_gram2390_run8 : Option (Grid 11) := box17503_14_gram2390_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2390_run8_eq : (box17503_14_gram2390_run0.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a28590849041)) = box17503_14_gram2390_run8 := by decide +kernel

private theorem box17503_14_gram2390_run : box17503_14_gram2389_left.bind (run row17503Orientation.signs 16 0x82a0a28582a0a28582a0a2859084904184a082a0a3104310918484a140a1a081) = box17503_14_gram2390_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x82a0a28582a0a28582a0a2859084904184a082a0a3104310918484a140a1a081 box17503_14_gram2390_run0_eq (box17503_14_gram2390_run8_eq)

private def box17503_14_gram2390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2390_run8 0 0 8 10 (-40397740279893) false).map Grid.toRows)
private def box17503_14_gram2390_left : Option (Grid 11) := box17503_14_gram2390_leftRows.map Grid.ofRows
private theorem box17503_14_gram2390_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2390_run8 0 0 8 10 (-40397740279893) false = box17503_14_gram2390_left := by decide +kernel

private def box17503_14_gram2390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2390_run8 0 0 8 10 (-40397740279893) true).map Grid.toRows)
private def box17503_14_gram2390_right : Option (Grid 11) := box17503_14_gram2390_rightRows.map Grid.ofRows
private theorem box17503_14_gram2390_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2390_run8 0 0 8 10 (-40397740279893) true = box17503_14_gram2390_right := by decide +kernel

private def box17503_14_gram2391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2390_left.bind (run row17503Orientation.signs 6 0xa980908132a8a285918484a0))).map Grid.toRows)
private def box17503_14_gram2391_run0 : Option (Grid 11) := box17503_14_gram2391_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2391_run0_eq : (box17503_14_gram2390_left.bind (run row17503Orientation.signs 6 0xa980908132a8a285918484a0)) = box17503_14_gram2391_run0 := by decide +kernel

private theorem box17503_14_gram2391_run : box17503_14_gram2390_left.bind (run row17503Orientation.signs 6 0xa980908132a8a285918484a0) = box17503_14_gram2391_run0 :=
  box17503_14_gram2391_run0_eq

private def box17503_14_gram2391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2391_run0 0 0 1 8 (116816701597386) false).map Grid.toRows)
private def box17503_14_gram2391_left : Option (Grid 11) := box17503_14_gram2391_leftRows.map Grid.ofRows
private theorem box17503_14_gram2391_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2391_run0 0 0 1 8 (116816701597386) false = box17503_14_gram2391_left := by decide +kernel

private def box17503_14_gram2391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2391_run0 0 0 1 8 (116816701597386) true).map Grid.toRows)
private def box17503_14_gram2391_right : Option (Grid 11) := box17503_14_gram2391_rightRows.map Grid.ofRows
private theorem box17503_14_gram2391_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2391_run0 0 0 1 8 (116816701597386) true = box17503_14_gram2391_right := by decide +kernel

private def box17503_14_gram2392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2391_left.bind (run row17503Orientation.signs 8 0x80949052958092a890a850a892a3a943a38193814381a081))).map Grid.toRows)
private def box17503_14_gram2392_run0 : Option (Grid 11) := box17503_14_gram2392_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2392_run0_eq : (box17503_14_gram2391_left.bind (run row17503Orientation.signs 8 0x80949052958092a890a850a892a3a943a38193814381a081)) = box17503_14_gram2392_run0 := by decide +kernel

private def box17503_14_gram2392_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2392_run0.bind (run row17503Orientation.signs 4 0x80949052958092a8))).map Grid.toRows)
private def box17503_14_gram2392_run8 : Option (Grid 11) := box17503_14_gram2392_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2392_run8_eq : (box17503_14_gram2392_run0.bind (run row17503Orientation.signs 4 0x80949052958092a8)) = box17503_14_gram2392_run8 := by decide +kernel

private theorem box17503_14_gram2392_run : box17503_14_gram2391_left.bind (run row17503Orientation.signs 12 0x80949052958092a890a850a892a3a943a38193814381a081) = box17503_14_gram2392_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x80949052958092a890a850a892a3a943a38193814381a081 box17503_14_gram2392_run0_eq (box17503_14_gram2392_run8_eq)

def box17503_14_gram2392 : Tree 11 := .close 12 0x80949052958092a890a850a892a3a943a38193814381a081
private theorem box17503_14_gram2392_checked : box17503_14_gram2392.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2391_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2392_run (by decide +kernel)

private def box17503_14_gram2393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2391_right.bind (run row17503Orientation.signs 8 0x80949052958092a850a892a3a943a981a381938143818031))).map Grid.toRows)
private def box17503_14_gram2393_run0 : Option (Grid 11) := box17503_14_gram2393_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2393_run0_eq : (box17503_14_gram2391_right.bind (run row17503Orientation.signs 8 0x80949052958092a850a892a3a943a981a381938143818031)) = box17503_14_gram2393_run0 := by decide +kernel

private def box17503_14_gram2393_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2393_run0.bind (run row17503Orientation.signs 4 0x80949052958092a8))).map Grid.toRows)
private def box17503_14_gram2393_run8 : Option (Grid 11) := box17503_14_gram2393_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2393_run8_eq : (box17503_14_gram2393_run0.bind (run row17503Orientation.signs 4 0x80949052958092a8)) = box17503_14_gram2393_run8 := by decide +kernel

private theorem box17503_14_gram2393_run : box17503_14_gram2391_right.bind (run row17503Orientation.signs 12 0x80949052958092a850a892a3a943a981a381938143818031) = box17503_14_gram2393_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x80949052958092a850a892a3a943a981a381938143818031 box17503_14_gram2393_run0_eq (box17503_14_gram2393_run8_eq)

def box17503_14_gram2393 : Tree 11 := .close 12 0x80949052958092a850a892a3a943a981a381938143818031
private theorem box17503_14_gram2393_checked : box17503_14_gram2393.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2391_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2393_run (by decide +kernel)

def box17503_14_gram2391 : Tree 11 := .split 6 0xa980908132a8a285918484a0 1 8 (116816701597386) box17503_14_gram2392 box17503_14_gram2393
private theorem box17503_14_gram2391_checked : box17503_14_gram2391.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2390_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2391_run box17503_14_gram2391_left_eq box17503_14_gram2391_right_eq box17503_14_gram2392_checked box17503_14_gram2393_checked

private def box17503_14_gram2394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2390_right.bind (run row17503Orientation.signs 8 0x409880949052958092a890a892a3a943a981938132a8a285918484a0a310431050a840a14381a08184a082a0))).map Grid.toRows)
private def box17503_14_gram2394_run0 : Option (Grid 11) := box17503_14_gram2394_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2394_run0_eq : (box17503_14_gram2390_right.bind (run row17503Orientation.signs 8 0x409880949052958092a890a892a3a943a981938132a8a285918484a0a310431050a840a14381a08184a082a0)) = box17503_14_gram2394_run0 := by decide +kernel

private def box17503_14_gram2394_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2394_run0.bind (run row17503Orientation.signs 8 0x409880949052958092a890a892a3a943a981938132a8a285918484a0))).map Grid.toRows)
private def box17503_14_gram2394_run8 : Option (Grid 11) := box17503_14_gram2394_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2394_run8_eq : (box17503_14_gram2394_run0.bind (run row17503Orientation.signs 8 0x409880949052958092a890a892a3a943a981938132a8a285918484a0)) = box17503_14_gram2394_run8 := by decide +kernel

private def box17503_14_gram2394_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2394_run8.bind (run row17503Orientation.signs 6 0x409880949052958092a890a8))).map Grid.toRows)
private def box17503_14_gram2394_run16 : Option (Grid 11) := box17503_14_gram2394_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2394_run16_eq : (box17503_14_gram2394_run8.bind (run row17503Orientation.signs 6 0x409880949052958092a890a8)) = box17503_14_gram2394_run16 := by decide +kernel

private theorem box17503_14_gram2394_run : box17503_14_gram2390_right.bind (run row17503Orientation.signs 22 0x409880949052958092a890a892a3a943a981938132a8a285918484a0a310431050a840a14381a08184a082a0) = box17503_14_gram2394_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x409880949052958092a890a892a3a943a981938132a8a285918484a0a310431050a840a14381a08184a082a0 box17503_14_gram2394_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x409880949052958092a890a892a3a943a981938132a8a285918484a0 box17503_14_gram2394_run8_eq (box17503_14_gram2394_run16_eq))

def box17503_14_gram2394 : Tree 11 := .close 22 0x409880949052958092a890a892a3a943a981938132a8a285918484a0a310431050a840a14381a08184a082a0
private theorem box17503_14_gram2394_checked : box17503_14_gram2394.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2390_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2394_run (by decide +kernel)

def box17503_14_gram2390 : Tree 11 := .split 16 0x82a0a28582a0a28582a0a2859084904184a082a0a3104310918484a140a1a081 8 10 (-40397740279893) box17503_14_gram2391 box17503_14_gram2394
private theorem box17503_14_gram2390_checked : box17503_14_gram2390.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2389_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2390_run box17503_14_gram2390_left_eq box17503_14_gram2390_right_eq box17503_14_gram2391_checked box17503_14_gram2394_checked

private def box17503_14_gram2395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2389_right.bind (run row17503Orientation.signs 7 0x82a0a28582a050a440a1a271a041))).map Grid.toRows)
private def box17503_14_gram2395_run0 : Option (Grid 11) := box17503_14_gram2395_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2395_run0_eq : (box17503_14_gram2389_right.bind (run row17503Orientation.signs 7 0x82a0a28582a050a440a1a271a041)) = box17503_14_gram2395_run0 := by decide +kernel

private theorem box17503_14_gram2395_run : box17503_14_gram2389_right.bind (run row17503Orientation.signs 7 0x82a0a28582a050a440a1a271a041) = box17503_14_gram2395_run0 :=
  box17503_14_gram2395_run0_eq

private def box17503_14_gram2395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2395_run0 0 0 8 10 (-40397740279893) false).map Grid.toRows)
private def box17503_14_gram2395_left : Option (Grid 11) := box17503_14_gram2395_leftRows.map Grid.ofRows
private theorem box17503_14_gram2395_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2395_run0 0 0 8 10 (-40397740279893) false = box17503_14_gram2395_left := by decide +kernel

private def box17503_14_gram2395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2395_run0 0 0 8 10 (-40397740279893) true).map Grid.toRows)
private def box17503_14_gram2395_right : Option (Grid 11) := box17503_14_gram2395_rightRows.map Grid.ofRows
private theorem box17503_14_gram2395_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2395_run0 0 0 8 10 (-40397740279893) true = box17503_14_gram2395_right := by decide +kernel

private def box17503_14_gram2396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2395_left.bind (run row17503Orientation.signs 3 0x87a3a371a285))).map Grid.toRows)
private def box17503_14_gram2396_run0 : Option (Grid 11) := box17503_14_gram2396_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2396_run0_eq : (box17503_14_gram2395_left.bind (run row17503Orientation.signs 3 0x87a3a371a285)) = box17503_14_gram2396_run0 := by decide +kernel

private theorem box17503_14_gram2396_run : box17503_14_gram2395_left.bind (run row17503Orientation.signs 3 0x87a3a371a285) = box17503_14_gram2396_run0 :=
  box17503_14_gram2396_run0_eq

private def box17503_14_gram2396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2396_run0 0 0 1 8 (116816701597386) false).map Grid.toRows)
private def box17503_14_gram2396_left : Option (Grid 11) := box17503_14_gram2396_leftRows.map Grid.ofRows
private theorem box17503_14_gram2396_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2396_run0 0 0 1 8 (116816701597386) false = box17503_14_gram2396_left := by decide +kernel

private def box17503_14_gram2396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2396_run0 0 0 1 8 (116816701597386) true).map Grid.toRows)
private def box17503_14_gram2396_right : Option (Grid 11) := box17503_14_gram2396_rightRows.map Grid.ofRows
private theorem box17503_14_gram2396_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2396_run0 0 0 1 8 (116816701597386) true = box17503_14_gram2396_right := by decide +kernel

private def box17503_14_gram2397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2396_left.bind (run row17503Orientation.signs 8 0xa3212130a32032a993a8a298a285928595a3a943a9819381438182a032a0431053a8918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_14_gram2397_run0 : Option (Grid 11) := box17503_14_gram2397_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2397_run0_eq : (box17503_14_gram2396_left.bind (run row17503Orientation.signs 8 0xa3212130a32032a993a8a298a285928595a3a943a9819381438182a032a0431053a8918484a140a1a381a0818031)) = box17503_14_gram2397_run0 := by decide +kernel

private def box17503_14_gram2397_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2397_run0.bind (run row17503Orientation.signs 8 0xa3212130a32032a993a8a298a285928595a3a943a9819381438182a032a0))).map Grid.toRows)
private def box17503_14_gram2397_run8 : Option (Grid 11) := box17503_14_gram2397_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2397_run8_eq : (box17503_14_gram2397_run0.bind (run row17503Orientation.signs 8 0xa3212130a32032a993a8a298a285928595a3a943a9819381438182a032a0)) = box17503_14_gram2397_run8 := by decide +kernel

private def box17503_14_gram2397_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2397_run8.bind (run row17503Orientation.signs 7 0xa3212130a32032a993a8a298a285))).map Grid.toRows)
private def box17503_14_gram2397_run16 : Option (Grid 11) := box17503_14_gram2397_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2397_run16_eq : (box17503_14_gram2397_run8.bind (run row17503Orientation.signs 7 0xa3212130a32032a993a8a298a285)) = box17503_14_gram2397_run16 := by decide +kernel

private theorem box17503_14_gram2397_run : box17503_14_gram2396_left.bind (run row17503Orientation.signs 23 0xa3212130a32032a993a8a298a285928595a3a943a9819381438182a032a0431053a8918484a140a1a381a0818031) = box17503_14_gram2397_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa3212130a32032a993a8a298a285928595a3a943a9819381438182a032a0431053a8918484a140a1a381a0818031 box17503_14_gram2397_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa3212130a32032a993a8a298a285928595a3a943a9819381438182a032a0 box17503_14_gram2397_run8_eq (box17503_14_gram2397_run16_eq))

def box17503_14_gram2397 : Tree 11 := .close 23 0xa3212130a32032a993a8a298a285928595a3a943a9819381438182a032a0431053a8918484a140a1a381a0818031
private theorem box17503_14_gram2397_checked : box17503_14_gram2397.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2396_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2397_run (by decide +kernel)

private def box17503_14_gram2398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2396_right.bind (run row17503Orientation.signs 8 0x43104098905292a8a28595a392a3a943a981938143814081a37182a053a850a89184718387a184a1a0818031))).map Grid.toRows)
private def box17503_14_gram2398_run0 : Option (Grid 11) := box17503_14_gram2398_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2398_run0_eq : (box17503_14_gram2396_right.bind (run row17503Orientation.signs 8 0x43104098905292a8a28595a392a3a943a981938143814081a37182a053a850a89184718387a184a1a0818031)) = box17503_14_gram2398_run0 := by decide +kernel

private def box17503_14_gram2398_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2398_run0.bind (run row17503Orientation.signs 8 0x43104098905292a8a28595a392a3a943a981938143814081a37182a0))).map Grid.toRows)
private def box17503_14_gram2398_run8 : Option (Grid 11) := box17503_14_gram2398_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2398_run8_eq : (box17503_14_gram2398_run0.bind (run row17503Orientation.signs 8 0x43104098905292a8a28595a392a3a943a981938143814081a37182a0)) = box17503_14_gram2398_run8 := by decide +kernel

private def box17503_14_gram2398_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2398_run8.bind (run row17503Orientation.signs 6 0x43104098905292a8a28595a3))).map Grid.toRows)
private def box17503_14_gram2398_run16 : Option (Grid 11) := box17503_14_gram2398_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2398_run16_eq : (box17503_14_gram2398_run8.bind (run row17503Orientation.signs 6 0x43104098905292a8a28595a3)) = box17503_14_gram2398_run16 := by decide +kernel

private theorem box17503_14_gram2398_run : box17503_14_gram2396_right.bind (run row17503Orientation.signs 22 0x43104098905292a8a28595a392a3a943a981938143814081a37182a053a850a89184718387a184a1a0818031) = box17503_14_gram2398_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x43104098905292a8a28595a392a3a943a981938143814081a37182a053a850a89184718387a184a1a0818031 box17503_14_gram2398_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x43104098905292a8a28595a392a3a943a981938143814081a37182a0 box17503_14_gram2398_run8_eq (box17503_14_gram2398_run16_eq))

def box17503_14_gram2398 : Tree 11 := .close 22 0x43104098905292a8a28595a392a3a943a981938143814081a37182a053a850a89184718387a184a1a0818031
private theorem box17503_14_gram2398_checked : box17503_14_gram2398.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2396_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2398_run (by decide +kernel)

def box17503_14_gram2396 : Tree 11 := .split 3 0x87a3a371a285 1 8 (116816701597386) box17503_14_gram2397 box17503_14_gram2398
private theorem box17503_14_gram2396_checked : box17503_14_gram2396.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2395_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2396_run box17503_14_gram2396_left_eq box17503_14_gram2396_right_eq box17503_14_gram2397_checked box17503_14_gram2398_checked

private def box17503_14_gram2399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2395_right.bind (run row17503Orientation.signs 8 0xa98053a8a2859084904182a0a3104310918484a140a1a081))).map Grid.toRows)
private def box17503_14_gram2399_run0 : Option (Grid 11) := box17503_14_gram2399_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2399_run0_eq : (box17503_14_gram2395_right.bind (run row17503Orientation.signs 8 0xa98053a8a2859084904182a0a3104310918484a140a1a081)) = box17503_14_gram2399_run0 := by decide +kernel

private def box17503_14_gram2399_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2399_run0.bind (run row17503Orientation.signs 4 0xa98053a8a2859084))).map Grid.toRows)
private def box17503_14_gram2399_run8 : Option (Grid 11) := box17503_14_gram2399_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2399_run8_eq : (box17503_14_gram2399_run0.bind (run row17503Orientation.signs 4 0xa98053a8a2859084)) = box17503_14_gram2399_run8 := by decide +kernel

private theorem box17503_14_gram2399_run : box17503_14_gram2395_right.bind (run row17503Orientation.signs 12 0xa98053a8a2859084904182a0a3104310918484a140a1a081) = box17503_14_gram2399_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa98053a8a2859084904182a0a3104310918484a140a1a081 box17503_14_gram2399_run0_eq (box17503_14_gram2399_run8_eq)

private def box17503_14_gram2399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2399_run8 0 0 1 8 (116816701597386) false).map Grid.toRows)
private def box17503_14_gram2399_left : Option (Grid 11) := box17503_14_gram2399_leftRows.map Grid.ofRows
private theorem box17503_14_gram2399_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2399_run8 0 0 1 8 (116816701597386) false = box17503_14_gram2399_left := by decide +kernel

private def box17503_14_gram2399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2399_run8 0 0 1 8 (116816701597386) true).map Grid.toRows)
private def box17503_14_gram2399_right : Option (Grid 11) := box17503_14_gram2399_rightRows.map Grid.ofRows
private theorem box17503_14_gram2399_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2399_run8 0 0 1 8 (116816701597386) true = box17503_14_gram2399_right := by decide +kernel

private def box17503_14_gram2400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2399_left.bind (run row17503Orientation.signs 8 0x9052958092a890a850a8928595a3a943a38193814381a0818031))).map Grid.toRows)
private def box17503_14_gram2400_run0 : Option (Grid 11) := box17503_14_gram2400_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2400_run0_eq : (box17503_14_gram2399_left.bind (run row17503Orientation.signs 8 0x9052958092a890a850a8928595a3a943a38193814381a0818031)) = box17503_14_gram2400_run0 := by decide +kernel

private def box17503_14_gram2400_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2400_run0.bind (run row17503Orientation.signs 5 0x9052958092a890a850a8))).map Grid.toRows)
private def box17503_14_gram2400_run8 : Option (Grid 11) := box17503_14_gram2400_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2400_run8_eq : (box17503_14_gram2400_run0.bind (run row17503Orientation.signs 5 0x9052958092a890a850a8)) = box17503_14_gram2400_run8 := by decide +kernel

private theorem box17503_14_gram2400_run : box17503_14_gram2399_left.bind (run row17503Orientation.signs 13 0x9052958092a890a850a8928595a3a943a38193814381a0818031) = box17503_14_gram2400_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x9052958092a890a850a8928595a3a943a38193814381a0818031 box17503_14_gram2400_run0_eq (box17503_14_gram2400_run8_eq)

def box17503_14_gram2400 : Tree 11 := .close 13 0x9052958092a890a850a8928595a3a943a38193814381a0818031
private theorem box17503_14_gram2400_checked : box17503_14_gram2400.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2399_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2400_run (by decide +kernel)

private def box17503_14_gram2401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2399_right.bind (run row17503Orientation.signs 8 0x8094905292a850a8928595a3a94384a1a981a381938143818031))).map Grid.toRows)
private def box17503_14_gram2401_run0 : Option (Grid 11) := box17503_14_gram2401_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2401_run0_eq : (box17503_14_gram2399_right.bind (run row17503Orientation.signs 8 0x8094905292a850a8928595a3a94384a1a981a381938143818031)) = box17503_14_gram2401_run0 := by decide +kernel

private def box17503_14_gram2401_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2401_run0.bind (run row17503Orientation.signs 5 0x8094905292a850a89285))).map Grid.toRows)
private def box17503_14_gram2401_run8 : Option (Grid 11) := box17503_14_gram2401_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2401_run8_eq : (box17503_14_gram2401_run0.bind (run row17503Orientation.signs 5 0x8094905292a850a89285)) = box17503_14_gram2401_run8 := by decide +kernel

private theorem box17503_14_gram2401_run : box17503_14_gram2399_right.bind (run row17503Orientation.signs 13 0x8094905292a850a8928595a3a94384a1a981a381938143818031) = box17503_14_gram2401_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x8094905292a850a8928595a3a94384a1a981a381938143818031 box17503_14_gram2401_run0_eq (box17503_14_gram2401_run8_eq)

def box17503_14_gram2401 : Tree 11 := .close 13 0x8094905292a850a8928595a3a94384a1a981a381938143818031
private theorem box17503_14_gram2401_checked : box17503_14_gram2401.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2399_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2401_run (by decide +kernel)

def box17503_14_gram2399 : Tree 11 := .split 12 0xa98053a8a2859084904182a0a3104310918484a140a1a081 1 8 (116816701597386) box17503_14_gram2400 box17503_14_gram2401
private theorem box17503_14_gram2399_checked : box17503_14_gram2399.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2395_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2399_run box17503_14_gram2399_left_eq box17503_14_gram2399_right_eq box17503_14_gram2400_checked box17503_14_gram2401_checked

def box17503_14_gram2395 : Tree 11 := .split 7 0x82a0a28582a050a440a1a271a041 8 10 (-40397740279893) box17503_14_gram2396 box17503_14_gram2399
private theorem box17503_14_gram2395_checked : box17503_14_gram2395.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2389_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2395_run box17503_14_gram2395_left_eq box17503_14_gram2395_right_eq box17503_14_gram2396_checked box17503_14_gram2399_checked

def box17503_14_gram2389 : Tree 11 := .split 2 0xa0818031 1 10 (188337404563329) box17503_14_gram2390 box17503_14_gram2395
private theorem box17503_14_gram2389_checked : box17503_14_gram2389.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2388_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2389_run box17503_14_gram2389_left_eq box17503_14_gram2389_right_eq box17503_14_gram2390_checked box17503_14_gram2395_checked

private theorem box17503_14_gram2402_run : box17503_14_gram2388_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram2388_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram2388_right

private def box17503_14_gram2402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2388_right 0 0 8 10 (-40397740279893) false).map Grid.toRows)
private def box17503_14_gram2402_left : Option (Grid 11) := box17503_14_gram2402_leftRows.map Grid.ofRows
private theorem box17503_14_gram2402_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2388_right 0 0 8 10 (-40397740279893) false = box17503_14_gram2402_left := by decide +kernel

private def box17503_14_gram2402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2388_right 0 0 8 10 (-40397740279893) true).map Grid.toRows)
private def box17503_14_gram2402_right : Option (Grid 11) := box17503_14_gram2402_rightRows.map Grid.ofRows
private theorem box17503_14_gram2402_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2388_right 0 0 8 10 (-40397740279893) true = box17503_14_gram2402_right := by decide +kernel

private def box17503_14_gram2403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2402_left.bind (run row17503Orientation.signs 5 0x54a151a451a8718387a1))).map Grid.toRows)
private def box17503_14_gram2403_run0 : Option (Grid 11) := box17503_14_gram2403_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2403_run0_eq : (box17503_14_gram2402_left.bind (run row17503Orientation.signs 5 0x54a151a451a8718387a1)) = box17503_14_gram2403_run0 := by decide +kernel

private theorem box17503_14_gram2403_run : box17503_14_gram2402_left.bind (run row17503Orientation.signs 5 0x54a151a451a8718387a1) = box17503_14_gram2403_run0 :=
  box17503_14_gram2403_run0_eq

private def box17503_14_gram2403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2403_run0 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram2403_left : Option (Grid 11) := box17503_14_gram2403_leftRows.map Grid.ofRows
private theorem box17503_14_gram2403_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2403_run0 0 0 1 8 (140773561118213) false = box17503_14_gram2403_left := by decide +kernel

private def box17503_14_gram2403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2403_run0 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram2403_right : Option (Grid 11) := box17503_14_gram2403_rightRows.map Grid.ofRows
private theorem box17503_14_gram2403_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2403_run0 0 0 1 8 (140773561118213) true = box17503_14_gram2403_right := by decide +kernel

private def box17503_14_gram2404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2403_left.bind (run row17503Orientation.signs 8 0x91a4a981938191a4a98191a4a98191a4a98191a487a3a183a38143818031))).map Grid.toRows)
private def box17503_14_gram2404_run0 : Option (Grid 11) := box17503_14_gram2404_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2404_run0_eq : (box17503_14_gram2403_left.bind (run row17503Orientation.signs 8 0x91a4a981938191a4a98191a4a98191a4a98191a487a3a183a38143818031)) = box17503_14_gram2404_run0 := by decide +kernel

private def box17503_14_gram2404_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2404_run0.bind (run row17503Orientation.signs 7 0x91a4a981938191a4a98191a4a981))).map Grid.toRows)
private def box17503_14_gram2404_run8 : Option (Grid 11) := box17503_14_gram2404_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2404_run8_eq : (box17503_14_gram2404_run0.bind (run row17503Orientation.signs 7 0x91a4a981938191a4a98191a4a981)) = box17503_14_gram2404_run8 := by decide +kernel

private theorem box17503_14_gram2404_run : box17503_14_gram2403_left.bind (run row17503Orientation.signs 15 0x91a4a981938191a4a98191a4a98191a4a98191a487a3a183a38143818031) = box17503_14_gram2404_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x91a4a981938191a4a98191a4a98191a4a98191a487a3a183a38143818031 box17503_14_gram2404_run0_eq (box17503_14_gram2404_run8_eq)

private def box17503_14_gram2404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2404_run8 0 0 1 10 (187694856905464) false).map Grid.toRows)
private def box17503_14_gram2404_left : Option (Grid 11) := box17503_14_gram2404_leftRows.map Grid.ofRows
private theorem box17503_14_gram2404_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2404_run8 0 0 1 10 (187694856905464) false = box17503_14_gram2404_left := by decide +kernel

private def box17503_14_gram2404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2404_run8 0 0 1 10 (187694856905464) true).map Grid.toRows)
private def box17503_14_gram2404_right : Option (Grid 11) := box17503_14_gram2404_rightRows.map Grid.ofRows
private theorem box17503_14_gram2404_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2404_run8 0 0 1 10 (187694856905464) true = box17503_14_gram2404_right := by decide +kernel

private def box17503_14_gram2405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2404_left.bind (run row17503Orientation.signs 8 0x43104098905292a8a285928595a382a0a285a94382a093a8a943938143814081a251215053a851a850a8918484a1a381a0819031))).map Grid.toRows)
private def box17503_14_gram2405_run0 : Option (Grid 11) := box17503_14_gram2405_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2405_run0_eq : (box17503_14_gram2404_left.bind (run row17503Orientation.signs 8 0x43104098905292a8a285928595a382a0a285a94382a093a8a943938143814081a251215053a851a850a8918484a1a381a0819031)) = box17503_14_gram2405_run0 := by decide +kernel

private def box17503_14_gram2405_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2405_run0.bind (run row17503Orientation.signs 8 0x43104098905292a8a285928595a382a0a285a94382a093a8a943938143814081a2512150))).map Grid.toRows)
private def box17503_14_gram2405_run8 : Option (Grid 11) := box17503_14_gram2405_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2405_run8_eq : (box17503_14_gram2405_run0.bind (run row17503Orientation.signs 8 0x43104098905292a8a285928595a382a0a285a94382a093a8a943938143814081a2512150)) = box17503_14_gram2405_run8 := by decide +kernel

private def box17503_14_gram2405_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2405_run8.bind (run row17503Orientation.signs 8 0x43104098905292a8a285928595a382a0a285a943))).map Grid.toRows)
private def box17503_14_gram2405_run16 : Option (Grid 11) := box17503_14_gram2405_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2405_run16_eq : (box17503_14_gram2405_run8.bind (run row17503Orientation.signs 8 0x43104098905292a8a285928595a382a0a285a943)) = box17503_14_gram2405_run16 := by decide +kernel

private def box17503_14_gram2405_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2405_run16.bind (run row17503Orientation.signs 2 0x43104098))).map Grid.toRows)
private def box17503_14_gram2405_run24 : Option (Grid 11) := box17503_14_gram2405_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2405_run24_eq : (box17503_14_gram2405_run16.bind (run row17503Orientation.signs 2 0x43104098)) = box17503_14_gram2405_run24 := by decide +kernel

private theorem box17503_14_gram2405_run : box17503_14_gram2404_left.bind (run row17503Orientation.signs 26 0x43104098905292a8a285928595a382a0a285a94382a093a8a943938143814081a251215053a851a850a8918484a1a381a0819031) = box17503_14_gram2405_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x43104098905292a8a285928595a382a0a285a94382a093a8a943938143814081a251215053a851a850a8918484a1a381a0819031 box17503_14_gram2405_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x43104098905292a8a285928595a382a0a285a94382a093a8a943938143814081a2512150 box17503_14_gram2405_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x43104098905292a8a285928595a382a0a285a943 box17503_14_gram2405_run16_eq (box17503_14_gram2405_run24_eq)))

def box17503_14_gram2405 : Tree 11 := .close 26 0x43104098905292a8a285928595a382a0a285a94382a093a8a943938143814081a251215053a851a850a8918484a1a381a0819031
private theorem box17503_14_gram2405_checked : box17503_14_gram2405.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2404_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2405_run (by decide +kernel)

private def box17503_14_gram2406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2404_right.bind (run row17503Orientation.signs 8 0x932132402130432032a993a84296a285928591a4a943954354a14381a371425182a0648093a853a891a851a886a751a47183a94387a184a140a1a981a3819381a081a271a031))).map Grid.toRows)
private def box17503_14_gram2406_run0 : Option (Grid 11) := box17503_14_gram2406_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2406_run0_eq : (box17503_14_gram2404_right.bind (run row17503Orientation.signs 8 0x932132402130432032a993a84296a285928591a4a943954354a14381a371425182a0648093a853a891a851a886a751a47183a94387a184a140a1a981a3819381a081a271a031)) = box17503_14_gram2406_run0 := by decide +kernel

private def box17503_14_gram2406_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2406_run0.bind (run row17503Orientation.signs 8 0x932132402130432032a993a84296a285928591a4a943954354a14381a371425182a0648093a853a891a851a886a751a47183a94387a1))).map Grid.toRows)
private def box17503_14_gram2406_run8 : Option (Grid 11) := box17503_14_gram2406_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2406_run8_eq : (box17503_14_gram2406_run0.bind (run row17503Orientation.signs 8 0x932132402130432032a993a84296a285928591a4a943954354a14381a371425182a0648093a853a891a851a886a751a47183a94387a1)) = box17503_14_gram2406_run8 := by decide +kernel

private def box17503_14_gram2406_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2406_run8.bind (run row17503Orientation.signs 8 0x932132402130432032a993a84296a285928591a4a943954354a14381a371425182a0648093a8))).map Grid.toRows)
private def box17503_14_gram2406_run16 : Option (Grid 11) := box17503_14_gram2406_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2406_run16_eq : (box17503_14_gram2406_run8.bind (run row17503Orientation.signs 8 0x932132402130432032a993a84296a285928591a4a943954354a14381a371425182a0648093a8)) = box17503_14_gram2406_run16 := by decide +kernel

private def box17503_14_gram2406_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2406_run16.bind (run row17503Orientation.signs 8 0x932132402130432032a993a84296a285928591a4a943))).map Grid.toRows)
private def box17503_14_gram2406_run24 : Option (Grid 11) := box17503_14_gram2406_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2406_run24_eq : (box17503_14_gram2406_run16.bind (run row17503Orientation.signs 8 0x932132402130432032a993a84296a285928591a4a943)) = box17503_14_gram2406_run24 := by decide +kernel

private def box17503_14_gram2406_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2406_run24.bind (run row17503Orientation.signs 3 0x932132402130))).map Grid.toRows)
private def box17503_14_gram2406_run32 : Option (Grid 11) := box17503_14_gram2406_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2406_run32_eq : (box17503_14_gram2406_run24.bind (run row17503Orientation.signs 3 0x932132402130)) = box17503_14_gram2406_run32 := by decide +kernel

private theorem box17503_14_gram2406_run : box17503_14_gram2404_right.bind (run row17503Orientation.signs 35 0x932132402130432032a993a84296a285928591a4a943954354a14381a371425182a0648093a853a891a851a886a751a47183a94387a184a140a1a981a3819381a081a271a031) = box17503_14_gram2406_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x932132402130432032a993a84296a285928591a4a943954354a14381a371425182a0648093a853a891a851a886a751a47183a94387a184a140a1a981a3819381a081a271a031 box17503_14_gram2406_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x932132402130432032a993a84296a285928591a4a943954354a14381a371425182a0648093a853a891a851a886a751a47183a94387a1 box17503_14_gram2406_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x932132402130432032a993a84296a285928591a4a943954354a14381a371425182a0648093a8 box17503_14_gram2406_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x932132402130432032a993a84296a285928591a4a943 box17503_14_gram2406_run24_eq (box17503_14_gram2406_run32_eq))))

def box17503_14_gram2406 : Tree 11 := .close 35 0x932132402130432032a993a84296a285928591a4a943954354a14381a371425182a0648093a853a891a851a886a751a47183a94387a184a140a1a981a3819381a081a271a031
private theorem box17503_14_gram2406_checked : box17503_14_gram2406.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2404_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2406_run (by decide +kernel)

def box17503_14_gram2404 : Tree 11 := .split 15 0x91a4a981938191a4a98191a4a98191a4a98191a487a3a183a38143818031 1 10 (187694856905464) box17503_14_gram2405 box17503_14_gram2406
private theorem box17503_14_gram2404_checked : box17503_14_gram2404.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2403_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2404_run box17503_14_gram2404_left_eq box17503_14_gram2404_right_eq box17503_14_gram2405_checked box17503_14_gram2406_checked

private def box17503_14_gram2407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2403_right.bind (run row17503Orientation.signs 8 0x51a495a354a37183a943438193a8a94384a193814381a371a9419031503184a053a891a851a891a451a487a3a1837183a08387a1a38193818031))).map Grid.toRows)
private def box17503_14_gram2407_run0 : Option (Grid 11) := box17503_14_gram2407_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2407_run0_eq : (box17503_14_gram2403_right.bind (run row17503Orientation.signs 8 0x51a495a354a37183a943438193a8a94384a193814381a371a9419031503184a053a891a851a891a451a487a3a1837183a08387a1a38193818031)) = box17503_14_gram2407_run0 := by decide +kernel

private def box17503_14_gram2407_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2407_run0.bind (run row17503Orientation.signs 8 0x51a495a354a37183a943438193a8a94384a193814381a371a9419031503184a053a891a851a891a451a4))).map Grid.toRows)
private def box17503_14_gram2407_run8 : Option (Grid 11) := box17503_14_gram2407_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2407_run8_eq : (box17503_14_gram2407_run0.bind (run row17503Orientation.signs 8 0x51a495a354a37183a943438193a8a94384a193814381a371a9419031503184a053a891a851a891a451a4)) = box17503_14_gram2407_run8 := by decide +kernel

private def box17503_14_gram2407_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2407_run8.bind (run row17503Orientation.signs 8 0x51a495a354a37183a943438193a8a94384a193814381a371a941))).map Grid.toRows)
private def box17503_14_gram2407_run16 : Option (Grid 11) := box17503_14_gram2407_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2407_run16_eq : (box17503_14_gram2407_run8.bind (run row17503Orientation.signs 8 0x51a495a354a37183a943438193a8a94384a193814381a371a941)) = box17503_14_gram2407_run16 := by decide +kernel

private def box17503_14_gram2407_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2407_run16.bind (run row17503Orientation.signs 5 0x51a495a354a37183a943))).map Grid.toRows)
private def box17503_14_gram2407_run24 : Option (Grid 11) := box17503_14_gram2407_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2407_run24_eq : (box17503_14_gram2407_run16.bind (run row17503Orientation.signs 5 0x51a495a354a37183a943)) = box17503_14_gram2407_run24 := by decide +kernel

private theorem box17503_14_gram2407_run : box17503_14_gram2403_right.bind (run row17503Orientation.signs 29 0x51a495a354a37183a943438193a8a94384a193814381a371a9419031503184a053a891a851a891a451a487a3a1837183a08387a1a38193818031) = box17503_14_gram2407_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x51a495a354a37183a943438193a8a94384a193814381a371a9419031503184a053a891a851a891a451a487a3a1837183a08387a1a38193818031 box17503_14_gram2407_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x51a495a354a37183a943438193a8a94384a193814381a371a9419031503184a053a891a851a891a451a4 box17503_14_gram2407_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x51a495a354a37183a943438193a8a94384a193814381a371a941 box17503_14_gram2407_run16_eq (box17503_14_gram2407_run24_eq)))

private def box17503_14_gram2407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2407_run24 0 0 1 10 (185525609485218) false).map Grid.toRows)
private def box17503_14_gram2407_left : Option (Grid 11) := box17503_14_gram2407_leftRows.map Grid.ofRows
private theorem box17503_14_gram2407_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2407_run24 0 0 1 10 (185525609485218) false = box17503_14_gram2407_left := by decide +kernel

private def box17503_14_gram2407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2407_run24 0 0 1 10 (185525609485218) true).map Grid.toRows)
private def box17503_14_gram2407_right : Option (Grid 11) := box17503_14_gram2407_rightRows.map Grid.ofRows
private theorem box17503_14_gram2407_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2407_run24 0 0 1 10 (185525609485218) true = box17503_14_gram2407_right := by decide +kernel

private def box17503_14_gram2408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2407_left.bind (run row17503Orientation.signs 8 0x40988094905240818490952050989285905282a095a890a8a2859285a9434381408182a095a893a850a884a1a081a371a251))).map Grid.toRows)
private def box17503_14_gram2408_run0 : Option (Grid 11) := box17503_14_gram2408_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2408_run0_eq : (box17503_14_gram2407_left.bind (run row17503Orientation.signs 8 0x40988094905240818490952050989285905282a095a890a8a2859285a9434381408182a095a893a850a884a1a081a371a251)) = box17503_14_gram2408_run0 := by decide +kernel

private def box17503_14_gram2408_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2408_run0.bind (run row17503Orientation.signs 8 0x40988094905240818490952050989285905282a095a890a8a2859285a94343814081))).map Grid.toRows)
private def box17503_14_gram2408_run8 : Option (Grid 11) := box17503_14_gram2408_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2408_run8_eq : (box17503_14_gram2408_run0.bind (run row17503Orientation.signs 8 0x40988094905240818490952050989285905282a095a890a8a2859285a94343814081)) = box17503_14_gram2408_run8 := by decide +kernel

private def box17503_14_gram2408_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2408_run8.bind (run row17503Orientation.signs 8 0x409880949052408184909520509892859052))).map Grid.toRows)
private def box17503_14_gram2408_run16 : Option (Grid 11) := box17503_14_gram2408_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2408_run16_eq : (box17503_14_gram2408_run8.bind (run row17503Orientation.signs 8 0x409880949052408184909520509892859052)) = box17503_14_gram2408_run16 := by decide +kernel

private def box17503_14_gram2408_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2408_run16.bind (run row17503Orientation.signs 1 0x4098))).map Grid.toRows)
private def box17503_14_gram2408_run24 : Option (Grid 11) := box17503_14_gram2408_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2408_run24_eq : (box17503_14_gram2408_run16.bind (run row17503Orientation.signs 1 0x4098)) = box17503_14_gram2408_run24 := by decide +kernel

private theorem box17503_14_gram2408_run : box17503_14_gram2407_left.bind (run row17503Orientation.signs 25 0x40988094905240818490952050989285905282a095a890a8a2859285a9434381408182a095a893a850a884a1a081a371a251) = box17503_14_gram2408_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x40988094905240818490952050989285905282a095a890a8a2859285a9434381408182a095a893a850a884a1a081a371a251 box17503_14_gram2408_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x40988094905240818490952050989285905282a095a890a8a2859285a94343814081 box17503_14_gram2408_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x409880949052408184909520509892859052 box17503_14_gram2408_run16_eq (box17503_14_gram2408_run24_eq)))

def box17503_14_gram2408 : Tree 11 := .close 25 0x40988094905240818490952050989285905282a095a890a8a2859285a9434381408182a095a893a850a884a1a081a371a251
private theorem box17503_14_gram2408_checked : box17503_14_gram2408.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2407_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2408_run (by decide +kernel)

private def box17503_14_gram2409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2407_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29821988295a285928591a495a3a943438182a093a853a891a884a1a081a371a271a031))).map Grid.toRows)
private def box17503_14_gram2409_run0 : Option (Grid 11) := box17503_14_gram2409_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2409_run0_eq : (box17503_14_gram2407_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29821988295a285928591a495a3a943438182a093a853a891a884a1a081a371a271a031)) = box17503_14_gram2409_run0 := by decide +kernel

private def box17503_14_gram2409_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2409_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29821988295a285928591a495a3a943438182a0))).map Grid.toRows)
private def box17503_14_gram2409_run8 : Option (Grid 11) := box17503_14_gram2409_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2409_run8_eq : (box17503_14_gram2409_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29821988295a285928591a495a3a943438182a0)) = box17503_14_gram2409_run8 := by decide +kernel

private def box17503_14_gram2409_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2409_run8.bind (run row17503Orientation.signs 6 0x321032a921a993a8a2982198))).map Grid.toRows)
private def box17503_14_gram2409_run16 : Option (Grid 11) := box17503_14_gram2409_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2409_run16_eq : (box17503_14_gram2409_run8.bind (run row17503Orientation.signs 6 0x321032a921a993a8a2982198)) = box17503_14_gram2409_run16 := by decide +kernel

private theorem box17503_14_gram2409_run : box17503_14_gram2407_right.bind (run row17503Orientation.signs 22 0x321032a921a993a8a29821988295a285928591a495a3a943438182a093a853a891a884a1a081a371a271a031) = box17503_14_gram2409_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x321032a921a993a8a29821988295a285928591a495a3a943438182a093a853a891a884a1a081a371a271a031 box17503_14_gram2409_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a921a993a8a29821988295a285928591a495a3a943438182a0 box17503_14_gram2409_run8_eq (box17503_14_gram2409_run16_eq))

def box17503_14_gram2409 : Tree 11 := .close 22 0x321032a921a993a8a29821988295a285928591a495a3a943438182a093a853a891a884a1a081a371a271a031
private theorem box17503_14_gram2409_checked : box17503_14_gram2409.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2407_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2409_run (by decide +kernel)

def box17503_14_gram2407 : Tree 11 := .split 29 0x51a495a354a37183a943438193a8a94384a193814381a371a9419031503184a053a891a851a891a451a487a3a1837183a08387a1a38193818031 1 10 (185525609485218) box17503_14_gram2408 box17503_14_gram2409
private theorem box17503_14_gram2407_checked : box17503_14_gram2407.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2403_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2407_run box17503_14_gram2407_left_eq box17503_14_gram2407_right_eq box17503_14_gram2408_checked box17503_14_gram2409_checked

def box17503_14_gram2403 : Tree 11 := .split 5 0x54a151a451a8718387a1 1 8 (140773561118213) box17503_14_gram2404 box17503_14_gram2407
private theorem box17503_14_gram2403_checked : box17503_14_gram2403.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2402_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2403_run box17503_14_gram2403_left_eq box17503_14_gram2403_right_eq box17503_14_gram2404_checked box17503_14_gram2407_checked

private def box17503_14_gram2410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2402_right.bind (run row17503Orientation.signs 5 0x51a454a151a495a851a8))).map Grid.toRows)
private def box17503_14_gram2410_run0 : Option (Grid 11) := box17503_14_gram2410_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2410_run0_eq : (box17503_14_gram2402_right.bind (run row17503Orientation.signs 5 0x51a454a151a495a851a8)) = box17503_14_gram2410_run0 := by decide +kernel

private theorem box17503_14_gram2410_run : box17503_14_gram2402_right.bind (run row17503Orientation.signs 5 0x51a454a151a495a851a8) = box17503_14_gram2410_run0 :=
  box17503_14_gram2410_run0_eq

private def box17503_14_gram2410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2410_run0 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram2410_left : Option (Grid 11) := box17503_14_gram2410_leftRows.map Grid.ofRows
private theorem box17503_14_gram2410_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2410_run0 0 0 1 8 (140773561118213) false = box17503_14_gram2410_left := by decide +kernel

private def box17503_14_gram2410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2410_run0 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram2410_right : Option (Grid 11) := box17503_14_gram2410_rightRows.map Grid.ofRows
private theorem box17503_14_gram2410_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2410_run0 0 0 1 8 (140773561118213) true = box17503_14_gram2410_right := by decide +kernel

private def box17503_14_gram2411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2410_left.bind (run row17503Orientation.signs 6 0x51a887a3a183a083a3818031))).map Grid.toRows)
private def box17503_14_gram2411_run0 : Option (Grid 11) := box17503_14_gram2411_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2411_run0_eq : (box17503_14_gram2410_left.bind (run row17503Orientation.signs 6 0x51a887a3a183a083a3818031)) = box17503_14_gram2411_run0 := by decide +kernel

private theorem box17503_14_gram2411_run : box17503_14_gram2410_left.bind (run row17503Orientation.signs 6 0x51a887a3a183a083a3818031) = box17503_14_gram2411_run0 :=
  box17503_14_gram2411_run0_eq

private def box17503_14_gram2411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2411_run0 0 0 1 10 (187593050757971) false).map Grid.toRows)
private def box17503_14_gram2411_left : Option (Grid 11) := box17503_14_gram2411_leftRows.map Grid.ofRows
private theorem box17503_14_gram2411_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2411_run0 0 0 1 10 (187593050757971) false = box17503_14_gram2411_left := by decide +kernel

private def box17503_14_gram2411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2411_run0 0 0 1 10 (187593050757971) true).map Grid.toRows)
private def box17503_14_gram2411_right : Option (Grid 11) := box17503_14_gram2411_rightRows.map Grid.ofRows
private theorem box17503_14_gram2411_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2411_run0 0 0 1 10 (187593050757971) true = box17503_14_gram2411_right := by decide +kernel

private def box17503_14_gram2412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2411_left.bind (run row17503Orientation.signs 8 0x43104098905292a8a285928582a0a285a943954354a1a98193814381903182a0a25053a851a850a8918484a150a140a1a3819381a081))).map Grid.toRows)
private def box17503_14_gram2412_run0 : Option (Grid 11) := box17503_14_gram2412_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2412_run0_eq : (box17503_14_gram2411_left.bind (run row17503Orientation.signs 8 0x43104098905292a8a285928582a0a285a943954354a1a98193814381903182a0a25053a851a850a8918484a150a140a1a3819381a081)) = box17503_14_gram2412_run0 := by decide +kernel

private def box17503_14_gram2412_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2412_run0.bind (run row17503Orientation.signs 8 0x43104098905292a8a285928582a0a285a943954354a1a98193814381903182a0a25053a851a8))).map Grid.toRows)
private def box17503_14_gram2412_run8 : Option (Grid 11) := box17503_14_gram2412_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2412_run8_eq : (box17503_14_gram2412_run0.bind (run row17503Orientation.signs 8 0x43104098905292a8a285928582a0a285a943954354a1a98193814381903182a0a25053a851a8)) = box17503_14_gram2412_run8 := by decide +kernel

private def box17503_14_gram2412_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2412_run8.bind (run row17503Orientation.signs 8 0x43104098905292a8a285928582a0a285a943954354a1))).map Grid.toRows)
private def box17503_14_gram2412_run16 : Option (Grid 11) := box17503_14_gram2412_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2412_run16_eq : (box17503_14_gram2412_run8.bind (run row17503Orientation.signs 8 0x43104098905292a8a285928582a0a285a943954354a1)) = box17503_14_gram2412_run16 := by decide +kernel

private def box17503_14_gram2412_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2412_run16.bind (run row17503Orientation.signs 3 0x431040989052))).map Grid.toRows)
private def box17503_14_gram2412_run24 : Option (Grid 11) := box17503_14_gram2412_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2412_run24_eq : (box17503_14_gram2412_run16.bind (run row17503Orientation.signs 3 0x431040989052)) = box17503_14_gram2412_run24 := by decide +kernel

private theorem box17503_14_gram2412_run : box17503_14_gram2411_left.bind (run row17503Orientation.signs 27 0x43104098905292a8a285928582a0a285a943954354a1a98193814381903182a0a25053a851a850a8918484a150a140a1a3819381a081) = box17503_14_gram2412_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x43104098905292a8a285928582a0a285a943954354a1a98193814381903182a0a25053a851a850a8918484a150a140a1a3819381a081 box17503_14_gram2412_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x43104098905292a8a285928582a0a285a943954354a1a98193814381903182a0a25053a851a8 box17503_14_gram2412_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x43104098905292a8a285928582a0a285a943954354a1 box17503_14_gram2412_run16_eq (box17503_14_gram2412_run24_eq)))

def box17503_14_gram2412 : Tree 11 := .close 27 0x43104098905292a8a285928582a0a285a943954354a1a98193814381903182a0a25053a851a850a8918484a150a140a1a3819381a081
private theorem box17503_14_gram2412_checked : box17503_14_gram2412.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2411_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2412_run (by decide +kernel)

private def box17503_14_gram2413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2411_right.bind (run row17503Orientation.signs 8 0x1053509295829052923182a032a09180213032a995a893a890a882a5a28591a495a3a2939083a94390529271725182a032a0217093a870a8a28591a495a37083a943a981978193814381a371725182a0215075a853a850a851a450a49184718387a184a154a140a1a271a041))).map Grid.toRows)
private def box17503_14_gram2413_run0 : Option (Grid 11) := box17503_14_gram2413_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2413_run0_eq : (box17503_14_gram2411_right.bind (run row17503Orientation.signs 8 0x1053509295829052923182a032a09180213032a995a893a890a882a5a28591a495a3a2939083a94390529271725182a032a0217093a870a8a28591a495a37083a943a981978193814381a371725182a0215075a853a850a851a450a49184718387a184a154a140a1a271a041)) = box17503_14_gram2413_run0 := by decide +kernel

private def box17503_14_gram2413_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2413_run0.bind (run row17503Orientation.signs 8 0x1053509295829052923182a032a09180213032a995a893a890a882a5a28591a495a3a2939083a94390529271725182a032a0217093a870a8a28591a495a37083a943a981978193814381a371725182a0215075a853a850a851a450a4))).map Grid.toRows)
private def box17503_14_gram2413_run8 : Option (Grid 11) := box17503_14_gram2413_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2413_run8_eq : (box17503_14_gram2413_run0.bind (run row17503Orientation.signs 8 0x1053509295829052923182a032a09180213032a995a893a890a882a5a28591a495a3a2939083a94390529271725182a032a0217093a870a8a28591a495a37083a943a981978193814381a371725182a0215075a853a850a851a450a4)) = box17503_14_gram2413_run8 := by decide +kernel

private def box17503_14_gram2413_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2413_run8.bind (run row17503Orientation.signs 8 0x1053509295829052923182a032a09180213032a995a893a890a882a5a28591a495a3a2939083a94390529271725182a032a0217093a870a8a28591a495a37083a943a981978193814381a371))).map Grid.toRows)
private def box17503_14_gram2413_run16 : Option (Grid 11) := box17503_14_gram2413_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2413_run16_eq : (box17503_14_gram2413_run8.bind (run row17503Orientation.signs 8 0x1053509295829052923182a032a09180213032a995a893a890a882a5a28591a495a3a2939083a94390529271725182a032a0217093a870a8a28591a495a37083a943a981978193814381a371)) = box17503_14_gram2413_run16 := by decide +kernel

private def box17503_14_gram2413_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2413_run16.bind (run row17503Orientation.signs 8 0x1053509295829052923182a032a09180213032a995a893a890a882a5a28591a495a3a2939083a94390529271725182a032a0217093a870a8a28591a4))).map Grid.toRows)
private def box17503_14_gram2413_run24 : Option (Grid 11) := box17503_14_gram2413_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2413_run24_eq : (box17503_14_gram2413_run16.bind (run row17503Orientation.signs 8 0x1053509295829052923182a032a09180213032a995a893a890a882a5a28591a495a3a2939083a94390529271725182a032a0217093a870a8a28591a4)) = box17503_14_gram2413_run24 := by decide +kernel

private def box17503_14_gram2413_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2413_run24.bind (run row17503Orientation.signs 8 0x1053509295829052923182a032a09180213032a995a893a890a882a5a28591a495a3a2939083a94390529271))).map Grid.toRows)
private def box17503_14_gram2413_run32 : Option (Grid 11) := box17503_14_gram2413_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2413_run32_eq : (box17503_14_gram2413_run24.bind (run row17503Orientation.signs 8 0x1053509295829052923182a032a09180213032a995a893a890a882a5a28591a495a3a2939083a94390529271)) = box17503_14_gram2413_run32 := by decide +kernel

private def box17503_14_gram2413_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2413_run32.bind (run row17503Orientation.signs 8 0x1053509295829052923182a032a09180213032a995a893a890a882a5))).map Grid.toRows)
private def box17503_14_gram2413_run40 : Option (Grid 11) := box17503_14_gram2413_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2413_run40_eq : (box17503_14_gram2413_run32.bind (run row17503Orientation.signs 8 0x1053509295829052923182a032a09180213032a995a893a890a882a5)) = box17503_14_gram2413_run40 := by decide +kernel

private def box17503_14_gram2413_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2413_run40.bind (run row17503Orientation.signs 6 0x1053509295829052923182a0))).map Grid.toRows)
private def box17503_14_gram2413_run48 : Option (Grid 11) := box17503_14_gram2413_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2413_run48_eq : (box17503_14_gram2413_run40.bind (run row17503Orientation.signs 6 0x1053509295829052923182a0)) = box17503_14_gram2413_run48 := by decide +kernel

private theorem box17503_14_gram2413_run : box17503_14_gram2411_right.bind (run row17503Orientation.signs 54 0x1053509295829052923182a032a09180213032a995a893a890a882a5a28591a495a3a2939083a94390529271725182a032a0217093a870a8a28591a495a37083a943a981978193814381a371725182a0215075a853a850a851a450a49184718387a184a154a140a1a271a041) = box17503_14_gram2413_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x1053509295829052923182a032a09180213032a995a893a890a882a5a28591a495a3a2939083a94390529271725182a032a0217093a870a8a28591a495a37083a943a981978193814381a371725182a0215075a853a850a851a450a49184718387a184a154a140a1a271a041 box17503_14_gram2413_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x1053509295829052923182a032a09180213032a995a893a890a882a5a28591a495a3a2939083a94390529271725182a032a0217093a870a8a28591a495a37083a943a981978193814381a371725182a0215075a853a850a851a450a4 box17503_14_gram2413_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x1053509295829052923182a032a09180213032a995a893a890a882a5a28591a495a3a2939083a94390529271725182a032a0217093a870a8a28591a495a37083a943a981978193814381a371 box17503_14_gram2413_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x1053509295829052923182a032a09180213032a995a893a890a882a5a28591a495a3a2939083a94390529271725182a032a0217093a870a8a28591a4 box17503_14_gram2413_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x1053509295829052923182a032a09180213032a995a893a890a882a5a28591a495a3a2939083a94390529271 box17503_14_gram2413_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x1053509295829052923182a032a09180213032a995a893a890a882a5 box17503_14_gram2413_run40_eq (box17503_14_gram2413_run48_eq))))))

def box17503_14_gram2413 : Tree 11 := .close 54 0x1053509295829052923182a032a09180213032a995a893a890a882a5a28591a495a3a2939083a94390529271725182a032a0217093a870a8a28591a495a37083a943a981978193814381a371725182a0215075a853a850a851a450a49184718387a184a154a140a1a271a041
private theorem box17503_14_gram2413_checked : box17503_14_gram2413.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2411_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2413_run (by decide +kernel)

def box17503_14_gram2411 : Tree 11 := .split 6 0x51a887a3a183a083a3818031 1 10 (187593050757971) box17503_14_gram2412 box17503_14_gram2413
private theorem box17503_14_gram2411_checked : box17503_14_gram2411.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2410_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2411_run box17503_14_gram2411_left_eq box17503_14_gram2411_right_eq box17503_14_gram2412_checked box17503_14_gram2413_checked

private def box17503_14_gram2414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2410_right.bind (run row17503Orientation.signs 8 0x91a451a454a1a98193814381508191a451a4718354a1a98191a851a891a487a3a18387a1a3818031))).map Grid.toRows)
private def box17503_14_gram2414_run0 : Option (Grid 11) := box17503_14_gram2414_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2414_run0_eq : (box17503_14_gram2410_right.bind (run row17503Orientation.signs 8 0x91a451a454a1a98193814381508191a451a4718354a1a98191a851a891a487a3a18387a1a3818031)) = box17503_14_gram2414_run0 := by decide +kernel

private def box17503_14_gram2414_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2414_run0.bind (run row17503Orientation.signs 8 0x91a451a454a1a98193814381508191a451a4718354a1a981))).map Grid.toRows)
private def box17503_14_gram2414_run8 : Option (Grid 11) := box17503_14_gram2414_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2414_run8_eq : (box17503_14_gram2414_run0.bind (run row17503Orientation.signs 8 0x91a451a454a1a98193814381508191a451a4718354a1a981)) = box17503_14_gram2414_run8 := by decide +kernel

private def box17503_14_gram2414_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2414_run8.bind (run row17503Orientation.signs 4 0x91a451a454a1a981))).map Grid.toRows)
private def box17503_14_gram2414_run16 : Option (Grid 11) := box17503_14_gram2414_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2414_run16_eq : (box17503_14_gram2414_run8.bind (run row17503Orientation.signs 4 0x91a451a454a1a981)) = box17503_14_gram2414_run16 := by decide +kernel

private theorem box17503_14_gram2414_run : box17503_14_gram2410_right.bind (run row17503Orientation.signs 20 0x91a451a454a1a98193814381508191a451a4718354a1a98191a851a891a487a3a18387a1a3818031) = box17503_14_gram2414_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x91a451a454a1a98193814381508191a451a4718354a1a98191a851a891a487a3a18387a1a3818031 box17503_14_gram2414_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x91a451a454a1a98193814381508191a451a4718354a1a981 box17503_14_gram2414_run8_eq (box17503_14_gram2414_run16_eq))

private def box17503_14_gram2414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2414_run16 0 0 1 10 (186168772044277) false).map Grid.toRows)
private def box17503_14_gram2414_left : Option (Grid 11) := box17503_14_gram2414_leftRows.map Grid.ofRows
private theorem box17503_14_gram2414_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2414_run16 0 0 1 10 (186168772044277) false = box17503_14_gram2414_left := by decide +kernel

private def box17503_14_gram2414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2414_run16 0 0 1 10 (186168772044277) true).map Grid.toRows)
private def box17503_14_gram2414_right : Option (Grid 11) := box17503_14_gram2414_rightRows.map Grid.ofRows
private theorem box17503_14_gram2414_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2414_run16 0 0 1 10 (186168772044277) true = box17503_14_gram2414_right := by decide +kernel

private def box17503_14_gram2415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2414_left.bind (run row17503Orientation.signs 8 0x9084905250a140a1a041841092a84098a285905282a092a8a285928595a382a093a8a285a94382a093a8a285a94343814081a94182a053a850a8918484a1a3819381a081a2519031))).map Grid.toRows)
private def box17503_14_gram2415_run0 : Option (Grid 11) := box17503_14_gram2415_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2415_run0_eq : (box17503_14_gram2414_left.bind (run row17503Orientation.signs 8 0x9084905250a140a1a041841092a84098a285905282a092a8a285928595a382a093a8a285a94382a093a8a285a94343814081a94182a053a850a8918484a1a3819381a081a2519031)) = box17503_14_gram2415_run0 := by decide +kernel

private def box17503_14_gram2415_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2415_run0.bind (run row17503Orientation.signs 8 0x9084905250a140a1a041841092a84098a285905282a092a8a285928595a382a093a8a285a94382a093a8a285a94343814081a94182a053a8))).map Grid.toRows)
private def box17503_14_gram2415_run8 : Option (Grid 11) := box17503_14_gram2415_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2415_run8_eq : (box17503_14_gram2415_run0.bind (run row17503Orientation.signs 8 0x9084905250a140a1a041841092a84098a285905282a092a8a285928595a382a093a8a285a94382a093a8a285a94343814081a94182a053a8)) = box17503_14_gram2415_run8 := by decide +kernel

private def box17503_14_gram2415_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2415_run8.bind (run row17503Orientation.signs 8 0x9084905250a140a1a041841092a84098a285905282a092a8a285928595a382a093a8a285a94382a0))).map Grid.toRows)
private def box17503_14_gram2415_run16 : Option (Grid 11) := box17503_14_gram2415_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2415_run16_eq : (box17503_14_gram2415_run8.bind (run row17503Orientation.signs 8 0x9084905250a140a1a041841092a84098a285905282a092a8a285928595a382a093a8a285a94382a0)) = box17503_14_gram2415_run16 := by decide +kernel

private def box17503_14_gram2415_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2415_run16.bind (run row17503Orientation.signs 8 0x9084905250a140a1a041841092a84098a285905282a092a8))).map Grid.toRows)
private def box17503_14_gram2415_run24 : Option (Grid 11) := box17503_14_gram2415_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2415_run24_eq : (box17503_14_gram2415_run16.bind (run row17503Orientation.signs 8 0x9084905250a140a1a041841092a84098a285905282a092a8)) = box17503_14_gram2415_run24 := by decide +kernel

private def box17503_14_gram2415_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2415_run24.bind (run row17503Orientation.signs 4 0x9084905250a140a1))).map Grid.toRows)
private def box17503_14_gram2415_run32 : Option (Grid 11) := box17503_14_gram2415_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2415_run32_eq : (box17503_14_gram2415_run24.bind (run row17503Orientation.signs 4 0x9084905250a140a1)) = box17503_14_gram2415_run32 := by decide +kernel

private theorem box17503_14_gram2415_run : box17503_14_gram2414_left.bind (run row17503Orientation.signs 36 0x9084905250a140a1a041841092a84098a285905282a092a8a285928595a382a093a8a285a94382a093a8a285a94343814081a94182a053a850a8918484a1a3819381a081a2519031) = box17503_14_gram2415_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x9084905250a140a1a041841092a84098a285905282a092a8a285928595a382a093a8a285a94382a093a8a285a94343814081a94182a053a850a8918484a1a3819381a081a2519031 box17503_14_gram2415_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x9084905250a140a1a041841092a84098a285905282a092a8a285928595a382a093a8a285a94382a093a8a285a94343814081a94182a053a8 box17503_14_gram2415_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x9084905250a140a1a041841092a84098a285905282a092a8a285928595a382a093a8a285a94382a0 box17503_14_gram2415_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x9084905250a140a1a041841092a84098a285905282a092a8 box17503_14_gram2415_run24_eq (box17503_14_gram2415_run32_eq))))

def box17503_14_gram2415 : Tree 11 := .close 36 0x9084905250a140a1a041841092a84098a285905282a092a8a285928595a382a093a8a285a94382a093a8a285a94343814081a94182a053a850a8918484a1a3819381a081a2519031
private theorem box17503_14_gram2415_checked : box17503_14_gram2415.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2414_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2415_run (by decide +kernel)

private def box17503_14_gram2416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2414_right.bind (run row17503Orientation.signs 8 0x93212130321032a993a82197a285928591a497a395a3a9434381a371725182a0215075a893a853a891a851a850a851a47183a94387a184a1a981a3819381a081a271a031))).map Grid.toRows)
private def box17503_14_gram2416_run0 : Option (Grid 11) := box17503_14_gram2416_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2416_run0_eq : (box17503_14_gram2414_right.bind (run row17503Orientation.signs 8 0x93212130321032a993a82197a285928591a497a395a3a9434381a371725182a0215075a893a853a891a851a850a851a47183a94387a184a1a981a3819381a081a271a031)) = box17503_14_gram2416_run0 := by decide +kernel

private def box17503_14_gram2416_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2416_run0.bind (run row17503Orientation.signs 8 0x93212130321032a993a82197a285928591a497a395a3a9434381a371725182a0215075a893a853a891a851a850a851a47183a943))).map Grid.toRows)
private def box17503_14_gram2416_run8 : Option (Grid 11) := box17503_14_gram2416_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2416_run8_eq : (box17503_14_gram2416_run0.bind (run row17503Orientation.signs 8 0x93212130321032a993a82197a285928591a497a395a3a9434381a371725182a0215075a893a853a891a851a850a851a47183a943)) = box17503_14_gram2416_run8 := by decide +kernel

private def box17503_14_gram2416_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2416_run8.bind (run row17503Orientation.signs 8 0x93212130321032a993a82197a285928591a497a395a3a9434381a371725182a0215075a8))).map Grid.toRows)
private def box17503_14_gram2416_run16 : Option (Grid 11) := box17503_14_gram2416_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2416_run16_eq : (box17503_14_gram2416_run8.bind (run row17503Orientation.signs 8 0x93212130321032a993a82197a285928591a497a395a3a9434381a371725182a0215075a8)) = box17503_14_gram2416_run16 := by decide +kernel

private def box17503_14_gram2416_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2416_run16.bind (run row17503Orientation.signs 8 0x93212130321032a993a82197a285928591a497a3))).map Grid.toRows)
private def box17503_14_gram2416_run24 : Option (Grid 11) := box17503_14_gram2416_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2416_run24_eq : (box17503_14_gram2416_run16.bind (run row17503Orientation.signs 8 0x93212130321032a993a82197a285928591a497a3)) = box17503_14_gram2416_run24 := by decide +kernel

private def box17503_14_gram2416_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2416_run24.bind (run row17503Orientation.signs 2 0x93212130))).map Grid.toRows)
private def box17503_14_gram2416_run32 : Option (Grid 11) := box17503_14_gram2416_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2416_run32_eq : (box17503_14_gram2416_run24.bind (run row17503Orientation.signs 2 0x93212130)) = box17503_14_gram2416_run32 := by decide +kernel

private theorem box17503_14_gram2416_run : box17503_14_gram2414_right.bind (run row17503Orientation.signs 34 0x93212130321032a993a82197a285928591a497a395a3a9434381a371725182a0215075a893a853a891a851a850a851a47183a94387a184a1a981a3819381a081a271a031) = box17503_14_gram2416_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x93212130321032a993a82197a285928591a497a395a3a9434381a371725182a0215075a893a853a891a851a850a851a47183a94387a184a1a981a3819381a081a271a031 box17503_14_gram2416_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x93212130321032a993a82197a285928591a497a395a3a9434381a371725182a0215075a893a853a891a851a850a851a47183a943 box17503_14_gram2416_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x93212130321032a993a82197a285928591a497a395a3a9434381a371725182a0215075a8 box17503_14_gram2416_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x93212130321032a993a82197a285928591a497a3 box17503_14_gram2416_run24_eq (box17503_14_gram2416_run32_eq))))

def box17503_14_gram2416 : Tree 11 := .close 34 0x93212130321032a993a82197a285928591a497a395a3a9434381a371725182a0215075a893a853a891a851a850a851a47183a94387a184a1a981a3819381a081a271a031
private theorem box17503_14_gram2416_checked : box17503_14_gram2416.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2414_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2416_run (by decide +kernel)

def box17503_14_gram2414 : Tree 11 := .split 20 0x91a451a454a1a98193814381508191a451a4718354a1a98191a851a891a487a3a18387a1a3818031 1 10 (186168772044277) box17503_14_gram2415 box17503_14_gram2416
private theorem box17503_14_gram2414_checked : box17503_14_gram2414.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2410_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2414_run box17503_14_gram2414_left_eq box17503_14_gram2414_right_eq box17503_14_gram2415_checked box17503_14_gram2416_checked

def box17503_14_gram2410 : Tree 11 := .split 5 0x51a454a151a495a851a8 1 8 (140773561118213) box17503_14_gram2411 box17503_14_gram2414
private theorem box17503_14_gram2410_checked : box17503_14_gram2410.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2402_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2410_run box17503_14_gram2410_left_eq box17503_14_gram2410_right_eq box17503_14_gram2411_checked box17503_14_gram2414_checked

def box17503_14_gram2402 : Tree 11 := .split 0 0x0 8 10 (-40397740279893) box17503_14_gram2403 box17503_14_gram2410
private theorem box17503_14_gram2402_checked : box17503_14_gram2402.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2388_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2402_run box17503_14_gram2402_left_eq box17503_14_gram2402_right_eq box17503_14_gram2403_checked box17503_14_gram2410_checked

def box17503_14_gram2388 : Tree 11 := .split 0 0x0 1 8 (128795131357800) box17503_14_gram2389 box17503_14_gram2402
theorem box17503_14_gram2388_checked : box17503_14_gram2388.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2387_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2388_run box17503_14_gram2388_left_eq box17503_14_gram2388_right_eq box17503_14_gram2389_checked box17503_14_gram2402_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
