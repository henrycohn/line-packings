module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box14.Bounds

/-! # Gram checks for row 26376 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26376_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram30_right.bind (run row26376Orientation.signs 19 0xb16565b1b16565b13210b16565b15041b16565b1546163416041a1b561b5b16586b165b1ba81))).map Grid.toRows)
private def box26376_14_gram54_run0 : Option (Grid 12) := box26376_14_gram54_run0Rows.map Grid.ofRows
private theorem box26376_14_gram54_run0_eq : (box26376_14_gram30_right.bind (run row26376Orientation.signs 19 0xb16565b1b16565b13210b16565b15041b16565b1546163416041a1b561b5b16586b165b1ba81)) = box26376_14_gram54_run0 := by decide +kernel

private theorem box26376_14_gram54_run : box26376_14_gram30_right.bind (run row26376Orientation.signs 19 0xb16565b1b16565b13210b16565b15041b16565b1546163416041a1b561b5b16586b165b1ba81) = box26376_14_gram54_run0 :=
  box26376_14_gram54_run0_eq

private def box26376_14_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram54_run0 0 0 3 11 (-47662356200378) false).map Grid.toRows)
private def box26376_14_gram54_left : Option (Grid 12) := box26376_14_gram54_leftRows.map Grid.ofRows
private theorem box26376_14_gram54_left_eq : splitChild? row26376Orientation.signs box26376_14_gram54_run0 0 0 3 11 (-47662356200378) false = box26376_14_gram54_left := by decide +kernel

private def box26376_14_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram54_run0 0 0 3 11 (-47662356200378) true).map Grid.toRows)
private def box26376_14_gram54_right : Option (Grid 12) := box26376_14_gram54_rightRows.map Grid.ofRows
private theorem box26376_14_gram54_right_eq : splitChild? row26376Orientation.signs box26376_14_gram54_run0 0 0 3 11 (-47662356200378) true = box26376_14_gram54_right := by decide +kernel

private def box26376_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram54_left.bind (run row26376Orientation.signs 8 0xa395a9b38143a3b884b353b15261b431))).map Grid.toRows)
private def box26376_14_gram55_run0 : Option (Grid 12) := box26376_14_gram55_run0Rows.map Grid.ofRows
private theorem box26376_14_gram55_run0_eq : (box26376_14_gram54_left.bind (run row26376Orientation.signs 8 0xa395a9b38143a3b884b353b15261b431)) = box26376_14_gram55_run0 := by decide +kernel

private theorem box26376_14_gram55_run : box26376_14_gram54_left.bind (run row26376Orientation.signs 8 0xa395a9b38143a3b884b353b15261b431) = box26376_14_gram55_run0 :=
  box26376_14_gram55_run0_eq

private def box26376_14_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram55_run0 0 0 3 11 (-57104353171212) false).map Grid.toRows)
private def box26376_14_gram55_left : Option (Grid 12) := box26376_14_gram55_leftRows.map Grid.ofRows
private theorem box26376_14_gram55_left_eq : splitChild? row26376Orientation.signs box26376_14_gram55_run0 0 0 3 11 (-57104353171212) false = box26376_14_gram55_left := by decide +kernel

private def box26376_14_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram55_run0 0 0 3 11 (-57104353171212) true).map Grid.toRows)
private def box26376_14_gram55_right : Option (Grid 12) := box26376_14_gram55_rightRows.map Grid.ofRows
private theorem box26376_14_gram55_right_eq : splitChild? row26376Orientation.signs box26376_14_gram55_run0 0 0 3 11 (-57104353171212) true = box26376_14_gram55_right := by decide +kernel

private def box26376_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram55_left.bind (run row26376Orientation.signs 32 0xba93ba8393a2a392a972b932b261a26121303210a3b892a7a29721a6a6b5a1b593b4ba83ba539253a2615261a62132502130a9b8a3b892a7a297a6b5a1b5b9a5a39593b498b35293ba83ba539253526132502130a9b8a3b893b892a7a297b9a5a39593b498b35293ba83ba5392533250a9b893b892a7a297b9a5a39593b4a9b398b35293ba839253ba81526198412160325092a7a297a1b591b5b9a598a5a39593b4a9b385b3ba83b95350b1a68185616031a3b8a39593b4a9b386b384b3ba83b953b04363b153b1b431))).map Grid.toRows)
private def box26376_14_gram56_run0 : Option (Grid 12) := box26376_14_gram56_run0Rows.map Grid.ofRows
private theorem box26376_14_gram56_run0_eq : (box26376_14_gram55_left.bind (run row26376Orientation.signs 32 0xba93ba8393a2a392a972b932b261a26121303210a3b892a7a29721a6a6b5a1b593b4ba83ba539253a2615261a62132502130a9b8a3b892a7a297a6b5a1b5b9a5a39593b498b35293ba83ba539253526132502130a9b8a3b893b892a7a297b9a5a39593b498b35293ba83ba5392533250a9b893b892a7a297b9a5a39593b4a9b398b35293ba839253ba81526198412160325092a7a297a1b591b5b9a598a5a39593b4a9b385b3ba83b95350b1a68185616031a3b8a39593b4a9b386b384b3ba83b953b04363b153b1b431)) = box26376_14_gram56_run0 := by decide +kernel

private def box26376_14_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram56_run0.bind (run row26376Orientation.signs 32 0xba93ba8393a2a392a972b932b261a26121303210a3b892a7a29721a6a6b5a1b593b4ba83ba539253a2615261a62132502130a9b8a3b892a7a297a6b5a1b5b9a5a39593b498b35293ba83ba539253526132502130a9b8a3b893b892a7a297b9a5a39593b498b35293ba83ba5392533250a9b893b892a7a297b9a5a39593b4a9b398b35293ba839253ba81))).map Grid.toRows)
private def box26376_14_gram56_run32 : Option (Grid 12) := box26376_14_gram56_run32Rows.map Grid.ofRows
private theorem box26376_14_gram56_run32_eq : (box26376_14_gram56_run0.bind (run row26376Orientation.signs 32 0xba93ba8393a2a392a972b932b261a26121303210a3b892a7a29721a6a6b5a1b593b4ba83ba539253a2615261a62132502130a9b8a3b892a7a297a6b5a1b5b9a5a39593b498b35293ba83ba539253526132502130a9b8a3b893b892a7a297b9a5a39593b498b35293ba83ba5392533250a9b893b892a7a297b9a5a39593b4a9b398b35293ba839253ba81)) = box26376_14_gram56_run32 := by decide +kernel

private def box26376_14_gram56_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram56_run32.bind (run row26376Orientation.signs 32 0xba93ba8393a2a392a972b932b261a26121303210a3b892a7a29721a6a6b5a1b593b4ba83ba539253a2615261a62132502130a9b8a3b892a7a297a6b5a1b5b9a5a39593b498b35293ba83))).map Grid.toRows)
private def box26376_14_gram56_run64 : Option (Grid 12) := box26376_14_gram56_run64Rows.map Grid.ofRows
private theorem box26376_14_gram56_run64_eq : (box26376_14_gram56_run32.bind (run row26376Orientation.signs 32 0xba93ba8393a2a392a972b932b261a26121303210a3b892a7a29721a6a6b5a1b593b4ba83ba539253a2615261a62132502130a9b8a3b892a7a297a6b5a1b5b9a5a39593b498b35293ba83)) = box26376_14_gram56_run64 := by decide +kernel

private def box26376_14_gram56_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram56_run64.bind (run row26376Orientation.signs 5 0xba93ba8393a2a392a972))).map Grid.toRows)
private def box26376_14_gram56_run96 : Option (Grid 12) := box26376_14_gram56_run96Rows.map Grid.ofRows
private theorem box26376_14_gram56_run96_eq : (box26376_14_gram56_run64.bind (run row26376Orientation.signs 5 0xba93ba8393a2a392a972)) = box26376_14_gram56_run96 := by decide +kernel

private theorem box26376_14_gram56_run : box26376_14_gram55_left.bind (run row26376Orientation.signs 101 0xba93ba8393a2a392a972b932b261a26121303210a3b892a7a29721a6a6b5a1b593b4ba83ba539253a2615261a62132502130a9b8a3b892a7a297a6b5a1b5b9a5a39593b498b35293ba83ba539253526132502130a9b8a3b893b892a7a297b9a5a39593b498b35293ba83ba5392533250a9b893b892a7a297b9a5a39593b4a9b398b35293ba839253ba81526198412160325092a7a297a1b591b5b9a598a5a39593b4a9b385b3ba83b95350b1a68185616031a3b8a39593b4a9b386b384b3ba83b953b04363b153b1b431) = box26376_14_gram56_run96 :=
  run_from_eq row26376Orientation.signs 32 69 0xba93ba8393a2a392a972b932b261a26121303210a3b892a7a29721a6a6b5a1b593b4ba83ba539253a2615261a62132502130a9b8a3b892a7a297a6b5a1b5b9a5a39593b498b35293ba83ba539253526132502130a9b8a3b893b892a7a297b9a5a39593b498b35293ba83ba5392533250a9b893b892a7a297b9a5a39593b4a9b398b35293ba839253ba81526198412160325092a7a297a1b591b5b9a598a5a39593b4a9b385b3ba83b95350b1a68185616031a3b8a39593b4a9b386b384b3ba83b953b04363b153b1b431 box26376_14_gram56_run0_eq (run_from_eq row26376Orientation.signs 32 37 0xba93ba8393a2a392a972b932b261a26121303210a3b892a7a29721a6a6b5a1b593b4ba83ba539253a2615261a62132502130a9b8a3b892a7a297a6b5a1b5b9a5a39593b498b35293ba83ba539253526132502130a9b8a3b893b892a7a297b9a5a39593b498b35293ba83ba5392533250a9b893b892a7a297b9a5a39593b4a9b398b35293ba839253ba81 box26376_14_gram56_run32_eq (run_from_eq row26376Orientation.signs 32 5 0xba93ba8393a2a392a972b932b261a26121303210a3b892a7a29721a6a6b5a1b593b4ba83ba539253a2615261a62132502130a9b8a3b892a7a297a6b5a1b5b9a5a39593b498b35293ba83 box26376_14_gram56_run64_eq (box26376_14_gram56_run96_eq)))

def box26376_14_gram56 : Tree 12 := .close 101 0xba93ba8393a2a392a972b932b261a26121303210a3b892a7a29721a6a6b5a1b593b4ba83ba539253a2615261a62132502130a9b8a3b892a7a297a6b5a1b5b9a5a39593b498b35293ba83ba539253526132502130a9b8a3b893b892a7a297b9a5a39593b498b35293ba83ba5392533250a9b893b892a7a297b9a5a39593b4a9b398b35293ba839253ba81526198412160325092a7a297a1b591b5b9a598a5a39593b4a9b385b3ba83b95350b1a68185616031a3b8a39593b4a9b386b384b3ba83b953b04363b153b1b431
private theorem box26376_14_gram56_checked : box26376_14_gram56.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram55_left = true :=
  Tree.checkToFrom_close_eq box26376_14_gram56_run (by decide +kernel)

private def box26376_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram55_right.bind (run row26376Orientation.signs 25 0x5293325052933250529392a7a297a9b892a798b398b4985398a5a9b385b3ba8185618143325084b3b95353b150b1b431b031))).map Grid.toRows)
private def box26376_14_gram57_run0 : Option (Grid 12) := box26376_14_gram57_run0Rows.map Grid.ofRows
private theorem box26376_14_gram57_run0_eq : (box26376_14_gram55_right.bind (run row26376Orientation.signs 25 0x5293325052933250529392a7a297a9b892a798b398b4985398a5a9b385b3ba8185618143325084b3b95353b150b1b431b031)) = box26376_14_gram57_run0 := by decide +kernel

private theorem box26376_14_gram57_run : box26376_14_gram55_right.bind (run row26376Orientation.signs 25 0x5293325052933250529392a7a297a9b892a798b398b4985398a5a9b385b3ba8185618143325084b3b95353b150b1b431b031) = box26376_14_gram57_run0 :=
  box26376_14_gram57_run0_eq

private def box26376_14_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram57_run0 0 0 1 11 (119189713652996) false).map Grid.toRows)
private def box26376_14_gram57_left : Option (Grid 12) := box26376_14_gram57_leftRows.map Grid.ofRows
private theorem box26376_14_gram57_left_eq : splitChild? row26376Orientation.signs box26376_14_gram57_run0 0 0 1 11 (119189713652996) false = box26376_14_gram57_left := by decide +kernel

private def box26376_14_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram57_run0 0 0 1 11 (119189713652996) true).map Grid.toRows)
private def box26376_14_gram57_right : Option (Grid 12) := box26376_14_gram57_rightRows.map Grid.ofRows
private theorem box26376_14_gram57_right_eq : splitChild? row26376Orientation.signs box26376_14_gram57_run0 0 0 1 11 (119189713652996) true = box26376_14_gram57_right := by decide +kernel

private def box26376_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram57_left.bind (run row26376Orientation.signs 32 0xa062a0b1ba61a261a62121303210a6b821a8a29782b6a1b5a0b532655293ba83ba53925386b1b2615261603121b03250a39593b481b35293b95365b163b153b150b1b431b0313250))).map Grid.toRows)
private def box26376_14_gram58_run0 : Option (Grid 12) := box26376_14_gram58_run0Rows.map Grid.ofRows
private theorem box26376_14_gram58_run0_eq : (box26376_14_gram57_left.bind (run row26376Orientation.signs 32 0xa062a0b1ba61a261a62121303210a6b821a8a29782b6a1b5a0b532655293ba83ba53925386b1b2615261603121b03250a39593b481b35293b95365b163b153b150b1b431b0313250)) = box26376_14_gram58_run0 := by decide +kernel

private def box26376_14_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram58_run0.bind (run row26376Orientation.signs 4 0xa062a0b1ba61a261))).map Grid.toRows)
private def box26376_14_gram58_run32 : Option (Grid 12) := box26376_14_gram58_run32Rows.map Grid.ofRows
private theorem box26376_14_gram58_run32_eq : (box26376_14_gram58_run0.bind (run row26376Orientation.signs 4 0xa062a0b1ba61a261)) = box26376_14_gram58_run32 := by decide +kernel

private theorem box26376_14_gram58_run : box26376_14_gram57_left.bind (run row26376Orientation.signs 36 0xa062a0b1ba61a261a62121303210a6b821a8a29782b6a1b5a0b532655293ba83ba53925386b1b2615261603121b03250a39593b481b35293b95365b163b153b150b1b431b0313250) = box26376_14_gram58_run32 :=
  run_from_eq row26376Orientation.signs 32 4 0xa062a0b1ba61a261a62121303210a6b821a8a29782b6a1b5a0b532655293ba83ba53925386b1b2615261603121b03250a39593b481b35293b95365b163b153b150b1b431b0313250 box26376_14_gram58_run0_eq (box26376_14_gram58_run32_eq)

def box26376_14_gram58 : Tree 12 := .close 36 0xa062a0b1ba61a261a62121303210a6b821a8a29782b6a1b5a0b532655293ba83ba53925386b1b2615261603121b03250a39593b481b35293b95365b163b153b150b1b431b0313250
private theorem box26376_14_gram58_checked : box26376_14_gram58.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram57_left = true :=
  Tree.checkToFrom_close_eq box26376_14_gram58_run (by decide +kernel)

private def box26376_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram57_right.bind (run row26376Orientation.signs 30 0x312032a821a8a29782b6a1b5a39593b4b953925386b153b1ba81b461b26152612160325061b5b16593b481b35293b95365b153b160b150b1b431b031))).map Grid.toRows)
private def box26376_14_gram59_run0 : Option (Grid 12) := box26376_14_gram59_run0Rows.map Grid.ofRows
private theorem box26376_14_gram59_run0_eq : (box26376_14_gram57_right.bind (run row26376Orientation.signs 30 0x312032a821a8a29782b6a1b5a39593b4b953925386b153b1ba81b461b26152612160325061b5b16593b481b35293b95365b153b160b150b1b431b031)) = box26376_14_gram59_run0 := by decide +kernel

private theorem box26376_14_gram59_run : box26376_14_gram57_right.bind (run row26376Orientation.signs 30 0x312032a821a8a29782b6a1b5a39593b4b953925386b153b1ba81b461b26152612160325061b5b16593b481b35293b95365b153b160b150b1b431b031) = box26376_14_gram59_run0 :=
  box26376_14_gram59_run0_eq

def box26376_14_gram59 : Tree 12 := .close 30 0x312032a821a8a29782b6a1b5a39593b4b953925386b153b1ba81b461b26152612160325061b5b16593b481b35293b95365b153b160b150b1b431b031
private theorem box26376_14_gram59_checked : box26376_14_gram59.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram57_right = true :=
  Tree.checkToFrom_close_eq box26376_14_gram59_run (by decide +kernel)

def box26376_14_gram57 : Tree 12 := .split 25 0x5293325052933250529392a7a297a9b892a798b398b4985398a5a9b385b3ba8185618143325084b3b95353b150b1b431b031 1 11 (119189713652996) box26376_14_gram58 box26376_14_gram59
private theorem box26376_14_gram57_checked : box26376_14_gram57.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram55_right = true :=
  Tree.checkToFrom_split_eq box26376_14_gram57_run box26376_14_gram57_left_eq box26376_14_gram57_right_eq box26376_14_gram58_checked box26376_14_gram59_checked

def box26376_14_gram55 : Tree 12 := .split 8 0xa395a9b38143a3b884b353b15261b431 3 11 (-57104353171212) box26376_14_gram56 box26376_14_gram57
private theorem box26376_14_gram55_checked : box26376_14_gram55.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram54_left = true :=
  Tree.checkToFrom_split_eq box26376_14_gram55_run box26376_14_gram55_left_eq box26376_14_gram55_right_eq box26376_14_gram56_checked box26376_14_gram57_checked

private def box26376_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram54_right.bind (run row26376Orientation.signs 2 0xa0b5b031))).map Grid.toRows)
private def box26376_14_gram60_run0 : Option (Grid 12) := box26376_14_gram60_run0Rows.map Grid.ofRows
private theorem box26376_14_gram60_run0_eq : (box26376_14_gram54_right.bind (run row26376Orientation.signs 2 0xa0b5b031)) = box26376_14_gram60_run0 := by decide +kernel

private theorem box26376_14_gram60_run : box26376_14_gram54_right.bind (run row26376Orientation.signs 2 0xa0b5b031) = box26376_14_gram60_run0 :=
  box26376_14_gram60_run0_eq

private def box26376_14_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram60_run0 0 0 3 11 (-38220359229544) false).map Grid.toRows)
private def box26376_14_gram60_left : Option (Grid 12) := box26376_14_gram60_leftRows.map Grid.ofRows
private theorem box26376_14_gram60_left_eq : splitChild? row26376Orientation.signs box26376_14_gram60_run0 0 0 3 11 (-38220359229544) false = box26376_14_gram60_left := by decide +kernel

private def box26376_14_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram60_run0 0 0 3 11 (-38220359229544) true).map Grid.toRows)
private def box26376_14_gram60_right : Option (Grid 12) := box26376_14_gram60_rightRows.map Grid.ofRows
private theorem box26376_14_gram60_right_eq : splitChild? row26376Orientation.signs box26376_14_gram60_run0 0 0 3 11 (-38220359229544) true = box26376_14_gram60_right := by decide +kernel

private def box26376_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram60_left.bind (run row26376Orientation.signs 6 0x81b38143526184b3b431b031))).map Grid.toRows)
private def box26376_14_gram61_run0 : Option (Grid 12) := box26376_14_gram61_run0Rows.map Grid.ofRows
private theorem box26376_14_gram61_run0_eq : (box26376_14_gram60_left.bind (run row26376Orientation.signs 6 0x81b38143526184b3b431b031)) = box26376_14_gram61_run0 := by decide +kernel

private theorem box26376_14_gram61_run : box26376_14_gram60_left.bind (run row26376Orientation.signs 6 0x81b38143526184b3b431b031) = box26376_14_gram61_run0 :=
  box26376_14_gram61_run0_eq

private def box26376_14_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram61_run0 0 0 1 11 (119189713652996) false).map Grid.toRows)
private def box26376_14_gram61_left : Option (Grid 12) := box26376_14_gram61_leftRows.map Grid.ofRows
private theorem box26376_14_gram61_left_eq : splitChild? row26376Orientation.signs box26376_14_gram61_run0 0 0 1 11 (119189713652996) false = box26376_14_gram61_left := by decide +kernel

private def box26376_14_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram61_run0 0 0 1 11 (119189713652996) true).map Grid.toRows)
private def box26376_14_gram61_right : Option (Grid 12) := box26376_14_gram61_rightRows.map Grid.ofRows
private theorem box26376_14_gram61_right_eq : splitChild? row26376Orientation.signs box26376_14_gram61_run0 0 0 1 11 (119189713652996) true = box26376_14_gram61_right := by decide +kernel

private def box26376_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram61_left.bind (run row26376Orientation.signs 32 0xa62121b0b240423042b932b992a7a29742b6a9b39253ba81a681a281b2618261526121b03250a6b882b6a3b5a39581b3b953a9b186b165b153b150b1ba81b261b431b03121b0))).map Grid.toRows)
private def box26376_14_gram62_run0 : Option (Grid 12) := box26376_14_gram62_run0Rows.map Grid.ofRows
private theorem box26376_14_gram62_run0_eq : (box26376_14_gram61_left.bind (run row26376Orientation.signs 32 0xa62121b0b240423042b932b992a7a29742b6a9b39253ba81a681a281b2618261526121b03250a6b882b6a3b5a39581b3b953a9b186b165b153b150b1ba81b261b431b03121b0)) = box26376_14_gram62_run0 := by decide +kernel

private def box26376_14_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram62_run0.bind (run row26376Orientation.signs 3 0xa62121b0b240))).map Grid.toRows)
private def box26376_14_gram62_run32 : Option (Grid 12) := box26376_14_gram62_run32Rows.map Grid.ofRows
private theorem box26376_14_gram62_run32_eq : (box26376_14_gram62_run0.bind (run row26376Orientation.signs 3 0xa62121b0b240)) = box26376_14_gram62_run32 := by decide +kernel

private theorem box26376_14_gram62_run : box26376_14_gram61_left.bind (run row26376Orientation.signs 35 0xa62121b0b240423042b932b992a7a29742b6a9b39253ba81a681a281b2618261526121b03250a6b882b6a3b5a39581b3b953a9b186b165b153b150b1ba81b261b431b03121b0) = box26376_14_gram62_run32 :=
  run_from_eq row26376Orientation.signs 32 3 0xa62121b0b240423042b932b992a7a29742b6a9b39253ba81a681a281b2618261526121b03250a6b882b6a3b5a39581b3b953a9b186b165b153b150b1ba81b261b431b03121b0 box26376_14_gram62_run0_eq (box26376_14_gram62_run32_eq)

def box26376_14_gram62 : Tree 12 := .close 35 0xa62121b0b240423042b932b992a7a29742b6a9b39253ba81a681a281b2618261526121b03250a6b882b6a3b5a39581b3b953a9b186b165b153b150b1ba81b261b431b03121b0
private theorem box26376_14_gram62_checked : box26376_14_gram62.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram61_left = true :=
  Tree.checkToFrom_close_eq box26376_14_gram62_run (by decide +kernel)

private def box26376_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram61_right.bind (run row26376Orientation.signs 30 0x312032a821a8a29782b6a39593b4a9b3b953925386b153b1ba81b261526121b03250a3b5a1b561b5b16593b481b3b95365b153b150b1ba81b431b031))).map Grid.toRows)
private def box26376_14_gram63_run0 : Option (Grid 12) := box26376_14_gram63_run0Rows.map Grid.ofRows
private theorem box26376_14_gram63_run0_eq : (box26376_14_gram61_right.bind (run row26376Orientation.signs 30 0x312032a821a8a29782b6a39593b4a9b3b953925386b153b1ba81b261526121b03250a3b5a1b561b5b16593b481b3b95365b153b150b1ba81b431b031)) = box26376_14_gram63_run0 := by decide +kernel

private theorem box26376_14_gram63_run : box26376_14_gram61_right.bind (run row26376Orientation.signs 30 0x312032a821a8a29782b6a39593b4a9b3b953925386b153b1ba81b261526121b03250a3b5a1b561b5b16593b481b3b95365b153b150b1ba81b431b031) = box26376_14_gram63_run0 :=
  box26376_14_gram63_run0_eq

def box26376_14_gram63 : Tree 12 := .close 30 0x312032a821a8a29782b6a39593b4a9b3b953925386b153b1ba81b261526121b03250a3b5a1b561b5b16593b481b3b95365b153b150b1ba81b431b031
private theorem box26376_14_gram63_checked : box26376_14_gram63.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram61_right = true :=
  Tree.checkToFrom_close_eq box26376_14_gram63_run (by decide +kernel)

def box26376_14_gram61 : Tree 12 := .split 6 0x81b38143526184b3b431b031 1 11 (119189713652996) box26376_14_gram62 box26376_14_gram63
private theorem box26376_14_gram61_checked : box26376_14_gram61.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram60_left = true :=
  Tree.checkToFrom_split_eq box26376_14_gram61_run box26376_14_gram61_left_eq box26376_14_gram61_right_eq box26376_14_gram62_checked box26376_14_gram63_checked

private def box26376_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram60_right.bind (run row26376Orientation.signs 24 0xb26121b0b26121b0b26121b0b26121b0a681b26121b0a6b8a1b5ba81b26121b08143b26121b084b391b3b953b431b031))).map Grid.toRows)
private def box26376_14_gram64_run0 : Option (Grid 12) := box26376_14_gram64_run0Rows.map Grid.ofRows
private theorem box26376_14_gram64_run0_eq : (box26376_14_gram60_right.bind (run row26376Orientation.signs 24 0xb26121b0b26121b0b26121b0b26121b0a681b26121b0a6b8a1b5ba81b26121b08143b26121b084b391b3b953b431b031)) = box26376_14_gram64_run0 := by decide +kernel

private theorem box26376_14_gram64_run : box26376_14_gram60_right.bind (run row26376Orientation.signs 24 0xb26121b0b26121b0b26121b0b26121b0a681b26121b0a6b8a1b5ba81b26121b08143b26121b084b391b3b953b431b031) = box26376_14_gram64_run0 :=
  box26376_14_gram64_run0_eq

private def box26376_14_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram64_run0 0 0 1 11 (119189713652996) false).map Grid.toRows)
private def box26376_14_gram64_left : Option (Grid 12) := box26376_14_gram64_leftRows.map Grid.ofRows
private theorem box26376_14_gram64_left_eq : splitChild? row26376Orientation.signs box26376_14_gram64_run0 0 0 1 11 (119189713652996) false = box26376_14_gram64_left := by decide +kernel

private def box26376_14_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram64_run0 0 0 1 11 (119189713652996) true).map Grid.toRows)
private def box26376_14_gram64_right : Option (Grid 12) := box26376_14_gram64_rightRows.map Grid.ofRows
private theorem box26376_14_gram64_right_eq : splitChild? row26376Orientation.signs box26376_14_gram64_run0 0 0 1 11 (119189713652996) true = box26376_14_gram64_right := by decide +kernel

private def box26376_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram64_left.bind (run row26376Orientation.signs 32 0xa29792b3a9b1ba81a281b26121b0321092a782b6a16591b3b953814382a1b261a2618261a62121b0a29793b484b392b3b953a9b165b153b1b261b431b03121b03210))).map Grid.toRows)
private def box26376_14_gram65_run0 : Option (Grid 12) := box26376_14_gram65_run0Rows.map Grid.ofRows
private theorem box26376_14_gram65_run0_eq : (box26376_14_gram64_left.bind (run row26376Orientation.signs 32 0xa29792b3a9b1ba81a281b26121b0321092a782b6a16591b3b953814382a1b261a2618261a62121b0a29793b484b392b3b953a9b165b153b1b261b431b03121b03210)) = box26376_14_gram65_run0 := by decide +kernel

private def box26376_14_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram65_run0.bind (run row26376Orientation.signs 1 0xa297))).map Grid.toRows)
private def box26376_14_gram65_run32 : Option (Grid 12) := box26376_14_gram65_run32Rows.map Grid.ofRows
private theorem box26376_14_gram65_run32_eq : (box26376_14_gram65_run0.bind (run row26376Orientation.signs 1 0xa297)) = box26376_14_gram65_run32 := by decide +kernel

private theorem box26376_14_gram65_run : box26376_14_gram64_left.bind (run row26376Orientation.signs 33 0xa29792b3a9b1ba81a281b26121b0321092a782b6a16591b3b953814382a1b261a2618261a62121b0a29793b484b392b3b953a9b165b153b1b261b431b03121b03210) = box26376_14_gram65_run32 :=
  run_from_eq row26376Orientation.signs 32 1 0xa29792b3a9b1ba81a281b26121b0321092a782b6a16591b3b953814382a1b261a2618261a62121b0a29793b484b392b3b953a9b165b153b1b261b431b03121b03210 box26376_14_gram65_run0_eq (box26376_14_gram65_run32_eq)

def box26376_14_gram65 : Tree 12 := .close 33 0xa29792b3a9b1ba81a281b26121b0321092a782b6a16591b3b953814382a1b261a2618261a62121b0a29793b484b392b3b953a9b165b153b1b261b431b03121b03210
private theorem box26376_14_gram65_checked : box26376_14_gram65.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram64_left = true :=
  Tree.checkToFrom_close_eq box26376_14_gram65_run (by decide +kernel)

private def box26376_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram64_right.bind (run row26376Orientation.signs 32 0xa094a48390a2a492a972a062a681a281a081a461603121b092a7a29782b642b6a365b165a165a06584b392b3b95381438043a9b165b163b153b1b461b261a2616341b031a62121b0a297a1b561b5b16593b484b391b3b9539253a9b186b165b153b152b150b1ba815261b431b0313210))).map Grid.toRows)
private def box26376_14_gram66_run0 : Option (Grid 12) := box26376_14_gram66_run0Rows.map Grid.ofRows
private theorem box26376_14_gram66_run0_eq : (box26376_14_gram64_right.bind (run row26376Orientation.signs 32 0xa094a48390a2a492a972a062a681a281a081a461603121b092a7a29782b642b6a365b165a165a06584b392b3b95381438043a9b165b163b153b1b461b261a2616341b031a62121b0a297a1b561b5b16593b484b391b3b9539253a9b186b165b153b152b150b1ba815261b431b0313210)) = box26376_14_gram66_run0 := by decide +kernel

private def box26376_14_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram66_run0.bind (run row26376Orientation.signs 24 0xa094a48390a2a492a972a062a681a281a081a461603121b092a7a29782b642b6a365b165a165a06584b392b3b9538143))).map Grid.toRows)
private def box26376_14_gram66_run32 : Option (Grid 12) := box26376_14_gram66_run32Rows.map Grid.ofRows
private theorem box26376_14_gram66_run32_eq : (box26376_14_gram66_run0.bind (run row26376Orientation.signs 24 0xa094a48390a2a492a972a062a681a281a081a461603121b092a7a29782b642b6a365b165a165a06584b392b3b9538143)) = box26376_14_gram66_run32 := by decide +kernel

private theorem box26376_14_gram66_run : box26376_14_gram64_right.bind (run row26376Orientation.signs 56 0xa094a48390a2a492a972a062a681a281a081a461603121b092a7a29782b642b6a365b165a165a06584b392b3b95381438043a9b165b163b153b1b461b261a2616341b031a62121b0a297a1b561b5b16593b484b391b3b9539253a9b186b165b153b152b150b1ba815261b431b0313210) = box26376_14_gram66_run32 :=
  run_from_eq row26376Orientation.signs 32 24 0xa094a48390a2a492a972a062a681a281a081a461603121b092a7a29782b642b6a365b165a165a06584b392b3b95381438043a9b165b163b153b1b461b261a2616341b031a62121b0a297a1b561b5b16593b484b391b3b9539253a9b186b165b153b152b150b1ba815261b431b0313210 box26376_14_gram66_run0_eq (box26376_14_gram66_run32_eq)

def box26376_14_gram66 : Tree 12 := .close 56 0xa094a48390a2a492a972a062a681a281a081a461603121b092a7a29782b642b6a365b165a165a06584b392b3b95381438043a9b165b163b153b1b461b261a2616341b031a62121b0a297a1b561b5b16593b484b391b3b9539253a9b186b165b153b152b150b1ba815261b431b0313210
private theorem box26376_14_gram66_checked : box26376_14_gram66.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram64_right = true :=
  Tree.checkToFrom_close_eq box26376_14_gram66_run (by decide +kernel)

def box26376_14_gram64 : Tree 12 := .split 24 0xb26121b0b26121b0b26121b0b26121b0a681b26121b0a6b8a1b5ba81b26121b08143b26121b084b391b3b953b431b031 1 11 (119189713652996) box26376_14_gram65 box26376_14_gram66
private theorem box26376_14_gram64_checked : box26376_14_gram64.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram60_right = true :=
  Tree.checkToFrom_split_eq box26376_14_gram64_run box26376_14_gram64_left_eq box26376_14_gram64_right_eq box26376_14_gram65_checked box26376_14_gram66_checked

def box26376_14_gram60 : Tree 12 := .split 2 0xa0b5b031 3 11 (-38220359229544) box26376_14_gram61 box26376_14_gram64
private theorem box26376_14_gram60_checked : box26376_14_gram60.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram54_right = true :=
  Tree.checkToFrom_split_eq box26376_14_gram60_run box26376_14_gram60_left_eq box26376_14_gram60_right_eq box26376_14_gram61_checked box26376_14_gram64_checked

def box26376_14_gram54 : Tree 12 := .split 19 0xb16565b1b16565b13210b16565b15041b16565b1546163416041a1b561b5b16586b165b1ba81 3 11 (-47662356200378) box26376_14_gram55 box26376_14_gram60
theorem box26376_14_gram54_checked : box26376_14_gram54.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram30_right = true :=
  Tree.checkToFrom_split_eq box26376_14_gram54_run box26376_14_gram54_left_eq box26376_14_gram54_right_eq box26376_14_gram55_checked box26376_14_gram60_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
