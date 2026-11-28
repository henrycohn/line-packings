module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17463Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17463Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17463 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17463_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17463Pattern row17463Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box17463_4_start : Option (Grid 12) := box17463_4_startRows.map Grid.ofRows
private theorem box17463_4_start_eq : (some (angleStart row17463Pattern row17463Cuts (207112806300908, 207482242207841))) = box17463_4_start := by decide +kernel

private def box17463_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_4_start.bind (run row17463Orientation.signs 17 0x64baa1822130b6a4321064bab6a4b67443912130321064bab6a4b6a221a86497b287))).map Grid.toRows)
private def box17463_4_gram0_run0 : Option (Grid 12) := box17463_4_gram0_run0Rows.map Grid.ofRows
private theorem box17463_4_gram0_run0_eq : (box17463_4_start.bind (run row17463Orientation.signs 17 0x64baa1822130b6a4321064bab6a4b67443912130321064bab6a4b6a221a86497b287)) = box17463_4_gram0_run0 := by decide +kernel

private theorem box17463_4_gram0_run : box17463_4_start.bind (run row17463Orientation.signs 17 0x64baa1822130b6a4321064bab6a4b67443912130321064bab6a4b6a221a86497b287) = box17463_4_gram0_run0 :=
  box17463_4_gram0_run0_eq

private def box17463_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17463Orientation.signs box17463_4_gram0_run0 0 0 7 10 (-142313925003072) false).map Grid.toRows)
private def box17463_4_gram0_left : Option (Grid 12) := box17463_4_gram0_leftRows.map Grid.ofRows
private theorem box17463_4_gram0_left_eq : splitChild? row17463Orientation.signs box17463_4_gram0_run0 0 0 7 10 (-142313925003072) false = box17463_4_gram0_left := by decide +kernel

private def box17463_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17463Orientation.signs box17463_4_gram0_run0 0 0 7 10 (-142313925003072) true).map Grid.toRows)
private def box17463_4_gram0_right : Option (Grid 12) := box17463_4_gram0_rightRows.map Grid.ofRows
private theorem box17463_4_gram0_right_eq : splitChild? row17463Orientation.signs box17463_4_gram0_run0 0 0 7 10 (-142313925003072) true = box17463_4_gram0_right := by decide +kernel

private def box17463_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_4_gram0_left.bind (run row17463Orientation.signs 18 0x64bab6a4b67464bab9a4b6a4b67464bab6a4b67464bab6a4b67464bab6a4b67464bab674))).map Grid.toRows)
private def box17463_4_gram1_run0 : Option (Grid 12) := box17463_4_gram1_run0Rows.map Grid.ofRows
private theorem box17463_4_gram1_run0_eq : (box17463_4_gram0_left.bind (run row17463Orientation.signs 18 0x64bab6a4b67464bab9a4b6a4b67464bab6a4b67464bab6a4b67464bab6a4b67464bab674)) = box17463_4_gram1_run0 := by decide +kernel

private theorem box17463_4_gram1_run : box17463_4_gram0_left.bind (run row17463Orientation.signs 18 0x64bab6a4b67464bab9a4b6a4b67464bab6a4b67464bab6a4b67464bab6a4b67464bab674) = box17463_4_gram1_run0 :=
  box17463_4_gram1_run0_eq

private def box17463_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17463Orientation.signs box17463_4_gram1_run0 0 0 7 10 (-174898083605457) false).map Grid.toRows)
private def box17463_4_gram1_left : Option (Grid 12) := box17463_4_gram1_leftRows.map Grid.ofRows
private theorem box17463_4_gram1_left_eq : splitChild? row17463Orientation.signs box17463_4_gram1_run0 0 0 7 10 (-174898083605457) false = box17463_4_gram1_left := by decide +kernel

private def box17463_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17463Orientation.signs box17463_4_gram1_run0 0 0 7 10 (-174898083605457) true).map Grid.toRows)
private def box17463_4_gram1_right : Option (Grid 12) := box17463_4_gram1_rightRows.map Grid.ofRows
private theorem box17463_4_gram1_right_eq : splitChild? row17463Orientation.signs box17463_4_gram1_run0 0 0 7 10 (-174898083605457) true = box17463_4_gram1_right := by decide +kernel

private def box17463_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_4_gram1_left.bind (run row17463Orientation.signs 11 0xa98598a2a9649264403164ba42bab6a7b2a7b276a276))).map Grid.toRows)
private def box17463_4_gram2_run0 : Option (Grid 12) := box17463_4_gram2_run0Rows.map Grid.ofRows
private theorem box17463_4_gram2_run0_eq : (box17463_4_gram1_left.bind (run row17463Orientation.signs 11 0xa98598a2a9649264403164ba42bab6a7b2a7b276a276)) = box17463_4_gram2_run0 := by decide +kernel

private theorem box17463_4_gram2_run : box17463_4_gram1_left.bind (run row17463Orientation.signs 11 0xa98598a2a9649264403164ba42bab6a7b2a7b276a276) = box17463_4_gram2_run0 :=
  box17463_4_gram2_run0_eq

private def box17463_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17463Orientation.signs box17463_4_gram2_run0 0 0 7 10 (-191190162906649) false).map Grid.toRows)
private def box17463_4_gram2_left : Option (Grid 12) := box17463_4_gram2_leftRows.map Grid.ofRows
private theorem box17463_4_gram2_left_eq : splitChild? row17463Orientation.signs box17463_4_gram2_run0 0 0 7 10 (-191190162906649) false = box17463_4_gram2_left := by decide +kernel

private def box17463_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17463Orientation.signs box17463_4_gram2_run0 0 0 7 10 (-191190162906649) true).map Grid.toRows)
private def box17463_4_gram2_right : Option (Grid 12) := box17463_4_gram2_rightRows.map Grid.ofRows
private theorem box17463_4_gram2_right_eq : splitChild? row17463Orientation.signs box17463_4_gram2_run0 0 0 7 10 (-191190162906649) true = box17463_4_gram2_right := by decide +kernel

private def box17463_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_4_gram2_left.bind (run row17463Orientation.signs 27 0x918298329132829198212130321021b992a692a5b985a985a5b4b574b964914398a2b5a2432074ba64ba42bab9a7b6a7b2a792a6a276))).map Grid.toRows)
private def box17463_4_gram3_run0 : Option (Grid 12) := box17463_4_gram3_run0Rows.map Grid.ofRows
private theorem box17463_4_gram3_run0_eq : (box17463_4_gram2_left.bind (run row17463Orientation.signs 27 0x918298329132829198212130321021b992a692a5b985a985a5b4b574b964914398a2b5a2432074ba64ba42bab9a7b6a7b2a792a6a276)) = box17463_4_gram3_run0 := by decide +kernel

private theorem box17463_4_gram3_run : box17463_4_gram2_left.bind (run row17463Orientation.signs 27 0x918298329132829198212130321021b992a692a5b985a985a5b4b574b964914398a2b5a2432074ba64ba42bab9a7b6a7b2a792a6a276) = box17463_4_gram3_run0 :=
  box17463_4_gram3_run0_eq

def box17463_4_gram3 : Tree 12 := .close 27 0x918298329132829198212130321021b992a692a5b985a985a5b4b574b964914398a2b5a2432074ba64ba42bab9a7b6a7b2a792a6a276
private theorem box17463_4_gram3_checked : box17463_4_gram3.checkToFrom row17463Orientation.signs (fun _ => false) box17463_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box17463_4_gram3_run (by decide +kernel)

private def box17463_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_4_gram2_right.bind (run row17463Orientation.signs 32 0xb096b983908398a2b0a290a280a2b3828032a0414031b32121304310321021a8b097409797a694a692a6a09682a5a98598b4a5b4b574b964a9647064b983a8b284b2b5a2b382a0414031b321432140212130321074ba64ba42ba21a8b9a7b6a7b2a7a276))).map Grid.toRows)
private def box17463_4_gram4_run0 : Option (Grid 12) := box17463_4_gram4_run0Rows.map Grid.ofRows
private theorem box17463_4_gram4_run0_eq : (box17463_4_gram2_right.bind (run row17463Orientation.signs 32 0xb096b983908398a2b0a290a280a2b3828032a0414031b32121304310321021a8b097409797a694a692a6a09682a5a98598b4a5b4b574b964a9647064b983a8b284b2b5a2b382a0414031b321432140212130321074ba64ba42ba21a8b9a7b6a7b2a7a276)) = box17463_4_gram4_run0 := by decide +kernel

private def box17463_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_4_gram4_run0.bind (run row17463Orientation.signs 18 0xb096b983908398a2b0a290a280a2b3828032a0414031b32121304310321021a8b0974097))).map Grid.toRows)
private def box17463_4_gram4_run32 : Option (Grid 12) := box17463_4_gram4_run32Rows.map Grid.ofRows
private theorem box17463_4_gram4_run32_eq : (box17463_4_gram4_run0.bind (run row17463Orientation.signs 18 0xb096b983908398a2b0a290a280a2b3828032a0414031b32121304310321021a8b0974097)) = box17463_4_gram4_run32 := by decide +kernel

private theorem box17463_4_gram4_run : box17463_4_gram2_right.bind (run row17463Orientation.signs 50 0xb096b983908398a2b0a290a280a2b3828032a0414031b32121304310321021a8b097409797a694a692a6a09682a5a98598b4a5b4b574b964a9647064b983a8b284b2b5a2b382a0414031b321432140212130321074ba64ba42ba21a8b9a7b6a7b2a7a276) = box17463_4_gram4_run32 :=
  run_from_eq row17463Orientation.signs 32 18 0xb096b983908398a2b0a290a280a2b3828032a0414031b32121304310321021a8b097409797a694a692a6a09682a5a98598b4a5b4b574b964a9647064b983a8b284b2b5a2b382a0414031b321432140212130321074ba64ba42ba21a8b9a7b6a7b2a7a276 box17463_4_gram4_run0_eq (box17463_4_gram4_run32_eq)

def box17463_4_gram4 : Tree 12 := .close 50 0xb096b983908398a2b0a290a280a2b3828032a0414031b32121304310321021a8b097409797a694a692a6a09682a5a98598b4a5b4b574b964a9647064b983a8b284b2b5a2b382a0414031b321432140212130321074ba64ba42ba21a8b9a7b6a7b2a7a276
private theorem box17463_4_gram4_checked : box17463_4_gram4.checkToFrom row17463Orientation.signs (fun _ => false) box17463_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box17463_4_gram4_run (by decide +kernel)

def box17463_4_gram2 : Tree 12 := .split 11 0xa98598a2a9649264403164ba42bab6a7b2a7b276a276 7 10 (-191190162906649) box17463_4_gram3 box17463_4_gram4
private theorem box17463_4_gram2_checked : box17463_4_gram2.checkToFrom row17463Orientation.signs (fun _ => false) box17463_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box17463_4_gram2_run box17463_4_gram2_left_eq box17463_4_gram2_right_eq box17463_4_gram3_checked box17463_4_gram4_checked

private def box17463_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_4_gram1_right.bind (run row17463Orientation.signs 32 0x943292b194604360321064ba42ba63b921b994b692b6b9a6b2769276a985a5b4b6a46394a9649764b9839143a8b2b6a2b5a2b3824031b32198a021304320321064ba42ba21a8b27682a5b6a4a964b6a2a0628032a0414031432140212130321064ba42ba21a8b6a7b2a7a276b6a4))).map Grid.toRows)
private def box17463_4_gram5_run0 : Option (Grid 12) := box17463_4_gram5_run0Rows.map Grid.ofRows
private theorem box17463_4_gram5_run0_eq : (box17463_4_gram1_right.bind (run row17463Orientation.signs 32 0x943292b194604360321064ba42ba63b921b994b692b6b9a6b2769276a985a5b4b6a46394a9649764b9839143a8b2b6a2b5a2b3824031b32198a021304320321064ba42ba21a8b27682a5b6a4a964b6a2a0628032a0414031432140212130321064ba42ba21a8b6a7b2a7a276b6a4)) = box17463_4_gram5_run0 := by decide +kernel

private def box17463_4_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_4_gram5_run0.bind (run row17463Orientation.signs 23 0x943292b194604360321064ba42ba63b921b994b692b6b9a6b2769276a985a5b4b6a46394a9649764b9839143a8b2))).map Grid.toRows)
private def box17463_4_gram5_run32 : Option (Grid 12) := box17463_4_gram5_run32Rows.map Grid.ofRows
private theorem box17463_4_gram5_run32_eq : (box17463_4_gram5_run0.bind (run row17463Orientation.signs 23 0x943292b194604360321064ba42ba63b921b994b692b6b9a6b2769276a985a5b4b6a46394a9649764b9839143a8b2)) = box17463_4_gram5_run32 := by decide +kernel

private theorem box17463_4_gram5_run : box17463_4_gram1_right.bind (run row17463Orientation.signs 55 0x943292b194604360321064ba42ba63b921b994b692b6b9a6b2769276a985a5b4b6a46394a9649764b9839143a8b2b6a2b5a2b3824031b32198a021304320321064ba42ba21a8b27682a5b6a4a964b6a2a0628032a0414031432140212130321064ba42ba21a8b6a7b2a7a276b6a4) = box17463_4_gram5_run32 :=
  run_from_eq row17463Orientation.signs 32 23 0x943292b194604360321064ba42ba63b921b994b692b6b9a6b2769276a985a5b4b6a46394a9649764b9839143a8b2b6a2b5a2b3824031b32198a021304320321064ba42ba21a8b27682a5b6a4a964b6a2a0628032a0414031432140212130321064ba42ba21a8b6a7b2a7a276b6a4 box17463_4_gram5_run0_eq (box17463_4_gram5_run32_eq)

def box17463_4_gram5 : Tree 12 := .close 55 0x943292b194604360321064ba42ba63b921b994b692b6b9a6b2769276a985a5b4b6a46394a9649764b9839143a8b2b6a2b5a2b3824031b32198a021304320321064ba42ba21a8b27682a5b6a4a964b6a2a0628032a0414031432140212130321064ba42ba21a8b6a7b2a7a276b6a4
private theorem box17463_4_gram5_checked : box17463_4_gram5.checkToFrom row17463Orientation.signs (fun _ => false) box17463_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box17463_4_gram5_run (by decide +kernel)

def box17463_4_gram1 : Tree 12 := .split 18 0x64bab6a4b67464bab9a4b6a4b67464bab6a4b67464bab6a4b67464bab6a4b67464bab674 7 10 (-174898083605457) box17463_4_gram2 box17463_4_gram5
private theorem box17463_4_gram1_checked : box17463_4_gram1.checkToFrom row17463Orientation.signs (fun _ => false) box17463_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box17463_4_gram1_run box17463_4_gram1_left_eq box17463_4_gram1_right_eq box17463_4_gram2_checked box17463_4_gram5_checked

private def box17463_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_4_gram0_right.bind (run row17463Orientation.signs 6 0xba76b6a464bab6a7a7b6b6a4))).map Grid.toRows)
private def box17463_4_gram6_run0 : Option (Grid 12) := box17463_4_gram6_run0Rows.map Grid.ofRows
private theorem box17463_4_gram6_run0_eq : (box17463_4_gram0_right.bind (run row17463Orientation.signs 6 0xba76b6a464bab6a7a7b6b6a4)) = box17463_4_gram6_run0 := by decide +kernel

private theorem box17463_4_gram6_run : box17463_4_gram0_right.bind (run row17463Orientation.signs 6 0xba76b6a464bab6a7a7b6b6a4) = box17463_4_gram6_run0 :=
  box17463_4_gram6_run0_eq

def box17463_4_gram6 : Tree 12 := .close 6 0xba76b6a464bab6a7a7b6b6a4
private theorem box17463_4_gram6_checked : box17463_4_gram6.checkToFrom row17463Orientation.signs (fun _ => false) box17463_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box17463_4_gram6_run (by decide +kernel)

def box17463_4_gram0 : Tree 12 := .split 17 0x64baa1822130b6a4321064bab6a4b67443912130321064bab6a4b6a221a86497b287 7 10 (-142313925003072) box17463_4_gram1 box17463_4_gram6
private theorem box17463_4_gram0_checked : box17463_4_gram0.checkToFrom row17463Orientation.signs (fun _ => false) box17463_4_start = true :=
  Tree.checkToFrom_split_eq box17463_4_gram0_run box17463_4_gram0_left_eq box17463_4_gram0_right_eq box17463_4_gram1_checked box17463_4_gram6_checked

def box17463_4 : CoherenceTree 12 := .box box17463_4_gram0

theorem box17463_4_checked : box17463_4.withAngles row17463Pattern row17463Orientation.signs row17463Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17463Pattern) (s := row17463Orientation.signs) (cuts := row17463Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box17463_4_gram0)
    box17463_4_start_eq box17463_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
