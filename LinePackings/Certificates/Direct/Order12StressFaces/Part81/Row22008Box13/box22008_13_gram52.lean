module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box13.Bounds

/-! # Gram checks for row 22008 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22008_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram51_left.bind (run row22008Orientation.signs 5 0xb0838091a3b898b391b3))).map Grid.toRows)
private def box22008_13_gram52_run0 : Option (Grid 12) := box22008_13_gram52_run0Rows.map Grid.ofRows
private theorem box22008_13_gram52_run0_eq : (box22008_13_gram51_left.bind (run row22008Orientation.signs 5 0xb0838091a3b898b391b3)) = box22008_13_gram52_run0 := by decide +kernel

private theorem box22008_13_gram52_run : box22008_13_gram51_left.bind (run row22008Orientation.signs 5 0xb0838091a3b898b391b3) = box22008_13_gram52_run0 :=
  box22008_13_gram52_run0_eq

private def box22008_13_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram52_run0 0 0 1 11 (80966205652494) false).map Grid.toRows)
private def box22008_13_gram52_left : Option (Grid 12) := box22008_13_gram52_leftRows.map Grid.ofRows
private theorem box22008_13_gram52_left_eq : splitChild? row22008Orientation.signs box22008_13_gram52_run0 0 0 1 11 (80966205652494) false = box22008_13_gram52_left := by decide +kernel

private def box22008_13_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram52_run0 0 0 1 11 (80966205652494) true).map Grid.toRows)
private def box22008_13_gram52_right : Option (Grid 12) := box22008_13_gram52_rightRows.map Grid.ofRows
private theorem box22008_13_gram52_right_eq : splitChild? row22008Orientation.signs box22008_13_gram52_run0 0 0 1 11 (80966205652494) true = box22008_13_gram52_right := by decide +kernel

private def box22008_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram52_left.bind (run row22008Orientation.signs 1 0xb051))).map Grid.toRows)
private def box22008_13_gram53_run0 : Option (Grid 12) := box22008_13_gram53_run0Rows.map Grid.ofRows
private theorem box22008_13_gram53_run0_eq : (box22008_13_gram52_left.bind (run row22008Orientation.signs 1 0xb051)) = box22008_13_gram53_run0 := by decide +kernel

private theorem box22008_13_gram53_run : box22008_13_gram52_left.bind (run row22008Orientation.signs 1 0xb051) = box22008_13_gram53_run0 :=
  box22008_13_gram53_run0_eq

private def box22008_13_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram53_run0 0 0 3 11 (-125774933677544) false).map Grid.toRows)
private def box22008_13_gram53_left : Option (Grid 12) := box22008_13_gram53_leftRows.map Grid.ofRows
private theorem box22008_13_gram53_left_eq : splitChild? row22008Orientation.signs box22008_13_gram53_run0 0 0 3 11 (-125774933677544) false = box22008_13_gram53_left := by decide +kernel

private def box22008_13_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram53_run0 0 0 3 11 (-125774933677544) true).map Grid.toRows)
private def box22008_13_gram53_right : Option (Grid 12) := box22008_13_gram53_rightRows.map Grid.ofRows
private theorem box22008_13_gram53_right_eq : splitChild? row22008Orientation.signs box22008_13_gram53_run0 0 0 3 11 (-125774933677544) true = box22008_13_gram53_right := by decide +kernel

private def box22008_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram53_left.bind (run row22008Orientation.signs 32 0x926494a392a342a3a24343a2a231432194a0946021303210a2972196a27661a4a19492a3a273a25343a2a7b1a5b14091b78194a0a6909460a640213071203210219661a4a164a06492a3a273a2534091a6906190946021303210a1b871b8a5b3a0b3819391839083a2732153607273b03210a9b8a3b898b3a7b391b380b370b3b083a083215353b180b1b031))).map Grid.toRows)
private def box22008_13_gram54_run0 : Option (Grid 12) := box22008_13_gram54_run0Rows.map Grid.ofRows
private theorem box22008_13_gram54_run0_eq : (box22008_13_gram53_left.bind (run row22008Orientation.signs 32 0x926494a392a342a3a24343a2a231432194a0946021303210a2972196a27661a4a19492a3a273a25343a2a7b1a5b14091b78194a0a6909460a640213071203210219661a4a164a06492a3a273a2534091a6906190946021303210a1b871b8a5b3a0b3819391839083a2732153607273b03210a9b8a3b898b3a7b391b380b370b3b083a083215353b180b1b031)) = box22008_13_gram54_run0 := by decide +kernel

private def box22008_13_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram54_run0.bind (run row22008Orientation.signs 32 0x926494a392a342a3a24343a2a231432194a0946021303210a2972196a27661a4a19492a3a273a25343a2a7b1a5b14091b78194a0a6909460a640213071203210219661a4a164a06492a3a273))).map Grid.toRows)
private def box22008_13_gram54_run32 : Option (Grid 12) := box22008_13_gram54_run32Rows.map Grid.ofRows
private theorem box22008_13_gram54_run32_eq : (box22008_13_gram54_run0.bind (run row22008Orientation.signs 32 0x926494a392a342a3a24343a2a231432194a0946021303210a2972196a27661a4a19492a3a273a25343a2a7b1a5b14091b78194a0a6909460a640213071203210219661a4a164a06492a3a273)) = box22008_13_gram54_run32 := by decide +kernel

private def box22008_13_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram54_run32.bind (run row22008Orientation.signs 6 0x926494a392a342a3a24343a2))).map Grid.toRows)
private def box22008_13_gram54_run64 : Option (Grid 12) := box22008_13_gram54_run64Rows.map Grid.ofRows
private theorem box22008_13_gram54_run64_eq : (box22008_13_gram54_run32.bind (run row22008Orientation.signs 6 0x926494a392a342a3a24343a2)) = box22008_13_gram54_run64 := by decide +kernel

private theorem box22008_13_gram54_run : box22008_13_gram53_left.bind (run row22008Orientation.signs 70 0x926494a392a342a3a24343a2a231432194a0946021303210a2972196a27661a4a19492a3a273a25343a2a7b1a5b14091b78194a0a6909460a640213071203210219661a4a164a06492a3a273a2534091a6906190946021303210a1b871b8a5b3a0b3819391839083a2732153607273b03210a9b8a3b898b3a7b391b380b370b3b083a083215353b180b1b031) = box22008_13_gram54_run64 :=
  run_from_eq row22008Orientation.signs 32 38 0x926494a392a342a3a24343a2a231432194a0946021303210a2972196a27661a4a19492a3a273a25343a2a7b1a5b14091b78194a0a6909460a640213071203210219661a4a164a06492a3a273a2534091a6906190946021303210a1b871b8a5b3a0b3819391839083a2732153607273b03210a9b8a3b898b3a7b391b380b370b3b083a083215353b180b1b031 box22008_13_gram54_run0_eq (run_from_eq row22008Orientation.signs 32 6 0x926494a392a342a3a24343a2a231432194a0946021303210a2972196a27661a4a19492a3a273a25343a2a7b1a5b14091b78194a0a6909460a640213071203210219661a4a164a06492a3a273 box22008_13_gram54_run32_eq (box22008_13_gram54_run64_eq))

def box22008_13_gram54 : Tree 12 := .close 70 0x926494a392a342a3a24343a2a231432194a0946021303210a2972196a27661a4a19492a3a273a25343a2a7b1a5b14091b78194a0a6909460a640213071203210219661a4a164a06492a3a273a2534091a6906190946021303210a1b871b8a5b3a0b3819391839083a2732153607273b03210a9b8a3b898b3a7b391b380b370b3b083a083215353b180b1b031
private theorem box22008_13_gram54_checked : box22008_13_gram54.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram53_left = true :=
  Tree.checkToFrom_close_eq box22008_13_gram54_run (by decide +kernel)

private def box22008_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram53_right.bind (run row22008Orientation.signs 11 0x946091839083a273a3b873b8a798a09898b380b3b083))).map Grid.toRows)
private def box22008_13_gram55_run0 : Option (Grid 12) := box22008_13_gram55_run0Rows.map Grid.ofRows
private theorem box22008_13_gram55_run0_eq : (box22008_13_gram53_right.bind (run row22008Orientation.signs 11 0x946091839083a273a3b873b8a798a09898b380b3b083)) = box22008_13_gram55_run0 := by decide +kernel

private theorem box22008_13_gram55_run : box22008_13_gram53_right.bind (run row22008Orientation.signs 11 0x946091839083a273a3b873b8a798a09898b380b3b083) = box22008_13_gram55_run0 :=
  box22008_13_gram55_run0_eq

private def box22008_13_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram55_run0 0 0 1 11 (75857222282605) false).map Grid.toRows)
private def box22008_13_gram55_left : Option (Grid 12) := box22008_13_gram55_leftRows.map Grid.ofRows
private theorem box22008_13_gram55_left_eq : splitChild? row22008Orientation.signs box22008_13_gram55_run0 0 0 1 11 (75857222282605) false = box22008_13_gram55_left := by decide +kernel

private def box22008_13_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram55_run0 0 0 1 11 (75857222282605) true).map Grid.toRows)
private def box22008_13_gram55_right : Option (Grid 12) := box22008_13_gram55_rightRows.map Grid.ofRows
private theorem box22008_13_gram55_right_eq : splitChild? row22008Orientation.signs box22008_13_gram55_run0 0 0 1 11 (75857222282605) true = box22008_13_gram55_right := by decide +kernel

private theorem box22008_13_gram56_run : box22008_13_gram55_left.bind (run row22008Orientation.signs 0 0x0) = box22008_13_gram55_left :=
  run_from_zero row22008Orientation.signs 0 box22008_13_gram55_left

private def box22008_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram55_left 0 0 3 11 (-121740190886417) false).map Grid.toRows)
private def box22008_13_gram56_left : Option (Grid 12) := box22008_13_gram56_leftRows.map Grid.ofRows
private theorem box22008_13_gram56_left_eq : splitChild? row22008Orientation.signs box22008_13_gram55_left 0 0 3 11 (-121740190886417) false = box22008_13_gram56_left := by decide +kernel

private def box22008_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram55_left 0 0 3 11 (-121740190886417) true).map Grid.toRows)
private def box22008_13_gram56_right : Option (Grid 12) := box22008_13_gram56_rightRows.map Grid.ofRows
private theorem box22008_13_gram56_right_eq : splitChild? row22008Orientation.signs box22008_13_gram55_left 0 0 3 11 (-121740190886417) true = box22008_13_gram56_right := by decide +kernel

private def box22008_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram56_left.bind (run row22008Orientation.signs 32 0x219621b561a4a694926494a3b2a392a342a3a253a24343a2a5b1a2b1b25143219460916021303210a297219661a4a194a16492a3a2534091438194a0a69061909460916021303210a1b8a297219661a4a0b392a3819391839083a273a253a5b14091a69061902130321073b9a9b8a3b8a1b8b7a8a798a9b398b3a1b391b381b3a0b380b3b083215353b1b031))).map Grid.toRows)
private def box22008_13_gram57_run0 : Option (Grid 12) := box22008_13_gram57_run0Rows.map Grid.ofRows
private theorem box22008_13_gram57_run0_eq : (box22008_13_gram56_left.bind (run row22008Orientation.signs 32 0x219621b561a4a694926494a3b2a392a342a3a253a24343a2a5b1a2b1b25143219460916021303210a297219661a4a194a16492a3a2534091438194a0a69061909460916021303210a1b8a297219661a4a0b392a3819391839083a273a253a5b14091a69061902130321073b9a9b8a3b8a1b8b7a8a798a9b398b3a1b391b381b3a0b380b3b083215353b1b031)) = box22008_13_gram57_run0 := by decide +kernel

private def box22008_13_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram57_run0.bind (run row22008Orientation.signs 32 0x219621b561a4a694926494a3b2a392a342a3a253a24343a2a5b1a2b1b25143219460916021303210a297219661a4a194a16492a3a2534091438194a0a69061909460916021303210a1b8a297))).map Grid.toRows)
private def box22008_13_gram57_run32 : Option (Grid 12) := box22008_13_gram57_run32Rows.map Grid.ofRows
private theorem box22008_13_gram57_run32_eq : (box22008_13_gram57_run0.bind (run row22008Orientation.signs 32 0x219621b561a4a694926494a3b2a392a342a3a253a24343a2a5b1a2b1b25143219460916021303210a297219661a4a194a16492a3a2534091438194a0a69061909460916021303210a1b8a297)) = box22008_13_gram57_run32 := by decide +kernel

private def box22008_13_gram57_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram57_run32.bind (run row22008Orientation.signs 6 0x219621b561a4a694926494a3))).map Grid.toRows)
private def box22008_13_gram57_run64 : Option (Grid 12) := box22008_13_gram57_run64Rows.map Grid.ofRows
private theorem box22008_13_gram57_run64_eq : (box22008_13_gram57_run32.bind (run row22008Orientation.signs 6 0x219621b561a4a694926494a3)) = box22008_13_gram57_run64 := by decide +kernel

private theorem box22008_13_gram57_run : box22008_13_gram56_left.bind (run row22008Orientation.signs 70 0x219621b561a4a694926494a3b2a392a342a3a253a24343a2a5b1a2b1b25143219460916021303210a297219661a4a194a16492a3a2534091438194a0a69061909460916021303210a1b8a297219661a4a0b392a3819391839083a273a253a5b14091a69061902130321073b9a9b8a3b8a1b8b7a8a798a9b398b3a1b391b381b3a0b380b3b083215353b1b031) = box22008_13_gram57_run64 :=
  run_from_eq row22008Orientation.signs 32 38 0x219621b561a4a694926494a3b2a392a342a3a253a24343a2a5b1a2b1b25143219460916021303210a297219661a4a194a16492a3a2534091438194a0a69061909460916021303210a1b8a297219661a4a0b392a3819391839083a273a253a5b14091a69061902130321073b9a9b8a3b8a1b8b7a8a798a9b398b3a1b391b381b3a0b380b3b083215353b1b031 box22008_13_gram57_run0_eq (run_from_eq row22008Orientation.signs 32 6 0x219621b561a4a694926494a3b2a392a342a3a253a24343a2a5b1a2b1b25143219460916021303210a297219661a4a194a16492a3a2534091438194a0a69061909460916021303210a1b8a297 box22008_13_gram57_run32_eq (box22008_13_gram57_run64_eq))

def box22008_13_gram57 : Tree 12 := .close 70 0x219621b561a4a694926494a3b2a392a342a3a253a24343a2a5b1a2b1b25143219460916021303210a297219661a4a194a16492a3a2534091438194a0a69061909460916021303210a1b8a297219661a4a0b392a3819391839083a273a253a5b14091a69061902130321073b9a9b8a3b8a1b8b7a8a798a9b398b3a1b391b381b3a0b380b3b083215353b1b031
private theorem box22008_13_gram57_checked : box22008_13_gram57.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram56_left = true :=
  Tree.checkToFrom_close_eq box22008_13_gram57_run (by decide +kernel)

private def box22008_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram56_right.bind (run row22008Orientation.signs 10 0xa164a1b361b0b690a690a1b8a9b381b3a0b3b031))).map Grid.toRows)
private def box22008_13_gram58_run0 : Option (Grid 12) := box22008_13_gram58_run0Rows.map Grid.ofRows
private theorem box22008_13_gram58_run0_eq : (box22008_13_gram56_right.bind (run row22008Orientation.signs 10 0xa164a1b361b0b690a690a1b8a9b381b3a0b3b031)) = box22008_13_gram58_run0 := by decide +kernel

private theorem box22008_13_gram58_run : box22008_13_gram56_right.bind (run row22008Orientation.signs 10 0xa164a1b361b0b690a690a1b8a9b381b3a0b3b031) = box22008_13_gram58_run0 :=
  box22008_13_gram58_run0_eq

def box22008_13_gram58 : Tree 12 := .close 10 0xa164a1b361b0b690a690a1b8a9b381b3a0b3b031
private theorem box22008_13_gram58_checked : box22008_13_gram58.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram56_right = true :=
  Tree.checkToFrom_close_eq box22008_13_gram58_run (by decide +kernel)

def box22008_13_gram56 : Tree 12 := .split 0 0x0 3 11 (-121740190886417) box22008_13_gram57 box22008_13_gram58
private theorem box22008_13_gram56_checked : box22008_13_gram56.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram55_left = true :=
  Tree.checkToFrom_split_eq box22008_13_gram56_run box22008_13_gram56_left_eq box22008_13_gram56_right_eq box22008_13_gram57_checked box22008_13_gram58_checked

private def box22008_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram55_right.bind (run row22008Orientation.signs 8 0x60724091946070b34091b69091b3b031))).map Grid.toRows)
private def box22008_13_gram59_run0 : Option (Grid 12) := box22008_13_gram59_run0Rows.map Grid.ofRows
private theorem box22008_13_gram59_run0_eq : (box22008_13_gram55_right.bind (run row22008Orientation.signs 8 0x60724091946070b34091b69091b3b031)) = box22008_13_gram59_run0 := by decide +kernel

private theorem box22008_13_gram59_run : box22008_13_gram55_right.bind (run row22008Orientation.signs 8 0x60724091946070b34091b69091b3b031) = box22008_13_gram59_run0 :=
  box22008_13_gram59_run0_eq

private def box22008_13_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram59_run0 0 0 3 11 (-121740190886417) false).map Grid.toRows)
private def box22008_13_gram59_left : Option (Grid 12) := box22008_13_gram59_leftRows.map Grid.ofRows
private theorem box22008_13_gram59_left_eq : splitChild? row22008Orientation.signs box22008_13_gram59_run0 0 0 3 11 (-121740190886417) false = box22008_13_gram59_left := by decide +kernel

private def box22008_13_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram59_run0 0 0 3 11 (-121740190886417) true).map Grid.toRows)
private def box22008_13_gram59_right : Option (Grid 12) := box22008_13_gram59_rightRows.map Grid.ofRows
private theorem box22008_13_gram59_right_eq : splitChild? row22008Orientation.signs box22008_13_gram59_run0 0 0 3 11 (-121740190886417) true = box22008_13_gram59_right := by decide +kernel

private def box22008_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram59_left.bind (run row22008Orientation.signs 32 0xb064b4a3b0a3a04343a2a2b1b4a14091b251432194a0b690946021303210219661a4a19492a391839083a273a253a5b1409173b0a6906190946021303210a9b8a3b8a1b898b3a1b391b381b3a0b380b3b083215353b14091b0319460))).map Grid.toRows)
private def box22008_13_gram60_run0 : Option (Grid 12) := box22008_13_gram60_run0Rows.map Grid.ofRows
private theorem box22008_13_gram60_run0_eq : (box22008_13_gram59_left.bind (run row22008Orientation.signs 32 0xb064b4a3b0a3a04343a2a2b1b4a14091b251432194a0b690946021303210219661a4a19492a391839083a273a253a5b1409173b0a6906190946021303210a9b8a3b8a1b898b3a1b391b381b3a0b380b3b083215353b14091b0319460)) = box22008_13_gram60_run0 := by decide +kernel

private def box22008_13_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram60_run0.bind (run row22008Orientation.signs 14 0xb064b4a3b0a3a04343a2a2b1b4a14091b251432194a0b69094602130))).map Grid.toRows)
private def box22008_13_gram60_run32 : Option (Grid 12) := box22008_13_gram60_run32Rows.map Grid.ofRows
private theorem box22008_13_gram60_run32_eq : (box22008_13_gram60_run0.bind (run row22008Orientation.signs 14 0xb064b4a3b0a3a04343a2a2b1b4a14091b251432194a0b69094602130)) = box22008_13_gram60_run32 := by decide +kernel

private theorem box22008_13_gram60_run : box22008_13_gram59_left.bind (run row22008Orientation.signs 46 0xb064b4a3b0a3a04343a2a2b1b4a14091b251432194a0b690946021303210219661a4a19492a391839083a273a253a5b1409173b0a6906190946021303210a9b8a3b8a1b898b3a1b391b381b3a0b380b3b083215353b14091b0319460) = box22008_13_gram60_run32 :=
  run_from_eq row22008Orientation.signs 32 14 0xb064b4a3b0a3a04343a2a2b1b4a14091b251432194a0b690946021303210219661a4a19492a391839083a273a253a5b1409173b0a6906190946021303210a9b8a3b8a1b898b3a1b391b381b3a0b380b3b083215353b14091b0319460 box22008_13_gram60_run0_eq (box22008_13_gram60_run32_eq)

def box22008_13_gram60 : Tree 12 := .close 46 0xb064b4a3b0a3a04343a2a2b1b4a14091b251432194a0b690946021303210219661a4a19492a391839083a273a253a5b1409173b0a6906190946021303210a9b8a3b8a1b898b3a1b391b381b3a0b380b3b083215353b14091b0319460
private theorem box22008_13_gram60_checked : box22008_13_gram60.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram59_left = true :=
  Tree.checkToFrom_close_eq box22008_13_gram60_run (by decide +kernel)

private def box22008_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram59_right.bind (run row22008Orientation.signs 32 0x43212130321043a94296219694a392a3a24343a2432194a0946021303210219661a4a09492a3a25343a2a5b1409194a0a6906190946021303210a1b82196a27661a4a094a1b3a0b392a3a693819391839083a273a2536372a5b14091a690946073b963b9a9b8a3b873b8a1b8b7a8a798a9b398b391b381b3a0b3b08340919460))).map Grid.toRows)
private def box22008_13_gram61_run0 : Option (Grid 12) := box22008_13_gram61_run0Rows.map Grid.ofRows
private theorem box22008_13_gram61_run0_eq : (box22008_13_gram59_right.bind (run row22008Orientation.signs 32 0x43212130321043a94296219694a392a3a24343a2432194a0946021303210219661a4a09492a3a25343a2a5b1409194a0a6906190946021303210a1b82196a27661a4a094a1b3a0b392a3a693819391839083a273a2536372a5b14091a690946073b963b9a9b8a3b873b8a1b8b7a8a798a9b398b391b381b3a0b3b08340919460)) = box22008_13_gram61_run0 := by decide +kernel

private def box22008_13_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram61_run0.bind (run row22008Orientation.signs 32 0x43212130321043a94296219694a392a3a24343a2432194a0946021303210219661a4a09492a3a25343a2a5b1409194a0a6906190946021303210a1b82196a276))).map Grid.toRows)
private def box22008_13_gram61_run32 : Option (Grid 12) := box22008_13_gram61_run32Rows.map Grid.ofRows
private theorem box22008_13_gram61_run32_eq : (box22008_13_gram61_run0.bind (run row22008Orientation.signs 32 0x43212130321043a94296219694a392a3a24343a2432194a0946021303210219661a4a09492a3a25343a2a5b1409194a0a6906190946021303210a1b82196a276)) = box22008_13_gram61_run32 := by decide +kernel

private theorem box22008_13_gram61_run : box22008_13_gram59_right.bind (run row22008Orientation.signs 64 0x43212130321043a94296219694a392a3a24343a2432194a0946021303210219661a4a09492a3a25343a2a5b1409194a0a6906190946021303210a1b82196a27661a4a094a1b3a0b392a3a693819391839083a273a2536372a5b14091a690946073b963b9a9b8a3b873b8a1b8b7a8a798a9b398b391b381b3a0b3b08340919460) = box22008_13_gram61_run32 :=
  run_from_eq row22008Orientation.signs 32 32 0x43212130321043a94296219694a392a3a24343a2432194a0946021303210219661a4a09492a3a25343a2a5b1409194a0a6906190946021303210a1b82196a27661a4a094a1b3a0b392a3a693819391839083a273a2536372a5b14091a690946073b963b9a9b8a3b873b8a1b8b7a8a798a9b398b391b381b3a0b3b08340919460 box22008_13_gram61_run0_eq (box22008_13_gram61_run32_eq)

def box22008_13_gram61 : Tree 12 := .close 64 0x43212130321043a94296219694a392a3a24343a2432194a0946021303210219661a4a09492a3a25343a2a5b1409194a0a6906190946021303210a1b82196a27661a4a094a1b3a0b392a3a693819391839083a273a2536372a5b14091a690946073b963b9a9b8a3b873b8a1b8b7a8a798a9b398b391b381b3a0b3b08340919460
private theorem box22008_13_gram61_checked : box22008_13_gram61.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram59_right = true :=
  Tree.checkToFrom_close_eq box22008_13_gram61_run (by decide +kernel)

def box22008_13_gram59 : Tree 12 := .split 8 0x60724091946070b34091b69091b3b031 3 11 (-121740190886417) box22008_13_gram60 box22008_13_gram61
private theorem box22008_13_gram59_checked : box22008_13_gram59.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram55_right = true :=
  Tree.checkToFrom_split_eq box22008_13_gram59_run box22008_13_gram59_left_eq box22008_13_gram59_right_eq box22008_13_gram60_checked box22008_13_gram61_checked

def box22008_13_gram55 : Tree 12 := .split 11 0x946091839083a273a3b873b8a798a09898b380b3b083 1 11 (75857222282605) box22008_13_gram56 box22008_13_gram59
private theorem box22008_13_gram55_checked : box22008_13_gram55.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram53_right = true :=
  Tree.checkToFrom_split_eq box22008_13_gram55_run box22008_13_gram55_left_eq box22008_13_gram55_right_eq box22008_13_gram56_checked box22008_13_gram59_checked

def box22008_13_gram53 : Tree 12 := .split 1 0xb051 3 11 (-125774933677544) box22008_13_gram54 box22008_13_gram55
private theorem box22008_13_gram53_checked : box22008_13_gram53.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram52_left = true :=
  Tree.checkToFrom_split_eq box22008_13_gram53_run box22008_13_gram53_left_eq box22008_13_gram53_right_eq box22008_13_gram54_checked box22008_13_gram55_checked

private def box22008_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram52_right.bind (run row22008Orientation.signs 22 0x21303210215360725371213032102130321070b390832153a7b173b13210a09871b571b380b3215353b1b031))).map Grid.toRows)
private def box22008_13_gram62_run0 : Option (Grid 12) := box22008_13_gram62_run0Rows.map Grid.ofRows
private theorem box22008_13_gram62_run0_eq : (box22008_13_gram52_right.bind (run row22008Orientation.signs 22 0x21303210215360725371213032102130321070b390832153a7b173b13210a09871b571b380b3215353b1b031)) = box22008_13_gram62_run0 := by decide +kernel

private theorem box22008_13_gram62_run : box22008_13_gram52_right.bind (run row22008Orientation.signs 22 0x21303210215360725371213032102130321070b390832153a7b173b13210a09871b571b380b3215353b1b031) = box22008_13_gram62_run0 :=
  box22008_13_gram62_run0_eq

private def box22008_13_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram62_run0 0 0 3 11 (-125774933677544) false).map Grid.toRows)
private def box22008_13_gram62_left : Option (Grid 12) := box22008_13_gram62_leftRows.map Grid.ofRows
private theorem box22008_13_gram62_left_eq : splitChild? row22008Orientation.signs box22008_13_gram62_run0 0 0 3 11 (-125774933677544) false = box22008_13_gram62_left := by decide +kernel

private def box22008_13_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram62_run0 0 0 3 11 (-125774933677544) true).map Grid.toRows)
private def box22008_13_gram62_right : Option (Grid 12) := box22008_13_gram62_rightRows.map Grid.ofRows
private theorem box22008_13_gram62_right_eq : splitChild? row22008Orientation.signs box22008_13_gram62_run0 0 0 3 11 (-125774933677544) true = box22008_13_gram62_right := by decide +kernel

private def box22008_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram62_left.bind (run row22008Orientation.signs 1 0xb031))).map Grid.toRows)
private def box22008_13_gram63_run0 : Option (Grid 12) := box22008_13_gram63_run0Rows.map Grid.ofRows
private theorem box22008_13_gram63_run0_eq : (box22008_13_gram62_left.bind (run row22008Orientation.signs 1 0xb031)) = box22008_13_gram63_run0 := by decide +kernel

private theorem box22008_13_gram63_run : box22008_13_gram62_left.bind (run row22008Orientation.signs 1 0xb031) = box22008_13_gram63_run0 :=
  box22008_13_gram63_run0_eq

def box22008_13_gram63 : Tree 12 := .close 1 0xb031
private theorem box22008_13_gram63_checked : box22008_13_gram63.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram62_left = true :=
  Tree.checkToFrom_close_eq box22008_13_gram63_run (by decide +kernel)

private def box22008_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram62_right.bind (run row22008Orientation.signs 32 0xb261b251219621b561a4b2a392a3a253a243a14343a26172a5b14321a69021303210219661a4a16492a39183a273a25361726072a5b173b1b78143815371b690a69021303210219661a4a1b371b3a0b370b392a3819391839083a273a2536072a5b173b1b781a69021303210a9b8a3b873b898b3a5b3a1b391b381b3a0b370b3b083a273215373b121303210))).map Grid.toRows)
private def box22008_13_gram64_run0 : Option (Grid 12) := box22008_13_gram64_run0Rows.map Grid.ofRows
private theorem box22008_13_gram64_run0_eq : (box22008_13_gram62_right.bind (run row22008Orientation.signs 32 0xb261b251219621b561a4b2a392a3a253a243a14343a26172a5b14321a69021303210219661a4a16492a39183a273a25361726072a5b173b1b78143815371b690a69021303210219661a4a1b371b3a0b370b392a3819391839083a273a2536072a5b173b1b781a69021303210a9b8a3b873b898b3a5b3a1b391b381b3a0b370b3b083a273215373b121303210)) = box22008_13_gram64_run0 := by decide +kernel

private def box22008_13_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram64_run0.bind (run row22008Orientation.signs 32 0xb261b251219621b561a4b2a392a3a253a243a14343a26172a5b14321a69021303210219661a4a16492a39183a273a25361726072a5b173b1b78143815371b690a69021303210219661a4a1b3))).map Grid.toRows)
private def box22008_13_gram64_run32 : Option (Grid 12) := box22008_13_gram64_run32Rows.map Grid.ofRows
private theorem box22008_13_gram64_run32_eq : (box22008_13_gram64_run0.bind (run row22008Orientation.signs 32 0xb261b251219621b561a4b2a392a3a253a243a14343a26172a5b14321a69021303210219661a4a16492a39183a273a25361726072a5b173b1b78143815371b690a69021303210219661a4a1b3)) = box22008_13_gram64_run32 := by decide +kernel

private def box22008_13_gram64_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram64_run32.bind (run row22008Orientation.signs 6 0xb261b251219621b561a4b2a3))).map Grid.toRows)
private def box22008_13_gram64_run64 : Option (Grid 12) := box22008_13_gram64_run64Rows.map Grid.ofRows
private theorem box22008_13_gram64_run64_eq : (box22008_13_gram64_run32.bind (run row22008Orientation.signs 6 0xb261b251219621b561a4b2a3)) = box22008_13_gram64_run64 := by decide +kernel

private theorem box22008_13_gram64_run : box22008_13_gram62_right.bind (run row22008Orientation.signs 70 0xb261b251219621b561a4b2a392a3a253a243a14343a26172a5b14321a69021303210219661a4a16492a39183a273a25361726072a5b173b1b78143815371b690a69021303210219661a4a1b371b3a0b370b392a3819391839083a273a2536072a5b173b1b781a69021303210a9b8a3b873b898b3a5b3a1b391b381b3a0b370b3b083a273215373b121303210) = box22008_13_gram64_run64 :=
  run_from_eq row22008Orientation.signs 32 38 0xb261b251219621b561a4b2a392a3a253a243a14343a26172a5b14321a69021303210219661a4a16492a39183a273a25361726072a5b173b1b78143815371b690a69021303210219661a4a1b371b3a0b370b392a3819391839083a273a2536072a5b173b1b781a69021303210a9b8a3b873b898b3a5b3a1b391b381b3a0b370b3b083a273215373b121303210 box22008_13_gram64_run0_eq (run_from_eq row22008Orientation.signs 32 6 0xb261b251219621b561a4b2a392a3a253a243a14343a26172a5b14321a69021303210219661a4a16492a39183a273a25361726072a5b173b1b78143815371b690a69021303210219661a4a1b3 box22008_13_gram64_run32_eq (box22008_13_gram64_run64_eq))

def box22008_13_gram64 : Tree 12 := .close 70 0xb261b251219621b561a4b2a392a3a253a243a14343a26172a5b14321a69021303210219661a4a16492a39183a273a25361726072a5b173b1b78143815371b690a69021303210219661a4a1b371b3a0b370b392a3819391839083a273a2536072a5b173b1b781a69021303210a9b8a3b873b898b3a5b3a1b391b381b3a0b370b3b083a273215373b121303210
private theorem box22008_13_gram64_checked : box22008_13_gram64.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram62_right = true :=
  Tree.checkToFrom_close_eq box22008_13_gram64_run (by decide +kernel)

def box22008_13_gram62 : Tree 12 := .split 22 0x21303210215360725371213032102130321070b390832153a7b173b13210a09871b571b380b3215353b1b031 3 11 (-125774933677544) box22008_13_gram63 box22008_13_gram64
private theorem box22008_13_gram62_checked : box22008_13_gram62.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram52_right = true :=
  Tree.checkToFrom_split_eq box22008_13_gram62_run box22008_13_gram62_left_eq box22008_13_gram62_right_eq box22008_13_gram63_checked box22008_13_gram64_checked

def box22008_13_gram52 : Tree 12 := .split 5 0xb0838091a3b898b391b3 1 11 (80966205652494) box22008_13_gram53 box22008_13_gram62
theorem box22008_13_gram52_checked : box22008_13_gram52.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram51_left = true :=
  Tree.checkToFrom_split_eq box22008_13_gram52_run box22008_13_gram52_left_eq box22008_13_gram52_right_eq box22008_13_gram53_checked box22008_13_gram62_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
