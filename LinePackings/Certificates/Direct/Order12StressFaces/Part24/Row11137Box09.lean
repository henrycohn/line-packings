module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11137Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11137Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11137 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11137_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11137Pattern row11137Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box11137_9_start : Option (Grid 12) := box11137_9_startRows.map Grid.ofRows
private theorem box11137_9_start_eq : (some (angleStart row11137Pattern row11137Cuts (207112806300908, 207482242207841))) = box11137_9_start := by decide +kernel

private def box11137_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_9_start.bind (run row11137Orientation.signs 12 0x95b793a753a7ba9782a4b38493846384a083a14251424021))).map Grid.toRows)
private def box11137_9_gram0_run0 : Option (Grid 12) := box11137_9_gram0_run0Rows.map Grid.ofRows
private theorem box11137_9_gram0_run0_eq : (box11137_9_start.bind (run row11137Orientation.signs 12 0x95b793a753a7ba9782a4b38493846384a083a14251424021)) = box11137_9_gram0_run0 := by decide +kernel

private theorem box11137_9_gram0_run : box11137_9_start.bind (run row11137Orientation.signs 12 0x95b793a753a7ba9782a4b38493846384a083a14251424021) = box11137_9_gram0_run0 :=
  box11137_9_gram0_run0_eq

private def box11137_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_9_gram0_run0 0 0 1 10 (100652043943167) false).map Grid.toRows)
private def box11137_9_gram0_left : Option (Grid 12) := box11137_9_gram0_leftRows.map Grid.ofRows
private theorem box11137_9_gram0_left_eq : splitChild? row11137Orientation.signs box11137_9_gram0_run0 0 0 1 10 (100652043943167) false = box11137_9_gram0_left := by decide +kernel

private def box11137_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_9_gram0_run0 0 0 1 10 (100652043943167) true).map Grid.toRows)
private def box11137_9_gram0_right : Option (Grid 12) := box11137_9_gram0_rightRows.map Grid.ofRows
private theorem box11137_9_gram0_right_eq : splitChild? row11137Orientation.signs box11137_9_gram0_run0 0 0 1 10 (100652043943167) true = box11137_9_gram0_right := by decide +kernel

private def box11137_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_9_gram0_left.bind (run row11137Orientation.signs 32 0x321032a632762176a2b572b5ba937183ba43814393a143a1a671b2717261a64121a075a9b3a8b39895b793a763a7ba97b197a2b5b295b17561a4a9649864a16497a371839243814393a14381a671a641a031321093a791a7ba97519761a4a964a183718381434381a6418431a16481a38143a67181a771a361a4a164a671438621a471a3))).map Grid.toRows)
private def box11137_9_gram1_run0 : Option (Grid 12) := box11137_9_gram1_run0Rows.map Grid.ofRows
private theorem box11137_9_gram1_run0_eq : (box11137_9_gram0_left.bind (run row11137Orientation.signs 32 0x321032a632762176a2b572b5ba937183ba43814393a143a1a671b2717261a64121a075a9b3a8b39895b793a763a7ba97b197a2b5b295b17561a4a9649864a16497a371839243814393a14381a671a641a031321093a791a7ba97519761a4a964a183718381434381a6418431a16481a38143a67181a771a361a4a164a671438621a471a3)) = box11137_9_gram1_run0 := by decide +kernel

private def box11137_9_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_9_gram1_run0.bind (run row11137Orientation.signs 32 0x321032a632762176a2b572b5ba937183ba43814393a143a1a671b2717261a64121a075a9b3a8b39895b793a763a7ba97b197a2b5b295b17561a4a9649864a16497a37183))).map Grid.toRows)
private def box11137_9_gram1_run32 : Option (Grid 12) := box11137_9_gram1_run32Rows.map Grid.ofRows
private theorem box11137_9_gram1_run32_eq : (box11137_9_gram1_run0.bind (run row11137Orientation.signs 32 0x321032a632762176a2b572b5ba937183ba43814393a143a1a671b2717261a64121a075a9b3a8b39895b793a763a7ba97b197a2b5b295b17561a4a9649864a16497a37183)) = box11137_9_gram1_run32 := by decide +kernel

private def box11137_9_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_9_gram1_run32.bind (run row11137Orientation.signs 2 0x321032a6))).map Grid.toRows)
private def box11137_9_gram1_run64 : Option (Grid 12) := box11137_9_gram1_run64Rows.map Grid.ofRows
private theorem box11137_9_gram1_run64_eq : (box11137_9_gram1_run32.bind (run row11137Orientation.signs 2 0x321032a6)) = box11137_9_gram1_run64 := by decide +kernel

private theorem box11137_9_gram1_run : box11137_9_gram0_left.bind (run row11137Orientation.signs 66 0x321032a632762176a2b572b5ba937183ba43814393a143a1a671b2717261a64121a075a9b3a8b39895b793a763a7ba97b197a2b5b295b17561a4a9649864a16497a371839243814393a14381a671a641a031321093a791a7ba97519761a4a964a183718381434381a6418431a16481a38143a67181a771a361a4a164a671438621a471a3) = box11137_9_gram1_run64 :=
  run_from_eq row11137Orientation.signs 32 34 0x321032a632762176a2b572b5ba937183ba43814393a143a1a671b2717261a64121a075a9b3a8b39895b793a763a7ba97b197a2b5b295b17561a4a9649864a16497a371839243814393a14381a671a641a031321093a791a7ba97519761a4a964a183718381434381a6418431a16481a38143a67181a771a361a4a164a671438621a471a3 box11137_9_gram1_run0_eq (run_from_eq row11137Orientation.signs 32 2 0x321032a632762176a2b572b5ba937183ba43814393a143a1a671b2717261a64121a075a9b3a8b39895b793a763a7ba97b197a2b5b295b17561a4a9649864a16497a37183 box11137_9_gram1_run32_eq (box11137_9_gram1_run64_eq))

def box11137_9_gram1 : Tree 12 := .close 66 0x321032a632762176a2b572b5ba937183ba43814393a143a1a671b2717261a64121a075a9b3a8b39895b793a763a7ba97b197a2b5b295b17561a4a9649864a16497a371839243814393a14381a671a641a031321093a791a7ba97519761a4a964a183718381434381a6418431a16481a38143a67181a771a361a4a164a671438621a471a3
private theorem box11137_9_gram1_checked : box11137_9_gram1.checkToFrom row11137Orientation.signs (fun _ => false) box11137_9_gram0_left = true :=
  Tree.checkToFrom_close_eq box11137_9_gram1_run (by decide +kernel)

private def box11137_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_9_gram0_right.bind (run row11137Orientation.signs 3 0x9041408181a3))).map Grid.toRows)
private def box11137_9_gram2_run0 : Option (Grid 12) := box11137_9_gram2_run0Rows.map Grid.ofRows
private theorem box11137_9_gram2_run0_eq : (box11137_9_gram0_right.bind (run row11137Orientation.signs 3 0x9041408181a3)) = box11137_9_gram2_run0 := by decide +kernel

private theorem box11137_9_gram2_run : box11137_9_gram0_right.bind (run row11137Orientation.signs 3 0x9041408181a3) = box11137_9_gram2_run0 :=
  box11137_9_gram2_run0_eq

private def box11137_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_9_gram2_run0 0 0 1 10 (133459101712014) false).map Grid.toRows)
private def box11137_9_gram2_left : Option (Grid 12) := box11137_9_gram2_leftRows.map Grid.ofRows
private theorem box11137_9_gram2_left_eq : splitChild? row11137Orientation.signs box11137_9_gram2_run0 0 0 1 10 (133459101712014) false = box11137_9_gram2_left := by decide +kernel

private def box11137_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_9_gram2_run0 0 0 1 10 (133459101712014) true).map Grid.toRows)
private def box11137_9_gram2_right : Option (Grid 12) := box11137_9_gram2_rightRows.map Grid.ofRows
private theorem box11137_9_gram2_right_eq : splitChild? row11137Orientation.signs box11137_9_gram2_run0 0 0 1 10 (133459101712014) true = box11137_9_gram2_right := by decide +kernel

private theorem box11137_9_gram3_run : box11137_9_gram2_left.bind (run row11137Orientation.signs 0 0x0) = box11137_9_gram2_left :=
  run_from_zero row11137Orientation.signs 0 box11137_9_gram2_left

private def box11137_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_9_gram2_left 0 0 1 10 (117055572827590) false).map Grid.toRows)
private def box11137_9_gram3_left : Option (Grid 12) := box11137_9_gram3_leftRows.map Grid.ofRows
private theorem box11137_9_gram3_left_eq : splitChild? row11137Orientation.signs box11137_9_gram2_left 0 0 1 10 (117055572827590) false = box11137_9_gram3_left := by decide +kernel

private def box11137_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_9_gram2_left 0 0 1 10 (117055572827590) true).map Grid.toRows)
private def box11137_9_gram3_right : Option (Grid 12) := box11137_9_gram3_rightRows.map Grid.ofRows
private theorem box11137_9_gram3_right_eq : splitChild? row11137Orientation.signs box11137_9_gram2_left 0 0 1 10 (117055572827590) true = box11137_9_gram3_right := by decide +kernel

private def box11137_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_9_gram3_left.bind (run row11137Orientation.signs 32 0x7210217672b5b7817081b271726121a0a25075a950a995b7b197b175b184a964976474a381a343a190a1a67151a07480431091a781a75197509771a390a370a340a1a031))).map Grid.toRows)
private def box11137_9_gram4_run0 : Option (Grid 12) := box11137_9_gram4_run0Rows.map Grid.ofRows
private theorem box11137_9_gram4_run0_eq : (box11137_9_gram3_left.bind (run row11137Orientation.signs 32 0x7210217672b5b7817081b271726121a0a25075a950a995b7b197b175b184a964976474a381a343a190a1a67151a07480431091a781a75197509771a390a370a340a1a031)) = box11137_9_gram4_run0 := by decide +kernel

private def box11137_9_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_9_gram4_run0.bind (run row11137Orientation.signs 2 0x72102176))).map Grid.toRows)
private def box11137_9_gram4_run32 : Option (Grid 12) := box11137_9_gram4_run32Rows.map Grid.ofRows
private theorem box11137_9_gram4_run32_eq : (box11137_9_gram4_run0.bind (run row11137Orientation.signs 2 0x72102176)) = box11137_9_gram4_run32 := by decide +kernel

private theorem box11137_9_gram4_run : box11137_9_gram3_left.bind (run row11137Orientation.signs 34 0x7210217672b5b7817081b271726121a0a25075a950a995b7b197b175b184a964976474a381a343a190a1a67151a07480431091a781a75197509771a390a370a340a1a031) = box11137_9_gram4_run32 :=
  run_from_eq row11137Orientation.signs 32 2 0x7210217672b5b7817081b271726121a0a25075a950a995b7b197b175b184a964976474a381a343a190a1a67151a07480431091a781a75197509771a390a370a340a1a031 box11137_9_gram4_run0_eq (box11137_9_gram4_run32_eq)

def box11137_9_gram4 : Tree 12 := .close 34 0x7210217672b5b7817081b271726121a0a25075a950a995b7b197b175b184a964976474a381a343a190a1a67151a07480431091a781a75197509771a390a370a340a1a031
private theorem box11137_9_gram4_checked : box11137_9_gram4.checkToFrom row11137Orientation.signs (fun _ => false) box11137_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box11137_9_gram4_run (by decide +kernel)

private def box11137_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_9_gram3_right.bind (run row11137Orientation.signs 5 0x3210708181a365a1a671))).map Grid.toRows)
private def box11137_9_gram5_run0 : Option (Grid 12) := box11137_9_gram5_run0Rows.map Grid.ofRows
private theorem box11137_9_gram5_run0_eq : (box11137_9_gram3_right.bind (run row11137Orientation.signs 5 0x3210708181a365a1a671)) = box11137_9_gram5_run0 := by decide +kernel

private theorem box11137_9_gram5_run : box11137_9_gram3_right.bind (run row11137Orientation.signs 5 0x3210708181a365a1a671) = box11137_9_gram5_run0 :=
  box11137_9_gram5_run0_eq

private def box11137_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_9_gram5_run0 0 0 1 10 (125257337269802) false).map Grid.toRows)
private def box11137_9_gram5_left : Option (Grid 12) := box11137_9_gram5_leftRows.map Grid.ofRows
private theorem box11137_9_gram5_left_eq : splitChild? row11137Orientation.signs box11137_9_gram5_run0 0 0 1 10 (125257337269802) false = box11137_9_gram5_left := by decide +kernel

private def box11137_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_9_gram5_run0 0 0 1 10 (125257337269802) true).map Grid.toRows)
private def box11137_9_gram5_right : Option (Grid 12) := box11137_9_gram5_rightRows.map Grid.ofRows
private theorem box11137_9_gram5_right_eq : splitChild? row11137Orientation.signs box11137_9_gram5_run0 0 0 1 10 (125257337269802) true = box11137_9_gram5_right := by decide +kernel

private def box11137_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_9_gram5_left.bind (run row11137Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box11137_9_gram6_run0 : Option (Grid 12) := box11137_9_gram6_run0Rows.map Grid.ofRows
private theorem box11137_9_gram6_run0_eq : (box11137_9_gram5_left.bind (run row11137Orientation.signs 1 0x91a4)) = box11137_9_gram6_run0 := by decide +kernel

private theorem box11137_9_gram6_run : box11137_9_gram5_left.bind (run row11137Orientation.signs 1 0x91a4) = box11137_9_gram6_run0 :=
  box11137_9_gram6_run0_eq

private def box11137_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_9_gram6_run0 0 0 1 10 (121156455048696) false).map Grid.toRows)
private def box11137_9_gram6_left : Option (Grid 12) := box11137_9_gram6_leftRows.map Grid.ofRows
private theorem box11137_9_gram6_left_eq : splitChild? row11137Orientation.signs box11137_9_gram6_run0 0 0 1 10 (121156455048696) false = box11137_9_gram6_left := by decide +kernel

private def box11137_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_9_gram6_run0 0 0 1 10 (121156455048696) true).map Grid.toRows)
private def box11137_9_gram6_right : Option (Grid 12) := box11137_9_gram6_rightRows.map Grid.ofRows
private theorem box11137_9_gram6_right_eq : splitChild? row11137Orientation.signs box11137_9_gram6_run0 0 0 1 10 (121156455048696) true = box11137_9_gram6_right := by decide +kernel

private def box11137_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_9_gram6_left.bind (run row11137Orientation.signs 15 0x6052504254a160a150a1a671657151a050a9519771a390a390a140a1a031))).map Grid.toRows)
private def box11137_9_gram7_run0 : Option (Grid 12) := box11137_9_gram7_run0Rows.map Grid.ofRows
private theorem box11137_9_gram7_run0_eq : (box11137_9_gram6_left.bind (run row11137Orientation.signs 15 0x6052504254a160a150a1a671657151a050a9519771a390a390a140a1a031)) = box11137_9_gram7_run0 := by decide +kernel

private theorem box11137_9_gram7_run : box11137_9_gram6_left.bind (run row11137Orientation.signs 15 0x6052504254a160a150a1a671657151a050a9519771a390a390a140a1a031) = box11137_9_gram7_run0 :=
  box11137_9_gram7_run0_eq

def box11137_9_gram7 : Tree 12 := .close 15 0x6052504254a160a150a1a671657151a050a9519771a390a390a140a1a031
private theorem box11137_9_gram7_checked : box11137_9_gram7.checkToFrom row11137Orientation.signs (fun _ => false) box11137_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box11137_9_gram7_run (by decide +kernel)

private def box11137_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_9_gram6_right.bind (run row11137Orientation.signs 6 0x4081824081a351a340a1a031))).map Grid.toRows)
private def box11137_9_gram8_run0 : Option (Grid 12) := box11137_9_gram8_run0Rows.map Grid.ofRows
private theorem box11137_9_gram8_run0_eq : (box11137_9_gram6_right.bind (run row11137Orientation.signs 6 0x4081824081a351a340a1a031)) = box11137_9_gram8_run0 := by decide +kernel

private theorem box11137_9_gram8_run : box11137_9_gram6_right.bind (run row11137Orientation.signs 6 0x4081824081a351a340a1a031) = box11137_9_gram8_run0 :=
  box11137_9_gram8_run0_eq

private def box11137_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_9_gram8_run0 0 0 1 10 (123206896159249) false).map Grid.toRows)
private def box11137_9_gram8_left : Option (Grid 12) := box11137_9_gram8_leftRows.map Grid.ofRows
private theorem box11137_9_gram8_left_eq : splitChild? row11137Orientation.signs box11137_9_gram8_run0 0 0 1 10 (123206896159249) false = box11137_9_gram8_left := by decide +kernel

private def box11137_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_9_gram8_run0 0 0 1 10 (123206896159249) true).map Grid.toRows)
private def box11137_9_gram8_right : Option (Grid 12) := box11137_9_gram8_rightRows.map Grid.ofRows
private theorem box11137_9_gram8_right_eq : splitChild? row11137Orientation.signs box11137_9_gram8_run0 0 0 1 10 (123206896159249) true = box11137_9_gram8_right := by decide +kernel

private def box11137_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_9_gram8_left.bind (run row11137Orientation.signs 3 0x916461a4a671))).map Grid.toRows)
private def box11137_9_gram9_run0 : Option (Grid 12) := box11137_9_gram9_run0Rows.map Grid.ofRows
private theorem box11137_9_gram9_run0_eq : (box11137_9_gram8_left.bind (run row11137Orientation.signs 3 0x916461a4a671)) = box11137_9_gram9_run0 := by decide +kernel

private theorem box11137_9_gram9_run : box11137_9_gram8_left.bind (run row11137Orientation.signs 3 0x916461a4a671) = box11137_9_gram9_run0 :=
  box11137_9_gram9_run0_eq

private def box11137_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_9_gram9_run0 0 0 0 10 (22146502453412) false).map Grid.toRows)
private def box11137_9_gram9_left : Option (Grid 12) := box11137_9_gram9_leftRows.map Grid.ofRows
private theorem box11137_9_gram9_left_eq : splitChild? row11137Orientation.signs box11137_9_gram9_run0 0 0 0 10 (22146502453412) false = box11137_9_gram9_left := by decide +kernel

private def box11137_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_9_gram9_run0 0 0 0 10 (22146502453412) true).map Grid.toRows)
private def box11137_9_gram9_right : Option (Grid 12) := box11137_9_gram9_rightRows.map Grid.ofRows
private theorem box11137_9_gram9_right_eq : splitChild? row11137Orientation.signs box11137_9_gram9_run0 0 0 0 10 (22146502453412) true = box11137_9_gram9_right := by decide +kernel

private def box11137_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_9_gram9_left.bind (run row11137Orientation.signs 15 0x42b8b2a8b4979764b25484a374a354a382a37483a24343a143a032a0a240))).map Grid.toRows)
private def box11137_9_gram10_run0 : Option (Grid 12) := box11137_9_gram10_run0Rows.map Grid.ofRows
private theorem box11137_9_gram10_run0_eq : (box11137_9_gram9_left.bind (run row11137Orientation.signs 15 0x42b8b2a8b4979764b25484a374a354a382a37483a24343a143a032a0a240)) = box11137_9_gram10_run0 := by decide +kernel

private theorem box11137_9_gram10_run : box11137_9_gram9_left.bind (run row11137Orientation.signs 15 0x42b8b2a8b4979764b25484a374a354a382a37483a24343a143a032a0a240) = box11137_9_gram10_run0 :=
  box11137_9_gram10_run0_eq

def box11137_9_gram10 : Tree 12 := .close 15 0x42b8b2a8b4979764b25484a374a354a382a37483a24343a143a032a0a240
private theorem box11137_9_gram10_checked : box11137_9_gram10.checkToFrom row11137Orientation.signs (fun _ => false) box11137_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box11137_9_gram10_run (by decide +kernel)

private def box11137_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_9_gram9_right.bind (run row11137Orientation.signs 16 0x60525042657154a051a0713050a990a5608490a380a370a390a150a140a1a031))).map Grid.toRows)
private def box11137_9_gram11_run0 : Option (Grid 12) := box11137_9_gram11_run0Rows.map Grid.ofRows
private theorem box11137_9_gram11_run0_eq : (box11137_9_gram9_right.bind (run row11137Orientation.signs 16 0x60525042657154a051a0713050a990a5608490a380a370a390a150a140a1a031)) = box11137_9_gram11_run0 := by decide +kernel

private theorem box11137_9_gram11_run : box11137_9_gram9_right.bind (run row11137Orientation.signs 16 0x60525042657154a051a0713050a990a5608490a380a370a390a150a140a1a031) = box11137_9_gram11_run0 :=
  box11137_9_gram11_run0_eq

def box11137_9_gram11 : Tree 12 := .close 16 0x60525042657154a051a0713050a990a5608490a380a370a390a150a140a1a031
private theorem box11137_9_gram11_checked : box11137_9_gram11.checkToFrom row11137Orientation.signs (fun _ => false) box11137_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box11137_9_gram11_run (by decide +kernel)

def box11137_9_gram9 : Tree 12 := .split 3 0x916461a4a671 0 10 (22146502453412) box11137_9_gram10 box11137_9_gram11
private theorem box11137_9_gram9_checked : box11137_9_gram9.checkToFrom row11137Orientation.signs (fun _ => false) box11137_9_gram8_left = true :=
  Tree.checkToFrom_split_eq box11137_9_gram9_run box11137_9_gram9_left_eq box11137_9_gram9_right_eq box11137_9_gram10_checked box11137_9_gram11_checked

private def box11137_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_9_gram8_right.bind (run row11137Orientation.signs 8 0x91645062608161a440a1a671a041a031))).map Grid.toRows)
private def box11137_9_gram12_run0 : Option (Grid 12) := box11137_9_gram12_run0Rows.map Grid.ofRows
private theorem box11137_9_gram12_run0_eq : (box11137_9_gram8_right.bind (run row11137Orientation.signs 8 0x91645062608161a440a1a671a041a031)) = box11137_9_gram12_run0 := by decide +kernel

private theorem box11137_9_gram12_run : box11137_9_gram8_right.bind (run row11137Orientation.signs 8 0x91645062608161a440a1a671a041a031) = box11137_9_gram12_run0 :=
  box11137_9_gram12_run0_eq

private def box11137_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_9_gram12_run0 0 0 0 10 (23003071225573) false).map Grid.toRows)
private def box11137_9_gram12_left : Option (Grid 12) := box11137_9_gram12_leftRows.map Grid.ofRows
private theorem box11137_9_gram12_left_eq : splitChild? row11137Orientation.signs box11137_9_gram12_run0 0 0 0 10 (23003071225573) false = box11137_9_gram12_left := by decide +kernel

private def box11137_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_9_gram12_run0 0 0 0 10 (23003071225573) true).map Grid.toRows)
private def box11137_9_gram12_right : Option (Grid 12) := box11137_9_gram12_rightRows.map Grid.ofRows
private theorem box11137_9_gram12_right_eq : splitChild? row11137Orientation.signs box11137_9_gram12_run0 0 0 0 10 (23003071225573) true = box11137_9_gram12_right := by decide +kernel

private def box11137_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_9_gram12_left.bind (run row11137Orientation.signs 18 0x42b8b2a8ba97b497a27682a5b295a6749764726484a374a382a343a1748143a032a0a240))).map Grid.toRows)
private def box11137_9_gram13_run0 : Option (Grid 12) := box11137_9_gram13_run0Rows.map Grid.ofRows
private theorem box11137_9_gram13_run0_eq : (box11137_9_gram12_left.bind (run row11137Orientation.signs 18 0x42b8b2a8ba97b497a27682a5b295a6749764726484a374a382a343a1748143a032a0a240)) = box11137_9_gram13_run0 := by decide +kernel

private theorem box11137_9_gram13_run : box11137_9_gram12_left.bind (run row11137Orientation.signs 18 0x42b8b2a8ba97b497a27682a5b295a6749764726484a374a382a343a1748143a032a0a240) = box11137_9_gram13_run0 :=
  box11137_9_gram13_run0_eq

def box11137_9_gram13 : Tree 12 := .close 18 0x42b8b2a8ba97b497a27682a5b295a6749764726484a374a382a343a1748143a032a0a240
private theorem box11137_9_gram13_checked : box11137_9_gram13.checkToFrom row11137Orientation.signs (fun _ => false) box11137_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box11137_9_gram13_run (by decide +kernel)

private def box11137_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_9_gram12_right.bind (run row11137Orientation.signs 16 0x60525042657154a051a0713050a990a5608490a380a370a390a150a140a1a031))).map Grid.toRows)
private def box11137_9_gram14_run0 : Option (Grid 12) := box11137_9_gram14_run0Rows.map Grid.ofRows
private theorem box11137_9_gram14_run0_eq : (box11137_9_gram12_right.bind (run row11137Orientation.signs 16 0x60525042657154a051a0713050a990a5608490a380a370a390a150a140a1a031)) = box11137_9_gram14_run0 := by decide +kernel

private theorem box11137_9_gram14_run : box11137_9_gram12_right.bind (run row11137Orientation.signs 16 0x60525042657154a051a0713050a990a5608490a380a370a390a150a140a1a031) = box11137_9_gram14_run0 :=
  box11137_9_gram14_run0_eq

def box11137_9_gram14 : Tree 12 := .close 16 0x60525042657154a051a0713050a990a5608490a380a370a390a150a140a1a031
private theorem box11137_9_gram14_checked : box11137_9_gram14.checkToFrom row11137Orientation.signs (fun _ => false) box11137_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box11137_9_gram14_run (by decide +kernel)

def box11137_9_gram12 : Tree 12 := .split 8 0x91645062608161a440a1a671a041a031 0 10 (23003071225573) box11137_9_gram13 box11137_9_gram14
private theorem box11137_9_gram12_checked : box11137_9_gram12.checkToFrom row11137Orientation.signs (fun _ => false) box11137_9_gram8_right = true :=
  Tree.checkToFrom_split_eq box11137_9_gram12_run box11137_9_gram12_left_eq box11137_9_gram12_right_eq box11137_9_gram13_checked box11137_9_gram14_checked

def box11137_9_gram8 : Tree 12 := .split 6 0x4081824081a351a340a1a031 1 10 (123206896159249) box11137_9_gram9 box11137_9_gram12
private theorem box11137_9_gram8_checked : box11137_9_gram8.checkToFrom row11137Orientation.signs (fun _ => false) box11137_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box11137_9_gram8_run box11137_9_gram8_left_eq box11137_9_gram8_right_eq box11137_9_gram9_checked box11137_9_gram12_checked

def box11137_9_gram6 : Tree 12 := .split 1 0x91a4 1 10 (121156455048696) box11137_9_gram7 box11137_9_gram8
private theorem box11137_9_gram6_checked : box11137_9_gram6.checkToFrom row11137Orientation.signs (fun _ => false) box11137_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box11137_9_gram6_run box11137_9_gram6_left_eq box11137_9_gram6_right_eq box11137_9_gram7_checked box11137_9_gram8_checked

private def box11137_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_9_gram5_right.bind (run row11137Orientation.signs 5 0x7481408163a781a3a041))).map Grid.toRows)
private def box11137_9_gram15_run0 : Option (Grid 12) := box11137_9_gram15_run0Rows.map Grid.ofRows
private theorem box11137_9_gram15_run0_eq : (box11137_9_gram5_right.bind (run row11137Orientation.signs 5 0x7481408163a781a3a041)) = box11137_9_gram15_run0 := by decide +kernel

private theorem box11137_9_gram15_run : box11137_9_gram5_right.bind (run row11137Orientation.signs 5 0x7481408163a781a3a041) = box11137_9_gram15_run0 :=
  box11137_9_gram15_run0_eq

private def box11137_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_9_gram15_run0 0 0 1 10 (129358219490908) false).map Grid.toRows)
private def box11137_9_gram15_left : Option (Grid 12) := box11137_9_gram15_leftRows.map Grid.ofRows
private theorem box11137_9_gram15_left_eq : splitChild? row11137Orientation.signs box11137_9_gram15_run0 0 0 1 10 (129358219490908) false = box11137_9_gram15_left := by decide +kernel

private def box11137_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_9_gram15_run0 0 0 1 10 (129358219490908) true).map Grid.toRows)
private def box11137_9_gram15_right : Option (Grid 12) := box11137_9_gram15_rightRows.map Grid.ofRows
private theorem box11137_9_gram15_right_eq : splitChild? row11137Orientation.signs box11137_9_gram15_run0 0 0 1 10 (129358219490908) true = box11137_9_gram15_right := by decide +kernel

private def box11137_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_9_gram15_left.bind (run row11137Orientation.signs 4 0x5362324071a343a1))).map Grid.toRows)
private def box11137_9_gram16_run0 : Option (Grid 12) := box11137_9_gram16_run0Rows.map Grid.ofRows
private theorem box11137_9_gram16_run0_eq : (box11137_9_gram15_left.bind (run row11137Orientation.signs 4 0x5362324071a343a1)) = box11137_9_gram16_run0 := by decide +kernel

private theorem box11137_9_gram16_run : box11137_9_gram15_left.bind (run row11137Orientation.signs 4 0x5362324071a343a1) = box11137_9_gram16_run0 :=
  box11137_9_gram16_run0_eq

private def box11137_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_9_gram16_run0 0 0 1 10 (127307778380355) false).map Grid.toRows)
private def box11137_9_gram16_left : Option (Grid 12) := box11137_9_gram16_leftRows.map Grid.ofRows
private theorem box11137_9_gram16_left_eq : splitChild? row11137Orientation.signs box11137_9_gram16_run0 0 0 1 10 (127307778380355) false = box11137_9_gram16_left := by decide +kernel

private def box11137_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_9_gram16_run0 0 0 1 10 (127307778380355) true).map Grid.toRows)
private def box11137_9_gram16_right : Option (Grid 12) := box11137_9_gram16_rightRows.map Grid.ofRows
private theorem box11137_9_gram16_right_eq : splitChild? row11137Orientation.signs box11137_9_gram16_run0 0 0 1 10 (127307778380355) true = box11137_9_gram16_right := by decide +kernel

private def box11137_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_9_gram16_left.bind (run row11137Orientation.signs 9 0x51a4549650626532608163a761a4a67171a3))).map Grid.toRows)
private def box11137_9_gram17_run0 : Option (Grid 12) := box11137_9_gram17_run0Rows.map Grid.ofRows
private theorem box11137_9_gram17_run0_eq : (box11137_9_gram16_left.bind (run row11137Orientation.signs 9 0x51a4549650626532608163a761a4a67171a3)) = box11137_9_gram17_run0 := by decide +kernel

private theorem box11137_9_gram17_run : box11137_9_gram16_left.bind (run row11137Orientation.signs 9 0x51a4549650626532608163a761a4a67171a3) = box11137_9_gram17_run0 :=
  box11137_9_gram17_run0_eq

private def box11137_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_9_gram17_run0 0 0 0 10 (23857318194382) false).map Grid.toRows)
private def box11137_9_gram17_left : Option (Grid 12) := box11137_9_gram17_leftRows.map Grid.ofRows
private theorem box11137_9_gram17_left_eq : splitChild? row11137Orientation.signs box11137_9_gram17_run0 0 0 0 10 (23857318194382) false = box11137_9_gram17_left := by decide +kernel

private def box11137_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_9_gram17_run0 0 0 0 10 (23857318194382) true).map Grid.toRows)
private def box11137_9_gram17_right : Option (Grid 12) := box11137_9_gram17_rightRows.map Grid.ofRows
private theorem box11137_9_gram17_right_eq : splitChild? row11137Orientation.signs box11137_9_gram17_run0 0 0 0 10 (23857318194382) true = box11137_9_gram17_right := by decide +kernel

private def box11137_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_9_gram17_left.bind (run row11137Orientation.signs 32 0xb974976474a3b483b35243a184a053a043a0b2a032a0b490b480b380ba50ba40a24050a9b0a8b0a590a5b0959065608490a380a3504350a2536240a1a03132a0a240))).map Grid.toRows)
private def box11137_9_gram18_run0 : Option (Grid 12) := box11137_9_gram18_run0Rows.map Grid.ofRows
private theorem box11137_9_gram18_run0_eq : (box11137_9_gram17_left.bind (run row11137Orientation.signs 32 0xb974976474a3b483b35243a184a053a043a0b2a032a0b490b480b380ba50ba40a24050a9b0a8b0a590a5b0959065608490a380a3504350a2536240a1a03132a0a240)) = box11137_9_gram18_run0 := by decide +kernel

private def box11137_9_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_9_gram18_run0.bind (run row11137Orientation.signs 1 0xb974))).map Grid.toRows)
private def box11137_9_gram18_run32 : Option (Grid 12) := box11137_9_gram18_run32Rows.map Grid.ofRows
private theorem box11137_9_gram18_run32_eq : (box11137_9_gram18_run0.bind (run row11137Orientation.signs 1 0xb974)) = box11137_9_gram18_run32 := by decide +kernel

private theorem box11137_9_gram18_run : box11137_9_gram17_left.bind (run row11137Orientation.signs 33 0xb974976474a3b483b35243a184a053a043a0b2a032a0b490b480b380ba50ba40a24050a9b0a8b0a590a5b0959065608490a380a3504350a2536240a1a03132a0a240) = box11137_9_gram18_run32 :=
  run_from_eq row11137Orientation.signs 32 1 0xb974976474a3b483b35243a184a053a043a0b2a032a0b490b480b380ba50ba40a24050a9b0a8b0a590a5b0959065608490a380a3504350a2536240a1a03132a0a240 box11137_9_gram18_run0_eq (box11137_9_gram18_run32_eq)

def box11137_9_gram18 : Tree 12 := .close 33 0xb974976474a3b483b35243a184a053a043a0b2a032a0b490b480b380ba50ba40a24050a9b0a8b0a590a5b0959065608490a380a3504350a2536240a1a03132a0a240
private theorem box11137_9_gram18_checked : box11137_9_gram18.checkToFrom row11137Orientation.signs (fun _ => false) box11137_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box11137_9_gram18_run (by decide +kernel)

private def box11137_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_9_gram17_right.bind (run row11137Orientation.signs 7 0x504254a150a151a050a140a1a031))).map Grid.toRows)
private def box11137_9_gram19_run0 : Option (Grid 12) := box11137_9_gram19_run0Rows.map Grid.ofRows
private theorem box11137_9_gram19_run0_eq : (box11137_9_gram17_right.bind (run row11137Orientation.signs 7 0x504254a150a151a050a140a1a031)) = box11137_9_gram19_run0 := by decide +kernel

private theorem box11137_9_gram19_run : box11137_9_gram17_right.bind (run row11137Orientation.signs 7 0x504254a150a151a050a140a1a031) = box11137_9_gram19_run0 :=
  box11137_9_gram19_run0_eq

def box11137_9_gram19 : Tree 12 := .close 7 0x504254a150a151a050a140a1a031
private theorem box11137_9_gram19_checked : box11137_9_gram19.checkToFrom row11137Orientation.signs (fun _ => false) box11137_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box11137_9_gram19_run (by decide +kernel)

def box11137_9_gram17 : Tree 12 := .split 9 0x51a4549650626532608163a761a4a67171a3 0 10 (23857318194382) box11137_9_gram18 box11137_9_gram19
private theorem box11137_9_gram17_checked : box11137_9_gram17.checkToFrom row11137Orientation.signs (fun _ => false) box11137_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box11137_9_gram17_run box11137_9_gram17_left_eq box11137_9_gram17_right_eq box11137_9_gram18_checked box11137_9_gram19_checked

private def box11137_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_9_gram16_right.bind (run row11137Orientation.signs 32 0x10b881b6b186b176b694b062b681b480b180b496b694b062b681b1a0ba80b062b681b1a0ba80b7a8b496b2a3b062b681b1a0ba80a2b5b694b2a3ba83b342b042b240b497b496a2b5b694b073b052b342b496b694b2435043b4965496b694b671b0413240b3a8b3a7ba97b197b496b675b17591a451a4b694a9649164653260814081a6718671a687b4965496b67561a474a3807353625062653274816081a6718671324063a761a4b18484a381a371a370a343a140a1a671a031))).map Grid.toRows)
private def box11137_9_gram20_run0 : Option (Grid 12) := box11137_9_gram20_run0Rows.map Grid.ofRows
private theorem box11137_9_gram20_run0_eq : (box11137_9_gram16_right.bind (run row11137Orientation.signs 32 0x10b881b6b186b176b694b062b681b480b180b496b694b062b681b1a0ba80b062b681b1a0ba80b7a8b496b2a3b062b681b1a0ba80a2b5b694b2a3ba83b342b042b240b497b496a2b5b694b073b052b342b496b694b2435043b4965496b694b671b0413240b3a8b3a7ba97b197b496b675b17591a451a4b694a9649164653260814081a6718671a687b4965496b67561a474a3807353625062653274816081a6718671324063a761a4b18484a381a371a370a343a140a1a671a031)) = box11137_9_gram20_run0 := by decide +kernel

private def box11137_9_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_9_gram20_run0.bind (run row11137Orientation.signs 32 0x10b881b6b186b176b694b062b681b480b180b496b694b062b681b1a0ba80b062b681b1a0ba80b7a8b496b2a3b062b681b1a0ba80a2b5b694b2a3ba83b342b042b240b497b496a2b5b694b073b052b342b496b694b2435043b4965496b694b671b0413240b3a8b3a7ba97b197b496b675b17591a451a4b694a964))).map Grid.toRows)
private def box11137_9_gram20_run32 : Option (Grid 12) := box11137_9_gram20_run32Rows.map Grid.ofRows
private theorem box11137_9_gram20_run32_eq : (box11137_9_gram20_run0.bind (run row11137Orientation.signs 32 0x10b881b6b186b176b694b062b681b480b180b496b694b062b681b1a0ba80b062b681b1a0ba80b7a8b496b2a3b062b681b1a0ba80a2b5b694b2a3ba83b342b042b240b497b496a2b5b694b073b052b342b496b694b2435043b4965496b694b671b0413240b3a8b3a7ba97b197b496b675b17591a451a4b694a964)) = box11137_9_gram20_run32 := by decide +kernel

private def box11137_9_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_9_gram20_run32.bind (run row11137Orientation.signs 29 0x10b881b6b186b176b694b062b681b480b180b496b694b062b681b1a0ba80b062b681b1a0ba80b7a8b496b2a3b062b681b1a0ba80a2b5b694b2a3))).map Grid.toRows)
private def box11137_9_gram20_run64 : Option (Grid 12) := box11137_9_gram20_run64Rows.map Grid.ofRows
private theorem box11137_9_gram20_run64_eq : (box11137_9_gram20_run32.bind (run row11137Orientation.signs 29 0x10b881b6b186b176b694b062b681b480b180b496b694b062b681b1a0ba80b062b681b1a0ba80b7a8b496b2a3b062b681b1a0ba80a2b5b694b2a3)) = box11137_9_gram20_run64 := by decide +kernel

private theorem box11137_9_gram20_run : box11137_9_gram16_right.bind (run row11137Orientation.signs 93 0x10b881b6b186b176b694b062b681b480b180b496b694b062b681b1a0ba80b062b681b1a0ba80b7a8b496b2a3b062b681b1a0ba80a2b5b694b2a3ba83b342b042b240b497b496a2b5b694b073b052b342b496b694b2435043b4965496b694b671b0413240b3a8b3a7ba97b197b496b675b17591a451a4b694a9649164653260814081a6718671a687b4965496b67561a474a3807353625062653274816081a6718671324063a761a4b18484a381a371a370a343a140a1a671a031) = box11137_9_gram20_run64 :=
  run_from_eq row11137Orientation.signs 32 61 0x10b881b6b186b176b694b062b681b480b180b496b694b062b681b1a0ba80b062b681b1a0ba80b7a8b496b2a3b062b681b1a0ba80a2b5b694b2a3ba83b342b042b240b497b496a2b5b694b073b052b342b496b694b2435043b4965496b694b671b0413240b3a8b3a7ba97b197b496b675b17591a451a4b694a9649164653260814081a6718671a687b4965496b67561a474a3807353625062653274816081a6718671324063a761a4b18484a381a371a370a343a140a1a671a031 box11137_9_gram20_run0_eq (run_from_eq row11137Orientation.signs 32 29 0x10b881b6b186b176b694b062b681b480b180b496b694b062b681b1a0ba80b062b681b1a0ba80b7a8b496b2a3b062b681b1a0ba80a2b5b694b2a3ba83b342b042b240b497b496a2b5b694b073b052b342b496b694b2435043b4965496b694b671b0413240b3a8b3a7ba97b197b496b675b17591a451a4b694a964 box11137_9_gram20_run32_eq (box11137_9_gram20_run64_eq))

def box11137_9_gram20 : Tree 12 := .close 93 0x10b881b6b186b176b694b062b681b480b180b496b694b062b681b1a0ba80b062b681b1a0ba80b7a8b496b2a3b062b681b1a0ba80a2b5b694b2a3ba83b342b042b240b497b496a2b5b694b073b052b342b496b694b2435043b4965496b694b671b0413240b3a8b3a7ba97b197b496b675b17591a451a4b694a9649164653260814081a6718671a687b4965496b67561a474a3807353625062653274816081a6718671324063a761a4b18484a381a371a370a343a140a1a671a031
private theorem box11137_9_gram20_checked : box11137_9_gram20.checkToFrom row11137Orientation.signs (fun _ => false) box11137_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box11137_9_gram20_run (by decide +kernel)

def box11137_9_gram16 : Tree 12 := .split 4 0x5362324071a343a1 1 10 (127307778380355) box11137_9_gram17 box11137_9_gram20
private theorem box11137_9_gram16_checked : box11137_9_gram16.checkToFrom row11137Orientation.signs (fun _ => false) box11137_9_gram15_left = true :=
  Tree.checkToFrom_split_eq box11137_9_gram16_run box11137_9_gram16_left_eq box11137_9_gram16_right_eq box11137_9_gram17_checked box11137_9_gram20_checked

private def box11137_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_9_gram15_right.bind (run row11137Orientation.signs 32 0xb09440b3b062b342b6819081408198b0b490b480b180918084b990b8b69498649164b2a390a3ba83b073a25353629062b052b34292a184b9b3a8b2a850a893a763a7ba97b497b197b49682a591a461a4b694a9649864916482a3b1838563a253b243536250626532b68160814081a671867132402130b3a8b39863a7a687b49661a49864807353626532b681a6814081a671867182403240b17561a4b18484a374a381a371a351a370a3a24353a143a140a1a671a031))).map Grid.toRows)
private def box11137_9_gram21_run0 : Option (Grid 12) := box11137_9_gram21_run0Rows.map Grid.ofRows
private theorem box11137_9_gram21_run0_eq : (box11137_9_gram15_right.bind (run row11137Orientation.signs 32 0xb09440b3b062b342b6819081408198b0b490b480b180918084b990b8b69498649164b2a390a3ba83b073a25353629062b052b34292a184b9b3a8b2a850a893a763a7ba97b497b197b49682a591a461a4b694a9649864916482a3b1838563a253b243536250626532b68160814081a671867132402130b3a8b39863a7a687b49661a49864807353626532b681a6814081a671867182403240b17561a4b18484a374a381a371a351a370a3a24353a143a140a1a671a031)) = box11137_9_gram21_run0 := by decide +kernel

private def box11137_9_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_9_gram21_run0.bind (run row11137Orientation.signs 32 0xb09440b3b062b342b6819081408198b0b490b480b180918084b990b8b69498649164b2a390a3ba83b073a25353629062b052b34292a184b9b3a8b2a850a893a763a7ba97b497b197b49682a591a461a4b694a9649864916482a3b1838563a253b243536250626532b68160814081a671867132402130))).map Grid.toRows)
private def box11137_9_gram21_run32 : Option (Grid 12) := box11137_9_gram21_run32Rows.map Grid.ofRows
private theorem box11137_9_gram21_run32_eq : (box11137_9_gram21_run0.bind (run row11137Orientation.signs 32 0xb09440b3b062b342b6819081408198b0b490b480b180918084b990b8b69498649164b2a390a3ba83b073a25353629062b052b34292a184b9b3a8b2a850a893a763a7ba97b497b197b49682a591a461a4b694a9649864916482a3b1838563a253b243536250626532b68160814081a671867132402130)) = box11137_9_gram21_run32 := by decide +kernel

private def box11137_9_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_9_gram21_run32.bind (run row11137Orientation.signs 27 0xb09440b3b062b342b6819081408198b0b490b480b180918084b990b8b69498649164b2a390a3ba83b073a25353629062b052b34292a1))).map Grid.toRows)
private def box11137_9_gram21_run64 : Option (Grid 12) := box11137_9_gram21_run64Rows.map Grid.ofRows
private theorem box11137_9_gram21_run64_eq : (box11137_9_gram21_run32.bind (run row11137Orientation.signs 27 0xb09440b3b062b342b6819081408198b0b490b480b180918084b990b8b69498649164b2a390a3ba83b073a25353629062b052b34292a1)) = box11137_9_gram21_run64 := by decide +kernel

private theorem box11137_9_gram21_run : box11137_9_gram15_right.bind (run row11137Orientation.signs 91 0xb09440b3b062b342b6819081408198b0b490b480b180918084b990b8b69498649164b2a390a3ba83b073a25353629062b052b34292a184b9b3a8b2a850a893a763a7ba97b497b197b49682a591a461a4b694a9649864916482a3b1838563a253b243536250626532b68160814081a671867132402130b3a8b39863a7a687b49661a49864807353626532b681a6814081a671867182403240b17561a4b18484a374a381a371a351a370a3a24353a143a140a1a671a031) = box11137_9_gram21_run64 :=
  run_from_eq row11137Orientation.signs 32 59 0xb09440b3b062b342b6819081408198b0b490b480b180918084b990b8b69498649164b2a390a3ba83b073a25353629062b052b34292a184b9b3a8b2a850a893a763a7ba97b497b197b49682a591a461a4b694a9649864916482a3b1838563a253b243536250626532b68160814081a671867132402130b3a8b39863a7a687b49661a49864807353626532b681a6814081a671867182403240b17561a4b18484a374a381a371a351a370a3a24353a143a140a1a671a031 box11137_9_gram21_run0_eq (run_from_eq row11137Orientation.signs 32 27 0xb09440b3b062b342b6819081408198b0b490b480b180918084b990b8b69498649164b2a390a3ba83b073a25353629062b052b34292a184b9b3a8b2a850a893a763a7ba97b497b197b49682a591a461a4b694a9649864916482a3b1838563a253b243536250626532b68160814081a671867132402130 box11137_9_gram21_run32_eq (box11137_9_gram21_run64_eq))

def box11137_9_gram21 : Tree 12 := .close 91 0xb09440b3b062b342b6819081408198b0b490b480b180918084b990b8b69498649164b2a390a3ba83b073a25353629062b052b34292a184b9b3a8b2a850a893a763a7ba97b497b197b49682a591a461a4b694a9649864916482a3b1838563a253b243536250626532b68160814081a671867132402130b3a8b39863a7a687b49661a49864807353626532b681a6814081a671867182403240b17561a4b18484a374a381a371a351a370a3a24353a143a140a1a671a031
private theorem box11137_9_gram21_checked : box11137_9_gram21.checkToFrom row11137Orientation.signs (fun _ => false) box11137_9_gram15_right = true :=
  Tree.checkToFrom_close_eq box11137_9_gram21_run (by decide +kernel)

def box11137_9_gram15 : Tree 12 := .split 5 0x7481408163a781a3a041 1 10 (129358219490908) box11137_9_gram16 box11137_9_gram21
private theorem box11137_9_gram15_checked : box11137_9_gram15.checkToFrom row11137Orientation.signs (fun _ => false) box11137_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box11137_9_gram15_run box11137_9_gram15_left_eq box11137_9_gram15_right_eq box11137_9_gram16_checked box11137_9_gram21_checked

def box11137_9_gram5 : Tree 12 := .split 5 0x3210708181a365a1a671 1 10 (125257337269802) box11137_9_gram6 box11137_9_gram15
private theorem box11137_9_gram5_checked : box11137_9_gram5.checkToFrom row11137Orientation.signs (fun _ => false) box11137_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box11137_9_gram5_run box11137_9_gram5_left_eq box11137_9_gram5_right_eq box11137_9_gram6_checked box11137_9_gram15_checked

def box11137_9_gram3 : Tree 12 := .split 0 0x0 1 10 (117055572827590) box11137_9_gram4 box11137_9_gram5
private theorem box11137_9_gram3_checked : box11137_9_gram3.checkToFrom row11137Orientation.signs (fun _ => false) box11137_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box11137_9_gram3_run box11137_9_gram3_left_eq box11137_9_gram3_right_eq box11137_9_gram4_checked box11137_9_gram5_checked

private def box11137_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_9_gram2_right.bind (run row11137Orientation.signs 1 0xa031))).map Grid.toRows)
private def box11137_9_gram22_run0 : Option (Grid 12) := box11137_9_gram22_run0Rows.map Grid.ofRows
private theorem box11137_9_gram22_run0_eq : (box11137_9_gram2_right.bind (run row11137Orientation.signs 1 0xa031)) = box11137_9_gram22_run0 := by decide +kernel

private theorem box11137_9_gram22_run : box11137_9_gram2_right.bind (run row11137Orientation.signs 1 0xa031) = box11137_9_gram22_run0 :=
  box11137_9_gram22_run0_eq

def box11137_9_gram22 : Tree 12 := .close 1 0xa031
private theorem box11137_9_gram22_checked : box11137_9_gram22.checkToFrom row11137Orientation.signs (fun _ => false) box11137_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box11137_9_gram22_run (by decide +kernel)

def box11137_9_gram2 : Tree 12 := .split 3 0x9041408181a3 1 10 (133459101712014) box11137_9_gram3 box11137_9_gram22
private theorem box11137_9_gram2_checked : box11137_9_gram2.checkToFrom row11137Orientation.signs (fun _ => false) box11137_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box11137_9_gram2_run box11137_9_gram2_left_eq box11137_9_gram2_right_eq box11137_9_gram3_checked box11137_9_gram22_checked

def box11137_9_gram0 : Tree 12 := .split 12 0x95b793a753a7ba9782a4b38493846384a083a14251424021 1 10 (100652043943167) box11137_9_gram1 box11137_9_gram2
private theorem box11137_9_gram0_checked : box11137_9_gram0.checkToFrom row11137Orientation.signs (fun _ => false) box11137_9_start = true :=
  Tree.checkToFrom_split_eq box11137_9_gram0_run box11137_9_gram0_left_eq box11137_9_gram0_right_eq box11137_9_gram1_checked box11137_9_gram2_checked

def box11137_9 : CoherenceTree 12 := .box box11137_9_gram0

theorem box11137_9_checked : box11137_9.withAngles row11137Pattern row11137Orientation.signs row11137Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11137Pattern) (s := row11137Orientation.signs) (cuts := row11137Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box11137_9_gram0)
    box11137_9_start_eq box11137_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
