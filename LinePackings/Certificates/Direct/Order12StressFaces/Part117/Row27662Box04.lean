module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27662Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27662Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27662 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27662_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27662Pattern row27662Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box27662_4_start : Option (Grid 12) := box27662_4_startRows.map Grid.ofRows
private theorem box27662_4_start_eq : (some (angleStart row27662Pattern row27662Cuts (205265626766245, 205635062673177))) = box27662_4_start := by decide +kernel

private def box27662_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_4_start.bind (run row27662Orientation.signs 6 0xb27697b476b2a15243909240))).map Grid.toRows)
private def box27662_4_gram0_run0 : Option (Grid 12) := box27662_4_gram0_run0Rows.map Grid.ofRows
private theorem box27662_4_gram0_run0_eq : (box27662_4_start.bind (run row27662Orientation.signs 6 0xb27697b476b2a15243909240)) = box27662_4_gram0_run0 := by decide +kernel

private theorem box27662_4_gram0_run : box27662_4_start.bind (run row27662Orientation.signs 6 0xb27697b476b2a15243909240) = box27662_4_gram0_run0 :=
  box27662_4_gram0_run0_eq

private def box27662_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_4_gram0_run0 0 0 1 7 (-111770001300544) false).map Grid.toRows)
private def box27662_4_gram0_left : Option (Grid 12) := box27662_4_gram0_leftRows.map Grid.ofRows
private theorem box27662_4_gram0_left_eq : splitChild? row27662Orientation.signs box27662_4_gram0_run0 0 0 1 7 (-111770001300544) false = box27662_4_gram0_left := by decide +kernel

private def box27662_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_4_gram0_run0 0 0 1 7 (-111770001300544) true).map Grid.toRows)
private def box27662_4_gram0_right : Option (Grid 12) := box27662_4_gram0_rightRows.map Grid.ofRows
private theorem box27662_4_gram0_right_eq : splitChild? row27662Orientation.signs box27662_4_gram0_run0 0 0 1 7 (-111770001300544) true = box27662_4_gram0_right := by decide +kernel

private def box27662_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_4_gram0_left.bind (run row27662Orientation.signs 32 0xba62b2a1a281b231a231ba21b32121303210a1b832a8b1a8b2a6a175b193a2839173ba82a781b381a231732121303210b1a871a5b1a2ba82a15232a1a2312130a17532a1321021b7a287b18771a5a1759174a7818271))).map Grid.toRows)
private def box27662_4_gram1_run0 : Option (Grid 12) := box27662_4_gram1_run0Rows.map Grid.ofRows
private theorem box27662_4_gram1_run0_eq : (box27662_4_gram0_left.bind (run row27662Orientation.signs 32 0xba62b2a1a281b231a231ba21b32121303210a1b832a8b1a8b2a6a175b193a2839173ba82a781b381a231732121303210b1a871a5b1a2ba82a15232a1a2312130a17532a1321021b7a287b18771a5a1759174a7818271)) = box27662_4_gram1_run0 := by decide +kernel

private def box27662_4_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_4_gram1_run0.bind (run row27662Orientation.signs 11 0xba62b2a1a281b231a231ba21b32121303210a1b832a8))).map Grid.toRows)
private def box27662_4_gram1_run32 : Option (Grid 12) := box27662_4_gram1_run32Rows.map Grid.ofRows
private theorem box27662_4_gram1_run32_eq : (box27662_4_gram1_run0.bind (run row27662Orientation.signs 11 0xba62b2a1a281b231a231ba21b32121303210a1b832a8)) = box27662_4_gram1_run32 := by decide +kernel

private theorem box27662_4_gram1_run : box27662_4_gram0_left.bind (run row27662Orientation.signs 43 0xba62b2a1a281b231a231ba21b32121303210a1b832a8b1a8b2a6a175b193a2839173ba82a781b381a231732121303210b1a871a5b1a2ba82a15232a1a2312130a17532a1321021b7a287b18771a5a1759174a7818271) = box27662_4_gram1_run32 :=
  run_from_eq row27662Orientation.signs 32 11 0xba62b2a1a281b231a231ba21b32121303210a1b832a8b1a8b2a6a175b193a2839173ba82a781b381a231732121303210b1a871a5b1a2ba82a15232a1a2312130a17532a1321021b7a287b18771a5a1759174a7818271 box27662_4_gram1_run0_eq (box27662_4_gram1_run32_eq)

def box27662_4_gram1 : Tree 12 := .close 43 0xba62b2a1a281b231a231ba21b32121303210a1b832a8b1a8b2a6a175b193a2839173ba82a781b381a231732121303210b1a871a5b1a2ba82a15232a1a2312130a17532a1321021b7a287b18771a5a1759174a7818271
private theorem box27662_4_gram1_checked : box27662_4_gram1.checkToFrom row27662Orientation.signs (fun _ => false) box27662_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box27662_4_gram1_run (by decide +kernel)

private def box27662_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_4_gram0_right.bind (run row27662Orientation.signs 1 0x9574))).map Grid.toRows)
private def box27662_4_gram2_run0 : Option (Grid 12) := box27662_4_gram2_run0Rows.map Grid.ofRows
private theorem box27662_4_gram2_run0_eq : (box27662_4_gram0_right.bind (run row27662Orientation.signs 1 0x9574)) = box27662_4_gram2_run0 := by decide +kernel

private theorem box27662_4_gram2_run : box27662_4_gram0_right.bind (run row27662Orientation.signs 1 0x9574) = box27662_4_gram2_run0 :=
  box27662_4_gram2_run0_eq

private def box27662_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_4_gram2_run0 0 0 3 7 (111613062454931) false).map Grid.toRows)
private def box27662_4_gram2_left : Option (Grid 12) := box27662_4_gram2_leftRows.map Grid.ofRows
private theorem box27662_4_gram2_left_eq : splitChild? row27662Orientation.signs box27662_4_gram2_run0 0 0 3 7 (111613062454931) false = box27662_4_gram2_left := by decide +kernel

private def box27662_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_4_gram2_run0 0 0 3 7 (111613062454931) true).map Grid.toRows)
private def box27662_4_gram2_right : Option (Grid 12) := box27662_4_gram2_rightRows.map Grid.ofRows
private theorem box27662_4_gram2_right_eq : splitChild? row27662Orientation.signs box27662_4_gram2_run0 0 0 3 7 (111613062454931) true = box27662_4_gram2_right := by decide +kernel

private def box27662_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_4_gram2_left.bind (run row27662Orientation.signs 2 0xb387a783))).map Grid.toRows)
private def box27662_4_gram3_run0 : Option (Grid 12) := box27662_4_gram3_run0Rows.map Grid.ofRows
private theorem box27662_4_gram3_run0_eq : (box27662_4_gram2_left.bind (run row27662Orientation.signs 2 0xb387a783)) = box27662_4_gram3_run0 := by decide +kernel

private theorem box27662_4_gram3_run : box27662_4_gram2_left.bind (run row27662Orientation.signs 2 0xb387a783) = box27662_4_gram3_run0 :=
  box27662_4_gram3_run0_eq

private def box27662_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_4_gram3_run0 0 0 1 7 (-64837470614227) false).map Grid.toRows)
private def box27662_4_gram3_left : Option (Grid 12) := box27662_4_gram3_leftRows.map Grid.ofRows
private theorem box27662_4_gram3_left_eq : splitChild? row27662Orientation.signs box27662_4_gram3_run0 0 0 1 7 (-64837470614227) false = box27662_4_gram3_left := by decide +kernel

private def box27662_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_4_gram3_run0 0 0 1 7 (-64837470614227) true).map Grid.toRows)
private def box27662_4_gram3_right : Option (Grid 12) := box27662_4_gram3_rightRows.map Grid.ofRows
private theorem box27662_4_gram3_right_eq : splitChild? row27662Orientation.signs box27662_4_gram3_run0 0 0 1 7 (-64837470614227) true = box27662_4_gram3_right := by decide +kernel

private theorem box27662_4_gram4_run : box27662_4_gram3_left.bind (run row27662Orientation.signs 0 0x0) = box27662_4_gram3_left :=
  run_from_zero row27662Orientation.signs 0 box27662_4_gram3_left

private def box27662_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_4_gram3_left 0 0 3 7 (67055519097702) false).map Grid.toRows)
private def box27662_4_gram4_left : Option (Grid 12) := box27662_4_gram4_leftRows.map Grid.ofRows
private theorem box27662_4_gram4_left_eq : splitChild? row27662Orientation.signs box27662_4_gram3_left 0 0 3 7 (67055519097702) false = box27662_4_gram4_left := by decide +kernel

private def box27662_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_4_gram3_left 0 0 3 7 (67055519097702) true).map Grid.toRows)
private def box27662_4_gram4_right : Option (Grid 12) := box27662_4_gram4_rightRows.map Grid.ofRows
private theorem box27662_4_gram4_right_eq : splitChild? row27662Orientation.signs box27662_4_gram3_left 0 0 3 7 (67055519097702) true = box27662_4_gram4_right := by decide +kernel

private def box27662_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_4_gram4_left.bind (run row27662Orientation.signs 2 0x73a8a753))).map Grid.toRows)
private def box27662_4_gram5_run0 : Option (Grid 12) := box27662_4_gram5_run0Rows.map Grid.ofRows
private theorem box27662_4_gram5_run0_eq : (box27662_4_gram4_left.bind (run row27662Orientation.signs 2 0x73a8a753)) = box27662_4_gram5_run0 := by decide +kernel

private theorem box27662_4_gram5_run : box27662_4_gram4_left.bind (run row27662Orientation.signs 2 0x73a8a753) = box27662_4_gram5_run0 :=
  box27662_4_gram5_run0_eq

def box27662_4_gram5 : Tree 12 := .close 2 0x73a8a753
private theorem box27662_4_gram5_checked : box27662_4_gram5.checkToFrom row27662Orientation.signs (fun _ => false) box27662_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box27662_4_gram5_run (by decide +kernel)

private def box27662_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_4_gram4_right.bind (run row27662Orientation.signs 1 0xa753))).map Grid.toRows)
private def box27662_4_gram6_run0 : Option (Grid 12) := box27662_4_gram6_run0Rows.map Grid.ofRows
private theorem box27662_4_gram6_run0_eq : (box27662_4_gram4_right.bind (run row27662Orientation.signs 1 0xa753)) = box27662_4_gram6_run0 := by decide +kernel

private theorem box27662_4_gram6_run : box27662_4_gram4_right.bind (run row27662Orientation.signs 1 0xa753) = box27662_4_gram6_run0 :=
  box27662_4_gram6_run0_eq

private def box27662_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_4_gram6_run0 0 0 1 7 (-88303735957386) false).map Grid.toRows)
private def box27662_4_gram6_left : Option (Grid 12) := box27662_4_gram6_leftRows.map Grid.ofRows
private theorem box27662_4_gram6_left_eq : splitChild? row27662Orientation.signs box27662_4_gram6_run0 0 0 1 7 (-88303735957386) false = box27662_4_gram6_left := by decide +kernel

private def box27662_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_4_gram6_run0 0 0 1 7 (-88303735957386) true).map Grid.toRows)
private def box27662_4_gram6_right : Option (Grid 12) := box27662_4_gram6_rightRows.map Grid.ofRows
private theorem box27662_4_gram6_right_eq : splitChild? row27662Orientation.signs box27662_4_gram6_run0 0 0 1 7 (-88303735957386) true = box27662_4_gram6_right := by decide +kernel

private def box27662_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_4_gram6_left.bind (run row27662Orientation.signs 22 0xb193b352502121303210b5a8b083ba732130321085718541984021303210b187917321738073547132717031))).map Grid.toRows)
private def box27662_4_gram7_run0 : Option (Grid 12) := box27662_4_gram7_run0Rows.map Grid.ofRows
private theorem box27662_4_gram7_run0_eq : (box27662_4_gram6_left.bind (run row27662Orientation.signs 22 0xb193b352502121303210b5a8b083ba732130321085718541984021303210b187917321738073547132717031)) = box27662_4_gram7_run0 := by decide +kernel

private theorem box27662_4_gram7_run : box27662_4_gram6_left.bind (run row27662Orientation.signs 22 0xb193b352502121303210b5a8b083ba732130321085718541984021303210b187917321738073547132717031) = box27662_4_gram7_run0 :=
  box27662_4_gram7_run0_eq

private def box27662_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_4_gram7_run0 0 0 3 7 (89334290776316) false).map Grid.toRows)
private def box27662_4_gram7_left : Option (Grid 12) := box27662_4_gram7_leftRows.map Grid.ofRows
private theorem box27662_4_gram7_left_eq : splitChild? row27662Orientation.signs box27662_4_gram7_run0 0 0 3 7 (89334290776316) false = box27662_4_gram7_left := by decide +kernel

private def box27662_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_4_gram7_run0 0 0 3 7 (89334290776316) true).map Grid.toRows)
private def box27662_4_gram7_right : Option (Grid 12) := box27662_4_gram7_rightRows.map Grid.ofRows
private theorem box27662_4_gram7_right_eq : splitChild? row27662Orientation.signs box27662_4_gram7_run0 0 0 3 7 (89334290776316) true = box27662_4_gram7_right := by decide +kernel

private def box27662_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_4_gram7_left.bind (run row27662Orientation.signs 32 0x40b9b0a5b475a094b593a493b0735043b081a971b571a0519741b54140314350954043b9a9b891b8b7a8b5a8b4a8b1a8b3a7b1a7a475a175a783ba73987395738573917380735073a7537031))).map Grid.toRows)
private def box27662_4_gram8_run0 : Option (Grid 12) := box27662_4_gram8_run0Rows.map Grid.ofRows
private theorem box27662_4_gram8_run0_eq : (box27662_4_gram7_left.bind (run row27662Orientation.signs 32 0x40b9b0a5b475a094b593a493b0735043b081a971b571a0519741b54140314350954043b9a9b891b8b7a8b5a8b4a8b1a8b3a7b1a7a475a175a783ba73987395738573917380735073a7537031)) = box27662_4_gram8_run0 := by decide +kernel

private def box27662_4_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_4_gram8_run0.bind (run row27662Orientation.signs 6 0x40b9b0a5b475a094b593a493))).map Grid.toRows)
private def box27662_4_gram8_run32 : Option (Grid 12) := box27662_4_gram8_run32Rows.map Grid.ofRows
private theorem box27662_4_gram8_run32_eq : (box27662_4_gram8_run0.bind (run row27662Orientation.signs 6 0x40b9b0a5b475a094b593a493)) = box27662_4_gram8_run32 := by decide +kernel

private theorem box27662_4_gram8_run : box27662_4_gram7_left.bind (run row27662Orientation.signs 38 0x40b9b0a5b475a094b593a493b0735043b081a971b571a0519741b54140314350954043b9a9b891b8b7a8b5a8b4a8b1a8b3a7b1a7a475a175a783ba73987395738573917380735073a7537031) = box27662_4_gram8_run32 :=
  run_from_eq row27662Orientation.signs 32 6 0x40b9b0a5b475a094b593a493b0735043b081a971b571a0519741b54140314350954043b9a9b891b8b7a8b5a8b4a8b1a8b3a7b1a7a475a175a783ba73987395738573917380735073a7537031 box27662_4_gram8_run0_eq (box27662_4_gram8_run32_eq)

def box27662_4_gram8 : Tree 12 := .close 38 0x40b9b0a5b475a094b593a493b0735043b081a971b571a0519741b54140314350954043b9a9b891b8b7a8b5a8b4a8b1a8b3a7b1a7a475a175a783ba73987395738573917380735073a7537031
private theorem box27662_4_gram8_checked : box27662_4_gram8.checkToFrom row27662Orientation.signs (fun _ => false) box27662_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box27662_4_gram8_run (by decide +kernel)

private def box27662_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_4_gram7_right.bind (run row27662Orientation.signs 27 0x52b9b5a892b7b2a68593ba738573a7539753a2539253b352527153219840954021303210987395732173807350437032437132717031))).map Grid.toRows)
private def box27662_4_gram9_run0 : Option (Grid 12) := box27662_4_gram9_run0Rows.map Grid.ofRows
private theorem box27662_4_gram9_run0_eq : (box27662_4_gram7_right.bind (run row27662Orientation.signs 27 0x52b9b5a892b7b2a68593ba738573a7539753a2539253b352527153219840954021303210987395732173807350437032437132717031)) = box27662_4_gram9_run0 := by decide +kernel

private theorem box27662_4_gram9_run : box27662_4_gram7_right.bind (run row27662Orientation.signs 27 0x52b9b5a892b7b2a68593ba738573a7539753a2539253b352527153219840954021303210987395732173807350437032437132717031) = box27662_4_gram9_run0 :=
  box27662_4_gram9_run0_eq

def box27662_4_gram9 : Tree 12 := .close 27 0x52b9b5a892b7b2a68593ba738573a7539753a2539253b352527153219840954021303210987395732173807350437032437132717031
private theorem box27662_4_gram9_checked : box27662_4_gram9.checkToFrom row27662Orientation.signs (fun _ => false) box27662_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box27662_4_gram9_run (by decide +kernel)

def box27662_4_gram7 : Tree 12 := .split 22 0xb193b352502121303210b5a8b083ba732130321085718541984021303210b187917321738073547132717031 3 7 (89334290776316) box27662_4_gram8 box27662_4_gram9
private theorem box27662_4_gram7_checked : box27662_4_gram7.checkToFrom row27662Orientation.signs (fun _ => false) box27662_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box27662_4_gram7_run box27662_4_gram7_left_eq box27662_4_gram7_right_eq box27662_4_gram8_checked box27662_4_gram9_checked

private def box27662_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_4_gram6_right.bind (run row27662Orientation.signs 2 0x85415471))).map Grid.toRows)
private def box27662_4_gram10_run0 : Option (Grid 12) := box27662_4_gram10_run0Rows.map Grid.ofRows
private theorem box27662_4_gram10_run0_eq : (box27662_4_gram6_right.bind (run row27662Orientation.signs 2 0x85415471)) = box27662_4_gram10_run0 := by decide +kernel

private theorem box27662_4_gram10_run : box27662_4_gram6_right.bind (run row27662Orientation.signs 2 0x85415471) = box27662_4_gram10_run0 :=
  box27662_4_gram10_run0_eq

private def box27662_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_4_gram10_run0 0 0 3 7 (89334290776316) false).map Grid.toRows)
private def box27662_4_gram10_left : Option (Grid 12) := box27662_4_gram10_leftRows.map Grid.ofRows
private theorem box27662_4_gram10_left_eq : splitChild? row27662Orientation.signs box27662_4_gram10_run0 0 0 3 7 (89334290776316) false = box27662_4_gram10_left := by decide +kernel

private def box27662_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_4_gram10_run0 0 0 3 7 (89334290776316) true).map Grid.toRows)
private def box27662_4_gram10_right : Option (Grid 12) := box27662_4_gram10_rightRows.map Grid.ofRows
private theorem box27662_4_gram10_right_eq : splitChild? row27662Orientation.signs box27662_4_gram10_run0 0 0 3 7 (89334290776316) true = box27662_4_gram10_right := by decide +kernel

private def box27662_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_4_gram10_left.bind (run row27662Orientation.signs 11 0x4371734143b9b4a8b3a7a4754375a783ba73a7535371))).map Grid.toRows)
private def box27662_4_gram11_run0 : Option (Grid 12) := box27662_4_gram11_run0Rows.map Grid.ofRows
private theorem box27662_4_gram11_run0_eq : (box27662_4_gram10_left.bind (run row27662Orientation.signs 11 0x4371734143b9b4a8b3a7a4754375a783ba73a7535371)) = box27662_4_gram11_run0 := by decide +kernel

private theorem box27662_4_gram11_run : box27662_4_gram10_left.bind (run row27662Orientation.signs 11 0x4371734143b9b4a8b3a7a4754375a783ba73a7535371) = box27662_4_gram11_run0 :=
  box27662_4_gram11_run0_eq

def box27662_4_gram11 : Tree 12 := .close 11 0x4371734143b9b4a8b3a7a4754375a783ba73a7535371
private theorem box27662_4_gram11_checked : box27662_4_gram11.checkToFrom row27662Orientation.signs (fun _ => false) box27662_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box27662_4_gram11_run (by decide +kernel)

private def box27662_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_4_gram10_right.bind (run row27662Orientation.signs 9 0x321021303210502121303210a78395733271))).map Grid.toRows)
private def box27662_4_gram12_run0 : Option (Grid 12) := box27662_4_gram12_run0Rows.map Grid.ofRows
private theorem box27662_4_gram12_run0_eq : (box27662_4_gram10_right.bind (run row27662Orientation.signs 9 0x321021303210502121303210a78395733271)) = box27662_4_gram12_run0 := by decide +kernel

private theorem box27662_4_gram12_run : box27662_4_gram10_right.bind (run row27662Orientation.signs 9 0x321021303210502121303210a78395733271) = box27662_4_gram12_run0 :=
  box27662_4_gram12_run0_eq

private def box27662_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_4_gram12_run0 0 0 1 7 (-76570603285807) false).map Grid.toRows)
private def box27662_4_gram12_left : Option (Grid 12) := box27662_4_gram12_leftRows.map Grid.ofRows
private theorem box27662_4_gram12_left_eq : splitChild? row27662Orientation.signs box27662_4_gram12_run0 0 0 1 7 (-76570603285807) false = box27662_4_gram12_left := by decide +kernel

private def box27662_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_4_gram12_run0 0 0 1 7 (-76570603285807) true).map Grid.toRows)
private def box27662_4_gram12_right : Option (Grid 12) := box27662_4_gram12_rightRows.map Grid.ofRows
private theorem box27662_4_gram12_right_eq : splitChild? row27662Orientation.signs box27662_4_gram12_run0 0 0 1 7 (-76570603285807) true = box27662_4_gram12_right := by decide +kernel

private def box27662_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_4_gram12_left.bind (run row27662Orientation.signs 19 0x504343515031502153b9b5a8b3a7ba73a7538571537153219540213081735043547143713271))).map Grid.toRows)
private def box27662_4_gram13_run0 : Option (Grid 12) := box27662_4_gram13_run0Rows.map Grid.ofRows
private theorem box27662_4_gram13_run0_eq : (box27662_4_gram12_left.bind (run row27662Orientation.signs 19 0x504343515031502153b9b5a8b3a7ba73a7538571537153219540213081735043547143713271)) = box27662_4_gram13_run0 := by decide +kernel

private theorem box27662_4_gram13_run : box27662_4_gram12_left.bind (run row27662Orientation.signs 19 0x504343515031502153b9b5a8b3a7ba73a7538571537153219540213081735043547143713271) = box27662_4_gram13_run0 :=
  box27662_4_gram13_run0_eq

def box27662_4_gram13 : Tree 12 := .close 19 0x504343515031502153b9b5a8b3a7ba73a7538571537153219540213081735043547143713271
private theorem box27662_4_gram13_checked : box27662_4_gram13.checkToFrom row27662Orientation.signs (fun _ => false) box27662_4_gram12_left = true :=
  Tree.checkToFrom_close_eq box27662_4_gram13_run (by decide +kernel)

private def box27662_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_4_gram12_right.bind (run row27662Orientation.signs 10 0x9043437143b9b4a8b3a7a475ba73a75354715371))).map Grid.toRows)
private def box27662_4_gram14_run0 : Option (Grid 12) := box27662_4_gram14_run0Rows.map Grid.ofRows
private theorem box27662_4_gram14_run0_eq : (box27662_4_gram12_right.bind (run row27662Orientation.signs 10 0x9043437143b9b4a8b3a7a475ba73a75354715371)) = box27662_4_gram14_run0 := by decide +kernel

private theorem box27662_4_gram14_run : box27662_4_gram12_right.bind (run row27662Orientation.signs 10 0x9043437143b9b4a8b3a7a475ba73a75354715371) = box27662_4_gram14_run0 :=
  box27662_4_gram14_run0_eq

def box27662_4_gram14 : Tree 12 := .close 10 0x9043437143b9b4a8b3a7a475ba73a75354715371
private theorem box27662_4_gram14_checked : box27662_4_gram14.checkToFrom row27662Orientation.signs (fun _ => false) box27662_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box27662_4_gram14_run (by decide +kernel)

def box27662_4_gram12 : Tree 12 := .split 9 0x321021303210502121303210a78395733271 1 7 (-76570603285807) box27662_4_gram13 box27662_4_gram14
private theorem box27662_4_gram12_checked : box27662_4_gram12.checkToFrom row27662Orientation.signs (fun _ => false) box27662_4_gram10_right = true :=
  Tree.checkToFrom_split_eq box27662_4_gram12_run box27662_4_gram12_left_eq box27662_4_gram12_right_eq box27662_4_gram13_checked box27662_4_gram14_checked

def box27662_4_gram10 : Tree 12 := .split 2 0x85415471 3 7 (89334290776316) box27662_4_gram11 box27662_4_gram12
private theorem box27662_4_gram10_checked : box27662_4_gram10.checkToFrom row27662Orientation.signs (fun _ => false) box27662_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box27662_4_gram10_run box27662_4_gram10_left_eq box27662_4_gram10_right_eq box27662_4_gram11_checked box27662_4_gram12_checked

def box27662_4_gram6 : Tree 12 := .split 1 0xa753 1 7 (-88303735957386) box27662_4_gram7 box27662_4_gram10
private theorem box27662_4_gram6_checked : box27662_4_gram6.checkToFrom row27662Orientation.signs (fun _ => false) box27662_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box27662_4_gram6_run box27662_4_gram6_left_eq box27662_4_gram6_right_eq box27662_4_gram7_checked box27662_4_gram10_checked

def box27662_4_gram4 : Tree 12 := .split 0 0x0 3 7 (67055519097702) box27662_4_gram5 box27662_4_gram6
private theorem box27662_4_gram4_checked : box27662_4_gram4.checkToFrom row27662Orientation.signs (fun _ => false) box27662_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box27662_4_gram4_run box27662_4_gram4_left_eq box27662_4_gram4_right_eq box27662_4_gram5_checked box27662_4_gram6_checked

private def box27662_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_4_gram3_right.bind (run row27662Orientation.signs 32 0x4371734143b9b4a8b3a7a475a753a781ba7154715371734143b9a1b8b4a8a475b19471549143ba71b4715471b37143b9b4a8a475a175b194b384b17471549143b471547143b9b4a8b3a7a475b194b1747154a783ba739143547143b9b4a873a8b3a7a4757154ba73a7535471a78571548571547171545471854171545471))).map Grid.toRows)
private def box27662_4_gram15_run0 : Option (Grid 12) := box27662_4_gram15_run0Rows.map Grid.ofRows
private theorem box27662_4_gram15_run0_eq : (box27662_4_gram3_right.bind (run row27662Orientation.signs 32 0x4371734143b9b4a8b3a7a475a753a781ba7154715371734143b9a1b8b4a8a475b19471549143ba71b4715471b37143b9b4a8a475a175b194b384b17471549143b471547143b9b4a8b3a7a475b194b1747154a783ba739143547143b9b4a873a8b3a7a4757154ba73a7535471a78571548571547171545471854171545471)) = box27662_4_gram15_run0 := by decide +kernel

private def box27662_4_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_4_gram15_run0.bind (run row27662Orientation.signs 31 0x4371734143b9b4a8b3a7a475a753a781ba7154715371734143b9a1b8b4a8a475b19471549143ba71b4715471b37143b9b4a8a475a175b194b384b1747154))).map Grid.toRows)
private def box27662_4_gram15_run32 : Option (Grid 12) := box27662_4_gram15_run32Rows.map Grid.ofRows
private theorem box27662_4_gram15_run32_eq : (box27662_4_gram15_run0.bind (run row27662Orientation.signs 31 0x4371734143b9b4a8b3a7a475a753a781ba7154715371734143b9a1b8b4a8a475b19471549143ba71b4715471b37143b9b4a8a475a175b194b384b1747154)) = box27662_4_gram15_run32 := by decide +kernel

private theorem box27662_4_gram15_run : box27662_4_gram3_right.bind (run row27662Orientation.signs 63 0x4371734143b9b4a8b3a7a475a753a781ba7154715371734143b9a1b8b4a8a475b19471549143ba71b4715471b37143b9b4a8a475a175b194b384b17471549143b471547143b9b4a8b3a7a475b194b1747154a783ba739143547143b9b4a873a8b3a7a4757154ba73a7535471a78571548571547171545471854171545471) = box27662_4_gram15_run32 :=
  run_from_eq row27662Orientation.signs 32 31 0x4371734143b9b4a8b3a7a475a753a781ba7154715371734143b9a1b8b4a8a475b19471549143ba71b4715471b37143b9b4a8a475a175b194b384b17471549143b471547143b9b4a8b3a7a475b194b1747154a783ba739143547143b9b4a873a8b3a7a4757154ba73a7535471a78571548571547171545471854171545471 box27662_4_gram15_run0_eq (box27662_4_gram15_run32_eq)

def box27662_4_gram15 : Tree 12 := .close 63 0x4371734143b9b4a8b3a7a475a753a781ba7154715371734143b9a1b8b4a8a475b19471549143ba71b4715471b37143b9b4a8a475a175b194b384b17471549143b471547143b9b4a8b3a7a475b194b1747154a783ba739143547143b9b4a873a8b3a7a4757154ba73a7535471a78571548571547171545471854171545471
private theorem box27662_4_gram15_checked : box27662_4_gram15.checkToFrom row27662Orientation.signs (fun _ => false) box27662_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box27662_4_gram15_run (by decide +kernel)

def box27662_4_gram3 : Tree 12 := .split 2 0xb387a783 1 7 (-64837470614227) box27662_4_gram4 box27662_4_gram15
private theorem box27662_4_gram3_checked : box27662_4_gram3.checkToFrom row27662Orientation.signs (fun _ => false) box27662_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box27662_4_gram3_run box27662_4_gram3_left_eq box27662_4_gram3_right_eq box27662_4_gram4_checked box27662_4_gram15_checked

private def box27662_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_4_gram2_right.bind (run row27662Orientation.signs 15 0x3210739595402130321050212130321021303210b397327595735473a753))).map Grid.toRows)
private def box27662_4_gram16_run0 : Option (Grid 12) := box27662_4_gram16_run0Rows.map Grid.ofRows
private theorem box27662_4_gram16_run0_eq : (box27662_4_gram2_right.bind (run row27662Orientation.signs 15 0x3210739595402130321050212130321021303210b397327595735473a753)) = box27662_4_gram16_run0 := by decide +kernel

private theorem box27662_4_gram16_run : box27662_4_gram2_right.bind (run row27662Orientation.signs 15 0x3210739595402130321050212130321021303210b397327595735473a753) = box27662_4_gram16_run0 :=
  box27662_4_gram16_run0_eq

private def box27662_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_4_gram16_run0 0 0 1 7 (-64837470614227) false).map Grid.toRows)
private def box27662_4_gram16_left : Option (Grid 12) := box27662_4_gram16_leftRows.map Grid.ofRows
private theorem box27662_4_gram16_left_eq : splitChild? row27662Orientation.signs box27662_4_gram16_run0 0 0 1 7 (-64837470614227) false = box27662_4_gram16_left := by decide +kernel

private def box27662_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_4_gram16_run0 0 0 1 7 (-64837470614227) true).map Grid.toRows)
private def box27662_4_gram16_right : Option (Grid 12) := box27662_4_gram16_rightRows.map Grid.ofRows
private theorem box27662_4_gram16_right_eq : splitChild? row27662Orientation.signs box27662_4_gram16_run0 0 0 1 7 (-64837470614227) true = box27662_4_gram16_right := by decide +kernel

private def box27662_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_4_gram16_left.bind (run row27662Orientation.signs 32 0x71522130321052b9b5a892b7b2a6ba75b5939753a2539253b3528532b581b2717321532121303210b5a8b19795738273975371329541ba21852173215321213032108273a2537321532121303210a175b1939173217382713271))).map Grid.toRows)
private def box27662_4_gram17_run0 : Option (Grid 12) := box27662_4_gram17_run0Rows.map Grid.ofRows
private theorem box27662_4_gram17_run0_eq : (box27662_4_gram16_left.bind (run row27662Orientation.signs 32 0x71522130321052b9b5a892b7b2a6ba75b5939753a2539253b3528532b581b2717321532121303210b5a8b19795738273975371329541ba21852173215321213032108273a2537321532121303210a175b1939173217382713271)) = box27662_4_gram17_run0 := by decide +kernel

private def box27662_4_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_4_gram17_run0.bind (run row27662Orientation.signs 13 0x71522130321052b9b5a892b7b2a6ba75b5939753a2539253b352))).map Grid.toRows)
private def box27662_4_gram17_run32 : Option (Grid 12) := box27662_4_gram17_run32Rows.map Grid.ofRows
private theorem box27662_4_gram17_run32_eq : (box27662_4_gram17_run0.bind (run row27662Orientation.signs 13 0x71522130321052b9b5a892b7b2a6ba75b5939753a2539253b352)) = box27662_4_gram17_run32 := by decide +kernel

private theorem box27662_4_gram17_run : box27662_4_gram16_left.bind (run row27662Orientation.signs 45 0x71522130321052b9b5a892b7b2a6ba75b5939753a2539253b3528532b581b2717321532121303210b5a8b19795738273975371329541ba21852173215321213032108273a2537321532121303210a175b1939173217382713271) = box27662_4_gram17_run32 :=
  run_from_eq row27662Orientation.signs 32 13 0x71522130321052b9b5a892b7b2a6ba75b5939753a2539253b3528532b581b2717321532121303210b5a8b19795738273975371329541ba21852173215321213032108273a2537321532121303210a175b1939173217382713271 box27662_4_gram17_run0_eq (box27662_4_gram17_run32_eq)

def box27662_4_gram17 : Tree 12 := .close 45 0x71522130321052b9b5a892b7b2a6ba75b5939753a2539253b3528532b581b2717321532121303210b5a8b19795738273975371329541ba21852173215321213032108273a2537321532121303210a175b1939173217382713271
private theorem box27662_4_gram17_checked : box27662_4_gram17.checkToFrom row27662Orientation.signs (fun _ => false) box27662_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box27662_4_gram17_run (by decide +kernel)

private def box27662_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_4_gram16_right.bind (run row27662Orientation.signs 32 0xb975975495a3b593b3525321954021303210a9b8b5a8a975ba71a971857154713271405150219840a9302130b197b187a785a175a08471549143a04380438571547143713271405197317154a4535043a052547143718541a4757154b193914354714371))).map Grid.toRows)
private def box27662_4_gram18_run0 : Option (Grid 12) := box27662_4_gram18_run0Rows.map Grid.ofRows
private theorem box27662_4_gram18_run0_eq : (box27662_4_gram16_right.bind (run row27662Orientation.signs 32 0xb975975495a3b593b3525321954021303210a9b8b5a8a975ba71a971857154713271405150219840a9302130b197b187a785a175a08471549143a04380438571547143713271405197317154a4535043a052547143718541a4757154b193914354714371)) = box27662_4_gram18_run0 := by decide +kernel

private def box27662_4_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_4_gram18_run0.bind (run row27662Orientation.signs 18 0xb975975495a3b593b3525321954021303210a9b8b5a8a975ba71a9718571547132714051))).map Grid.toRows)
private def box27662_4_gram18_run32 : Option (Grid 12) := box27662_4_gram18_run32Rows.map Grid.ofRows
private theorem box27662_4_gram18_run32_eq : (box27662_4_gram18_run0.bind (run row27662Orientation.signs 18 0xb975975495a3b593b3525321954021303210a9b8b5a8a975ba71a9718571547132714051)) = box27662_4_gram18_run32 := by decide +kernel

private theorem box27662_4_gram18_run : box27662_4_gram16_right.bind (run row27662Orientation.signs 50 0xb975975495a3b593b3525321954021303210a9b8b5a8a975ba71a971857154713271405150219840a9302130b197b187a785a175a08471549143a04380438571547143713271405197317154a4535043a052547143718541a4757154b193914354714371) = box27662_4_gram18_run32 :=
  run_from_eq row27662Orientation.signs 32 18 0xb975975495a3b593b3525321954021303210a9b8b5a8a975ba71a971857154713271405150219840a9302130b197b187a785a175a08471549143a04380438571547143713271405197317154a4535043a052547143718541a4757154b193914354714371 box27662_4_gram18_run0_eq (box27662_4_gram18_run32_eq)

def box27662_4_gram18 : Tree 12 := .close 50 0xb975975495a3b593b3525321954021303210a9b8b5a8a975ba71a971857154713271405150219840a9302130b197b187a785a175a08471549143a04380438571547143713271405197317154a4535043a052547143718541a4757154b193914354714371
private theorem box27662_4_gram18_checked : box27662_4_gram18.checkToFrom row27662Orientation.signs (fun _ => false) box27662_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box27662_4_gram18_run (by decide +kernel)

def box27662_4_gram16 : Tree 12 := .split 15 0x3210739595402130321050212130321021303210b397327595735473a753 1 7 (-64837470614227) box27662_4_gram17 box27662_4_gram18
private theorem box27662_4_gram16_checked : box27662_4_gram16.checkToFrom row27662Orientation.signs (fun _ => false) box27662_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box27662_4_gram16_run box27662_4_gram16_left_eq box27662_4_gram16_right_eq box27662_4_gram17_checked box27662_4_gram18_checked

def box27662_4_gram2 : Tree 12 := .split 1 0x9574 3 7 (111613062454931) box27662_4_gram3 box27662_4_gram16
private theorem box27662_4_gram2_checked : box27662_4_gram2.checkToFrom row27662Orientation.signs (fun _ => false) box27662_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27662_4_gram2_run box27662_4_gram2_left_eq box27662_4_gram2_right_eq box27662_4_gram3_checked box27662_4_gram16_checked

def box27662_4_gram0 : Tree 12 := .split 6 0xb27697b476b2a15243909240 1 7 (-111770001300544) box27662_4_gram1 box27662_4_gram2
private theorem box27662_4_gram0_checked : box27662_4_gram0.checkToFrom row27662Orientation.signs (fun _ => false) box27662_4_start = true :=
  Tree.checkToFrom_split_eq box27662_4_gram0_run box27662_4_gram0_left_eq box27662_4_gram0_right_eq box27662_4_gram1_checked box27662_4_gram2_checked

def box27662_4 : CoherenceTree 12 := .box box27662_4_gram0

theorem box27662_4_checked : box27662_4.withAngles row27662Pattern row27662Orientation.signs row27662Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27662Pattern) (s := row27662Orientation.signs) (cuts := row27662Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27662_4_gram0)
    box27662_4_start_eq box27662_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
