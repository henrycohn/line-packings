module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22007 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box22007_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22007Pattern row22007Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box22007_15_start : Option (Grid 12) := box22007_15_startRows.map Grid.ofRows
theorem box22007_15_start_eq : (some (angleStart row22007Pattern row22007Cuts (209329421742506, 209698857649439))) = box22007_15_start := by decide +kernel

def box22007_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_15_start.bind (run row22007Orientation.signs 13 0x2153213032102153213032102153321021538531946021303210))).map Grid.toRows)
def box22007_15_gram0_run0 : Option (Grid 12) := box22007_15_gram0_run0Rows.map Grid.ofRows
theorem box22007_15_gram0_run0_eq : (box22007_15_start.bind (run row22007Orientation.signs 13 0x2153213032102153213032102153321021538531946021303210)) = box22007_15_gram0_run0 := by decide +kernel

theorem box22007_15_gram0_run : box22007_15_start.bind (run row22007Orientation.signs 13 0x2153213032102153213032102153321021538531946021303210) = box22007_15_gram0_run0 :=
  box22007_15_gram0_run0_eq

def box22007_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_15_gram0_run0 0 0 0 7 (130106808291660) false).map Grid.toRows)
def box22007_15_gram0_left : Option (Grid 12) := box22007_15_gram0_leftRows.map Grid.ofRows
theorem box22007_15_gram0_left_eq : splitChild? row22007Orientation.signs box22007_15_gram0_run0 0 0 0 7 (130106808291660) false = box22007_15_gram0_left := by decide +kernel

def box22007_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_15_gram0_run0 0 0 0 7 (130106808291660) true).map Grid.toRows)
def box22007_15_gram0_right : Option (Grid 12) := box22007_15_gram0_rightRows.map Grid.ofRows
theorem box22007_15_gram0_right_eq : splitChild? row22007Orientation.signs box22007_15_gram0_run0 0 0 0 7 (130106808291660) true = box22007_15_gram0_right := by decide +kernel

def box22007_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_15_gram0_right.bind (run row22007Orientation.signs 5 0x21533210215321303210))).map Grid.toRows)
def box22007_15_gram2_run0 : Option (Grid 12) := box22007_15_gram2_run0Rows.map Grid.ofRows
theorem box22007_15_gram2_run0_eq : (box22007_15_gram0_right.bind (run row22007Orientation.signs 5 0x21533210215321303210)) = box22007_15_gram2_run0 := by decide +kernel

theorem box22007_15_gram2_run : box22007_15_gram0_right.bind (run row22007Orientation.signs 5 0x21533210215321303210) = box22007_15_gram2_run0 :=
  box22007_15_gram2_run0_eq

def box22007_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_15_gram2_run0 0 0 0 7 (169902832970549) false).map Grid.toRows)
def box22007_15_gram2_left : Option (Grid 12) := box22007_15_gram2_leftRows.map Grid.ofRows
theorem box22007_15_gram2_left_eq : splitChild? row22007Orientation.signs box22007_15_gram2_run0 0 0 0 7 (169902832970549) false = box22007_15_gram2_left := by decide +kernel

def box22007_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_15_gram2_run0 0 0 0 7 (169902832970549) true).map Grid.toRows)
def box22007_15_gram2_right : Option (Grid 12) := box22007_15_gram2_rightRows.map Grid.ofRows
theorem box22007_15_gram2_right_eq : splitChild? row22007Orientation.signs box22007_15_gram2_run0 0 0 0 7 (169902832970549) true = box22007_15_gram2_right := by decide +kernel

def box22007_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_15_gram2_left.bind (run row22007Orientation.signs 2 0x60727420))).map Grid.toRows)
def box22007_15_gram3_run0 : Option (Grid 12) := box22007_15_gram3_run0Rows.map Grid.ofRows
theorem box22007_15_gram3_run0_eq : (box22007_15_gram2_left.bind (run row22007Orientation.signs 2 0x60727420)) = box22007_15_gram3_run0 := by decide +kernel

theorem box22007_15_gram3_run : box22007_15_gram2_left.bind (run row22007Orientation.signs 2 0x60727420) = box22007_15_gram3_run0 :=
  box22007_15_gram3_run0_eq

def box22007_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_15_gram3_run0 0 0 1 2 (88202709849727) false).map Grid.toRows)
def box22007_15_gram3_left : Option (Grid 12) := box22007_15_gram3_leftRows.map Grid.ofRows
theorem box22007_15_gram3_left_eq : splitChild? row22007Orientation.signs box22007_15_gram3_run0 0 0 1 2 (88202709849727) false = box22007_15_gram3_left := by decide +kernel

def box22007_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_15_gram3_run0 0 0 1 2 (88202709849727) true).map Grid.toRows)
def box22007_15_gram3_right : Option (Grid 12) := box22007_15_gram3_rightRows.map Grid.ofRows
theorem box22007_15_gram3_right_eq : splitChild? row22007Orientation.signs box22007_15_gram3_run0 0 0 1 2 (88202709849727) true = box22007_15_gram3_right := by decide +kernel

theorem box22007_15_gram32_run : box22007_15_gram2_right.bind (run row22007Orientation.signs 0 0x0) = box22007_15_gram2_right :=
  run_from_zero row22007Orientation.signs 0 box22007_15_gram2_right

def box22007_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_15_gram2_right 0 0 1 2 (88202709849727) false).map Grid.toRows)
def box22007_15_gram32_left : Option (Grid 12) := box22007_15_gram32_leftRows.map Grid.ofRows
theorem box22007_15_gram32_left_eq : splitChild? row22007Orientation.signs box22007_15_gram2_right 0 0 1 2 (88202709849727) false = box22007_15_gram32_left := by decide +kernel

def box22007_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_15_gram2_right 0 0 1 2 (88202709849727) true).map Grid.toRows)
def box22007_15_gram32_right : Option (Grid 12) := box22007_15_gram32_rightRows.map Grid.ofRows
theorem box22007_15_gram32_right_eq : splitChild? row22007Orientation.signs box22007_15_gram2_right 0 0 1 2 (88202709849727) true = box22007_15_gram32_right := by decide +kernel

def box22007_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_15_gram32_left.bind (run row22007Orientation.signs 5 0x65425432532143213210))).map Grid.toRows)
def box22007_15_gram33_run0 : Option (Grid 12) := box22007_15_gram33_run0Rows.map Grid.ofRows
theorem box22007_15_gram33_run0_eq : (box22007_15_gram32_left.bind (run row22007Orientation.signs 5 0x65425432532143213210)) = box22007_15_gram33_run0 := by decide +kernel

theorem box22007_15_gram33_run : box22007_15_gram32_left.bind (run row22007Orientation.signs 5 0x65425432532143213210) = box22007_15_gram33_run0 :=
  box22007_15_gram33_run0_eq

def box22007_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_15_gram33_run0 0 0 0 7 (189800845309994) false).map Grid.toRows)
def box22007_15_gram33_left : Option (Grid 12) := box22007_15_gram33_leftRows.map Grid.ofRows
theorem box22007_15_gram33_left_eq : splitChild? row22007Orientation.signs box22007_15_gram33_run0 0 0 0 7 (189800845309994) false = box22007_15_gram33_left := by decide +kernel

def box22007_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_15_gram33_run0 0 0 0 7 (189800845309994) true).map Grid.toRows)
def box22007_15_gram33_right : Option (Grid 12) := box22007_15_gram33_rightRows.map Grid.ofRows
theorem box22007_15_gram33_right_eq : splitChild? row22007Orientation.signs box22007_15_gram33_run0 0 0 0 7 (189800845309994) true = box22007_15_gram33_right := by decide +kernel

def box22007_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_15_gram33_left.bind (run row22007Orientation.signs 1 0x7420))).map Grid.toRows)
def box22007_15_gram34_run0 : Option (Grid 12) := box22007_15_gram34_run0Rows.map Grid.ofRows
theorem box22007_15_gram34_run0_eq : (box22007_15_gram33_left.bind (run row22007Orientation.signs 1 0x7420)) = box22007_15_gram34_run0 := by decide +kernel

theorem box22007_15_gram34_run : box22007_15_gram33_left.bind (run row22007Orientation.signs 1 0x7420) = box22007_15_gram34_run0 :=
  box22007_15_gram34_run0_eq

def box22007_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_15_gram34_run0 0 0 1 2 (73336734543803) false).map Grid.toRows)
def box22007_15_gram34_left : Option (Grid 12) := box22007_15_gram34_leftRows.map Grid.ofRows
theorem box22007_15_gram34_left_eq : splitChild? row22007Orientation.signs box22007_15_gram34_run0 0 0 1 2 (73336734543803) false = box22007_15_gram34_left := by decide +kernel

def box22007_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_15_gram34_run0 0 0 1 2 (73336734543803) true).map Grid.toRows)
def box22007_15_gram34_right : Option (Grid 12) := box22007_15_gram34_rightRows.map Grid.ofRows
theorem box22007_15_gram34_right_eq : splitChild? row22007Orientation.signs box22007_15_gram34_run0 0 0 1 2 (73336734543803) true = box22007_15_gram34_right := by decide +kernel

def box22007_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_15_gram34_right.bind (run row22007Orientation.signs 4 0x8632827150217120))).map Grid.toRows)
def box22007_15_gram36_run0 : Option (Grid 12) := box22007_15_gram36_run0Rows.map Grid.ofRows
theorem box22007_15_gram36_run0_eq : (box22007_15_gram34_right.bind (run row22007Orientation.signs 4 0x8632827150217120)) = box22007_15_gram36_run0 := by decide +kernel

theorem box22007_15_gram36_run : box22007_15_gram34_right.bind (run row22007Orientation.signs 4 0x8632827150217120) = box22007_15_gram36_run0 :=
  box22007_15_gram36_run0_eq

def box22007_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_15_gram36_run0 0 0 0 7 (179851839140271) false).map Grid.toRows)
def box22007_15_gram36_left : Option (Grid 12) := box22007_15_gram36_leftRows.map Grid.ofRows
theorem box22007_15_gram36_left_eq : splitChild? row22007Orientation.signs box22007_15_gram36_run0 0 0 0 7 (179851839140271) false = box22007_15_gram36_left := by decide +kernel

def box22007_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_15_gram36_run0 0 0 0 7 (179851839140271) true).map Grid.toRows)
def box22007_15_gram36_right : Option (Grid 12) := box22007_15_gram36_rightRows.map Grid.ofRows
theorem box22007_15_gram36_right_eq : splitChild? row22007Orientation.signs box22007_15_gram36_run0 0 0 0 7 (179851839140271) true = box22007_15_gram36_right := by decide +kernel

def box22007_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_15_gram33_right.bind (run row22007Orientation.signs 3 0x863282717120))).map Grid.toRows)
def box22007_15_gram53_run0 : Option (Grid 12) := box22007_15_gram53_run0Rows.map Grid.ofRows
theorem box22007_15_gram53_run0_eq : (box22007_15_gram33_right.bind (run row22007Orientation.signs 3 0x863282717120)) = box22007_15_gram53_run0 := by decide +kernel

theorem box22007_15_gram53_run : box22007_15_gram33_right.bind (run row22007Orientation.signs 3 0x863282717120) = box22007_15_gram53_run0 :=
  box22007_15_gram53_run0_eq

def box22007_15_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_15_gram53_run0 0 0 1 2 (73336734543803) false).map Grid.toRows)
def box22007_15_gram53_left : Option (Grid 12) := box22007_15_gram53_leftRows.map Grid.ofRows
theorem box22007_15_gram53_left_eq : splitChild? row22007Orientation.signs box22007_15_gram53_run0 0 0 1 2 (73336734543803) false = box22007_15_gram53_left := by decide +kernel

def box22007_15_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_15_gram53_run0 0 0 1 2 (73336734543803) true).map Grid.toRows)
def box22007_15_gram53_right : Option (Grid 12) := box22007_15_gram53_rightRows.map Grid.ofRows
theorem box22007_15_gram53_right_eq : splitChild? row22007Orientation.signs box22007_15_gram53_run0 0 0 1 2 (73336734543803) true = box22007_15_gram53_right := by decide +kernel

def box22007_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_15_gram53_right.bind (run row22007Orientation.signs 3 0x745150217120))).map Grid.toRows)
def box22007_15_gram55_run0 : Option (Grid 12) := box22007_15_gram55_run0Rows.map Grid.ofRows
theorem box22007_15_gram55_run0_eq : (box22007_15_gram53_right.bind (run row22007Orientation.signs 3 0x745150217120)) = box22007_15_gram55_run0 := by decide +kernel

theorem box22007_15_gram55_run : box22007_15_gram53_right.bind (run row22007Orientation.signs 3 0x745150217120) = box22007_15_gram55_run0 :=
  box22007_15_gram55_run0_eq

def box22007_15_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_15_gram55_run0 0 0 0 7 (199749851479716) false).map Grid.toRows)
def box22007_15_gram55_left : Option (Grid 12) := box22007_15_gram55_leftRows.map Grid.ofRows
theorem box22007_15_gram55_left_eq : splitChild? row22007Orientation.signs box22007_15_gram55_run0 0 0 0 7 (199749851479716) false = box22007_15_gram55_left := by decide +kernel

def box22007_15_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_15_gram55_run0 0 0 0 7 (199749851479716) true).map Grid.toRows)
def box22007_15_gram55_right : Option (Grid 12) := box22007_15_gram55_rightRows.map Grid.ofRows
theorem box22007_15_gram55_right_eq : splitChild? row22007Orientation.signs box22007_15_gram55_run0 0 0 0 7 (199749851479716) true = box22007_15_gram55_right := by decide +kernel

def box22007_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_15_gram55_left.bind (run row22007Orientation.signs 11 0x42767460405154215476427674604051542165206072))).map Grid.toRows)
def box22007_15_gram56_run0 : Option (Grid 12) := box22007_15_gram56_run0Rows.map Grid.ofRows
theorem box22007_15_gram56_run0_eq : (box22007_15_gram55_left.bind (run row22007Orientation.signs 11 0x42767460405154215476427674604051542165206072)) = box22007_15_gram56_run0 := by decide +kernel

theorem box22007_15_gram56_run : box22007_15_gram55_left.bind (run row22007Orientation.signs 11 0x42767460405154215476427674604051542165206072) = box22007_15_gram56_run0 :=
  box22007_15_gram56_run0_eq

def box22007_15_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_15_gram56_run0 0 0 1 2 (80769722196765) false).map Grid.toRows)
def box22007_15_gram56_left : Option (Grid 12) := box22007_15_gram56_leftRows.map Grid.ofRows
theorem box22007_15_gram56_left_eq : splitChild? row22007Orientation.signs box22007_15_gram56_run0 0 0 1 2 (80769722196765) false = box22007_15_gram56_left := by decide +kernel

def box22007_15_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_15_gram56_run0 0 0 1 2 (80769722196765) true).map Grid.toRows)
def box22007_15_gram56_right : Option (Grid 12) := box22007_15_gram56_rightRows.map Grid.ofRows
theorem box22007_15_gram56_right_eq : splitChild? row22007Orientation.signs box22007_15_gram56_run0 0 0 1 2 (80769722196765) true = box22007_15_gram56_right := by decide +kernel

def box22007_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_15_gram55_right.bind (run row22007Orientation.signs 6 0xb152b265b690b06565206072))).map Grid.toRows)
def box22007_15_gram65_run0 : Option (Grid 12) := box22007_15_gram65_run0Rows.map Grid.ofRows
theorem box22007_15_gram65_run0_eq : (box22007_15_gram55_right.bind (run row22007Orientation.signs 6 0xb152b265b690b06565206072)) = box22007_15_gram65_run0 := by decide +kernel

theorem box22007_15_gram65_run : box22007_15_gram55_right.bind (run row22007Orientation.signs 6 0xb152b265b690b06565206072) = box22007_15_gram65_run0 :=
  box22007_15_gram65_run0_eq

def box22007_15_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_15_gram65_run0 0 0 1 2 (80769722196765) false).map Grid.toRows)
def box22007_15_gram65_left : Option (Grid 12) := box22007_15_gram65_leftRows.map Grid.ofRows
theorem box22007_15_gram65_left_eq : splitChild? row22007Orientation.signs box22007_15_gram65_run0 0 0 1 2 (80769722196765) false = box22007_15_gram65_left := by decide +kernel

def box22007_15_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_15_gram65_run0 0 0 1 2 (80769722196765) true).map Grid.toRows)
def box22007_15_gram65_right : Option (Grid 12) := box22007_15_gram65_rightRows.map Grid.ofRows
theorem box22007_15_gram65_right_eq : splitChild? row22007Orientation.signs box22007_15_gram65_run0 0 0 1 2 (80769722196765) true = box22007_15_gram65_right := by decide +kernel

def box22007_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_15_gram65_left.bind (run row22007Orientation.signs 32 0xa586a086a2b5a065a284843240514321a640a586a08654764276a2b58532827174514051542180217460a640a586a08654764276867585328132827174514051542180217460a640a086547642768675a06585328132827174514051542180217460a58654764276b265a68484328132b781827174514051b82154214321b69074607520652042768675b175b765b0656572617285328132b7818271745140517521542153215021746071203210))).map Grid.toRows)
def box22007_15_gram66_run0 : Option (Grid 12) := box22007_15_gram66_run0Rows.map Grid.ofRows
theorem box22007_15_gram66_run0_eq : (box22007_15_gram65_left.bind (run row22007Orientation.signs 32 0xa586a086a2b5a065a284843240514321a640a586a08654764276a2b58532827174514051542180217460a640a586a08654764276867585328132827174514051542180217460a640a086547642768675a06585328132827174514051542180217460a58654764276b265a68484328132b781827174514051b82154214321b69074607520652042768675b175b765b0656572617285328132b7818271745140517521542153215021746071203210)) = box22007_15_gram66_run0 := by decide +kernel

def box22007_15_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_15_gram66_run0.bind (run row22007Orientation.signs 32 0xa586a086a2b5a065a284843240514321a640a586a08654764276a2b58532827174514051542180217460a640a586a08654764276867585328132827174514051542180217460a640a086547642768675a06585328132827174514051542180217460a58654764276b265a6848432))).map Grid.toRows)
def box22007_15_gram66_run32 : Option (Grid 12) := box22007_15_gram66_run32Rows.map Grid.ofRows
theorem box22007_15_gram66_run32_eq : (box22007_15_gram66_run0.bind (run row22007Orientation.signs 32 0xa586a086a2b5a065a284843240514321a640a586a08654764276a2b58532827174514051542180217460a640a586a08654764276867585328132827174514051542180217460a640a086547642768675a06585328132827174514051542180217460a58654764276b265a6848432)) = box22007_15_gram66_run32 := by decide +kernel

def box22007_15_gram66_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_15_gram66_run32.bind (run row22007Orientation.signs 23 0xa586a086a2b5a065a284843240514321a640a586a08654764276a2b58532827174514051542180217460a640a586))).map Grid.toRows)
def box22007_15_gram66_run64 : Option (Grid 12) := box22007_15_gram66_run64Rows.map Grid.ofRows
theorem box22007_15_gram66_run64_eq : (box22007_15_gram66_run32.bind (run row22007Orientation.signs 23 0xa586a086a2b5a065a284843240514321a640a586a08654764276a2b58532827174514051542180217460a640a586)) = box22007_15_gram66_run64 := by decide +kernel

theorem box22007_15_gram66_run : box22007_15_gram65_left.bind (run row22007Orientation.signs 87 0xa586a086a2b5a065a284843240514321a640a586a08654764276a2b58532827174514051542180217460a640a586a08654764276867585328132827174514051542180217460a640a086547642768675a06585328132827174514051542180217460a58654764276b265a68484328132b781827174514051b82154214321b69074607520652042768675b175b765b0656572617285328132b7818271745140517521542153215021746071203210) = box22007_15_gram66_run64 :=
  run_from_eq row22007Orientation.signs 32 55 0xa586a086a2b5a065a284843240514321a640a586a08654764276a2b58532827174514051542180217460a640a586a08654764276867585328132827174514051542180217460a640a086547642768675a06585328132827174514051542180217460a58654764276b265a68484328132b781827174514051b82154214321b69074607520652042768675b175b765b0656572617285328132b7818271745140517521542153215021746071203210 box22007_15_gram66_run0_eq (run_from_eq row22007Orientation.signs 32 23 0xa586a086a2b5a065a284843240514321a640a586a08654764276a2b58532827174514051542180217460a640a586a08654764276867585328132827174514051542180217460a640a086547642768675a06585328132827174514051542180217460a58654764276b265a6848432 box22007_15_gram66_run32_eq (box22007_15_gram66_run64_eq))

def box22007_15_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_15_gram66_run64 0 0 0 7 (204724354564577) false).map Grid.toRows)
def box22007_15_gram66_left : Option (Grid 12) := box22007_15_gram66_leftRows.map Grid.ofRows
theorem box22007_15_gram66_left_eq : splitChild? row22007Orientation.signs box22007_15_gram66_run64 0 0 0 7 (204724354564577) false = box22007_15_gram66_left := by decide +kernel

def box22007_15_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_15_gram66_run64 0 0 0 7 (204724354564577) true).map Grid.toRows)
def box22007_15_gram66_right : Option (Grid 12) := box22007_15_gram66_rightRows.map Grid.ofRows
theorem box22007_15_gram66_right_eq : splitChild? row22007Orientation.signs box22007_15_gram66_run64 0 0 0 7 (204724354564577) true = box22007_15_gram66_right := by decide +kernel

def box22007_15_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_15_gram32_right.bind (run row22007Orientation.signs 7 0x6542543243212130321021303210))).map Grid.toRows)
def box22007_15_gram80_run0 : Option (Grid 12) := box22007_15_gram80_run0Rows.map Grid.ofRows
theorem box22007_15_gram80_run0_eq : (box22007_15_gram32_right.bind (run row22007Orientation.signs 7 0x6542543243212130321021303210)) = box22007_15_gram80_run0 := by decide +kernel

theorem box22007_15_gram80_run : box22007_15_gram32_right.bind (run row22007Orientation.signs 7 0x6542543243212130321021303210) = box22007_15_gram80_run0 :=
  box22007_15_gram80_run0_eq

def box22007_15_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_15_gram80_run0 0 0 0 7 (189800845309994) false).map Grid.toRows)
def box22007_15_gram80_left : Option (Grid 12) := box22007_15_gram80_leftRows.map Grid.ofRows
theorem box22007_15_gram80_left_eq : splitChild? row22007Orientation.signs box22007_15_gram80_run0 0 0 0 7 (189800845309994) false = box22007_15_gram80_left := by decide +kernel

def box22007_15_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_15_gram80_run0 0 0 0 7 (189800845309994) true).map Grid.toRows)
def box22007_15_gram80_right : Option (Grid 12) := box22007_15_gram80_rightRows.map Grid.ofRows
theorem box22007_15_gram80_right_eq : splitChild? row22007Orientation.signs box22007_15_gram80_run0 0 0 0 7 (189800845309994) true = box22007_15_gram80_right := by decide +kernel

def box22007_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_15_gram80_left.bind (run row22007Orientation.signs 5 0x86726072827174207120))).map Grid.toRows)
def box22007_15_gram81_run0 : Option (Grid 12) := box22007_15_gram81_run0Rows.map Grid.ofRows
theorem box22007_15_gram81_run0_eq : (box22007_15_gram80_left.bind (run row22007Orientation.signs 5 0x86726072827174207120)) = box22007_15_gram81_run0 := by decide +kernel

theorem box22007_15_gram81_run : box22007_15_gram80_left.bind (run row22007Orientation.signs 5 0x86726072827174207120) = box22007_15_gram81_run0 :=
  box22007_15_gram81_run0_eq

def box22007_15_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_15_gram81_run0 0 0 1 2 (98152901325997) false).map Grid.toRows)
def box22007_15_gram81_left : Option (Grid 12) := box22007_15_gram81_leftRows.map Grid.ofRows
theorem box22007_15_gram81_left_eq : splitChild? row22007Orientation.signs box22007_15_gram81_run0 0 0 1 2 (98152901325997) false = box22007_15_gram81_left := by decide +kernel

def box22007_15_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_15_gram81_run0 0 0 1 2 (98152901325997) true).map Grid.toRows)
def box22007_15_gram81_right : Option (Grid 12) := box22007_15_gram81_rightRows.map Grid.ofRows
theorem box22007_15_gram81_right_eq : splitChild? row22007Orientation.signs box22007_15_gram81_run0 0 0 1 2 (98152901325997) true = box22007_15_gram81_right := by decide +kernel

def box22007_15_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_15_gram80_right.bind (run row22007Orientation.signs 4 0x8632827173207120))).map Grid.toRows)
def box22007_15_gram96_run0 : Option (Grid 12) := box22007_15_gram96_run0Rows.map Grid.ofRows
theorem box22007_15_gram96_run0_eq : (box22007_15_gram80_right.bind (run row22007Orientation.signs 4 0x8632827173207120)) = box22007_15_gram96_run0 := by decide +kernel

theorem box22007_15_gram96_run : box22007_15_gram80_right.bind (run row22007Orientation.signs 4 0x8632827173207120) = box22007_15_gram96_run0 :=
  box22007_15_gram96_run0_eq

def box22007_15_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_15_gram96_run0 0 0 1 2 (98152901325997) false).map Grid.toRows)
def box22007_15_gram96_left : Option (Grid 12) := box22007_15_gram96_leftRows.map Grid.ofRows
theorem box22007_15_gram96_left_eq : splitChild? row22007Orientation.signs box22007_15_gram96_run0 0 0 1 2 (98152901325997) false = box22007_15_gram96_left := by decide +kernel

def box22007_15_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_15_gram96_run0 0 0 1 2 (98152901325997) true).map Grid.toRows)
def box22007_15_gram96_right : Option (Grid 12) := box22007_15_gram96_rightRows.map Grid.ofRows
theorem box22007_15_gram96_right_eq : splitChild? row22007Orientation.signs box22007_15_gram96_run0 0 0 1 2 (98152901325997) true = box22007_15_gram96_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
