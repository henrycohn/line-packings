module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part57.Row16963Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part57.Row16963Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 16963 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box16963_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row16963Pattern row16963Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box16963_8_start : Option (Grid 12) := box16963_8_startRows.map Grid.ofRows
private theorem box16963_8_start_eq : (some (angleStart row16963Pattern row16963Cuts (209329421742506, 209698857649439))) = box16963_8_start := by decide +kernel

private def box16963_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_8_start.bind (run row16963Orientation.signs 5 0x402121406542a0414021))).map Grid.toRows)
private def box16963_8_gram0_run0 : Option (Grid 12) := box16963_8_gram0_run0Rows.map Grid.ofRows
private theorem box16963_8_gram0_run0_eq : (box16963_8_start.bind (run row16963Orientation.signs 5 0x402121406542a0414021)) = box16963_8_gram0_run0 := by decide +kernel

private theorem box16963_8_gram0_run : box16963_8_start.bind (run row16963Orientation.signs 5 0x402121406542a0414021) = box16963_8_gram0_run0 :=
  box16963_8_gram0_run0_eq

private def box16963_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_8_gram0_run0 0 0 0 4 (70909893250011) false).map Grid.toRows)
private def box16963_8_gram0_left : Option (Grid 12) := box16963_8_gram0_leftRows.map Grid.ofRows
private theorem box16963_8_gram0_left_eq : splitChild? row16963Orientation.signs box16963_8_gram0_run0 0 0 0 4 (70909893250011) false = box16963_8_gram0_left := by decide +kernel

private def box16963_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_8_gram0_run0 0 0 0 4 (70909893250011) true).map Grid.toRows)
private def box16963_8_gram0_right : Option (Grid 12) := box16963_8_gram0_rightRows.map Grid.ofRows
private theorem box16963_8_gram0_right_eq : splitChild? row16963Orientation.signs box16963_8_gram0_run0 0 0 0 4 (70909893250011) true = box16963_8_gram0_right := by decide +kernel

private def box16963_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_8_gram0_left.bind (run row16963Orientation.signs 4 0xa096607270427064))).map Grid.toRows)
private def box16963_8_gram1_run0 : Option (Grid 12) := box16963_8_gram1_run0Rows.map Grid.ofRows
private theorem box16963_8_gram1_run0_eq : (box16963_8_gram0_left.bind (run row16963Orientation.signs 4 0xa096607270427064)) = box16963_8_gram1_run0 := by decide +kernel

private theorem box16963_8_gram1_run : box16963_8_gram0_left.bind (run row16963Orientation.signs 4 0xa096607270427064) = box16963_8_gram1_run0 :=
  box16963_8_gram1_run0_eq

private def box16963_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_8_gram1_run0 0 0 0 4 (50393132601806) false).map Grid.toRows)
private def box16963_8_gram1_left : Option (Grid 12) := box16963_8_gram1_leftRows.map Grid.ofRows
private theorem box16963_8_gram1_left_eq : splitChild? row16963Orientation.signs box16963_8_gram1_run0 0 0 0 4 (50393132601806) false = box16963_8_gram1_left := by decide +kernel

private def box16963_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_8_gram1_run0 0 0 0 4 (50393132601806) true).map Grid.toRows)
private def box16963_8_gram1_right : Option (Grid 12) := box16963_8_gram1_rightRows.map Grid.ofRows
private theorem box16963_8_gram1_right_eq : splitChild? row16963Orientation.signs box16963_8_gram1_run0 0 0 0 4 (50393132601806) true = box16963_8_gram1_right := by decide +kernel

private def box16963_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_8_gram1_left.bind (run row16963Orientation.signs 2 0x60727042))).map Grid.toRows)
private def box16963_8_gram2_run0 : Option (Grid 12) := box16963_8_gram2_run0Rows.map Grid.ofRows
private theorem box16963_8_gram2_run0_eq : (box16963_8_gram1_left.bind (run row16963Orientation.signs 2 0x60727042)) = box16963_8_gram2_run0 := by decide +kernel

private theorem box16963_8_gram2_run : box16963_8_gram1_left.bind (run row16963Orientation.signs 2 0x60727042) = box16963_8_gram2_run0 :=
  box16963_8_gram2_run0_eq

private def box16963_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_8_gram2_run0 0 0 0 4 (40134752277704) false).map Grid.toRows)
private def box16963_8_gram2_left : Option (Grid 12) := box16963_8_gram2_leftRows.map Grid.ofRows
private theorem box16963_8_gram2_left_eq : splitChild? row16963Orientation.signs box16963_8_gram2_run0 0 0 0 4 (40134752277704) false = box16963_8_gram2_left := by decide +kernel

private def box16963_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_8_gram2_run0 0 0 0 4 (40134752277704) true).map Grid.toRows)
private def box16963_8_gram2_right : Option (Grid 12) := box16963_8_gram2_rightRows.map Grid.ofRows
private theorem box16963_8_gram2_right_eq : splitChild? row16963Orientation.signs box16963_8_gram2_run0 0 0 0 4 (40134752277704) true = box16963_8_gram2_right := by decide +kernel

private def box16963_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_8_gram2_left.bind (run row16963Orientation.signs 32 0xa940942092a4a25492549054a04250429460954054bab4a5a2549043b49054bab0a6b4a5a09454a2b062b042b690b49094609260b0a6a276a2b5b2a5a794a0949043b042b4909460a640a240b097b0a6a2b5b7a5b2a5a794a094904397609460a240a094904360727042a04194604310))).map Grid.toRows)
private def box16963_8_gram3_run0 : Option (Grid 12) := box16963_8_gram3_run0Rows.map Grid.ofRows
private theorem box16963_8_gram3_run0_eq : (box16963_8_gram2_left.bind (run row16963Orientation.signs 32 0xa940942092a4a25492549054a04250429460954054bab4a5a2549043b49054bab0a6b4a5a09454a2b062b042b690b49094609260b0a6a276a2b5b2a5a794a0949043b042b4909460a640a240b097b0a6a2b5b7a5b2a5a794a094904397609460a240a094904360727042a04194604310)) = box16963_8_gram3_run0 := by decide +kernel

private def box16963_8_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_8_gram3_run0.bind (run row16963Orientation.signs 24 0xa940942092a4a25492549054a04250429460954054bab4a5a2549043b49054bab0a6b4a5a09454a2b062b042b690b490))).map Grid.toRows)
private def box16963_8_gram3_run32 : Option (Grid 12) := box16963_8_gram3_run32Rows.map Grid.ofRows
private theorem box16963_8_gram3_run32_eq : (box16963_8_gram3_run0.bind (run row16963Orientation.signs 24 0xa940942092a4a25492549054a04250429460954054bab4a5a2549043b49054bab0a6b4a5a09454a2b062b042b690b490)) = box16963_8_gram3_run32 := by decide +kernel

private theorem box16963_8_gram3_run : box16963_8_gram2_left.bind (run row16963Orientation.signs 56 0xa940942092a4a25492549054a04250429460954054bab4a5a2549043b49054bab0a6b4a5a09454a2b062b042b690b49094609260b0a6a276a2b5b2a5a794a0949043b042b4909460a640a240b097b0a6a2b5b7a5b2a5a794a094904397609460a240a094904360727042a04194604310) = box16963_8_gram3_run32 :=
  run_from_eq row16963Orientation.signs 32 24 0xa940942092a4a25492549054a04250429460954054bab4a5a2549043b49054bab0a6b4a5a09454a2b062b042b690b49094609260b0a6a276a2b5b2a5a794a0949043b042b4909460a640a240b097b0a6a2b5b7a5b2a5a794a094904397609460a240a094904360727042a04194604310 box16963_8_gram3_run0_eq (box16963_8_gram3_run32_eq)

def box16963_8_gram3 : Tree 12 := .close 56 0xa940942092a4a25492549054a04250429460954054bab4a5a2549043b49054bab0a6b4a5a09454a2b062b042b690b49094609260b0a6a276a2b5b2a5a794a0949043b042b4909460a640a240b097b0a6a2b5b7a5b2a5a794a094904397609460a240a094904360727042a04194604310
private theorem box16963_8_gram3_checked : box16963_8_gram3.checkToFrom row16963Orientation.signs (fun _ => false) box16963_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box16963_8_gram3_run (by decide +kernel)

private def box16963_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_8_gram2_right.bind (run row16963Orientation.signs 32 0x21b8b2a5a254a24381b254a2b1a2a142b132a2b5b2a5a394a2438271a3219460a2b5b2a5a394a2947164904394609260a3409240a1406140a276a09490436172607270429460324021404310))).map Grid.toRows)
private def box16963_8_gram4_run0 : Option (Grid 12) := box16963_8_gram4_run0Rows.map Grid.ofRows
private theorem box16963_8_gram4_run0_eq : (box16963_8_gram2_right.bind (run row16963Orientation.signs 32 0x21b8b2a5a254a24381b254a2b1a2a142b132a2b5b2a5a394a2438271a3219460a2b5b2a5a394a2947164904394609260a3409240a1406140a276a09490436172607270429460324021404310)) = box16963_8_gram4_run0 := by decide +kernel

private def box16963_8_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_8_gram4_run0.bind (run row16963Orientation.signs 6 0x21b8b2a5a254a24381b254a2))).map Grid.toRows)
private def box16963_8_gram4_run32 : Option (Grid 12) := box16963_8_gram4_run32Rows.map Grid.ofRows
private theorem box16963_8_gram4_run32_eq : (box16963_8_gram4_run0.bind (run row16963Orientation.signs 6 0x21b8b2a5a254a24381b254a2)) = box16963_8_gram4_run32 := by decide +kernel

private theorem box16963_8_gram4_run : box16963_8_gram2_right.bind (run row16963Orientation.signs 38 0x21b8b2a5a254a24381b254a2b1a2a142b132a2b5b2a5a394a2438271a3219460a2b5b2a5a394a2947164904394609260a3409240a1406140a276a09490436172607270429460324021404310) = box16963_8_gram4_run32 :=
  run_from_eq row16963Orientation.signs 32 6 0x21b8b2a5a254a24381b254a2b1a2a142b132a2b5b2a5a394a2438271a3219460a2b5b2a5a394a2947164904394609260a3409240a1406140a276a09490436172607270429460324021404310 box16963_8_gram4_run0_eq (box16963_8_gram4_run32_eq)

def box16963_8_gram4 : Tree 12 := .close 38 0x21b8b2a5a254a24381b254a2b1a2a142b132a2b5b2a5a394a2438271a3219460a2b5b2a5a394a2947164904394609260a3409240a1406140a276a09490436172607270429460324021404310
private theorem box16963_8_gram4_checked : box16963_8_gram4.checkToFrom row16963Orientation.signs (fun _ => false) box16963_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box16963_8_gram4_run (by decide +kernel)

def box16963_8_gram2 : Tree 12 := .split 2 0x60727042 0 4 (40134752277704) box16963_8_gram3 box16963_8_gram4
private theorem box16963_8_gram2_checked : box16963_8_gram2.checkToFrom row16963Orientation.signs (fun _ => false) box16963_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box16963_8_gram2_run box16963_8_gram2_left_eq box16963_8_gram2_right_eq box16963_8_gram3_checked box16963_8_gram4_checked

private def box16963_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_8_gram1_right.bind (run row16963Orientation.signs 11 0x51877164904361429460512061726072704221404310))).map Grid.toRows)
private def box16963_8_gram5_run0 : Option (Grid 12) := box16963_8_gram5_run0Rows.map Grid.ofRows
private theorem box16963_8_gram5_run0_eq : (box16963_8_gram1_right.bind (run row16963Orientation.signs 11 0x51877164904361429460512061726072704221404310)) = box16963_8_gram5_run0 := by decide +kernel

private theorem box16963_8_gram5_run : box16963_8_gram1_right.bind (run row16963Orientation.signs 11 0x51877164904361429460512061726072704221404310) = box16963_8_gram5_run0 :=
  box16963_8_gram5_run0_eq

private def box16963_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_8_gram5_run0 0 0 0 4 (60651512925908) false).map Grid.toRows)
private def box16963_8_gram5_left : Option (Grid 12) := box16963_8_gram5_leftRows.map Grid.ofRows
private theorem box16963_8_gram5_left_eq : splitChild? row16963Orientation.signs box16963_8_gram5_run0 0 0 0 4 (60651512925908) false = box16963_8_gram5_left := by decide +kernel

private def box16963_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_8_gram5_run0 0 0 0 4 (60651512925908) true).map Grid.toRows)
private def box16963_8_gram5_right : Option (Grid 12) := box16963_8_gram5_rightRows.map Grid.ofRows
private theorem box16963_8_gram5_right_eq : splitChild? row16963Orientation.signs box16963_8_gram5_run0 0 0 0 4 (60651512925908) true = box16963_8_gram5_right := by decide +kernel

private def box16963_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_8_gram5_left.bind (run row16963Orientation.signs 18 0x42a5a24354325387a39453219460a3405320a09490435182734282719460324021404310))).map Grid.toRows)
private def box16963_8_gram6_run0 : Option (Grid 12) := box16963_8_gram6_run0Rows.map Grid.ofRows
private theorem box16963_8_gram6_run0_eq : (box16963_8_gram5_left.bind (run row16963Orientation.signs 18 0x42a5a24354325387a39453219460a3405320a09490435182734282719460324021404310)) = box16963_8_gram6_run0 := by decide +kernel

private theorem box16963_8_gram6_run : box16963_8_gram5_left.bind (run row16963Orientation.signs 18 0x42a5a24354325387a39453219460a3405320a09490435182734282719460324021404310) = box16963_8_gram6_run0 :=
  box16963_8_gram6_run0_eq

def box16963_8_gram6 : Tree 12 := .close 18 0x42a5a24354325387a39453219460a3405320a09490435182734282719460324021404310
private theorem box16963_8_gram6_checked : box16963_8_gram6.checkToFrom row16963Orientation.signs (fun _ => false) box16963_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box16963_8_gram6_run (by decide +kernel)

private def box16963_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_8_gram5_right.bind (run row16963Orientation.signs 23 0x42a5a2435432a340a394a09453828271946053205387716490436072734253426142704281328271324021404310))).map Grid.toRows)
private def box16963_8_gram7_run0 : Option (Grid 12) := box16963_8_gram7_run0Rows.map Grid.ofRows
private theorem box16963_8_gram7_run0_eq : (box16963_8_gram5_right.bind (run row16963Orientation.signs 23 0x42a5a2435432a340a394a09453828271946053205387716490436072734253426142704281328271324021404310)) = box16963_8_gram7_run0 := by decide +kernel

private theorem box16963_8_gram7_run : box16963_8_gram5_right.bind (run row16963Orientation.signs 23 0x42a5a2435432a340a394a09453828271946053205387716490436072734253426142704281328271324021404310) = box16963_8_gram7_run0 :=
  box16963_8_gram7_run0_eq

def box16963_8_gram7 : Tree 12 := .close 23 0x42a5a2435432a340a394a09453828271946053205387716490436072734253426142704281328271324021404310
private theorem box16963_8_gram7_checked : box16963_8_gram7.checkToFrom row16963Orientation.signs (fun _ => false) box16963_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box16963_8_gram7_run (by decide +kernel)

def box16963_8_gram5 : Tree 12 := .split 11 0x51877164904361429460512061726072704221404310 0 4 (60651512925908) box16963_8_gram6 box16963_8_gram7
private theorem box16963_8_gram5_checked : box16963_8_gram5.checkToFrom row16963Orientation.signs (fun _ => false) box16963_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box16963_8_gram5_run box16963_8_gram5_left_eq box16963_8_gram5_right_eq box16963_8_gram6_checked box16963_8_gram7_checked

def box16963_8_gram1 : Tree 12 := .split 4 0xa096607270427064 0 4 (50393132601806) box16963_8_gram2 box16963_8_gram5
private theorem box16963_8_gram1_checked : box16963_8_gram1.checkToFrom row16963Orientation.signs (fun _ => false) box16963_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box16963_8_gram1_run box16963_8_gram1_left_eq box16963_8_gram1_right_eq box16963_8_gram2_checked box16963_8_gram5_checked

private def box16963_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_8_gram0_right.bind (run row16963Orientation.signs 11 0x71646142214040212140706461726042504240212140))).map Grid.toRows)
private def box16963_8_gram8_run0 : Option (Grid 12) := box16963_8_gram8_run0Rows.map Grid.ofRows
private theorem box16963_8_gram8_run0_eq : (box16963_8_gram0_right.bind (run row16963Orientation.signs 11 0x71646142214040212140706461726042504240212140)) = box16963_8_gram8_run0 := by decide +kernel

private theorem box16963_8_gram8_run : box16963_8_gram0_right.bind (run row16963Orientation.signs 11 0x71646142214040212140706461726042504240212140) = box16963_8_gram8_run0 :=
  box16963_8_gram8_run0_eq

private def box16963_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_8_gram8_run0 0 0 0 4 (85022433143675) false).map Grid.toRows)
private def box16963_8_gram8_left : Option (Grid 12) := box16963_8_gram8_leftRows.map Grid.ofRows
private theorem box16963_8_gram8_left_eq : splitChild? row16963Orientation.signs box16963_8_gram8_run0 0 0 0 4 (85022433143675) false = box16963_8_gram8_left := by decide +kernel

private def box16963_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_8_gram8_run0 0 0 0 4 (85022433143675) true).map Grid.toRows)
private def box16963_8_gram8_right : Option (Grid 12) := box16963_8_gram8_rightRows.map Grid.ofRows
private theorem box16963_8_gram8_right_eq : splitChild? row16963Orientation.signs box16963_8_gram8_run0 0 0 0 4 (85022433143675) true = box16963_8_gram8_right := by decide +kernel

private def box16963_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_8_gram8_left.bind (run row16963Orientation.signs 32 0x60b9b6a9b6a5a974a674654354a265825382a742b04282715340a2b5b4a5b2a5504354a2b281b197b097a7b5a2b5b1428132b781b28182719760b4a5b2a5b175a254b1427532543281325340914054bab4a5b2a5a2549043538251825082543282718071b1935382813282719460538775628132827165709143904365825082805281328271807153205120b3977164807360727342634261427042813282719460634053403240214054204310))).map Grid.toRows)
private def box16963_8_gram9_run0 : Option (Grid 12) := box16963_8_gram9_run0Rows.map Grid.ofRows
private theorem box16963_8_gram9_run0_eq : (box16963_8_gram8_left.bind (run row16963Orientation.signs 32 0x60b9b6a9b6a5a974a674654354a265825382a742b04282715340a2b5b4a5b2a5504354a2b281b197b097a7b5a2b5b1428132b781b28182719760b4a5b2a5b175a254b1427532543281325340914054bab4a5b2a5a2549043538251825082543282718071b1935382813282719460538775628132827165709143904365825082805281328271807153205120b3977164807360727342634261427042813282719460634053403240214054204310)) = box16963_8_gram9_run0 := by decide +kernel

private def box16963_8_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_8_gram9_run0.bind (run row16963Orientation.signs 32 0x60b9b6a9b6a5a974a674654354a265825382a742b04282715340a2b5b4a5b2a5504354a2b281b197b097a7b5a2b5b1428132b781b28182719760b4a5b2a5b175a254b1427532543281325340914054bab4a5b2a5a2549043538251825082543282718071b1935382813282719460))).map Grid.toRows)
private def box16963_8_gram9_run32 : Option (Grid 12) := box16963_8_gram9_run32Rows.map Grid.ofRows
private theorem box16963_8_gram9_run32_eq : (box16963_8_gram9_run0.bind (run row16963Orientation.signs 32 0x60b9b6a9b6a5a974a674654354a265825382a742b04282715340a2b5b4a5b2a5504354a2b281b197b097a7b5a2b5b1428132b781b28182719760b4a5b2a5b175a254b1427532543281325340914054bab4a5b2a5a2549043538251825082543282718071b1935382813282719460)) = box16963_8_gram9_run32 := by decide +kernel

private def box16963_8_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_8_gram9_run32.bind (run row16963Orientation.signs 23 0x60b9b6a9b6a5a974a674654354a265825382a742b04282715340a2b5b4a5b2a5504354a2b281b197b097a7b5a2b5))).map Grid.toRows)
private def box16963_8_gram9_run64 : Option (Grid 12) := box16963_8_gram9_run64Rows.map Grid.ofRows
private theorem box16963_8_gram9_run64_eq : (box16963_8_gram9_run32.bind (run row16963Orientation.signs 23 0x60b9b6a9b6a5a974a674654354a265825382a742b04282715340a2b5b4a5b2a5504354a2b281b197b097a7b5a2b5)) = box16963_8_gram9_run64 := by decide +kernel

private theorem box16963_8_gram9_run : box16963_8_gram8_left.bind (run row16963Orientation.signs 87 0x60b9b6a9b6a5a974a674654354a265825382a742b04282715340a2b5b4a5b2a5504354a2b281b197b097a7b5a2b5b1428132b781b28182719760b4a5b2a5b175a254b1427532543281325340914054bab4a5b2a5a2549043538251825082543282718071b1935382813282719460538775628132827165709143904365825082805281328271807153205120b3977164807360727342634261427042813282719460634053403240214054204310) = box16963_8_gram9_run64 :=
  run_from_eq row16963Orientation.signs 32 55 0x60b9b6a9b6a5a974a674654354a265825382a742b04282715340a2b5b4a5b2a5504354a2b281b197b097a7b5a2b5b1428132b781b28182719760b4a5b2a5b175a254b1427532543281325340914054bab4a5b2a5a2549043538251825082543282718071b1935382813282719460538775628132827165709143904365825082805281328271807153205120b3977164807360727342634261427042813282719460634053403240214054204310 box16963_8_gram9_run0_eq (run_from_eq row16963Orientation.signs 32 23 0x60b9b6a9b6a5a974a674654354a265825382a742b04282715340a2b5b4a5b2a5504354a2b281b197b097a7b5a2b5b1428132b781b28182719760b4a5b2a5b175a254b1427532543281325340914054bab4a5b2a5a2549043538251825082543282718071b1935382813282719460 box16963_8_gram9_run32_eq (box16963_8_gram9_run64_eq))

def box16963_8_gram9 : Tree 12 := .close 87 0x60b9b6a9b6a5a974a674654354a265825382a742b04282715340a2b5b4a5b2a5504354a2b281b197b097a7b5a2b5b1428132b781b28182719760b4a5b2a5b175a254b1427532543281325340914054bab4a5b2a5a2549043538251825082543282718071b1935382813282719460538775628132827165709143904365825082805281328271807153205120b3977164807360727342634261427042813282719460634053403240214054204310
private theorem box16963_8_gram9_checked : box16963_8_gram9.checkToFrom row16963Orientation.signs (fun _ => false) box16963_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box16963_8_gram9_run (by decide +kernel)

private def box16963_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_8_gram8_right.bind (run row16963Orientation.signs 32 0x217571647583538251826142813282717521517032402140532043103210736451827562813251325032827140216570634032402140431032105387736471646582614270428271402163405340214054205320512043103210))).map Grid.toRows)
private def box16963_8_gram10_run0 : Option (Grid 12) := box16963_8_gram10_run0Rows.map Grid.ofRows
private theorem box16963_8_gram10_run0_eq : (box16963_8_gram8_right.bind (run row16963Orientation.signs 32 0x217571647583538251826142813282717521517032402140532043103210736451827562813251325032827140216570634032402140431032105387736471646582614270428271402163405340214054205320512043103210)) = box16963_8_gram10_run0 := by decide +kernel

private def box16963_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_8_gram10_run0.bind (run row16963Orientation.signs 13 0x2175716475835382518261428132827175215170324021405320))).map Grid.toRows)
private def box16963_8_gram10_run32 : Option (Grid 12) := box16963_8_gram10_run32Rows.map Grid.ofRows
private theorem box16963_8_gram10_run32_eq : (box16963_8_gram10_run0.bind (run row16963Orientation.signs 13 0x2175716475835382518261428132827175215170324021405320)) = box16963_8_gram10_run32 := by decide +kernel

private theorem box16963_8_gram10_run : box16963_8_gram8_right.bind (run row16963Orientation.signs 45 0x217571647583538251826142813282717521517032402140532043103210736451827562813251325032827140216570634032402140431032105387736471646582614270428271402163405340214054205320512043103210) = box16963_8_gram10_run32 :=
  run_from_eq row16963Orientation.signs 32 13 0x217571647583538251826142813282717521517032402140532043103210736451827562813251325032827140216570634032402140431032105387736471646582614270428271402163405340214054205320512043103210 box16963_8_gram10_run0_eq (box16963_8_gram10_run32_eq)

def box16963_8_gram10 : Tree 12 := .close 45 0x217571647583538251826142813282717521517032402140532043103210736451827562813251325032827140216570634032402140431032105387736471646582614270428271402163405340214054205320512043103210
private theorem box16963_8_gram10_checked : box16963_8_gram10.checkToFrom row16963Orientation.signs (fun _ => false) box16963_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box16963_8_gram10_run (by decide +kernel)

def box16963_8_gram8 : Tree 12 := .split 11 0x71646142214040212140706461726042504240212140 0 4 (85022433143675) box16963_8_gram9 box16963_8_gram10
private theorem box16963_8_gram8_checked : box16963_8_gram8.checkToFrom row16963Orientation.signs (fun _ => false) box16963_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box16963_8_gram8_run box16963_8_gram8_left_eq box16963_8_gram8_right_eq box16963_8_gram9_checked box16963_8_gram10_checked

def box16963_8_gram0 : Tree 12 := .split 5 0x402121406542a0414021 0 4 (70909893250011) box16963_8_gram1 box16963_8_gram8
private theorem box16963_8_gram0_checked : box16963_8_gram0.checkToFrom row16963Orientation.signs (fun _ => false) box16963_8_start = true :=
  Tree.checkToFrom_split_eq box16963_8_gram0_run box16963_8_gram0_left_eq box16963_8_gram0_right_eq box16963_8_gram1_checked box16963_8_gram8_checked

def box16963_8 : CoherenceTree 12 := .box box16963_8_gram0

theorem box16963_8_checked : box16963_8.withAngles row16963Pattern row16963Orientation.signs row16963Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row16963Pattern) (s := row16963Orientation.signs) (cuts := row16963Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box16963_8_gram0)
    box16963_8_start_eq box16963_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
