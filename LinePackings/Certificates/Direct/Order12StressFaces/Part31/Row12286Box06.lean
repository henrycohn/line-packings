module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12286 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12286_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12286Pattern row12286Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box12286_6_start : Option (Grid 12) := box12286_6_startRows.map Grid.ofRows
private theorem box12286_6_start_eq : (some (angleStart row12286Pattern row12286Cuts (206004498580110, 206373934487043))) = box12286_6_start := by decide +kernel

private def box12286_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_6_start.bind (run row12286Orientation.signs 12 0x2130321021303210213032102130b2a5b062326065826082))).map Grid.toRows)
private def box12286_6_gram0_run0 : Option (Grid 12) := box12286_6_gram0_run0Rows.map Grid.ofRows
private theorem box12286_6_gram0_run0_eq : (box12286_6_start.bind (run row12286Orientation.signs 12 0x2130321021303210213032102130b2a5b062326065826082)) = box12286_6_gram0_run0 := by decide +kernel

private theorem box12286_6_gram0_run : box12286_6_start.bind (run row12286Orientation.signs 12 0x2130321021303210213032102130b2a5b062326065826082) = box12286_6_gram0_run0 :=
  box12286_6_gram0_run0_eq

private def box12286_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_6_gram0_run0 0 0 6 11 (-113219021286511) false).map Grid.toRows)
private def box12286_6_gram0_left : Option (Grid 12) := box12286_6_gram0_leftRows.map Grid.ofRows
private theorem box12286_6_gram0_left_eq : splitChild? row12286Orientation.signs box12286_6_gram0_run0 0 0 6 11 (-113219021286511) false = box12286_6_gram0_left := by decide +kernel

private def box12286_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_6_gram0_run0 0 0 6 11 (-113219021286511) true).map Grid.toRows)
private def box12286_6_gram0_right : Option (Grid 12) := box12286_6_gram0_rightRows.map Grid.ofRows
private theorem box12286_6_gram0_right_eq : splitChild? row12286Orientation.signs box12286_6_gram0_run0 0 0 6 11 (-113219021286511) true = box12286_6_gram0_right := by decide +kernel

private def box12286_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_6_gram0_left.bind (run row12286Orientation.signs 1 0x64ba))).map Grid.toRows)
private def box12286_6_gram1_run0 : Option (Grid 12) := box12286_6_gram1_run0Rows.map Grid.ofRows
private theorem box12286_6_gram1_run0_eq : (box12286_6_gram0_left.bind (run row12286Orientation.signs 1 0x64ba)) = box12286_6_gram1_run0 := by decide +kernel

private theorem box12286_6_gram1_run : box12286_6_gram0_left.bind (run row12286Orientation.signs 1 0x64ba) = box12286_6_gram1_run0 :=
  box12286_6_gram1_run0_eq

private def box12286_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_6_gram1_run0 0 0 5 6 (92872711553156) false).map Grid.toRows)
private def box12286_6_gram1_left : Option (Grid 12) := box12286_6_gram1_leftRows.map Grid.ofRows
private theorem box12286_6_gram1_left_eq : splitChild? row12286Orientation.signs box12286_6_gram1_run0 0 0 5 6 (92872711553156) false = box12286_6_gram1_left := by decide +kernel

private def box12286_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_6_gram1_run0 0 0 5 6 (92872711553156) true).map Grid.toRows)
private def box12286_6_gram1_right : Option (Grid 12) := box12286_6_gram1_rightRows.map Grid.ofRows
private theorem box12286_6_gram1_right_eq : splitChild? row12286Orientation.signs box12286_6_gram1_run0 0 0 5 6 (92872711553156) true = box12286_6_gram1_right := by decide +kernel

private def box12286_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_6_gram1_left.bind (run row12286Orientation.signs 16 0x6154514264514251613063206194608291525142512042965086649582959265))).map Grid.toRows)
private def box12286_6_gram2_run0 : Option (Grid 12) := box12286_6_gram2_run0Rows.map Grid.ofRows
private theorem box12286_6_gram2_run0_eq : (box12286_6_gram1_left.bind (run row12286Orientation.signs 16 0x6154514264514251613063206194608291525142512042965086649582959265)) = box12286_6_gram2_run0 := by decide +kernel

private theorem box12286_6_gram2_run : box12286_6_gram1_left.bind (run row12286Orientation.signs 16 0x6154514264514251613063206194608291525142512042965086649582959265) = box12286_6_gram2_run0 :=
  box12286_6_gram2_run0_eq

def box12286_6_gram2 : Tree 12 := .close 16 0x6154514264514251613063206194608291525142512042965086649582959265
private theorem box12286_6_gram2_checked : box12286_6_gram2.checkToFrom row12286Orientation.signs (fun _ => false) box12286_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box12286_6_gram2_run (by decide +kernel)

private def box12286_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_6_gram1_right.bind (run row12286Orientation.signs 1 0xb065))).map Grid.toRows)
private def box12286_6_gram3_run0 : Option (Grid 12) := box12286_6_gram3_run0Rows.map Grid.ofRows
private theorem box12286_6_gram3_run0_eq : (box12286_6_gram1_right.bind (run row12286Orientation.signs 1 0xb065)) = box12286_6_gram3_run0 := by decide +kernel

private theorem box12286_6_gram3_run : box12286_6_gram1_right.bind (run row12286Orientation.signs 1 0xb065) = box12286_6_gram3_run0 :=
  box12286_6_gram3_run0_eq

def box12286_6_gram3 : Tree 12 := .close 1 0xb065
private theorem box12286_6_gram3_checked : box12286_6_gram3.checkToFrom row12286Orientation.signs (fun _ => false) box12286_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box12286_6_gram3_run (by decide +kernel)

def box12286_6_gram1 : Tree 12 := .split 1 0x64ba 5 6 (92872711553156) box12286_6_gram2 box12286_6_gram3
private theorem box12286_6_gram1_checked : box12286_6_gram1.checkToFrom row12286Orientation.signs (fun _ => false) box12286_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box12286_6_gram1_run box12286_6_gram1_left_eq box12286_6_gram1_right_eq box12286_6_gram2_checked box12286_6_gram3_checked

private def box12286_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_6_gram0_right.bind (run row12286Orientation.signs 3 0x613063203210))).map Grid.toRows)
private def box12286_6_gram4_run0 : Option (Grid 12) := box12286_6_gram4_run0Rows.map Grid.ofRows
private theorem box12286_6_gram4_run0_eq : (box12286_6_gram0_right.bind (run row12286Orientation.signs 3 0x613063203210)) = box12286_6_gram4_run0 := by decide +kernel

private theorem box12286_6_gram4_run : box12286_6_gram0_right.bind (run row12286Orientation.signs 3 0x613063203210) = box12286_6_gram4_run0 :=
  box12286_6_gram4_run0_eq

private def box12286_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_6_gram4_run0 0 0 5 6 (128094201590957) false).map Grid.toRows)
private def box12286_6_gram4_left : Option (Grid 12) := box12286_6_gram4_leftRows.map Grid.ofRows
private theorem box12286_6_gram4_left_eq : splitChild? row12286Orientation.signs box12286_6_gram4_run0 0 0 5 6 (128094201590957) false = box12286_6_gram4_left := by decide +kernel

private def box12286_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_6_gram4_run0 0 0 5 6 (128094201590957) true).map Grid.toRows)
private def box12286_6_gram4_right : Option (Grid 12) := box12286_6_gram4_rightRows.map Grid.ofRows
private theorem box12286_6_gram4_right_eq : splitChild? row12286Orientation.signs box12286_6_gram4_run0 0 0 5 6 (128094201590957) true = box12286_6_gram4_right := by decide +kernel

private theorem box12286_6_gram5_run : box12286_6_gram4_left.bind (run row12286Orientation.signs 0 0x0) = box12286_6_gram4_left :=
  run_from_zero row12286Orientation.signs 0 box12286_6_gram4_left

private def box12286_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_6_gram4_left 0 0 6 11 (-66641564686245) false).map Grid.toRows)
private def box12286_6_gram5_left : Option (Grid 12) := box12286_6_gram5_leftRows.map Grid.ofRows
private theorem box12286_6_gram5_left_eq : splitChild? row12286Orientation.signs box12286_6_gram4_left 0 0 6 11 (-66641564686245) false = box12286_6_gram5_left := by decide +kernel

private def box12286_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_6_gram4_left 0 0 6 11 (-66641564686245) true).map Grid.toRows)
private def box12286_6_gram5_right : Option (Grid 12) := box12286_6_gram5_rightRows.map Grid.ofRows
private theorem box12286_6_gram5_right_eq : splitChild? row12286Orientation.signs box12286_6_gram4_left 0 0 6 11 (-66641564686245) true = box12286_6_gram5_right := by decide +kernel

private def box12286_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_6_gram5_left.bind (run row12286Orientation.signs 1 0xa7b6))).map Grid.toRows)
private def box12286_6_gram6_run0 : Option (Grid 12) := box12286_6_gram6_run0Rows.map Grid.ofRows
private theorem box12286_6_gram6_run0_eq : (box12286_6_gram5_left.bind (run row12286Orientation.signs 1 0xa7b6)) = box12286_6_gram6_run0 := by decide +kernel

private theorem box12286_6_gram6_run : box12286_6_gram5_left.bind (run row12286Orientation.signs 1 0xa7b6) = box12286_6_gram6_run0 :=
  box12286_6_gram6_run0_eq

private def box12286_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_6_gram6_run0 0 0 5 6 (88954335142914) false).map Grid.toRows)
private def box12286_6_gram6_left : Option (Grid 12) := box12286_6_gram6_leftRows.map Grid.ofRows
private theorem box12286_6_gram6_left_eq : splitChild? row12286Orientation.signs box12286_6_gram6_run0 0 0 5 6 (88954335142914) false = box12286_6_gram6_left := by decide +kernel

private def box12286_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_6_gram6_run0 0 0 5 6 (88954335142914) true).map Grid.toRows)
private def box12286_6_gram6_right : Option (Grid 12) := box12286_6_gram6_rightRows.map Grid.ofRows
private theorem box12286_6_gram6_right_eq : splitChild? row12286Orientation.signs box12286_6_gram6_run0 0 0 5 6 (88954335142914) true = box12286_6_gram6_right := by decide +kernel

private def box12286_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_6_gram6_left.bind (run row12286Orientation.signs 30 0x618551646154514264514251613021306320321042965142645142513260613021306320619465826082915251425120429650868695649582959265))).map Grid.toRows)
private def box12286_6_gram7_run0 : Option (Grid 12) := box12286_6_gram7_run0Rows.map Grid.ofRows
private theorem box12286_6_gram7_run0_eq : (box12286_6_gram6_left.bind (run row12286Orientation.signs 30 0x618551646154514264514251613021306320321042965142645142513260613021306320619465826082915251425120429650868695649582959265)) = box12286_6_gram7_run0 := by decide +kernel

private theorem box12286_6_gram7_run : box12286_6_gram6_left.bind (run row12286Orientation.signs 30 0x618551646154514264514251613021306320321042965142645142513260613021306320619465826082915251425120429650868695649582959265) = box12286_6_gram7_run0 :=
  box12286_6_gram7_run0_eq

def box12286_6_gram7 : Tree 12 := .close 30 0x618551646154514264514251613021306320321042965142645142513260613021306320619465826082915251425120429650868695649582959265
private theorem box12286_6_gram7_checked : box12286_6_gram7.checkToFrom row12286Orientation.signs (fun _ => false) box12286_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box12286_6_gram7_run (by decide +kernel)

private def box12286_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_6_gram6_right.bind (run row12286Orientation.signs 32 0xa176619464529152a14251424251613021306320321042963286645251424251213063203210328651424251213063203210328651424251213063205120321050866082514242512130512042963286508664a5869582959265))).map Grid.toRows)
private def box12286_6_gram8_run0 : Option (Grid 12) := box12286_6_gram8_run0Rows.map Grid.ofRows
private theorem box12286_6_gram8_run0_eq : (box12286_6_gram6_right.bind (run row12286Orientation.signs 32 0xa176619464529152a14251424251613021306320321042963286645251424251213063203210328651424251213063203210328651424251213063205120321050866082514242512130512042963286508664a5869582959265)) = box12286_6_gram8_run0 := by decide +kernel

private def box12286_6_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_6_gram8_run0.bind (run row12286Orientation.signs 13 0xa176619464529152a14251424251613021306320321042963286))).map Grid.toRows)
private def box12286_6_gram8_run32 : Option (Grid 12) := box12286_6_gram8_run32Rows.map Grid.ofRows
private theorem box12286_6_gram8_run32_eq : (box12286_6_gram8_run0.bind (run row12286Orientation.signs 13 0xa176619464529152a14251424251613021306320321042963286)) = box12286_6_gram8_run32 := by decide +kernel

private theorem box12286_6_gram8_run : box12286_6_gram6_right.bind (run row12286Orientation.signs 45 0xa176619464529152a14251424251613021306320321042963286645251424251213063203210328651424251213063203210328651424251213063205120321050866082514242512130512042963286508664a5869582959265) = box12286_6_gram8_run32 :=
  run_from_eq row12286Orientation.signs 32 13 0xa176619464529152a14251424251613021306320321042963286645251424251213063203210328651424251213063203210328651424251213063205120321050866082514242512130512042963286508664a5869582959265 box12286_6_gram8_run0_eq (box12286_6_gram8_run32_eq)

def box12286_6_gram8 : Tree 12 := .close 45 0xa176619464529152a14251424251613021306320321042963286645251424251213063203210328651424251213063203210328651424251213063205120321050866082514242512130512042963286508664a5869582959265
private theorem box12286_6_gram8_checked : box12286_6_gram8.checkToFrom row12286Orientation.signs (fun _ => false) box12286_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box12286_6_gram8_run (by decide +kernel)

def box12286_6_gram6 : Tree 12 := .split 1 0xa7b6 5 6 (88954335142914) box12286_6_gram7 box12286_6_gram8
private theorem box12286_6_gram6_checked : box12286_6_gram6.checkToFrom row12286Orientation.signs (fun _ => false) box12286_6_gram5_left = true :=
  Tree.checkToFrom_split_eq box12286_6_gram6_run box12286_6_gram6_left_eq box12286_6_gram6_right_eq box12286_6_gram7_checked box12286_6_gram8_checked

private def box12286_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_6_gram5_right.bind (run row12286Orientation.signs 19 0xa19691a461a4a19491b2b197a9b6b2a591a4a594a132b120a9b7a3b7b6a7a7b6b086b376b176))).map Grid.toRows)
private def box12286_6_gram9_run0 : Option (Grid 12) := box12286_6_gram9_run0Rows.map Grid.ofRows
private theorem box12286_6_gram9_run0_eq : (box12286_6_gram5_right.bind (run row12286Orientation.signs 19 0xa19691a461a4a19491b2b197a9b6b2a591a4a594a132b120a9b7a3b7b6a7a7b6b086b376b176)) = box12286_6_gram9_run0 := by decide +kernel

private theorem box12286_6_gram9_run : box12286_6_gram5_right.bind (run row12286Orientation.signs 19 0xa19691a461a4a19491b2b197a9b6b2a591a4a594a132b120a9b7a3b7b6a7a7b6b086b376b176) = box12286_6_gram9_run0 :=
  box12286_6_gram9_run0_eq

def box12286_6_gram9 : Tree 12 := .close 19 0xa19691a461a4a19491b2b197a9b6b2a591a4a594a132b120a9b7a3b7b6a7a7b6b086b376b176
private theorem box12286_6_gram9_checked : box12286_6_gram9.checkToFrom row12286Orientation.signs (fun _ => false) box12286_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box12286_6_gram9_run (by decide +kernel)

def box12286_6_gram5 : Tree 12 := .split 0 0x0 6 11 (-66641564686245) box12286_6_gram6 box12286_6_gram9
private theorem box12286_6_gram5_checked : box12286_6_gram5.checkToFrom row12286Orientation.signs (fun _ => false) box12286_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box12286_6_gram5_run box12286_6_gram5_left_eq box12286_6_gram5_right_eq box12286_6_gram6_checked box12286_6_gram9_checked

private def box12286_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_6_gram4_right.bind (run row12286Orientation.signs 5 0x64a5b2a542a5a765a562))).map Grid.toRows)
private def box12286_6_gram10_run0 : Option (Grid 12) := box12286_6_gram10_run0Rows.map Grid.ofRows
private theorem box12286_6_gram10_run0_eq : (box12286_6_gram4_right.bind (run row12286Orientation.signs 5 0x64a5b2a542a5a765a562)) = box12286_6_gram10_run0 := by decide +kernel

private theorem box12286_6_gram10_run : box12286_6_gram4_right.bind (run row12286Orientation.signs 5 0x64a5b2a542a5a765a562) = box12286_6_gram10_run0 :=
  box12286_6_gram10_run0_eq

private def box12286_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_6_gram10_run0 0 0 6 11 (-66641564686245) false).map Grid.toRows)
private def box12286_6_gram10_left : Option (Grid 12) := box12286_6_gram10_leftRows.map Grid.ofRows
private theorem box12286_6_gram10_left_eq : splitChild? row12286Orientation.signs box12286_6_gram10_run0 0 0 6 11 (-66641564686245) false = box12286_6_gram10_left := by decide +kernel

private def box12286_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_6_gram10_run0 0 0 6 11 (-66641564686245) true).map Grid.toRows)
private def box12286_6_gram10_right : Option (Grid 12) := box12286_6_gram10_rightRows.map Grid.ofRows
private theorem box12286_6_gram10_right_eq : splitChild? row12286Orientation.signs box12286_6_gram10_run0 0 0 6 11 (-66641564686245) true = box12286_6_gram10_right := by decide +kernel

private def box12286_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_6_gram10_left.bind (run row12286Orientation.signs 32 0x61a4a1545183a56353625162326081606130632063103210a3b7b397a176938561a4a1425142a13221305398a3b7b397b3859385536232606130632053989385b86560825398429692b5869593859265536265b9))).map Grid.toRows)
private def box12286_6_gram11_run0 : Option (Grid 12) := box12286_6_gram11_run0Rows.map Grid.ofRows
private theorem box12286_6_gram11_run0_eq : (box12286_6_gram10_left.bind (run row12286Orientation.signs 32 0x61a4a1545183a56353625162326081606130632063103210a3b7b397a176938561a4a1425142a13221305398a3b7b397b3859385536232606130632053989385b86560825398429692b5869593859265536265b9)) = box12286_6_gram11_run0 := by decide +kernel

private def box12286_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_6_gram11_run0.bind (run row12286Orientation.signs 10 0x61a4a1545183a563536251623260816061306320))).map Grid.toRows)
private def box12286_6_gram11_run32 : Option (Grid 12) := box12286_6_gram11_run32Rows.map Grid.ofRows
private theorem box12286_6_gram11_run32_eq : (box12286_6_gram11_run0.bind (run row12286Orientation.signs 10 0x61a4a1545183a563536251623260816061306320)) = box12286_6_gram11_run32 := by decide +kernel

private theorem box12286_6_gram11_run : box12286_6_gram10_left.bind (run row12286Orientation.signs 42 0x61a4a1545183a56353625162326081606130632063103210a3b7b397a176938561a4a1425142a13221305398a3b7b397b3859385536232606130632053989385b86560825398429692b5869593859265536265b9) = box12286_6_gram11_run32 :=
  run_from_eq row12286Orientation.signs 32 10 0x61a4a1545183a56353625162326081606130632063103210a3b7b397a176938561a4a1425142a13221305398a3b7b397b3859385536232606130632053989385b86560825398429692b5869593859265536265b9 box12286_6_gram11_run0_eq (box12286_6_gram11_run32_eq)

def box12286_6_gram11 : Tree 12 := .close 42 0x61a4a1545183a56353625162326081606130632063103210a3b7b397a176938561a4a1425142a13221305398a3b7b397b3859385536232606130632053989385b86560825398429692b5869593859265536265b9
private theorem box12286_6_gram11_checked : box12286_6_gram11.checkToFrom row12286Orientation.signs (fun _ => false) box12286_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box12286_6_gram11_run (by decide +kernel)

private def box12286_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_6_gram10_right.bind (run row12286Orientation.signs 17 0x6031631061b991b6b17691a461a4a19491b2a132b120a9b7a3b7a7b6b086b376b176))).map Grid.toRows)
private def box12286_6_gram12_run0 : Option (Grid 12) := box12286_6_gram12_run0Rows.map Grid.ofRows
private theorem box12286_6_gram12_run0_eq : (box12286_6_gram10_right.bind (run row12286Orientation.signs 17 0x6031631061b991b6b17691a461a4a19491b2a132b120a9b7a3b7a7b6b086b376b176)) = box12286_6_gram12_run0 := by decide +kernel

private theorem box12286_6_gram12_run : box12286_6_gram10_right.bind (run row12286Orientation.signs 17 0x6031631061b991b6b17691a461a4a19491b2a132b120a9b7a3b7a7b6b086b376b176) = box12286_6_gram12_run0 :=
  box12286_6_gram12_run0_eq

def box12286_6_gram12 : Tree 12 := .close 17 0x6031631061b991b6b17691a461a4a19491b2a132b120a9b7a3b7a7b6b086b376b176
private theorem box12286_6_gram12_checked : box12286_6_gram12.checkToFrom row12286Orientation.signs (fun _ => false) box12286_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box12286_6_gram12_run (by decide +kernel)

def box12286_6_gram10 : Tree 12 := .split 5 0x64a5b2a542a5a765a562 6 11 (-66641564686245) box12286_6_gram11 box12286_6_gram12
private theorem box12286_6_gram10_checked : box12286_6_gram10.checkToFrom row12286Orientation.signs (fun _ => false) box12286_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box12286_6_gram10_run box12286_6_gram10_left_eq box12286_6_gram10_right_eq box12286_6_gram11_checked box12286_6_gram12_checked

def box12286_6_gram4 : Tree 12 := .split 3 0x613063203210 5 6 (128094201590957) box12286_6_gram5 box12286_6_gram10
private theorem box12286_6_gram4_checked : box12286_6_gram4.checkToFrom row12286Orientation.signs (fun _ => false) box12286_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box12286_6_gram4_run box12286_6_gram4_left_eq box12286_6_gram4_right_eq box12286_6_gram5_checked box12286_6_gram10_checked

def box12286_6_gram0 : Tree 12 := .split 12 0x2130321021303210213032102130b2a5b062326065826082 6 11 (-113219021286511) box12286_6_gram1 box12286_6_gram4
private theorem box12286_6_gram0_checked : box12286_6_gram0.checkToFrom row12286Orientation.signs (fun _ => false) box12286_6_start = true :=
  Tree.checkToFrom_split_eq box12286_6_gram0_run box12286_6_gram0_left_eq box12286_6_gram0_right_eq box12286_6_gram1_checked box12286_6_gram4_checked

def box12286_6 : CoherenceTree 12 := .box box12286_6_gram0

theorem box12286_6_checked : box12286_6.withAngles row12286Pattern row12286Orientation.signs row12286Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12286Pattern) (s := row12286Orientation.signs) (cuts := row12286Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box12286_6_gram0)
    box12286_6_start_eq box12286_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
