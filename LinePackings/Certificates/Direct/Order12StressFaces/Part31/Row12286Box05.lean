module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12286 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12286_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12286Pattern row12286Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box12286_5_start : Option (Grid 12) := box12286_5_startRows.map Grid.ofRows
private theorem box12286_5_start_eq : (some (angleStart row12286Pattern row12286Cuts (205635062673177, 206004498580110))) = box12286_5_start := by decide +kernel

private def box12286_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_5_start.bind (run row12286Orientation.signs 12 0x51822130321021303210213032102130b0623260b2a56082))).map Grid.toRows)
private def box12286_5_gram0_run0 : Option (Grid 12) := box12286_5_gram0_run0Rows.map Grid.ofRows
private theorem box12286_5_gram0_run0_eq : (box12286_5_start.bind (run row12286Orientation.signs 12 0x51822130321021303210213032102130b0623260b2a56082)) = box12286_5_gram0_run0 := by decide +kernel

private theorem box12286_5_gram0_run : box12286_5_start.bind (run row12286Orientation.signs 12 0x51822130321021303210213032102130b0623260b2a56082) = box12286_5_gram0_run0 :=
  box12286_5_gram0_run0_eq

private def box12286_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_5_gram0_run0 0 0 6 11 (-112494026408898) false).map Grid.toRows)
private def box12286_5_gram0_left : Option (Grid 12) := box12286_5_gram0_leftRows.map Grid.ofRows
private theorem box12286_5_gram0_left_eq : splitChild? row12286Orientation.signs box12286_5_gram0_run0 0 0 6 11 (-112494026408898) false = box12286_5_gram0_left := by decide +kernel

private def box12286_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_5_gram0_run0 0 0 6 11 (-112494026408898) true).map Grid.toRows)
private def box12286_5_gram0_right : Option (Grid 12) := box12286_5_gram0_rightRows.map Grid.ofRows
private theorem box12286_5_gram0_right_eq : splitChild? row12286Orientation.signs box12286_5_gram0_run0 0 0 6 11 (-112494026408898) true = box12286_5_gram0_right := by decide +kernel

private def box12286_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_5_gram0_left.bind (run row12286Orientation.signs 13 0x5142425151424251512042965086926564ba65b964b961306320))).map Grid.toRows)
private def box12286_5_gram1_run0 : Option (Grid 12) := box12286_5_gram1_run0Rows.map Grid.ofRows
private theorem box12286_5_gram1_run0_eq : (box12286_5_gram0_left.bind (run row12286Orientation.signs 13 0x5142425151424251512042965086926564ba65b964b961306320)) = box12286_5_gram1_run0 := by decide +kernel

private theorem box12286_5_gram1_run : box12286_5_gram0_left.bind (run row12286Orientation.signs 13 0x5142425151424251512042965086926564ba65b964b961306320) = box12286_5_gram1_run0 :=
  box12286_5_gram1_run0_eq

private def box12286_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_5_gram1_run0 0 0 5 6 (92911706211484) false).map Grid.toRows)
private def box12286_5_gram1_left : Option (Grid 12) := box12286_5_gram1_leftRows.map Grid.ofRows
private theorem box12286_5_gram1_left_eq : splitChild? row12286Orientation.signs box12286_5_gram1_run0 0 0 5 6 (92911706211484) false = box12286_5_gram1_left := by decide +kernel

private def box12286_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_5_gram1_run0 0 0 5 6 (92911706211484) true).map Grid.toRows)
private def box12286_5_gram1_right : Option (Grid 12) := box12286_5_gram1_rightRows.map Grid.ofRows
private theorem box12286_5_gram1_right_eq : splitChild? row12286Orientation.signs box12286_5_gram1_run0 0 0 5 6 (92911706211484) true = box12286_5_gram1_right := by decide +kernel

private def box12286_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_5_gram1_left.bind (run row12286Orientation.signs 10 0x6194615491525142425151204296508664959265))).map Grid.toRows)
private def box12286_5_gram2_run0 : Option (Grid 12) := box12286_5_gram2_run0Rows.map Grid.ofRows
private theorem box12286_5_gram2_run0_eq : (box12286_5_gram1_left.bind (run row12286Orientation.signs 10 0x6194615491525142425151204296508664959265)) = box12286_5_gram2_run0 := by decide +kernel

private theorem box12286_5_gram2_run : box12286_5_gram1_left.bind (run row12286Orientation.signs 10 0x6194615491525142425151204296508664959265) = box12286_5_gram2_run0 :=
  box12286_5_gram2_run0_eq

def box12286_5_gram2 : Tree 12 := .close 10 0x6194615491525142425151204296508664959265
private theorem box12286_5_gram2_checked : box12286_5_gram2.checkToFrom row12286Orientation.signs (fun _ => false) box12286_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box12286_5_gram2_run (by decide +kernel)

private def box12286_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_5_gram1_right.bind (run row12286Orientation.signs 32 0x6541512061ba65b961b751a7b197a7b6a5b651b6b1a650868695b985b685a175b865b16561a4b154b4a26082a142514242512130512065b9a7b6a5b675b642963286508692b586958295b985b685b865b2659265))).map Grid.toRows)
private def box12286_5_gram3_run0 : Option (Grid 12) := box12286_5_gram3_run0Rows.map Grid.ofRows
private theorem box12286_5_gram3_run0_eq : (box12286_5_gram1_right.bind (run row12286Orientation.signs 32 0x6541512061ba65b961b751a7b197a7b6a5b651b6b1a650868695b985b685a175b865b16561a4b154b4a26082a142514242512130512065b9a7b6a5b675b642963286508692b586958295b985b685b865b2659265)) = box12286_5_gram3_run0 := by decide +kernel

private def box12286_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_5_gram3_run0.bind (run row12286Orientation.signs 10 0x6541512061ba65b961b751a7b197a7b6a5b651b6))).map Grid.toRows)
private def box12286_5_gram3_run32 : Option (Grid 12) := box12286_5_gram3_run32Rows.map Grid.ofRows
private theorem box12286_5_gram3_run32_eq : (box12286_5_gram3_run0.bind (run row12286Orientation.signs 10 0x6541512061ba65b961b751a7b197a7b6a5b651b6)) = box12286_5_gram3_run32 := by decide +kernel

private theorem box12286_5_gram3_run : box12286_5_gram1_right.bind (run row12286Orientation.signs 42 0x6541512061ba65b961b751a7b197a7b6a5b651b6b1a650868695b985b685a175b865b16561a4b154b4a26082a142514242512130512065b9a7b6a5b675b642963286508692b586958295b985b685b865b2659265) = box12286_5_gram3_run32 :=
  run_from_eq row12286Orientation.signs 32 10 0x6541512061ba65b961b751a7b197a7b6a5b651b6b1a650868695b985b685a175b865b16561a4b154b4a26082a142514242512130512065b9a7b6a5b675b642963286508692b586958295b985b685b865b2659265 box12286_5_gram3_run0_eq (box12286_5_gram3_run32_eq)

def box12286_5_gram3 : Tree 12 := .close 42 0x6541512061ba65b961b751a7b197a7b6a5b651b6b1a650868695b985b685a175b865b16561a4b154b4a26082a142514242512130512065b9a7b6a5b675b642963286508692b586958295b985b685b865b2659265
private theorem box12286_5_gram3_checked : box12286_5_gram3.checkToFrom row12286Orientation.signs (fun _ => false) box12286_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box12286_5_gram3_run (by decide +kernel)

def box12286_5_gram1 : Tree 12 := .split 13 0x5142425151424251512042965086926564ba65b964b961306320 5 6 (92911706211484) box12286_5_gram2 box12286_5_gram3
private theorem box12286_5_gram1_checked : box12286_5_gram1.checkToFrom row12286Orientation.signs (fun _ => false) box12286_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box12286_5_gram1_run box12286_5_gram1_left_eq box12286_5_gram1_right_eq box12286_5_gram2_checked box12286_5_gram3_checked

private def box12286_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_5_gram0_right.bind (run row12286Orientation.signs 3 0x613063203210))).map Grid.toRows)
private def box12286_5_gram4_run0 : Option (Grid 12) := box12286_5_gram4_run0Rows.map Grid.ofRows
private theorem box12286_5_gram4_run0_eq : (box12286_5_gram0_right.bind (run row12286Orientation.signs 3 0x613063203210)) = box12286_5_gram4_run0 := by decide +kernel

private theorem box12286_5_gram4_run : box12286_5_gram0_right.bind (run row12286Orientation.signs 3 0x613063203210) = box12286_5_gram4_run0 :=
  box12286_5_gram4_run0_eq

private def box12286_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_5_gram4_run0 0 0 5 6 (127459561297800) false).map Grid.toRows)
private def box12286_5_gram4_left : Option (Grid 12) := box12286_5_gram4_leftRows.map Grid.ofRows
private theorem box12286_5_gram4_left_eq : splitChild? row12286Orientation.signs box12286_5_gram4_run0 0 0 5 6 (127459561297800) false = box12286_5_gram4_left := by decide +kernel

private def box12286_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_5_gram4_run0 0 0 5 6 (127459561297800) true).map Grid.toRows)
private def box12286_5_gram4_right : Option (Grid 12) := box12286_5_gram4_rightRows.map Grid.ofRows
private theorem box12286_5_gram4_right_eq : splitChild? row12286Orientation.signs box12286_5_gram4_run0 0 0 5 6 (127459561297800) true = box12286_5_gram4_right := by decide +kernel

private theorem box12286_5_gram5_run : box12286_5_gram4_left.bind (run row12286Orientation.signs 0 0x0) = box12286_5_gram4_left :=
  run_from_zero row12286Orientation.signs 0 box12286_5_gram4_left

private def box12286_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_5_gram4_left 0 0 6 11 (-65738790323292) false).map Grid.toRows)
private def box12286_5_gram5_left : Option (Grid 12) := box12286_5_gram5_leftRows.map Grid.ofRows
private theorem box12286_5_gram5_left_eq : splitChild? row12286Orientation.signs box12286_5_gram4_left 0 0 6 11 (-65738790323292) false = box12286_5_gram5_left := by decide +kernel

private def box12286_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_5_gram4_left 0 0 6 11 (-65738790323292) true).map Grid.toRows)
private def box12286_5_gram5_right : Option (Grid 12) := box12286_5_gram5_rightRows.map Grid.ofRows
private theorem box12286_5_gram5_right_eq : splitChild? row12286Orientation.signs box12286_5_gram4_left 0 0 6 11 (-65738790323292) true = box12286_5_gram5_right := by decide +kernel

private def box12286_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_5_gram5_left.bind (run row12286Orientation.signs 1 0xa7b6))).map Grid.toRows)
private def box12286_5_gram6_run0 : Option (Grid 12) := box12286_5_gram6_run0Rows.map Grid.ofRows
private theorem box12286_5_gram6_run0_eq : (box12286_5_gram5_left.bind (run row12286Orientation.signs 1 0xa7b6)) = box12286_5_gram6_run0 := by decide +kernel

private theorem box12286_5_gram6_run : box12286_5_gram5_left.bind (run row12286Orientation.signs 1 0xa7b6) = box12286_5_gram6_run0 :=
  box12286_5_gram6_run0_eq

private def box12286_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_5_gram6_run0 0 0 5 6 (88187092656645) false).map Grid.toRows)
private def box12286_5_gram6_left : Option (Grid 12) := box12286_5_gram6_leftRows.map Grid.ofRows
private theorem box12286_5_gram6_left_eq : splitChild? row12286Orientation.signs box12286_5_gram6_run0 0 0 5 6 (88187092656645) false = box12286_5_gram6_left := by decide +kernel

private def box12286_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_5_gram6_run0 0 0 5 6 (88187092656645) true).map Grid.toRows)
private def box12286_5_gram6_right : Option (Grid 12) := box12286_5_gram6_rightRows.map Grid.ofRows
private theorem box12286_5_gram6_right_eq : splitChild? row12286Orientation.signs box12286_5_gram6_run0 0 0 5 6 (88187092656645) true = box12286_5_gram6_right := by decide +kernel

private def box12286_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_5_gram6_left.bind (run row12286Orientation.signs 28 0xa176a1646154a142645142516130213063205120429650868695649561946582608291525142326051204296649582959265608250628652))).map Grid.toRows)
private def box12286_5_gram7_run0 : Option (Grid 12) := box12286_5_gram7_run0Rows.map Grid.ofRows
private theorem box12286_5_gram7_run0_eq : (box12286_5_gram6_left.bind (run row12286Orientation.signs 28 0xa176a1646154a142645142516130213063205120429650868695649561946582608291525142326051204296649582959265608250628652)) = box12286_5_gram7_run0 := by decide +kernel

private theorem box12286_5_gram7_run : box12286_5_gram6_left.bind (run row12286Orientation.signs 28 0xa176a1646154a142645142516130213063205120429650868695649561946582608291525142326051204296649582959265608250628652) = box12286_5_gram7_run0 :=
  box12286_5_gram7_run0_eq

def box12286_5_gram7 : Tree 12 := .close 28 0xa176a1646154a142645142516130213063205120429650868695649561946582608291525142326051204296649582959265608250628652
private theorem box12286_5_gram7_checked : box12286_5_gram7.checkToFrom row12286Orientation.signs (fun _ => false) box12286_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box12286_5_gram7_run (by decide +kernel)

private def box12286_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_5_gram6_right.bind (run row12286Orientation.signs 32 0xa42121303210a1b7b1a671a642963286b176a176639593856194536264529152a14251424251613021306320321042965386328664525142425121306320b12051203210b086508660825142425153602130512042963286508664a5b2a5869582959265a562))).map Grid.toRows)
private def box12286_5_gram8_run0 : Option (Grid 12) := box12286_5_gram8_run0Rows.map Grid.ofRows
private theorem box12286_5_gram8_run0_eq : (box12286_5_gram6_right.bind (run row12286Orientation.signs 32 0xa42121303210a1b7b1a671a642963286b176a176639593856194536264529152a14251424251613021306320321042965386328664525142425121306320b12051203210b086508660825142425153602130512042963286508664a5b2a5869582959265a562)) = box12286_5_gram8_run0 := by decide +kernel

private def box12286_5_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_5_gram8_run0.bind (run row12286Orientation.signs 19 0xa42121303210a1b7b1a671a642963286b176a176639593856194536264529152a14251424251))).map Grid.toRows)
private def box12286_5_gram8_run32 : Option (Grid 12) := box12286_5_gram8_run32Rows.map Grid.ofRows
private theorem box12286_5_gram8_run32_eq : (box12286_5_gram8_run0.bind (run row12286Orientation.signs 19 0xa42121303210a1b7b1a671a642963286b176a176639593856194536264529152a14251424251)) = box12286_5_gram8_run32 := by decide +kernel

private theorem box12286_5_gram8_run : box12286_5_gram6_right.bind (run row12286Orientation.signs 51 0xa42121303210a1b7b1a671a642963286b176a176639593856194536264529152a14251424251613021306320321042965386328664525142425121306320b12051203210b086508660825142425153602130512042963286508664a5b2a5869582959265a562) = box12286_5_gram8_run32 :=
  run_from_eq row12286Orientation.signs 32 19 0xa42121303210a1b7b1a671a642963286b176a176639593856194536264529152a14251424251613021306320321042965386328664525142425121306320b12051203210b086508660825142425153602130512042963286508664a5b2a5869582959265a562 box12286_5_gram8_run0_eq (box12286_5_gram8_run32_eq)

def box12286_5_gram8 : Tree 12 := .close 51 0xa42121303210a1b7b1a671a642963286b176a176639593856194536264529152a14251424251613021306320321042965386328664525142425121306320b12051203210b086508660825142425153602130512042963286508664a5b2a5869582959265a562
private theorem box12286_5_gram8_checked : box12286_5_gram8.checkToFrom row12286Orientation.signs (fun _ => false) box12286_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box12286_5_gram8_run (by decide +kernel)

def box12286_5_gram6 : Tree 12 := .split 1 0xa7b6 5 6 (88187092656645) box12286_5_gram7 box12286_5_gram8
private theorem box12286_5_gram6_checked : box12286_5_gram6.checkToFrom row12286Orientation.signs (fun _ => false) box12286_5_gram5_left = true :=
  Tree.checkToFrom_split_eq box12286_5_gram6_run box12286_5_gram6_left_eq box12286_5_gram6_right_eq box12286_5_gram7_checked box12286_5_gram8_checked

private def box12286_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_5_gram5_right.bind (run row12286Orientation.signs 12 0x61b961b7b197b17691a4a132b120a9b7a3b7a7b6b086b376))).map Grid.toRows)
private def box12286_5_gram9_run0 : Option (Grid 12) := box12286_5_gram9_run0Rows.map Grid.ofRows
private theorem box12286_5_gram9_run0_eq : (box12286_5_gram5_right.bind (run row12286Orientation.signs 12 0x61b961b7b197b17691a4a132b120a9b7a3b7a7b6b086b376)) = box12286_5_gram9_run0 := by decide +kernel

private theorem box12286_5_gram9_run : box12286_5_gram5_right.bind (run row12286Orientation.signs 12 0x61b961b7b197b17691a4a132b120a9b7a3b7a7b6b086b376) = box12286_5_gram9_run0 :=
  box12286_5_gram9_run0_eq

def box12286_5_gram9 : Tree 12 := .close 12 0x61b961b7b197b17691a4a132b120a9b7a3b7a7b6b086b376
private theorem box12286_5_gram9_checked : box12286_5_gram9.checkToFrom row12286Orientation.signs (fun _ => false) box12286_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box12286_5_gram9_run (by decide +kernel)

def box12286_5_gram5 : Tree 12 := .split 0 0x0 6 11 (-65738790323292) box12286_5_gram6 box12286_5_gram9
private theorem box12286_5_gram5_checked : box12286_5_gram5.checkToFrom row12286Orientation.signs (fun _ => false) box12286_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box12286_5_gram5_run box12286_5_gram5_left_eq box12286_5_gram5_right_eq box12286_5_gram6_checked box12286_5_gram9_checked

private def box12286_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_5_gram4_right.bind (run row12286Orientation.signs 7 0xa9b792b564a5b2a542a5a765a562))).map Grid.toRows)
private def box12286_5_gram10_run0 : Option (Grid 12) := box12286_5_gram10_run0Rows.map Grid.ofRows
private theorem box12286_5_gram10_run0_eq : (box12286_5_gram4_right.bind (run row12286Orientation.signs 7 0xa9b792b564a5b2a542a5a765a562)) = box12286_5_gram10_run0 := by decide +kernel

private theorem box12286_5_gram10_run : box12286_5_gram4_right.bind (run row12286Orientation.signs 7 0xa9b792b564a5b2a542a5a765a562) = box12286_5_gram10_run0 :=
  box12286_5_gram10_run0_eq

private def box12286_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_5_gram10_run0 0 0 6 11 (-65738790323292) false).map Grid.toRows)
private def box12286_5_gram10_left : Option (Grid 12) := box12286_5_gram10_leftRows.map Grid.ofRows
private theorem box12286_5_gram10_left_eq : splitChild? row12286Orientation.signs box12286_5_gram10_run0 0 0 6 11 (-65738790323292) false = box12286_5_gram10_left := by decide +kernel

private def box12286_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_5_gram10_run0 0 0 6 11 (-65738790323292) true).map Grid.toRows)
private def box12286_5_gram10_right : Option (Grid 12) := box12286_5_gram10_rightRows.map Grid.ofRows
private theorem box12286_5_gram10_right_eq : splitChild? row12286Orientation.signs box12286_5_gram10_run0 0 0 6 11 (-65738790323292) true = box12286_5_gram10_right := by decide +kernel

private def box12286_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_5_gram10_left.bind (run row12286Orientation.signs 23 0x6521519691a461a451a4a1545183a932a1325398a3b7b397b3859385b865514253984296869593859265536265b9))).map Grid.toRows)
private def box12286_5_gram11_run0 : Option (Grid 12) := box12286_5_gram11_run0Rows.map Grid.ofRows
private theorem box12286_5_gram11_run0_eq : (box12286_5_gram10_left.bind (run row12286Orientation.signs 23 0x6521519691a461a451a4a1545183a932a1325398a3b7b397b3859385b865514253984296869593859265536265b9)) = box12286_5_gram11_run0 := by decide +kernel

private theorem box12286_5_gram11_run : box12286_5_gram10_left.bind (run row12286Orientation.signs 23 0x6521519691a461a451a4a1545183a932a1325398a3b7b397b3859385b865514253984296869593859265536265b9) = box12286_5_gram11_run0 :=
  box12286_5_gram11_run0_eq

def box12286_5_gram11 : Tree 12 := .close 23 0x6521519691a461a451a4a1545183a932a1325398a3b7b397b3859385b865514253984296869593859265536265b9
private theorem box12286_5_gram11_checked : box12286_5_gram11.checkToFrom row12286Orientation.signs (fun _ => false) box12286_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box12286_5_gram11_run (by decide +kernel)

private def box12286_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_5_gram10_right.bind (run row12286Orientation.signs 14 0xb196b17691a461a4a19491b2a132b120a9b7a3b7a7b6b086b376b176))).map Grid.toRows)
private def box12286_5_gram12_run0 : Option (Grid 12) := box12286_5_gram12_run0Rows.map Grid.ofRows
private theorem box12286_5_gram12_run0_eq : (box12286_5_gram10_right.bind (run row12286Orientation.signs 14 0xb196b17691a461a4a19491b2a132b120a9b7a3b7a7b6b086b376b176)) = box12286_5_gram12_run0 := by decide +kernel

private theorem box12286_5_gram12_run : box12286_5_gram10_right.bind (run row12286Orientation.signs 14 0xb196b17691a461a4a19491b2a132b120a9b7a3b7a7b6b086b376b176) = box12286_5_gram12_run0 :=
  box12286_5_gram12_run0_eq

def box12286_5_gram12 : Tree 12 := .close 14 0xb196b17691a461a4a19491b2a132b120a9b7a3b7a7b6b086b376b176
private theorem box12286_5_gram12_checked : box12286_5_gram12.checkToFrom row12286Orientation.signs (fun _ => false) box12286_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box12286_5_gram12_run (by decide +kernel)

def box12286_5_gram10 : Tree 12 := .split 7 0xa9b792b564a5b2a542a5a765a562 6 11 (-65738790323292) box12286_5_gram11 box12286_5_gram12
private theorem box12286_5_gram10_checked : box12286_5_gram10.checkToFrom row12286Orientation.signs (fun _ => false) box12286_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box12286_5_gram10_run box12286_5_gram10_left_eq box12286_5_gram10_right_eq box12286_5_gram11_checked box12286_5_gram12_checked

def box12286_5_gram4 : Tree 12 := .split 3 0x613063203210 5 6 (127459561297800) box12286_5_gram5 box12286_5_gram10
private theorem box12286_5_gram4_checked : box12286_5_gram4.checkToFrom row12286Orientation.signs (fun _ => false) box12286_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box12286_5_gram4_run box12286_5_gram4_left_eq box12286_5_gram4_right_eq box12286_5_gram5_checked box12286_5_gram10_checked

def box12286_5_gram0 : Tree 12 := .split 12 0x51822130321021303210213032102130b0623260b2a56082 6 11 (-112494026408898) box12286_5_gram1 box12286_5_gram4
private theorem box12286_5_gram0_checked : box12286_5_gram0.checkToFrom row12286Orientation.signs (fun _ => false) box12286_5_start = true :=
  Tree.checkToFrom_split_eq box12286_5_gram0_run box12286_5_gram0_left_eq box12286_5_gram0_right_eq box12286_5_gram1_checked box12286_5_gram4_checked

def box12286_5 : CoherenceTree 12 := .box box12286_5_gram0

theorem box12286_5_checked : box12286_5.withAngles row12286Pattern row12286Orientation.signs row12286Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12286Pattern) (s := row12286Orientation.signs) (cuts := row12286Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box12286_5_gram0)
    box12286_5_start_eq box12286_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
