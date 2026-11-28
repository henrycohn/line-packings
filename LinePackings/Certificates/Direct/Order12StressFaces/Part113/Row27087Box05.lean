module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27087Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27087Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27087 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27087_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27087Pattern row27087Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box27087_5_start : Option (Grid 12) := box27087_5_startRows.map Grid.ofRows
private theorem box27087_5_start_eq : (some (angleStart row27087Pattern row27087Cuts (205635062673177, 206004498580110))) = box27087_5_start := by decide +kernel

private def box27087_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_5_start.bind (run row27087Orientation.signs 7 0xa253321021505021a04361529041))).map Grid.toRows)
private def box27087_5_gram0_run0 : Option (Grid 12) := box27087_5_gram0_run0Rows.map Grid.ofRows
private theorem box27087_5_gram0_run0_eq : (box27087_5_start.bind (run row27087Orientation.signs 7 0xa253321021505021a04361529041)) = box27087_5_gram0_run0 := by decide +kernel

private theorem box27087_5_gram0_run : box27087_5_start.bind (run row27087Orientation.signs 7 0xa253321021505021a04361529041) = box27087_5_gram0_run0 :=
  box27087_5_gram0_run0_eq

private def box27087_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_5_gram0_run0 0 0 3 7 (112494026408898) false).map Grid.toRows)
private def box27087_5_gram0_left : Option (Grid 12) := box27087_5_gram0_leftRows.map Grid.ofRows
private theorem box27087_5_gram0_left_eq : splitChild? row27087Orientation.signs box27087_5_gram0_run0 0 0 3 7 (112494026408898) false = box27087_5_gram0_left := by decide +kernel

private def box27087_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_5_gram0_run0 0 0 3 7 (112494026408898) true).map Grid.toRows)
private def box27087_5_gram0_right : Option (Grid 12) := box27087_5_gram0_rightRows.map Grid.ofRows
private theorem box27087_5_gram0_right_eq : splitChild? row27087Orientation.signs box27087_5_gram0_run0 0 0 3 7 (112494026408898) true = box27087_5_gram0_right := by decide +kernel

private theorem box27087_5_gram1_run : box27087_5_gram0_left.bind (run row27087Orientation.signs 0 0x0) = box27087_5_gram0_left :=
  run_from_zero row27087Orientation.signs 0 box27087_5_gram0_left

private def box27087_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_5_gram0_left 0 0 0 7 (109503051927679) false).map Grid.toRows)
private def box27087_5_gram1_left : Option (Grid 12) := box27087_5_gram1_leftRows.map Grid.ofRows
private theorem box27087_5_gram1_left_eq : splitChild? row27087Orientation.signs box27087_5_gram0_left 0 0 0 7 (109503051927679) false = box27087_5_gram1_left := by decide +kernel

private def box27087_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_5_gram0_left 0 0 0 7 (109503051927679) true).map Grid.toRows)
private def box27087_5_gram1_right : Option (Grid 12) := box27087_5_gram1_rightRows.map Grid.ofRows
private theorem box27087_5_gram1_right_eq : splitChild? row27087Orientation.signs box27087_5_gram0_left 0 0 0 7 (109503051927679) true = box27087_5_gram1_right := by decide +kernel

private theorem box27087_5_gram2_run : box27087_5_gram1_left.bind (run row27087Orientation.signs 0 0x0) = box27087_5_gram1_left :=
  run_from_zero row27087Orientation.signs 0 box27087_5_gram1_left

private def box27087_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_5_gram1_left 0 0 3 7 (65738790323292) false).map Grid.toRows)
private def box27087_5_gram2_left : Option (Grid 12) := box27087_5_gram2_leftRows.map Grid.ofRows
private theorem box27087_5_gram2_left_eq : splitChild? row27087Orientation.signs box27087_5_gram1_left 0 0 3 7 (65738790323292) false = box27087_5_gram2_left := by decide +kernel

private def box27087_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_5_gram1_left 0 0 3 7 (65738790323292) true).map Grid.toRows)
private def box27087_5_gram2_right : Option (Grid 12) := box27087_5_gram2_rightRows.map Grid.ofRows
private theorem box27087_5_gram2_right_eq : splitChild? row27087Orientation.signs box27087_5_gram1_left 0 0 3 7 (65738790323292) true = box27087_5_gram2_right := by decide +kernel

private def box27087_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_5_gram2_left.bind (run row27087Orientation.signs 2 0x312032a7))).map Grid.toRows)
private def box27087_5_gram3_run0 : Option (Grid 12) := box27087_5_gram3_run0Rows.map Grid.ofRows
private theorem box27087_5_gram3_run0_eq : (box27087_5_gram2_left.bind (run row27087Orientation.signs 2 0x312032a7)) = box27087_5_gram3_run0 := by decide +kernel

private theorem box27087_5_gram3_run : box27087_5_gram2_left.bind (run row27087Orientation.signs 2 0x312032a7) = box27087_5_gram3_run0 :=
  box27087_5_gram3_run0_eq

def box27087_5_gram3 : Tree 12 := .close 2 0x312032a7
private theorem box27087_5_gram3_checked : box27087_5_gram3.checkToFrom row27087Orientation.signs (fun _ => false) box27087_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box27087_5_gram3_run (by decide +kernel)

private def box27087_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_5_gram2_right.bind (run row27087Orientation.signs 3 0x421021303270))).map Grid.toRows)
private def box27087_5_gram4_run0 : Option (Grid 12) := box27087_5_gram4_run0Rows.map Grid.ofRows
private theorem box27087_5_gram4_run0_eq : (box27087_5_gram2_right.bind (run row27087Orientation.signs 3 0x421021303270)) = box27087_5_gram4_run0 := by decide +kernel

private theorem box27087_5_gram4_run : box27087_5_gram2_right.bind (run row27087Orientation.signs 3 0x421021303270) = box27087_5_gram4_run0 :=
  box27087_5_gram4_run0_eq

private def box27087_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_5_gram4_run0 0 0 0 7 (64243303082682) false).map Grid.toRows)
private def box27087_5_gram4_left : Option (Grid 12) := box27087_5_gram4_leftRows.map Grid.ofRows
private theorem box27087_5_gram4_left_eq : splitChild? row27087Orientation.signs box27087_5_gram4_run0 0 0 0 7 (64243303082682) false = box27087_5_gram4_left := by decide +kernel

private def box27087_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_5_gram4_run0 0 0 0 7 (64243303082682) true).map Grid.toRows)
private def box27087_5_gram4_right : Option (Grid 12) := box27087_5_gram4_rightRows.map Grid.ofRows
private theorem box27087_5_gram4_right_eq : splitChild? row27087Orientation.signs box27087_5_gram4_run0 0 0 0 7 (64243303082682) true = box27087_5_gram4_right := by decide +kernel

private def box27087_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_5_gram4_left.bind (run row27087Orientation.signs 9 0xa073a043a372a07270327320321021303270))).map Grid.toRows)
private def box27087_5_gram5_run0 : Option (Grid 12) := box27087_5_gram5_run0Rows.map Grid.ofRows
private theorem box27087_5_gram5_run0_eq : (box27087_5_gram4_left.bind (run row27087Orientation.signs 9 0xa073a043a372a07270327320321021303270)) = box27087_5_gram5_run0 := by decide +kernel

private theorem box27087_5_gram5_run : box27087_5_gram4_left.bind (run row27087Orientation.signs 9 0xa073a043a372a07270327320321021303270) = box27087_5_gram5_run0 :=
  box27087_5_gram5_run0_eq

def box27087_5_gram5 : Tree 12 := .close 9 0xa073a043a372a07270327320321021303270
private theorem box27087_5_gram5_checked : box27087_5_gram5.checkToFrom row27087Orientation.signs (fun _ => false) box27087_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box27087_5_gram5_run (by decide +kernel)

private def box27087_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_5_gram4_right.bind (run row27087Orientation.signs 32 0x9261962121404230612042a792b6b2a660a461a3a073ba536453a143a043704363a2a37263529281532174a054a074302130321052a765a382a370a3a573a2738273a073a372635253215021a540213063205410321052a750a3a573a273542153215021324042302130321042a732a7a2536052a530743021303210502174a032707340213032109241a041423174a0a130213050a3a07232707430))).map Grid.toRows)
private def box27087_5_gram6_run0 : Option (Grid 12) := box27087_5_gram6_run0Rows.map Grid.ofRows
private theorem box27087_5_gram6_run0_eq : (box27087_5_gram4_right.bind (run row27087Orientation.signs 32 0x9261962121404230612042a792b6b2a660a461a3a073ba536453a143a043704363a2a37263529281532174a054a074302130321052a765a382a370a3a573a2738273a073a372635253215021a540213063205410321052a750a3a573a273542153215021324042302130321042a732a7a2536052a530743021303210502174a032707340213032109241a041423174a0a130213050a3a07232707430)) = box27087_5_gram6_run0 := by decide +kernel

private def box27087_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_5_gram6_run0.bind (run row27087Orientation.signs 32 0x9261962121404230612042a792b6b2a660a461a3a073ba536453a143a043704363a2a37263529281532174a054a074302130321052a765a382a370a3a573a2738273a073a372635253215021a540213063205410321052a750a3a573))).map Grid.toRows)
private def box27087_5_gram6_run32 : Option (Grid 12) := box27087_5_gram6_run32Rows.map Grid.ofRows
private theorem box27087_5_gram6_run32_eq : (box27087_5_gram6_run0.bind (run row27087Orientation.signs 32 0x9261962121404230612042a792b6b2a660a461a3a073ba536453a143a043704363a2a37263529281532174a054a074302130321052a765a382a370a3a573a2738273a073a372635253215021a540213063205410321052a750a3a573)) = box27087_5_gram6_run32 := by decide +kernel

private def box27087_5_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_5_gram6_run32.bind (run row27087Orientation.signs 14 0x9261962121404230612042a792b6b2a660a461a3a073ba536453a143))).map Grid.toRows)
private def box27087_5_gram6_run64 : Option (Grid 12) := box27087_5_gram6_run64Rows.map Grid.ofRows
private theorem box27087_5_gram6_run64_eq : (box27087_5_gram6_run32.bind (run row27087Orientation.signs 14 0x9261962121404230612042a792b6b2a660a461a3a073ba536453a143)) = box27087_5_gram6_run64 := by decide +kernel

private theorem box27087_5_gram6_run : box27087_5_gram4_right.bind (run row27087Orientation.signs 78 0x9261962121404230612042a792b6b2a660a461a3a073ba536453a143a043704363a2a37263529281532174a054a074302130321052a765a382a370a3a573a2738273a073a372635253215021a540213063205410321052a750a3a573a273542153215021324042302130321042a732a7a2536052a530743021303210502174a032707340213032109241a041423174a0a130213050a3a07232707430) = box27087_5_gram6_run64 :=
  run_from_eq row27087Orientation.signs 32 46 0x9261962121404230612042a792b6b2a660a461a3a073ba536453a143a043704363a2a37263529281532174a054a074302130321052a765a382a370a3a573a2738273a073a372635253215021a540213063205410321052a750a3a573a273542153215021324042302130321042a732a7a2536052a530743021303210502174a032707340213032109241a041423174a0a130213050a3a07232707430 box27087_5_gram6_run0_eq (run_from_eq row27087Orientation.signs 32 14 0x9261962121404230612042a792b6b2a660a461a3a073ba536453a143a043704363a2a37263529281532174a054a074302130321052a765a382a370a3a573a2738273a073a372635253215021a540213063205410321052a750a3a573 box27087_5_gram6_run32_eq (box27087_5_gram6_run64_eq))

def box27087_5_gram6 : Tree 12 := .close 78 0x9261962121404230612042a792b6b2a660a461a3a073ba536453a143a043704363a2a37263529281532174a054a074302130321052a765a382a370a3a573a2738273a073a372635253215021a540213063205410321052a750a3a573a273542153215021324042302130321042a732a7a2536052a530743021303210502174a032707340213032109241a041423174a0a130213050a3a07232707430
private theorem box27087_5_gram6_checked : box27087_5_gram6.checkToFrom row27087Orientation.signs (fun _ => false) box27087_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box27087_5_gram6_run (by decide +kernel)

def box27087_5_gram4 : Tree 12 := .split 3 0x421021303270 0 7 (64243303082682) box27087_5_gram5 box27087_5_gram6
private theorem box27087_5_gram4_checked : box27087_5_gram4.checkToFrom row27087Orientation.signs (fun _ => false) box27087_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box27087_5_gram4_run box27087_5_gram4_left_eq box27087_5_gram4_right_eq box27087_5_gram5_checked box27087_5_gram6_checked

def box27087_5_gram2 : Tree 12 := .split 0 0x0 3 7 (65738790323292) box27087_5_gram3 box27087_5_gram4
private theorem box27087_5_gram2_checked : box27087_5_gram2.checkToFrom row27087Orientation.signs (fun _ => false) box27087_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box27087_5_gram2_run box27087_5_gram2_left_eq box27087_5_gram2_right_eq box27087_5_gram3_checked box27087_5_gram4_checked

private def box27087_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_5_gram1_right.bind (run row27087Orientation.signs 3 0x80a3a0727091))).map Grid.toRows)
private def box27087_5_gram7_run0 : Option (Grid 12) := box27087_5_gram7_run0Rows.map Grid.ofRows
private theorem box27087_5_gram7_run0_eq : (box27087_5_gram1_right.bind (run row27087Orientation.signs 3 0x80a3a0727091)) = box27087_5_gram7_run0 := by decide +kernel

private theorem box27087_5_gram7_run : box27087_5_gram1_right.bind (run row27087Orientation.signs 3 0x80a3a0727091) = box27087_5_gram7_run0 :=
  box27087_5_gram7_run0_eq

private def box27087_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_5_gram7_run0 0 0 3 7 (65738790323292) false).map Grid.toRows)
private def box27087_5_gram7_left : Option (Grid 12) := box27087_5_gram7_leftRows.map Grid.ofRows
private theorem box27087_5_gram7_left_eq : splitChild? row27087Orientation.signs box27087_5_gram7_run0 0 0 3 7 (65738790323292) false = box27087_5_gram7_left := by decide +kernel

private def box27087_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_5_gram7_run0 0 0 3 7 (65738790323292) true).map Grid.toRows)
private def box27087_5_gram7_right : Option (Grid 12) := box27087_5_gram7_rightRows.map Grid.ofRows
private theorem box27087_5_gram7_right_eq : splitChild? row27087Orientation.signs box27087_5_gram7_run0 0 0 3 7 (65738790323292) true = box27087_5_gram7_right := by decide +kernel

private def box27087_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_5_gram7_left.bind (run row27087Orientation.signs 5 0x20a770a3a08370838073))).map Grid.toRows)
private def box27087_5_gram8_run0 : Option (Grid 12) := box27087_5_gram8_run0Rows.map Grid.ofRows
private theorem box27087_5_gram8_run0_eq : (box27087_5_gram7_left.bind (run row27087Orientation.signs 5 0x20a770a3a08370838073)) = box27087_5_gram8_run0 := by decide +kernel

private theorem box27087_5_gram8_run : box27087_5_gram7_left.bind (run row27087Orientation.signs 5 0x20a770a3a08370838073) = box27087_5_gram8_run0 :=
  box27087_5_gram8_run0_eq

def box27087_5_gram8 : Tree 12 := .close 5 0x20a770a3a08370838073
private theorem box27087_5_gram8_checked : box27087_5_gram8.checkToFrom row27087Orientation.signs (fun _ => false) box27087_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box27087_5_gram8_run (by decide +kernel)

private def box27087_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_5_gram7_right.bind (run row27087Orientation.signs 1 0x8073))).map Grid.toRows)
private def box27087_5_gram9_run0 : Option (Grid 12) := box27087_5_gram9_run0Rows.map Grid.ofRows
private theorem box27087_5_gram9_run0_eq : (box27087_5_gram7_right.bind (run row27087Orientation.signs 1 0x8073)) = box27087_5_gram9_run0 := by decide +kernel

private theorem box27087_5_gram9_run : box27087_5_gram7_right.bind (run row27087Orientation.signs 1 0x8073) = box27087_5_gram9_run0 :=
  box27087_5_gram9_run0_eq

private def box27087_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_5_gram9_run0 0 0 0 7 (152347443499469) false).map Grid.toRows)
private def box27087_5_gram9_left : Option (Grid 12) := box27087_5_gram9_leftRows.map Grid.ofRows
private theorem box27087_5_gram9_left_eq : splitChild? row27087Orientation.signs box27087_5_gram9_run0 0 0 0 7 (152347443499469) false = box27087_5_gram9_left := by decide +kernel

private def box27087_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_5_gram9_run0 0 0 0 7 (152347443499469) true).map Grid.toRows)
private def box27087_5_gram9_right : Option (Grid 12) := box27087_5_gram9_rightRows.map Grid.ofRows
private theorem box27087_5_gram9_right_eq : splitChild? row27087Orientation.signs box27087_5_gram9_run0 0 0 0 7 (152347443499469) true = box27087_5_gram9_right := by decide +kernel

private def box27087_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_5_gram9_left.bind (run row27087Orientation.signs 10 0x108771a48143a1408430a13080a3a07274307130))).map Grid.toRows)
private def box27087_5_gram10_run0 : Option (Grid 12) := box27087_5_gram10_run0Rows.map Grid.ofRows
private theorem box27087_5_gram10_run0_eq : (box27087_5_gram9_left.bind (run row27087Orientation.signs 10 0x108771a48143a1408430a13080a3a07274307130)) = box27087_5_gram10_run0 := by decide +kernel

private theorem box27087_5_gram10_run : box27087_5_gram9_left.bind (run row27087Orientation.signs 10 0x108771a48143a1408430a13080a3a07274307130) = box27087_5_gram10_run0 :=
  box27087_5_gram10_run0_eq

def box27087_5_gram10 : Tree 12 := .close 10 0x108771a48143a1408430a13080a3a07274307130
private theorem box27087_5_gram10_checked : box27087_5_gram10.checkToFrom row27087Orientation.signs (fun _ => false) box27087_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box27087_5_gram10_run (by decide +kernel)

private def box27087_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_5_gram9_right.bind (run row27087Orientation.signs 5 0x732032a7a253a5323270))).map Grid.toRows)
private def box27087_5_gram11_run0 : Option (Grid 12) := box27087_5_gram11_run0Rows.map Grid.ofRows
private theorem box27087_5_gram11_run0_eq : (box27087_5_gram9_right.bind (run row27087Orientation.signs 5 0x732032a7a253a5323270)) = box27087_5_gram11_run0 := by decide +kernel

private theorem box27087_5_gram11_run : box27087_5_gram9_right.bind (run row27087Orientation.signs 5 0x732032a7a253a5323270) = box27087_5_gram11_run0 :=
  box27087_5_gram11_run0_eq

def box27087_5_gram11 : Tree 12 := .close 5 0x732032a7a253a5323270
private theorem box27087_5_gram11_checked : box27087_5_gram11.checkToFrom row27087Orientation.signs (fun _ => false) box27087_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box27087_5_gram11_run (by decide +kernel)

def box27087_5_gram9 : Tree 12 := .split 1 0x8073 0 7 (152347443499469) box27087_5_gram10 box27087_5_gram11
private theorem box27087_5_gram9_checked : box27087_5_gram9.checkToFrom row27087Orientation.signs (fun _ => false) box27087_5_gram7_right = true :=
  Tree.checkToFrom_split_eq box27087_5_gram9_run box27087_5_gram9_left_eq box27087_5_gram9_right_eq box27087_5_gram10_checked box27087_5_gram11_checked

def box27087_5_gram7 : Tree 12 := .split 3 0x80a3a0727091 3 7 (65738790323292) box27087_5_gram8 box27087_5_gram9
private theorem box27087_5_gram7_checked : box27087_5_gram7.checkToFrom row27087Orientation.signs (fun _ => false) box27087_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box27087_5_gram7_run box27087_5_gram7_left_eq box27087_5_gram7_right_eq box27087_5_gram8_checked box27087_5_gram9_checked

def box27087_5_gram1 : Tree 12 := .split 0 0x0 0 7 (109503051927679) box27087_5_gram2 box27087_5_gram7
private theorem box27087_5_gram1_checked : box27087_5_gram1.checkToFrom row27087Orientation.signs (fun _ => false) box27087_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27087_5_gram1_run box27087_5_gram1_left_eq box27087_5_gram1_right_eq box27087_5_gram2_checked box27087_5_gram7_checked

private def box27087_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_5_gram0_right.bind (run row27087Orientation.signs 10 0xa253423132102130421032102130321021303275))).map Grid.toRows)
private def box27087_5_gram12_run0 : Option (Grid 12) := box27087_5_gram12_run0Rows.map Grid.ofRows
private theorem box27087_5_gram12_run0_eq : (box27087_5_gram0_right.bind (run row27087Orientation.signs 10 0xa253423132102130421032102130321021303275)) = box27087_5_gram12_run0 := by decide +kernel

private theorem box27087_5_gram12_run : box27087_5_gram0_right.bind (run row27087Orientation.signs 10 0xa253423132102130421032102130321021303275) = box27087_5_gram12_run0 :=
  box27087_5_gram12_run0_eq

private def box27087_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_5_gram12_run0 0 0 0 7 (117053943550437) false).map Grid.toRows)
private def box27087_5_gram12_left : Option (Grid 12) := box27087_5_gram12_leftRows.map Grid.ofRows
private theorem box27087_5_gram12_left_eq : splitChild? row27087Orientation.signs box27087_5_gram12_run0 0 0 0 7 (117053943550437) false = box27087_5_gram12_left := by decide +kernel

private def box27087_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_5_gram12_run0 0 0 0 7 (117053943550437) true).map Grid.toRows)
private def box27087_5_gram12_right : Option (Grid 12) := box27087_5_gram12_rightRows.map Grid.ofRows
private theorem box27087_5_gram12_right_eq : splitChild? row27087Orientation.signs box27087_5_gram12_run0 0 0 0 7 (117053943550437) true = box27087_5_gram12_right := by decide +kernel

private def box27087_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_5_gram12_left.bind (run row27087Orientation.signs 14 0x70322130321032702130321070323270703221303210924021303270))).map Grid.toRows)
private def box27087_5_gram13_run0 : Option (Grid 12) := box27087_5_gram13_run0Rows.map Grid.ofRows
private theorem box27087_5_gram13_run0_eq : (box27087_5_gram12_left.bind (run row27087Orientation.signs 14 0x70322130321032702130321070323270703221303210924021303270)) = box27087_5_gram13_run0 := by decide +kernel

private theorem box27087_5_gram13_run : box27087_5_gram12_left.bind (run row27087Orientation.signs 14 0x70322130321032702130321070323270703221303210924021303270) = box27087_5_gram13_run0 :=
  box27087_5_gram13_run0_eq

private def box27087_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_5_gram13_run0 0 0 0 7 (82387838311783) false).map Grid.toRows)
private def box27087_5_gram13_left : Option (Grid 12) := box27087_5_gram13_leftRows.map Grid.ofRows
private theorem box27087_5_gram13_left_eq : splitChild? row27087Orientation.signs box27087_5_gram13_run0 0 0 0 7 (82387838311783) false = box27087_5_gram13_left := by decide +kernel

private def box27087_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_5_gram13_run0 0 0 0 7 (82387838311783) true).map Grid.toRows)
private def box27087_5_gram13_right : Option (Grid 12) := box27087_5_gram13_rightRows.map Grid.ofRows
private theorem box27087_5_gram13_right_eq : splitChild? row27087Orientation.signs box27087_5_gram13_run0 0 0 0 7 (82387838311783) true = box27087_5_gram13_right := by decide +kernel

private def box27087_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_5_gram13_left.bind (run row27087Orientation.signs 5 0x31203270703232703210))).map Grid.toRows)
private def box27087_5_gram14_run0 : Option (Grid 12) := box27087_5_gram14_run0Rows.map Grid.ofRows
private theorem box27087_5_gram14_run0_eq : (box27087_5_gram13_left.bind (run row27087Orientation.signs 5 0x31203270703232703210)) = box27087_5_gram14_run0 := by decide +kernel

private theorem box27087_5_gram14_run : box27087_5_gram13_left.bind (run row27087Orientation.signs 5 0x31203270703232703210) = box27087_5_gram14_run0 :=
  box27087_5_gram14_run0_eq

def box27087_5_gram14 : Tree 12 := .close 5 0x31203270703232703210
private theorem box27087_5_gram14_checked : box27087_5_gram14.checkToFrom row27087Orientation.signs (fun _ => false) box27087_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box27087_5_gram14_run (by decide +kernel)

private def box27087_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_5_gram13_right.bind (run row27087Orientation.signs 32 0x81438043a04184a08470213063203210a17480436052a04184a074a02130321050a380432130321084a0a340a530a13021308073a07250213270734074307130))).map Grid.toRows)
private def box27087_5_gram15_run0 : Option (Grid 12) := box27087_5_gram15_run0Rows.map Grid.ofRows
private theorem box27087_5_gram15_run0_eq : (box27087_5_gram13_right.bind (run row27087Orientation.signs 32 0x81438043a04184a08470213063203210a17480436052a04184a074a02130321050a380432130321084a0a340a530a13021308073a07250213270734074307130)) = box27087_5_gram15_run0 := by decide +kernel

private theorem box27087_5_gram15_run : box27087_5_gram13_right.bind (run row27087Orientation.signs 32 0x81438043a04184a08470213063203210a17480436052a04184a074a02130321050a380432130321084a0a340a530a13021308073a07250213270734074307130) = box27087_5_gram15_run0 :=
  box27087_5_gram15_run0_eq

private def box27087_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_5_gram15_run0 0 0 3 7 (137359940072270) false).map Grid.toRows)
private def box27087_5_gram15_left : Option (Grid 12) := box27087_5_gram15_leftRows.map Grid.ofRows
private theorem box27087_5_gram15_left_eq : splitChild? row27087Orientation.signs box27087_5_gram15_run0 0 0 3 7 (137359940072270) false = box27087_5_gram15_left := by decide +kernel

private def box27087_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_5_gram15_run0 0 0 3 7 (137359940072270) true).map Grid.toRows)
private def box27087_5_gram15_right : Option (Grid 12) := box27087_5_gram15_rightRows.map Grid.ofRows
private theorem box27087_5_gram15_right_eq : splitChild? row27087Orientation.signs box27087_5_gram15_run0 0 0 3 7 (137359940072270) true = box27087_5_gram15_right := by decide +kernel

private def box27087_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_5_gram15_left.bind (run row27087Orientation.signs 6 0xa140814384a0862082738073))).map Grid.toRows)
private def box27087_5_gram16_run0 : Option (Grid 12) := box27087_5_gram16_run0Rows.map Grid.ofRows
private theorem box27087_5_gram16_run0_eq : (box27087_5_gram15_left.bind (run row27087Orientation.signs 6 0xa140814384a0862082738073)) = box27087_5_gram16_run0 := by decide +kernel

private theorem box27087_5_gram16_run : box27087_5_gram15_left.bind (run row27087Orientation.signs 6 0xa140814384a0862082738073) = box27087_5_gram16_run0 :=
  box27087_5_gram16_run0_eq

private def box27087_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_5_gram16_run0 0 0 0 7 (99720890931110) false).map Grid.toRows)
private def box27087_5_gram16_left : Option (Grid 12) := box27087_5_gram16_leftRows.map Grid.ofRows
private theorem box27087_5_gram16_left_eq : splitChild? row27087Orientation.signs box27087_5_gram16_run0 0 0 0 7 (99720890931110) false = box27087_5_gram16_left := by decide +kernel

private def box27087_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_5_gram16_run0 0 0 0 7 (99720890931110) true).map Grid.toRows)
private def box27087_5_gram16_right : Option (Grid 12) := box27087_5_gram16_rightRows.map Grid.ofRows
private theorem box27087_5_gram16_right_eq : splitChild? row27087Orientation.signs box27087_5_gram16_run0 0 0 0 7 (99720890931110) true = box27087_5_gram16_right := by decide +kernel

private def box27087_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_5_gram16_left.bind (run row27087Orientation.signs 31 0x962161a8619792a6917461747642a981978192819671647186217621a1404230213061a842a7a17491748273814376a2a072978174a08470a27032707130))).map Grid.toRows)
private def box27087_5_gram17_run0 : Option (Grid 12) := box27087_5_gram17_run0Rows.map Grid.ofRows
private theorem box27087_5_gram17_run0_eq : (box27087_5_gram16_left.bind (run row27087Orientation.signs 31 0x962161a8619792a6917461747642a981978192819671647186217621a1404230213061a842a7a17491748273814376a2a072978174a08470a27032707130)) = box27087_5_gram17_run0 := by decide +kernel

private theorem box27087_5_gram17_run : box27087_5_gram16_left.bind (run row27087Orientation.signs 31 0x962161a8619792a6917461747642a981978192819671647186217621a1404230213061a842a7a17491748273814376a2a072978174a08470a27032707130) = box27087_5_gram17_run0 :=
  box27087_5_gram17_run0_eq

def box27087_5_gram17 : Tree 12 := .close 31 0x962161a8619792a6917461747642a981978192819671647186217621a1404230213061a842a7a17491748273814376a2a072978174a08470a27032707130
private theorem box27087_5_gram17_checked : box27087_5_gram17.checkToFrom row27087Orientation.signs (fun _ => false) box27087_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box27087_5_gram17_run (by decide +kernel)

private def box27087_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_5_gram16_right.bind (run row27087Orientation.signs 26 0x916292819671762182702130321061a892b6b2a69174ba539781862174a0a1402130862061a880738143a0728470a27032707130))).map Grid.toRows)
private def box27087_5_gram18_run0 : Option (Grid 12) := box27087_5_gram18_run0Rows.map Grid.ofRows
private theorem box27087_5_gram18_run0_eq : (box27087_5_gram16_right.bind (run row27087Orientation.signs 26 0x916292819671762182702130321061a892b6b2a69174ba539781862174a0a1402130862061a880738143a0728470a27032707130)) = box27087_5_gram18_run0 := by decide +kernel

private theorem box27087_5_gram18_run : box27087_5_gram16_right.bind (run row27087Orientation.signs 26 0x916292819671762182702130321061a892b6b2a69174ba539781862174a0a1402130862061a880738143a0728470a27032707130) = box27087_5_gram18_run0 :=
  box27087_5_gram18_run0_eq

def box27087_5_gram18 : Tree 12 := .close 26 0x916292819671762182702130321061a892b6b2a69174ba539781862174a0a1402130862061a880738143a0728470a27032707130
private theorem box27087_5_gram18_checked : box27087_5_gram18.checkToFrom row27087Orientation.signs (fun _ => false) box27087_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box27087_5_gram18_run (by decide +kernel)

def box27087_5_gram16 : Tree 12 := .split 6 0xa140814384a0862082738073 0 7 (99720890931110) box27087_5_gram17 box27087_5_gram18
private theorem box27087_5_gram16_checked : box27087_5_gram16.checkToFrom row27087Orientation.signs (fun _ => false) box27087_5_gram15_left = true :=
  Tree.checkToFrom_split_eq box27087_5_gram16_run box27087_5_gram16_left_eq box27087_5_gram16_right_eq box27087_5_gram17_checked box27087_5_gram18_checked

private def box27087_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_5_gram15_right.bind (run row27087Orientation.signs 32 0x7194916261529781928196717621714074307130213061a792b63275b265917465a3a5738273527376538143704363529781532184703270a340a140714074307130))).map Grid.toRows)
private def box27087_5_gram19_run0 : Option (Grid 12) := box27087_5_gram19_run0Rows.map Grid.ofRows
private theorem box27087_5_gram19_run0_eq : (box27087_5_gram15_right.bind (run row27087Orientation.signs 32 0x7194916261529781928196717621714074307130213061a792b63275b265917465a3a5738273527376538143704363529781532184703270a340a140714074307130)) = box27087_5_gram19_run0 := by decide +kernel

private def box27087_5_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_5_gram19_run0.bind (run row27087Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27087_5_gram19_run32 : Option (Grid 12) := box27087_5_gram19_run32Rows.map Grid.ofRows
private theorem box27087_5_gram19_run32_eq : (box27087_5_gram19_run0.bind (run row27087Orientation.signs 1 0x7194)) = box27087_5_gram19_run32 := by decide +kernel

private theorem box27087_5_gram19_run : box27087_5_gram15_right.bind (run row27087Orientation.signs 33 0x7194916261529781928196717621714074307130213061a792b63275b265917465a3a5738273527376538143704363529781532184703270a340a140714074307130) = box27087_5_gram19_run32 :=
  run_from_eq row27087Orientation.signs 32 1 0x7194916261529781928196717621714074307130213061a792b63275b265917465a3a5738273527376538143704363529781532184703270a340a140714074307130 box27087_5_gram19_run0_eq (box27087_5_gram19_run32_eq)

def box27087_5_gram19 : Tree 12 := .close 33 0x7194916261529781928196717621714074307130213061a792b63275b265917465a3a5738273527376538143704363529781532184703270a340a140714074307130
private theorem box27087_5_gram19_checked : box27087_5_gram19.checkToFrom row27087Orientation.signs (fun _ => false) box27087_5_gram15_right = true :=
  Tree.checkToFrom_close_eq box27087_5_gram19_run (by decide +kernel)

def box27087_5_gram15 : Tree 12 := .split 32 0x81438043a04184a08470213063203210a17480436052a04184a074a02130321050a380432130321084a0a340a530a13021308073a07250213270734074307130 3 7 (137359940072270) box27087_5_gram16 box27087_5_gram19
private theorem box27087_5_gram15_checked : box27087_5_gram15.checkToFrom row27087Orientation.signs (fun _ => false) box27087_5_gram13_right = true :=
  Tree.checkToFrom_split_eq box27087_5_gram15_run box27087_5_gram15_left_eq box27087_5_gram15_right_eq box27087_5_gram16_checked box27087_5_gram19_checked

def box27087_5_gram13 : Tree 12 := .split 14 0x70322130321032702130321070323270703221303210924021303270 0 7 (82387838311783) box27087_5_gram14 box27087_5_gram15
private theorem box27087_5_gram13_checked : box27087_5_gram13.checkToFrom row27087Orientation.signs (fun _ => false) box27087_5_gram12_left = true :=
  Tree.checkToFrom_split_eq box27087_5_gram13_run box27087_5_gram13_left_eq box27087_5_gram13_right_eq box27087_5_gram14_checked box27087_5_gram15_checked

private def box27087_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_5_gram12_right.bind (run row27087Orientation.signs 5 0x60727091978197407130))).map Grid.toRows)
private def box27087_5_gram20_run0 : Option (Grid 12) := box27087_5_gram20_run0Rows.map Grid.ofRows
private theorem box27087_5_gram20_run0_eq : (box27087_5_gram12_right.bind (run row27087Orientation.signs 5 0x60727091978197407130)) = box27087_5_gram20_run0 := by decide +kernel

private theorem box27087_5_gram20_run : box27087_5_gram12_right.bind (run row27087Orientation.signs 5 0x60727091978197407130) = box27087_5_gram20_run0 :=
  box27087_5_gram20_run0_eq

private def box27087_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_5_gram20_run0 0 0 0 7 (155171844619917) false).map Grid.toRows)
private def box27087_5_gram20_left : Option (Grid 12) := box27087_5_gram20_leftRows.map Grid.ofRows
private theorem box27087_5_gram20_left_eq : splitChild? row27087Orientation.signs box27087_5_gram20_run0 0 0 0 7 (155171844619917) false = box27087_5_gram20_left := by decide +kernel

private def box27087_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_5_gram20_run0 0 0 0 7 (155171844619917) true).map Grid.toRows)
private def box27087_5_gram20_right : Option (Grid 12) := box27087_5_gram20_rightRows.map Grid.ofRows
private theorem box27087_5_gram20_right_eq : splitChild? row27087Orientation.signs box27087_5_gram20_run0 0 0 0 7 (155171844619917) true = box27087_5_gram20_right := by decide +kernel

private def box27087_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_5_gram20_left.bind (run row27087Orientation.signs 13 0x50a354a1a041a140a530a130a17480a3a0729241427074307130))).map Grid.toRows)
private def box27087_5_gram21_run0 : Option (Grid 12) := box27087_5_gram21_run0Rows.map Grid.ofRows
private theorem box27087_5_gram21_run0_eq : (box27087_5_gram20_left.bind (run row27087Orientation.signs 13 0x50a354a1a041a140a530a130a17480a3a0729241427074307130)) = box27087_5_gram21_run0 := by decide +kernel

private theorem box27087_5_gram21_run : box27087_5_gram20_left.bind (run row27087Orientation.signs 13 0x50a354a1a041a140a530a130a17480a3a0729241427074307130) = box27087_5_gram21_run0 :=
  box27087_5_gram21_run0_eq

private def box27087_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_5_gram21_run0 0 0 3 7 (144341654805076) false).map Grid.toRows)
private def box27087_5_gram21_left : Option (Grid 12) := box27087_5_gram21_leftRows.map Grid.ofRows
private theorem box27087_5_gram21_left_eq : splitChild? row27087Orientation.signs box27087_5_gram21_run0 0 0 3 7 (144341654805076) false = box27087_5_gram21_left := by decide +kernel

private def box27087_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_5_gram21_run0 0 0 3 7 (144341654805076) true).map Grid.toRows)
private def box27087_5_gram21_right : Option (Grid 12) := box27087_5_gram21_rightRows.map Grid.ofRows
private theorem box27087_5_gram21_right_eq : splitChild? row27087Orientation.signs box27087_5_gram21_run0 0 0 3 7 (144341654805076) true = box27087_5_gram21_right := by decide +kernel

private def box27087_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_5_gram21_left.bind (run row27087Orientation.signs 32 0x61a842a781438043978184a074a0a14084308620814380436052a041504184a054a08270a1748043a04184a074a08430a1748043a07284a074a0a2538043a0415087a17484738073a57184a074a03270a140))).map Grid.toRows)
private def box27087_5_gram22_run0 : Option (Grid 12) := box27087_5_gram22_run0Rows.map Grid.ofRows
private theorem box27087_5_gram22_run0_eq : (box27087_5_gram21_left.bind (run row27087Orientation.signs 32 0x61a842a781438043978184a074a0a14084308620814380436052a041504184a054a08270a1748043a04184a074a08430a1748043a07284a074a0a2538043a0415087a17484738073a57184a074a03270a140)) = box27087_5_gram22_run0 := by decide +kernel

private def box27087_5_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_5_gram22_run0.bind (run row27087Orientation.signs 9 0x61a842a781438043978184a074a0a1408430))).map Grid.toRows)
private def box27087_5_gram22_run32 : Option (Grid 12) := box27087_5_gram22_run32Rows.map Grid.ofRows
private theorem box27087_5_gram22_run32_eq : (box27087_5_gram22_run0.bind (run row27087Orientation.signs 9 0x61a842a781438043978184a074a0a1408430)) = box27087_5_gram22_run32 := by decide +kernel

private theorem box27087_5_gram22_run : box27087_5_gram21_left.bind (run row27087Orientation.signs 41 0x61a842a781438043978184a074a0a14084308620814380436052a041504184a054a08270a1748043a04184a074a08430a1748043a07284a074a0a2538043a0415087a17484738073a57184a074a03270a140) = box27087_5_gram22_run32 :=
  run_from_eq row27087Orientation.signs 32 9 0x61a842a781438043978184a074a0a14084308620814380436052a041504184a054a08270a1748043a04184a074a08430a1748043a07284a074a0a2538043a0415087a17484738073a57184a074a03270a140 box27087_5_gram22_run0_eq (box27087_5_gram22_run32_eq)

private def box27087_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_5_gram22_run32 0 0 0 7 (136112894085177) false).map Grid.toRows)
private def box27087_5_gram22_left : Option (Grid 12) := box27087_5_gram22_leftRows.map Grid.ofRows
private theorem box27087_5_gram22_left_eq : splitChild? row27087Orientation.signs box27087_5_gram22_run32 0 0 0 7 (136112894085177) false = box27087_5_gram22_left := by decide +kernel

private def box27087_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_5_gram22_run32 0 0 0 7 (136112894085177) true).map Grid.toRows)
private def box27087_5_gram22_right : Option (Grid 12) := box27087_5_gram22_rightRows.map Grid.ofRows
private theorem box27087_5_gram22_right_eq : splitChild? row27087Orientation.signs box27087_5_gram22_run32 0 0 0 7 (136112894085177) true = box27087_5_gram22_right := by decide +kernel

private def box27087_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_5_gram22_left.bind (run row27087Orientation.signs 26 0x42102198429792a69174a981978192819671762174a0a940a1407140a1749074814376a2a07274a021808470a270827042707130))).map Grid.toRows)
private def box27087_5_gram23_run0 : Option (Grid 12) := box27087_5_gram23_run0Rows.map Grid.ofRows
private theorem box27087_5_gram23_run0_eq : (box27087_5_gram22_left.bind (run row27087Orientation.signs 26 0x42102198429792a69174a981978192819671762174a0a940a1407140a1749074814376a2a07274a021808470a270827042707130)) = box27087_5_gram23_run0 := by decide +kernel

private theorem box27087_5_gram23_run : box27087_5_gram22_left.bind (run row27087Orientation.signs 26 0x42102198429792a69174a981978192819671762174a0a940a1407140a1749074814376a2a07274a021808470a270827042707130) = box27087_5_gram23_run0 :=
  box27087_5_gram23_run0_eq

def box27087_5_gram23 : Tree 12 := .close 26 0x42102198429792a69174a981978192819671762174a0a940a1407140a1749074814376a2a07274a021808470a270827042707130
private theorem box27087_5_gram23_checked : box27087_5_gram23.checkToFrom row27087Orientation.signs (fun _ => false) box27087_5_gram22_left = true :=
  Tree.checkToFrom_close_eq box27087_5_gram23_run (by decide +kernel)

private def box27087_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_5_gram22_right.bind (run row27087Orientation.signs 27 0x9076906560a465a36372a0726072635276427691978190819671a57195716471907150714231762174a0218082703270743071307620))).map Grid.toRows)
private def box27087_5_gram24_run0 : Option (Grid 12) := box27087_5_gram24_run0Rows.map Grid.ofRows
private theorem box27087_5_gram24_run0_eq : (box27087_5_gram22_right.bind (run row27087Orientation.signs 27 0x9076906560a465a36372a0726072635276427691978190819671a57195716471907150714231762174a0218082703270743071307620)) = box27087_5_gram24_run0 := by decide +kernel

private theorem box27087_5_gram24_run : box27087_5_gram22_right.bind (run row27087Orientation.signs 27 0x9076906560a465a36372a0726072635276427691978190819671a57195716471907150714231762174a0218082703270743071307620) = box27087_5_gram24_run0 :=
  box27087_5_gram24_run0_eq

def box27087_5_gram24 : Tree 12 := .close 27 0x9076906560a465a36372a0726072635276427691978190819671a57195716471907150714231762174a0218082703270743071307620
private theorem box27087_5_gram24_checked : box27087_5_gram24.checkToFrom row27087Orientation.signs (fun _ => false) box27087_5_gram22_right = true :=
  Tree.checkToFrom_close_eq box27087_5_gram24_run (by decide +kernel)

def box27087_5_gram22 : Tree 12 := .split 41 0x61a842a781438043978184a074a0a14084308620814380436052a041504184a054a08270a1748043a04184a074a08430a1748043a07284a074a0a2538043a0415087a17484738073a57184a074a03270a140 0 7 (136112894085177) box27087_5_gram23 box27087_5_gram24
private theorem box27087_5_gram22_checked : box27087_5_gram22.checkToFrom row27087Orientation.signs (fun _ => false) box27087_5_gram21_left = true :=
  Tree.checkToFrom_split_eq box27087_5_gram22_run box27087_5_gram22_left_eq box27087_5_gram22_right_eq box27087_5_gram23_checked box27087_5_gram24_checked

private def box27087_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_5_gram21_right.bind (run row27087Orientation.signs 24 0x91626152928196718271527176212130321061a792b63275b265917465a3a57363529781218082703270743071306320))).map Grid.toRows)
private def box27087_5_gram25_run0 : Option (Grid 12) := box27087_5_gram25_run0Rows.map Grid.ofRows
private theorem box27087_5_gram25_run0_eq : (box27087_5_gram21_right.bind (run row27087Orientation.signs 24 0x91626152928196718271527176212130321061a792b63275b265917465a3a57363529781218082703270743071306320)) = box27087_5_gram25_run0 := by decide +kernel

private theorem box27087_5_gram25_run : box27087_5_gram21_right.bind (run row27087Orientation.signs 24 0x91626152928196718271527176212130321061a792b63275b265917465a3a57363529781218082703270743071306320) = box27087_5_gram25_run0 :=
  box27087_5_gram25_run0_eq

def box27087_5_gram25 : Tree 12 := .close 24 0x91626152928196718271527176212130321061a792b63275b265917465a3a57363529781218082703270743071306320
private theorem box27087_5_gram25_checked : box27087_5_gram25.checkToFrom row27087Orientation.signs (fun _ => false) box27087_5_gram21_right = true :=
  Tree.checkToFrom_close_eq box27087_5_gram25_run (by decide +kernel)

def box27087_5_gram21 : Tree 12 := .split 13 0x50a354a1a041a140a530a130a17480a3a0729241427074307130 3 7 (144341654805076) box27087_5_gram22 box27087_5_gram25
private theorem box27087_5_gram21_checked : box27087_5_gram21.checkToFrom row27087Orientation.signs (fun _ => false) box27087_5_gram20_left = true :=
  Tree.checkToFrom_split_eq box27087_5_gram21_run box27087_5_gram21_left_eq box27087_5_gram21_right_eq box27087_5_gram22_checked box27087_5_gram25_checked

private def box27087_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_5_gram20_right.bind (run row27087Orientation.signs 20 0x54a0a540a530542042a7508780a3a053a07270919781857180715071743142313270713074107310))).map Grid.toRows)
private def box27087_5_gram26_run0 : Option (Grid 12) := box27087_5_gram26_run0Rows.map Grid.ofRows
private theorem box27087_5_gram26_run0_eq : (box27087_5_gram20_right.bind (run row27087Orientation.signs 20 0x54a0a540a530542042a7508780a3a053a07270919781857180715071743142313270713074107310)) = box27087_5_gram26_run0 := by decide +kernel

private theorem box27087_5_gram26_run : box27087_5_gram20_right.bind (run row27087Orientation.signs 20 0x54a0a540a530542042a7508780a3a053a07270919781857180715071743142313270713074107310) = box27087_5_gram26_run0 :=
  box27087_5_gram26_run0_eq

def box27087_5_gram26 : Tree 12 := .close 20 0x54a0a540a530542042a7508780a3a053a07270919781857180715071743142313270713074107310
private theorem box27087_5_gram26_checked : box27087_5_gram26.checkToFrom row27087Orientation.signs (fun _ => false) box27087_5_gram20_right = true :=
  Tree.checkToFrom_close_eq box27087_5_gram26_run (by decide +kernel)

def box27087_5_gram20 : Tree 12 := .split 5 0x60727091978197407130 0 7 (155171844619917) box27087_5_gram21 box27087_5_gram26
private theorem box27087_5_gram20_checked : box27087_5_gram20.checkToFrom row27087Orientation.signs (fun _ => false) box27087_5_gram12_right = true :=
  Tree.checkToFrom_split_eq box27087_5_gram20_run box27087_5_gram20_left_eq box27087_5_gram20_right_eq box27087_5_gram21_checked box27087_5_gram26_checked

def box27087_5_gram12 : Tree 12 := .split 10 0xa253423132102130421032102130321021303275 0 7 (117053943550437) box27087_5_gram13 box27087_5_gram20
private theorem box27087_5_gram12_checked : box27087_5_gram12.checkToFrom row27087Orientation.signs (fun _ => false) box27087_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27087_5_gram12_run box27087_5_gram12_left_eq box27087_5_gram12_right_eq box27087_5_gram13_checked box27087_5_gram20_checked

def box27087_5_gram0 : Tree 12 := .split 7 0xa253321021505021a04361529041 3 7 (112494026408898) box27087_5_gram1 box27087_5_gram12
private theorem box27087_5_gram0_checked : box27087_5_gram0.checkToFrom row27087Orientation.signs (fun _ => false) box27087_5_start = true :=
  Tree.checkToFrom_split_eq box27087_5_gram0_run box27087_5_gram0_left_eq box27087_5_gram0_right_eq box27087_5_gram1_checked box27087_5_gram12_checked

def box27087_5 : CoherenceTree 12 := .box box27087_5_gram0

theorem box27087_5_checked : box27087_5.withAngles row27087Pattern row27087Orientation.signs row27087Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27087Pattern) (s := row27087Orientation.signs) (cuts := row27087Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27087_5_gram0)
    box27087_5_start_eq box27087_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
