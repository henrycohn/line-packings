module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box11.Bounds

/-! # Gram checks for row 27679 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_11_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram174_right.bind (run row27679Orientation.signs 2 0xb7417341))).map Grid.toRows)
private def box27679_11_gram206_run0 : Option (Grid 12) := box27679_11_gram206_run0Rows.map Grid.ofRows
private theorem box27679_11_gram206_run0_eq : (box27679_11_gram174_right.bind (run row27679Orientation.signs 2 0xb7417341)) = box27679_11_gram206_run0 := by decide +kernel

private theorem box27679_11_gram206_run : box27679_11_gram174_right.bind (run row27679Orientation.signs 2 0xb7417341) = box27679_11_gram206_run0 :=
  box27679_11_gram206_run0_eq

private def box27679_11_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram206_run0 0 0 3 4 (156003550849997) false).map Grid.toRows)
private def box27679_11_gram206_left : Option (Grid 12) := box27679_11_gram206_leftRows.map Grid.ofRows
private theorem box27679_11_gram206_left_eq : splitChild? row27679Orientation.signs box27679_11_gram206_run0 0 0 3 4 (156003550849997) false = box27679_11_gram206_left := by decide +kernel

private def box27679_11_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram206_run0 0 0 3 4 (156003550849997) true).map Grid.toRows)
private def box27679_11_gram206_right : Option (Grid 12) := box27679_11_gram206_rightRows.map Grid.ofRows
private theorem box27679_11_gram206_right_eq : splitChild? row27679Orientation.signs box27679_11_gram206_run0 0 0 3 4 (156003550849997) true = box27679_11_gram206_right := by decide +kernel

private theorem box27679_11_gram207_run : box27679_11_gram206_left.bind (run row27679Orientation.signs 0 0x0) = box27679_11_gram206_left :=
  run_from_zero row27679Orientation.signs 0 box27679_11_gram206_left

private def box27679_11_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram206_left 0 0 1 7 (-70895121175414) false).map Grid.toRows)
private def box27679_11_gram207_left : Option (Grid 12) := box27679_11_gram207_leftRows.map Grid.ofRows
private theorem box27679_11_gram207_left_eq : splitChild? row27679Orientation.signs box27679_11_gram206_left 0 0 1 7 (-70895121175414) false = box27679_11_gram207_left := by decide +kernel

private def box27679_11_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram206_left 0 0 1 7 (-70895121175414) true).map Grid.toRows)
private def box27679_11_gram207_right : Option (Grid 12) := box27679_11_gram207_rightRows.map Grid.ofRows
private theorem box27679_11_gram207_right_eq : splitChild? row27679Orientation.signs box27679_11_gram206_left 0 0 1 7 (-70895121175414) true = box27679_11_gram207_right := by decide +kernel

private def box27679_11_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram207_left.bind (run row27679Orientation.signs 3 0xa8b7b7817031))).map Grid.toRows)
private def box27679_11_gram208_run0 : Option (Grid 12) := box27679_11_gram208_run0Rows.map Grid.ofRows
private theorem box27679_11_gram208_run0_eq : (box27679_11_gram207_left.bind (run row27679Orientation.signs 3 0xa8b7b7817031)) = box27679_11_gram208_run0 := by decide +kernel

private theorem box27679_11_gram208_run : box27679_11_gram207_left.bind (run row27679Orientation.signs 3 0xa8b7b7817031) = box27679_11_gram208_run0 :=
  box27679_11_gram208_run0_eq

private def box27679_11_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram208_run0 0 0 3 4 (151142998268778) false).map Grid.toRows)
private def box27679_11_gram208_left : Option (Grid 12) := box27679_11_gram208_leftRows.map Grid.ofRows
private theorem box27679_11_gram208_left_eq : splitChild? row27679Orientation.signs box27679_11_gram208_run0 0 0 3 4 (151142998268778) false = box27679_11_gram208_left := by decide +kernel

private def box27679_11_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram208_run0 0 0 3 4 (151142998268778) true).map Grid.toRows)
private def box27679_11_gram208_right : Option (Grid 12) := box27679_11_gram208_rightRows.map Grid.ofRows
private theorem box27679_11_gram208_right_eq : splitChild? row27679Orientation.signs box27679_11_gram208_run0 0 0 3 4 (151142998268778) true = box27679_11_gram208_right := by decide +kernel

private def box27679_11_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram208_left.bind (run row27679Orientation.signs 32 0x85baa387a895a9739571857185baa387a89575a3547185baa387a895b5719571857185ba75a3a973b571a38775a3a897a397b781987197413270a387b184b1938193984391439043734170414031))).map Grid.toRows)
private def box27679_11_gram209_run0 : Option (Grid 12) := box27679_11_gram209_run0Rows.map Grid.ofRows
private theorem box27679_11_gram209_run0_eq : (box27679_11_gram208_left.bind (run row27679Orientation.signs 32 0x85baa387a895a9739571857185baa387a89575a3547185baa387a895b5719571857185ba75a3a973b571a38775a3a897a397b781987197413270a387b184b1938193984391439043734170414031)) = box27679_11_gram209_run0 := by decide +kernel

private def box27679_11_gram209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram209_run0.bind (run row27679Orientation.signs 7 0x85baa387a895a9739571857185ba))).map Grid.toRows)
private def box27679_11_gram209_run32 : Option (Grid 12) := box27679_11_gram209_run32Rows.map Grid.ofRows
private theorem box27679_11_gram209_run32_eq : (box27679_11_gram209_run0.bind (run row27679Orientation.signs 7 0x85baa387a895a9739571857185ba)) = box27679_11_gram209_run32 := by decide +kernel

private theorem box27679_11_gram209_run : box27679_11_gram208_left.bind (run row27679Orientation.signs 39 0x85baa387a895a9739571857185baa387a89575a3547185baa387a895b5719571857185ba75a3a973b571a38775a3a897a397b781987197413270a387b184b1938193984391439043734170414031) = box27679_11_gram209_run32 :=
  run_from_eq row27679Orientation.signs 32 7 0x85baa387a895a9739571857185baa387a89575a3547185baa387a895b5719571857185ba75a3a973b571a38775a3a897a397b781987197413270a387b184b1938193984391439043734170414031 box27679_11_gram209_run0_eq (box27679_11_gram209_run32_eq)

private def box27679_11_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram209_run32 0 0 1 7 (-75435036252446) false).map Grid.toRows)
private def box27679_11_gram209_left : Option (Grid 12) := box27679_11_gram209_leftRows.map Grid.ofRows
private theorem box27679_11_gram209_left_eq : splitChild? row27679Orientation.signs box27679_11_gram209_run32 0 0 1 7 (-75435036252446) false = box27679_11_gram209_left := by decide +kernel

private def box27679_11_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram209_run32 0 0 1 7 (-75435036252446) true).map Grid.toRows)
private def box27679_11_gram209_right : Option (Grid 12) := box27679_11_gram209_rightRows.map Grid.ofRows
private theorem box27679_11_gram209_right_eq : splitChild? row27679Orientation.signs box27679_11_gram209_run32 0 0 1 7 (-75435036252446) true = box27679_11_gram209_right := by decide +kernel

private def box27679_11_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram209_left.bind (run row27679Orientation.signs 32 0x2196217661a521a57695a6759275976575a392a352a3a673a2739571a371537153a76197a387a187759652969576a16575a3a6737632a8719571534192703270a3976197a387a1877596a89575a3a97381732173763298719571857154719741734153417041))).map Grid.toRows)
private def box27679_11_gram210_run0 : Option (Grid 12) := box27679_11_gram210_run0Rows.map Grid.ofRows
private theorem box27679_11_gram210_run0_eq : (box27679_11_gram209_left.bind (run row27679Orientation.signs 32 0x2196217661a521a57695a6759275976575a392a352a3a673a2739571a371537153a76197a387a187759652969576a16575a3a6737632a8719571534192703270a3976197a387a1877596a89575a3a97381732173763298719571857154719741734153417041)) = box27679_11_gram210_run0 := by decide +kernel

private def box27679_11_gram210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram210_run0.bind (run row27679Orientation.signs 19 0x2196217661a521a57695a6759275976575a392a352a3a673a2739571a371537153a76197a387))).map Grid.toRows)
private def box27679_11_gram210_run32 : Option (Grid 12) := box27679_11_gram210_run32Rows.map Grid.ofRows
private theorem box27679_11_gram210_run32_eq : (box27679_11_gram210_run0.bind (run row27679Orientation.signs 19 0x2196217661a521a57695a6759275976575a392a352a3a673a2739571a371537153a76197a387)) = box27679_11_gram210_run32 := by decide +kernel

private theorem box27679_11_gram210_run : box27679_11_gram209_left.bind (run row27679Orientation.signs 51 0x2196217661a521a57695a6759275976575a392a352a3a673a2739571a371537153a76197a387a187759652969576a16575a3a6737632a8719571534192703270a3976197a387a1877596a89575a3a97381732173763298719571857154719741734153417041) = box27679_11_gram210_run32 :=
  run_from_eq row27679Orientation.signs 32 19 0x2196217661a521a57695a6759275976575a392a352a3a673a2739571a371537153a76197a387a187759652969576a16575a3a6737632a8719571534192703270a3976197a387a1877596a89575a3a97381732173763298719571857154719741734153417041 box27679_11_gram210_run0_eq (box27679_11_gram210_run32_eq)

def box27679_11_gram210 : Tree 12 := .close 51 0x2196217661a521a57695a6759275976575a392a352a3a673a2739571a371537153a76197a387a187759652969576a16575a3a6737632a8719571534192703270a3976197a387a1877596a89575a3a97381732173763298719571857154719741734153417041
private theorem box27679_11_gram210_checked : box27679_11_gram210.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram209_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram210_run (by decide +kernel)

private def box27679_11_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram209_right.bind (run row27679Orientation.signs 21 0x70627691609161a5a165a673607376323270a3976197a187a895a9738173763295718571974173417041))).map Grid.toRows)
private def box27679_11_gram211_run0 : Option (Grid 12) := box27679_11_gram211_run0Rows.map Grid.ofRows
private theorem box27679_11_gram211_run0_eq : (box27679_11_gram209_right.bind (run row27679Orientation.signs 21 0x70627691609161a5a165a673607376323270a3976197a187a895a9738173763295718571974173417041)) = box27679_11_gram211_run0 := by decide +kernel

private theorem box27679_11_gram211_run : box27679_11_gram209_right.bind (run row27679Orientation.signs 21 0x70627691609161a5a165a673607376323270a3976197a187a895a9738173763295718571974173417041) = box27679_11_gram211_run0 :=
  box27679_11_gram211_run0_eq

def box27679_11_gram211 : Tree 12 := .close 21 0x70627691609161a5a165a673607376323270a3976197a187a895a9738173763295718571974173417041
private theorem box27679_11_gram211_checked : box27679_11_gram211.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram209_right = true :=
  Tree.checkToFrom_close_eq box27679_11_gram211_run (by decide +kernel)

def box27679_11_gram209 : Tree 12 := .split 39 0x85baa387a895a9739571857185baa387a89575a3547185baa387a895b5719571857185ba75a3a973b571a38775a3a897a397b781987197413270a387b184b1938193984391439043734170414031 1 7 (-75435036252446) box27679_11_gram210 box27679_11_gram211
private theorem box27679_11_gram209_checked : box27679_11_gram209.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram208_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram209_run box27679_11_gram209_left_eq box27679_11_gram209_right_eq box27679_11_gram210_checked box27679_11_gram211_checked

private def box27679_11_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram208_right.bind (run row27679Orientation.signs 28 0x85bab57175a3a387a187a165a673a132b781a897a3976197b184217376329871847197413270a387b1938193984391439043734170414031))).map Grid.toRows)
private def box27679_11_gram212_run0 : Option (Grid 12) := box27679_11_gram212_run0Rows.map Grid.ofRows
private theorem box27679_11_gram212_run0_eq : (box27679_11_gram208_right.bind (run row27679Orientation.signs 28 0x85bab57175a3a387a187a165a673a132b781a897a3976197b184217376329871847197413270a387b1938193984391439043734170414031)) = box27679_11_gram212_run0 := by decide +kernel

private theorem box27679_11_gram212_run : box27679_11_gram208_right.bind (run row27679Orientation.signs 28 0x85bab57175a3a387a187a165a673a132b781a897a3976197b184217376329871847197413270a387b1938193984391439043734170414031) = box27679_11_gram212_run0 :=
  box27679_11_gram212_run0_eq

private def box27679_11_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram212_run0 0 0 1 7 (-75435036252446) false).map Grid.toRows)
private def box27679_11_gram212_left : Option (Grid 12) := box27679_11_gram212_leftRows.map Grid.ofRows
private theorem box27679_11_gram212_left_eq : splitChild? row27679Orientation.signs box27679_11_gram212_run0 0 0 1 7 (-75435036252446) false = box27679_11_gram212_left := by decide +kernel

private def box27679_11_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram212_run0 0 0 1 7 (-75435036252446) true).map Grid.toRows)
private def box27679_11_gram212_right : Option (Grid 12) := box27679_11_gram212_rightRows.map Grid.ofRows
private theorem box27679_11_gram212_right_eq : splitChild? row27679Orientation.signs box27679_11_gram212_run0 0 0 1 7 (-75435036252446) true = box27679_11_gram212_right := by decide +kernel

private def box27679_11_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram212_left.bind (run row27679Orientation.signs 32 0x1096917661a576959765609475a3a67360727532769195716471a3716371537197617561534164316197a387a1875296957661a5a16575a352a3a673a273a17375637632a87195715471a371534192703270a8976197a387a895a16575a3a973a673817376329871957185715471a371974173417041))).map Grid.toRows)
private def box27679_11_gram213_run0 : Option (Grid 12) := box27679_11_gram213_run0Rows.map Grid.ofRows
private theorem box27679_11_gram213_run0_eq : (box27679_11_gram212_left.bind (run row27679Orientation.signs 32 0x1096917661a576959765609475a3a67360727532769195716471a3716371537197617561534164316197a387a1875296957661a5a16575a352a3a673a273a17375637632a87195715471a371534192703270a8976197a387a895a16575a3a973a673817376329871957185715471a371974173417041)) = box27679_11_gram213_run0 := by decide +kernel

private def box27679_11_gram213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram213_run0.bind (run row27679Orientation.signs 27 0x1096917661a576959765609475a3a67360727532769195716471a3716371537197617561534164316197a387a1875296957661a5a165))).map Grid.toRows)
private def box27679_11_gram213_run32 : Option (Grid 12) := box27679_11_gram213_run32Rows.map Grid.ofRows
private theorem box27679_11_gram213_run32_eq : (box27679_11_gram213_run0.bind (run row27679Orientation.signs 27 0x1096917661a576959765609475a3a67360727532769195716471a3716371537197617561534164316197a387a1875296957661a5a165)) = box27679_11_gram213_run32 := by decide +kernel

private theorem box27679_11_gram213_run : box27679_11_gram212_left.bind (run row27679Orientation.signs 59 0x1096917661a576959765609475a3a67360727532769195716471a3716371537197617561534164316197a387a1875296957661a5a16575a352a3a673a273a17375637632a87195715471a371534192703270a8976197a387a895a16575a3a973a673817376329871957185715471a371974173417041) = box27679_11_gram213_run32 :=
  run_from_eq row27679Orientation.signs 32 27 0x1096917661a576959765609475a3a67360727532769195716471a3716371537197617561534164316197a387a1875296957661a5a16575a352a3a673a273a17375637632a87195715471a371534192703270a8976197a387a895a16575a3a973a673817376329871957185715471a371974173417041 box27679_11_gram213_run0_eq (box27679_11_gram213_run32_eq)

def box27679_11_gram213 : Tree 12 := .close 59 0x1096917661a576959765609475a3a67360727532769195716471a3716371537197617561534164316197a387a1875296957661a5a16575a352a3a673a273a17375637632a87195715471a371534192703270a8976197a387a895a16575a3a973a673817376329871957185715471a371974173417041
private theorem box27679_11_gram213_checked : box27679_11_gram213.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram212_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram213_run (by decide +kernel)

private def box27679_11_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram212_right.bind (run row27679Orientation.signs 19 0x106363726072769161a5a67376323270a397a387a187a895a973817395718571974173417041))).map Grid.toRows)
private def box27679_11_gram214_run0 : Option (Grid 12) := box27679_11_gram214_run0Rows.map Grid.ofRows
private theorem box27679_11_gram214_run0_eq : (box27679_11_gram212_right.bind (run row27679Orientation.signs 19 0x106363726072769161a5a67376323270a397a387a187a895a973817395718571974173417041)) = box27679_11_gram214_run0 := by decide +kernel

private theorem box27679_11_gram214_run : box27679_11_gram212_right.bind (run row27679Orientation.signs 19 0x106363726072769161a5a67376323270a397a387a187a895a973817395718571974173417041) = box27679_11_gram214_run0 :=
  box27679_11_gram214_run0_eq

def box27679_11_gram214 : Tree 12 := .close 19 0x106363726072769161a5a67376323270a397a387a187a895a973817395718571974173417041
private theorem box27679_11_gram214_checked : box27679_11_gram214.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram212_right = true :=
  Tree.checkToFrom_close_eq box27679_11_gram214_run (by decide +kernel)

def box27679_11_gram212 : Tree 12 := .split 28 0x85bab57175a3a387a187a165a673a132b781a897a3976197b184217376329871847197413270a387b1938193984391439043734170414031 1 7 (-75435036252446) box27679_11_gram213 box27679_11_gram214
private theorem box27679_11_gram212_checked : box27679_11_gram212.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram208_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram212_run box27679_11_gram212_left_eq box27679_11_gram212_right_eq box27679_11_gram213_checked box27679_11_gram214_checked

def box27679_11_gram208 : Tree 12 := .split 3 0xa8b7b7817031 3 4 (151142998268778) box27679_11_gram209 box27679_11_gram212
private theorem box27679_11_gram208_checked : box27679_11_gram208.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram207_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram208_run box27679_11_gram208_left_eq box27679_11_gram208_right_eq box27679_11_gram209_checked box27679_11_gram212_checked

private def box27679_11_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram207_right.bind (run row27679Orientation.signs 4 0xa8b7b78197417031))).map Grid.toRows)
private def box27679_11_gram215_run0 : Option (Grid 12) := box27679_11_gram215_run0Rows.map Grid.ofRows
private theorem box27679_11_gram215_run0_eq : (box27679_11_gram207_right.bind (run row27679Orientation.signs 4 0xa8b7b78197417031)) = box27679_11_gram215_run0 := by decide +kernel

private theorem box27679_11_gram215_run : box27679_11_gram207_right.bind (run row27679Orientation.signs 4 0xa8b7b78197417031) = box27679_11_gram215_run0 :=
  box27679_11_gram215_run0_eq

private def box27679_11_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram215_run0 0 0 3 4 (151142998268778) false).map Grid.toRows)
private def box27679_11_gram215_left : Option (Grid 12) := box27679_11_gram215_leftRows.map Grid.ofRows
private theorem box27679_11_gram215_left_eq : splitChild? row27679Orientation.signs box27679_11_gram215_run0 0 0 3 4 (151142998268778) false = box27679_11_gram215_left := by decide +kernel

private def box27679_11_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram215_run0 0 0 3 4 (151142998268778) true).map Grid.toRows)
private def box27679_11_gram215_right : Option (Grid 12) := box27679_11_gram215_rightRows.map Grid.ofRows
private theorem box27679_11_gram215_right_eq : splitChild? row27679Orientation.signs box27679_11_gram215_run0 0 0 3 4 (151142998268778) true = box27679_11_gram215_right := by decide +kernel

private def box27679_11_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram215_left.bind (run row27679Orientation.signs 29 0xa187a895a174a97195718571a49085baa187a08775a3b571a897a397a09775a398719741a397a387b19381939843914390438043734170414031))).map Grid.toRows)
private def box27679_11_gram216_run0 : Option (Grid 12) := box27679_11_gram216_run0Rows.map Grid.ofRows
private theorem box27679_11_gram216_run0_eq : (box27679_11_gram215_left.bind (run row27679Orientation.signs 29 0xa187a895a174a97195718571a49085baa187a08775a3b571a897a397a09775a398719741a397a387b19381939843914390438043734170414031)) = box27679_11_gram216_run0 := by decide +kernel

private theorem box27679_11_gram216_run : box27679_11_gram215_left.bind (run row27679Orientation.signs 29 0xa187a895a174a97195718571a49085baa187a08775a3b571a897a397a09775a398719741a397a387b19381939843914390438043734170414031) = box27679_11_gram216_run0 :=
  box27679_11_gram216_run0_eq

private def box27679_11_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram216_run0 0 0 1 7 (-66355206098383) false).map Grid.toRows)
private def box27679_11_gram216_left : Option (Grid 12) := box27679_11_gram216_leftRows.map Grid.ofRows
private theorem box27679_11_gram216_left_eq : splitChild? row27679Orientation.signs box27679_11_gram216_run0 0 0 1 7 (-66355206098383) false = box27679_11_gram216_left := by decide +kernel

private def box27679_11_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram216_run0 0 0 1 7 (-66355206098383) true).map Grid.toRows)
private def box27679_11_gram216_right : Option (Grid 12) := box27679_11_gram216_rightRows.map Grid.ofRows
private theorem box27679_11_gram216_right_eq : splitChild? row27679Orientation.signs box27679_11_gram216_run0 0 0 1 7 (-66355206098383) true = box27679_11_gram216_right := by decide +kernel

private def box27679_11_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram216_left.bind (run row27679Orientation.signs 15 0x719661a5a174a6737632a4903270a397a187a0878173a871974173417041))).map Grid.toRows)
private def box27679_11_gram217_run0 : Option (Grid 12) := box27679_11_gram217_run0Rows.map Grid.ofRows
private theorem box27679_11_gram217_run0_eq : (box27679_11_gram216_left.bind (run row27679Orientation.signs 15 0x719661a5a174a6737632a4903270a397a187a0878173a871974173417041)) = box27679_11_gram217_run0 := by decide +kernel

private theorem box27679_11_gram217_run : box27679_11_gram216_left.bind (run row27679Orientation.signs 15 0x719661a5a174a6737632a4903270a397a187a0878173a871974173417041) = box27679_11_gram217_run0 :=
  box27679_11_gram217_run0_eq

def box27679_11_gram217 : Tree 12 := .close 15 0x719661a5a174a6737632a4903270a397a187a0878173a871974173417041
private theorem box27679_11_gram217_checked : box27679_11_gram217.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram216_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram217_run (by decide +kernel)

private def box27679_11_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram216_right.bind (run row27679Orientation.signs 12 0x719661a5a673617376323270a397a387a187974173417041))).map Grid.toRows)
private def box27679_11_gram218_run0 : Option (Grid 12) := box27679_11_gram218_run0Rows.map Grid.ofRows
private theorem box27679_11_gram218_run0_eq : (box27679_11_gram216_right.bind (run row27679Orientation.signs 12 0x719661a5a673617376323270a397a387a187974173417041)) = box27679_11_gram218_run0 := by decide +kernel

private theorem box27679_11_gram218_run : box27679_11_gram216_right.bind (run row27679Orientation.signs 12 0x719661a5a673617376323270a397a387a187974173417041) = box27679_11_gram218_run0 :=
  box27679_11_gram218_run0_eq

def box27679_11_gram218 : Tree 12 := .close 12 0x719661a5a673617376323270a397a387a187974173417041
private theorem box27679_11_gram218_checked : box27679_11_gram218.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram216_right = true :=
  Tree.checkToFrom_close_eq box27679_11_gram218_run (by decide +kernel)

def box27679_11_gram216 : Tree 12 := .split 29 0xa187a895a174a97195718571a49085baa187a08775a3b571a897a397a09775a398719741a397a387b19381939843914390438043734170414031 1 7 (-66355206098383) box27679_11_gram217 box27679_11_gram218
private theorem box27679_11_gram216_checked : box27679_11_gram216.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram215_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram216_run box27679_11_gram216_left_eq box27679_11_gram216_right_eq box27679_11_gram217_checked box27679_11_gram218_checked

private def box27679_11_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram215_right.bind (run row27679Orientation.signs 32 0xa365a165a67375635341a365a6735471a365a67375635341a3655471a673756353415471756353415471a387a18775635341a897a397619776325471974198313270819398439143734170414031))).map Grid.toRows)
private def box27679_11_gram219_run0 : Option (Grid 12) := box27679_11_gram219_run0Rows.map Grid.ofRows
private theorem box27679_11_gram219_run0_eq : (box27679_11_gram215_right.bind (run row27679Orientation.signs 32 0xa365a165a67375635341a365a6735471a365a67375635341a3655471a673756353415471756353415471a387a18775635341a897a397619776325471974198313270819398439143734170414031)) = box27679_11_gram219_run0 := by decide +kernel

private def box27679_11_gram219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram219_run0.bind (run row27679Orientation.signs 7 0xa365a165a67375635341a365a673))).map Grid.toRows)
private def box27679_11_gram219_run32 : Option (Grid 12) := box27679_11_gram219_run32Rows.map Grid.ofRows
private theorem box27679_11_gram219_run32_eq : (box27679_11_gram219_run0.bind (run row27679Orientation.signs 7 0xa365a165a67375635341a365a673)) = box27679_11_gram219_run32 := by decide +kernel

private theorem box27679_11_gram219_run : box27679_11_gram215_right.bind (run row27679Orientation.signs 39 0xa365a165a67375635341a365a6735471a365a67375635341a3655471a673756353415471756353415471a387a18775635341a897a397619776325471974198313270819398439143734170414031) = box27679_11_gram219_run32 :=
  run_from_eq row27679Orientation.signs 32 7 0xa365a165a67375635341a365a6735471a365a67375635341a3655471a673756353415471756353415471a387a18775635341a897a397619776325471974198313270819398439143734170414031 box27679_11_gram219_run0_eq (box27679_11_gram219_run32_eq)

private def box27679_11_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram219_run32 0 0 1 7 (-66355206098383) false).map Grid.toRows)
private def box27679_11_gram219_left : Option (Grid 12) := box27679_11_gram219_leftRows.map Grid.ofRows
private theorem box27679_11_gram219_left_eq : splitChild? row27679Orientation.signs box27679_11_gram219_run32 0 0 1 7 (-66355206098383) false = box27679_11_gram219_left := by decide +kernel

private def box27679_11_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram219_run32 0 0 1 7 (-66355206098383) true).map Grid.toRows)
private def box27679_11_gram219_right : Option (Grid 12) := box27679_11_gram219_rightRows.map Grid.ofRows
private theorem box27679_11_gram219_right_eq : splitChild? row27679Orientation.signs box27679_11_gram219_run32 0 0 1 7 (-66355206098383) true = box27679_11_gram219_right := by decide +kernel

private def box27679_11_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram219_left.bind (run row27679Orientation.signs 11 0x719661a5a67376323270a387a187a365a67373417041))).map Grid.toRows)
private def box27679_11_gram220_run0 : Option (Grid 12) := box27679_11_gram220_run0Rows.map Grid.ofRows
private theorem box27679_11_gram220_run0_eq : (box27679_11_gram219_left.bind (run row27679Orientation.signs 11 0x719661a5a67376323270a387a187a365a67373417041)) = box27679_11_gram220_run0 := by decide +kernel

private theorem box27679_11_gram220_run : box27679_11_gram219_left.bind (run row27679Orientation.signs 11 0x719661a5a67376323270a387a187a365a67373417041) = box27679_11_gram220_run0 :=
  box27679_11_gram220_run0_eq

def box27679_11_gram220 : Tree 12 := .close 11 0x719661a5a67376323270a387a187a365a67373417041
private theorem box27679_11_gram220_checked : box27679_11_gram220.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram219_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram220_run (by decide +kernel)

private def box27679_11_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram219_right.bind (run row27679Orientation.signs 14 0x71a575637632637153413270a18761a5a6737632a871547173417041))).map Grid.toRows)
private def box27679_11_gram221_run0 : Option (Grid 12) := box27679_11_gram221_run0Rows.map Grid.ofRows
private theorem box27679_11_gram221_run0_eq : (box27679_11_gram219_right.bind (run row27679Orientation.signs 14 0x71a575637632637153413270a18761a5a6737632a871547173417041)) = box27679_11_gram221_run0 := by decide +kernel

private theorem box27679_11_gram221_run : box27679_11_gram219_right.bind (run row27679Orientation.signs 14 0x71a575637632637153413270a18761a5a6737632a871547173417041) = box27679_11_gram221_run0 :=
  box27679_11_gram221_run0_eq

def box27679_11_gram221 : Tree 12 := .close 14 0x71a575637632637153413270a18761a5a6737632a871547173417041
private theorem box27679_11_gram221_checked : box27679_11_gram221.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram219_right = true :=
  Tree.checkToFrom_close_eq box27679_11_gram221_run (by decide +kernel)

def box27679_11_gram219 : Tree 12 := .split 39 0xa365a165a67375635341a365a6735471a365a67375635341a3655471a673756353415471756353415471a387a18775635341a897a397619776325471974198313270819398439143734170414031 1 7 (-66355206098383) box27679_11_gram220 box27679_11_gram221
private theorem box27679_11_gram219_checked : box27679_11_gram219.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram215_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram219_run box27679_11_gram219_left_eq box27679_11_gram219_right_eq box27679_11_gram220_checked box27679_11_gram221_checked

def box27679_11_gram215 : Tree 12 := .split 4 0xa8b7b78197417031 3 4 (151142998268778) box27679_11_gram216 box27679_11_gram219
private theorem box27679_11_gram215_checked : box27679_11_gram215.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram207_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram215_run box27679_11_gram215_left_eq box27679_11_gram215_right_eq box27679_11_gram216_checked box27679_11_gram219_checked

def box27679_11_gram207 : Tree 12 := .split 0 0x0 1 7 (-70895121175414) box27679_11_gram208 box27679_11_gram215
private theorem box27679_11_gram207_checked : box27679_11_gram207.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram206_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram207_run box27679_11_gram207_left_eq box27679_11_gram207_right_eq box27679_11_gram208_checked box27679_11_gram215_checked

private def box27679_11_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram206_right.bind (run row27679Orientation.signs 4 0xb184819398439143))).map Grid.toRows)
private def box27679_11_gram222_run0 : Option (Grid 12) := box27679_11_gram222_run0Rows.map Grid.ofRows
private theorem box27679_11_gram222_run0_eq : (box27679_11_gram206_right.bind (run row27679Orientation.signs 4 0xb184819398439143)) = box27679_11_gram222_run0 := by decide +kernel

private theorem box27679_11_gram222_run : box27679_11_gram206_right.bind (run row27679Orientation.signs 4 0xb184819398439143) = box27679_11_gram222_run0 :=
  box27679_11_gram222_run0_eq

private def box27679_11_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram222_run0 0 0 1 7 (-70895121175414) false).map Grid.toRows)
private def box27679_11_gram222_left : Option (Grid 12) := box27679_11_gram222_leftRows.map Grid.ofRows
private theorem box27679_11_gram222_left_eq : splitChild? row27679Orientation.signs box27679_11_gram222_run0 0 0 1 7 (-70895121175414) false = box27679_11_gram222_left := by decide +kernel

private def box27679_11_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram222_run0 0 0 1 7 (-70895121175414) true).map Grid.toRows)
private def box27679_11_gram222_right : Option (Grid 12) := box27679_11_gram222_rightRows.map Grid.ofRows
private theorem box27679_11_gram222_right_eq : splitChild? row27679Orientation.signs box27679_11_gram222_run0 0 0 1 7 (-70895121175414) true = box27679_11_gram222_right := by decide +kernel

private def box27679_11_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram222_left.bind (run row27679Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27679_11_gram223_run0 : Option (Grid 12) := box27679_11_gram223_run0Rows.map Grid.ofRows
private theorem box27679_11_gram223_run0_eq : (box27679_11_gram222_left.bind (run row27679Orientation.signs 1 0x7031)) = box27679_11_gram223_run0 := by decide +kernel

private theorem box27679_11_gram223_run : box27679_11_gram222_left.bind (run row27679Orientation.signs 1 0x7031) = box27679_11_gram223_run0 :=
  box27679_11_gram223_run0_eq

private def box27679_11_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram223_run0 0 0 3 4 (160864103431216) false).map Grid.toRows)
private def box27679_11_gram223_left : Option (Grid 12) := box27679_11_gram223_leftRows.map Grid.ofRows
private theorem box27679_11_gram223_left_eq : splitChild? row27679Orientation.signs box27679_11_gram223_run0 0 0 3 4 (160864103431216) false = box27679_11_gram223_left := by decide +kernel

private def box27679_11_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram223_run0 0 0 3 4 (160864103431216) true).map Grid.toRows)
private def box27679_11_gram223_right : Option (Grid 12) := box27679_11_gram223_rightRows.map Grid.ofRows
private theorem box27679_11_gram223_right_eq : splitChild? row27679Orientation.signs box27679_11_gram223_run0 0 0 3 4 (160864103431216) true = box27679_11_gram223_right := by decide +kernel

private def box27679_11_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram223_left.bind (run row27679Orientation.signs 21 0xa16575a3a673a387a187a1b8a897a39761977632974198313270b1938193984391439043734170414031))).map Grid.toRows)
private def box27679_11_gram224_run0 : Option (Grid 12) := box27679_11_gram224_run0Rows.map Grid.ofRows
private theorem box27679_11_gram224_run0_eq : (box27679_11_gram223_left.bind (run row27679Orientation.signs 21 0xa16575a3a673a387a187a1b8a897a39761977632974198313270b1938193984391439043734170414031)) = box27679_11_gram224_run0 := by decide +kernel

private theorem box27679_11_gram224_run : box27679_11_gram223_left.bind (run row27679Orientation.signs 21 0xa16575a3a673a387a187a1b8a897a39761977632974198313270b1938193984391439043734170414031) = box27679_11_gram224_run0 :=
  box27679_11_gram224_run0_eq

private def box27679_11_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram224_run0 0 0 1 7 (-75435036252446) false).map Grid.toRows)
private def box27679_11_gram224_left : Option (Grid 12) := box27679_11_gram224_leftRows.map Grid.ofRows
private theorem box27679_11_gram224_left_eq : splitChild? row27679Orientation.signs box27679_11_gram224_run0 0 0 1 7 (-75435036252446) false = box27679_11_gram224_left := by decide +kernel

private def box27679_11_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram224_run0 0 0 1 7 (-75435036252446) true).map Grid.toRows)
private def box27679_11_gram224_right : Option (Grid 12) := box27679_11_gram224_rightRows.map Grid.ofRows
private theorem box27679_11_gram224_right_eq : splitChild? row27679Orientation.signs box27679_11_gram224_run0 0 0 1 7 (-75435036252446) true = box27679_11_gram224_right := by decide +kernel

private def box27679_11_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram224_left.bind (run row27679Orientation.signs 32 0x1096917661a59765609475a36493a673607276919571a37163715371756164316197a387a18761a5a16575a3a6737632a871a37153413270a8976197a387a187a165a67376325471a371974173417041))).map Grid.toRows)
private def box27679_11_gram225_run0 : Option (Grid 12) := box27679_11_gram225_run0Rows.map Grid.ofRows
private theorem box27679_11_gram225_run0_eq : (box27679_11_gram224_left.bind (run row27679Orientation.signs 32 0x1096917661a59765609475a36493a673607276919571a37163715371756164316197a387a18761a5a16575a3a6737632a871a37153413270a8976197a387a187a165a67376325471a371974173417041)) = box27679_11_gram225_run0 := by decide +kernel

private def box27679_11_gram225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram225_run0.bind (run row27679Orientation.signs 8 0x1096917661a59765609475a36493a673))).map Grid.toRows)
private def box27679_11_gram225_run32 : Option (Grid 12) := box27679_11_gram225_run32Rows.map Grid.ofRows
private theorem box27679_11_gram225_run32_eq : (box27679_11_gram225_run0.bind (run row27679Orientation.signs 8 0x1096917661a59765609475a36493a673)) = box27679_11_gram225_run32 := by decide +kernel

private theorem box27679_11_gram225_run : box27679_11_gram224_left.bind (run row27679Orientation.signs 40 0x1096917661a59765609475a36493a673607276919571a37163715371756164316197a387a18761a5a16575a3a6737632a871a37153413270a8976197a387a187a165a67376325471a371974173417041) = box27679_11_gram225_run32 :=
  run_from_eq row27679Orientation.signs 32 8 0x1096917661a59765609475a36493a673607276919571a37163715371756164316197a387a18761a5a16575a3a6737632a871a37153413270a8976197a387a187a165a67376325471a371974173417041 box27679_11_gram225_run0_eq (box27679_11_gram225_run32_eq)

def box27679_11_gram225 : Tree 12 := .close 40 0x1096917661a59765609475a36493a673607276919571a37163715371756164316197a387a18761a5a16575a3a6737632a871a37153413270a8976197a387a187a165a67376325471a371974173417041
private theorem box27679_11_gram225_checked : box27679_11_gram225.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram224_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram225_run (by decide +kernel)

private def box27679_11_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram224_right.bind (run row27679Orientation.signs 27 0x70627691609160b9619761a5b084a6737632b671a371b4903270a387a18761a5a165b084a673847380737632b781a371974173417041))).map Grid.toRows)
private def box27679_11_gram226_run0 : Option (Grid 12) := box27679_11_gram226_run0Rows.map Grid.ofRows
private theorem box27679_11_gram226_run0_eq : (box27679_11_gram224_right.bind (run row27679Orientation.signs 27 0x70627691609160b9619761a5b084a6737632b671a371b4903270a387a18761a5a165b084a673847380737632b781a371974173417041)) = box27679_11_gram226_run0 := by decide +kernel

private theorem box27679_11_gram226_run : box27679_11_gram224_right.bind (run row27679Orientation.signs 27 0x70627691609160b9619761a5b084a6737632b671a371b4903270a387a18761a5a165b084a673847380737632b781a371974173417041) = box27679_11_gram226_run0 :=
  box27679_11_gram226_run0_eq

def box27679_11_gram226 : Tree 12 := .close 27 0x70627691609160b9619761a5b084a6737632b671a371b4903270a387a18761a5a165b084a673847380737632b781a371974173417041
private theorem box27679_11_gram226_checked : box27679_11_gram226.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram224_right = true :=
  Tree.checkToFrom_close_eq box27679_11_gram226_run (by decide +kernel)

def box27679_11_gram224 : Tree 12 := .split 21 0xa16575a3a673a387a187a1b8a897a39761977632974198313270b1938193984391439043734170414031 1 7 (-75435036252446) box27679_11_gram225 box27679_11_gram226
private theorem box27679_11_gram224_checked : box27679_11_gram224.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram223_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram224_run box27679_11_gram224_left_eq box27679_11_gram224_right_eq box27679_11_gram225_checked box27679_11_gram226_checked

private def box27679_11_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram223_right.bind (run row27679Orientation.signs 32 0x61a56094a673a37163716431a3b861a5a165a673a871a3716371a3b861a5a165a673a871a3716371a3b861a5a165a673a871a371a3b8a165a673a871a371a3b8a165a673a871a371a3b8a165a673a871a371a165a673a3b8a187a871a187a165a673a3b8a897a397619776329741983132708193984391439043734170414031))).map Grid.toRows)
private def box27679_11_gram227_run0 : Option (Grid 12) := box27679_11_gram227_run0Rows.map Grid.ofRows
private theorem box27679_11_gram227_run0_eq : (box27679_11_gram223_right.bind (run row27679Orientation.signs 32 0x61a56094a673a37163716431a3b861a5a165a673a871a3716371a3b861a5a165a673a871a3716371a3b861a5a165a673a871a371a3b8a165a673a871a371a3b8a165a673a871a371a3b8a165a673a871a371a165a673a3b8a187a871a187a165a673a3b8a897a397619776329741983132708193984391439043734170414031)) = box27679_11_gram227_run0 := by decide +kernel

private def box27679_11_gram227_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram227_run0.bind (run row27679Orientation.signs 32 0x61a56094a673a37163716431a3b861a5a165a673a871a3716371a3b861a5a165a673a871a3716371a3b861a5a165a673a871a371a3b8a165a673a871a371a3b8))).map Grid.toRows)
private def box27679_11_gram227_run32 : Option (Grid 12) := box27679_11_gram227_run32Rows.map Grid.ofRows
private theorem box27679_11_gram227_run32_eq : (box27679_11_gram227_run0.bind (run row27679Orientation.signs 32 0x61a56094a673a37163716431a3b861a5a165a673a871a3716371a3b861a5a165a673a871a3716371a3b861a5a165a673a871a371a3b8a165a673a871a371a3b8)) = box27679_11_gram227_run32 := by decide +kernel

private theorem box27679_11_gram227_run : box27679_11_gram223_right.bind (run row27679Orientation.signs 64 0x61a56094a673a37163716431a3b861a5a165a673a871a3716371a3b861a5a165a673a871a3716371a3b861a5a165a673a871a371a3b8a165a673a871a371a3b8a165a673a871a371a3b8a165a673a871a371a165a673a3b8a187a871a187a165a673a3b8a897a397619776329741983132708193984391439043734170414031) = box27679_11_gram227_run32 :=
  run_from_eq row27679Orientation.signs 32 32 0x61a56094a673a37163716431a3b861a5a165a673a871a3716371a3b861a5a165a673a871a3716371a3b861a5a165a673a871a371a3b8a165a673a871a371a3b8a165a673a871a371a3b8a165a673a871a371a165a673a3b8a187a871a187a165a673a3b8a897a397619776329741983132708193984391439043734170414031 box27679_11_gram227_run0_eq (box27679_11_gram227_run32_eq)

private def box27679_11_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram227_run32 0 0 1 7 (-75435036252446) false).map Grid.toRows)
private def box27679_11_gram227_left : Option (Grid 12) := box27679_11_gram227_leftRows.map Grid.ofRows
private theorem box27679_11_gram227_left_eq : splitChild? row27679Orientation.signs box27679_11_gram227_run32 0 0 1 7 (-75435036252446) false = box27679_11_gram227_left := by decide +kernel

private def box27679_11_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram227_run32 0 0 1 7 (-75435036252446) true).map Grid.toRows)
private def box27679_11_gram227_right : Option (Grid 12) := box27679_11_gram227_rightRows.map Grid.ofRows
private theorem box27679_11_gram227_right_eq : splitChild? row27679Orientation.signs box27679_11_gram227_run32 0 0 1 7 (-75435036252446) true = box27679_11_gram227_right := by decide +kernel

private def box27679_11_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram227_left.bind (run row27679Orientation.signs 5 0x10636072769197417041))).map Grid.toRows)
private def box27679_11_gram228_run0 : Option (Grid 12) := box27679_11_gram228_run0Rows.map Grid.ofRows
private theorem box27679_11_gram228_run0_eq : (box27679_11_gram227_left.bind (run row27679Orientation.signs 5 0x10636072769197417041)) = box27679_11_gram228_run0 := by decide +kernel

private theorem box27679_11_gram228_run : box27679_11_gram227_left.bind (run row27679Orientation.signs 5 0x10636072769197417041) = box27679_11_gram228_run0 :=
  box27679_11_gram228_run0_eq

def box27679_11_gram228 : Tree 12 := .close 5 0x10636072769197417041
private theorem box27679_11_gram228_checked : box27679_11_gram228.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram227_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram228_run (by decide +kernel)

private def box27679_11_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram227_right.bind (run row27679Orientation.signs 9 0x706276916091619761a5a673a37163719741))).map Grid.toRows)
private def box27679_11_gram229_run0 : Option (Grid 12) := box27679_11_gram229_run0Rows.map Grid.ofRows
private theorem box27679_11_gram229_run0_eq : (box27679_11_gram227_right.bind (run row27679Orientation.signs 9 0x706276916091619761a5a673a37163719741)) = box27679_11_gram229_run0 := by decide +kernel

private theorem box27679_11_gram229_run : box27679_11_gram227_right.bind (run row27679Orientation.signs 9 0x706276916091619761a5a673a37163719741) = box27679_11_gram229_run0 :=
  box27679_11_gram229_run0_eq

def box27679_11_gram229 : Tree 12 := .close 9 0x706276916091619761a5a673a37163719741
private theorem box27679_11_gram229_checked : box27679_11_gram229.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram227_right = true :=
  Tree.checkToFrom_close_eq box27679_11_gram229_run (by decide +kernel)

def box27679_11_gram227 : Tree 12 := .split 64 0x61a56094a673a37163716431a3b861a5a165a673a871a3716371a3b861a5a165a673a871a3716371a3b861a5a165a673a871a371a3b8a165a673a871a371a3b8a165a673a871a371a3b8a165a673a871a371a165a673a3b8a187a871a187a165a673a3b8a897a397619776329741983132708193984391439043734170414031 1 7 (-75435036252446) box27679_11_gram228 box27679_11_gram229
private theorem box27679_11_gram227_checked : box27679_11_gram227.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram223_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram227_run box27679_11_gram227_left_eq box27679_11_gram227_right_eq box27679_11_gram228_checked box27679_11_gram229_checked

def box27679_11_gram223 : Tree 12 := .split 1 0x7031 3 4 (160864103431216) box27679_11_gram224 box27679_11_gram227
private theorem box27679_11_gram223_checked : box27679_11_gram223.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram222_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram223_run box27679_11_gram223_left_eq box27679_11_gram223_right_eq box27679_11_gram224_checked box27679_11_gram227_checked

private def box27679_11_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram222_right.bind (run row27679Orientation.signs 13 0xa17575a3a3415341a471a187a8b7a397b7815471974173417031))).map Grid.toRows)
private def box27679_11_gram230_run0 : Option (Grid 12) := box27679_11_gram230_run0Rows.map Grid.ofRows
private theorem box27679_11_gram230_run0_eq : (box27679_11_gram222_right.bind (run row27679Orientation.signs 13 0xa17575a3a3415341a471a187a8b7a397b7815471974173417031)) = box27679_11_gram230_run0 := by decide +kernel

private theorem box27679_11_gram230_run : box27679_11_gram222_right.bind (run row27679Orientation.signs 13 0xa17575a3a3415341a471a187a8b7a397b7815471974173417031) = box27679_11_gram230_run0 :=
  box27679_11_gram230_run0_eq

private def box27679_11_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram230_run0 0 0 3 4 (160864103431216) false).map Grid.toRows)
private def box27679_11_gram230_left : Option (Grid 12) := box27679_11_gram230_leftRows.map Grid.ofRows
private theorem box27679_11_gram230_left_eq : splitChild? row27679Orientation.signs box27679_11_gram230_run0 0 0 3 4 (160864103431216) false = box27679_11_gram230_left := by decide +kernel

private def box27679_11_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram230_run0 0 0 3 4 (160864103431216) true).map Grid.toRows)
private def box27679_11_gram230_right : Option (Grid 12) := box27679_11_gram230_rightRows.map Grid.ofRows
private theorem box27679_11_gram230_right_eq : splitChild? row27679Orientation.signs box27679_11_gram230_run0 0 0 3 4 (160864103431216) true = box27679_11_gram230_right := by decide +kernel

private def box27679_11_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram230_left.bind (run row27679Orientation.signs 32 0xa3b884a761a5a365b084b06475a3a67376536072a871a471637153416431b490a490649060b9a3b861a5a365a165b08475a3a67376536072a871a3b884a76197a365a16575a3a6737653a871b671a471647154716371a051a34153415041b490a490619761a5a365a165b08475a3a67375637653a47154716371a051a34153415041b49084a761a5a365a165b08475a3a6737563a4715471a3415341b490a365a165b08475a3a67375635471a3415341a365a16575a3a6737563a4715471a3415341b49084a7a365a165b08475a3a6737563a4715471a3415341a490a187a087a16575a3a673a871a4715471a897a397a097a17575a36173756376329741a34153419831327084309143904380435471734170414031))).map Grid.toRows)
private def box27679_11_gram231_run0 : Option (Grid 12) := box27679_11_gram231_run0Rows.map Grid.ofRows
private theorem box27679_11_gram231_run0_eq : (box27679_11_gram230_left.bind (run row27679Orientation.signs 32 0xa3b884a761a5a365b084b06475a3a67376536072a871a471637153416431b490a490649060b9a3b861a5a365a165b08475a3a67376536072a871a3b884a76197a365a16575a3a6737653a871b671a471647154716371a051a34153415041b490a490619761a5a365a165b08475a3a67375637653a47154716371a051a34153415041b49084a761a5a365a165b08475a3a6737563a4715471a3415341b490a365a165b08475a3a67375635471a3415341a365a16575a3a6737563a4715471a3415341b49084a7a365a165b08475a3a6737563a4715471a3415341a490a187a087a16575a3a673a871a4715471a897a397a097a17575a36173756376329741a34153419831327084309143904380435471734170414031)) = box27679_11_gram231_run0 := by decide +kernel

private def box27679_11_gram231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram231_run0.bind (run row27679Orientation.signs 32 0xa3b884a761a5a365b084b06475a3a67376536072a871a471637153416431b490a490649060b9a3b861a5a365a165b08475a3a67376536072a871a3b884a76197a365a16575a3a6737653a871b671a471647154716371a051a34153415041b490a490619761a5a365a165b08475a3a67375637653a47154716371a051a34153415041b49084a761a5a365a165b08475a3a6737563a4715471a3415341b490a365a165b08475a3a67375635471a3415341a365a16575a3a6737563a4715471a3415341b49084a7a365a165b08475a3a6737563a4715471))).map Grid.toRows)
private def box27679_11_gram231_run32 : Option (Grid 12) := box27679_11_gram231_run32Rows.map Grid.ofRows
private theorem box27679_11_gram231_run32_eq : (box27679_11_gram231_run0.bind (run row27679Orientation.signs 32 0xa3b884a761a5a365b084b06475a3a67376536072a871a471637153416431b490a490649060b9a3b861a5a365a165b08475a3a67376536072a871a3b884a76197a365a16575a3a6737653a871b671a471647154716371a051a34153415041b490a490619761a5a365a165b08475a3a67375637653a47154716371a051a34153415041b49084a761a5a365a165b08475a3a6737563a4715471a3415341b490a365a165b08475a3a67375635471a3415341a365a16575a3a6737563a4715471a3415341b49084a7a365a165b08475a3a6737563a4715471)) = box27679_11_gram231_run32 := by decide +kernel

private def box27679_11_gram231_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram231_run32.bind (run row27679Orientation.signs 32 0xa3b884a761a5a365b084b06475a3a67376536072a871a471637153416431b490a490649060b9a3b861a5a365a165b08475a3a67376536072a871a3b884a76197a365a16575a3a6737653a871b671a471647154716371a051a34153415041b490a490619761a5a365a165b08475a3a67375637653a47154716371a051a34153415041b49084a761a5a365a165b08475a3a6737563a471))).map Grid.toRows)
private def box27679_11_gram231_run64 : Option (Grid 12) := box27679_11_gram231_run64Rows.map Grid.ofRows
private theorem box27679_11_gram231_run64_eq : (box27679_11_gram231_run32.bind (run row27679Orientation.signs 32 0xa3b884a761a5a365b084b06475a3a67376536072a871a471637153416431b490a490649060b9a3b861a5a365a165b08475a3a67376536072a871a3b884a76197a365a16575a3a6737653a871b671a471647154716371a051a34153415041b490a490619761a5a365a165b08475a3a67375637653a47154716371a051a34153415041b49084a761a5a365a165b08475a3a6737563a471)) = box27679_11_gram231_run64 := by decide +kernel

private def box27679_11_gram231_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram231_run64.bind (run row27679Orientation.signs 32 0xa3b884a761a5a365b084b06475a3a67376536072a871a471637153416431b490a490649060b9a3b861a5a365a165b08475a3a67376536072a871a3b884a76197a365a16575a3a6737653a871b671a471647154716371))).map Grid.toRows)
private def box27679_11_gram231_run96 : Option (Grid 12) := box27679_11_gram231_run96Rows.map Grid.ofRows
private theorem box27679_11_gram231_run96_eq : (box27679_11_gram231_run64.bind (run row27679Orientation.signs 32 0xa3b884a761a5a365b084b06475a3a67376536072a871a471637153416431b490a490649060b9a3b861a5a365a165b08475a3a67376536072a871a3b884a76197a365a16575a3a6737653a871b671a471647154716371)) = box27679_11_gram231_run96 := by decide +kernel

private def box27679_11_gram231_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram231_run96.bind (run row27679Orientation.signs 11 0xa3b884a761a5a365b084b06475a3a67376536072a871))).map Grid.toRows)
private def box27679_11_gram231_run128 : Option (Grid 12) := box27679_11_gram231_run128Rows.map Grid.ofRows
private theorem box27679_11_gram231_run128_eq : (box27679_11_gram231_run96.bind (run row27679Orientation.signs 11 0xa3b884a761a5a365b084b06475a3a67376536072a871)) = box27679_11_gram231_run128 := by decide +kernel

private theorem box27679_11_gram231_run : box27679_11_gram230_left.bind (run row27679Orientation.signs 139 0xa3b884a761a5a365b084b06475a3a67376536072a871a471637153416431b490a490649060b9a3b861a5a365a165b08475a3a67376536072a871a3b884a76197a365a16575a3a6737653a871b671a471647154716371a051a34153415041b490a490619761a5a365a165b08475a3a67375637653a47154716371a051a34153415041b49084a761a5a365a165b08475a3a6737563a4715471a3415341b490a365a165b08475a3a67375635471a3415341a365a16575a3a6737563a4715471a3415341b49084a7a365a165b08475a3a6737563a4715471a3415341a490a187a087a16575a3a673a871a4715471a897a397a097a17575a36173756376329741a34153419831327084309143904380435471734170414031) = box27679_11_gram231_run128 :=
  run_from_eq row27679Orientation.signs 32 107 0xa3b884a761a5a365b084b06475a3a67376536072a871a471637153416431b490a490649060b9a3b861a5a365a165b08475a3a67376536072a871a3b884a76197a365a16575a3a6737653a871b671a471647154716371a051a34153415041b490a490619761a5a365a165b08475a3a67375637653a47154716371a051a34153415041b49084a761a5a365a165b08475a3a6737563a4715471a3415341b490a365a165b08475a3a67375635471a3415341a365a16575a3a6737563a4715471a3415341b49084a7a365a165b08475a3a6737563a4715471a3415341a490a187a087a16575a3a673a871a4715471a897a397a097a17575a36173756376329741a34153419831327084309143904380435471734170414031 box27679_11_gram231_run0_eq (run_from_eq row27679Orientation.signs 32 75 0xa3b884a761a5a365b084b06475a3a67376536072a871a471637153416431b490a490649060b9a3b861a5a365a165b08475a3a67376536072a871a3b884a76197a365a16575a3a6737653a871b671a471647154716371a051a34153415041b490a490619761a5a365a165b08475a3a67375637653a47154716371a051a34153415041b49084a761a5a365a165b08475a3a6737563a4715471a3415341b490a365a165b08475a3a67375635471a3415341a365a16575a3a6737563a4715471a3415341b49084a7a365a165b08475a3a6737563a4715471 box27679_11_gram231_run32_eq (run_from_eq row27679Orientation.signs 32 43 0xa3b884a761a5a365b084b06475a3a67376536072a871a471637153416431b490a490649060b9a3b861a5a365a165b08475a3a67376536072a871a3b884a76197a365a16575a3a6737653a871b671a471647154716371a051a34153415041b490a490619761a5a365a165b08475a3a67375637653a47154716371a051a34153415041b49084a761a5a365a165b08475a3a6737563a471 box27679_11_gram231_run64_eq (run_from_eq row27679Orientation.signs 32 11 0xa3b884a761a5a365b084b06475a3a67376536072a871a471637153416431b490a490649060b9a3b861a5a365a165b08475a3a67376536072a871a3b884a76197a365a16575a3a6737653a871b671a471647154716371 box27679_11_gram231_run96_eq (box27679_11_gram231_run128_eq))))

private def box27679_11_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram231_run128 0 0 1 7 (-66355206098383) false).map Grid.toRows)
private def box27679_11_gram231_left : Option (Grid 12) := box27679_11_gram231_leftRows.map Grid.ofRows
private theorem box27679_11_gram231_left_eq : splitChild? row27679Orientation.signs box27679_11_gram231_run128 0 0 1 7 (-66355206098383) false = box27679_11_gram231_left := by decide +kernel

private def box27679_11_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram231_run128 0 0 1 7 (-66355206098383) true).map Grid.toRows)
private def box27679_11_gram231_right : Option (Grid 12) := box27679_11_gram231_rightRows.map Grid.ofRows
private theorem box27679_11_gram231_right_eq : splitChild? row27679Orientation.signs box27679_11_gram231_run128 0 0 1 7 (-66355206098383) true = box27679_11_gram231_right := by decide +kernel

private def box27679_11_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram231_left.bind (run row27679Orientation.signs 7 0x7062769161a5a673763297417341))).map Grid.toRows)
private def box27679_11_gram232_run0 : Option (Grid 12) := box27679_11_gram232_run0Rows.map Grid.ofRows
private theorem box27679_11_gram232_run0_eq : (box27679_11_gram231_left.bind (run row27679Orientation.signs 7 0x7062769161a5a673763297417341)) = box27679_11_gram232_run0 := by decide +kernel

private theorem box27679_11_gram232_run : box27679_11_gram231_left.bind (run row27679Orientation.signs 7 0x7062769161a5a673763297417341) = box27679_11_gram232_run0 :=
  box27679_11_gram232_run0_eq

def box27679_11_gram232 : Tree 12 := .close 7 0x7062769161a5a673763297417341
private theorem box27679_11_gram232_checked : box27679_11_gram232.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram231_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram232_run (by decide +kernel)

private def box27679_11_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram231_right.bind (run row27679Orientation.signs 18 0x76919761762060b9619761a5b084b064a67376536072763263715371974173417041b490))).map Grid.toRows)
private def box27679_11_gram233_run0 : Option (Grid 12) := box27679_11_gram233_run0Rows.map Grid.ofRows
private theorem box27679_11_gram233_run0_eq : (box27679_11_gram231_right.bind (run row27679Orientation.signs 18 0x76919761762060b9619761a5b084b064a67376536072763263715371974173417041b490)) = box27679_11_gram233_run0 := by decide +kernel

private theorem box27679_11_gram233_run : box27679_11_gram231_right.bind (run row27679Orientation.signs 18 0x76919761762060b9619761a5b084b064a67376536072763263715371974173417041b490) = box27679_11_gram233_run0 :=
  box27679_11_gram233_run0_eq

def box27679_11_gram233 : Tree 12 := .close 18 0x76919761762060b9619761a5b084b064a67376536072763263715371974173417041b490
private theorem box27679_11_gram233_checked : box27679_11_gram233.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram231_right = true :=
  Tree.checkToFrom_close_eq box27679_11_gram233_run (by decide +kernel)

def box27679_11_gram231 : Tree 12 := .split 139 0xa3b884a761a5a365b084b06475a3a67376536072a871a471637153416431b490a490649060b9a3b861a5a365a165b08475a3a67376536072a871a3b884a76197a365a16575a3a6737653a871b671a471647154716371a051a34153415041b490a490619761a5a365a165b08475a3a67375637653a47154716371a051a34153415041b49084a761a5a365a165b08475a3a6737563a4715471a3415341b490a365a165b08475a3a67375635471a3415341a365a16575a3a6737563a4715471a3415341b49084a7a365a165b08475a3a6737563a4715471a3415341a490a187a087a16575a3a673a871a4715471a897a397a097a17575a36173756376329741a34153419831327084309143904380435471734170414031 1 7 (-66355206098383) box27679_11_gram232 box27679_11_gram233
private theorem box27679_11_gram231_checked : box27679_11_gram231.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram230_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram231_run box27679_11_gram231_left_eq box27679_11_gram231_right_eq box27679_11_gram232_checked box27679_11_gram233_checked

private def box27679_11_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram230_right.bind (run row27679Orientation.signs 32 0x719661a5a673765375a1a37163715341a3b8a18761a5a165a67361737632a8715471a371a3413270a16575a3a6736173756376329741a341534170313270a17575a3819398439143a4715471a341734170414031))).map Grid.toRows)
private def box27679_11_gram234_run0 : Option (Grid 12) := box27679_11_gram234_run0Rows.map Grid.ofRows
private theorem box27679_11_gram234_run0_eq : (box27679_11_gram230_right.bind (run row27679Orientation.signs 32 0x719661a5a673765375a1a37163715341a3b8a18761a5a165a67361737632a8715471a371a3413270a16575a3a6736173756376329741a341534170313270a17575a3819398439143a4715471a341734170414031)) = box27679_11_gram234_run0 := by decide +kernel

private def box27679_11_gram234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram234_run0.bind (run row27679Orientation.signs 10 0x719661a5a673765375a1a37163715341a3b8a187))).map Grid.toRows)
private def box27679_11_gram234_run32 : Option (Grid 12) := box27679_11_gram234_run32Rows.map Grid.ofRows
private theorem box27679_11_gram234_run32_eq : (box27679_11_gram234_run0.bind (run row27679Orientation.signs 10 0x719661a5a673765375a1a37163715341a3b8a187)) = box27679_11_gram234_run32 := by decide +kernel

private theorem box27679_11_gram234_run : box27679_11_gram230_right.bind (run row27679Orientation.signs 42 0x719661a5a673765375a1a37163715341a3b8a18761a5a165a67361737632a8715471a371a3413270a16575a3a6736173756376329741a341534170313270a17575a3819398439143a4715471a341734170414031) = box27679_11_gram234_run32 :=
  run_from_eq row27679Orientation.signs 32 10 0x719661a5a673765375a1a37163715341a3b8a18761a5a165a67361737632a8715471a371a3413270a16575a3a6736173756376329741a341534170313270a17575a3819398439143a4715471a341734170414031 box27679_11_gram234_run0_eq (box27679_11_gram234_run32_eq)

def box27679_11_gram234 : Tree 12 := .close 42 0x719661a5a673765375a1a37163715341a3b8a18761a5a165a67361737632a8715471a371a3413270a16575a3a6736173756376329741a341534170313270a17575a3819398439143a4715471a341734170414031
private theorem box27679_11_gram234_checked : box27679_11_gram234.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram230_right = true :=
  Tree.checkToFrom_close_eq box27679_11_gram234_run (by decide +kernel)

def box27679_11_gram230 : Tree 12 := .split 13 0xa17575a3a3415341a471a187a8b7a397b7815471974173417031 3 4 (160864103431216) box27679_11_gram231 box27679_11_gram234
private theorem box27679_11_gram230_checked : box27679_11_gram230.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram222_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram230_run box27679_11_gram230_left_eq box27679_11_gram230_right_eq box27679_11_gram231_checked box27679_11_gram234_checked

def box27679_11_gram222 : Tree 12 := .split 4 0xb184819398439143 1 7 (-70895121175414) box27679_11_gram223 box27679_11_gram230
private theorem box27679_11_gram222_checked : box27679_11_gram222.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram206_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram222_run box27679_11_gram222_left_eq box27679_11_gram222_right_eq box27679_11_gram223_checked box27679_11_gram230_checked

def box27679_11_gram206 : Tree 12 := .split 2 0xb7417341 3 4 (156003550849997) box27679_11_gram207 box27679_11_gram222
theorem box27679_11_gram206_checked : box27679_11_gram206.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram174_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram206_run box27679_11_gram206_left_eq box27679_11_gram206_right_eq box27679_11_gram207_checked box27679_11_gram222_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
