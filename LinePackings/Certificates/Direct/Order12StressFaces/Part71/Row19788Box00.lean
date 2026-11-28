module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19788Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19788Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19788 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19788_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19788Pattern row19788Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box19788_0_start : Option (Grid 12) := box19788_0_startRows.map Grid.ofRows
private theorem box19788_0_start_eq : (some (angleStart row19788Pattern row19788Cuts (203787883138514, 204157319045446))) = box19788_0_start := by decide +kernel

private def box19788_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_0_start.bind (run row19788Orientation.signs 26 0x21303210215365712130612032102153605260323210502121303210215370512130321063756175507321537051502121303210))).map Grid.toRows)
private def box19788_0_gram0_run0 : Option (Grid 12) := box19788_0_gram0_run0Rows.map Grid.ofRows
private theorem box19788_0_gram0_run0_eq : (box19788_0_start.bind (run row19788Orientation.signs 26 0x21303210215365712130612032102153605260323210502121303210215370512130321063756175507321537051502121303210)) = box19788_0_gram0_run0 := by decide +kernel

private theorem box19788_0_gram0_run : box19788_0_start.bind (run row19788Orientation.signs 26 0x21303210215365712130612032102153605260323210502121303210215370512130321063756175507321537051502121303210) = box19788_0_gram0_run0 :=
  box19788_0_gram0_run0_eq

private def box19788_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_0_gram0_run0 0 0 3 10 (-104174497601607) false).map Grid.toRows)
private def box19788_0_gram0_left : Option (Grid 12) := box19788_0_gram0_leftRows.map Grid.ofRows
private theorem box19788_0_gram0_left_eq : splitChild? row19788Orientation.signs box19788_0_gram0_run0 0 0 3 10 (-104174497601607) false = box19788_0_gram0_left := by decide +kernel

private def box19788_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_0_gram0_run0 0 0 3 10 (-104174497601607) true).map Grid.toRows)
private def box19788_0_gram0_right : Option (Grid 12) := box19788_0_gram0_rightRows.map Grid.ofRows
private theorem box19788_0_gram0_right_eq : splitChild? row19788Orientation.signs box19788_0_gram0_run0 0 0 3 10 (-104174497601607) true = box19788_0_gram0_right := by decide +kernel

private def box19788_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_0_gram0_left.bind (run row19788Orientation.signs 32 0x536253613210615321535362615265322130321063752153536265322130321063752153536265322130321063752153536265322130321021a563756532a1322130321021a563756532a13221306320321021a56052a132502121303210))).map Grid.toRows)
private def box19788_0_gram1_run0 : Option (Grid 12) := box19788_0_gram1_run0Rows.map Grid.ofRows
private theorem box19788_0_gram1_run0_eq : (box19788_0_gram0_left.bind (run row19788Orientation.signs 32 0x536253613210615321535362615265322130321063752153536265322130321063752153536265322130321063752153536265322130321021a563756532a1322130321021a563756532a13221306320321021a56052a132502121303210)) = box19788_0_gram1_run0 := by decide +kernel

private def box19788_0_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_0_gram1_run0.bind (run row19788Orientation.signs 15 0x536253613210615321535362615265322130321063752153536265322130))).map Grid.toRows)
private def box19788_0_gram1_run32 : Option (Grid 12) := box19788_0_gram1_run32Rows.map Grid.ofRows
private theorem box19788_0_gram1_run32_eq : (box19788_0_gram1_run0.bind (run row19788Orientation.signs 15 0x536253613210615321535362615265322130321063752153536265322130)) = box19788_0_gram1_run32 := by decide +kernel

private theorem box19788_0_gram1_run : box19788_0_gram0_left.bind (run row19788Orientation.signs 47 0x536253613210615321535362615265322130321063752153536265322130321063752153536265322130321063752153536265322130321021a563756532a1322130321021a563756532a13221306320321021a56052a132502121303210) = box19788_0_gram1_run32 :=
  run_from_eq row19788Orientation.signs 32 15 0x536253613210615321535362615265322130321063752153536265322130321063752153536265322130321063752153536265322130321021a563756532a1322130321021a563756532a13221306320321021a56052a132502121303210 box19788_0_gram1_run0_eq (box19788_0_gram1_run32_eq)

def box19788_0_gram1 : Tree 12 := .close 47 0x536253613210615321535362615265322130321063752153536265322130321063752153536265322130321063752153536265322130321021a563756532a1322130321021a563756532a13221306320321021a56052a132502121303210
private theorem box19788_0_gram1_checked : box19788_0_gram1.checkToFrom row19788Orientation.signs (fun _ => false) box19788_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box19788_0_gram1_run (by decide +kernel)

private def box19788_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_0_gram0_right.bind (run row19788Orientation.signs 2 0x60525021))).map Grid.toRows)
private def box19788_0_gram2_run0 : Option (Grid 12) := box19788_0_gram2_run0Rows.map Grid.ofRows
private theorem box19788_0_gram2_run0_eq : (box19788_0_gram0_right.bind (run row19788Orientation.signs 2 0x60525021)) = box19788_0_gram2_run0 := by decide +kernel

private theorem box19788_0_gram2_run : box19788_0_gram0_right.bind (run row19788Orientation.signs 2 0x60525021) = box19788_0_gram2_run0 :=
  box19788_0_gram2_run0_eq

private def box19788_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_0_gram2_run0 0 0 1 10 (128605150880657) false).map Grid.toRows)
private def box19788_0_gram2_left : Option (Grid 12) := box19788_0_gram2_leftRows.map Grid.ofRows
private theorem box19788_0_gram2_left_eq : splitChild? row19788Orientation.signs box19788_0_gram2_run0 0 0 1 10 (128605150880657) false = box19788_0_gram2_left := by decide +kernel

private def box19788_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_0_gram2_run0 0 0 1 10 (128605150880657) true).map Grid.toRows)
private def box19788_0_gram2_right : Option (Grid 12) := box19788_0_gram2_rightRows.map Grid.ofRows
private theorem box19788_0_gram2_right_eq : splitChild? row19788Orientation.signs box19788_0_gram2_run0 0 0 1 10 (128605150880657) true = box19788_0_gram2_right := by decide +kernel

private def box19788_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_0_gram2_left.bind (run row19788Orientation.signs 16 0x10535362502121303210215353622130321021535362653221306320321021a5))).map Grid.toRows)
private def box19788_0_gram3_run0 : Option (Grid 12) := box19788_0_gram3_run0Rows.map Grid.ofRows
private theorem box19788_0_gram3_run0_eq : (box19788_0_gram2_left.bind (run row19788Orientation.signs 16 0x10535362502121303210215353622130321021535362653221306320321021a5)) = box19788_0_gram3_run0 := by decide +kernel

private theorem box19788_0_gram3_run : box19788_0_gram2_left.bind (run row19788Orientation.signs 16 0x10535362502121303210215353622130321021535362653221306320321021a5) = box19788_0_gram3_run0 :=
  box19788_0_gram3_run0_eq

def box19788_0_gram3 : Tree 12 := .close 16 0x10535362502121303210215353622130321021535362653221306320321021a5
private theorem box19788_0_gram3_checked : box19788_0_gram3.checkToFrom row19788Orientation.signs (fun _ => false) box19788_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box19788_0_gram3_run (by decide +kernel)

private theorem box19788_0_gram4_run : box19788_0_gram2_right.bind (run row19788Orientation.signs 0 0x0) = box19788_0_gram2_right :=
  run_from_zero row19788Orientation.signs 0 box19788_0_gram2_right

private def box19788_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_0_gram2_right 0 0 3 10 (-58892187837759) false).map Grid.toRows)
private def box19788_0_gram4_left : Option (Grid 12) := box19788_0_gram4_leftRows.map Grid.ofRows
private theorem box19788_0_gram4_left_eq : splitChild? row19788Orientation.signs box19788_0_gram2_right 0 0 3 10 (-58892187837759) false = box19788_0_gram4_left := by decide +kernel

private def box19788_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_0_gram2_right 0 0 3 10 (-58892187837759) true).map Grid.toRows)
private def box19788_0_gram4_right : Option (Grid 12) := box19788_0_gram4_rightRows.map Grid.ofRows
private theorem box19788_0_gram4_right_eq : splitChild? row19788Orientation.signs box19788_0_gram2_right 0 0 3 10 (-58892187837759) true = box19788_0_gram4_right := by decide +kernel

private def box19788_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_0_gram4_left.bind (run row19788Orientation.signs 2 0x91a4a132))).map Grid.toRows)
private def box19788_0_gram5_run0 : Option (Grid 12) := box19788_0_gram5_run0Rows.map Grid.ofRows
private theorem box19788_0_gram5_run0_eq : (box19788_0_gram4_left.bind (run row19788Orientation.signs 2 0x91a4a132)) = box19788_0_gram5_run0 := by decide +kernel

private theorem box19788_0_gram5_run : box19788_0_gram4_left.bind (run row19788Orientation.signs 2 0x91a4a132) = box19788_0_gram5_run0 :=
  box19788_0_gram5_run0_eq

private def box19788_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_0_gram5_run0 0 0 1 10 (156139814177163) false).map Grid.toRows)
private def box19788_0_gram5_left : Option (Grid 12) := box19788_0_gram5_leftRows.map Grid.ofRows
private theorem box19788_0_gram5_left_eq : splitChild? row19788Orientation.signs box19788_0_gram5_run0 0 0 1 10 (156139814177163) false = box19788_0_gram5_left := by decide +kernel

private def box19788_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_0_gram5_run0 0 0 1 10 (156139814177163) true).map Grid.toRows)
private def box19788_0_gram5_right : Option (Grid 12) := box19788_0_gram5_rightRows.map Grid.ofRows
private theorem box19788_0_gram5_right_eq : splitChild? row19788Orientation.signs box19788_0_gram5_run0 0 0 1 10 (156139814177163) true = box19788_0_gram5_right := by decide +kernel

private def box19788_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_0_gram5_left.bind (run row19788Orientation.signs 10 0x6052502121303210b4a5215354b1b1a554a1a051))).map Grid.toRows)
private def box19788_0_gram6_run0 : Option (Grid 12) := box19788_0_gram6_run0Rows.map Grid.ofRows
private theorem box19788_0_gram6_run0_eq : (box19788_0_gram5_left.bind (run row19788Orientation.signs 10 0x6052502121303210b4a5215354b1b1a554a1a051)) = box19788_0_gram6_run0 := by decide +kernel

private theorem box19788_0_gram6_run : box19788_0_gram5_left.bind (run row19788Orientation.signs 10 0x6052502121303210b4a5215354b1b1a554a1a051) = box19788_0_gram6_run0 :=
  box19788_0_gram6_run0_eq

private def box19788_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_0_gram6_run0 0 0 3 10 (-81533342719683) false).map Grid.toRows)
private def box19788_0_gram6_left : Option (Grid 12) := box19788_0_gram6_leftRows.map Grid.ofRows
private theorem box19788_0_gram6_left_eq : splitChild? row19788Orientation.signs box19788_0_gram6_run0 0 0 3 10 (-81533342719683) false = box19788_0_gram6_left := by decide +kernel

private def box19788_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_0_gram6_run0 0 0 3 10 (-81533342719683) true).map Grid.toRows)
private def box19788_0_gram6_right : Option (Grid 12) := box19788_0_gram6_rightRows.map Grid.ofRows
private theorem box19788_0_gram6_right_eq : splitChild? row19788Orientation.signs box19788_0_gram6_run0 0 0 3 10 (-81533342719683) true = box19788_0_gram6_right := by decide +kernel

private def box19788_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_0_gram6_left.bind (run row19788Orientation.signs 1 0xa031))).map Grid.toRows)
private def box19788_0_gram7_run0 : Option (Grid 12) := box19788_0_gram7_run0Rows.map Grid.ofRows
private theorem box19788_0_gram7_run0_eq : (box19788_0_gram6_left.bind (run row19788Orientation.signs 1 0xa031)) = box19788_0_gram7_run0 := by decide +kernel

private theorem box19788_0_gram7_run : box19788_0_gram6_left.bind (run row19788Orientation.signs 1 0xa031) = box19788_0_gram7_run0 :=
  box19788_0_gram7_run0_eq

def box19788_0_gram7 : Tree 12 := .close 1 0xa031
private theorem box19788_0_gram7_checked : box19788_0_gram7.checkToFrom row19788Orientation.signs (fun _ => false) box19788_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box19788_0_gram7_run (by decide +kernel)

private def box19788_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_0_gram6_right.bind (run row19788Orientation.signs 32 0x61a46152a6326532645163a761a4645161a46152a632653264b163a761a46152a632653264b1b67163a76152a632653263a7a6326375653263756532637565326375b652b0526532b25121306320b7a332a0b3a5a073))).map Grid.toRows)
private def box19788_0_gram8_run0 : Option (Grid 12) := box19788_0_gram8_run0Rows.map Grid.ofRows
private theorem box19788_0_gram8_run0_eq : (box19788_0_gram6_right.bind (run row19788Orientation.signs 32 0x61a46152a6326532645163a761a4645161a46152a632653264b163a761a46152a632653264b1b67163a76152a632653263a7a6326375653263756532637565326375b652b0526532b25121306320b7a332a0b3a5a073)) = box19788_0_gram8_run0 := by decide +kernel

private def box19788_0_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_0_gram8_run0.bind (run row19788Orientation.signs 11 0x61a46152a6326532645163a761a4645161a46152a632))).map Grid.toRows)
private def box19788_0_gram8_run32 : Option (Grid 12) := box19788_0_gram8_run32Rows.map Grid.ofRows
private theorem box19788_0_gram8_run32_eq : (box19788_0_gram8_run0.bind (run row19788Orientation.signs 11 0x61a46152a6326532645163a761a4645161a46152a632)) = box19788_0_gram8_run32 := by decide +kernel

private theorem box19788_0_gram8_run : box19788_0_gram6_right.bind (run row19788Orientation.signs 43 0x61a46152a6326532645163a761a4645161a46152a632653264b163a761a46152a632653264b1b67163a76152a632653263a7a6326375653263756532637565326375b652b0526532b25121306320b7a332a0b3a5a073) = box19788_0_gram8_run32 :=
  run_from_eq row19788Orientation.signs 32 11 0x61a46152a6326532645163a761a4645161a46152a632653264b163a761a46152a632653264b1b67163a76152a632653263a7a6326375653263756532637565326375b652b0526532b25121306320b7a332a0b3a5a073 box19788_0_gram8_run0_eq (box19788_0_gram8_run32_eq)

private def box19788_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_0_gram8_run32 0 0 1 10 (142372482528910) false).map Grid.toRows)
private def box19788_0_gram8_left : Option (Grid 12) := box19788_0_gram8_leftRows.map Grid.ofRows
private theorem box19788_0_gram8_left_eq : splitChild? row19788Orientation.signs box19788_0_gram8_run32 0 0 1 10 (142372482528910) false = box19788_0_gram8_left := by decide +kernel

private def box19788_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_0_gram8_run32 0 0 1 10 (142372482528910) true).map Grid.toRows)
private def box19788_0_gram8_right : Option (Grid 12) := box19788_0_gram8_rightRows.map Grid.ofRows
private theorem box19788_0_gram8_right_eq : splitChild? row19788Orientation.signs box19788_0_gram8_run32 0 0 1 10 (142372482528910) true = box19788_0_gram8_right := by decide +kernel

private def box19788_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_0_gram8_left.bind (run row19788Orientation.signs 32 0x809490a3906292a19031603184b084a0a9402130321093b863a7a6b561a4b0549062b65240b1b4a192a1b0a1b9616451b251b05190416031b621b1a521a561a4a964605264b140b1b6a1b4a154a1b2a150a1a051))).map Grid.toRows)
private def box19788_0_gram9_run0 : Option (Grid 12) := box19788_0_gram9_run0Rows.map Grid.ofRows
private theorem box19788_0_gram9_run0_eq : (box19788_0_gram8_left.bind (run row19788Orientation.signs 32 0x809490a3906292a19031603184b084a0a9402130321093b863a7a6b561a4b0549062b65240b1b4a192a1b0a1b9616451b251b05190416031b621b1a521a561a4a964605264b140b1b6a1b4a154a1b2a150a1a051)) = box19788_0_gram9_run0 := by decide +kernel

private def box19788_0_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_0_gram9_run0.bind (run row19788Orientation.signs 10 0x809490a3906292a19031603184b084a0a9402130))).map Grid.toRows)
private def box19788_0_gram9_run32 : Option (Grid 12) := box19788_0_gram9_run32Rows.map Grid.ofRows
private theorem box19788_0_gram9_run32_eq : (box19788_0_gram9_run0.bind (run row19788Orientation.signs 10 0x809490a3906292a19031603184b084a0a9402130)) = box19788_0_gram9_run32 := by decide +kernel

private theorem box19788_0_gram9_run : box19788_0_gram8_left.bind (run row19788Orientation.signs 42 0x809490a3906292a19031603184b084a0a9402130321093b863a7a6b561a4b0549062b65240b1b4a192a1b0a1b9616451b251b05190416031b621b1a521a561a4a964605264b140b1b6a1b4a154a1b2a150a1a051) = box19788_0_gram9_run32 :=
  run_from_eq row19788Orientation.signs 32 10 0x809490a3906292a19031603184b084a0a9402130321093b863a7a6b561a4b0549062b65240b1b4a192a1b0a1b9616451b251b05190416031b621b1a521a561a4a964605264b140b1b6a1b4a154a1b2a150a1a051 box19788_0_gram9_run0_eq (box19788_0_gram9_run32_eq)

def box19788_0_gram9 : Tree 12 := .close 42 0x809490a3906292a19031603184b084a0a9402130321093b863a7a6b561a4b0549062b65240b1b4a192a1b0a1b9616451b251b05190416031b621b1a521a561a4a964605264b140b1b6a1b4a154a1b2a150a1a051
private theorem box19788_0_gram9_checked : box19788_0_gram9.checkToFrom row19788Orientation.signs (fun _ => false) box19788_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box19788_0_gram9_run (by decide +kernel)

private def box19788_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_0_gram8_right.bind (run row19788Orientation.signs 29 0x809480a3906240b1b4a192a1b0a160519041a8b084b084a0b4a5b1a591a461a4a964b0542153605264b140b1b6a1b4a154a1b0a150a1a051a031))).map Grid.toRows)
private def box19788_0_gram10_run0 : Option (Grid 12) := box19788_0_gram10_run0Rows.map Grid.ofRows
private theorem box19788_0_gram10_run0_eq : (box19788_0_gram8_right.bind (run row19788Orientation.signs 29 0x809480a3906240b1b4a192a1b0a160519041a8b084b084a0b4a5b1a591a461a4a964b0542153605264b140b1b6a1b4a154a1b0a150a1a051a031)) = box19788_0_gram10_run0 := by decide +kernel

private theorem box19788_0_gram10_run : box19788_0_gram8_right.bind (run row19788Orientation.signs 29 0x809480a3906240b1b4a192a1b0a160519041a8b084b084a0b4a5b1a591a461a4a964b0542153605264b140b1b6a1b4a154a1b0a150a1a051a031) = box19788_0_gram10_run0 :=
  box19788_0_gram10_run0_eq

def box19788_0_gram10 : Tree 12 := .close 29 0x809480a3906240b1b4a192a1b0a160519041a8b084b084a0b4a5b1a591a461a4a964b0542153605264b140b1b6a1b4a154a1b0a150a1a051a031
private theorem box19788_0_gram10_checked : box19788_0_gram10.checkToFrom row19788Orientation.signs (fun _ => false) box19788_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box19788_0_gram10_run (by decide +kernel)

def box19788_0_gram8 : Tree 12 := .split 43 0x61a46152a6326532645163a761a4645161a46152a632653264b163a761a46152a632653264b1b67163a76152a632653263a7a6326375653263756532637565326375b652b0526532b25121306320b7a332a0b3a5a073 1 10 (142372482528910) box19788_0_gram9 box19788_0_gram10
private theorem box19788_0_gram8_checked : box19788_0_gram8.checkToFrom row19788Orientation.signs (fun _ => false) box19788_0_gram6_right = true :=
  Tree.checkToFrom_split_eq box19788_0_gram8_run box19788_0_gram8_left_eq box19788_0_gram8_right_eq box19788_0_gram9_checked box19788_0_gram10_checked

def box19788_0_gram6 : Tree 12 := .split 10 0x6052502121303210b4a5215354b1b1a554a1a051 3 10 (-81533342719683) box19788_0_gram7 box19788_0_gram8
private theorem box19788_0_gram6_checked : box19788_0_gram6.checkToFrom row19788Orientation.signs (fun _ => false) box19788_0_gram5_left = true :=
  Tree.checkToFrom_split_eq box19788_0_gram6_run box19788_0_gram6_left_eq box19788_0_gram6_right_eq box19788_0_gram7_checked box19788_0_gram8_checked

private def box19788_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_0_gram5_right.bind (run row19788Orientation.signs 1 0xa031))).map Grid.toRows)
private def box19788_0_gram11_run0 : Option (Grid 12) := box19788_0_gram11_run0Rows.map Grid.ofRows
private theorem box19788_0_gram11_run0_eq : (box19788_0_gram5_right.bind (run row19788Orientation.signs 1 0xa031)) = box19788_0_gram11_run0 := by decide +kernel

private theorem box19788_0_gram11_run : box19788_0_gram5_right.bind (run row19788Orientation.signs 1 0xa031) = box19788_0_gram11_run0 :=
  box19788_0_gram11_run0_eq

def box19788_0_gram11 : Tree 12 := .close 1 0xa031
private theorem box19788_0_gram11_checked : box19788_0_gram11.checkToFrom row19788Orientation.signs (fun _ => false) box19788_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box19788_0_gram11_run (by decide +kernel)

def box19788_0_gram5 : Tree 12 := .split 2 0x91a4a132 1 10 (156139814177163) box19788_0_gram6 box19788_0_gram11
private theorem box19788_0_gram5_checked : box19788_0_gram5.checkToFrom row19788Orientation.signs (fun _ => false) box19788_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box19788_0_gram5_run box19788_0_gram5_left_eq box19788_0_gram5_right_eq box19788_0_gram6_checked box19788_0_gram11_checked

private theorem box19788_0_gram12_run : box19788_0_gram4_right.bind (run row19788Orientation.signs 0 0x0) = box19788_0_gram4_right :=
  run_from_zero row19788Orientation.signs 0 box19788_0_gram4_right

private def box19788_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_0_gram4_right 0 0 1 10 (166381234963051) false).map Grid.toRows)
private def box19788_0_gram12_left : Option (Grid 12) := box19788_0_gram12_leftRows.map Grid.ofRows
private theorem box19788_0_gram12_left_eq : splitChild? row19788Orientation.signs box19788_0_gram4_right 0 0 1 10 (166381234963051) false = box19788_0_gram12_left := by decide +kernel

private def box19788_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_0_gram4_right 0 0 1 10 (166381234963051) true).map Grid.toRows)
private def box19788_0_gram12_right : Option (Grid 12) := box19788_0_gram12_rightRows.map Grid.ofRows
private theorem box19788_0_gram12_right_eq : splitChild? row19788Orientation.signs box19788_0_gram4_right 0 0 1 10 (166381234963051) true = box19788_0_gram12_right := by decide +kernel

private def box19788_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_0_gram12_left.bind (run row19788Orientation.signs 2 0xb1a5a051))).map Grid.toRows)
private def box19788_0_gram13_run0 : Option (Grid 12) := box19788_0_gram13_run0Rows.map Grid.ofRows
private theorem box19788_0_gram13_run0_eq : (box19788_0_gram12_left.bind (run row19788Orientation.signs 2 0xb1a5a051)) = box19788_0_gram13_run0 := by decide +kernel

private theorem box19788_0_gram13_run : box19788_0_gram12_left.bind (run row19788Orientation.signs 2 0xb1a5a051) = box19788_0_gram13_run0 :=
  box19788_0_gram13_run0_eq

private def box19788_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_0_gram13_run0 0 0 3 10 (-36251032955835) false).map Grid.toRows)
private def box19788_0_gram13_left : Option (Grid 12) := box19788_0_gram13_leftRows.map Grid.ofRows
private theorem box19788_0_gram13_left_eq : splitChild? row19788Orientation.signs box19788_0_gram13_run0 0 0 3 10 (-36251032955835) false = box19788_0_gram13_left := by decide +kernel

private def box19788_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_0_gram13_run0 0 0 3 10 (-36251032955835) true).map Grid.toRows)
private def box19788_0_gram13_right : Option (Grid 12) := box19788_0_gram13_rightRows.map Grid.ofRows
private theorem box19788_0_gram13_right_eq : splitChild? row19788Orientation.signs box19788_0_gram13_run0 0 0 3 10 (-36251032955835) true = box19788_0_gram13_right := by decide +kernel

private def box19788_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_0_gram13_left.bind (run row19788Orientation.signs 32 0xb6a7637561a46152a632653264b1b6a763756152a63265326375653263756532637565326375b652b0526532b251502132a021306320b2a5a8b3b7a3a25332a093b8b3a5a073a253))).map Grid.toRows)
private def box19788_0_gram14_run0 : Option (Grid 12) := box19788_0_gram14_run0Rows.map Grid.ofRows
private theorem box19788_0_gram14_run0_eq : (box19788_0_gram13_left.bind (run row19788Orientation.signs 32 0xb6a7637561a46152a632653264b1b6a763756152a63265326375653263756532637565326375b652b0526532b251502132a021306320b2a5a8b3b7a3a25332a093b8b3a5a073a253)) = box19788_0_gram14_run0 := by decide +kernel

private def box19788_0_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_0_gram14_run0.bind (run row19788Orientation.signs 4 0xb6a7637561a46152))).map Grid.toRows)
private def box19788_0_gram14_run32 : Option (Grid 12) := box19788_0_gram14_run32Rows.map Grid.ofRows
private theorem box19788_0_gram14_run32_eq : (box19788_0_gram14_run0.bind (run row19788Orientation.signs 4 0xb6a7637561a46152)) = box19788_0_gram14_run32 := by decide +kernel

private theorem box19788_0_gram14_run : box19788_0_gram13_left.bind (run row19788Orientation.signs 36 0xb6a7637561a46152a632653264b1b6a763756152a63265326375653263756532637565326375b652b0526532b251502132a021306320b2a5a8b3b7a3a25332a093b8b3a5a073a253) = box19788_0_gram14_run32 :=
  run_from_eq row19788Orientation.signs 32 4 0xb6a7637561a46152a632653264b1b6a763756152a63265326375653263756532637565326375b652b0526532b251502132a021306320b2a5a8b3b7a3a25332a093b8b3a5a073a253 box19788_0_gram14_run0_eq (box19788_0_gram14_run32_eq)

private def box19788_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_0_gram14_run32 0 0 1 10 (147493192921854) false).map Grid.toRows)
private def box19788_0_gram14_left : Option (Grid 12) := box19788_0_gram14_leftRows.map Grid.ofRows
private theorem box19788_0_gram14_left_eq : splitChild? row19788Orientation.signs box19788_0_gram14_run32 0 0 1 10 (147493192921854) false = box19788_0_gram14_left := by decide +kernel

private def box19788_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_0_gram14_run32 0 0 1 10 (147493192921854) true).map Grid.toRows)
private def box19788_0_gram14_right : Option (Grid 12) := box19788_0_gram14_rightRows.map Grid.ofRows
private theorem box19788_0_gram14_right_eq : splitChild? row19788Orientation.signs box19788_0_gram14_run32 0 0 1 10 (147493192921854) true = box19788_0_gram14_right := by decide +kernel

private def box19788_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_0_gram14_left.bind (run row19788Orientation.signs 32 0x809490a380a3936290626052927197617261605140515021a8b084b02130321093b8b4a521a5637591a461a4b964a964976480a3a253725353626152b052a632653274b164b154b140b1b4a17451b251b0515021a8b032a021303210b6a7b1a521a5637561a46152b052a632653264b1b4a154a1b2a1a051))).map Grid.toRows)
private def box19788_0_gram15_run0 : Option (Grid 12) := box19788_0_gram15_run0Rows.map Grid.ofRows
private theorem box19788_0_gram15_run0_eq : (box19788_0_gram14_left.bind (run row19788Orientation.signs 32 0x809490a380a3936290626052927197617261605140515021a8b084b02130321093b8b4a521a5637591a461a4b964a964976480a3a253725353626152b052a632653274b164b154b140b1b4a17451b251b0515021a8b032a021303210b6a7b1a521a5637561a46152b052a632653264b1b4a154a1b2a1a051)) = box19788_0_gram15_run0 := by decide +kernel

private def box19788_0_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_0_gram15_run0.bind (run row19788Orientation.signs 28 0x809490a380a3936290626052927197617261605140515021a8b084b02130321093b8b4a521a5637591a461a4b964a964976480a3a2537253))).map Grid.toRows)
private def box19788_0_gram15_run32 : Option (Grid 12) := box19788_0_gram15_run32Rows.map Grid.ofRows
private theorem box19788_0_gram15_run32_eq : (box19788_0_gram15_run0.bind (run row19788Orientation.signs 28 0x809490a380a3936290626052927197617261605140515021a8b084b02130321093b8b4a521a5637591a461a4b964a964976480a3a2537253)) = box19788_0_gram15_run32 := by decide +kernel

private theorem box19788_0_gram15_run : box19788_0_gram14_left.bind (run row19788Orientation.signs 60 0x809490a380a3936290626052927197617261605140515021a8b084b02130321093b8b4a521a5637591a461a4b964a964976480a3a253725353626152b052a632653274b164b154b140b1b4a17451b251b0515021a8b032a021303210b6a7b1a521a5637561a46152b052a632653264b1b4a154a1b2a1a051) = box19788_0_gram15_run32 :=
  run_from_eq row19788Orientation.signs 32 28 0x809490a380a3936290626052927197617261605140515021a8b084b02130321093b8b4a521a5637591a461a4b964a964976480a3a253725353626152b052a632653274b164b154b140b1b4a17451b251b0515021a8b032a021303210b6a7b1a521a5637561a46152b052a632653264b1b4a154a1b2a1a051 box19788_0_gram15_run0_eq (box19788_0_gram15_run32_eq)

def box19788_0_gram15 : Tree 12 := .close 60 0x809490a380a3936290626052927197617261605140515021a8b084b02130321093b8b4a521a5637591a461a4b964a964976480a3a253725353626152b052a632653274b164b154b140b1b4a17451b251b0515021a8b032a021303210b6a7b1a521a5637561a46152b052a632653264b1b4a154a1b2a1a051
private theorem box19788_0_gram15_checked : box19788_0_gram15.checkToFrom row19788Orientation.signs (fun _ => false) box19788_0_gram14_left = true :=
  Tree.checkToFrom_close_eq box19788_0_gram15_run (by decide +kernel)

private def box19788_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_0_gram14_right.bind (run row19788Orientation.signs 32 0xa09490a3a093936290626052a93240b192719761b05160515031502132a0a940213093b8b3a8b4a5b3a5637561b4976472a3a2537253215353629062b6526152653274b164b154b140b192a1b9617451b251534190316031a8b032a0b6a7b4a5b1a5637591a461a4a964b0546152a632653264b1b4a154a143a1a051a031))).map Grid.toRows)
private def box19788_0_gram16_run0 : Option (Grid 12) := box19788_0_gram16_run0Rows.map Grid.ofRows
private theorem box19788_0_gram16_run0_eq : (box19788_0_gram14_right.bind (run row19788Orientation.signs 32 0xa09490a3a093936290626052a93240b192719761b05160515031502132a0a940213093b8b3a8b4a5b3a5637561b4976472a3a2537253215353629062b6526152653274b164b154b140b192a1b9617451b251534190316031a8b032a0b6a7b4a5b1a5637591a461a4a964b0546152a632653264b1b4a154a143a1a051a031)) = box19788_0_gram16_run0 := by decide +kernel

private def box19788_0_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_0_gram16_run0.bind (run row19788Orientation.signs 31 0xa09490a3a093936290626052a93240b192719761b05160515031502132a0a940213093b8b3a8b4a5b3a5637561b4976472a3a2537253215353629062b652))).map Grid.toRows)
private def box19788_0_gram16_run32 : Option (Grid 12) := box19788_0_gram16_run32Rows.map Grid.ofRows
private theorem box19788_0_gram16_run32_eq : (box19788_0_gram16_run0.bind (run row19788Orientation.signs 31 0xa09490a3a093936290626052a93240b192719761b05160515031502132a0a940213093b8b3a8b4a5b3a5637561b4976472a3a2537253215353629062b652)) = box19788_0_gram16_run32 := by decide +kernel

private theorem box19788_0_gram16_run : box19788_0_gram14_right.bind (run row19788Orientation.signs 63 0xa09490a3a093936290626052a93240b192719761b05160515031502132a0a940213093b8b3a8b4a5b3a5637561b4976472a3a2537253215353629062b6526152653274b164b154b140b192a1b9617451b251534190316031a8b032a0b6a7b4a5b1a5637591a461a4a964b0546152a632653264b1b4a154a143a1a051a031) = box19788_0_gram16_run32 :=
  run_from_eq row19788Orientation.signs 32 31 0xa09490a3a093936290626052a93240b192719761b05160515031502132a0a940213093b8b3a8b4a5b3a5637561b4976472a3a2537253215353629062b6526152653274b164b154b140b192a1b9617451b251534190316031a8b032a0b6a7b4a5b1a5637591a461a4a964b0546152a632653264b1b4a154a143a1a051a031 box19788_0_gram16_run0_eq (box19788_0_gram16_run32_eq)

def box19788_0_gram16 : Tree 12 := .close 63 0xa09490a3a093936290626052a93240b192719761b05160515031502132a0a940213093b8b3a8b4a5b3a5637561b4976472a3a2537253215353629062b6526152653274b164b154b140b192a1b9617451b251534190316031a8b032a0b6a7b4a5b1a5637591a461a4a964b0546152a632653264b1b4a154a143a1a051a031
private theorem box19788_0_gram16_checked : box19788_0_gram16.checkToFrom row19788Orientation.signs (fun _ => false) box19788_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box19788_0_gram16_run (by decide +kernel)

def box19788_0_gram14 : Tree 12 := .split 36 0xb6a7637561a46152a632653264b1b6a763756152a63265326375653263756532637565326375b652b0526532b251502132a021306320b2a5a8b3b7a3a25332a093b8b3a5a073a253 1 10 (147493192921854) box19788_0_gram15 box19788_0_gram16
private theorem box19788_0_gram14_checked : box19788_0_gram14.checkToFrom row19788Orientation.signs (fun _ => false) box19788_0_gram13_left = true :=
  Tree.checkToFrom_split_eq box19788_0_gram14_run box19788_0_gram14_left_eq box19788_0_gram14_right_eq box19788_0_gram15_checked box19788_0_gram16_checked

private def box19788_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_0_gram13_right.bind (run row19788Orientation.signs 32 0x632063103210617575a37153215353626052653260b1b67132a0213063206120321021a5637561b475a3a253b652b0526052653264b1b671b251b051a0515031632053a7b7a56175b7a375a3))).map Grid.toRows)
private def box19788_0_gram17_run0 : Option (Grid 12) := box19788_0_gram17_run0Rows.map Grid.ofRows
private theorem box19788_0_gram17_run0_eq : (box19788_0_gram13_right.bind (run row19788Orientation.signs 32 0x632063103210617575a37153215353626052653260b1b67132a0213063206120321021a5637561b475a3a253b652b0526052653264b1b671b251b051a0515031632053a7b7a56175b7a375a3)) = box19788_0_gram17_run0 := by decide +kernel

private def box19788_0_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_0_gram17_run0.bind (run row19788Orientation.signs 6 0x632063103210617575a37153))).map Grid.toRows)
private def box19788_0_gram17_run32 : Option (Grid 12) := box19788_0_gram17_run32Rows.map Grid.ofRows
private theorem box19788_0_gram17_run32_eq : (box19788_0_gram17_run0.bind (run row19788Orientation.signs 6 0x632063103210617575a37153)) = box19788_0_gram17_run32 := by decide +kernel

private theorem box19788_0_gram17_run : box19788_0_gram13_right.bind (run row19788Orientation.signs 38 0x632063103210617575a37153215353626052653260b1b67132a0213063206120321021a5637561b475a3a253b652b0526052653264b1b671b251b051a0515031632053a7b7a56175b7a375a3) = box19788_0_gram17_run32 :=
  run_from_eq row19788Orientation.signs 32 6 0x632063103210617575a37153215353626052653260b1b67132a0213063206120321021a5637561b475a3a253b652b0526052653264b1b671b251b051a0515031632053a7b7a56175b7a375a3 box19788_0_gram17_run0_eq (box19788_0_gram17_run32_eq)

def box19788_0_gram17 : Tree 12 := .close 38 0x632063103210617575a37153215353626052653260b1b67132a0213063206120321021a5637561b475a3a253b652b0526052653264b1b671b251b051a0515031632053a7b7a56175b7a375a3
private theorem box19788_0_gram17_checked : box19788_0_gram17.checkToFrom row19788Orientation.signs (fun _ => false) box19788_0_gram13_right = true :=
  Tree.checkToFrom_close_eq box19788_0_gram17_run (by decide +kernel)

def box19788_0_gram13 : Tree 12 := .split 2 0xb1a5a051 3 10 (-36251032955835) box19788_0_gram14 box19788_0_gram17
private theorem box19788_0_gram13_checked : box19788_0_gram13.checkToFrom row19788Orientation.signs (fun _ => false) box19788_0_gram12_left = true :=
  Tree.checkToFrom_split_eq box19788_0_gram13_run box19788_0_gram13_left_eq box19788_0_gram13_right_eq box19788_0_gram14_checked box19788_0_gram17_checked

private theorem box19788_0_gram18_run : box19788_0_gram12_right.bind (run row19788Orientation.signs 0 0x0) = box19788_0_gram12_right :=
  run_from_zero row19788Orientation.signs 0 box19788_0_gram12_right

private def box19788_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_0_gram12_right 0 0 3 10 (-36251032955835) false).map Grid.toRows)
private def box19788_0_gram18_left : Option (Grid 12) := box19788_0_gram18_leftRows.map Grid.ofRows
private theorem box19788_0_gram18_left_eq : splitChild? row19788Orientation.signs box19788_0_gram12_right 0 0 3 10 (-36251032955835) false = box19788_0_gram18_left := by decide +kernel

private def box19788_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_0_gram12_right 0 0 3 10 (-36251032955835) true).map Grid.toRows)
private def box19788_0_gram18_right : Option (Grid 12) := box19788_0_gram18_rightRows.map Grid.ofRows
private theorem box19788_0_gram18_right_eq : splitChild? row19788Orientation.signs box19788_0_gram12_right 0 0 3 10 (-36251032955835) true = box19788_0_gram18_right := by decide +kernel

private def box19788_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_0_gram18_left.bind (run row19788Orientation.signs 1 0xa031))).map Grid.toRows)
private def box19788_0_gram19_run0 : Option (Grid 12) := box19788_0_gram19_run0Rows.map Grid.ofRows
private theorem box19788_0_gram19_run0_eq : (box19788_0_gram18_left.bind (run row19788Orientation.signs 1 0xa031)) = box19788_0_gram19_run0 := by decide +kernel

private theorem box19788_0_gram19_run : box19788_0_gram18_left.bind (run row19788Orientation.signs 1 0xa031) = box19788_0_gram19_run0 :=
  box19788_0_gram19_run0_eq

def box19788_0_gram19 : Tree 12 := .close 1 0xa031
private theorem box19788_0_gram19_checked : box19788_0_gram19.checkToFrom row19788Orientation.signs (fun _ => false) box19788_0_gram18_left = true :=
  Tree.checkToFrom_close_eq box19788_0_gram19_run (by decide +kernel)

private def box19788_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_0_gram18_right.bind (run row19788Orientation.signs 20 0x10a7715353623210637575a321535362653232a0213063203210637575a3a2532153a051503153a7))).map Grid.toRows)
private def box19788_0_gram20_run0 : Option (Grid 12) := box19788_0_gram20_run0Rows.map Grid.ofRows
private theorem box19788_0_gram20_run0_eq : (box19788_0_gram18_right.bind (run row19788Orientation.signs 20 0x10a7715353623210637575a321535362653232a0213063203210637575a3a2532153a051503153a7)) = box19788_0_gram20_run0 := by decide +kernel

private theorem box19788_0_gram20_run : box19788_0_gram18_right.bind (run row19788Orientation.signs 20 0x10a7715353623210637575a321535362653232a0213063203210637575a3a2532153a051503153a7) = box19788_0_gram20_run0 :=
  box19788_0_gram20_run0_eq

def box19788_0_gram20 : Tree 12 := .close 20 0x10a7715353623210637575a321535362653232a0213063203210637575a3a2532153a051503153a7
private theorem box19788_0_gram20_checked : box19788_0_gram20.checkToFrom row19788Orientation.signs (fun _ => false) box19788_0_gram18_right = true :=
  Tree.checkToFrom_close_eq box19788_0_gram20_run (by decide +kernel)

def box19788_0_gram18 : Tree 12 := .split 0 0x0 3 10 (-36251032955835) box19788_0_gram19 box19788_0_gram20
private theorem box19788_0_gram18_checked : box19788_0_gram18.checkToFrom row19788Orientation.signs (fun _ => false) box19788_0_gram12_right = true :=
  Tree.checkToFrom_split_eq box19788_0_gram18_run box19788_0_gram18_left_eq box19788_0_gram18_right_eq box19788_0_gram19_checked box19788_0_gram20_checked

def box19788_0_gram12 : Tree 12 := .split 0 0x0 1 10 (166381234963051) box19788_0_gram13 box19788_0_gram18
private theorem box19788_0_gram12_checked : box19788_0_gram12.checkToFrom row19788Orientation.signs (fun _ => false) box19788_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box19788_0_gram12_run box19788_0_gram12_left_eq box19788_0_gram12_right_eq box19788_0_gram13_checked box19788_0_gram18_checked

def box19788_0_gram4 : Tree 12 := .split 0 0x0 3 10 (-58892187837759) box19788_0_gram5 box19788_0_gram12
private theorem box19788_0_gram4_checked : box19788_0_gram4.checkToFrom row19788Orientation.signs (fun _ => false) box19788_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box19788_0_gram4_run box19788_0_gram4_left_eq box19788_0_gram4_right_eq box19788_0_gram5_checked box19788_0_gram12_checked

def box19788_0_gram2 : Tree 12 := .split 2 0x60525021 1 10 (128605150880657) box19788_0_gram3 box19788_0_gram4
private theorem box19788_0_gram2_checked : box19788_0_gram2.checkToFrom row19788Orientation.signs (fun _ => false) box19788_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box19788_0_gram2_run box19788_0_gram2_left_eq box19788_0_gram2_right_eq box19788_0_gram3_checked box19788_0_gram4_checked

def box19788_0_gram0 : Tree 12 := .split 26 0x21303210215365712130612032102153605260323210502121303210215370512130321063756175507321537051502121303210 3 10 (-104174497601607) box19788_0_gram1 box19788_0_gram2
private theorem box19788_0_gram0_checked : box19788_0_gram0.checkToFrom row19788Orientation.signs (fun _ => false) box19788_0_start = true :=
  Tree.checkToFrom_split_eq box19788_0_gram0_run box19788_0_gram0_left_eq box19788_0_gram0_right_eq box19788_0_gram1_checked box19788_0_gram2_checked

def box19788_0 : CoherenceTree 12 := .box box19788_0_gram0

theorem box19788_0_checked : box19788_0.withAngles row19788Pattern row19788Orientation.signs row19788Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19788Pattern) (s := row19788Orientation.signs) (cuts := row19788Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box19788_0_gram0)
    box19788_0_start_eq box19788_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
