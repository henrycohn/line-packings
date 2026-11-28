module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8434 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8434_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8434Pattern row8434Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box8434_4_start : Option (Grid 12) := box8434_4_startRows.map Grid.ofRows
private theorem box8434_4_start_eq : (some (angleStart row8434Pattern row8434Cuts (205265626766245, 205635062673177))) = box8434_4_start := by decide +kernel

private def box8434_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_4_start.bind (run row8434Orientation.signs 18 0x3210ba74714343712130321075b954b976a864a887a6ba95b49598748174807421303210))).map Grid.toRows)
private def box8434_4_gram0_run0 : Option (Grid 12) := box8434_4_gram0_run0Rows.map Grid.ofRows
private theorem box8434_4_gram0_run0_eq : (box8434_4_start.bind (run row8434Orientation.signs 18 0x3210ba74714343712130321075b954b976a864a887a6ba95b49598748174807421303210)) = box8434_4_gram0_run0 := by decide +kernel

private theorem box8434_4_gram0_run : box8434_4_start.bind (run row8434Orientation.signs 18 0x3210ba74714343712130321075b954b976a864a887a6ba95b49598748174807421303210) = box8434_4_gram0_run0 :=
  box8434_4_gram0_run0_eq

private def box8434_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_4_gram0_run0 0 0 1 8 (127604840093818) false).map Grid.toRows)
private def box8434_4_gram0_left : Option (Grid 12) := box8434_4_gram0_leftRows.map Grid.ofRows
private theorem box8434_4_gram0_left_eq : splitChild? row8434Orientation.signs box8434_4_gram0_run0 0 0 1 8 (127604840093818) false = box8434_4_gram0_left := by decide +kernel

private def box8434_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_4_gram0_run0 0 0 1 8 (127604840093818) true).map Grid.toRows)
private def box8434_4_gram0_right : Option (Grid 12) := box8434_4_gram0_rightRows.map Grid.ofRows
private theorem box8434_4_gram0_right_eq : splitChild? row8434Orientation.signs box8434_4_gram0_run0 0 0 1 8 (127604840093818) true = box8434_4_gram0_right := by decide +kernel

private def box8434_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_4_gram0_left.bind (run row8434Orientation.signs 3 0x4031a1846184))).map Grid.toRows)
private def box8434_4_gram1_run0 : Option (Grid 12) := box8434_4_gram1_run0Rows.map Grid.ofRows
private theorem box8434_4_gram1_run0_eq : (box8434_4_gram0_left.bind (run row8434Orientation.signs 3 0x4031a1846184)) = box8434_4_gram1_run0 := by decide +kernel

private theorem box8434_4_gram1_run : box8434_4_gram0_left.bind (run row8434Orientation.signs 3 0x4031a1846184) = box8434_4_gram1_run0 :=
  box8434_4_gram1_run0_eq

private def box8434_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_4_gram1_run0 0 0 1 7 (66836085599150) false).map Grid.toRows)
private def box8434_4_gram1_left : Option (Grid 12) := box8434_4_gram1_leftRows.map Grid.ofRows
private theorem box8434_4_gram1_left_eq : splitChild? row8434Orientation.signs box8434_4_gram1_run0 0 0 1 7 (66836085599150) false = box8434_4_gram1_left := by decide +kernel

private def box8434_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_4_gram1_run0 0 0 1 7 (66836085599150) true).map Grid.toRows)
private def box8434_4_gram1_right : Option (Grid 12) := box8434_4_gram1_rightRows.map Grid.ofRows
private theorem box8434_4_gram1_right_eq : splitChild? row8434Orientation.signs box8434_4_gram1_run0 0 0 1 7 (66836085599150) true = box8434_4_gram1_right := by decide +kernel

private def box8434_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_4_gram1_left.bind (run row8434Orientation.signs 11 0xa0744071a0419041804191a4a1747043437140717031))).map Grid.toRows)
private def box8434_4_gram2_run0 : Option (Grid 12) := box8434_4_gram2_run0Rows.map Grid.ofRows
private theorem box8434_4_gram2_run0_eq : (box8434_4_gram1_left.bind (run row8434Orientation.signs 11 0xa0744071a0419041804191a4a1747043437140717031)) = box8434_4_gram2_run0 := by decide +kernel

private theorem box8434_4_gram2_run : box8434_4_gram1_left.bind (run row8434Orientation.signs 11 0xa0744071a0419041804191a4a1747043437140717031) = box8434_4_gram2_run0 :=
  box8434_4_gram2_run0_eq

private def box8434_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_4_gram2_run0 0 0 1 8 (88589728804138) false).map Grid.toRows)
private def box8434_4_gram2_left : Option (Grid 12) := box8434_4_gram2_leftRows.map Grid.ofRows
private theorem box8434_4_gram2_left_eq : splitChild? row8434Orientation.signs box8434_4_gram2_run0 0 0 1 8 (88589728804138) false = box8434_4_gram2_left := by decide +kernel

private def box8434_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_4_gram2_run0 0 0 1 8 (88589728804138) true).map Grid.toRows)
private def box8434_4_gram2_right : Option (Grid 12) := box8434_4_gram2_rightRows.map Grid.ofRows
private theorem box8434_4_gram2_right_eq : splitChild? row8434Orientation.signs box8434_4_gram2_run0 0 0 1 8 (88589728804138) true = box8434_4_gram2_right := by decide +kernel

private def box8434_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_4_gram2_left.bind (run row8434Orientation.signs 12 0x60a8769460747691649176a864a861a8a894807198418741))).map Grid.toRows)
private def box8434_4_gram3_run0 : Option (Grid 12) := box8434_4_gram3_run0Rows.map Grid.ofRows
private theorem box8434_4_gram3_run0_eq : (box8434_4_gram2_left.bind (run row8434Orientation.signs 12 0x60a8769460747691649176a864a861a8a894807198418741)) = box8434_4_gram3_run0 := by decide +kernel

private theorem box8434_4_gram3_run : box8434_4_gram2_left.bind (run row8434Orientation.signs 12 0x60a8769460747691649176a864a861a8a894807198418741) = box8434_4_gram3_run0 :=
  box8434_4_gram3_run0_eq

private def box8434_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_4_gram3_run0 0 0 1 7 (42370512763530) false).map Grid.toRows)
private def box8434_4_gram3_left : Option (Grid 12) := box8434_4_gram3_leftRows.map Grid.ofRows
private theorem box8434_4_gram3_left_eq : splitChild? row8434Orientation.signs box8434_4_gram3_run0 0 0 1 7 (42370512763530) false = box8434_4_gram3_left := by decide +kernel

private def box8434_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_4_gram3_run0 0 0 1 7 (42370512763530) true).map Grid.toRows)
private def box8434_4_gram3_right : Option (Grid 12) := box8434_4_gram3_rightRows.map Grid.ofRows
private theorem box8434_4_gram3_right_eq : splitChild? row8434Orientation.signs box8434_4_gram3_run0 0 0 1 7 (42370512763530) true = box8434_4_gram3_right := by decide +kernel

private def box8434_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_4_gram3_left.bind (run row8434Orientation.signs 14 0x908690a4a08160a88096a08698749074907180716071407187417031))).map Grid.toRows)
private def box8434_4_gram4_run0 : Option (Grid 12) := box8434_4_gram4_run0Rows.map Grid.ofRows
private theorem box8434_4_gram4_run0_eq : (box8434_4_gram3_left.bind (run row8434Orientation.signs 14 0x908690a4a08160a88096a08698749074907180716071407187417031)) = box8434_4_gram4_run0 := by decide +kernel

private theorem box8434_4_gram4_run : box8434_4_gram3_left.bind (run row8434Orientation.signs 14 0x908690a4a08160a88096a08698749074907180716071407187417031) = box8434_4_gram4_run0 :=
  box8434_4_gram4_run0_eq

def box8434_4_gram4 : Tree 12 := .close 14 0x908690a4a08160a88096a08698749074907180716071407187417031
private theorem box8434_4_gram4_checked : box8434_4_gram4.checkToFrom row8434Orientation.signs (fun _ => false) box8434_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box8434_4_gram4_run (by decide +kernel)

private def box8434_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_4_gram3_right.bind (run row8434Orientation.signs 6 0x908690748071607140717031))).map Grid.toRows)
private def box8434_4_gram5_run0 : Option (Grid 12) := box8434_4_gram5_run0Rows.map Grid.ofRows
private theorem box8434_4_gram5_run0_eq : (box8434_4_gram3_right.bind (run row8434Orientation.signs 6 0x908690748071607140717031)) = box8434_4_gram5_run0 := by decide +kernel

private theorem box8434_4_gram5_run : box8434_4_gram3_right.bind (run row8434Orientation.signs 6 0x908690748071607140717031) = box8434_4_gram5_run0 :=
  box8434_4_gram5_run0_eq

def box8434_4_gram5 : Tree 12 := .close 6 0x908690748071607140717031
private theorem box8434_4_gram5_checked : box8434_4_gram5.checkToFrom row8434Orientation.signs (fun _ => false) box8434_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box8434_4_gram5_run (by decide +kernel)

def box8434_4_gram3 : Tree 12 := .split 12 0x60a8769460747691649176a864a861a8a894807198418741 1 7 (42370512763530) box8434_4_gram4 box8434_4_gram5
private theorem box8434_4_gram3_checked : box8434_4_gram3.checkToFrom row8434Orientation.signs (fun _ => false) box8434_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box8434_4_gram3_run box8434_4_gram3_left_eq box8434_4_gram3_right_eq box8434_4_gram4_checked box8434_4_gram5_checked

private def box8434_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_4_gram2_right.bind (run row8434Orientation.signs 2 0x61a89841))).map Grid.toRows)
private def box8434_4_gram6_run0 : Option (Grid 12) := box8434_4_gram6_run0Rows.map Grid.ofRows
private theorem box8434_4_gram6_run0_eq : (box8434_4_gram2_right.bind (run row8434Orientation.signs 2 0x61a89841)) = box8434_4_gram6_run0 := by decide +kernel

private theorem box8434_4_gram6_run : box8434_4_gram2_right.bind (run row8434Orientation.signs 2 0x61a89841) = box8434_4_gram6_run0 :=
  box8434_4_gram6_run0_eq

private def box8434_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_4_gram6_run0 0 0 1 7 (42370512763530) false).map Grid.toRows)
private def box8434_4_gram6_left : Option (Grid 12) := box8434_4_gram6_leftRows.map Grid.ofRows
private theorem box8434_4_gram6_left_eq : splitChild? row8434Orientation.signs box8434_4_gram6_run0 0 0 1 7 (42370512763530) false = box8434_4_gram6_left := by decide +kernel

private def box8434_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_4_gram6_run0 0 0 1 7 (42370512763530) true).map Grid.toRows)
private def box8434_4_gram6_right : Option (Grid 12) := box8434_4_gram6_rightRows.map Grid.ofRows
private theorem box8434_4_gram6_right_eq : splitChild? row8434Orientation.signs box8434_4_gram6_run0 0 0 1 7 (42370512763530) true = box8434_4_gram6_right := by decide +kernel

private def box8434_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_4_gram6_left.bind (run row8434Orientation.signs 31 0x60526591607151a06170a0745074705450627691659154a051a06170754050627691659160716170a07476916071407161a891a451a4a174704376914371))).map Grid.toRows)
private def box8434_4_gram7_run0 : Option (Grid 12) := box8434_4_gram7_run0Rows.map Grid.ofRows
private theorem box8434_4_gram7_run0_eq : (box8434_4_gram6_left.bind (run row8434Orientation.signs 31 0x60526591607151a06170a0745074705450627691659154a051a06170754050627691659160716170a07476916071407161a891a451a4a174704376914371)) = box8434_4_gram7_run0 := by decide +kernel

private theorem box8434_4_gram7_run : box8434_4_gram6_left.bind (run row8434Orientation.signs 31 0x60526591607151a06170a0745074705450627691659154a051a06170754050627691659160716170a07476916071407161a891a451a4a174704376914371) = box8434_4_gram7_run0 :=
  box8434_4_gram7_run0_eq

def box8434_4_gram7 : Tree 12 := .close 31 0x60526591607151a06170a0745074705450627691659154a051a06170754050627691659160716170a07476916071407161a891a451a4a174704376914371
private theorem box8434_4_gram7_checked : box8434_4_gram7.checkToFrom row8434Orientation.signs (fun _ => false) box8434_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box8434_4_gram7_run (by decide +kernel)

private def box8434_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_4_gram6_right.bind (run row8434Orientation.signs 20 0x9086605250a165919841617061a860a8809691a451a4a174a0749074769180716071407187417031))).map Grid.toRows)
private def box8434_4_gram8_run0 : Option (Grid 12) := box8434_4_gram8_run0Rows.map Grid.ofRows
private theorem box8434_4_gram8_run0_eq : (box8434_4_gram6_right.bind (run row8434Orientation.signs 20 0x9086605250a165919841617061a860a8809691a451a4a174a0749074769180716071407187417031)) = box8434_4_gram8_run0 := by decide +kernel

private theorem box8434_4_gram8_run : box8434_4_gram6_right.bind (run row8434Orientation.signs 20 0x9086605250a165919841617061a860a8809691a451a4a174a0749074769180716071407187417031) = box8434_4_gram8_run0 :=
  box8434_4_gram8_run0_eq

def box8434_4_gram8 : Tree 12 := .close 20 0x9086605250a165919841617061a860a8809691a451a4a174a0749074769180716071407187417031
private theorem box8434_4_gram8_checked : box8434_4_gram8.checkToFrom row8434Orientation.signs (fun _ => false) box8434_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box8434_4_gram8_run (by decide +kernel)

def box8434_4_gram6 : Tree 12 := .split 2 0x61a89841 1 7 (42370512763530) box8434_4_gram7 box8434_4_gram8
private theorem box8434_4_gram6_checked : box8434_4_gram6.checkToFrom row8434Orientation.signs (fun _ => false) box8434_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box8434_4_gram6_run box8434_4_gram6_left_eq box8434_4_gram6_right_eq box8434_4_gram7_checked box8434_4_gram8_checked

def box8434_4_gram2 : Tree 12 := .split 11 0xa0744071a0419041804191a4a1747043437140717031 1 8 (88589728804138) box8434_4_gram3 box8434_4_gram6
private theorem box8434_4_gram2_checked : box8434_4_gram2.checkToFrom row8434Orientation.signs (fun _ => false) box8434_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box8434_4_gram2_run box8434_4_gram2_left_eq box8434_4_gram2_right_eq box8434_4_gram3_checked box8434_4_gram6_checked

private def box8434_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_4_gram1_right.bind (run row8434Orientation.signs 32 0x6071b487a894769498749074807471437691649143719071407187417031403176a864a861a891a4a8949874714398a14371874190414031a17491748174b07471434371))).map Grid.toRows)
private def box8434_4_gram9_run0 : Option (Grid 12) := box8434_4_gram9_run0Rows.map Grid.ofRows
private theorem box8434_4_gram9_run0_eq : (box8434_4_gram1_right.bind (run row8434Orientation.signs 32 0x6071b487a894769498749074807471437691649143719071407187417031403176a864a861a891a4a8949874714398a14371874190414031a17491748174b07471434371)) = box8434_4_gram9_run0 := by decide +kernel

private def box8434_4_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_4_gram9_run0.bind (run row8434Orientation.signs 2 0x6071b487))).map Grid.toRows)
private def box8434_4_gram9_run32 : Option (Grid 12) := box8434_4_gram9_run32Rows.map Grid.ofRows
private theorem box8434_4_gram9_run32_eq : (box8434_4_gram9_run0.bind (run row8434Orientation.signs 2 0x6071b487)) = box8434_4_gram9_run32 := by decide +kernel

private theorem box8434_4_gram9_run : box8434_4_gram1_right.bind (run row8434Orientation.signs 34 0x6071b487a894769498749074807471437691649143719071407187417031403176a864a861a891a4a8949874714398a14371874190414031a17491748174b07471434371) = box8434_4_gram9_run32 :=
  run_from_eq row8434Orientation.signs 32 2 0x6071b487a894769498749074807471437691649143719071407187417031403176a864a861a891a4a8949874714398a14371874190414031a17491748174b07471434371 box8434_4_gram9_run0_eq (box8434_4_gram9_run32_eq)

private def box8434_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_4_gram9_run32 0 0 1 8 (103503915723293) false).map Grid.toRows)
private def box8434_4_gram9_left : Option (Grid 12) := box8434_4_gram9_leftRows.map Grid.ofRows
private theorem box8434_4_gram9_left_eq : splitChild? row8434Orientation.signs box8434_4_gram9_run32 0 0 1 8 (103503915723293) false = box8434_4_gram9_left := by decide +kernel

private def box8434_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_4_gram9_run32 0 0 1 8 (103503915723293) true).map Grid.toRows)
private def box8434_4_gram9_right : Option (Grid 12) := box8434_4_gram9_rightRows.map Grid.ofRows
private theorem box8434_4_gram9_right_eq : splitChild? row8434Orientation.signs box8434_4_gram9_run32 0 0 1 8 (103503915723293) true = box8434_4_gram9_right := by decide +kernel

private def box8434_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_4_gram9_left.bind (run row8434Orientation.signs 27 0x928182719261925151a072902190617051b950b9b0a860a8a097a08782969286908691a451a4a894b184a18471849874807187418031))).map Grid.toRows)
private def box8434_4_gram10_run0 : Option (Grid 12) := box8434_4_gram10_run0Rows.map Grid.ofRows
private theorem box8434_4_gram10_run0_eq : (box8434_4_gram9_left.bind (run row8434Orientation.signs 27 0x928182719261925151a072902190617051b950b9b0a860a8a097a08782969286908691a451a4a894b184a18471849874807187418031)) = box8434_4_gram10_run0 := by decide +kernel

private theorem box8434_4_gram10_run : box8434_4_gram9_left.bind (run row8434Orientation.signs 27 0x928182719261925151a072902190617051b950b9b0a860a8a097a08782969286908691a451a4a894b184a18471849874807187418031) = box8434_4_gram10_run0 :=
  box8434_4_gram10_run0_eq

def box8434_4_gram10 : Tree 12 := .close 27 0x928182719261925151a072902190617051b950b9b0a860a8a097a08782969286908691a451a4a894b184a18471849874807187418031
private theorem box8434_4_gram10_checked : box8434_4_gram10.checkToFrom row8434Orientation.signs (fun _ => false) box8434_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box8434_4_gram10_run (by decide +kernel)

private def box8434_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_4_gram9_right.bind (run row8434Orientation.signs 1 0x61a8))).map Grid.toRows)
private def box8434_4_gram11_run0 : Option (Grid 12) := box8434_4_gram11_run0Rows.map Grid.ofRows
private theorem box8434_4_gram11_run0_eq : (box8434_4_gram9_right.bind (run row8434Orientation.signs 1 0x61a8)) = box8434_4_gram11_run0 := by decide +kernel

private theorem box8434_4_gram11_run : box8434_4_gram9_right.bind (run row8434Orientation.signs 1 0x61a8) = box8434_4_gram11_run0 :=
  box8434_4_gram11_run0_eq

private def box8434_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_4_gram11_run0 0 0 1 7 (86307865723963) false).map Grid.toRows)
private def box8434_4_gram11_left : Option (Grid 12) := box8434_4_gram11_leftRows.map Grid.ofRows
private theorem box8434_4_gram11_left_eq : splitChild? row8434Orientation.signs box8434_4_gram11_run0 0 0 1 7 (86307865723963) false = box8434_4_gram11_left := by decide +kernel

private def box8434_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_4_gram11_run0 0 0 1 7 (86307865723963) true).map Grid.toRows)
private def box8434_4_gram11_right : Option (Grid 12) := box8434_4_gram11_rightRows.map Grid.ofRows
private theorem box8434_4_gram11_right_eq : splitChild? row8434Orientation.signs box8434_4_gram11_run0 0 0 1 7 (86307865723963) true = box8434_4_gram11_right := by decide +kernel

private def box8434_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_4_gram11_left.bind (run row8434Orientation.signs 25 0x9261925151a021906170926060a8a0978096908691a451a4a8949874a174a074907450745062769180716071407187417031))).map Grid.toRows)
private def box8434_4_gram12_run0 : Option (Grid 12) := box8434_4_gram12_run0Rows.map Grid.ofRows
private theorem box8434_4_gram12_run0_eq : (box8434_4_gram11_left.bind (run row8434Orientation.signs 25 0x9261925151a021906170926060a8a0978096908691a451a4a8949874a174a074907450745062769180716071407187417031)) = box8434_4_gram12_run0 := by decide +kernel

private theorem box8434_4_gram12_run : box8434_4_gram11_left.bind (run row8434Orientation.signs 25 0x9261925151a021906170926060a8a0978096908691a451a4a8949874a174a074907450745062769180716071407187417031) = box8434_4_gram12_run0 :=
  box8434_4_gram12_run0_eq

def box8434_4_gram12 : Tree 12 := .close 25 0x9261925151a021906170926060a8a0978096908691a451a4a8949874a174a074907450745062769180716071407187417031
private theorem box8434_4_gram12_checked : box8434_4_gram12.checkToFrom row8434Orientation.signs (fun _ => false) box8434_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box8434_4_gram12_run (by decide +kernel)

private def box8434_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_4_gram11_right.bind (run row8434Orientation.signs 16 0x605265916091509151a061a8a097908691a451a49874a1748071607187417031))).map Grid.toRows)
private def box8434_4_gram13_run0 : Option (Grid 12) := box8434_4_gram13_run0Rows.map Grid.ofRows
private theorem box8434_4_gram13_run0_eq : (box8434_4_gram11_right.bind (run row8434Orientation.signs 16 0x605265916091509151a061a8a097908691a451a49874a1748071607187417031)) = box8434_4_gram13_run0 := by decide +kernel

private theorem box8434_4_gram13_run : box8434_4_gram11_right.bind (run row8434Orientation.signs 16 0x605265916091509151a061a8a097908691a451a49874a1748071607187417031) = box8434_4_gram13_run0 :=
  box8434_4_gram13_run0_eq

def box8434_4_gram13 : Tree 12 := .close 16 0x605265916091509151a061a8a097908691a451a49874a1748071607187417031
private theorem box8434_4_gram13_checked : box8434_4_gram13.checkToFrom row8434Orientation.signs (fun _ => false) box8434_4_gram11_right = true :=
  Tree.checkToFrom_close_eq box8434_4_gram13_run (by decide +kernel)

def box8434_4_gram11 : Tree 12 := .split 1 0x61a8 1 7 (86307865723963) box8434_4_gram12 box8434_4_gram13
private theorem box8434_4_gram11_checked : box8434_4_gram11.checkToFrom row8434Orientation.signs (fun _ => false) box8434_4_gram9_right = true :=
  Tree.checkToFrom_split_eq box8434_4_gram11_run box8434_4_gram11_left_eq box8434_4_gram11_right_eq box8434_4_gram12_checked box8434_4_gram13_checked

def box8434_4_gram9 : Tree 12 := .split 34 0x6071b487a894769498749074807471437691649143719071407187417031403176a864a861a891a4a8949874714398a14371874190414031a17491748174b07471434371 1 8 (103503915723293) box8434_4_gram10 box8434_4_gram11
private theorem box8434_4_gram9_checked : box8434_4_gram9.checkToFrom row8434Orientation.signs (fun _ => false) box8434_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box8434_4_gram9_run box8434_4_gram9_left_eq box8434_4_gram9_right_eq box8434_4_gram10_checked box8434_4_gram11_checked

def box8434_4_gram1 : Tree 12 := .split 3 0x4031a1846184 1 7 (66836085599150) box8434_4_gram2 box8434_4_gram9
private theorem box8434_4_gram1_checked : box8434_4_gram1.checkToFrom row8434Orientation.signs (fun _ => false) box8434_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box8434_4_gram1_run box8434_4_gram1_left_eq box8434_4_gram1_right_eq box8434_4_gram2_checked box8434_4_gram9_checked

private def box8434_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_4_gram0_right.bind (run row8434Orientation.signs 2 0xb1846184))).map Grid.toRows)
private def box8434_4_gram14_run0 : Option (Grid 12) := box8434_4_gram14_run0Rows.map Grid.ofRows
private theorem box8434_4_gram14_run0_eq : (box8434_4_gram0_right.bind (run row8434Orientation.signs 2 0xb1846184)) = box8434_4_gram14_run0 := by decide +kernel

private theorem box8434_4_gram14_run : box8434_4_gram0_right.bind (run row8434Orientation.signs 2 0xb1846184) = box8434_4_gram14_run0 :=
  box8434_4_gram14_run0_eq

private def box8434_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_4_gram14_run0 0 0 1 7 (67433158844433) false).map Grid.toRows)
private def box8434_4_gram14_left : Option (Grid 12) := box8434_4_gram14_leftRows.map Grid.ofRows
private theorem box8434_4_gram14_left_eq : splitChild? row8434Orientation.signs box8434_4_gram14_run0 0 0 1 7 (67433158844433) false = box8434_4_gram14_left := by decide +kernel

private def box8434_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_4_gram14_run0 0 0 1 7 (67433158844433) true).map Grid.toRows)
private def box8434_4_gram14_right : Option (Grid 12) := box8434_4_gram14_rightRows.map Grid.ofRows
private theorem box8434_4_gram14_right_eq : splitChild? row8434Orientation.signs box8434_4_gram14_run0 0 0 1 7 (67433158844433) true = box8434_4_gram14_right := by decide +kernel

private def box8434_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_4_gram14_left.bind (run row8434Orientation.signs 8 0x7691a04161a961a891a451a4a174a197))).map Grid.toRows)
private def box8434_4_gram15_run0 : Option (Grid 12) := box8434_4_gram15_run0Rows.map Grid.ofRows
private theorem box8434_4_gram15_run0_eq : (box8434_4_gram14_left.bind (run row8434Orientation.signs 8 0x7691a04161a961a891a451a4a174a197)) = box8434_4_gram15_run0 := by decide +kernel

private theorem box8434_4_gram15_run : box8434_4_gram14_left.bind (run row8434Orientation.signs 8 0x7691a04161a961a891a451a4a174a197) = box8434_4_gram15_run0 :=
  box8434_4_gram15_run0_eq

private def box8434_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_4_gram15_run0 0 0 1 8 (166619951383497) false).map Grid.toRows)
private def box8434_4_gram15_left : Option (Grid 12) := box8434_4_gram15_leftRows.map Grid.ofRows
private theorem box8434_4_gram15_left_eq : splitChild? row8434Orientation.signs box8434_4_gram15_run0 0 0 1 8 (166619951383497) false = box8434_4_gram15_left := by decide +kernel

private def box8434_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_4_gram15_run0 0 0 1 8 (166619951383497) true).map Grid.toRows)
private def box8434_4_gram15_right : Option (Grid 12) := box8434_4_gram15_rightRows.map Grid.ofRows
private theorem box8434_4_gram15_right_eq : splitChild? row8434Orientation.signs box8434_4_gram15_run0 0 0 1 8 (166619951383497) true = box8434_4_gram15_right := by decide +kernel

private theorem box8434_4_gram16_run : box8434_4_gram15_left.bind (run row8434Orientation.signs 0 0x0) = box8434_4_gram15_left :=
  run_from_zero row8434Orientation.signs 0 box8434_4_gram15_left

private def box8434_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_4_gram15_left 0 0 1 7 (42669049386171) false).map Grid.toRows)
private def box8434_4_gram16_left : Option (Grid 12) := box8434_4_gram16_leftRows.map Grid.ofRows
private theorem box8434_4_gram16_left_eq : splitChild? row8434Orientation.signs box8434_4_gram15_left 0 0 1 7 (42669049386171) false = box8434_4_gram16_left := by decide +kernel

private def box8434_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_4_gram15_left 0 0 1 7 (42669049386171) true).map Grid.toRows)
private def box8434_4_gram16_right : Option (Grid 12) := box8434_4_gram16_rightRows.map Grid.ofRows
private theorem box8434_4_gram16_right_eq : splitChild? row8434Orientation.signs box8434_4_gram15_left 0 0 1 7 (42669049386171) true = box8434_4_gram16_right := by decide +kernel

private def box8434_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_4_gram16_left.bind (run row8434Orientation.signs 32 0xb480b47070b880a5b09580955062605290b16591b0716071617085b951b9b19885b7b0a56174b074605250a1ba9176916591b971b0416170754051b9b1876174506254a150a176916591b97160718041617051b9b1986184b174a0749074607476914071a8416170b487648791a49874a17460747043769143718071407187417031))).map Grid.toRows)
private def box8434_4_gram17_run0 : Option (Grid 12) := box8434_4_gram17_run0Rows.map Grid.ofRows
private theorem box8434_4_gram17_run0_eq : (box8434_4_gram16_left.bind (run row8434Orientation.signs 32 0xb480b47070b880a5b09580955062605290b16591b0716071617085b951b9b19885b7b0a56174b074605250a1ba9176916591b971b0416170754051b9b1876174506254a150a176916591b97160718041617051b9b1986184b174a0749074607476914071a8416170b487648791a49874a17460747043769143718071407187417031)) = box8434_4_gram17_run0 := by decide +kernel

private def box8434_4_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_4_gram17_run0.bind (run row8434Orientation.signs 32 0xb480b47070b880a5b09580955062605290b16591b0716071617085b951b9b19885b7b0a56174b074605250a1ba9176916591b971b0416170754051b9b18761745062))).map Grid.toRows)
private def box8434_4_gram17_run32 : Option (Grid 12) := box8434_4_gram17_run32Rows.map Grid.ofRows
private theorem box8434_4_gram17_run32_eq : (box8434_4_gram17_run0.bind (run row8434Orientation.signs 32 0xb480b47070b880a5b09580955062605290b16591b0716071617085b951b9b19885b7b0a56174b074605250a1ba9176916591b971b0416170754051b9b18761745062)) = box8434_4_gram17_run32 := by decide +kernel

private def box8434_4_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_4_gram17_run32.bind (run row8434Orientation.signs 1 0xb480))).map Grid.toRows)
private def box8434_4_gram17_run64 : Option (Grid 12) := box8434_4_gram17_run64Rows.map Grid.ofRows
private theorem box8434_4_gram17_run64_eq : (box8434_4_gram17_run32.bind (run row8434Orientation.signs 1 0xb480)) = box8434_4_gram17_run64 := by decide +kernel

private theorem box8434_4_gram17_run : box8434_4_gram16_left.bind (run row8434Orientation.signs 65 0xb480b47070b880a5b09580955062605290b16591b0716071617085b951b9b19885b7b0a56174b074605250a1ba9176916591b971b0416170754051b9b1876174506254a150a176916591b97160718041617051b9b1986184b174a0749074607476914071a8416170b487648791a49874a17460747043769143718071407187417031) = box8434_4_gram17_run64 :=
  run_from_eq row8434Orientation.signs 32 33 0xb480b47070b880a5b09580955062605290b16591b0716071617085b951b9b19885b7b0a56174b074605250a1ba9176916591b971b0416170754051b9b1876174506254a150a176916591b97160718041617051b9b1986184b174a0749074607476914071a8416170b487648791a49874a17460747043769143718071407187417031 box8434_4_gram17_run0_eq (run_from_eq row8434Orientation.signs 32 1 0xb480b47070b880a5b09580955062605290b16591b0716071617085b951b9b19885b7b0a56174b074605250a1ba9176916591b971b0416170754051b9b18761745062 box8434_4_gram17_run32_eq (box8434_4_gram17_run64_eq))

def box8434_4_gram17 : Tree 12 := .close 65 0xb480b47070b880a5b09580955062605290b16591b0716071617085b951b9b19885b7b0a56174b074605250a1ba9176916591b971b0416170754051b9b1876174506254a150a176916591b97160718041617051b9b1986184b174a0749074607476914071a8416170b487648791a49874a17460747043769143718071407187417031
private theorem box8434_4_gram17_checked : box8434_4_gram17.checkToFrom row8434Orientation.signs (fun _ => false) box8434_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box8434_4_gram17_run (by decide +kernel)

private def box8434_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_4_gram16_right.bind (run row8434Orientation.signs 22 0x5074506260526591607154a051a061707540506250a1769165916071617061a891a4a174a074607440717031))).map Grid.toRows)
private def box8434_4_gram18_run0 : Option (Grid 12) := box8434_4_gram18_run0Rows.map Grid.ofRows
private theorem box8434_4_gram18_run0_eq : (box8434_4_gram16_right.bind (run row8434Orientation.signs 22 0x5074506260526591607154a051a061707540506250a1769165916071617061a891a4a174a074607440717031)) = box8434_4_gram18_run0 := by decide +kernel

private theorem box8434_4_gram18_run : box8434_4_gram16_right.bind (run row8434Orientation.signs 22 0x5074506260526591607154a051a061707540506250a1769165916071617061a891a4a174a074607440717031) = box8434_4_gram18_run0 :=
  box8434_4_gram18_run0_eq

def box8434_4_gram18 : Tree 12 := .close 22 0x5074506260526591607154a051a061707540506250a1769165916071617061a891a4a174a074607440717031
private theorem box8434_4_gram18_checked : box8434_4_gram18.checkToFrom row8434Orientation.signs (fun _ => false) box8434_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box8434_4_gram18_run (by decide +kernel)

def box8434_4_gram16 : Tree 12 := .split 0 0x0 1 7 (42669049386171) box8434_4_gram17 box8434_4_gram18
private theorem box8434_4_gram16_checked : box8434_4_gram16.checkToFrom row8434Orientation.signs (fun _ => false) box8434_4_gram15_left = true :=
  Tree.checkToFrom_split_eq box8434_4_gram16_run box8434_4_gram16_left_eq box8434_4_gram16_right_eq box8434_4_gram17_checked box8434_4_gram18_checked

private def box8434_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_4_gram15_right.bind (run row8434Orientation.signs 9 0x6591617451b96497b184769161a8b4878741))).map Grid.toRows)
private def box8434_4_gram19_run0 : Option (Grid 12) := box8434_4_gram19_run0Rows.map Grid.ofRows
private theorem box8434_4_gram19_run0_eq : (box8434_4_gram15_right.bind (run row8434Orientation.signs 9 0x6591617451b96497b184769161a8b4878741)) = box8434_4_gram19_run0 := by decide +kernel

private theorem box8434_4_gram19_run : box8434_4_gram15_right.bind (run row8434Orientation.signs 9 0x6591617451b96497b184769161a8b4878741) = box8434_4_gram19_run0 :=
  box8434_4_gram19_run0_eq

private def box8434_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_4_gram19_run0 0 0 1 7 (42669049386171) false).map Grid.toRows)
private def box8434_4_gram19_left : Option (Grid 12) := box8434_4_gram19_leftRows.map Grid.ofRows
private theorem box8434_4_gram19_left_eq : splitChild? row8434Orientation.signs box8434_4_gram19_run0 0 0 1 7 (42669049386171) false = box8434_4_gram19_left := by decide +kernel

private def box8434_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_4_gram19_run0 0 0 1 7 (42669049386171) true).map Grid.toRows)
private def box8434_4_gram19_right : Option (Grid 12) := box8434_4_gram19_rightRows.map Grid.ofRows
private theorem box8434_4_gram19_right_eq : splitChild? row8434Orientation.signs box8434_4_gram19_run0 0 0 1 7 (42669049386171) true = box8434_4_gram19_right := by decide +kernel

private def box8434_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_4_gram19_left.bind (run row8434Orientation.signs 8 0xb184b174b471b198b4879874b1748741))).map Grid.toRows)
private def box8434_4_gram20_run0 : Option (Grid 12) := box8434_4_gram20_run0Rows.map Grid.ofRows
private theorem box8434_4_gram20_run0_eq : (box8434_4_gram19_left.bind (run row8434Orientation.signs 8 0xb184b174b471b198b4879874b1748741)) = box8434_4_gram20_run0 := by decide +kernel

private theorem box8434_4_gram20_run : box8434_4_gram19_left.bind (run row8434Orientation.signs 8 0xb184b174b471b198b4879874b1748741) = box8434_4_gram20_run0 :=
  box8434_4_gram20_run0_eq

def box8434_4_gram20 : Tree 12 := .close 8 0xb184b174b471b198b4879874b1748741
private theorem box8434_4_gram20_checked : box8434_4_gram20.checkToFrom row8434Orientation.signs (fun _ => false) box8434_4_gram19_left = true :=
  Tree.checkToFrom_close_eq box8434_4_gram20_run (by decide +kernel)

private def box8434_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_4_gram19_right.bind (run row8434Orientation.signs 17 0x60526591509151a061a891a451a4a174a07490746074507450626471607140717031))).map Grid.toRows)
private def box8434_4_gram21_run0 : Option (Grid 12) := box8434_4_gram21_run0Rows.map Grid.ofRows
private theorem box8434_4_gram21_run0_eq : (box8434_4_gram19_right.bind (run row8434Orientation.signs 17 0x60526591509151a061a891a451a4a174a07490746074507450626471607140717031)) = box8434_4_gram21_run0 := by decide +kernel

private theorem box8434_4_gram21_run : box8434_4_gram19_right.bind (run row8434Orientation.signs 17 0x60526591509151a061a891a451a4a174a07490746074507450626471607140717031) = box8434_4_gram21_run0 :=
  box8434_4_gram21_run0_eq

def box8434_4_gram21 : Tree 12 := .close 17 0x60526591509151a061a891a451a4a174a07490746074507450626471607140717031
private theorem box8434_4_gram21_checked : box8434_4_gram21.checkToFrom row8434Orientation.signs (fun _ => false) box8434_4_gram19_right = true :=
  Tree.checkToFrom_close_eq box8434_4_gram21_run (by decide +kernel)

def box8434_4_gram19 : Tree 12 := .split 9 0x6591617451b96497b184769161a8b4878741 1 7 (42669049386171) box8434_4_gram20 box8434_4_gram21
private theorem box8434_4_gram19_checked : box8434_4_gram19.checkToFrom row8434Orientation.signs (fun _ => false) box8434_4_gram15_right = true :=
  Tree.checkToFrom_split_eq box8434_4_gram19_run box8434_4_gram19_left_eq box8434_4_gram19_right_eq box8434_4_gram20_checked box8434_4_gram21_checked

def box8434_4_gram15 : Tree 12 := .split 8 0x7691a04161a961a891a451a4a174a197 1 8 (166619951383497) box8434_4_gram16 box8434_4_gram19
private theorem box8434_4_gram15_checked : box8434_4_gram15.checkToFrom row8434Orientation.signs (fun _ => false) box8434_4_gram14_left = true :=
  Tree.checkToFrom_split_eq box8434_4_gram15_run box8434_4_gram15_left_eq box8434_4_gram15_right_eq box8434_4_gram16_checked box8434_4_gram19_checked

private def box8434_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_4_gram14_right.bind (run row8434Orientation.signs 32 0x53a9a3976397a09791a451a49374a174a07490745074b0737143437190714071703140317143437171434371a07371434371904170314031a19793a4917471434371))).map Grid.toRows)
private def box8434_4_gram22_run0 : Option (Grid 12) := box8434_4_gram22_run0Rows.map Grid.ofRows
private theorem box8434_4_gram22_run0_eq : (box8434_4_gram14_right.bind (run row8434Orientation.signs 32 0x53a9a3976397a09791a451a49374a174a07490745074b0737143437190714071703140317143437171434371a07371434371904170314031a19793a4917471434371)) = box8434_4_gram22_run0 := by decide +kernel

private def box8434_4_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_4_gram22_run0.bind (run row8434Orientation.signs 1 0x53a9))).map Grid.toRows)
private def box8434_4_gram22_run32 : Option (Grid 12) := box8434_4_gram22_run32Rows.map Grid.ofRows
private theorem box8434_4_gram22_run32_eq : (box8434_4_gram22_run0.bind (run row8434Orientation.signs 1 0x53a9)) = box8434_4_gram22_run32 := by decide +kernel

private theorem box8434_4_gram22_run : box8434_4_gram14_right.bind (run row8434Orientation.signs 33 0x53a9a3976397a09791a451a49374a174a07490745074b0737143437190714071703140317143437171434371a07371434371904170314031a19793a4917471434371) = box8434_4_gram22_run32 :=
  run_from_eq row8434Orientation.signs 32 1 0x53a9a3976397a09791a451a49374a174a07490745074b0737143437190714071703140317143437171434371a07371434371904170314031a19793a4917471434371 box8434_4_gram22_run0_eq (box8434_4_gram22_run32_eq)

private def box8434_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_4_gram22_run32 0 0 1 8 (166619951383497) false).map Grid.toRows)
private def box8434_4_gram22_left : Option (Grid 12) := box8434_4_gram22_leftRows.map Grid.ofRows
private theorem box8434_4_gram22_left_eq : splitChild? row8434Orientation.signs box8434_4_gram22_run32 0 0 1 8 (166619951383497) false = box8434_4_gram22_left := by decide +kernel

private def box8434_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_4_gram22_run32 0 0 1 8 (166619951383497) true).map Grid.toRows)
private def box8434_4_gram22_right : Option (Grid 12) := box8434_4_gram22_rightRows.map Grid.ofRows
private theorem box8434_4_gram22_right_eq : splitChild? row8434Orientation.signs box8434_4_gram22_run32 0 0 1 8 (166619951383497) true = box8434_4_gram22_right := by decide +kernel

private def box8434_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_4_gram22_left.bind (run row8434Orientation.signs 2 0x769161a8))).map Grid.toRows)
private def box8434_4_gram23_run0 : Option (Grid 12) := box8434_4_gram23_run0Rows.map Grid.ofRows
private theorem box8434_4_gram23_run0_eq : (box8434_4_gram22_left.bind (run row8434Orientation.signs 2 0x769161a8)) = box8434_4_gram23_run0 := by decide +kernel

private theorem box8434_4_gram23_run : box8434_4_gram22_left.bind (run row8434Orientation.signs 2 0x769161a8) = box8434_4_gram23_run0 :=
  box8434_4_gram23_run0_eq

private def box8434_4_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_4_gram23_run0 0 0 1 8 (147112395738657) false).map Grid.toRows)
private def box8434_4_gram23_left : Option (Grid 12) := box8434_4_gram23_leftRows.map Grid.ofRows
private theorem box8434_4_gram23_left_eq : splitChild? row8434Orientation.signs box8434_4_gram23_run0 0 0 1 8 (147112395738657) false = box8434_4_gram23_left := by decide +kernel

private def box8434_4_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_4_gram23_run0 0 0 1 8 (147112395738657) true).map Grid.toRows)
private def box8434_4_gram23_right : Option (Grid 12) := box8434_4_gram23_rightRows.map Grid.ofRows
private theorem box8434_4_gram23_right_eq : splitChild? row8434Orientation.signs box8434_4_gram23_run0 0 0 1 8 (147112395738657) true = box8434_4_gram23_right := by decide +kernel

private def box8434_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_4_gram23_left.bind (run row8434Orientation.signs 13 0x5470754054a35062659151a0532050626591607161a8a89498a1))).map Grid.toRows)
private def box8434_4_gram24_run0 : Option (Grid 12) := box8434_4_gram24_run0Rows.map Grid.ofRows
private theorem box8434_4_gram24_run0_eq : (box8434_4_gram23_left.bind (run row8434Orientation.signs 13 0x5470754054a35062659151a0532050626591607161a8a89498a1)) = box8434_4_gram24_run0 := by decide +kernel

private theorem box8434_4_gram24_run : box8434_4_gram23_left.bind (run row8434Orientation.signs 13 0x5470754054a35062659151a0532050626591607161a8a89498a1) = box8434_4_gram24_run0 :=
  box8434_4_gram24_run0_eq

def box8434_4_gram24 : Tree 12 := .close 13 0x5470754054a35062659151a0532050626591607161a8a89498a1
private theorem box8434_4_gram24_checked : box8434_4_gram24.checkToFrom row8434Orientation.signs (fun _ => false) box8434_4_gram23_left = true :=
  Tree.checkToFrom_close_eq box8434_4_gram24_run (by decide +kernel)

private def box8434_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_4_gram23_right.bind (run row8434Orientation.signs 21 0x507454a35062659151a075405310507450626591607151a07540506276916591607151b961a8b184a841))).map Grid.toRows)
private def box8434_4_gram25_run0 : Option (Grid 12) := box8434_4_gram25_run0Rows.map Grid.ofRows
private theorem box8434_4_gram25_run0_eq : (box8434_4_gram23_right.bind (run row8434Orientation.signs 21 0x507454a35062659151a075405310507450626591607151a07540506276916591607151b961a8b184a841)) = box8434_4_gram25_run0 := by decide +kernel

private theorem box8434_4_gram25_run : box8434_4_gram23_right.bind (run row8434Orientation.signs 21 0x507454a35062659151a075405310507450626591607151a07540506276916591607151b961a8b184a841) = box8434_4_gram25_run0 :=
  box8434_4_gram25_run0_eq

def box8434_4_gram25 : Tree 12 := .close 21 0x507454a35062659151a075405310507450626591607151a07540506276916591607151b961a8b184a841
private theorem box8434_4_gram25_checked : box8434_4_gram25.checkToFrom row8434Orientation.signs (fun _ => false) box8434_4_gram23_right = true :=
  Tree.checkToFrom_close_eq box8434_4_gram25_run (by decide +kernel)

def box8434_4_gram23 : Tree 12 := .split 2 0x769161a8 1 8 (147112395738657) box8434_4_gram24 box8434_4_gram25
private theorem box8434_4_gram23_checked : box8434_4_gram23.checkToFrom row8434Orientation.signs (fun _ => false) box8434_4_gram22_left = true :=
  Tree.checkToFrom_split_eq box8434_4_gram23_run box8434_4_gram23_left_eq box8434_4_gram23_right_eq box8434_4_gram24_checked box8434_4_gram25_checked

private def box8434_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_4_gram22_right.bind (run row8434Orientation.signs 4 0x769151b961a8b184))).map Grid.toRows)
private def box8434_4_gram26_run0 : Option (Grid 12) := box8434_4_gram26_run0Rows.map Grid.ofRows
private theorem box8434_4_gram26_run0_eq : (box8434_4_gram22_right.bind (run row8434Orientation.signs 4 0x769151b961a8b184)) = box8434_4_gram26_run0 := by decide +kernel

private theorem box8434_4_gram26_run : box8434_4_gram22_right.bind (run row8434Orientation.signs 4 0x769151b961a8b184) = box8434_4_gram26_run0 :=
  box8434_4_gram26_run0_eq

private def box8434_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_4_gram26_run0 0 0 1 8 (186127507028337) false).map Grid.toRows)
private def box8434_4_gram26_left : Option (Grid 12) := box8434_4_gram26_leftRows.map Grid.ofRows
private theorem box8434_4_gram26_left_eq : splitChild? row8434Orientation.signs box8434_4_gram26_run0 0 0 1 8 (186127507028337) false = box8434_4_gram26_left := by decide +kernel

private def box8434_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_4_gram26_run0 0 0 1 8 (186127507028337) true).map Grid.toRows)
private def box8434_4_gram26_right : Option (Grid 12) := box8434_4_gram26_rightRows.map Grid.ofRows
private theorem box8434_4_gram26_right_eq : splitChild? row8434Orientation.signs box8434_4_gram26_run0 0 0 1 8 (186127507028337) true = box8434_4_gram26_right := by decide +kernel

private def box8434_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_4_gram26_left.bind (run row8434Orientation.signs 21 0x71b8b184b470b09550745062659151a07540b0a550626591607151a0506276916591607161a8a8418741))).map Grid.toRows)
private def box8434_4_gram27_run0 : Option (Grid 12) := box8434_4_gram27_run0Rows.map Grid.ofRows
private theorem box8434_4_gram27_run0_eq : (box8434_4_gram26_left.bind (run row8434Orientation.signs 21 0x71b8b184b470b09550745062659151a07540b0a550626591607151a0506276916591607161a8a8418741)) = box8434_4_gram27_run0 := by decide +kernel

private theorem box8434_4_gram27_run : box8434_4_gram26_left.bind (run row8434Orientation.signs 21 0x71b8b184b470b09550745062659151a07540b0a550626591607151a0506276916591607161a8a8418741) = box8434_4_gram27_run0 :=
  box8434_4_gram27_run0_eq

def box8434_4_gram27 : Tree 12 := .close 21 0x71b8b184b470b09550745062659151a07540b0a550626591607151a0506276916591607161a8a8418741
private theorem box8434_4_gram27_checked : box8434_4_gram27.checkToFrom row8434Orientation.signs (fun _ => false) box8434_4_gram26_left = true :=
  Tree.checkToFrom_close_eq box8434_4_gram27_run (by decide +kernel)

private def box8434_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_4_gram26_right.bind (run row8434Orientation.signs 7 0x649783a6769151b961a8b1848341))).map Grid.toRows)
private def box8434_4_gram28_run0 : Option (Grid 12) := box8434_4_gram28_run0Rows.map Grid.ofRows
private theorem box8434_4_gram28_run0_eq : (box8434_4_gram26_right.bind (run row8434Orientation.signs 7 0x649783a6769151b961a8b1848341)) = box8434_4_gram28_run0 := by decide +kernel

private theorem box8434_4_gram28_run : box8434_4_gram26_right.bind (run row8434Orientation.signs 7 0x649783a6769151b961a8b1848341) = box8434_4_gram28_run0 :=
  box8434_4_gram28_run0_eq

private def box8434_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_4_gram28_run0 0 0 1 7 (86526420536488) false).map Grid.toRows)
private def box8434_4_gram28_left : Option (Grid 12) := box8434_4_gram28_leftRows.map Grid.ofRows
private theorem box8434_4_gram28_left_eq : splitChild? row8434Orientation.signs box8434_4_gram28_run0 0 0 1 7 (86526420536488) false = box8434_4_gram28_left := by decide +kernel

private def box8434_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_4_gram28_run0 0 0 1 7 (86526420536488) true).map Grid.toRows)
private def box8434_4_gram28_right : Option (Grid 12) := box8434_4_gram28_rightRows.map Grid.ofRows
private theorem box8434_4_gram28_right_eq : splitChild? row8434Orientation.signs box8434_4_gram28_run0 0 0 1 7 (86526420536488) true = box8434_4_gram28_right := by decide +kernel

private def box8434_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_4_gram28_left.bind (run row8434Orientation.signs 28 0x504353625062605254a1659151a053b953a963a861a8a397b38791a451a493746374a1746174a07460745074769183714371407187417031))).map Grid.toRows)
private def box8434_4_gram29_run0 : Option (Grid 12) := box8434_4_gram29_run0Rows.map Grid.ofRows
private theorem box8434_4_gram29_run0_eq : (box8434_4_gram28_left.bind (run row8434Orientation.signs 28 0x504353625062605254a1659151a053b953a963a861a8a397b38791a451a493746374a1746174a07460745074769183714371407187417031)) = box8434_4_gram29_run0 := by decide +kernel

private theorem box8434_4_gram29_run : box8434_4_gram28_left.bind (run row8434Orientation.signs 28 0x504353625062605254a1659151a053b953a963a861a8a397b38791a451a493746374a1746174a07460745074769183714371407187417031) = box8434_4_gram29_run0 :=
  box8434_4_gram29_run0_eq

def box8434_4_gram29 : Tree 12 := .close 28 0x504353625062605254a1659151a053b953a963a861a8a397b38791a451a493746374a1746174a07460745074769183714371407187417031
private theorem box8434_4_gram29_checked : box8434_4_gram29.checkToFrom row8434Orientation.signs (fun _ => false) box8434_4_gram28_left = true :=
  Tree.checkToFrom_close_eq box8434_4_gram29_run (by decide +kernel)

private def box8434_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_4_gram28_right.bind (run row8434Orientation.signs 32 0x40535362506254a1659160915091437190717031403151a053b953a963a861a8a397a097b38791a451a493746374a1749074a84371435091837143719071407187417031))).map Grid.toRows)
private def box8434_4_gram30_run0 : Option (Grid 12) := box8434_4_gram30_run0Rows.map Grid.ofRows
private theorem box8434_4_gram30_run0_eq : (box8434_4_gram28_right.bind (run row8434Orientation.signs 32 0x40535362506254a1659160915091437190717031403151a053b953a963a861a8a397a097b38791a451a493746374a1749074a84371435091837143719071407187417031)) = box8434_4_gram30_run0 := by decide +kernel

private def box8434_4_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_4_gram30_run0.bind (run row8434Orientation.signs 2 0x40535362))).map Grid.toRows)
private def box8434_4_gram30_run32 : Option (Grid 12) := box8434_4_gram30_run32Rows.map Grid.ofRows
private theorem box8434_4_gram30_run32_eq : (box8434_4_gram30_run0.bind (run row8434Orientation.signs 2 0x40535362)) = box8434_4_gram30_run32 := by decide +kernel

private theorem box8434_4_gram30_run : box8434_4_gram28_right.bind (run row8434Orientation.signs 34 0x40535362506254a1659160915091437190717031403151a053b953a963a861a8a397a097b38791a451a493746374a1749074a84371435091837143719071407187417031) = box8434_4_gram30_run32 :=
  run_from_eq row8434Orientation.signs 32 2 0x40535362506254a1659160915091437190717031403151a053b953a963a861a8a397a097b38791a451a493746374a1749074a84371435091837143719071407187417031 box8434_4_gram30_run0_eq (box8434_4_gram30_run32_eq)

def box8434_4_gram30 : Tree 12 := .close 34 0x40535362506254a1659160915091437190717031403151a053b953a963a861a8a397a097b38791a451a493746374a1749074a84371435091837143719071407187417031
private theorem box8434_4_gram30_checked : box8434_4_gram30.checkToFrom row8434Orientation.signs (fun _ => false) box8434_4_gram28_right = true :=
  Tree.checkToFrom_close_eq box8434_4_gram30_run (by decide +kernel)

def box8434_4_gram28 : Tree 12 := .split 7 0x649783a6769151b961a8b1848341 1 7 (86526420536488) box8434_4_gram29 box8434_4_gram30
private theorem box8434_4_gram28_checked : box8434_4_gram28.checkToFrom row8434Orientation.signs (fun _ => false) box8434_4_gram26_right = true :=
  Tree.checkToFrom_split_eq box8434_4_gram28_run box8434_4_gram28_left_eq box8434_4_gram28_right_eq box8434_4_gram29_checked box8434_4_gram30_checked

def box8434_4_gram26 : Tree 12 := .split 4 0x769151b961a8b184 1 8 (186127507028337) box8434_4_gram27 box8434_4_gram28
private theorem box8434_4_gram26_checked : box8434_4_gram26.checkToFrom row8434Orientation.signs (fun _ => false) box8434_4_gram22_right = true :=
  Tree.checkToFrom_split_eq box8434_4_gram26_run box8434_4_gram26_left_eq box8434_4_gram26_right_eq box8434_4_gram27_checked box8434_4_gram28_checked

def box8434_4_gram22 : Tree 12 := .split 33 0x53a9a3976397a09791a451a49374a174a07490745074b0737143437190714071703140317143437171434371a07371434371904170314031a19793a4917471434371 1 8 (166619951383497) box8434_4_gram23 box8434_4_gram26
private theorem box8434_4_gram22_checked : box8434_4_gram22.checkToFrom row8434Orientation.signs (fun _ => false) box8434_4_gram14_right = true :=
  Tree.checkToFrom_split_eq box8434_4_gram22_run box8434_4_gram22_left_eq box8434_4_gram22_right_eq box8434_4_gram23_checked box8434_4_gram26_checked

def box8434_4_gram14 : Tree 12 := .split 2 0xb1846184 1 7 (67433158844433) box8434_4_gram15 box8434_4_gram22
private theorem box8434_4_gram14_checked : box8434_4_gram14.checkToFrom row8434Orientation.signs (fun _ => false) box8434_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box8434_4_gram14_run box8434_4_gram14_left_eq box8434_4_gram14_right_eq box8434_4_gram15_checked box8434_4_gram22_checked

def box8434_4_gram0 : Tree 12 := .split 18 0x3210ba74714343712130321075b954b976a864a887a6ba95b49598748174807421303210 1 8 (127604840093818) box8434_4_gram1 box8434_4_gram14
private theorem box8434_4_gram0_checked : box8434_4_gram0.checkToFrom row8434Orientation.signs (fun _ => false) box8434_4_start = true :=
  Tree.checkToFrom_split_eq box8434_4_gram0_run box8434_4_gram0_left_eq box8434_4_gram0_right_eq box8434_4_gram1_checked box8434_4_gram14_checked

def box8434_4 : CoherenceTree 12 := .box box8434_4_gram0

theorem box8434_4_checked : box8434_4.withAngles row8434Pattern row8434Orientation.signs row8434Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8434Pattern) (s := row8434Orientation.signs) (cuts := row8434Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box8434_4_gram0)
    box8434_4_start_eq box8434_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
