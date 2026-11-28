module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8434 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8434_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8434Pattern row8434Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box8434_5_start : Option (Grid 12) := box8434_5_startRows.map Grid.ofRows
private theorem box8434_5_start_eq : (some (angleStart row8434Pattern row8434Cuts (205635062673177, 206004498580110))) = box8434_5_start := by decide +kernel

private def box8434_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_5_start.bind (run row8434Orientation.signs 18 0x213032102130321021303210403121307143437154b964a887a6ba9575b4987481748074))).map Grid.toRows)
private def box8434_5_gram0_run0 : Option (Grid 12) := box8434_5_gram0_run0Rows.map Grid.ofRows
private theorem box8434_5_gram0_run0_eq : (box8434_5_start.bind (run row8434Orientation.signs 18 0x213032102130321021303210403121307143437154b964a887a6ba9575b4987481748074)) = box8434_5_gram0_run0 := by decide +kernel

private theorem box8434_5_gram0_run : box8434_5_start.bind (run row8434Orientation.signs 18 0x213032102130321021303210403121307143437154b964a887a6ba9575b4987481748074) = box8434_5_gram0_run0 :=
  box8434_5_gram0_run0_eq

private def box8434_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_5_gram0_run0 0 0 1 8 (129291795965359) false).map Grid.toRows)
private def box8434_5_gram0_left : Option (Grid 12) := box8434_5_gram0_leftRows.map Grid.ofRows
private theorem box8434_5_gram0_left_eq : splitChild? row8434Orientation.signs box8434_5_gram0_run0 0 0 1 8 (129291795965359) false = box8434_5_gram0_left := by decide +kernel

private def box8434_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_5_gram0_run0 0 0 1 8 (129291795965359) true).map Grid.toRows)
private def box8434_5_gram0_right : Option (Grid 12) := box8434_5_gram0_rightRows.map Grid.ofRows
private theorem box8434_5_gram0_right_eq : splitChild? row8434Orientation.signs box8434_5_gram0_run0 0 0 1 8 (129291795965359) true = box8434_5_gram0_right := by decide +kernel

private def box8434_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_5_gram0_left.bind (run row8434Orientation.signs 2 0xa1846184))).map Grid.toRows)
private def box8434_5_gram1_run0 : Option (Grid 12) := box8434_5_gram1_run0Rows.map Grid.ofRows
private theorem box8434_5_gram1_run0_eq : (box8434_5_gram0_left.bind (run row8434Orientation.signs 2 0xa1846184)) = box8434_5_gram1_run0 := by decide +kernel

private theorem box8434_5_gram1_run : box8434_5_gram0_left.bind (run row8434Orientation.signs 2 0xa1846184) = box8434_5_gram1_run0 :=
  box8434_5_gram1_run0_eq

private def box8434_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_5_gram1_run0 0 0 1 7 (66565611569980) false).map Grid.toRows)
private def box8434_5_gram1_left : Option (Grid 12) := box8434_5_gram1_leftRows.map Grid.ofRows
private theorem box8434_5_gram1_left_eq : splitChild? row8434Orientation.signs box8434_5_gram1_run0 0 0 1 7 (66565611569980) false = box8434_5_gram1_left := by decide +kernel

private def box8434_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_5_gram1_run0 0 0 1 7 (66565611569980) true).map Grid.toRows)
private def box8434_5_gram1_right : Option (Grid 12) := box8434_5_gram1_rightRows.map Grid.ofRows
private theorem box8434_5_gram1_right_eq : splitChild? row8434Orientation.signs box8434_5_gram1_run0 0 0 1 7 (66565611569980) true = box8434_5_gram1_right := by decide +kernel

private def box8434_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_5_gram1_left.bind (run row8434Orientation.signs 11 0xa0419041804176a891a4a174a0747043437140717031))).map Grid.toRows)
private def box8434_5_gram2_run0 : Option (Grid 12) := box8434_5_gram2_run0Rows.map Grid.ofRows
private theorem box8434_5_gram2_run0_eq : (box8434_5_gram1_left.bind (run row8434Orientation.signs 11 0xa0419041804176a891a4a174a0747043437140717031)) = box8434_5_gram2_run0 := by decide +kernel

private theorem box8434_5_gram2_run : box8434_5_gram1_left.bind (run row8434Orientation.signs 11 0xa0419041804176a891a4a174a0747043437140717031) = box8434_5_gram2_run0 :=
  box8434_5_gram2_run0_eq

private def box8434_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_5_gram2_run0 0 0 1 8 (90935444657984) false).map Grid.toRows)
private def box8434_5_gram2_left : Option (Grid 12) := box8434_5_gram2_leftRows.map Grid.ofRows
private theorem box8434_5_gram2_left_eq : splitChild? row8434Orientation.signs box8434_5_gram2_run0 0 0 1 8 (90935444657984) false = box8434_5_gram2_left := by decide +kernel

private def box8434_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_5_gram2_run0 0 0 1 8 (90935444657984) true).map Grid.toRows)
private def box8434_5_gram2_right : Option (Grid 12) := box8434_5_gram2_rightRows.map Grid.ofRows
private theorem box8434_5_gram2_right_eq : splitChild? row8434Orientation.signs box8434_5_gram2_run0 0 0 1 8 (90935444657984) true = box8434_5_gram2_right := by decide +kernel

private def box8434_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_5_gram2_left.bind (run row8434Orientation.signs 15 0x60a87296769460747691649176a864a872a861a8b487a894807198418741))).map Grid.toRows)
private def box8434_5_gram3_run0 : Option (Grid 12) := box8434_5_gram3_run0Rows.map Grid.ofRows
private theorem box8434_5_gram3_run0_eq : (box8434_5_gram2_left.bind (run row8434Orientation.signs 15 0x60a87296769460747691649176a864a872a861a8b487a894807198418741)) = box8434_5_gram3_run0 := by decide +kernel

private theorem box8434_5_gram3_run : box8434_5_gram2_left.bind (run row8434Orientation.signs 15 0x60a87296769460747691649176a864a872a861a8b487a894807198418741) = box8434_5_gram3_run0 :=
  box8434_5_gram3_run0_eq

private def box8434_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_5_gram3_run0 0 0 1 7 (42774582903833) false).map Grid.toRows)
private def box8434_5_gram3_left : Option (Grid 12) := box8434_5_gram3_leftRows.map Grid.ofRows
private theorem box8434_5_gram3_left_eq : splitChild? row8434Orientation.signs box8434_5_gram3_run0 0 0 1 7 (42774582903833) false = box8434_5_gram3_left := by decide +kernel

private def box8434_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_5_gram3_run0 0 0 1 7 (42774582903833) true).map Grid.toRows)
private def box8434_5_gram3_right : Option (Grid 12) := box8434_5_gram3_rightRows.map Grid.ofRows
private theorem box8434_5_gram3_right_eq : splitChild? row8434Orientation.signs box8434_5_gram3_run0 0 0 1 7 (42774582903833) true = box8434_5_gram3_right := by decide +kernel

private def box8434_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_5_gram3_left.bind (run row8434Orientation.signs 24 0x928692b5b29182919261617021306120321060a82198829680969286a8949874b1749174907482719071807187417031))).map Grid.toRows)
private def box8434_5_gram4_run0 : Option (Grid 12) := box8434_5_gram4_run0Rows.map Grid.ofRows
private theorem box8434_5_gram4_run0_eq : (box8434_5_gram3_left.bind (run row8434Orientation.signs 24 0x928692b5b29182919261617021306120321060a82198829680969286a8949874b1749174907482719071807187417031)) = box8434_5_gram4_run0 := by decide +kernel

private theorem box8434_5_gram4_run : box8434_5_gram3_left.bind (run row8434Orientation.signs 24 0x928692b5b29182919261617021306120321060a82198829680969286a8949874b1749174907482719071807187417031) = box8434_5_gram4_run0 :=
  box8434_5_gram4_run0_eq

def box8434_5_gram4 : Tree 12 := .close 24 0x928692b5b29182919261617021306120321060a82198829680969286a8949874b1749174907482719071807187417031
private theorem box8434_5_gram4_checked : box8434_5_gram4.checkToFrom row8434Orientation.signs (fun _ => false) box8434_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box8434_5_gram4_run (by decide +kernel)

private def box8434_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_5_gram3_right.bind (run row8434Orientation.signs 6 0x908690748071607140717031))).map Grid.toRows)
private def box8434_5_gram5_run0 : Option (Grid 12) := box8434_5_gram5_run0Rows.map Grid.ofRows
private theorem box8434_5_gram5_run0_eq : (box8434_5_gram3_right.bind (run row8434Orientation.signs 6 0x908690748071607140717031)) = box8434_5_gram5_run0 := by decide +kernel

private theorem box8434_5_gram5_run : box8434_5_gram3_right.bind (run row8434Orientation.signs 6 0x908690748071607140717031) = box8434_5_gram5_run0 :=
  box8434_5_gram5_run0_eq

def box8434_5_gram5 : Tree 12 := .close 6 0x908690748071607140717031
private theorem box8434_5_gram5_checked : box8434_5_gram5.checkToFrom row8434Orientation.signs (fun _ => false) box8434_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box8434_5_gram5_run (by decide +kernel)

def box8434_5_gram3 : Tree 12 := .split 15 0x60a87296769460747691649176a864a872a861a8b487a894807198418741 1 7 (42774582903833) box8434_5_gram4 box8434_5_gram5
private theorem box8434_5_gram3_checked : box8434_5_gram3.checkToFrom row8434Orientation.signs (fun _ => false) box8434_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box8434_5_gram3_run box8434_5_gram3_left_eq box8434_5_gram3_right_eq box8434_5_gram4_checked box8434_5_gram5_checked

private def box8434_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_5_gram2_right.bind (run row8434Orientation.signs 3 0x769161a89841))).map Grid.toRows)
private def box8434_5_gram6_run0 : Option (Grid 12) := box8434_5_gram6_run0Rows.map Grid.ofRows
private theorem box8434_5_gram6_run0_eq : (box8434_5_gram2_right.bind (run row8434Orientation.signs 3 0x769161a89841)) = box8434_5_gram6_run0 := by decide +kernel

private theorem box8434_5_gram6_run : box8434_5_gram2_right.bind (run row8434Orientation.signs 3 0x769161a89841) = box8434_5_gram6_run0 :=
  box8434_5_gram6_run0_eq

private def box8434_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_5_gram6_run0 0 0 1 7 (42774582903833) false).map Grid.toRows)
private def box8434_5_gram6_left : Option (Grid 12) := box8434_5_gram6_leftRows.map Grid.ofRows
private theorem box8434_5_gram6_left_eq : splitChild? row8434Orientation.signs box8434_5_gram6_run0 0 0 1 7 (42774582903833) false = box8434_5_gram6_left := by decide +kernel

private def box8434_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_5_gram6_run0 0 0 1 7 (42774582903833) true).map Grid.toRows)
private def box8434_5_gram6_right : Option (Grid 12) := box8434_5_gram6_rightRows.map Grid.ofRows
private theorem box8434_5_gram6_right_eq : splitChild? row8434Orientation.signs box8434_5_gram6_run0 0 0 1 7 (42774582903833) true = box8434_5_gram6_right := by decide +kernel

private def box8434_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_5_gram6_left.bind (run row8434Orientation.signs 32 0x70544053506260526591607154a051a0617053b7a07450747054506276916591607154a051a061707540b340b0a550627691659160716170ba74a07476916071407161a8b48791a451a4a8949874a174b07370437691437140718741))).map Grid.toRows)
private def box8434_5_gram7_run0 : Option (Grid 12) := box8434_5_gram7_run0Rows.map Grid.ofRows
private theorem box8434_5_gram7_run0_eq : (box8434_5_gram6_left.bind (run row8434Orientation.signs 32 0x70544053506260526591607154a051a0617053b7a07450747054506276916591607154a051a061707540b340b0a550627691659160716170ba74a07476916071407161a8b48791a451a4a8949874a174b07370437691437140718741)) = box8434_5_gram7_run0 := by decide +kernel

private def box8434_5_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_5_gram7_run0.bind (run row8434Orientation.signs 14 0x70544053506260526591607154a051a0617053b7a074507470545062))).map Grid.toRows)
private def box8434_5_gram7_run32 : Option (Grid 12) := box8434_5_gram7_run32Rows.map Grid.ofRows
private theorem box8434_5_gram7_run32_eq : (box8434_5_gram7_run0.bind (run row8434Orientation.signs 14 0x70544053506260526591607154a051a0617053b7a074507470545062)) = box8434_5_gram7_run32 := by decide +kernel

private theorem box8434_5_gram7_run : box8434_5_gram6_left.bind (run row8434Orientation.signs 46 0x70544053506260526591607154a051a0617053b7a07450747054506276916591607154a051a061707540b340b0a550627691659160716170ba74a07476916071407161a8b48791a451a4a8949874a174b07370437691437140718741) = box8434_5_gram7_run32 :=
  run_from_eq row8434Orientation.signs 32 14 0x70544053506260526591607154a051a0617053b7a07450747054506276916591607154a051a061707540b340b0a550627691659160716170ba74a07476916071407161a8b48791a451a4a8949874a174b07370437691437140718741 box8434_5_gram7_run0_eq (box8434_5_gram7_run32_eq)

def box8434_5_gram7 : Tree 12 := .close 46 0x70544053506260526591607154a051a0617053b7a07450747054506276916591607154a051a061707540b340b0a550627691659160716170ba74a07476916071407161a8b48791a451a4a8949874a174b07370437691437140718741
private theorem box8434_5_gram7_checked : box8434_5_gram7.checkToFrom row8434Orientation.signs (fun _ => false) box8434_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box8434_5_gram7_run (by decide +kernel)

private def box8434_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_5_gram6_right.bind (run row8434Orientation.signs 24 0xa810a097809690869874605250a16591984151a0617061a891a451a4a174a07490745074506280716071407187417031))).map Grid.toRows)
private def box8434_5_gram8_run0 : Option (Grid 12) := box8434_5_gram8_run0Rows.map Grid.ofRows
private theorem box8434_5_gram8_run0_eq : (box8434_5_gram6_right.bind (run row8434Orientation.signs 24 0xa810a097809690869874605250a16591984151a0617061a891a451a4a174a07490745074506280716071407187417031)) = box8434_5_gram8_run0 := by decide +kernel

private theorem box8434_5_gram8_run : box8434_5_gram6_right.bind (run row8434Orientation.signs 24 0xa810a097809690869874605250a16591984151a0617061a891a451a4a174a07490745074506280716071407187417031) = box8434_5_gram8_run0 :=
  box8434_5_gram8_run0_eq

def box8434_5_gram8 : Tree 12 := .close 24 0xa810a097809690869874605250a16591984151a0617061a891a451a4a174a07490745074506280716071407187417031
private theorem box8434_5_gram8_checked : box8434_5_gram8.checkToFrom row8434Orientation.signs (fun _ => false) box8434_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box8434_5_gram8_run (by decide +kernel)

def box8434_5_gram6 : Tree 12 := .split 3 0x769161a89841 1 7 (42774582903833) box8434_5_gram7 box8434_5_gram8
private theorem box8434_5_gram6_checked : box8434_5_gram6.checkToFrom row8434Orientation.signs (fun _ => false) box8434_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box8434_5_gram6_run box8434_5_gram6_left_eq box8434_5_gram6_right_eq box8434_5_gram7_checked box8434_5_gram8_checked

def box8434_5_gram2 : Tree 12 := .split 11 0xa0419041804176a891a4a174a0747043437140717031 1 8 (90935444657984) box8434_5_gram3 box8434_5_gram6
private theorem box8434_5_gram2_checked : box8434_5_gram2.checkToFrom row8434Orientation.signs (fun _ => false) box8434_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box8434_5_gram2_run box8434_5_gram2_left_eq box8434_5_gram2_right_eq box8434_5_gram3_checked box8434_5_gram6_checked

private def box8434_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_5_gram1_right.bind (run row8434Orientation.signs 24 0x90747143807460714071403176a861a8b487a89498744371907198418741904170314031a17491748174b07471434371))).map Grid.toRows)
private def box8434_5_gram9_run0 : Option (Grid 12) := box8434_5_gram9_run0Rows.map Grid.ofRows
private theorem box8434_5_gram9_run0_eq : (box8434_5_gram1_right.bind (run row8434Orientation.signs 24 0x90747143807460714071403176a861a8b487a89498744371907198418741904170314031a17491748174b07471434371)) = box8434_5_gram9_run0 := by decide +kernel

private theorem box8434_5_gram9_run : box8434_5_gram1_right.bind (run row8434Orientation.signs 24 0x90747143807460714071403176a861a8b487a89498744371907198418741904170314031a17491748174b07471434371) = box8434_5_gram9_run0 :=
  box8434_5_gram9_run0_eq

private def box8434_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_5_gram9_run0 0 0 1 8 (105749673620132) false).map Grid.toRows)
private def box8434_5_gram9_left : Option (Grid 12) := box8434_5_gram9_leftRows.map Grid.ofRows
private theorem box8434_5_gram9_left_eq : splitChild? row8434Orientation.signs box8434_5_gram9_run0 0 0 1 8 (105749673620132) false = box8434_5_gram9_left := by decide +kernel

private def box8434_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_5_gram9_run0 0 0 1 8 (105749673620132) true).map Grid.toRows)
private def box8434_5_gram9_right : Option (Grid 12) := box8434_5_gram9_rightRows.map Grid.ofRows
private theorem box8434_5_gram9_right_eq : splitChild? row8434Orientation.signs box8434_5_gram9_run0 0 0 1 8 (105749673620132) true = box8434_5_gram9_right := by decide +kernel

private def box8434_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_5_gram9_left.bind (run row8434Orientation.signs 31 0x80528591829150919281827180719261726151a07290219051b950b961a8b0a8a097a08782969286908691a451a4a894b184a18471849874807187418031))).map Grid.toRows)
private def box8434_5_gram10_run0 : Option (Grid 12) := box8434_5_gram10_run0Rows.map Grid.ofRows
private theorem box8434_5_gram10_run0_eq : (box8434_5_gram9_left.bind (run row8434Orientation.signs 31 0x80528591829150919281827180719261726151a07290219051b950b961a8b0a8a097a08782969286908691a451a4a894b184a18471849874807187418031)) = box8434_5_gram10_run0 := by decide +kernel

private theorem box8434_5_gram10_run : box8434_5_gram9_left.bind (run row8434Orientation.signs 31 0x80528591829150919281827180719261726151a07290219051b950b961a8b0a8a097a08782969286908691a451a4a894b184a18471849874807187418031) = box8434_5_gram10_run0 :=
  box8434_5_gram10_run0_eq

def box8434_5_gram10 : Tree 12 := .close 31 0x80528591829150919281827180719261726151a07290219051b950b961a8b0a8a097a08782969286908691a451a4a894b184a18471849874807187418031
private theorem box8434_5_gram10_checked : box8434_5_gram10.checkToFrom row8434Orientation.signs (fun _ => false) box8434_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box8434_5_gram10_run (by decide +kernel)

private theorem box8434_5_gram11_run : box8434_5_gram9_right.bind (run row8434Orientation.signs 0 0x0) = box8434_5_gram9_right :=
  run_from_zero row8434Orientation.signs 0 box8434_5_gram9_right

private def box8434_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_5_gram9_right 0 0 1 7 (85984445481572) false).map Grid.toRows)
private def box8434_5_gram11_left : Option (Grid 12) := box8434_5_gram11_leftRows.map Grid.ofRows
private theorem box8434_5_gram11_left_eq : splitChild? row8434Orientation.signs box8434_5_gram9_right 0 0 1 7 (85984445481572) false = box8434_5_gram11_left := by decide +kernel

private def box8434_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_5_gram9_right 0 0 1 7 (85984445481572) true).map Grid.toRows)
private def box8434_5_gram11_right : Option (Grid 12) := box8434_5_gram11_rightRows.map Grid.ofRows
private theorem box8434_5_gram11_right_eq : splitChild? row8434Orientation.signs box8434_5_gram9_right 0 0 1 7 (85984445481572) true = box8434_5_gram11_right := by decide +kernel

private def box8434_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_5_gram11_left.bind (run row8434Orientation.signs 18 0x60526591509151a061a860a8a097908691a451a4a8949874a17490745074807187417031))).map Grid.toRows)
private def box8434_5_gram12_run0 : Option (Grid 12) := box8434_5_gram12_run0Rows.map Grid.ofRows
private theorem box8434_5_gram12_run0_eq : (box8434_5_gram11_left.bind (run row8434Orientation.signs 18 0x60526591509151a061a860a8a097908691a451a4a8949874a17490745074807187417031)) = box8434_5_gram12_run0 := by decide +kernel

private theorem box8434_5_gram12_run : box8434_5_gram11_left.bind (run row8434Orientation.signs 18 0x60526591509151a061a860a8a097908691a451a4a8949874a17490745074807187417031) = box8434_5_gram12_run0 :=
  box8434_5_gram12_run0_eq

def box8434_5_gram12 : Tree 12 := .close 18 0x60526591509151a061a860a8a097908691a451a4a8949874a17490745074807187417031
private theorem box8434_5_gram12_checked : box8434_5_gram12.checkToFrom row8434Orientation.signs (fun _ => false) box8434_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box8434_5_gram12_run (by decide +kernel)

private def box8434_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_5_gram11_right.bind (run row8434Orientation.signs 19 0x605265916091509151a061a860a8a097908691a451a4a8949874a17490748071407187417031))).map Grid.toRows)
private def box8434_5_gram13_run0 : Option (Grid 12) := box8434_5_gram13_run0Rows.map Grid.ofRows
private theorem box8434_5_gram13_run0_eq : (box8434_5_gram11_right.bind (run row8434Orientation.signs 19 0x605265916091509151a061a860a8a097908691a451a4a8949874a17490748071407187417031)) = box8434_5_gram13_run0 := by decide +kernel

private theorem box8434_5_gram13_run : box8434_5_gram11_right.bind (run row8434Orientation.signs 19 0x605265916091509151a061a860a8a097908691a451a4a8949874a17490748071407187417031) = box8434_5_gram13_run0 :=
  box8434_5_gram13_run0_eq

def box8434_5_gram13 : Tree 12 := .close 19 0x605265916091509151a061a860a8a097908691a451a4a8949874a17490748071407187417031
private theorem box8434_5_gram13_checked : box8434_5_gram13.checkToFrom row8434Orientation.signs (fun _ => false) box8434_5_gram11_right = true :=
  Tree.checkToFrom_close_eq box8434_5_gram13_run (by decide +kernel)

def box8434_5_gram11 : Tree 12 := .split 0 0x0 1 7 (85984445481572) box8434_5_gram12 box8434_5_gram13
private theorem box8434_5_gram11_checked : box8434_5_gram11.checkToFrom row8434Orientation.signs (fun _ => false) box8434_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box8434_5_gram11_run box8434_5_gram11_left_eq box8434_5_gram11_right_eq box8434_5_gram12_checked box8434_5_gram13_checked

def box8434_5_gram9 : Tree 12 := .split 24 0x90747143807460714071403176a861a8b487a89498744371907198418741904170314031a17491748174b07471434371 1 8 (105749673620132) box8434_5_gram10 box8434_5_gram11
private theorem box8434_5_gram9_checked : box8434_5_gram9.checkToFrom row8434Orientation.signs (fun _ => false) box8434_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box8434_5_gram9_run box8434_5_gram9_left_eq box8434_5_gram9_right_eq box8434_5_gram10_checked box8434_5_gram11_checked

def box8434_5_gram1 : Tree 12 := .split 2 0xa1846184 1 7 (66565611569980) box8434_5_gram2 box8434_5_gram9
private theorem box8434_5_gram1_checked : box8434_5_gram1.checkToFrom row8434Orientation.signs (fun _ => false) box8434_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box8434_5_gram1_run box8434_5_gram1_left_eq box8434_5_gram1_right_eq box8434_5_gram2_checked box8434_5_gram9_checked

private def box8434_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_5_gram0_right.bind (run row8434Orientation.signs 2 0xb1846184))).map Grid.toRows)
private def box8434_5_gram14_run0 : Option (Grid 12) := box8434_5_gram14_run0Rows.map Grid.ofRows
private theorem box8434_5_gram14_run0_eq : (box8434_5_gram0_right.bind (run row8434Orientation.signs 2 0xb1846184)) = box8434_5_gram14_run0 := by decide +kernel

private theorem box8434_5_gram14_run : box8434_5_gram0_right.bind (run row8434Orientation.signs 2 0xb1846184) = box8434_5_gram14_run0 :=
  box8434_5_gram14_run0_eq

private def box8434_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_5_gram14_run0 0 0 1 7 (67779508845100) false).map Grid.toRows)
private def box8434_5_gram14_left : Option (Grid 12) := box8434_5_gram14_leftRows.map Grid.ofRows
private theorem box8434_5_gram14_left_eq : splitChild? row8434Orientation.signs box8434_5_gram14_run0 0 0 1 7 (67779508845100) false = box8434_5_gram14_left := by decide +kernel

private def box8434_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_5_gram14_run0 0 0 1 7 (67779508845100) true).map Grid.toRows)
private def box8434_5_gram14_right : Option (Grid 12) := box8434_5_gram14_rightRows.map Grid.ofRows
private theorem box8434_5_gram14_right_eq : splitChild? row8434Orientation.signs box8434_5_gram14_run0 0 0 1 7 (67779508845100) true = box8434_5_gram14_right := by decide +kernel

private def box8434_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_5_gram14_left.bind (run row8434Orientation.signs 11 0x7691a04161a961a891a451a4a174904176a8a1979174))).map Grid.toRows)
private def box8434_5_gram15_run0 : Option (Grid 12) := box8434_5_gram15_run0Rows.map Grid.ofRows
private theorem box8434_5_gram15_run0_eq : (box8434_5_gram14_left.bind (run row8434Orientation.signs 11 0x7691a04161a961a891a451a4a174904176a8a1979174)) = box8434_5_gram15_run0 := by decide +kernel

private theorem box8434_5_gram15_run : box8434_5_gram14_left.bind (run row8434Orientation.signs 11 0x7691a04161a961a891a451a4a174904176a8a1979174) = box8434_5_gram15_run0 :=
  box8434_5_gram15_run0_eq

private def box8434_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_5_gram15_run0 0 0 1 8 (167648147272734) false).map Grid.toRows)
private def box8434_5_gram15_left : Option (Grid 12) := box8434_5_gram15_leftRows.map Grid.ofRows
private theorem box8434_5_gram15_left_eq : splitChild? row8434Orientation.signs box8434_5_gram15_run0 0 0 1 8 (167648147272734) false = box8434_5_gram15_left := by decide +kernel

private def box8434_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_5_gram15_run0 0 0 1 8 (167648147272734) true).map Grid.toRows)
private def box8434_5_gram15_right : Option (Grid 12) := box8434_5_gram15_rightRows.map Grid.ofRows
private theorem box8434_5_gram15_right_eq : splitChild? row8434Orientation.signs box8434_5_gram15_run0 0 0 1 8 (167648147272734) true = box8434_5_gram15_right := by decide +kernel

private theorem box8434_5_gram16_run : box8434_5_gram15_left.bind (run row8434Orientation.signs 0 0x0) = box8434_5_gram15_left :=
  run_from_zero row8434Orientation.signs 0 box8434_5_gram15_left

private def box8434_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_5_gram15_left 0 0 1 7 (43381531541393) false).map Grid.toRows)
private def box8434_5_gram16_left : Option (Grid 12) := box8434_5_gram16_leftRows.map Grid.ofRows
private theorem box8434_5_gram16_left_eq : splitChild? row8434Orientation.signs box8434_5_gram15_left 0 0 1 7 (43381531541393) false = box8434_5_gram16_left := by decide +kernel

private def box8434_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_5_gram15_left 0 0 1 7 (43381531541393) true).map Grid.toRows)
private def box8434_5_gram16_right : Option (Grid 12) := box8434_5_gram16_rightRows.map Grid.ofRows
private theorem box8434_5_gram16_right_eq : splitChild? row8434Orientation.signs box8434_5_gram15_left 0 0 1 7 (43381531541393) true = box8434_5_gram16_right := by decide +kernel

private def box8434_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_5_gram16_left.bind (run row8434Orientation.signs 23 0xb043b3716071b041617051b9b1877691b9716071b1986184b174a074b487648791a49874a1744371407187417031))).map Grid.toRows)
private def box8434_5_gram17_run0 : Option (Grid 12) := box8434_5_gram17_run0Rows.map Grid.ofRows
private theorem box8434_5_gram17_run0_eq : (box8434_5_gram16_left.bind (run row8434Orientation.signs 23 0xb043b3716071b041617051b9b1877691b9716071b1986184b174a074b487648791a49874a1744371407187417031)) = box8434_5_gram17_run0 := by decide +kernel

private theorem box8434_5_gram17_run : box8434_5_gram16_left.bind (run row8434Orientation.signs 23 0xb043b3716071b041617051b9b1877691b9716071b1986184b174a074b487648791a49874a1744371407187417031) = box8434_5_gram17_run0 :=
  box8434_5_gram17_run0_eq

private def box8434_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_5_gram17_run0 0 0 1 8 (148469971619046) false).map Grid.toRows)
private def box8434_5_gram17_left : Option (Grid 12) := box8434_5_gram17_leftRows.map Grid.ofRows
private theorem box8434_5_gram17_left_eq : splitChild? row8434Orientation.signs box8434_5_gram17_run0 0 0 1 8 (148469971619046) false = box8434_5_gram17_left := by decide +kernel

private def box8434_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_5_gram17_run0 0 0 1 8 (148469971619046) true).map Grid.toRows)
private def box8434_5_gram17_right : Option (Grid 12) := box8434_5_gram17_rightRows.map Grid.ofRows
private theorem box8434_5_gram17_right_eq : splitChild? row8434Orientation.signs box8434_5_gram17_run0 0 0 1 8 (148469971619046) true = box8434_5_gram17_right := by decide +kernel

private def box8434_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_5_gram17_left.bind (run row8434Orientation.signs 22 0xb095907470545062605254a150a175916591b971b071607151b961a8b187b0a5506287b1ba916591b971a841))).map Grid.toRows)
private def box8434_5_gram18_run0 : Option (Grid 12) := box8434_5_gram18_run0Rows.map Grid.ofRows
private theorem box8434_5_gram18_run0_eq : (box8434_5_gram17_left.bind (run row8434Orientation.signs 22 0xb095907470545062605254a150a175916591b971b071607151b961a8b187b0a5506287b1ba916591b971a841)) = box8434_5_gram18_run0 := by decide +kernel

private theorem box8434_5_gram18_run : box8434_5_gram17_left.bind (run row8434Orientation.signs 22 0xb095907470545062605254a150a175916591b971b071607151b961a8b187b0a5506287b1ba916591b971a841) = box8434_5_gram18_run0 :=
  box8434_5_gram18_run0_eq

def box8434_5_gram18 : Tree 12 := .close 22 0xb095907470545062605254a150a175916591b971b071607151b961a8b187b0a5506287b1ba916591b971a841
private theorem box8434_5_gram18_checked : box8434_5_gram18.checkToFrom row8434Orientation.signs (fun _ => false) box8434_5_gram17_left = true :=
  Tree.checkToFrom_close_eq box8434_5_gram18_run (by decide +kernel)

private def box8434_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_5_gram17_right.bind (run row8434Orientation.signs 16 0x605250a16591a0716071703151b971b861a8b198b1846184b971a84198418741))).map Grid.toRows)
private def box8434_5_gram19_run0 : Option (Grid 12) := box8434_5_gram19_run0Rows.map Grid.ofRows
private theorem box8434_5_gram19_run0_eq : (box8434_5_gram17_right.bind (run row8434Orientation.signs 16 0x605250a16591a0716071703151b971b861a8b198b1846184b971a84198418741)) = box8434_5_gram19_run0 := by decide +kernel

private theorem box8434_5_gram19_run : box8434_5_gram17_right.bind (run row8434Orientation.signs 16 0x605250a16591a0716071703151b971b861a8b198b1846184b971a84198418741) = box8434_5_gram19_run0 :=
  box8434_5_gram19_run0_eq

def box8434_5_gram19 : Tree 12 := .close 16 0x605250a16591a0716071703151b971b861a8b198b1846184b971a84198418741
private theorem box8434_5_gram19_checked : box8434_5_gram19.checkToFrom row8434Orientation.signs (fun _ => false) box8434_5_gram17_right = true :=
  Tree.checkToFrom_close_eq box8434_5_gram19_run (by decide +kernel)

def box8434_5_gram17 : Tree 12 := .split 23 0xb043b3716071b041617051b9b1877691b9716071b1986184b174a074b487648791a49874a1744371407187417031 1 8 (148469971619046) box8434_5_gram18 box8434_5_gram19
private theorem box8434_5_gram17_checked : box8434_5_gram17.checkToFrom row8434Orientation.signs (fun _ => false) box8434_5_gram16_left = true :=
  Tree.checkToFrom_split_eq box8434_5_gram17_run box8434_5_gram17_left_eq box8434_5_gram17_right_eq box8434_5_gram18_checked box8434_5_gram19_checked

private def box8434_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_5_gram16_right.bind (run row8434Orientation.signs 25 0x51a0519051705062605250a16591607151a0617061a8506250a176916071a841617061a891a4a174a0749074607440717031))).map Grid.toRows)
private def box8434_5_gram20_run0 : Option (Grid 12) := box8434_5_gram20_run0Rows.map Grid.ofRows
private theorem box8434_5_gram20_run0_eq : (box8434_5_gram16_right.bind (run row8434Orientation.signs 25 0x51a0519051705062605250a16591607151a0617061a8506250a176916071a841617061a891a4a174a0749074607440717031)) = box8434_5_gram20_run0 := by decide +kernel

private theorem box8434_5_gram20_run : box8434_5_gram16_right.bind (run row8434Orientation.signs 25 0x51a0519051705062605250a16591607151a0617061a8506250a176916071a841617061a891a4a174a0749074607440717031) = box8434_5_gram20_run0 :=
  box8434_5_gram20_run0_eq

def box8434_5_gram20 : Tree 12 := .close 25 0x51a0519051705062605250a16591607151a0617061a8506250a176916071a841617061a891a4a174a0749074607440717031
private theorem box8434_5_gram20_checked : box8434_5_gram20.checkToFrom row8434Orientation.signs (fun _ => false) box8434_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box8434_5_gram20_run (by decide +kernel)

def box8434_5_gram16 : Tree 12 := .split 0 0x0 1 7 (43381531541393) box8434_5_gram17 box8434_5_gram20
private theorem box8434_5_gram16_checked : box8434_5_gram16.checkToFrom row8434Orientation.signs (fun _ => false) box8434_5_gram15_left = true :=
  Tree.checkToFrom_split_eq box8434_5_gram16_run box8434_5_gram16_left_eq box8434_5_gram16_right_eq box8434_5_gram17_checked box8434_5_gram20_checked

private def box8434_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_5_gram15_right.bind (run row8434Orientation.signs 11 0x659161747591647151b9b1846174769161a8b4878741))).map Grid.toRows)
private def box8434_5_gram21_run0 : Option (Grid 12) := box8434_5_gram21_run0Rows.map Grid.ofRows
private theorem box8434_5_gram21_run0_eq : (box8434_5_gram15_right.bind (run row8434Orientation.signs 11 0x659161747591647151b9b1846174769161a8b4878741)) = box8434_5_gram21_run0 := by decide +kernel

private theorem box8434_5_gram21_run : box8434_5_gram15_right.bind (run row8434Orientation.signs 11 0x659161747591647151b9b1846174769161a8b4878741) = box8434_5_gram21_run0 :=
  box8434_5_gram21_run0_eq

private def box8434_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_5_gram21_run0 0 0 1 7 (43381531541393) false).map Grid.toRows)
private def box8434_5_gram21_left : Option (Grid 12) := box8434_5_gram21_leftRows.map Grid.ofRows
private theorem box8434_5_gram21_left_eq : splitChild? row8434Orientation.signs box8434_5_gram21_run0 0 0 1 7 (43381531541393) false = box8434_5_gram21_left := by decide +kernel

private def box8434_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_5_gram21_run0 0 0 1 7 (43381531541393) true).map Grid.toRows)
private def box8434_5_gram21_right : Option (Grid 12) := box8434_5_gram21_rightRows.map Grid.ofRows
private theorem box8434_5_gram21_right_eq : splitChild? row8434Orientation.signs box8434_5_gram21_run0 0 0 1 7 (43381531541393) true = box8434_5_gram21_right := by decide +kernel

private def box8434_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_5_gram21_left.bind (run row8434Orientation.signs 10 0xb184b174b471b198b48791a49874b174a1748741))).map Grid.toRows)
private def box8434_5_gram22_run0 : Option (Grid 12) := box8434_5_gram22_run0Rows.map Grid.ofRows
private theorem box8434_5_gram22_run0_eq : (box8434_5_gram21_left.bind (run row8434Orientation.signs 10 0xb184b174b471b198b48791a49874b174a1748741)) = box8434_5_gram22_run0 := by decide +kernel

private theorem box8434_5_gram22_run : box8434_5_gram21_left.bind (run row8434Orientation.signs 10 0xb184b174b471b198b48791a49874b174a1748741) = box8434_5_gram22_run0 :=
  box8434_5_gram22_run0_eq

def box8434_5_gram22 : Tree 12 := .close 10 0xb184b174b471b198b48791a49874b174a1748741
private theorem box8434_5_gram22_checked : box8434_5_gram22.checkToFrom row8434Orientation.signs (fun _ => false) box8434_5_gram21_left = true :=
  Tree.checkToFrom_close_eq box8434_5_gram22_run (by decide +kernel)

private def box8434_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_5_gram21_right.bind (run row8434Orientation.signs 23 0x705454a350626052659154a051a075405340532053b7b374a374a1749174a0746074507450624371607140717031))).map Grid.toRows)
private def box8434_5_gram23_run0 : Option (Grid 12) := box8434_5_gram23_run0Rows.map Grid.ofRows
private theorem box8434_5_gram23_run0_eq : (box8434_5_gram21_right.bind (run row8434Orientation.signs 23 0x705454a350626052659154a051a075405340532053b7b374a374a1749174a0746074507450624371607140717031)) = box8434_5_gram23_run0 := by decide +kernel

private theorem box8434_5_gram23_run : box8434_5_gram21_right.bind (run row8434Orientation.signs 23 0x705454a350626052659154a051a075405340532053b7b374a374a1749174a0746074507450624371607140717031) = box8434_5_gram23_run0 :=
  box8434_5_gram23_run0_eq

def box8434_5_gram23 : Tree 12 := .close 23 0x705454a350626052659154a051a075405340532053b7b374a374a1749174a0746074507450624371607140717031
private theorem box8434_5_gram23_checked : box8434_5_gram23.checkToFrom row8434Orientation.signs (fun _ => false) box8434_5_gram21_right = true :=
  Tree.checkToFrom_close_eq box8434_5_gram23_run (by decide +kernel)

def box8434_5_gram21 : Tree 12 := .split 11 0x659161747591647151b9b1846174769161a8b4878741 1 7 (43381531541393) box8434_5_gram22 box8434_5_gram23
private theorem box8434_5_gram21_checked : box8434_5_gram21.checkToFrom row8434Orientation.signs (fun _ => false) box8434_5_gram15_right = true :=
  Tree.checkToFrom_split_eq box8434_5_gram21_run box8434_5_gram21_left_eq box8434_5_gram21_right_eq box8434_5_gram22_checked box8434_5_gram23_checked

def box8434_5_gram15 : Tree 12 := .split 11 0x7691a04161a961a891a451a4a174904176a8a1979174 1 8 (167648147272734) box8434_5_gram16 box8434_5_gram21
private theorem box8434_5_gram15_checked : box8434_5_gram15.checkToFrom row8434Orientation.signs (fun _ => false) box8434_5_gram14_left = true :=
  Tree.checkToFrom_split_eq box8434_5_gram15_run box8434_5_gram15_left_eq box8434_5_gram15_right_eq box8434_5_gram16_checked box8434_5_gram21_checked

private def box8434_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_5_gram14_right.bind (run row8434Orientation.signs 30 0x6397a09791a451a4a174a0749074507440717031403151b953a9a397a097714343719071937471434371904170314031a19793a4b174917471434371))).map Grid.toRows)
private def box8434_5_gram24_run0 : Option (Grid 12) := box8434_5_gram24_run0Rows.map Grid.ofRows
private theorem box8434_5_gram24_run0_eq : (box8434_5_gram14_right.bind (run row8434Orientation.signs 30 0x6397a09791a451a4a174a0749074507440717031403151b953a9a397a097714343719071937471434371904170314031a19793a4b174917471434371)) = box8434_5_gram24_run0 := by decide +kernel

private theorem box8434_5_gram24_run : box8434_5_gram14_right.bind (run row8434Orientation.signs 30 0x6397a09791a451a4a174a0749074507440717031403151b953a9a397a097714343719071937471434371904170314031a19793a4b174917471434371) = box8434_5_gram24_run0 :=
  box8434_5_gram24_run0_eq

private def box8434_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_5_gram24_run0 0 0 1 8 (167648147272734) false).map Grid.toRows)
private def box8434_5_gram24_left : Option (Grid 12) := box8434_5_gram24_leftRows.map Grid.ofRows
private theorem box8434_5_gram24_left_eq : splitChild? row8434Orientation.signs box8434_5_gram24_run0 0 0 1 8 (167648147272734) false = box8434_5_gram24_left := by decide +kernel

private def box8434_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_5_gram24_run0 0 0 1 8 (167648147272734) true).map Grid.toRows)
private def box8434_5_gram24_right : Option (Grid 12) := box8434_5_gram24_rightRows.map Grid.ofRows
private theorem box8434_5_gram24_right_eq : splitChild? row8434Orientation.signs box8434_5_gram24_run0 0 0 1 8 (167648147272734) true = box8434_5_gram24_right := by decide +kernel

private def box8434_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_5_gram24_left.bind (run row8434Orientation.signs 2 0x769161a8))).map Grid.toRows)
private def box8434_5_gram25_run0 : Option (Grid 12) := box8434_5_gram25_run0Rows.map Grid.ofRows
private theorem box8434_5_gram25_run0_eq : (box8434_5_gram24_left.bind (run row8434Orientation.signs 2 0x769161a8)) = box8434_5_gram25_run0 := by decide +kernel

private theorem box8434_5_gram25_run : box8434_5_gram24_left.bind (run row8434Orientation.signs 2 0x769161a8) = box8434_5_gram25_run0 :=
  box8434_5_gram25_run0_eq

private def box8434_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_5_gram25_run0 0 0 1 8 (148469971619046) false).map Grid.toRows)
private def box8434_5_gram25_left : Option (Grid 12) := box8434_5_gram25_leftRows.map Grid.ofRows
private theorem box8434_5_gram25_left_eq : splitChild? row8434Orientation.signs box8434_5_gram25_run0 0 0 1 8 (148469971619046) false = box8434_5_gram25_left := by decide +kernel

private def box8434_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_5_gram25_run0 0 0 1 8 (148469971619046) true).map Grid.toRows)
private def box8434_5_gram25_right : Option (Grid 12) := box8434_5_gram25_rightRows.map Grid.ofRows
private theorem box8434_5_gram25_right_eq : splitChild? row8434Orientation.signs box8434_5_gram25_run0 0 0 1 8 (148469971619046) true = box8434_5_gram25_right := by decide +kernel

private def box8434_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_5_gram25_left.bind (run row8434Orientation.signs 20 0x5470754054a74075507454a3506260526591607151a075405320506276916591607161a8a89498a1))).map Grid.toRows)
private def box8434_5_gram26_run0 : Option (Grid 12) := box8434_5_gram26_run0Rows.map Grid.ofRows
private theorem box8434_5_gram26_run0_eq : (box8434_5_gram25_left.bind (run row8434Orientation.signs 20 0x5470754054a74075507454a3506260526591607151a075405320506276916591607161a8a89498a1)) = box8434_5_gram26_run0 := by decide +kernel

private theorem box8434_5_gram26_run : box8434_5_gram25_left.bind (run row8434Orientation.signs 20 0x5470754054a74075507454a3506260526591607151a075405320506276916591607161a8a89498a1) = box8434_5_gram26_run0 :=
  box8434_5_gram26_run0_eq

def box8434_5_gram26 : Tree 12 := .close 20 0x5470754054a74075507454a3506260526591607151a075405320506276916591607161a8a89498a1
private theorem box8434_5_gram26_checked : box8434_5_gram26.checkToFrom row8434Orientation.signs (fun _ => false) box8434_5_gram25_left = true :=
  Tree.checkToFrom_close_eq box8434_5_gram26_run (by decide +kernel)

private def box8434_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_5_gram25_right.bind (run row8434Orientation.signs 23 0x5470754054a74075507454a35062659151a07540532050626591607151a0506276916591607151b961a8b184a841))).map Grid.toRows)
private def box8434_5_gram27_run0 : Option (Grid 12) := box8434_5_gram27_run0Rows.map Grid.ofRows
private theorem box8434_5_gram27_run0_eq : (box8434_5_gram25_right.bind (run row8434Orientation.signs 23 0x5470754054a74075507454a35062659151a07540532050626591607151a0506276916591607151b961a8b184a841)) = box8434_5_gram27_run0 := by decide +kernel

private theorem box8434_5_gram27_run : box8434_5_gram25_right.bind (run row8434Orientation.signs 23 0x5470754054a74075507454a35062659151a07540532050626591607151a0506276916591607151b961a8b184a841) = box8434_5_gram27_run0 :=
  box8434_5_gram27_run0_eq

def box8434_5_gram27 : Tree 12 := .close 23 0x5470754054a74075507454a35062659151a07540532050626591607151a0506276916591607151b961a8b184a841
private theorem box8434_5_gram27_checked : box8434_5_gram27.checkToFrom row8434Orientation.signs (fun _ => false) box8434_5_gram25_right = true :=
  Tree.checkToFrom_close_eq box8434_5_gram27_run (by decide +kernel)

def box8434_5_gram25 : Tree 12 := .split 2 0x769161a8 1 8 (148469971619046) box8434_5_gram26 box8434_5_gram27
private theorem box8434_5_gram25_checked : box8434_5_gram25.checkToFrom row8434Orientation.signs (fun _ => false) box8434_5_gram24_left = true :=
  Tree.checkToFrom_split_eq box8434_5_gram25_run box8434_5_gram25_left_eq box8434_5_gram25_right_eq box8434_5_gram26_checked box8434_5_gram27_checked

private def box8434_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_5_gram24_right.bind (run row8434Orientation.signs 2 0x51b9b184))).map Grid.toRows)
private def box8434_5_gram28_run0 : Option (Grid 12) := box8434_5_gram28_run0Rows.map Grid.ofRows
private theorem box8434_5_gram28_run0_eq : (box8434_5_gram24_right.bind (run row8434Orientation.signs 2 0x51b9b184)) = box8434_5_gram28_run0 := by decide +kernel

private theorem box8434_5_gram28_run : box8434_5_gram24_right.bind (run row8434Orientation.signs 2 0x51b9b184) = box8434_5_gram28_run0 :=
  box8434_5_gram28_run0_eq

private def box8434_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_5_gram28_run0 0 0 1 8 (186826322926422) false).map Grid.toRows)
private def box8434_5_gram28_left : Option (Grid 12) := box8434_5_gram28_leftRows.map Grid.ofRows
private theorem box8434_5_gram28_left_eq : splitChild? row8434Orientation.signs box8434_5_gram28_run0 0 0 1 8 (186826322926422) false = box8434_5_gram28_left := by decide +kernel

private def box8434_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_5_gram28_run0 0 0 1 8 (186826322926422) true).map Grid.toRows)
private def box8434_5_gram28_right : Option (Grid 12) := box8434_5_gram28_rightRows.map Grid.ofRows
private theorem box8434_5_gram28_right_eq : splitChild? row8434Orientation.signs box8434_5_gram28_run0 0 0 1 8 (186826322926422) true = box8434_5_gram28_right := by decide +kernel

private def box8434_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_5_gram28_left.bind (run row8434Orientation.signs 3 0x7691659161a8))).map Grid.toRows)
private def box8434_5_gram29_run0 : Option (Grid 12) := box8434_5_gram29_run0Rows.map Grid.ofRows
private theorem box8434_5_gram29_run0_eq : (box8434_5_gram28_left.bind (run row8434Orientation.signs 3 0x7691659161a8)) = box8434_5_gram29_run0 := by decide +kernel

private theorem box8434_5_gram29_run : box8434_5_gram28_left.bind (run row8434Orientation.signs 3 0x7691659161a8) = box8434_5_gram29_run0 :=
  box8434_5_gram29_run0_eq

private def box8434_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_5_gram29_run0 0 0 1 7 (86422953186425) false).map Grid.toRows)
private def box8434_5_gram29_left : Option (Grid 12) := box8434_5_gram29_leftRows.map Grid.ofRows
private theorem box8434_5_gram29_left_eq : splitChild? row8434Orientation.signs box8434_5_gram29_run0 0 0 1 7 (86422953186425) false = box8434_5_gram29_left := by decide +kernel

private def box8434_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_5_gram29_run0 0 0 1 7 (86422953186425) true).map Grid.toRows)
private def box8434_5_gram29_right : Option (Grid 12) := box8434_5_gram29_rightRows.map Grid.ofRows
private theorem box8434_5_gram29_right_eq : splitChild? row8434Orientation.signs box8434_5_gram29_run0 0 0 1 7 (86422953186425) true = box8434_5_gram29_right := by decide +kernel

private def box8434_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_5_gram29_left.bind (run row8434Orientation.signs 13 0x60526591509151a091a451a4a174a07490745062607140717031))).map Grid.toRows)
private def box8434_5_gram30_run0 : Option (Grid 12) := box8434_5_gram30_run0Rows.map Grid.ofRows
private theorem box8434_5_gram30_run0_eq : (box8434_5_gram29_left.bind (run row8434Orientation.signs 13 0x60526591509151a091a451a4a174a07490745062607140717031)) = box8434_5_gram30_run0 := by decide +kernel

private theorem box8434_5_gram30_run : box8434_5_gram29_left.bind (run row8434Orientation.signs 13 0x60526591509151a091a451a4a174a07490745062607140717031) = box8434_5_gram30_run0 :=
  box8434_5_gram30_run0_eq

def box8434_5_gram30 : Tree 12 := .close 13 0x60526591509151a091a451a4a174a07490745062607140717031
private theorem box8434_5_gram30_checked : box8434_5_gram30.checkToFrom row8434Orientation.signs (fun _ => false) box8434_5_gram29_left = true :=
  Tree.checkToFrom_close_eq box8434_5_gram30_run (by decide +kernel)

private def box8434_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_5_gram29_right.bind (run row8434Orientation.signs 14 0x605265916091509151a061a8a09791a451a4a1747143437190717031))).map Grid.toRows)
private def box8434_5_gram31_run0 : Option (Grid 12) := box8434_5_gram31_run0Rows.map Grid.ofRows
private theorem box8434_5_gram31_run0_eq : (box8434_5_gram29_right.bind (run row8434Orientation.signs 14 0x605265916091509151a061a8a09791a451a4a1747143437190717031)) = box8434_5_gram31_run0 := by decide +kernel

private theorem box8434_5_gram31_run : box8434_5_gram29_right.bind (run row8434Orientation.signs 14 0x605265916091509151a061a8a09791a451a4a1747143437190717031) = box8434_5_gram31_run0 :=
  box8434_5_gram31_run0_eq

def box8434_5_gram31 : Tree 12 := .close 14 0x605265916091509151a061a8a09791a451a4a1747143437190717031
private theorem box8434_5_gram31_checked : box8434_5_gram31.checkToFrom row8434Orientation.signs (fun _ => false) box8434_5_gram29_right = true :=
  Tree.checkToFrom_close_eq box8434_5_gram31_run (by decide +kernel)

def box8434_5_gram29 : Tree 12 := .split 3 0x7691659161a8 1 7 (86422953186425) box8434_5_gram30 box8434_5_gram31
private theorem box8434_5_gram29_checked : box8434_5_gram29.checkToFrom row8434Orientation.signs (fun _ => false) box8434_5_gram28_left = true :=
  Tree.checkToFrom_split_eq box8434_5_gram29_run box8434_5_gram29_left_eq box8434_5_gram29_right_eq box8434_5_gram30_checked box8434_5_gram31_checked

private def box8434_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_5_gram28_right.bind (run row8434Orientation.signs 5 0x83a661a8648787418341))).map Grid.toRows)
private def box8434_5_gram32_run0 : Option (Grid 12) := box8434_5_gram32_run0Rows.map Grid.ofRows
private theorem box8434_5_gram32_run0_eq : (box8434_5_gram28_right.bind (run row8434Orientation.signs 5 0x83a661a8648787418341)) = box8434_5_gram32_run0 := by decide +kernel

private theorem box8434_5_gram32_run : box8434_5_gram28_right.bind (run row8434Orientation.signs 5 0x83a661a8648787418341) = box8434_5_gram32_run0 :=
  box8434_5_gram32_run0_eq

private def box8434_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_5_gram32_run0 0 0 1 7 (86422953186425) false).map Grid.toRows)
private def box8434_5_gram32_left : Option (Grid 12) := box8434_5_gram32_leftRows.map Grid.ofRows
private theorem box8434_5_gram32_left_eq : splitChild? row8434Orientation.signs box8434_5_gram32_run0 0 0 1 7 (86422953186425) false = box8434_5_gram32_left := by decide +kernel

private def box8434_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_5_gram32_run0 0 0 1 7 (86422953186425) true).map Grid.toRows)
private def box8434_5_gram32_right : Option (Grid 12) := box8434_5_gram32_rightRows.map Grid.ofRows
private theorem box8434_5_gram32_right_eq : splitChild? row8434Orientation.signs box8434_5_gram32_run0 0 0 1 7 (86422953186425) true = box8434_5_gram32_right := by decide +kernel

private def box8434_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_5_gram32_left.bind (run row8434Orientation.signs 26 0x4053504353625062605254a1659151a053b953a963a8b38791a451a493746374a1746174a0746074769183714371407187417031))).map Grid.toRows)
private def box8434_5_gram33_run0 : Option (Grid 12) := box8434_5_gram33_run0Rows.map Grid.ofRows
private theorem box8434_5_gram33_run0_eq : (box8434_5_gram32_left.bind (run row8434Orientation.signs 26 0x4053504353625062605254a1659151a053b953a963a8b38791a451a493746374a1746174a0746074769183714371407187417031)) = box8434_5_gram33_run0 := by decide +kernel

private theorem box8434_5_gram33_run : box8434_5_gram32_left.bind (run row8434Orientation.signs 26 0x4053504353625062605254a1659151a053b953a963a8b38791a451a493746374a1746174a0746074769183714371407187417031) = box8434_5_gram33_run0 :=
  box8434_5_gram33_run0_eq

def box8434_5_gram33 : Tree 12 := .close 26 0x4053504353625062605254a1659151a053b953a963a8b38791a451a493746374a1746174a0746074769183714371407187417031
private theorem box8434_5_gram33_checked : box8434_5_gram33.checkToFrom row8434Orientation.signs (fun _ => false) box8434_5_gram32_left = true :=
  Tree.checkToFrom_close_eq box8434_5_gram33_run (by decide +kernel)

private def box8434_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_5_gram32_right.bind (run row8434Orientation.signs 24 0x705454a353625062759165916091437190714071703151a063a861a8a097a1749174a843714383714371907187417031))).map Grid.toRows)
private def box8434_5_gram34_run0 : Option (Grid 12) := box8434_5_gram34_run0Rows.map Grid.ofRows
private theorem box8434_5_gram34_run0_eq : (box8434_5_gram32_right.bind (run row8434Orientation.signs 24 0x705454a353625062759165916091437190714071703151a063a861a8a097a1749174a843714383714371907187417031)) = box8434_5_gram34_run0 := by decide +kernel

private theorem box8434_5_gram34_run : box8434_5_gram32_right.bind (run row8434Orientation.signs 24 0x705454a353625062759165916091437190714071703151a063a861a8a097a1749174a843714383714371907187417031) = box8434_5_gram34_run0 :=
  box8434_5_gram34_run0_eq

def box8434_5_gram34 : Tree 12 := .close 24 0x705454a353625062759165916091437190714071703151a063a861a8a097a1749174a843714383714371907187417031
private theorem box8434_5_gram34_checked : box8434_5_gram34.checkToFrom row8434Orientation.signs (fun _ => false) box8434_5_gram32_right = true :=
  Tree.checkToFrom_close_eq box8434_5_gram34_run (by decide +kernel)

def box8434_5_gram32 : Tree 12 := .split 5 0x83a661a8648787418341 1 7 (86422953186425) box8434_5_gram33 box8434_5_gram34
private theorem box8434_5_gram32_checked : box8434_5_gram32.checkToFrom row8434Orientation.signs (fun _ => false) box8434_5_gram28_right = true :=
  Tree.checkToFrom_split_eq box8434_5_gram32_run box8434_5_gram32_left_eq box8434_5_gram32_right_eq box8434_5_gram33_checked box8434_5_gram34_checked

def box8434_5_gram28 : Tree 12 := .split 2 0x51b9b184 1 8 (186826322926422) box8434_5_gram29 box8434_5_gram32
private theorem box8434_5_gram28_checked : box8434_5_gram28.checkToFrom row8434Orientation.signs (fun _ => false) box8434_5_gram24_right = true :=
  Tree.checkToFrom_split_eq box8434_5_gram28_run box8434_5_gram28_left_eq box8434_5_gram28_right_eq box8434_5_gram29_checked box8434_5_gram32_checked

def box8434_5_gram24 : Tree 12 := .split 30 0x6397a09791a451a4a174a0749074507440717031403151b953a9a397a097714343719071937471434371904170314031a19793a4b174917471434371 1 8 (167648147272734) box8434_5_gram25 box8434_5_gram28
private theorem box8434_5_gram24_checked : box8434_5_gram24.checkToFrom row8434Orientation.signs (fun _ => false) box8434_5_gram14_right = true :=
  Tree.checkToFrom_split_eq box8434_5_gram24_run box8434_5_gram24_left_eq box8434_5_gram24_right_eq box8434_5_gram25_checked box8434_5_gram28_checked

def box8434_5_gram14 : Tree 12 := .split 2 0xb1846184 1 7 (67779508845100) box8434_5_gram15 box8434_5_gram24
private theorem box8434_5_gram14_checked : box8434_5_gram14.checkToFrom row8434Orientation.signs (fun _ => false) box8434_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box8434_5_gram14_run box8434_5_gram14_left_eq box8434_5_gram14_right_eq box8434_5_gram15_checked box8434_5_gram24_checked

def box8434_5_gram0 : Tree 12 := .split 18 0x213032102130321021303210403121307143437154b964a887a6ba9575b4987481748074 1 8 (129291795965359) box8434_5_gram1 box8434_5_gram14
private theorem box8434_5_gram0_checked : box8434_5_gram0.checkToFrom row8434Orientation.signs (fun _ => false) box8434_5_start = true :=
  Tree.checkToFrom_split_eq box8434_5_gram0_run box8434_5_gram0_left_eq box8434_5_gram0_right_eq box8434_5_gram1_checked box8434_5_gram14_checked

def box8434_5 : CoherenceTree 12 := .box box8434_5_gram0

theorem box8434_5_checked : box8434_5.withAngles row8434Pattern row8434Orientation.signs row8434Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8434Pattern) (s := row8434Orientation.signs) (cuts := row8434Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box8434_5_gram0)
    box8434_5_start_eq box8434_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
