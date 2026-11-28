module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8434 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8434_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8434Pattern row8434Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box8434_11_start : Option (Grid 12) := box8434_11_startRows.map Grid.ofRows
private theorem box8434_11_start_eq : (some (angleStart row8434Pattern row8434Cuts (207851678114774, 208221114021707))) = box8434_11_start := by decide +kernel

private def box8434_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_11_start.bind (run row8434Orientation.signs 16 0x403121303210714343712130321054b9648787a6ba9575b49874b37481742130))).map Grid.toRows)
private def box8434_11_gram0_run0 : Option (Grid 12) := box8434_11_gram0_run0Rows.map Grid.ofRows
private theorem box8434_11_gram0_run0_eq : (box8434_11_start.bind (run row8434Orientation.signs 16 0x403121303210714343712130321054b9648787a6ba9575b49874b37481742130)) = box8434_11_gram0_run0 := by decide +kernel

private theorem box8434_11_gram0_run : box8434_11_start.bind (run row8434Orientation.signs 16 0x403121303210714343712130321054b9648787a6ba9575b49874b37481742130) = box8434_11_gram0_run0 :=
  box8434_11_gram0_run0_eq

private def box8434_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_11_gram0_run0 0 0 1 8 (140148735161584) false).map Grid.toRows)
private def box8434_11_gram0_left : Option (Grid 12) := box8434_11_gram0_leftRows.map Grid.ofRows
private theorem box8434_11_gram0_left_eq : splitChild? row8434Orientation.signs box8434_11_gram0_run0 0 0 1 8 (140148735161584) false = box8434_11_gram0_left := by decide +kernel

private def box8434_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_11_gram0_run0 0 0 1 8 (140148735161584) true).map Grid.toRows)
private def box8434_11_gram0_right : Option (Grid 12) := box8434_11_gram0_rightRows.map Grid.ofRows
private theorem box8434_11_gram0_right_eq : splitChild? row8434Orientation.signs box8434_11_gram0_run0 0 0 1 8 (140148735161584) true = box8434_11_gram0_right := by decide +kernel

private def box8434_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_11_gram0_left.bind (run row8434Orientation.signs 2 0xa1846184))).map Grid.toRows)
private def box8434_11_gram1_run0 : Option (Grid 12) := box8434_11_gram1_run0Rows.map Grid.ofRows
private theorem box8434_11_gram1_run0_eq : (box8434_11_gram0_left.bind (run row8434Orientation.signs 2 0xa1846184)) = box8434_11_gram1_run0 := by decide +kernel

private theorem box8434_11_gram1_run : box8434_11_gram0_left.bind (run row8434Orientation.signs 2 0xa1846184) = box8434_11_gram1_run0 :=
  box8434_11_gram1_run0_eq

private def box8434_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_11_gram1_run0 0 0 1 7 (65053039339507) false).map Grid.toRows)
private def box8434_11_gram1_left : Option (Grid 12) := box8434_11_gram1_leftRows.map Grid.ofRows
private theorem box8434_11_gram1_left_eq : splitChild? row8434Orientation.signs box8434_11_gram1_run0 0 0 1 7 (65053039339507) false = box8434_11_gram1_left := by decide +kernel

private def box8434_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_11_gram1_run0 0 0 1 7 (65053039339507) true).map Grid.toRows)
private def box8434_11_gram1_right : Option (Grid 12) := box8434_11_gram1_rightRows.map Grid.ofRows
private theorem box8434_11_gram1_right_eq : splitChild? row8434Orientation.signs box8434_11_gram1_run0 0 0 1 7 (65053039339507) true = box8434_11_gram1_right := by decide +kernel

private def box8434_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_11_gram1_left.bind (run row8434Orientation.signs 7 0xa041904191a451a4a17440717031))).map Grid.toRows)
private def box8434_11_gram2_run0 : Option (Grid 12) := box8434_11_gram2_run0Rows.map Grid.ofRows
private theorem box8434_11_gram2_run0_eq : (box8434_11_gram1_left.bind (run row8434Orientation.signs 7 0xa041904191a451a4a17440717031)) = box8434_11_gram2_run0 := by decide +kernel

private theorem box8434_11_gram2_run : box8434_11_gram1_left.bind (run row8434Orientation.signs 7 0xa041904191a451a4a17440717031) = box8434_11_gram2_run0 :=
  box8434_11_gram2_run0_eq

private def box8434_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_11_gram2_run0 0 0 1 8 (106112545731522) false).map Grid.toRows)
private def box8434_11_gram2_left : Option (Grid 12) := box8434_11_gram2_leftRows.map Grid.ofRows
private theorem box8434_11_gram2_left_eq : splitChild? row8434Orientation.signs box8434_11_gram2_run0 0 0 1 8 (106112545731522) false = box8434_11_gram2_left := by decide +kernel

private def box8434_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_11_gram2_run0 0 0 1 8 (106112545731522) true).map Grid.toRows)
private def box8434_11_gram2_right : Option (Grid 12) := box8434_11_gram2_rightRows.map Grid.ofRows
private theorem box8434_11_gram2_right_eq : splitChild? row8434Orientation.signs box8434_11_gram2_run0 0 0 1 8 (106112545731522) true = box8434_11_gram2_right := by decide +kernel

private def box8434_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_11_gram2_left.bind (run row8434Orientation.signs 6 0x7296769172a861a8a8949841))).map Grid.toRows)
private def box8434_11_gram3_run0 : Option (Grid 12) := box8434_11_gram3_run0Rows.map Grid.ofRows
private theorem box8434_11_gram3_run0_eq : (box8434_11_gram2_left.bind (run row8434Orientation.signs 6 0x7296769172a861a8a8949841)) = box8434_11_gram3_run0 := by decide +kernel

private theorem box8434_11_gram3_run : box8434_11_gram2_left.bind (run row8434Orientation.signs 6 0x7296769172a861a8a8949841) = box8434_11_gram3_run0 :=
  box8434_11_gram3_run0_eq

private def box8434_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_11_gram3_run0 0 0 1 7 (45274504872302) false).map Grid.toRows)
private def box8434_11_gram3_left : Option (Grid 12) := box8434_11_gram3_leftRows.map Grid.ofRows
private theorem box8434_11_gram3_left_eq : splitChild? row8434Orientation.signs box8434_11_gram3_run0 0 0 1 7 (45274504872302) false = box8434_11_gram3_left := by decide +kernel

private def box8434_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_11_gram3_run0 0 0 1 7 (45274504872302) true).map Grid.toRows)
private def box8434_11_gram3_right : Option (Grid 12) := box8434_11_gram3_rightRows.map Grid.ofRows
private theorem box8434_11_gram3_right_eq : splitChild? row8434Orientation.signs box8434_11_gram3_run0 0 0 1 7 (45274504872302) true = box8434_11_gram3_right := by decide +kernel

private def box8434_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_11_gram3_left.bind (run row8434Orientation.signs 24 0x928692b5b2918291926161702130321021989286b17476918291607161a8b4878296928691a49874a174827187417031))).map Grid.toRows)
private def box8434_11_gram4_run0 : Option (Grid 12) := box8434_11_gram4_run0Rows.map Grid.ofRows
private theorem box8434_11_gram4_run0_eq : (box8434_11_gram3_left.bind (run row8434Orientation.signs 24 0x928692b5b2918291926161702130321021989286b17476918291607161a8b4878296928691a49874a174827187417031)) = box8434_11_gram4_run0 := by decide +kernel

private theorem box8434_11_gram4_run : box8434_11_gram3_left.bind (run row8434Orientation.signs 24 0x928692b5b2918291926161702130321021989286b17476918291607161a8b4878296928691a49874a174827187417031) = box8434_11_gram4_run0 :=
  box8434_11_gram4_run0_eq

def box8434_11_gram4 : Tree 12 := .close 24 0x928692b5b2918291926161702130321021989286b17476918291607161a8b4878296928691a49874a174827187417031
private theorem box8434_11_gram4_checked : box8434_11_gram4.checkToFrom row8434Orientation.signs (fun _ => false) box8434_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box8434_11_gram4_run (by decide +kernel)

private def box8434_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_11_gram3_right.bind (run row8434Orientation.signs 9 0x409790869874907480716071407187417031))).map Grid.toRows)
private def box8434_11_gram5_run0 : Option (Grid 12) := box8434_11_gram5_run0Rows.map Grid.ofRows
private theorem box8434_11_gram5_run0_eq : (box8434_11_gram3_right.bind (run row8434Orientation.signs 9 0x409790869874907480716071407187417031)) = box8434_11_gram5_run0 := by decide +kernel

private theorem box8434_11_gram5_run : box8434_11_gram3_right.bind (run row8434Orientation.signs 9 0x409790869874907480716071407187417031) = box8434_11_gram5_run0 :=
  box8434_11_gram5_run0_eq

def box8434_11_gram5 : Tree 12 := .close 9 0x409790869874907480716071407187417031
private theorem box8434_11_gram5_checked : box8434_11_gram5.checkToFrom row8434Orientation.signs (fun _ => false) box8434_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box8434_11_gram5_run (by decide +kernel)

def box8434_11_gram3 : Tree 12 := .split 6 0x7296769172a861a8a8949841 1 7 (45274504872302) box8434_11_gram4 box8434_11_gram5
private theorem box8434_11_gram3_checked : box8434_11_gram3.checkToFrom row8434Orientation.signs (fun _ => false) box8434_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box8434_11_gram3_run box8434_11_gram3_left_eq box8434_11_gram3_right_eq box8434_11_gram4_checked box8434_11_gram5_checked

private def box8434_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_11_gram2_right.bind (run row8434Orientation.signs 4 0x769161a8a8949841))).map Grid.toRows)
private def box8434_11_gram6_run0 : Option (Grid 12) := box8434_11_gram6_run0Rows.map Grid.ofRows
private theorem box8434_11_gram6_run0_eq : (box8434_11_gram2_right.bind (run row8434Orientation.signs 4 0x769161a8a8949841)) = box8434_11_gram6_run0 := by decide +kernel

private theorem box8434_11_gram6_run : box8434_11_gram2_right.bind (run row8434Orientation.signs 4 0x769161a8a8949841) = box8434_11_gram6_run0 :=
  box8434_11_gram6_run0_eq

private def box8434_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_11_gram6_run0 0 0 1 7 (45274504872302) false).map Grid.toRows)
private def box8434_11_gram6_left : Option (Grid 12) := box8434_11_gram6_leftRows.map Grid.ofRows
private theorem box8434_11_gram6_left_eq : splitChild? row8434Orientation.signs box8434_11_gram6_run0 0 0 1 7 (45274504872302) false = box8434_11_gram6_left := by decide +kernel

private def box8434_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_11_gram6_run0 0 0 1 7 (45274504872302) true).map Grid.toRows)
private def box8434_11_gram6_right : Option (Grid 12) := box8434_11_gram6_rightRows.map Grid.ofRows
private theorem box8434_11_gram6_right_eq : splitChild? row8434Orientation.signs box8434_11_gram6_run0 0 0 1 7 (45274504872302) true = box8434_11_gram6_right := by decide +kernel

private def box8434_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_11_gram6_left.bind (run row8434Orientation.signs 19 0x76916071617076916170834191a451a4a174a0749074b0737043837143716071407187417031))).map Grid.toRows)
private def box8434_11_gram7_run0 : Option (Grid 12) := box8434_11_gram7_run0Rows.map Grid.ofRows
private theorem box8434_11_gram7_run0_eq : (box8434_11_gram6_left.bind (run row8434Orientation.signs 19 0x76916071617076916170834191a451a4a174a0749074b0737043837143716071407187417031)) = box8434_11_gram7_run0 := by decide +kernel

private theorem box8434_11_gram7_run : box8434_11_gram6_left.bind (run row8434Orientation.signs 19 0x76916071617076916170834191a451a4a174a0749074b0737043837143716071407187417031) = box8434_11_gram7_run0 :=
  box8434_11_gram7_run0_eq

private def box8434_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_11_gram7_run0 0 0 1 8 (123130640446553) false).map Grid.toRows)
private def box8434_11_gram7_left : Option (Grid 12) := box8434_11_gram7_leftRows.map Grid.ofRows
private theorem box8434_11_gram7_left_eq : splitChild? row8434Orientation.signs box8434_11_gram7_run0 0 0 1 8 (123130640446553) false = box8434_11_gram7_left := by decide +kernel

private def box8434_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_11_gram7_run0 0 0 1 8 (123130640446553) true).map Grid.toRows)
private def box8434_11_gram7_right : Option (Grid 12) := box8434_11_gram7_rightRows.map Grid.ofRows
private theorem box8434_11_gram7_right_eq : splitChild? row8434Orientation.signs box8434_11_gram7_run0 0 0 1 8 (123130640446553) true = box8434_11_gram7_right := by decide +kernel

private def box8434_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_11_gram7_left.bind (run row8434Orientation.signs 32 0xb09590747054b0735062605270b16591b9716071407175b054a051a0b17061707540b34050b990b570b5b095a07490747054506276916591b971b07154a051a061707540652051b950b9b0a5b174b074b0435062769165916071617061a8b487a89498747691607187416170))).map Grid.toRows)
private def box8434_11_gram8_run0 : Option (Grid 12) := box8434_11_gram8_run0Rows.map Grid.ofRows
private theorem box8434_11_gram8_run0_eq : (box8434_11_gram7_left.bind (run row8434Orientation.signs 32 0xb09590747054b0735062605270b16591b9716071407175b054a051a0b17061707540b34050b990b570b5b095a07490747054506276916591b971b07154a051a061707540652051b950b9b0a5b174b074b0435062769165916071617061a8b487a89498747691607187416170)) = box8434_11_gram8_run0 := by decide +kernel

private def box8434_11_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_11_gram8_run0.bind (run row8434Orientation.signs 22 0xb09590747054b0735062605270b16591b9716071407175b054a051a0b17061707540b34050b990b570b5b095))).map Grid.toRows)
private def box8434_11_gram8_run32 : Option (Grid 12) := box8434_11_gram8_run32Rows.map Grid.ofRows
private theorem box8434_11_gram8_run32_eq : (box8434_11_gram8_run0.bind (run row8434Orientation.signs 22 0xb09590747054b0735062605270b16591b9716071407175b054a051a0b17061707540b34050b990b570b5b095)) = box8434_11_gram8_run32 := by decide +kernel

private theorem box8434_11_gram8_run : box8434_11_gram7_left.bind (run row8434Orientation.signs 54 0xb09590747054b0735062605270b16591b9716071407175b054a051a0b17061707540b34050b990b570b5b095a07490747054506276916591b971b07154a051a061707540652051b950b9b0a5b174b074b0435062769165916071617061a8b487a89498747691607187416170) = box8434_11_gram8_run32 :=
  run_from_eq row8434Orientation.signs 32 22 0xb09590747054b0735062605270b16591b9716071407175b054a051a0b17061707540b34050b990b570b5b095a07490747054506276916591b971b07154a051a061707540652051b950b9b0a5b174b074b0435062769165916071617061a8b487a89498747691607187416170 box8434_11_gram8_run0_eq (box8434_11_gram8_run32_eq)

def box8434_11_gram8 : Tree 12 := .close 54 0xb09590747054b0735062605270b16591b9716071407175b054a051a0b17061707540b34050b990b570b5b095a07490747054506276916591b971b07154a051a061707540652051b950b9b0a5b174b074b0435062769165916071617061a8b487a89498747691607187416170
private theorem box8434_11_gram8_checked : box8434_11_gram8.checkToFrom row8434Orientation.signs (fun _ => false) box8434_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box8434_11_gram8_run (by decide +kernel)

private def box8434_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_11_gram7_right.bind (run row8434Orientation.signs 21 0x10b880b7b0a5ba745062605250a1ba916591b071607151b9b187b174b074769161a8b487a84187418031))).map Grid.toRows)
private def box8434_11_gram9_run0 : Option (Grid 12) := box8434_11_gram9_run0Rows.map Grid.ofRows
private theorem box8434_11_gram9_run0_eq : (box8434_11_gram7_right.bind (run row8434Orientation.signs 21 0x10b880b7b0a5ba745062605250a1ba916591b071607151b9b187b174b074769161a8b487a84187418031)) = box8434_11_gram9_run0 := by decide +kernel

private theorem box8434_11_gram9_run : box8434_11_gram7_right.bind (run row8434Orientation.signs 21 0x10b880b7b0a5ba745062605250a1ba916591b071607151b9b187b174b074769161a8b487a84187418031) = box8434_11_gram9_run0 :=
  box8434_11_gram9_run0_eq

def box8434_11_gram9 : Tree 12 := .close 21 0x10b880b7b0a5ba745062605250a1ba916591b071607151b9b187b174b074769161a8b487a84187418031
private theorem box8434_11_gram9_checked : box8434_11_gram9.checkToFrom row8434Orientation.signs (fun _ => false) box8434_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box8434_11_gram9_run (by decide +kernel)

def box8434_11_gram7 : Tree 12 := .split 19 0x76916071617076916170834191a451a4a174a0749074b0737043837143716071407187417031 1 8 (123130640446553) box8434_11_gram8 box8434_11_gram9
private theorem box8434_11_gram7_checked : box8434_11_gram7.checkToFrom row8434Orientation.signs (fun _ => false) box8434_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box8434_11_gram7_run box8434_11_gram7_left_eq box8434_11_gram7_right_eq box8434_11_gram8_checked box8434_11_gram9_checked

private def box8434_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_11_gram6_right.bind (run row8434Orientation.signs 25 0x605265915091607151a06170506276916591607151a0617061a891a4a8949874a174a0749074507450626071407187417031))).map Grid.toRows)
private def box8434_11_gram10_run0 : Option (Grid 12) := box8434_11_gram10_run0Rows.map Grid.ofRows
private theorem box8434_11_gram10_run0_eq : (box8434_11_gram6_right.bind (run row8434Orientation.signs 25 0x605265915091607151a06170506276916591607151a0617061a891a4a8949874a174a0749074507450626071407187417031)) = box8434_11_gram10_run0 := by decide +kernel

private theorem box8434_11_gram10_run : box8434_11_gram6_right.bind (run row8434Orientation.signs 25 0x605265915091607151a06170506276916591607151a0617061a891a4a8949874a174a0749074507450626071407187417031) = box8434_11_gram10_run0 :=
  box8434_11_gram10_run0_eq

def box8434_11_gram10 : Tree 12 := .close 25 0x605265915091607151a06170506276916591607151a0617061a891a4a8949874a174a0749074507450626071407187417031
private theorem box8434_11_gram10_checked : box8434_11_gram10.checkToFrom row8434Orientation.signs (fun _ => false) box8434_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box8434_11_gram10_run (by decide +kernel)

def box8434_11_gram6 : Tree 12 := .split 4 0x769161a8a8949841 1 7 (45274504872302) box8434_11_gram7 box8434_11_gram10
private theorem box8434_11_gram6_checked : box8434_11_gram6.checkToFrom row8434Orientation.signs (fun _ => false) box8434_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box8434_11_gram6_run box8434_11_gram6_left_eq box8434_11_gram6_right_eq box8434_11_gram7_checked box8434_11_gram10_checked

def box8434_11_gram2 : Tree 12 := .split 7 0xa041904191a451a4a17440717031 1 8 (106112545731522) box8434_11_gram3 box8434_11_gram6
private theorem box8434_11_gram2_checked : box8434_11_gram2.checkToFrom row8434Orientation.signs (fun _ => false) box8434_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box8434_11_gram2_run box8434_11_gram2_left_eq box8434_11_gram2_right_eq box8434_11_gram3_checked box8434_11_gram6_checked

private def box8434_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_11_gram1_right.bind (run row8434Orientation.signs 22 0x4031a09791a4a8949874a17471434371907171434371714398a14371874190417031a1749174817471434371))).map Grid.toRows)
private def box8434_11_gram11_run0 : Option (Grid 12) := box8434_11_gram11_run0Rows.map Grid.ofRows
private theorem box8434_11_gram11_run0_eq : (box8434_11_gram1_right.bind (run row8434Orientation.signs 22 0x4031a09791a4a8949874a17471434371907171434371714398a14371874190417031a1749174817471434371)) = box8434_11_gram11_run0 := by decide +kernel

private theorem box8434_11_gram11_run : box8434_11_gram1_right.bind (run row8434Orientation.signs 22 0x4031a09791a4a8949874a17471434371907171434371714398a14371874190417031a1749174817471434371) = box8434_11_gram11_run0 :=
  box8434_11_gram11_run0_eq

private def box8434_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_11_gram11_run0 0 0 1 8 (120022063115393) false).map Grid.toRows)
private def box8434_11_gram11_left : Option (Grid 12) := box8434_11_gram11_leftRows.map Grid.ofRows
private theorem box8434_11_gram11_left_eq : splitChild? row8434Orientation.signs box8434_11_gram11_run0 0 0 1 8 (120022063115393) false = box8434_11_gram11_left := by decide +kernel

private def box8434_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_11_gram11_run0 0 0 1 8 (120022063115393) true).map Grid.toRows)
private def box8434_11_gram11_right : Option (Grid 12) := box8434_11_gram11_rightRows.map Grid.ofRows
private theorem box8434_11_gram11_right_eq : splitChild? row8434Orientation.signs box8434_11_gram11_run0 0 0 1 8 (120022063115393) true = box8434_11_gram11_right := by decide +kernel

private def box8434_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_11_gram11_left.bind (run row8434Orientation.signs 32 0x928182719261925151a07290219050b9a09782969286908691a451a49874a1749074b043506290718071607140718741703176a861a8b0a8b487b38791a4a894a184718498748371807187418341))).map Grid.toRows)
private def box8434_11_gram12_run0 : Option (Grid 12) := box8434_11_gram12_run0Rows.map Grid.ofRows
private theorem box8434_11_gram12_run0_eq : (box8434_11_gram11_left.bind (run row8434Orientation.signs 32 0x928182719261925151a07290219050b9a09782969286908691a451a49874a1749074b043506290718071607140718741703176a861a8b0a8b487b38791a4a894a184718498748371807187418341)) = box8434_11_gram12_run0 := by decide +kernel

private def box8434_11_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_11_gram12_run0.bind (run row8434Orientation.signs 7 0x928182719261925151a072902190))).map Grid.toRows)
private def box8434_11_gram12_run32 : Option (Grid 12) := box8434_11_gram12_run32Rows.map Grid.ofRows
private theorem box8434_11_gram12_run32_eq : (box8434_11_gram12_run0.bind (run row8434Orientation.signs 7 0x928182719261925151a072902190)) = box8434_11_gram12_run32 := by decide +kernel

private theorem box8434_11_gram12_run : box8434_11_gram11_left.bind (run row8434Orientation.signs 39 0x928182719261925151a07290219050b9a09782969286908691a451a49874a1749074b043506290718071607140718741703176a861a8b0a8b487b38791a4a894a184718498748371807187418341) = box8434_11_gram12_run32 :=
  run_from_eq row8434Orientation.signs 32 7 0x928182719261925151a07290219050b9a09782969286908691a451a49874a1749074b043506290718071607140718741703176a861a8b0a8b487b38791a4a894a184718498748371807187418341 box8434_11_gram12_run0_eq (box8434_11_gram12_run32_eq)

def box8434_11_gram12 : Tree 12 := .close 39 0x928182719261925151a07290219050b9a09782969286908691a451a49874a1749074b043506290718071607140718741703176a861a8b0a8b487b38791a4a894a184718498748371807187418341
private theorem box8434_11_gram12_checked : box8434_11_gram12.checkToFrom row8434Orientation.signs (fun _ => false) box8434_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box8434_11_gram12_run (by decide +kernel)

private def box8434_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_11_gram11_right.bind (run row8434Orientation.signs 3 0xb073769161a8))).map Grid.toRows)
private def box8434_11_gram13_run0 : Option (Grid 12) := box8434_11_gram13_run0Rows.map Grid.ofRows
private theorem box8434_11_gram13_run0_eq : (box8434_11_gram11_right.bind (run row8434Orientation.signs 3 0xb073769161a8)) = box8434_11_gram13_run0 := by decide +kernel

private theorem box8434_11_gram13_run : box8434_11_gram11_right.bind (run row8434Orientation.signs 3 0xb073769161a8) = box8434_11_gram13_run0 :=
  box8434_11_gram13_run0_eq

private def box8434_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_11_gram13_run0 0 0 1 7 (84124739221901) false).map Grid.toRows)
private def box8434_11_gram13_left : Option (Grid 12) := box8434_11_gram13_leftRows.map Grid.ofRows
private theorem box8434_11_gram13_left_eq : splitChild? row8434Orientation.signs box8434_11_gram13_run0 0 0 1 7 (84124739221901) false = box8434_11_gram13_left := by decide +kernel

private def box8434_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_11_gram13_run0 0 0 1 7 (84124739221901) true).map Grid.toRows)
private def box8434_11_gram13_right : Option (Grid 12) := box8434_11_gram13_rightRows.map Grid.ofRows
private theorem box8434_11_gram13_right_eq : splitChild? row8434Orientation.signs box8434_11_gram13_run0 0 0 1 7 (84124739221901) true = box8434_11_gram13_right := by decide +kernel

private def box8434_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_11_gram13_left.bind (run row8434Orientation.signs 21 0xb095b074b0435062605265919071607151a061a8b48791a451a4a8949874a174a0745074407187417031))).map Grid.toRows)
private def box8434_11_gram14_run0 : Option (Grid 12) := box8434_11_gram14_run0Rows.map Grid.ofRows
private theorem box8434_11_gram14_run0_eq : (box8434_11_gram13_left.bind (run row8434Orientation.signs 21 0xb095b074b0435062605265919071607151a061a8b48791a451a4a8949874a174a0745074407187417031)) = box8434_11_gram14_run0 := by decide +kernel

private theorem box8434_11_gram14_run : box8434_11_gram13_left.bind (run row8434Orientation.signs 21 0xb095b074b0435062605265919071607151a061a8b48791a451a4a8949874a174a0745074407187417031) = box8434_11_gram14_run0 :=
  box8434_11_gram14_run0_eq

def box8434_11_gram14 : Tree 12 := .close 21 0xb095b074b0435062605265919071607151a061a8b48791a451a4a8949874a174a0745074407187417031
private theorem box8434_11_gram14_checked : box8434_11_gram14.checkToFrom row8434Orientation.signs (fun _ => false) box8434_11_gram13_left = true :=
  Tree.checkToFrom_close_eq box8434_11_gram14_run (by decide +kernel)

private def box8434_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_11_gram13_right.bind (run row8434Orientation.signs 24 0x60526591609150919071703151a061a8a09791a451a4a8949874a1749074507471435062437190716071407187417031))).map Grid.toRows)
private def box8434_11_gram15_run0 : Option (Grid 12) := box8434_11_gram15_run0Rows.map Grid.ofRows
private theorem box8434_11_gram15_run0_eq : (box8434_11_gram13_right.bind (run row8434Orientation.signs 24 0x60526591609150919071703151a061a8a09791a451a4a8949874a1749074507471435062437190716071407187417031)) = box8434_11_gram15_run0 := by decide +kernel

private theorem box8434_11_gram15_run : box8434_11_gram13_right.bind (run row8434Orientation.signs 24 0x60526591609150919071703151a061a8a09791a451a4a8949874a1749074507471435062437190716071407187417031) = box8434_11_gram15_run0 :=
  box8434_11_gram15_run0_eq

def box8434_11_gram15 : Tree 12 := .close 24 0x60526591609150919071703151a061a8a09791a451a4a8949874a1749074507471435062437190716071407187417031
private theorem box8434_11_gram15_checked : box8434_11_gram15.checkToFrom row8434Orientation.signs (fun _ => false) box8434_11_gram13_right = true :=
  Tree.checkToFrom_close_eq box8434_11_gram15_run (by decide +kernel)

def box8434_11_gram13 : Tree 12 := .split 3 0xb073769161a8 1 7 (84124739221901) box8434_11_gram14 box8434_11_gram15
private theorem box8434_11_gram13_checked : box8434_11_gram13.checkToFrom row8434Orientation.signs (fun _ => false) box8434_11_gram11_right = true :=
  Tree.checkToFrom_split_eq box8434_11_gram13_run box8434_11_gram13_left_eq box8434_11_gram13_right_eq box8434_11_gram14_checked box8434_11_gram15_checked

def box8434_11_gram11 : Tree 12 := .split 22 0x4031a09791a4a8949874a17471434371907171434371714398a14371874190417031a1749174817471434371 1 8 (120022063115393) box8434_11_gram12 box8434_11_gram13
private theorem box8434_11_gram11_checked : box8434_11_gram11.checkToFrom row8434Orientation.signs (fun _ => false) box8434_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box8434_11_gram11_run box8434_11_gram11_left_eq box8434_11_gram11_right_eq box8434_11_gram12_checked box8434_11_gram13_checked

def box8434_11_gram1 : Tree 12 := .split 2 0xa1846184 1 7 (65053039339507) box8434_11_gram2 box8434_11_gram11
private theorem box8434_11_gram1_checked : box8434_11_gram1.checkToFrom row8434Orientation.signs (fun _ => false) box8434_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box8434_11_gram1_run box8434_11_gram1_left_eq box8434_11_gram1_right_eq box8434_11_gram2_checked box8434_11_gram11_checked

private def box8434_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_11_gram0_right.bind (run row8434Orientation.signs 2 0xb1846184))).map Grid.toRows)
private def box8434_11_gram16_run0 : Option (Grid 12) := box8434_11_gram16_run0Rows.map Grid.ofRows
private theorem box8434_11_gram16_run0_eq : (box8434_11_gram0_right.bind (run row8434Orientation.signs 2 0xb1846184)) = box8434_11_gram16_run0 := by decide +kernel

private theorem box8434_11_gram16_run : box8434_11_gram0_right.bind (run row8434Orientation.signs 2 0xb1846184) = box8434_11_gram16_run0 :=
  box8434_11_gram16_run0_eq

private def box8434_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_11_gram16_run0 0 0 1 7 (69737818796687) false).map Grid.toRows)
private def box8434_11_gram16_left : Option (Grid 12) := box8434_11_gram16_leftRows.map Grid.ofRows
private theorem box8434_11_gram16_left_eq : splitChild? row8434Orientation.signs box8434_11_gram16_run0 0 0 1 7 (69737818796687) false = box8434_11_gram16_left := by decide +kernel

private def box8434_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_11_gram16_run0 0 0 1 7 (69737818796687) true).map Grid.toRows)
private def box8434_11_gram16_right : Option (Grid 12) := box8434_11_gram16_rightRows.map Grid.ofRows
private theorem box8434_11_gram16_right_eq : splitChild? row8434Orientation.signs box8434_11_gram16_run0 0 0 1 7 (69737818796687) true = box8434_11_gram16_right := by decide +kernel

private def box8434_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_11_gram16_left.bind (run row8434Orientation.signs 8 0x90a4a074a04151a4a174a19740717031))).map Grid.toRows)
private def box8434_11_gram17_run0 : Option (Grid 12) := box8434_11_gram17_run0Rows.map Grid.ofRows
private theorem box8434_11_gram17_run0_eq : (box8434_11_gram16_left.bind (run row8434Orientation.signs 8 0x90a4a074a04151a4a174a19740717031)) = box8434_11_gram17_run0 := by decide +kernel

private theorem box8434_11_gram17_run : box8434_11_gram16_left.bind (run row8434Orientation.signs 8 0x90a4a074a04151a4a174a19740717031) = box8434_11_gram17_run0 :=
  box8434_11_gram17_run0_eq

private def box8434_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_11_gram17_run0 0 0 1 8 (174184924591645) false).map Grid.toRows)
private def box8434_11_gram17_left : Option (Grid 12) := box8434_11_gram17_leftRows.map Grid.ofRows
private theorem box8434_11_gram17_left_eq : splitChild? row8434Orientation.signs box8434_11_gram17_run0 0 0 1 8 (174184924591645) false = box8434_11_gram17_left := by decide +kernel

private def box8434_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_11_gram17_run0 0 0 1 8 (174184924591645) true).map Grid.toRows)
private def box8434_11_gram17_right : Option (Grid 12) := box8434_11_gram17_rightRows.map Grid.ofRows
private theorem box8434_11_gram17_right_eq : splitChild? row8434Orientation.signs box8434_11_gram17_run0 0 0 1 8 (174184924591645) true = box8434_11_gram17_right := by decide +kernel

private theorem box8434_11_gram18_run : box8434_11_gram17_left.bind (run row8434Orientation.signs 0 0x0) = box8434_11_gram17_left :=
  run_from_zero row8434Orientation.signs 0 box8434_11_gram17_left

private def box8434_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_11_gram17_left 0 0 1 7 (47616894600892) false).map Grid.toRows)
private def box8434_11_gram18_left : Option (Grid 12) := box8434_11_gram18_leftRows.map Grid.ofRows
private theorem box8434_11_gram18_left_eq : splitChild? row8434Orientation.signs box8434_11_gram17_left 0 0 1 7 (47616894600892) false = box8434_11_gram18_left := by decide +kernel

private def box8434_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_11_gram17_left 0 0 1 7 (47616894600892) true).map Grid.toRows)
private def box8434_11_gram18_right : Option (Grid 12) := box8434_11_gram18_rightRows.map Grid.ofRows
private theorem box8434_11_gram18_right_eq : splitChild? row8434Orientation.signs box8434_11_gram17_left 0 0 1 7 (47616894600892) true = box8434_11_gram18_right := by decide +kernel

private def box8434_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_11_gram18_left.bind (run row8434Orientation.signs 12 0xa0749074b174b48791a49874a17470434371407187417031))).map Grid.toRows)
private def box8434_11_gram19_run0 : Option (Grid 12) := box8434_11_gram19_run0Rows.map Grid.ofRows
private theorem box8434_11_gram19_run0_eq : (box8434_11_gram18_left.bind (run row8434Orientation.signs 12 0xa0749074b174b48791a49874a17470434371407187417031)) = box8434_11_gram19_run0 := by decide +kernel

private theorem box8434_11_gram19_run : box8434_11_gram18_left.bind (run row8434Orientation.signs 12 0xa0749074b174b48791a49874a17470434371407187417031) = box8434_11_gram19_run0 :=
  box8434_11_gram19_run0_eq

private def box8434_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_11_gram19_run0 0 0 1 8 (157166829876614) false).map Grid.toRows)
private def box8434_11_gram19_left : Option (Grid 12) := box8434_11_gram19_leftRows.map Grid.ofRows
private theorem box8434_11_gram19_left_eq : splitChild? row8434Orientation.signs box8434_11_gram19_run0 0 0 1 8 (157166829876614) false = box8434_11_gram19_left := by decide +kernel

private def box8434_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_11_gram19_run0 0 0 1 8 (157166829876614) true).map Grid.toRows)
private def box8434_11_gram19_right : Option (Grid 12) := box8434_11_gram19_rightRows.map Grid.ofRows
private theorem box8434_11_gram19_right_eq : splitChild? row8434Orientation.signs box8434_11_gram19_run0 0 0 1 8 (157166829876614) true = box8434_11_gram19_right := by decide +kernel

private def box8434_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_11_gram19_left.bind (run row8434Orientation.signs 23 0x50b9b0a55062605250b9b0a55062659151b950a1ba91b971b0716071b04151b9b187b174769161a8b487a8418741))).map Grid.toRows)
private def box8434_11_gram20_run0 : Option (Grid 12) := box8434_11_gram20_run0Rows.map Grid.ofRows
private theorem box8434_11_gram20_run0_eq : (box8434_11_gram19_left.bind (run row8434Orientation.signs 23 0x50b9b0a55062605250b9b0a55062659151b950a1ba91b971b0716071b04151b9b187b174769161a8b487a8418741)) = box8434_11_gram20_run0 := by decide +kernel

private theorem box8434_11_gram20_run : box8434_11_gram19_left.bind (run row8434Orientation.signs 23 0x50b9b0a55062605250b9b0a55062659151b950a1ba91b971b0716071b04151b9b187b174769161a8b487a8418741) = box8434_11_gram20_run0 :=
  box8434_11_gram20_run0_eq

private def box8434_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_11_gram20_run0 0 0 1 7 (36556432502995) false).map Grid.toRows)
private def box8434_11_gram20_left : Option (Grid 12) := box8434_11_gram20_leftRows.map Grid.ofRows
private theorem box8434_11_gram20_left_eq : splitChild? row8434Orientation.signs box8434_11_gram20_run0 0 0 1 7 (36556432502995) false = box8434_11_gram20_left := by decide +kernel

private def box8434_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_11_gram20_run0 0 0 1 7 (36556432502995) true).map Grid.toRows)
private def box8434_11_gram20_right : Option (Grid 12) := box8434_11_gram20_rightRows.map Grid.ofRows
private theorem box8434_11_gram20_right_eq : splitChild? row8434Orientation.signs box8434_11_gram20_run0 0 0 1 7 (36556432502995) true = box8434_11_gram20_right := by decide +kernel

private def box8434_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_11_gram20_left.bind (run row8434Orientation.signs 18 0xb471b480b17070b880b7b187b087b0a5a07450626052ba91b97180716071407187417031))).map Grid.toRows)
private def box8434_11_gram21_run0 : Option (Grid 12) := box8434_11_gram21_run0Rows.map Grid.ofRows
private theorem box8434_11_gram21_run0_eq : (box8434_11_gram20_left.bind (run row8434Orientation.signs 18 0xb471b480b17070b880b7b187b087b0a5a07450626052ba91b97180716071407187417031)) = box8434_11_gram21_run0 := by decide +kernel

private theorem box8434_11_gram21_run : box8434_11_gram20_left.bind (run row8434Orientation.signs 18 0xb471b480b17070b880b7b187b087b0a5a07450626052ba91b97180716071407187417031) = box8434_11_gram21_run0 :=
  box8434_11_gram21_run0_eq

def box8434_11_gram21 : Tree 12 := .close 18 0xb471b480b17070b880b7b187b087b0a5a07450626052ba91b97180716071407187417031
private theorem box8434_11_gram21_checked : box8434_11_gram21.checkToFrom row8434Orientation.signs (fun _ => false) box8434_11_gram20_left = true :=
  Tree.checkToFrom_close_eq box8434_11_gram21_run (by decide +kernel)

private def box8434_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_11_gram20_right.bind (run row8434Orientation.signs 6 0xb09590745062b07160717031))).map Grid.toRows)
private def box8434_11_gram22_run0 : Option (Grid 12) := box8434_11_gram22_run0Rows.map Grid.ofRows
private theorem box8434_11_gram22_run0_eq : (box8434_11_gram20_right.bind (run row8434Orientation.signs 6 0xb09590745062b07160717031)) = box8434_11_gram22_run0 := by decide +kernel

private theorem box8434_11_gram22_run : box8434_11_gram20_right.bind (run row8434Orientation.signs 6 0xb09590745062b07160717031) = box8434_11_gram22_run0 :=
  box8434_11_gram22_run0_eq

def box8434_11_gram22 : Tree 12 := .close 6 0xb09590745062b07160717031
private theorem box8434_11_gram22_checked : box8434_11_gram22.checkToFrom row8434Orientation.signs (fun _ => false) box8434_11_gram20_right = true :=
  Tree.checkToFrom_close_eq box8434_11_gram22_run (by decide +kernel)

def box8434_11_gram20 : Tree 12 := .split 23 0x50b9b0a55062605250b9b0a55062659151b950a1ba91b971b0716071b04151b9b187b174769161a8b487a8418741 1 7 (36556432502995) box8434_11_gram21 box8434_11_gram22
private theorem box8434_11_gram20_checked : box8434_11_gram20.checkToFrom row8434Orientation.signs (fun _ => false) box8434_11_gram19_left = true :=
  Tree.checkToFrom_split_eq box8434_11_gram20_run box8434_11_gram20_left_eq box8434_11_gram20_right_eq box8434_11_gram21_checked box8434_11_gram22_checked

private def box8434_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_11_gram19_right.bind (run row8434Orientation.signs 6 0x74b8b471b198b18498418741))).map Grid.toRows)
private def box8434_11_gram23_run0 : Option (Grid 12) := box8434_11_gram23_run0Rows.map Grid.ofRows
private theorem box8434_11_gram23_run0_eq : (box8434_11_gram19_right.bind (run row8434Orientation.signs 6 0x74b8b471b198b18498418741)) = box8434_11_gram23_run0 := by decide +kernel

private theorem box8434_11_gram23_run : box8434_11_gram19_right.bind (run row8434Orientation.signs 6 0x74b8b471b198b18498418741) = box8434_11_gram23_run0 :=
  box8434_11_gram23_run0_eq

def box8434_11_gram23 : Tree 12 := .close 6 0x74b8b471b198b18498418741
private theorem box8434_11_gram23_checked : box8434_11_gram23.checkToFrom row8434Orientation.signs (fun _ => false) box8434_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box8434_11_gram23_run (by decide +kernel)

def box8434_11_gram19 : Tree 12 := .split 12 0xa0749074b174b48791a49874a17470434371407187417031 1 8 (157166829876614) box8434_11_gram20 box8434_11_gram23
private theorem box8434_11_gram19_checked : box8434_11_gram19.checkToFrom row8434Orientation.signs (fun _ => false) box8434_11_gram18_left = true :=
  Tree.checkToFrom_split_eq box8434_11_gram19_run box8434_11_gram19_left_eq box8434_11_gram19_right_eq box8434_11_gram20_checked box8434_11_gram23_checked

private def box8434_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_11_gram18_right.bind (run row8434Orientation.signs 15 0x769153a961a8a3979374a84193a491a4a174a0749074b073437140717031))).map Grid.toRows)
private def box8434_11_gram24_run0 : Option (Grid 12) := box8434_11_gram24_run0Rows.map Grid.ofRows
private theorem box8434_11_gram24_run0_eq : (box8434_11_gram18_right.bind (run row8434Orientation.signs 15 0x769153a961a8a3979374a84193a491a4a174a0749074b073437140717031)) = box8434_11_gram24_run0 := by decide +kernel

private theorem box8434_11_gram24_run : box8434_11_gram18_right.bind (run row8434Orientation.signs 15 0x769153a961a8a3979374a84193a491a4a174a0749074b073437140717031) = box8434_11_gram24_run0 :=
  box8434_11_gram24_run0_eq

private def box8434_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_11_gram24_run0 0 0 1 8 (157166829876614) false).map Grid.toRows)
private def box8434_11_gram24_left : Option (Grid 12) := box8434_11_gram24_leftRows.map Grid.ofRows
private theorem box8434_11_gram24_left_eq : splitChild? row8434Orientation.signs box8434_11_gram24_run0 0 0 1 8 (157166829876614) false = box8434_11_gram24_left := by decide +kernel

private def box8434_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_11_gram24_run0 0 0 1 8 (157166829876614) true).map Grid.toRows)
private def box8434_11_gram24_right : Option (Grid 12) := box8434_11_gram24_rightRows.map Grid.ofRows
private theorem box8434_11_gram24_right_eq : splitChild? row8434Orientation.signs box8434_11_gram24_run0 0 0 1 8 (157166829876614) true = box8434_11_gram24_right := by decide +kernel

private def box8434_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_11_gram24_left.bind (run row8434Orientation.signs 17 0x80b7b0a5ba74b074b04350626591607151a061a8b4875074506280716071a8418741))).map Grid.toRows)
private def box8434_11_gram25_run0 : Option (Grid 12) := box8434_11_gram25_run0Rows.map Grid.ofRows
private theorem box8434_11_gram25_run0_eq : (box8434_11_gram24_left.bind (run row8434Orientation.signs 17 0x80b7b0a5ba74b074b04350626591607151a061a8b4875074506280716071a8418741)) = box8434_11_gram25_run0 := by decide +kernel

private theorem box8434_11_gram25_run : box8434_11_gram24_left.bind (run row8434Orientation.signs 17 0x80b7b0a5ba74b074b04350626591607151a061a8b4875074506280716071a8418741) = box8434_11_gram25_run0 :=
  box8434_11_gram25_run0_eq

def box8434_11_gram25 : Tree 12 := .close 17 0x80b7b0a5ba74b074b04350626591607151a061a8b4875074506280716071a8418741
private theorem box8434_11_gram25_checked : box8434_11_gram25.checkToFrom row8434Orientation.signs (fun _ => false) box8434_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box8434_11_gram25_run (by decide +kernel)

private def box8434_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_11_gram24_right.bind (run row8434Orientation.signs 24 0x507454a3506260526591607151a05340532050b9b0a5b0745074b043506276916591607151b961a8b487b184a8418741))).map Grid.toRows)
private def box8434_11_gram26_run0 : Option (Grid 12) := box8434_11_gram26_run0Rows.map Grid.ofRows
private theorem box8434_11_gram26_run0_eq : (box8434_11_gram24_right.bind (run row8434Orientation.signs 24 0x507454a3506260526591607151a05340532050b9b0a5b0745074b043506276916591607151b961a8b487b184a8418741)) = box8434_11_gram26_run0 := by decide +kernel

private theorem box8434_11_gram26_run : box8434_11_gram24_right.bind (run row8434Orientation.signs 24 0x507454a3506260526591607151a05340532050b9b0a5b0745074b043506276916591607151b961a8b487b184a8418741) = box8434_11_gram26_run0 :=
  box8434_11_gram26_run0_eq

def box8434_11_gram26 : Tree 12 := .close 24 0x507454a3506260526591607151a05340532050b9b0a5b0745074b043506276916591607151b961a8b487b184a8418741
private theorem box8434_11_gram26_checked : box8434_11_gram26.checkToFrom row8434Orientation.signs (fun _ => false) box8434_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box8434_11_gram26_run (by decide +kernel)

def box8434_11_gram24 : Tree 12 := .split 15 0x769153a961a8a3979374a84193a491a4a174a0749074b073437140717031 1 8 (157166829876614) box8434_11_gram25 box8434_11_gram26
private theorem box8434_11_gram24_checked : box8434_11_gram24.checkToFrom row8434Orientation.signs (fun _ => false) box8434_11_gram18_right = true :=
  Tree.checkToFrom_split_eq box8434_11_gram24_run box8434_11_gram24_left_eq box8434_11_gram24_right_eq box8434_11_gram25_checked box8434_11_gram26_checked

def box8434_11_gram18 : Tree 12 := .split 0 0x0 1 7 (47616894600892) box8434_11_gram19 box8434_11_gram24
private theorem box8434_11_gram18_checked : box8434_11_gram18.checkToFrom row8434Orientation.signs (fun _ => false) box8434_11_gram17_left = true :=
  Tree.checkToFrom_split_eq box8434_11_gram18_run box8434_11_gram18_left_eq box8434_11_gram18_right_eq box8434_11_gram19_checked box8434_11_gram24_checked

private theorem box8434_11_gram27_run : box8434_11_gram17_right.bind (run row8434Orientation.signs 0 0x0) = box8434_11_gram17_right :=
  run_from_zero row8434Orientation.signs 0 box8434_11_gram17_right

private def box8434_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_11_gram17_right 0 0 1 7 (47616894600892) false).map Grid.toRows)
private def box8434_11_gram27_left : Option (Grid 12) := box8434_11_gram27_leftRows.map Grid.ofRows
private theorem box8434_11_gram27_left_eq : splitChild? row8434Orientation.signs box8434_11_gram17_right 0 0 1 7 (47616894600892) false = box8434_11_gram27_left := by decide +kernel

private def box8434_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_11_gram17_right 0 0 1 7 (47616894600892) true).map Grid.toRows)
private def box8434_11_gram27_right : Option (Grid 12) := box8434_11_gram27_rightRows.map Grid.ofRows
private theorem box8434_11_gram27_right_eq : splitChild? row8434Orientation.signs box8434_11_gram17_right 0 0 1 7 (47616894600892) true = box8434_11_gram27_right := by decide +kernel

private def box8434_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_11_gram27_left.bind (run row8434Orientation.signs 12 0x41b881b7b487b18787b4b184b471b187b184b174b4878741))).map Grid.toRows)
private def box8434_11_gram28_run0 : Option (Grid 12) := box8434_11_gram28_run0Rows.map Grid.ofRows
private theorem box8434_11_gram28_run0_eq : (box8434_11_gram27_left.bind (run row8434Orientation.signs 12 0x41b881b7b487b18787b4b184b471b187b184b174b4878741)) = box8434_11_gram28_run0 := by decide +kernel

private theorem box8434_11_gram28_run : box8434_11_gram27_left.bind (run row8434Orientation.signs 12 0x41b881b7b487b18787b4b184b471b187b184b174b4878741) = box8434_11_gram28_run0 :=
  box8434_11_gram28_run0_eq

def box8434_11_gram28 : Tree 12 := .close 12 0x41b881b7b487b18787b4b184b471b187b184b174b4878741
private theorem box8434_11_gram28_checked : box8434_11_gram28.checkToFrom row8434Orientation.signs (fun _ => false) box8434_11_gram27_left = true :=
  Tree.checkToFrom_close_eq box8434_11_gram28_run (by decide +kernel)

private def box8434_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_11_gram27_right.bind (run row8434Orientation.signs 22 0x617460747691b07151b9b184b1746174b043769161a8b487648791a4a174a0749074b0734371407187417031))).map Grid.toRows)
private def box8434_11_gram29_run0 : Option (Grid 12) := box8434_11_gram29_run0Rows.map Grid.ofRows
private theorem box8434_11_gram29_run0_eq : (box8434_11_gram27_right.bind (run row8434Orientation.signs 22 0x617460747691b07151b9b184b1746174b043769161a8b487648791a4a174a0749074b0734371407187417031)) = box8434_11_gram29_run0 := by decide +kernel

private theorem box8434_11_gram29_run : box8434_11_gram27_right.bind (run row8434Orientation.signs 22 0x617460747691b07151b9b184b1746174b043769161a8b487648791a4a174a0749074b0734371407187417031) = box8434_11_gram29_run0 :=
  box8434_11_gram29_run0_eq

private def box8434_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_11_gram29_run0 0 0 1 8 (191203019306676) false).map Grid.toRows)
private def box8434_11_gram29_left : Option (Grid 12) := box8434_11_gram29_leftRows.map Grid.ofRows
private theorem box8434_11_gram29_left_eq : splitChild? row8434Orientation.signs box8434_11_gram29_run0 0 0 1 8 (191203019306676) false = box8434_11_gram29_left := by decide +kernel

private def box8434_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_11_gram29_run0 0 0 1 8 (191203019306676) true).map Grid.toRows)
private def box8434_11_gram29_right : Option (Grid 12) := box8434_11_gram29_rightRows.map Grid.ofRows
private theorem box8434_11_gram29_right_eq : splitChild? row8434Orientation.signs box8434_11_gram29_run0 0 0 1 8 (191203019306676) true = box8434_11_gram29_right := by decide +kernel

private def box8434_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_11_gram29_left.bind (run row8434Orientation.signs 15 0x80b7b0955062659151a050b9b087b0745062659161a8b4878071a8418741))).map Grid.toRows)
private def box8434_11_gram30_run0 : Option (Grid 12) := box8434_11_gram30_run0Rows.map Grid.ofRows
private theorem box8434_11_gram30_run0_eq : (box8434_11_gram29_left.bind (run row8434Orientation.signs 15 0x80b7b0955062659151a050b9b087b0745062659161a8b4878071a8418741)) = box8434_11_gram30_run0 := by decide +kernel

private theorem box8434_11_gram30_run : box8434_11_gram29_left.bind (run row8434Orientation.signs 15 0x80b7b0955062659151a050b9b087b0745062659161a8b4878071a8418741) = box8434_11_gram30_run0 :=
  box8434_11_gram30_run0_eq

def box8434_11_gram30 : Tree 12 := .close 15 0x80b7b0955062659151a050b9b087b0745062659161a8b4878071a8418741
private theorem box8434_11_gram30_checked : box8434_11_gram30.checkToFrom row8434Orientation.signs (fun _ => false) box8434_11_gram29_left = true :=
  Tree.checkToFrom_close_eq box8434_11_gram30_run (by decide +kernel)

private def box8434_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_11_gram29_right.bind (run row8434Orientation.signs 12 0x80b7b09550626052659151b950b961a8b087b18480718741))).map Grid.toRows)
private def box8434_11_gram31_run0 : Option (Grid 12) := box8434_11_gram31_run0Rows.map Grid.ofRows
private theorem box8434_11_gram31_run0_eq : (box8434_11_gram29_right.bind (run row8434Orientation.signs 12 0x80b7b09550626052659151b950b961a8b087b18480718741)) = box8434_11_gram31_run0 := by decide +kernel

private theorem box8434_11_gram31_run : box8434_11_gram29_right.bind (run row8434Orientation.signs 12 0x80b7b09550626052659151b950b961a8b087b18480718741) = box8434_11_gram31_run0 :=
  box8434_11_gram31_run0_eq

def box8434_11_gram31 : Tree 12 := .close 12 0x80b7b09550626052659151b950b961a8b087b18480718741
private theorem box8434_11_gram31_checked : box8434_11_gram31.checkToFrom row8434Orientation.signs (fun _ => false) box8434_11_gram29_right = true :=
  Tree.checkToFrom_close_eq box8434_11_gram31_run (by decide +kernel)

def box8434_11_gram29 : Tree 12 := .split 22 0x617460747691b07151b9b184b1746174b043769161a8b487648791a4a174a0749074b0734371407187417031 1 8 (191203019306676) box8434_11_gram30 box8434_11_gram31
private theorem box8434_11_gram29_checked : box8434_11_gram29.checkToFrom row8434Orientation.signs (fun _ => false) box8434_11_gram27_right = true :=
  Tree.checkToFrom_split_eq box8434_11_gram29_run box8434_11_gram29_left_eq box8434_11_gram29_right_eq box8434_11_gram30_checked box8434_11_gram31_checked

def box8434_11_gram27 : Tree 12 := .split 0 0x0 1 7 (47616894600892) box8434_11_gram28 box8434_11_gram29
private theorem box8434_11_gram27_checked : box8434_11_gram27.checkToFrom row8434Orientation.signs (fun _ => false) box8434_11_gram17_right = true :=
  Tree.checkToFrom_split_eq box8434_11_gram27_run box8434_11_gram27_left_eq box8434_11_gram27_right_eq box8434_11_gram28_checked box8434_11_gram29_checked

def box8434_11_gram17 : Tree 12 := .split 8 0x90a4a074a04151a4a174a19740717031 1 8 (174184924591645) box8434_11_gram18 box8434_11_gram27
private theorem box8434_11_gram17_checked : box8434_11_gram17.checkToFrom row8434Orientation.signs (fun _ => false) box8434_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box8434_11_gram17_run box8434_11_gram17_left_eq box8434_11_gram17_right_eq box8434_11_gram18_checked box8434_11_gram27_checked

private def box8434_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_11_gram16_right.bind (run row8434Orientation.signs 32 0xa397a097a17490745074b07371434371907140717031403151b991a451a49374a1747143437171434371714343717143437190414031a19793a4b174917471434371))).map Grid.toRows)
private def box8434_11_gram32_run0 : Option (Grid 12) := box8434_11_gram32_run0Rows.map Grid.ofRows
private theorem box8434_11_gram32_run0_eq : (box8434_11_gram16_right.bind (run row8434Orientation.signs 32 0xa397a097a17490745074b07371434371907140717031403151b991a451a49374a1747143437171434371714343717143437190414031a19793a4b174917471434371)) = box8434_11_gram32_run0 := by decide +kernel

private def box8434_11_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_11_gram32_run0.bind (run row8434Orientation.signs 1 0xa397))).map Grid.toRows)
private def box8434_11_gram32_run32 : Option (Grid 12) := box8434_11_gram32_run32Rows.map Grid.ofRows
private theorem box8434_11_gram32_run32_eq : (box8434_11_gram32_run0.bind (run row8434Orientation.signs 1 0xa397)) = box8434_11_gram32_run32 := by decide +kernel

private theorem box8434_11_gram32_run : box8434_11_gram16_right.bind (run row8434Orientation.signs 33 0xa397a097a17490745074b07371434371907140717031403151b991a451a49374a1747143437171434371714343717143437190414031a19793a4b174917471434371) = box8434_11_gram32_run32 :=
  run_from_eq row8434Orientation.signs 32 1 0xa397a097a17490745074b07371434371907140717031403151b991a451a49374a1747143437171434371714343717143437190414031a19793a4b174917471434371 box8434_11_gram32_run0_eq (box8434_11_gram32_run32_eq)

private def box8434_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_11_gram32_run32 0 0 1 8 (174184924591645) false).map Grid.toRows)
private def box8434_11_gram32_left : Option (Grid 12) := box8434_11_gram32_leftRows.map Grid.ofRows
private theorem box8434_11_gram32_left_eq : splitChild? row8434Orientation.signs box8434_11_gram32_run32 0 0 1 8 (174184924591645) false = box8434_11_gram32_left := by decide +kernel

private def box8434_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_11_gram32_run32 0 0 1 8 (174184924591645) true).map Grid.toRows)
private def box8434_11_gram32_right : Option (Grid 12) := box8434_11_gram32_rightRows.map Grid.ofRows
private theorem box8434_11_gram32_right_eq : splitChild? row8434Orientation.signs box8434_11_gram32_run32 0 0 1 8 (174184924591645) true = box8434_11_gram32_right := by decide +kernel

private def box8434_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_11_gram32_left.bind (run row8434Orientation.signs 7 0x769153a961a893749074a0314031))).map Grid.toRows)
private def box8434_11_gram33_run0 : Option (Grid 12) := box8434_11_gram33_run0Rows.map Grid.ofRows
private theorem box8434_11_gram33_run0_eq : (box8434_11_gram32_left.bind (run row8434Orientation.signs 7 0x769153a961a893749074a0314031)) = box8434_11_gram33_run0 := by decide +kernel

private theorem box8434_11_gram33_run : box8434_11_gram32_left.bind (run row8434Orientation.signs 7 0x769153a961a893749074a0314031) = box8434_11_gram33_run0 :=
  box8434_11_gram33_run0_eq

private def box8434_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_11_gram33_run0 0 0 1 8 (157166829876614) false).map Grid.toRows)
private def box8434_11_gram33_left : Option (Grid 12) := box8434_11_gram33_leftRows.map Grid.ofRows
private theorem box8434_11_gram33_left_eq : splitChild? row8434Orientation.signs box8434_11_gram33_run0 0 0 1 8 (157166829876614) false = box8434_11_gram33_left := by decide +kernel

private def box8434_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_11_gram33_run0 0 0 1 8 (157166829876614) true).map Grid.toRows)
private def box8434_11_gram33_right : Option (Grid 12) := box8434_11_gram33_rightRows.map Grid.ofRows
private theorem box8434_11_gram33_right_eq : splitChild? row8434Orientation.signs box8434_11_gram33_run0 0 0 1 8 (157166829876614) true = box8434_11_gram33_right := by decide +kernel

private def box8434_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_11_gram33_left.bind (run row8434Orientation.signs 16 0x5470754054a7506260526591607151a07540506276916591607161a8a89498a1))).map Grid.toRows)
private def box8434_11_gram34_run0 : Option (Grid 12) := box8434_11_gram34_run0Rows.map Grid.ofRows
private theorem box8434_11_gram34_run0_eq : (box8434_11_gram33_left.bind (run row8434Orientation.signs 16 0x5470754054a7506260526591607151a07540506276916591607161a8a89498a1)) = box8434_11_gram34_run0 := by decide +kernel

private theorem box8434_11_gram34_run : box8434_11_gram33_left.bind (run row8434Orientation.signs 16 0x5470754054a7506260526591607151a07540506276916591607161a8a89498a1) = box8434_11_gram34_run0 :=
  box8434_11_gram34_run0_eq

def box8434_11_gram34 : Tree 12 := .close 16 0x5470754054a7506260526591607151a07540506276916591607161a8a89498a1
private theorem box8434_11_gram34_checked : box8434_11_gram34.checkToFrom row8434Orientation.signs (fun _ => false) box8434_11_gram33_left = true :=
  Tree.checkToFrom_close_eq box8434_11_gram34_run (by decide +kernel)

private def box8434_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_11_gram33_right.bind (run row8434Orientation.signs 29 0x507454a350626591519075405340531054a750745062659151a075405062659151a05062659151a0506260717691659161a8a894987498a18741))).map Grid.toRows)
private def box8434_11_gram35_run0 : Option (Grid 12) := box8434_11_gram35_run0Rows.map Grid.ofRows
private theorem box8434_11_gram35_run0_eq : (box8434_11_gram33_right.bind (run row8434Orientation.signs 29 0x507454a350626591519075405340531054a750745062659151a075405062659151a05062659151a0506260717691659161a8a894987498a18741)) = box8434_11_gram35_run0 := by decide +kernel

private theorem box8434_11_gram35_run : box8434_11_gram33_right.bind (run row8434Orientation.signs 29 0x507454a350626591519075405340531054a750745062659151a075405062659151a05062659151a0506260717691659161a8a894987498a18741) = box8434_11_gram35_run0 :=
  box8434_11_gram35_run0_eq

def box8434_11_gram35 : Tree 12 := .close 29 0x507454a350626591519075405340531054a750745062659151a075405062659151a05062659151a0506260717691659161a8a894987498a18741
private theorem box8434_11_gram35_checked : box8434_11_gram35.checkToFrom row8434Orientation.signs (fun _ => false) box8434_11_gram33_right = true :=
  Tree.checkToFrom_close_eq box8434_11_gram35_run (by decide +kernel)

def box8434_11_gram33 : Tree 12 := .split 7 0x769153a961a893749074a0314031 1 8 (157166829876614) box8434_11_gram34 box8434_11_gram35
private theorem box8434_11_gram33_checked : box8434_11_gram33.checkToFrom row8434Orientation.signs (fun _ => false) box8434_11_gram32_left = true :=
  Tree.checkToFrom_split_eq box8434_11_gram33_run box8434_11_gram33_left_eq box8434_11_gram33_right_eq box8434_11_gram34_checked box8434_11_gram35_checked

private def box8434_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_11_gram32_right.bind (run row8434Orientation.signs 1 0x6397))).map Grid.toRows)
private def box8434_11_gram36_run0 : Option (Grid 12) := box8434_11_gram36_run0Rows.map Grid.ofRows
private theorem box8434_11_gram36_run0_eq : (box8434_11_gram32_right.bind (run row8434Orientation.signs 1 0x6397)) = box8434_11_gram36_run0 := by decide +kernel

private theorem box8434_11_gram36_run : box8434_11_gram32_right.bind (run row8434Orientation.signs 1 0x6397) = box8434_11_gram36_run0 :=
  box8434_11_gram36_run0_eq

private def box8434_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_11_gram36_run0 0 0 1 8 (191203019306676) false).map Grid.toRows)
private def box8434_11_gram36_left : Option (Grid 12) := box8434_11_gram36_leftRows.map Grid.ofRows
private theorem box8434_11_gram36_left_eq : splitChild? row8434Orientation.signs box8434_11_gram36_run0 0 0 1 8 (191203019306676) false = box8434_11_gram36_left := by decide +kernel

private def box8434_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_11_gram36_run0 0 0 1 8 (191203019306676) true).map Grid.toRows)
private def box8434_11_gram36_right : Option (Grid 12) := box8434_11_gram36_rightRows.map Grid.ofRows
private theorem box8434_11_gram36_right_eq : splitChild? row8434Orientation.signs box8434_11_gram36_run0 0 0 1 8 (191203019306676) true = box8434_11_gram36_right := by decide +kernel

private def box8434_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_11_gram36_left.bind (run row8434Orientation.signs 1 0x8341))).map Grid.toRows)
private def box8434_11_gram37_run0 : Option (Grid 12) := box8434_11_gram37_run0Rows.map Grid.ofRows
private theorem box8434_11_gram37_run0_eq : (box8434_11_gram36_left.bind (run row8434Orientation.signs 1 0x8341)) = box8434_11_gram37_run0 := by decide +kernel

private theorem box8434_11_gram37_run : box8434_11_gram36_left.bind (run row8434Orientation.signs 1 0x8341) = box8434_11_gram37_run0 :=
  box8434_11_gram37_run0_eq

private def box8434_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_11_gram37_run0 0 0 1 7 (85668225243724) false).map Grid.toRows)
private def box8434_11_gram37_left : Option (Grid 12) := box8434_11_gram37_leftRows.map Grid.ofRows
private theorem box8434_11_gram37_left_eq : splitChild? row8434Orientation.signs box8434_11_gram37_run0 0 0 1 7 (85668225243724) false = box8434_11_gram37_left := by decide +kernel

private def box8434_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_11_gram37_run0 0 0 1 7 (85668225243724) true).map Grid.toRows)
private def box8434_11_gram37_right : Option (Grid 12) := box8434_11_gram37_rightRows.map Grid.ofRows
private theorem box8434_11_gram37_right_eq : splitChild? row8434Orientation.signs box8434_11_gram37_run0 0 0 1 7 (85668225243724) true = box8434_11_gram37_right := by decide +kernel

private def box8434_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_11_gram37_left.bind (run row8434Orientation.signs 20 0xb087b0955074b0435062659151a061a860a8b487b3879174b074a074837190718071407187417031))).map Grid.toRows)
private def box8434_11_gram38_run0 : Option (Grid 12) := box8434_11_gram38_run0Rows.map Grid.ofRows
private theorem box8434_11_gram38_run0_eq : (box8434_11_gram37_left.bind (run row8434Orientation.signs 20 0xb087b0955074b0435062659151a061a860a8b487b3879174b074a074837190718071407187417031)) = box8434_11_gram38_run0 := by decide +kernel

private theorem box8434_11_gram38_run : box8434_11_gram37_left.bind (run row8434Orientation.signs 20 0xb087b0955074b0435062659151a061a860a8b487b3879174b074a074837190718071407187417031) = box8434_11_gram38_run0 :=
  box8434_11_gram38_run0_eq

def box8434_11_gram38 : Tree 12 := .close 20 0xb087b0955074b0435062659151a061a860a8b487b3879174b074a074837190718071407187417031
private theorem box8434_11_gram38_checked : box8434_11_gram38.checkToFrom row8434Orientation.signs (fun _ => false) box8434_11_gram37_left = true :=
  Tree.checkToFrom_close_eq box8434_11_gram38_run (by decide +kernel)

private def box8434_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_11_gram37_right.bind (run row8434Orientation.signs 28 0x705454a35362506260527591659160914371907140717031403151a053a963a861a8a1749174a0745074a843714383714371407187417031))).map Grid.toRows)
private def box8434_11_gram39_run0 : Option (Grid 12) := box8434_11_gram39_run0Rows.map Grid.ofRows
private theorem box8434_11_gram39_run0_eq : (box8434_11_gram37_right.bind (run row8434Orientation.signs 28 0x705454a35362506260527591659160914371907140717031403151a053a963a861a8a1749174a0745074a843714383714371407187417031)) = box8434_11_gram39_run0 := by decide +kernel

private theorem box8434_11_gram39_run : box8434_11_gram37_right.bind (run row8434Orientation.signs 28 0x705454a35362506260527591659160914371907140717031403151a053a963a861a8a1749174a0745074a843714383714371407187417031) = box8434_11_gram39_run0 :=
  box8434_11_gram39_run0_eq

def box8434_11_gram39 : Tree 12 := .close 28 0x705454a35362506260527591659160914371907140717031403151a053a963a861a8a1749174a0745074a843714383714371407187417031
private theorem box8434_11_gram39_checked : box8434_11_gram39.checkToFrom row8434Orientation.signs (fun _ => false) box8434_11_gram37_right = true :=
  Tree.checkToFrom_close_eq box8434_11_gram39_run (by decide +kernel)

def box8434_11_gram37 : Tree 12 := .split 1 0x8341 1 7 (85668225243724) box8434_11_gram38 box8434_11_gram39
private theorem box8434_11_gram37_checked : box8434_11_gram37.checkToFrom row8434Orientation.signs (fun _ => false) box8434_11_gram36_left = true :=
  Tree.checkToFrom_split_eq box8434_11_gram37_run box8434_11_gram37_left_eq box8434_11_gram37_right_eq box8434_11_gram38_checked box8434_11_gram39_checked

private def box8434_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_11_gram36_right.bind (run row8434Orientation.signs 7 0x83a6b18461a8b487648787418341))).map Grid.toRows)
private def box8434_11_gram40_run0 : Option (Grid 12) := box8434_11_gram40_run0Rows.map Grid.ofRows
private theorem box8434_11_gram40_run0_eq : (box8434_11_gram36_right.bind (run row8434Orientation.signs 7 0x83a6b18461a8b487648787418341)) = box8434_11_gram40_run0 := by decide +kernel

private theorem box8434_11_gram40_run : box8434_11_gram36_right.bind (run row8434Orientation.signs 7 0x83a6b18461a8b487648787418341) = box8434_11_gram40_run0 :=
  box8434_11_gram40_run0_eq

private def box8434_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_11_gram40_run0 0 0 1 7 (85668225243724) false).map Grid.toRows)
private def box8434_11_gram40_left : Option (Grid 12) := box8434_11_gram40_leftRows.map Grid.ofRows
private theorem box8434_11_gram40_left_eq : splitChild? row8434Orientation.signs box8434_11_gram40_run0 0 0 1 7 (85668225243724) false = box8434_11_gram40_left := by decide +kernel

private def box8434_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_11_gram40_run0 0 0 1 7 (85668225243724) true).map Grid.toRows)
private def box8434_11_gram40_right : Option (Grid 12) := box8434_11_gram40_rightRows.map Grid.ofRows
private theorem box8434_11_gram40_right_eq : splitChild? row8434Orientation.signs box8434_11_gram40_run0 0 0 1 7 (85668225243724) true = box8434_11_gram40_right := by decide +kernel

private def box8434_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_11_gram40_left.bind (run row8434Orientation.signs 21 0x80b7b095b04350626591509151a0b48751a4a1749174a074607450747691b07190718071407187417031))).map Grid.toRows)
private def box8434_11_gram41_run0 : Option (Grid 12) := box8434_11_gram41_run0Rows.map Grid.ofRows
private theorem box8434_11_gram41_run0_eq : (box8434_11_gram40_left.bind (run row8434Orientation.signs 21 0x80b7b095b04350626591509151a0b48751a4a1749174a074607450747691b07190718071407187417031)) = box8434_11_gram41_run0 := by decide +kernel

private theorem box8434_11_gram41_run : box8434_11_gram40_left.bind (run row8434Orientation.signs 21 0x80b7b095b04350626591509151a0b48751a4a1749174a074607450747691b07190718071407187417031) = box8434_11_gram41_run0 :=
  box8434_11_gram41_run0_eq

def box8434_11_gram41 : Tree 12 := .close 21 0x80b7b095b04350626591509151a0b48751a4a1749174a074607450747691b07190718071407187417031
private theorem box8434_11_gram41_checked : box8434_11_gram41.checkToFrom row8434Orientation.signs (fun _ => false) box8434_11_gram40_left = true :=
  Tree.checkToFrom_close_eq box8434_11_gram41_run (by decide +kernel)

private def box8434_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_11_gram40_right.bind (run row8434Orientation.signs 31 0x90b5b074b483b043506283a165916091437190717031403151a061a8a397a097b38791a451a49374a17490745074a8437143837143719071407187417031))).map Grid.toRows)
private def box8434_11_gram42_run0 : Option (Grid 12) := box8434_11_gram42_run0Rows.map Grid.ofRows
private theorem box8434_11_gram42_run0_eq : (box8434_11_gram40_right.bind (run row8434Orientation.signs 31 0x90b5b074b483b043506283a165916091437190717031403151a061a8a397a097b38791a451a49374a17490745074a8437143837143719071407187417031)) = box8434_11_gram42_run0 := by decide +kernel

private theorem box8434_11_gram42_run : box8434_11_gram40_right.bind (run row8434Orientation.signs 31 0x90b5b074b483b043506283a165916091437190717031403151a061a8a397a097b38791a451a49374a17490745074a8437143837143719071407187417031) = box8434_11_gram42_run0 :=
  box8434_11_gram42_run0_eq

def box8434_11_gram42 : Tree 12 := .close 31 0x90b5b074b483b043506283a165916091437190717031403151a061a8a397a097b38791a451a49374a17490745074a8437143837143719071407187417031
private theorem box8434_11_gram42_checked : box8434_11_gram42.checkToFrom row8434Orientation.signs (fun _ => false) box8434_11_gram40_right = true :=
  Tree.checkToFrom_close_eq box8434_11_gram42_run (by decide +kernel)

def box8434_11_gram40 : Tree 12 := .split 7 0x83a6b18461a8b487648787418341 1 7 (85668225243724) box8434_11_gram41 box8434_11_gram42
private theorem box8434_11_gram40_checked : box8434_11_gram40.checkToFrom row8434Orientation.signs (fun _ => false) box8434_11_gram36_right = true :=
  Tree.checkToFrom_split_eq box8434_11_gram40_run box8434_11_gram40_left_eq box8434_11_gram40_right_eq box8434_11_gram41_checked box8434_11_gram42_checked

def box8434_11_gram36 : Tree 12 := .split 1 0x6397 1 8 (191203019306676) box8434_11_gram37 box8434_11_gram40
private theorem box8434_11_gram36_checked : box8434_11_gram36.checkToFrom row8434Orientation.signs (fun _ => false) box8434_11_gram32_right = true :=
  Tree.checkToFrom_split_eq box8434_11_gram36_run box8434_11_gram36_left_eq box8434_11_gram36_right_eq box8434_11_gram37_checked box8434_11_gram40_checked

def box8434_11_gram32 : Tree 12 := .split 33 0xa397a097a17490745074b07371434371907140717031403151b991a451a49374a1747143437171434371714343717143437190414031a19793a4b174917471434371 1 8 (174184924591645) box8434_11_gram33 box8434_11_gram36
private theorem box8434_11_gram32_checked : box8434_11_gram32.checkToFrom row8434Orientation.signs (fun _ => false) box8434_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box8434_11_gram32_run box8434_11_gram32_left_eq box8434_11_gram32_right_eq box8434_11_gram33_checked box8434_11_gram36_checked

def box8434_11_gram16 : Tree 12 := .split 2 0xb1846184 1 7 (69737818796687) box8434_11_gram17 box8434_11_gram32
private theorem box8434_11_gram16_checked : box8434_11_gram16.checkToFrom row8434Orientation.signs (fun _ => false) box8434_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box8434_11_gram16_run box8434_11_gram16_left_eq box8434_11_gram16_right_eq box8434_11_gram17_checked box8434_11_gram32_checked

def box8434_11_gram0 : Tree 12 := .split 16 0x403121303210714343712130321054b9648787a6ba9575b49874b37481742130 1 8 (140148735161584) box8434_11_gram1 box8434_11_gram16
private theorem box8434_11_gram0_checked : box8434_11_gram0.checkToFrom row8434Orientation.signs (fun _ => false) box8434_11_start = true :=
  Tree.checkToFrom_split_eq box8434_11_gram0_run box8434_11_gram0_left_eq box8434_11_gram0_right_eq box8434_11_gram1_checked box8434_11_gram16_checked

def box8434_11 : CoherenceTree 12 := .box box8434_11_gram0

theorem box8434_11_checked : box8434_11.withAngles row8434Pattern row8434Orientation.signs row8434Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8434Pattern) (s := row8434Orientation.signs) (cuts := row8434Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box8434_11_gram0)
    box8434_11_start_eq box8434_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
