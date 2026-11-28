module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Box14.Bounds

/-! # Gram checks for row 8434 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8434_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram0_left.bind (run row8434Orientation.signs 3 0xa18471846184))).map Grid.toRows)
private def box8434_14_gram1_run0 : Option (Grid 12) := box8434_14_gram1_run0Rows.map Grid.ofRows
private theorem box8434_14_gram1_run0_eq : (box8434_14_gram0_left.bind (run row8434Orientation.signs 3 0xa18471846184)) = box8434_14_gram1_run0 := by decide +kernel

private theorem box8434_14_gram1_run : box8434_14_gram0_left.bind (run row8434Orientation.signs 3 0xa18471846184) = box8434_14_gram1_run0 :=
  box8434_14_gram1_run0_eq

private def box8434_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram1_run0 0 0 1 7 (64373691839567) false).map Grid.toRows)
private def box8434_14_gram1_left : Option (Grid 12) := box8434_14_gram1_leftRows.map Grid.ofRows
private theorem box8434_14_gram1_left_eq : splitChild? row8434Orientation.signs box8434_14_gram1_run0 0 0 1 7 (64373691839567) false = box8434_14_gram1_left := by decide +kernel

private def box8434_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram1_run0 0 0 1 7 (64373691839567) true).map Grid.toRows)
private def box8434_14_gram1_right : Option (Grid 12) := box8434_14_gram1_rightRows.map Grid.ofRows
private theorem box8434_14_gram1_right_eq : splitChild? row8434Orientation.signs box8434_14_gram1_run0 0 0 1 7 (64373691839567) true = box8434_14_gram1_right := by decide +kernel

private def box8434_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram1_left.bind (run row8434Orientation.signs 5 0xa041904191a451a4a174))).map Grid.toRows)
private def box8434_14_gram2_run0 : Option (Grid 12) := box8434_14_gram2_run0Rows.map Grid.ofRows
private theorem box8434_14_gram2_run0_eq : (box8434_14_gram1_left.bind (run row8434Orientation.signs 5 0xa041904191a451a4a174)) = box8434_14_gram2_run0 := by decide +kernel

private theorem box8434_14_gram2_run : box8434_14_gram1_left.bind (run row8434Orientation.signs 5 0xa041904191a451a4a174) = box8434_14_gram2_run0 :=
  box8434_14_gram2_run0_eq

private def box8434_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram2_run0 0 0 1 8 (114444398544473) false).map Grid.toRows)
private def box8434_14_gram2_left : Option (Grid 12) := box8434_14_gram2_leftRows.map Grid.ofRows
private theorem box8434_14_gram2_left_eq : splitChild? row8434Orientation.signs box8434_14_gram2_run0 0 0 1 8 (114444398544473) false = box8434_14_gram2_left := by decide +kernel

private def box8434_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram2_run0 0 0 1 8 (114444398544473) true).map Grid.toRows)
private def box8434_14_gram2_right : Option (Grid 12) := box8434_14_gram2_rightRows.map Grid.ofRows
private theorem box8434_14_gram2_right_eq : splitChild? row8434Orientation.signs box8434_14_gram2_run0 0 0 1 8 (114444398544473) true = box8434_14_gram2_right := by decide +kernel

private def box8434_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram2_left.bind (run row8434Orientation.signs 4 0x61a8a87498418741))).map Grid.toRows)
private def box8434_14_gram3_run0 : Option (Grid 12) := box8434_14_gram3_run0Rows.map Grid.ofRows
private theorem box8434_14_gram3_run0_eq : (box8434_14_gram2_left.bind (run row8434Orientation.signs 4 0x61a8a87498418741)) = box8434_14_gram3_run0 := by decide +kernel

private theorem box8434_14_gram3_run : box8434_14_gram2_left.bind (run row8434Orientation.signs 4 0x61a8a87498418741) = box8434_14_gram3_run0 :=
  box8434_14_gram3_run0_eq

private def box8434_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram3_run0 0 0 1 7 (46576027049138) false).map Grid.toRows)
private def box8434_14_gram3_left : Option (Grid 12) := box8434_14_gram3_leftRows.map Grid.ofRows
private theorem box8434_14_gram3_left_eq : splitChild? row8434Orientation.signs box8434_14_gram3_run0 0 0 1 7 (46576027049138) false = box8434_14_gram3_left := by decide +kernel

private def box8434_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram3_run0 0 0 1 7 (46576027049138) true).map Grid.toRows)
private def box8434_14_gram3_right : Option (Grid 12) := box8434_14_gram3_rightRows.map Grid.ofRows
private theorem box8434_14_gram3_right_eq : splitChild? row8434Orientation.signs box8434_14_gram3_run0 0 0 1 7 (46576027049138) true = box8434_14_gram3_right := by decide +kernel

private def box8434_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram3_left.bind (run row8434Orientation.signs 32 0xb952b29121303210219892868291926161702130321021989286769182916170928676918271617072a87296b1747691607161a8b487829691a4a8949874a174769187417031))).map Grid.toRows)
private def box8434_14_gram4_run0 : Option (Grid 12) := box8434_14_gram4_run0Rows.map Grid.ofRows
private theorem box8434_14_gram4_run0_eq : (box8434_14_gram3_left.bind (run row8434Orientation.signs 32 0xb952b29121303210219892868291926161702130321021989286769182916170928676918271617072a87296b1747691607161a8b487829691a4a8949874a174769187417031)) = box8434_14_gram4_run0 := by decide +kernel

private def box8434_14_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram4_run0.bind (run row8434Orientation.signs 3 0xb952b2912130))).map Grid.toRows)
private def box8434_14_gram4_run32 : Option (Grid 12) := box8434_14_gram4_run32Rows.map Grid.ofRows
private theorem box8434_14_gram4_run32_eq : (box8434_14_gram4_run0.bind (run row8434Orientation.signs 3 0xb952b2912130)) = box8434_14_gram4_run32 := by decide +kernel

private theorem box8434_14_gram4_run : box8434_14_gram3_left.bind (run row8434Orientation.signs 35 0xb952b29121303210219892868291926161702130321021989286769182916170928676918271617072a87296b1747691607161a8b487829691a4a8949874a174769187417031) = box8434_14_gram4_run32 :=
  run_from_eq row8434Orientation.signs 32 3 0xb952b29121303210219892868291926161702130321021989286769182916170928676918271617072a87296b1747691607161a8b487829691a4a8949874a174769187417031 box8434_14_gram4_run0_eq (box8434_14_gram4_run32_eq)

def box8434_14_gram4 : Tree 12 := .close 35 0xb952b29121303210219892868291926161702130321021989286769182916170928676918271617072a87296b1747691607161a8b487829691a4a8949874a174769187417031
private theorem box8434_14_gram4_checked : box8434_14_gram4.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box8434_14_gram4_run (by decide +kernel)

private def box8434_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram3_right.bind (run row8434Orientation.signs 15 0x829092809260609882968096908698749074907180716071407187417031))).map Grid.toRows)
private def box8434_14_gram5_run0 : Option (Grid 12) := box8434_14_gram5_run0Rows.map Grid.ofRows
private theorem box8434_14_gram5_run0_eq : (box8434_14_gram3_right.bind (run row8434Orientation.signs 15 0x829092809260609882968096908698749074907180716071407187417031)) = box8434_14_gram5_run0 := by decide +kernel

private theorem box8434_14_gram5_run : box8434_14_gram3_right.bind (run row8434Orientation.signs 15 0x829092809260609882968096908698749074907180716071407187417031) = box8434_14_gram5_run0 :=
  box8434_14_gram5_run0_eq

def box8434_14_gram5 : Tree 12 := .close 15 0x829092809260609882968096908698749074907180716071407187417031
private theorem box8434_14_gram5_checked : box8434_14_gram5.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram3_right = true :=
  Tree.checkToFrom_close_eq box8434_14_gram5_run (by decide +kernel)

def box8434_14_gram3 : Tree 12 := .split 4 0x61a8a87498418741 1 7 (46576027049138) box8434_14_gram4 box8434_14_gram5
private theorem box8434_14_gram3_checked : box8434_14_gram3.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box8434_14_gram3_run box8434_14_gram3_left_eq box8434_14_gram3_right_eq box8434_14_gram4_checked box8434_14_gram5_checked

private def box8434_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram2_right.bind (run row8434Orientation.signs 1 0x9841))).map Grid.toRows)
private def box8434_14_gram6_run0 : Option (Grid 12) := box8434_14_gram6_run0Rows.map Grid.ofRows
private theorem box8434_14_gram6_run0_eq : (box8434_14_gram2_right.bind (run row8434Orientation.signs 1 0x9841)) = box8434_14_gram6_run0 := by decide +kernel

private theorem box8434_14_gram6_run : box8434_14_gram2_right.bind (run row8434Orientation.signs 1 0x9841) = box8434_14_gram6_run0 :=
  box8434_14_gram6_run0_eq

private def box8434_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram6_run0 0 0 1 7 (46576027049138) false).map Grid.toRows)
private def box8434_14_gram6_left : Option (Grid 12) := box8434_14_gram6_leftRows.map Grid.ofRows
private theorem box8434_14_gram6_left_eq : splitChild? row8434Orientation.signs box8434_14_gram6_run0 0 0 1 7 (46576027049138) false = box8434_14_gram6_left := by decide +kernel

private def box8434_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram6_run0 0 0 1 7 (46576027049138) true).map Grid.toRows)
private def box8434_14_gram6_right : Option (Grid 12) := box8434_14_gram6_rightRows.map Grid.ofRows
private theorem box8434_14_gram6_right_eq : splitChild? row8434Orientation.signs box8434_14_gram6_run0 0 0 1 7 (46576027049138) true = box8434_14_gram6_right := by decide +kernel

private def box8434_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram6_left.bind (run row8434Orientation.signs 9 0x61a891a451a4a174a0749074b07340717031))).map Grid.toRows)
private def box8434_14_gram7_run0 : Option (Grid 12) := box8434_14_gram7_run0Rows.map Grid.ofRows
private theorem box8434_14_gram7_run0_eq : (box8434_14_gram6_left.bind (run row8434Orientation.signs 9 0x61a891a451a4a174a0749074b07340717031)) = box8434_14_gram7_run0 := by decide +kernel

private theorem box8434_14_gram7_run : box8434_14_gram6_left.bind (run row8434Orientation.signs 9 0x61a891a451a4a174a0749074b07340717031) = box8434_14_gram7_run0 :=
  box8434_14_gram7_run0_eq

private def box8434_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram7_run0 0 0 1 8 (130258569077478) false).map Grid.toRows)
private def box8434_14_gram7_left : Option (Grid 12) := box8434_14_gram7_leftRows.map Grid.ofRows
private theorem box8434_14_gram7_left_eq : splitChild? row8434Orientation.signs box8434_14_gram7_run0 0 0 1 8 (130258569077478) false = box8434_14_gram7_left := by decide +kernel

private def box8434_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram7_run0 0 0 1 8 (130258569077478) true).map Grid.toRows)
private def box8434_14_gram7_right : Option (Grid 12) := box8434_14_gram7_rightRows.map Grid.ofRows
private theorem box8434_14_gram7_right_eq : splitChild? row8434Orientation.signs box8434_14_gram7_run0 0 0 1 8 (130258569077478) true = box8434_14_gram7_right := by decide +kernel

private def box8434_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram7_left.bind (run row8434Orientation.signs 9 0x50626591607161a8b487a894987476918741))).map Grid.toRows)
private def box8434_14_gram8_run0 : Option (Grid 12) := box8434_14_gram8_run0Rows.map Grid.ofRows
private theorem box8434_14_gram8_run0_eq : (box8434_14_gram7_left.bind (run row8434Orientation.signs 9 0x50626591607161a8b487a894987476918741)) = box8434_14_gram8_run0 := by decide +kernel

private theorem box8434_14_gram8_run : box8434_14_gram7_left.bind (run row8434Orientation.signs 9 0x50626591607161a8b487a894987476918741) = box8434_14_gram8_run0 :=
  box8434_14_gram8_run0_eq

private def box8434_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram8_run0 0 0 1 7 (37677194653924) false).map Grid.toRows)
private def box8434_14_gram8_left : Option (Grid 12) := box8434_14_gram8_leftRows.map Grid.ofRows
private theorem box8434_14_gram8_left_eq : splitChild? row8434Orientation.signs box8434_14_gram8_run0 0 0 1 7 (37677194653924) false = box8434_14_gram8_left := by decide +kernel

private def box8434_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram8_run0 0 0 1 7 (37677194653924) true).map Grid.toRows)
private def box8434_14_gram8_right : Option (Grid 12) := box8434_14_gram8_rightRows.map Grid.ofRows
private theorem box8434_14_gram8_right_eq : splitChild? row8434Orientation.signs box8434_14_gram8_run0 0 0 1 7 (37677194653924) true = box8434_14_gram8_right := by decide +kernel

private def box8434_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram8_left.bind (run row8434Orientation.signs 14 0x605250a16591607151a0617051b9b187b174a0747691407187417031))).map Grid.toRows)
private def box8434_14_gram9_run0 : Option (Grid 12) := box8434_14_gram9_run0Rows.map Grid.ofRows
private theorem box8434_14_gram9_run0_eq : (box8434_14_gram8_left.bind (run row8434Orientation.signs 14 0x605250a16591607151a0617051b9b187b174a0747691407187417031)) = box8434_14_gram9_run0 := by decide +kernel

private theorem box8434_14_gram9_run : box8434_14_gram8_left.bind (run row8434Orientation.signs 14 0x605250a16591607151a0617051b9b187b174a0747691407187417031) = box8434_14_gram9_run0 :=
  box8434_14_gram9_run0_eq

def box8434_14_gram9 : Tree 12 := .close 14 0x605250a16591607151a0617051b9b187b174a0747691407187417031
private theorem box8434_14_gram9_checked : box8434_14_gram9.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box8434_14_gram9_run (by decide +kernel)

private def box8434_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram8_right.bind (run row8434Orientation.signs 11 0x60526591607151a0617050b9b074a074907140717031))).map Grid.toRows)
private def box8434_14_gram10_run0 : Option (Grid 12) := box8434_14_gram10_run0Rows.map Grid.ofRows
private theorem box8434_14_gram10_run0_eq : (box8434_14_gram8_right.bind (run row8434Orientation.signs 11 0x60526591607151a0617050b9b074a074907140717031)) = box8434_14_gram10_run0 := by decide +kernel

private theorem box8434_14_gram10_run : box8434_14_gram8_right.bind (run row8434Orientation.signs 11 0x60526591607151a0617050b9b074a074907140717031) = box8434_14_gram10_run0 :=
  box8434_14_gram10_run0_eq

def box8434_14_gram10 : Tree 12 := .close 11 0x60526591607151a0617050b9b074a074907140717031
private theorem box8434_14_gram10_checked : box8434_14_gram10.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box8434_14_gram10_run (by decide +kernel)

def box8434_14_gram8 : Tree 12 := .split 9 0x50626591607161a8b487a894987476918741 1 7 (37677194653924) box8434_14_gram9 box8434_14_gram10
private theorem box8434_14_gram8_checked : box8434_14_gram8.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram7_left = true :=
  Tree.checkToFrom_split_eq box8434_14_gram8_run box8434_14_gram8_left_eq box8434_14_gram8_right_eq box8434_14_gram9_checked box8434_14_gram10_checked

private def box8434_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram7_right.bind (run row8434Orientation.signs 20 0x652050b990b1b0a55062659151b9ba74ba91b971b0716071b187b174b074769161a8b487a8418741))).map Grid.toRows)
private def box8434_14_gram11_run0 : Option (Grid 12) := box8434_14_gram11_run0Rows.map Grid.ofRows
private theorem box8434_14_gram11_run0_eq : (box8434_14_gram7_right.bind (run row8434Orientation.signs 20 0x652050b990b1b0a55062659151b9ba74ba91b971b0716071b187b174b074769161a8b487a8418741)) = box8434_14_gram11_run0 := by decide +kernel

private theorem box8434_14_gram11_run : box8434_14_gram7_right.bind (run row8434Orientation.signs 20 0x652050b990b1b0a55062659151b9ba74ba91b971b0716071b187b174b074769161a8b487a8418741) = box8434_14_gram11_run0 :=
  box8434_14_gram11_run0_eq

private def box8434_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram11_run0 0 0 1 7 (37677194653924) false).map Grid.toRows)
private def box8434_14_gram11_left : Option (Grid 12) := box8434_14_gram11_leftRows.map Grid.ofRows
private theorem box8434_14_gram11_left_eq : splitChild? row8434Orientation.signs box8434_14_gram11_run0 0 0 1 7 (37677194653924) false = box8434_14_gram11_left := by decide +kernel

private def box8434_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram11_run0 0 0 1 7 (37677194653924) true).map Grid.toRows)
private def box8434_14_gram11_right : Option (Grid 12) := box8434_14_gram11_rightRows.map Grid.ofRows
private theorem box8434_14_gram11_right_eq : splitChild? row8434Orientation.signs box8434_14_gram11_run0 0 0 1 7 (37677194653924) true = box8434_14_gram11_right := by decide +kernel

private def box8434_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram11_left.bind (run row8434Orientation.signs 15 0xb741b480b17070b880b7b187b087b0a5a074506280716071407187417031))).map Grid.toRows)
private def box8434_14_gram12_run0 : Option (Grid 12) := box8434_14_gram12_run0Rows.map Grid.ofRows
private theorem box8434_14_gram12_run0_eq : (box8434_14_gram11_left.bind (run row8434Orientation.signs 15 0xb741b480b17070b880b7b187b087b0a5a074506280716071407187417031)) = box8434_14_gram12_run0 := by decide +kernel

private theorem box8434_14_gram12_run : box8434_14_gram11_left.bind (run row8434Orientation.signs 15 0xb741b480b17070b880b7b187b087b0a5a074506280716071407187417031) = box8434_14_gram12_run0 :=
  box8434_14_gram12_run0_eq

def box8434_14_gram12 : Tree 12 := .close 15 0xb741b480b17070b880b7b187b087b0a5a074506280716071407187417031
private theorem box8434_14_gram12_checked : box8434_14_gram12.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram11_left = true :=
  Tree.checkToFrom_close_eq box8434_14_gram12_run (by decide +kernel)

private def box8434_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram11_right.bind (run row8434Orientation.signs 6 0xb09590745062b07160717031))).map Grid.toRows)
private def box8434_14_gram13_run0 : Option (Grid 12) := box8434_14_gram13_run0Rows.map Grid.ofRows
private theorem box8434_14_gram13_run0_eq : (box8434_14_gram11_right.bind (run row8434Orientation.signs 6 0xb09590745062b07160717031)) = box8434_14_gram13_run0 := by decide +kernel

private theorem box8434_14_gram13_run : box8434_14_gram11_right.bind (run row8434Orientation.signs 6 0xb09590745062b07160717031) = box8434_14_gram13_run0 :=
  box8434_14_gram13_run0_eq

def box8434_14_gram13 : Tree 12 := .close 6 0xb09590745062b07160717031
private theorem box8434_14_gram13_checked : box8434_14_gram13.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram11_right = true :=
  Tree.checkToFrom_close_eq box8434_14_gram13_run (by decide +kernel)

def box8434_14_gram11 : Tree 12 := .split 20 0x652050b990b1b0a55062659151b9ba74ba91b971b0716071b187b174b074769161a8b487a8418741 1 7 (37677194653924) box8434_14_gram12 box8434_14_gram13
private theorem box8434_14_gram11_checked : box8434_14_gram11.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box8434_14_gram11_run box8434_14_gram11_left_eq box8434_14_gram11_right_eq box8434_14_gram12_checked box8434_14_gram13_checked

def box8434_14_gram7 : Tree 12 := .split 9 0x61a891a451a4a174a0749074b07340717031 1 8 (130258569077478) box8434_14_gram8 box8434_14_gram11
private theorem box8434_14_gram7_checked : box8434_14_gram7.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box8434_14_gram7_run box8434_14_gram7_left_eq box8434_14_gram7_right_eq box8434_14_gram8_checked box8434_14_gram11_checked

private def box8434_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram6_right.bind (run row8434Orientation.signs 32 0x705454a350626052659151a053405310507450626591607151a0617053a9a39793745062769161a860a893a491a4a8949874a174a07443718071407187417031))).map Grid.toRows)
private def box8434_14_gram14_run0 : Option (Grid 12) := box8434_14_gram14_run0Rows.map Grid.ofRows
private theorem box8434_14_gram14_run0_eq : (box8434_14_gram6_right.bind (run row8434Orientation.signs 32 0x705454a350626052659151a053405310507450626591607151a0617053a9a39793745062769161a860a893a491a4a8949874a174a07443718071407187417031)) = box8434_14_gram14_run0 := by decide +kernel

private theorem box8434_14_gram14_run : box8434_14_gram6_right.bind (run row8434Orientation.signs 32 0x705454a350626052659151a053405310507450626591607151a0617053a9a39793745062769161a860a893a491a4a8949874a174a07443718071407187417031) = box8434_14_gram14_run0 :=
  box8434_14_gram14_run0_eq

def box8434_14_gram14 : Tree 12 := .close 32 0x705454a350626052659151a053405310507450626591607151a0617053a9a39793745062769161a860a893a491a4a8949874a174a07443718071407187417031
private theorem box8434_14_gram14_checked : box8434_14_gram14.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box8434_14_gram14_run (by decide +kernel)

def box8434_14_gram6 : Tree 12 := .split 1 0x9841 1 7 (46576027049138) box8434_14_gram7 box8434_14_gram14
private theorem box8434_14_gram6_checked : box8434_14_gram6.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box8434_14_gram6_run box8434_14_gram6_left_eq box8434_14_gram6_right_eq box8434_14_gram7_checked box8434_14_gram14_checked

def box8434_14_gram2 : Tree 12 := .split 5 0xa041904191a451a4a174 1 8 (114444398544473) box8434_14_gram3 box8434_14_gram6
private theorem box8434_14_gram2_checked : box8434_14_gram2.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box8434_14_gram2_run box8434_14_gram2_left_eq box8434_14_gram2_right_eq box8434_14_gram3_checked box8434_14_gram6_checked

private def box8434_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram1_right.bind (run row8434Orientation.signs 10 0x98a19041a874a17491748174b073a07387417031))).map Grid.toRows)
private def box8434_14_gram15_run0 : Option (Grid 12) := box8434_14_gram15_run0Rows.map Grid.ofRows
private theorem box8434_14_gram15_run0_eq : (box8434_14_gram1_right.bind (run row8434Orientation.signs 10 0x98a19041a874a17491748174b073a07387417031)) = box8434_14_gram15_run0 := by decide +kernel

private theorem box8434_14_gram15_run : box8434_14_gram1_right.bind (run row8434Orientation.signs 10 0x98a19041a874a17491748174b073a07387417031) = box8434_14_gram15_run0 :=
  box8434_14_gram15_run0_eq

private def box8434_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram15_run0 0 0 1 8 (127702436274875) false).map Grid.toRows)
private def box8434_14_gram15_left : Option (Grid 12) := box8434_14_gram15_leftRows.map Grid.ofRows
private theorem box8434_14_gram15_left_eq : splitChild? row8434Orientation.signs box8434_14_gram15_run0 0 0 1 8 (127702436274875) false = box8434_14_gram15_left := by decide +kernel

private def box8434_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram15_run0 0 0 1 8 (127702436274875) true).map Grid.toRows)
private def box8434_14_gram15_right : Option (Grid 12) := box8434_14_gram15_rightRows.map Grid.ofRows
private theorem box8434_14_gram15_right_eq : splitChild? row8434Orientation.signs box8434_14_gram15_run0 0 0 1 8 (127702436274875) true = box8434_14_gram15_right := by decide +kernel

private def box8434_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram15_left.bind (run row8434Orientation.signs 32 0x6052659151a051b950b961a860a8a0979086b0a591a451a4a894b184ba749874a174b074a0749074b043506290718071607140718741703176a861a8b487a89471848741))).map Grid.toRows)
private def box8434_14_gram16_run0 : Option (Grid 12) := box8434_14_gram16_run0Rows.map Grid.ofRows
private theorem box8434_14_gram16_run0_eq : (box8434_14_gram15_left.bind (run row8434Orientation.signs 32 0x6052659151a051b950b961a860a8a0979086b0a591a451a4a894b184ba749874a174b074a0749074b043506290718071607140718741703176a861a8b487a89471848741)) = box8434_14_gram16_run0 := by decide +kernel

private def box8434_14_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram16_run0.bind (run row8434Orientation.signs 2 0x60526591))).map Grid.toRows)
private def box8434_14_gram16_run32 : Option (Grid 12) := box8434_14_gram16_run32Rows.map Grid.ofRows
private theorem box8434_14_gram16_run32_eq : (box8434_14_gram16_run0.bind (run row8434Orientation.signs 2 0x60526591)) = box8434_14_gram16_run32 := by decide +kernel

private theorem box8434_14_gram16_run : box8434_14_gram15_left.bind (run row8434Orientation.signs 34 0x6052659151a051b950b961a860a8a0979086b0a591a451a4a894b184ba749874a174b074a0749074b043506290718071607140718741703176a861a8b487a89471848741) = box8434_14_gram16_run32 :=
  run_from_eq row8434Orientation.signs 32 2 0x6052659151a051b950b961a860a8a0979086b0a591a451a4a894b184ba749874a174b074a0749074b043506290718071607140718741703176a861a8b487a89471848741 box8434_14_gram16_run0_eq (box8434_14_gram16_run32_eq)

def box8434_14_gram16 : Tree 12 := .close 34 0x6052659151a051b950b961a860a8a0979086b0a591a451a4a894b184ba749874a174b074a0749074b043506290718071607140718741703176a861a8b487a89471848741
private theorem box8434_14_gram16_checked : box8434_14_gram16.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box8434_14_gram16_run (by decide +kernel)

private def box8434_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram15_right.bind (run row8434Orientation.signs 2 0x769161a8))).map Grid.toRows)
private def box8434_14_gram17_run0 : Option (Grid 12) := box8434_14_gram17_run0Rows.map Grid.ofRows
private theorem box8434_14_gram17_run0_eq : (box8434_14_gram15_right.bind (run row8434Orientation.signs 2 0x769161a8)) = box8434_14_gram17_run0 := by decide +kernel

private theorem box8434_14_gram17_run : box8434_14_gram15_right.bind (run row8434Orientation.signs 2 0x769161a8) = box8434_14_gram17_run0 :=
  box8434_14_gram17_run0_eq

private def box8434_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram17_run0 0 0 1 7 (82171356629996) false).map Grid.toRows)
private def box8434_14_gram17_left : Option (Grid 12) := box8434_14_gram17_leftRows.map Grid.ofRows
private theorem box8434_14_gram17_left_eq : splitChild? row8434Orientation.signs box8434_14_gram17_run0 0 0 1 7 (82171356629996) false = box8434_14_gram17_left := by decide +kernel

private def box8434_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram17_run0 0 0 1 7 (82171356629996) true).map Grid.toRows)
private def box8434_14_gram17_right : Option (Grid 12) := box8434_14_gram17_rightRows.map Grid.ofRows
private theorem box8434_14_gram17_right_eq : splitChild? row8434Orientation.signs box8434_14_gram17_run0 0 0 1 7 (82171356629996) true = box8434_14_gram17_right := by decide +kernel

private def box8434_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram17_left.bind (run row8434Orientation.signs 25 0xb095b074b04350626052659151a061a860a8b48791a451a4a8949874a174a074507450624371907180716071407187417031))).map Grid.toRows)
private def box8434_14_gram18_run0 : Option (Grid 12) := box8434_14_gram18_run0Rows.map Grid.ofRows
private theorem box8434_14_gram18_run0_eq : (box8434_14_gram17_left.bind (run row8434Orientation.signs 25 0xb095b074b04350626052659151a061a860a8b48791a451a4a8949874a174a074507450624371907180716071407187417031)) = box8434_14_gram18_run0 := by decide +kernel

private theorem box8434_14_gram18_run : box8434_14_gram17_left.bind (run row8434Orientation.signs 25 0xb095b074b04350626052659151a061a860a8b48791a451a4a8949874a174a074507450624371907180716071407187417031) = box8434_14_gram18_run0 :=
  box8434_14_gram18_run0_eq

def box8434_14_gram18 : Tree 12 := .close 25 0xb095b074b04350626052659151a061a860a8b48791a451a4a8949874a174a074507450624371907180716071407187417031
private theorem box8434_14_gram18_checked : box8434_14_gram18.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram17_left = true :=
  Tree.checkToFrom_close_eq box8434_14_gram18_run (by decide +kernel)

private def box8434_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram17_right.bind (run row8434Orientation.signs 32 0x8062605265918291509190718071607192618741703151a02170723076a861a8a0978296928691a451a4a8949874a174907450747143769172914371407187417031))).map Grid.toRows)
private def box8434_14_gram19_run0 : Option (Grid 12) := box8434_14_gram19_run0Rows.map Grid.ofRows
private theorem box8434_14_gram19_run0_eq : (box8434_14_gram17_right.bind (run row8434Orientation.signs 32 0x8062605265918291509190718071607192618741703151a02170723076a861a8a0978296928691a451a4a8949874a174907450747143769172914371407187417031)) = box8434_14_gram19_run0 := by decide +kernel

private def box8434_14_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram19_run0.bind (run row8434Orientation.signs 1 0x8062))).map Grid.toRows)
private def box8434_14_gram19_run32 : Option (Grid 12) := box8434_14_gram19_run32Rows.map Grid.ofRows
private theorem box8434_14_gram19_run32_eq : (box8434_14_gram19_run0.bind (run row8434Orientation.signs 1 0x8062)) = box8434_14_gram19_run32 := by decide +kernel

private theorem box8434_14_gram19_run : box8434_14_gram17_right.bind (run row8434Orientation.signs 33 0x8062605265918291509190718071607192618741703151a02170723076a861a8a0978296928691a451a4a8949874a174907450747143769172914371407187417031) = box8434_14_gram19_run32 :=
  run_from_eq row8434Orientation.signs 32 1 0x8062605265918291509190718071607192618741703151a02170723076a861a8a0978296928691a451a4a8949874a174907450747143769172914371407187417031 box8434_14_gram19_run0_eq (box8434_14_gram19_run32_eq)

def box8434_14_gram19 : Tree 12 := .close 33 0x8062605265918291509190718071607192618741703151a02170723076a861a8a0978296928691a451a4a8949874a174907450747143769172914371407187417031
private theorem box8434_14_gram19_checked : box8434_14_gram19.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram17_right = true :=
  Tree.checkToFrom_close_eq box8434_14_gram19_run (by decide +kernel)

def box8434_14_gram17 : Tree 12 := .split 2 0x769161a8 1 7 (82171356629996) box8434_14_gram18 box8434_14_gram19
private theorem box8434_14_gram17_checked : box8434_14_gram17.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram15_right = true :=
  Tree.checkToFrom_split_eq box8434_14_gram17_run box8434_14_gram17_left_eq box8434_14_gram17_right_eq box8434_14_gram18_checked box8434_14_gram19_checked

def box8434_14_gram15 : Tree 12 := .split 10 0x98a19041a874a17491748174b073a07387417031 1 8 (127702436274875) box8434_14_gram16 box8434_14_gram17
private theorem box8434_14_gram15_checked : box8434_14_gram15.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box8434_14_gram15_run box8434_14_gram15_left_eq box8434_14_gram15_right_eq box8434_14_gram16_checked box8434_14_gram17_checked

def box8434_14_gram1 : Tree 12 := .split 3 0xa18471846184 1 7 (64373691839567) box8434_14_gram2 box8434_14_gram15
theorem box8434_14_gram1_checked : box8434_14_gram1.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box8434_14_gram1_run box8434_14_gram1_left_eq box8434_14_gram1_right_eq box8434_14_gram2_checked box8434_14_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
