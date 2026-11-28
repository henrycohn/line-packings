module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Box15.Bounds

/-! # Gram checks for row 8434 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8434_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram0_left.bind (run row8434Orientation.signs 3 0xa18471846184))).map Grid.toRows)
private def box8434_15_gram1_run0 : Option (Grid 12) := box8434_15_gram1_run0Rows.map Grid.ofRows
private theorem box8434_15_gram1_run0_eq : (box8434_15_gram0_left.bind (run row8434Orientation.signs 3 0xa18471846184)) = box8434_15_gram1_run0 := by decide +kernel

private theorem box8434_15_gram1_run : box8434_15_gram0_left.bind (run row8434Orientation.signs 3 0xa18471846184) = box8434_15_gram1_run0 :=
  box8434_15_gram1_run0_eq

private def box8434_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram1_run0 0 0 1 7 (64159344056977) false).map Grid.toRows)
private def box8434_15_gram1_left : Option (Grid 12) := box8434_15_gram1_leftRows.map Grid.ofRows
private theorem box8434_15_gram1_left_eq : splitChild? row8434Orientation.signs box8434_15_gram1_run0 0 0 1 7 (64159344056977) false = box8434_15_gram1_left := by decide +kernel

private def box8434_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram1_run0 0 0 1 7 (64159344056977) true).map Grid.toRows)
private def box8434_15_gram1_right : Option (Grid 12) := box8434_15_gram1_rightRows.map Grid.ofRows
private theorem box8434_15_gram1_right_eq : splitChild? row8434Orientation.signs box8434_15_gram1_run0 0 0 1 7 (64159344056977) true = box8434_15_gram1_right := by decide +kernel

private def box8434_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram1_left.bind (run row8434Orientation.signs 7 0xa041904191a451a4a17440717031))).map Grid.toRows)
private def box8434_15_gram2_run0 : Option (Grid 12) := box8434_15_gram2_run0Rows.map Grid.ofRows
private theorem box8434_15_gram2_run0_eq : (box8434_15_gram1_left.bind (run row8434Orientation.signs 7 0xa041904191a451a4a17440717031)) = box8434_15_gram2_run0 := by decide +kernel

private theorem box8434_15_gram2_run : box8434_15_gram1_left.bind (run row8434Orientation.signs 7 0xa041904191a451a4a17440717031) = box8434_15_gram2_run0 :=
  box8434_15_gram2_run0_eq

private def box8434_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram2_run0 0 0 1 8 (117337190423833) false).map Grid.toRows)
private def box8434_15_gram2_left : Option (Grid 12) := box8434_15_gram2_leftRows.map Grid.ofRows
private theorem box8434_15_gram2_left_eq : splitChild? row8434Orientation.signs box8434_15_gram2_run0 0 0 1 8 (117337190423833) false = box8434_15_gram2_left := by decide +kernel

private def box8434_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram2_run0 0 0 1 8 (117337190423833) true).map Grid.toRows)
private def box8434_15_gram2_right : Option (Grid 12) := box8434_15_gram2_rightRows.map Grid.ofRows
private theorem box8434_15_gram2_right_eq : splitChild? row8434Orientation.signs box8434_15_gram2_run0 0 0 1 8 (117337190423833) true = box8434_15_gram2_right := by decide +kernel

private def box8434_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram2_left.bind (run row8434Orientation.signs 4 0x76a861a8a8949841))).map Grid.toRows)
private def box8434_15_gram3_run0 : Option (Grid 12) := box8434_15_gram3_run0Rows.map Grid.ofRows
private theorem box8434_15_gram3_run0_eq : (box8434_15_gram2_left.bind (run row8434Orientation.signs 4 0x76a861a8a8949841)) = box8434_15_gram3_run0 := by decide +kernel

private theorem box8434_15_gram3_run : box8434_15_gram2_left.bind (run row8434Orientation.signs 4 0x76a861a8a8949841) = box8434_15_gram3_run0 :=
  box8434_15_gram3_run0_eq

private def box8434_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram3_run0 0 0 1 7 (47017858005289) false).map Grid.toRows)
private def box8434_15_gram3_left : Option (Grid 12) := box8434_15_gram3_leftRows.map Grid.ofRows
private theorem box8434_15_gram3_left_eq : splitChild? row8434Orientation.signs box8434_15_gram3_run0 0 0 1 7 (47017858005289) false = box8434_15_gram3_left := by decide +kernel

private def box8434_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram3_run0 0 0 1 7 (47017858005289) true).map Grid.toRows)
private def box8434_15_gram3_right : Option (Grid 12) := box8434_15_gram3_rightRows.map Grid.ofRows
private theorem box8434_15_gram3_right_eq : splitChild? row8434Orientation.signs box8434_15_gram3_run0 0 0 1 7 (47017858005289) true = box8434_15_gram3_right := by decide +kernel

private def box8434_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram3_left.bind (run row8434Orientation.signs 32 0xb952b2912130321092868291213032102198928682919261617092867691829192868271607161707296b1747691607172a861a8b487829691a4a8949874a17487417031))).map Grid.toRows)
private def box8434_15_gram4_run0 : Option (Grid 12) := box8434_15_gram4_run0Rows.map Grid.ofRows
private theorem box8434_15_gram4_run0_eq : (box8434_15_gram3_left.bind (run row8434Orientation.signs 32 0xb952b2912130321092868291213032102198928682919261617092867691829192868271607161707296b1747691607172a861a8b487829691a4a8949874a17487417031)) = box8434_15_gram4_run0 := by decide +kernel

private def box8434_15_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram4_run0.bind (run row8434Orientation.signs 2 0xb952b291))).map Grid.toRows)
private def box8434_15_gram4_run32 : Option (Grid 12) := box8434_15_gram4_run32Rows.map Grid.ofRows
private theorem box8434_15_gram4_run32_eq : (box8434_15_gram4_run0.bind (run row8434Orientation.signs 2 0xb952b291)) = box8434_15_gram4_run32 := by decide +kernel

private theorem box8434_15_gram4_run : box8434_15_gram3_left.bind (run row8434Orientation.signs 34 0xb952b2912130321092868291213032102198928682919261617092867691829192868271607161707296b1747691607172a861a8b487829691a4a8949874a17487417031) = box8434_15_gram4_run32 :=
  run_from_eq row8434Orientation.signs 32 2 0xb952b2912130321092868291213032102198928682919261617092867691829192868271607161707296b1747691607172a861a8b487829691a4a8949874a17487417031 box8434_15_gram4_run0_eq (box8434_15_gram4_run32_eq)

def box8434_15_gram4 : Tree 12 := .close 34 0xb952b2912130321092868291213032102198928682919261617092867691829192868271607161707296b1747691607172a861a8b487829691a4a8949874a17487417031
private theorem box8434_15_gram4_checked : box8434_15_gram4.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box8434_15_gram4_run (by decide +kernel)

private def box8434_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram3_right.bind (run row8434Orientation.signs 25 0x9281925151a082902190926060a8a09782968096908691a4a8949874a1748174a07490745074506280716071407187417031))).map Grid.toRows)
private def box8434_15_gram5_run0 : Option (Grid 12) := box8434_15_gram5_run0Rows.map Grid.ofRows
private theorem box8434_15_gram5_run0_eq : (box8434_15_gram3_right.bind (run row8434Orientation.signs 25 0x9281925151a082902190926060a8a09782968096908691a4a8949874a1748174a07490745074506280716071407187417031)) = box8434_15_gram5_run0 := by decide +kernel

private theorem box8434_15_gram5_run : box8434_15_gram3_right.bind (run row8434Orientation.signs 25 0x9281925151a082902190926060a8a09782968096908691a4a8949874a1748174a07490745074506280716071407187417031) = box8434_15_gram5_run0 :=
  box8434_15_gram5_run0_eq

def box8434_15_gram5 : Tree 12 := .close 25 0x9281925151a082902190926060a8a09782968096908691a4a8949874a1748174a07490745074506280716071407187417031
private theorem box8434_15_gram5_checked : box8434_15_gram5.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram3_right = true :=
  Tree.checkToFrom_close_eq box8434_15_gram5_run (by decide +kernel)

def box8434_15_gram3 : Tree 12 := .split 4 0x76a861a8a8949841 1 7 (47017858005289) box8434_15_gram4 box8434_15_gram5
private theorem box8434_15_gram3_checked : box8434_15_gram3.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box8434_15_gram3_run box8434_15_gram3_left_eq box8434_15_gram3_right_eq box8434_15_gram4_checked box8434_15_gram5_checked

private def box8434_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram2_right.bind (run row8434Orientation.signs 3 0x769161a89841))).map Grid.toRows)
private def box8434_15_gram6_run0 : Option (Grid 12) := box8434_15_gram6_run0Rows.map Grid.ofRows
private theorem box8434_15_gram6_run0_eq : (box8434_15_gram2_right.bind (run row8434Orientation.signs 3 0x769161a89841)) = box8434_15_gram6_run0 := by decide +kernel

private theorem box8434_15_gram6_run : box8434_15_gram2_right.bind (run row8434Orientation.signs 3 0x769161a89841) = box8434_15_gram6_run0 :=
  box8434_15_gram6_run0_eq

private def box8434_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram6_run0 0 0 1 7 (47017858005289) false).map Grid.toRows)
private def box8434_15_gram6_left : Option (Grid 12) := box8434_15_gram6_leftRows.map Grid.ofRows
private theorem box8434_15_gram6_left_eq : splitChild? row8434Orientation.signs box8434_15_gram6_run0 0 0 1 7 (47017858005289) false = box8434_15_gram6_left := by decide +kernel

private def box8434_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram6_run0 0 0 1 7 (47017858005289) true).map Grid.toRows)
private def box8434_15_gram6_right : Option (Grid 12) := box8434_15_gram6_rightRows.map Grid.ofRows
private theorem box8434_15_gram6_right_eq : splitChild? row8434Orientation.signs box8434_15_gram6_run0 0 0 1 7 (47017858005289) true = box8434_15_gram6_right := by decide +kernel

private def box8434_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram6_left.bind (run row8434Orientation.signs 7 0x91a4a174a0749074b07340717031))).map Grid.toRows)
private def box8434_15_gram7_run0 : Option (Grid 12) := box8434_15_gram7_run0Rows.map Grid.ofRows
private theorem box8434_15_gram7_run0_eq : (box8434_15_gram6_left.bind (run row8434Orientation.signs 7 0x91a4a174a0749074b07340717031)) = box8434_15_gram7_run0 := by decide +kernel

private theorem box8434_15_gram7_run : box8434_15_gram6_left.bind (run row8434Orientation.signs 7 0x91a4a174a0749074b07340717031) = box8434_15_gram7_run0 :=
  box8434_15_gram7_run0_eq

private def box8434_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram7_run0 0 0 1 8 (132730801628100) false).map Grid.toRows)
private def box8434_15_gram7_left : Option (Grid 12) := box8434_15_gram7_leftRows.map Grid.ofRows
private theorem box8434_15_gram7_left_eq : splitChild? row8434Orientation.signs box8434_15_gram7_run0 0 0 1 8 (132730801628100) false = box8434_15_gram7_left := by decide +kernel

private def box8434_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram7_run0 0 0 1 8 (132730801628100) true).map Grid.toRows)
private def box8434_15_gram7_right : Option (Grid 12) := box8434_15_gram7_rightRows.map Grid.ofRows
private theorem box8434_15_gram7_right_eq : splitChild? row8434Orientation.signs box8434_15_gram7_run0 0 0 1 8 (132730801628100) true = box8434_15_gram7_right := by decide +kernel

private def box8434_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram7_left.bind (run row8434Orientation.signs 4 0x5062607161a8a841))).map Grid.toRows)
private def box8434_15_gram8_run0 : Option (Grid 12) := box8434_15_gram8_run0Rows.map Grid.ofRows
private theorem box8434_15_gram8_run0_eq : (box8434_15_gram7_left.bind (run row8434Orientation.signs 4 0x5062607161a8a841)) = box8434_15_gram8_run0 := by decide +kernel

private theorem box8434_15_gram8_run : box8434_15_gram7_left.bind (run row8434Orientation.signs 4 0x5062607161a8a841) = box8434_15_gram8_run0 :=
  box8434_15_gram8_run0_eq

private def box8434_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram8_run0 0 0 1 7 (38447114979445) false).map Grid.toRows)
private def box8434_15_gram8_left : Option (Grid 12) := box8434_15_gram8_leftRows.map Grid.ofRows
private theorem box8434_15_gram8_left_eq : splitChild? row8434Orientation.signs box8434_15_gram8_run0 0 0 1 7 (38447114979445) false = box8434_15_gram8_left := by decide +kernel

private def box8434_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram8_run0 0 0 1 7 (38447114979445) true).map Grid.toRows)
private def box8434_15_gram8_right : Option (Grid 12) := box8434_15_gram8_rightRows.map Grid.ofRows
private theorem box8434_15_gram8_right_eq : splitChild? row8434Orientation.signs box8434_15_gram8_run0 0 0 1 7 (38447114979445) true = box8434_15_gram8_right := by decide +kernel

private def box8434_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram8_left.bind (run row8434Orientation.signs 24 0x605250a16591607151a051b950b9b187b974b174b074506276916591607161a8b48751a4a8949874a074407187417031))).map Grid.toRows)
private def box8434_15_gram9_run0 : Option (Grid 12) := box8434_15_gram9_run0Rows.map Grid.ofRows
private theorem box8434_15_gram9_run0_eq : (box8434_15_gram8_left.bind (run row8434Orientation.signs 24 0x605250a16591607151a051b950b9b187b974b174b074506276916591607161a8b48751a4a8949874a074407187417031)) = box8434_15_gram9_run0 := by decide +kernel

private theorem box8434_15_gram9_run : box8434_15_gram8_left.bind (run row8434Orientation.signs 24 0x605250a16591607151a051b950b9b187b974b174b074506276916591607161a8b48751a4a8949874a074407187417031) = box8434_15_gram9_run0 :=
  box8434_15_gram9_run0_eq

def box8434_15_gram9 : Tree 12 := .close 24 0x605250a16591607151a051b950b9b187b974b174b074506276916591607161a8b48751a4a8949874a074407187417031
private theorem box8434_15_gram9_checked : box8434_15_gram9.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box8434_15_gram9_run (by decide +kernel)

private def box8434_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram8_right.bind (run row8434Orientation.signs 15 0x605250a16591607151a0617061a891a451a4a174a0747691607140717031))).map Grid.toRows)
private def box8434_15_gram10_run0 : Option (Grid 12) := box8434_15_gram10_run0Rows.map Grid.ofRows
private theorem box8434_15_gram10_run0_eq : (box8434_15_gram8_right.bind (run row8434Orientation.signs 15 0x605250a16591607151a0617061a891a451a4a174a0747691607140717031)) = box8434_15_gram10_run0 := by decide +kernel

private theorem box8434_15_gram10_run : box8434_15_gram8_right.bind (run row8434Orientation.signs 15 0x605250a16591607151a0617061a891a451a4a174a0747691607140717031) = box8434_15_gram10_run0 :=
  box8434_15_gram10_run0_eq

def box8434_15_gram10 : Tree 12 := .close 15 0x605250a16591607151a0617061a891a451a4a174a0747691607140717031
private theorem box8434_15_gram10_checked : box8434_15_gram10.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram8_right = true :=
  Tree.checkToFrom_close_eq box8434_15_gram10_run (by decide +kernel)

def box8434_15_gram8 : Tree 12 := .split 4 0x5062607161a8a841 1 7 (38447114979445) box8434_15_gram9 box8434_15_gram10
private theorem box8434_15_gram8_checked : box8434_15_gram8.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram7_left = true :=
  Tree.checkToFrom_split_eq box8434_15_gram8_run box8434_15_gram8_left_eq box8434_15_gram8_right_eq box8434_15_gram9_checked box8434_15_gram10_checked

private def box8434_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram7_right.bind (run row8434Orientation.signs 19 0x652050b9b0a55062659151b9ba74ba91b971b0716071b187b174b074769161a8b487a8418741))).map Grid.toRows)
private def box8434_15_gram11_run0 : Option (Grid 12) := box8434_15_gram11_run0Rows.map Grid.ofRows
private theorem box8434_15_gram11_run0_eq : (box8434_15_gram7_right.bind (run row8434Orientation.signs 19 0x652050b9b0a55062659151b9ba74ba91b971b0716071b187b174b074769161a8b487a8418741)) = box8434_15_gram11_run0 := by decide +kernel

private theorem box8434_15_gram11_run : box8434_15_gram7_right.bind (run row8434Orientation.signs 19 0x652050b9b0a55062659151b9ba74ba91b971b0716071b187b174b074769161a8b487a8418741) = box8434_15_gram11_run0 :=
  box8434_15_gram11_run0_eq

private def box8434_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram11_run0 0 0 1 7 (38447114979445) false).map Grid.toRows)
private def box8434_15_gram11_left : Option (Grid 12) := box8434_15_gram11_leftRows.map Grid.ofRows
private theorem box8434_15_gram11_left_eq : splitChild? row8434Orientation.signs box8434_15_gram11_run0 0 0 1 7 (38447114979445) false = box8434_15_gram11_left := by decide +kernel

private def box8434_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram11_run0 0 0 1 7 (38447114979445) true).map Grid.toRows)
private def box8434_15_gram11_right : Option (Grid 12) := box8434_15_gram11_rightRows.map Grid.ofRows
private theorem box8434_15_gram11_right_eq : splitChild? row8434Orientation.signs box8434_15_gram11_run0 0 0 1 7 (38447114979445) true = box8434_15_gram11_right := by decide +kernel

private def box8434_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram11_left.bind (run row8434Orientation.signs 13 0x605250a1659151a051b9b187a1749174a0746071407187417031))).map Grid.toRows)
private def box8434_15_gram12_run0 : Option (Grid 12) := box8434_15_gram12_run0Rows.map Grid.ofRows
private theorem box8434_15_gram12_run0_eq : (box8434_15_gram11_left.bind (run row8434Orientation.signs 13 0x605250a1659151a051b9b187a1749174a0746071407187417031)) = box8434_15_gram12_run0 := by decide +kernel

private theorem box8434_15_gram12_run : box8434_15_gram11_left.bind (run row8434Orientation.signs 13 0x605250a1659151a051b9b187a1749174a0746071407187417031) = box8434_15_gram12_run0 :=
  box8434_15_gram12_run0_eq

def box8434_15_gram12 : Tree 12 := .close 13 0x605250a1659151a051b9b187a1749174a0746071407187417031
private theorem box8434_15_gram12_checked : box8434_15_gram12.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box8434_15_gram12_run (by decide +kernel)

private def box8434_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram11_right.bind (run row8434Orientation.signs 7 0xb0a5a0745062b071607140717031))).map Grid.toRows)
private def box8434_15_gram13_run0 : Option (Grid 12) := box8434_15_gram13_run0Rows.map Grid.ofRows
private theorem box8434_15_gram13_run0_eq : (box8434_15_gram11_right.bind (run row8434Orientation.signs 7 0xb0a5a0745062b071607140717031)) = box8434_15_gram13_run0 := by decide +kernel

private theorem box8434_15_gram13_run : box8434_15_gram11_right.bind (run row8434Orientation.signs 7 0xb0a5a0745062b071607140717031) = box8434_15_gram13_run0 :=
  box8434_15_gram13_run0_eq

def box8434_15_gram13 : Tree 12 := .close 7 0xb0a5a0745062b071607140717031
private theorem box8434_15_gram13_checked : box8434_15_gram13.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box8434_15_gram13_run (by decide +kernel)

def box8434_15_gram11 : Tree 12 := .split 19 0x652050b9b0a55062659151b9ba74ba91b971b0716071b187b174b074769161a8b487a8418741 1 7 (38447114979445) box8434_15_gram12 box8434_15_gram13
private theorem box8434_15_gram11_checked : box8434_15_gram11.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box8434_15_gram11_run box8434_15_gram11_left_eq box8434_15_gram11_right_eq box8434_15_gram12_checked box8434_15_gram13_checked

def box8434_15_gram7 : Tree 12 := .split 7 0x91a4a174a0749074b07340717031 1 8 (132730801628100) box8434_15_gram8 box8434_15_gram11
private theorem box8434_15_gram7_checked : box8434_15_gram7.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box8434_15_gram7_run box8434_15_gram7_left_eq box8434_15_gram7_right_eq box8434_15_gram8_checked box8434_15_gram11_checked

private def box8434_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram6_right.bind (run row8434Orientation.signs 32 0x705454a3506260526591607151a06170754053405310506276916591607151a06170a397937450627691607161a893a491a4a8949874a174a07450744371407187417031))).map Grid.toRows)
private def box8434_15_gram14_run0 : Option (Grid 12) := box8434_15_gram14_run0Rows.map Grid.ofRows
private theorem box8434_15_gram14_run0_eq : (box8434_15_gram6_right.bind (run row8434Orientation.signs 32 0x705454a3506260526591607151a06170754053405310506276916591607151a06170a397937450627691607161a893a491a4a8949874a174a07450744371407187417031)) = box8434_15_gram14_run0 := by decide +kernel

private def box8434_15_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram14_run0.bind (run row8434Orientation.signs 2 0x705454a3))).map Grid.toRows)
private def box8434_15_gram14_run32 : Option (Grid 12) := box8434_15_gram14_run32Rows.map Grid.ofRows
private theorem box8434_15_gram14_run32_eq : (box8434_15_gram14_run0.bind (run row8434Orientation.signs 2 0x705454a3)) = box8434_15_gram14_run32 := by decide +kernel

private theorem box8434_15_gram14_run : box8434_15_gram6_right.bind (run row8434Orientation.signs 34 0x705454a3506260526591607151a06170754053405310506276916591607151a06170a397937450627691607161a893a491a4a8949874a174a07450744371407187417031) = box8434_15_gram14_run32 :=
  run_from_eq row8434Orientation.signs 32 2 0x705454a3506260526591607151a06170754053405310506276916591607151a06170a397937450627691607161a893a491a4a8949874a174a07450744371407187417031 box8434_15_gram14_run0_eq (box8434_15_gram14_run32_eq)

def box8434_15_gram14 : Tree 12 := .close 34 0x705454a3506260526591607151a06170754053405310506276916591607151a06170a397937450627691607161a893a491a4a8949874a174a07450744371407187417031
private theorem box8434_15_gram14_checked : box8434_15_gram14.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram6_right = true :=
  Tree.checkToFrom_close_eq box8434_15_gram14_run (by decide +kernel)

def box8434_15_gram6 : Tree 12 := .split 3 0x769161a89841 1 7 (47017858005289) box8434_15_gram7 box8434_15_gram14
private theorem box8434_15_gram6_checked : box8434_15_gram6.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box8434_15_gram6_run box8434_15_gram6_left_eq box8434_15_gram6_right_eq box8434_15_gram7_checked box8434_15_gram14_checked

def box8434_15_gram2 : Tree 12 := .split 7 0xa041904191a451a4a17440717031 1 8 (117337190423833) box8434_15_gram3 box8434_15_gram6
private theorem box8434_15_gram2_checked : box8434_15_gram2.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box8434_15_gram2_run box8434_15_gram2_left_eq box8434_15_gram2_right_eq box8434_15_gram3_checked box8434_15_gram6_checked

private def box8434_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram1_right.bind (run row8434Orientation.signs 12 0x98a191a490a4a874a1748174a074b073a073407187417031))).map Grid.toRows)
private def box8434_15_gram15_run0 : Option (Grid 12) := box8434_15_gram15_run0Rows.map Grid.ofRows
private theorem box8434_15_gram15_run0_eq : (box8434_15_gram1_right.bind (run row8434Orientation.signs 12 0x98a191a490a4a874a1748174a074b073a073407187417031)) = box8434_15_gram15_run0 := by decide +kernel

private theorem box8434_15_gram15_run : box8434_15_gram1_right.bind (run row8434Orientation.signs 12 0x98a191a490a4a874a1748174a074b073a073407187417031) = box8434_15_gram15_run0 :=
  box8434_15_gram15_run0_eq

private def box8434_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram15_run0 0 0 1 8 (130348048578930) false).map Grid.toRows)
private def box8434_15_gram15_left : Option (Grid 12) := box8434_15_gram15_leftRows.map Grid.ofRows
private theorem box8434_15_gram15_left_eq : splitChild? row8434Orientation.signs box8434_15_gram15_run0 0 0 1 8 (130348048578930) false = box8434_15_gram15_left := by decide +kernel

private def box8434_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram15_run0 0 0 1 8 (130348048578930) true).map Grid.toRows)
private def box8434_15_gram15_right : Option (Grid 12) := box8434_15_gram15_rightRows.map Grid.ofRows
private theorem box8434_15_gram15_right_eq : splitChild? row8434Orientation.signs box8434_15_gram15_run0 0 0 1 8 (130348048578930) true = box8434_15_gram15_right := by decide +kernel

private def box8434_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram15_left.bind (run row8434Orientation.signs 32 0x8062605265918291926151a021902170723061a8a097829672969286908691a451a4a8949874a17490745074506276918071607140718741703176a861a87184))).map Grid.toRows)
private def box8434_15_gram16_run0 : Option (Grid 12) := box8434_15_gram16_run0Rows.map Grid.ofRows
private theorem box8434_15_gram16_run0_eq : (box8434_15_gram15_left.bind (run row8434Orientation.signs 32 0x8062605265918291926151a021902170723061a8a097829672969286908691a451a4a8949874a17490745074506276918071607140718741703176a861a87184)) = box8434_15_gram16_run0 := by decide +kernel

private theorem box8434_15_gram16_run : box8434_15_gram15_left.bind (run row8434Orientation.signs 32 0x8062605265918291926151a021902170723061a8a097829672969286908691a451a4a8949874a17490745074506276918071607140718741703176a861a87184) = box8434_15_gram16_run0 :=
  box8434_15_gram16_run0_eq

def box8434_15_gram16 : Tree 12 := .close 32 0x8062605265918291926151a021902170723061a8a097829672969286908691a451a4a8949874a17490745074506276918071607140718741703176a861a87184
private theorem box8434_15_gram16_checked : box8434_15_gram16.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box8434_15_gram16_run (by decide +kernel)

private def box8434_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram15_right.bind (run row8434Orientation.signs 2 0x769161a8))).map Grid.toRows)
private def box8434_15_gram17_run0 : Option (Grid 12) := box8434_15_gram17_run0Rows.map Grid.ofRows
private theorem box8434_15_gram17_run0_eq : (box8434_15_gram15_right.bind (run row8434Orientation.signs 2 0x769161a8)) = box8434_15_gram17_run0 := by decide +kernel

private theorem box8434_15_gram17_run : box8434_15_gram15_right.bind (run row8434Orientation.signs 2 0x769161a8) = box8434_15_gram17_run0 :=
  box8434_15_gram17_run0_eq

private def box8434_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram17_run0 0 0 1 7 (81300830108664) false).map Grid.toRows)
private def box8434_15_gram17_left : Option (Grid 12) := box8434_15_gram17_leftRows.map Grid.ofRows
private theorem box8434_15_gram17_left_eq : splitChild? row8434Orientation.signs box8434_15_gram17_run0 0 0 1 7 (81300830108664) false = box8434_15_gram17_left := by decide +kernel

private def box8434_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram17_run0 0 0 1 7 (81300830108664) true).map Grid.toRows)
private def box8434_15_gram17_right : Option (Grid 12) := box8434_15_gram17_rightRows.map Grid.ofRows
private theorem box8434_15_gram17_right_eq : splitChild? row8434Orientation.signs box8434_15_gram17_run0 0 0 1 7 (81300830108664) true = box8434_15_gram17_right := by decide +kernel

private def box8434_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram17_left.bind (run row8434Orientation.signs 25 0xb095b074b0435062605265919071607151a061a8b48791a451a4a8949874a174a07450745062769143716071407187417031))).map Grid.toRows)
private def box8434_15_gram18_run0 : Option (Grid 12) := box8434_15_gram18_run0Rows.map Grid.ofRows
private theorem box8434_15_gram18_run0_eq : (box8434_15_gram17_left.bind (run row8434Orientation.signs 25 0xb095b074b0435062605265919071607151a061a8b48791a451a4a8949874a174a07450745062769143716071407187417031)) = box8434_15_gram18_run0 := by decide +kernel

private theorem box8434_15_gram18_run : box8434_15_gram17_left.bind (run row8434Orientation.signs 25 0xb095b074b0435062605265919071607151a061a8b48791a451a4a8949874a174a07450745062769143716071407187417031) = box8434_15_gram18_run0 :=
  box8434_15_gram18_run0_eq

def box8434_15_gram18 : Tree 12 := .close 25 0xb095b074b0435062605265919071607151a061a8b48791a451a4a8949874a174a07450745062769143716071407187417031
private theorem box8434_15_gram18_checked : box8434_15_gram18.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram17_left = true :=
  Tree.checkToFrom_close_eq box8434_15_gram18_run (by decide +kernel)

private def box8434_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram17_right.bind (run row8434Orientation.signs 31 0x806260526591829150919071807160719261703151a021a061a8a0978296a286928651a4a89491849874a174907471435062437190716071407187417031))).map Grid.toRows)
private def box8434_15_gram19_run0 : Option (Grid 12) := box8434_15_gram19_run0Rows.map Grid.ofRows
private theorem box8434_15_gram19_run0_eq : (box8434_15_gram17_right.bind (run row8434Orientation.signs 31 0x806260526591829150919071807160719261703151a021a061a8a0978296a286928651a4a89491849874a174907471435062437190716071407187417031)) = box8434_15_gram19_run0 := by decide +kernel

private theorem box8434_15_gram19_run : box8434_15_gram17_right.bind (run row8434Orientation.signs 31 0x806260526591829150919071807160719261703151a021a061a8a0978296a286928651a4a89491849874a174907471435062437190716071407187417031) = box8434_15_gram19_run0 :=
  box8434_15_gram19_run0_eq

def box8434_15_gram19 : Tree 12 := .close 31 0x806260526591829150919071807160719261703151a021a061a8a0978296a286928651a4a89491849874a174907471435062437190716071407187417031
private theorem box8434_15_gram19_checked : box8434_15_gram19.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram17_right = true :=
  Tree.checkToFrom_close_eq box8434_15_gram19_run (by decide +kernel)

def box8434_15_gram17 : Tree 12 := .split 2 0x769161a8 1 7 (81300830108664) box8434_15_gram18 box8434_15_gram19
private theorem box8434_15_gram17_checked : box8434_15_gram17.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram15_right = true :=
  Tree.checkToFrom_split_eq box8434_15_gram17_run box8434_15_gram17_left_eq box8434_15_gram17_right_eq box8434_15_gram18_checked box8434_15_gram19_checked

def box8434_15_gram15 : Tree 12 := .split 12 0x98a191a490a4a874a1748174a074b073a073407187417031 1 8 (130348048578930) box8434_15_gram16 box8434_15_gram17
private theorem box8434_15_gram15_checked : box8434_15_gram15.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box8434_15_gram15_run box8434_15_gram15_left_eq box8434_15_gram15_right_eq box8434_15_gram16_checked box8434_15_gram17_checked

def box8434_15_gram1 : Tree 12 := .split 3 0xa18471846184 1 7 (64159344056977) box8434_15_gram2 box8434_15_gram15
theorem box8434_15_gram1_checked : box8434_15_gram1.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box8434_15_gram1_run box8434_15_gram1_left_eq box8434_15_gram1_right_eq box8434_15_gram2_checked box8434_15_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
