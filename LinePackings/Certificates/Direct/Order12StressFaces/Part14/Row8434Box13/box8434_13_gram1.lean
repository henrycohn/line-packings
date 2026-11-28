module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Box13.Bounds

/-! # Gram checks for row 8434 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8434_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram0_left.bind (run row8434Orientation.signs 3 0xa18471846184))).map Grid.toRows)
private def box8434_13_gram1_run0 : Option (Grid 12) := box8434_13_gram1_run0Rows.map Grid.ofRows
private theorem box8434_13_gram1_run0_eq : (box8434_13_gram0_left.bind (run row8434Orientation.signs 3 0xa18471846184)) = box8434_13_gram1_run0 := by decide +kernel

private theorem box8434_13_gram1_run : box8434_13_gram0_left.bind (run row8434Orientation.signs 3 0xa18471846184) = box8434_13_gram1_run0 :=
  box8434_13_gram1_run0_eq

private def box8434_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_13_gram1_run0 0 0 1 7 (64594145433830) false).map Grid.toRows)
private def box8434_13_gram1_left : Option (Grid 12) := box8434_13_gram1_leftRows.map Grid.ofRows
private theorem box8434_13_gram1_left_eq : splitChild? row8434Orientation.signs box8434_13_gram1_run0 0 0 1 7 (64594145433830) false = box8434_13_gram1_left := by decide +kernel

private def box8434_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_13_gram1_run0 0 0 1 7 (64594145433830) true).map Grid.toRows)
private def box8434_13_gram1_right : Option (Grid 12) := box8434_13_gram1_rightRows.map Grid.ofRows
private theorem box8434_13_gram1_right_eq : splitChild? row8434Orientation.signs box8434_13_gram1_run0 0 0 1 7 (64594145433830) true = box8434_13_gram1_right := by decide +kernel

private def box8434_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram1_left.bind (run row8434Orientation.signs 7 0xa041904191a451a4a17440717031))).map Grid.toRows)
private def box8434_13_gram2_run0 : Option (Grid 12) := box8434_13_gram2_run0Rows.map Grid.ofRows
private theorem box8434_13_gram2_run0_eq : (box8434_13_gram1_left.bind (run row8434Orientation.signs 7 0xa041904191a451a4a17440717031)) = box8434_13_gram2_run0 := by decide +kernel

private theorem box8434_13_gram2_run : box8434_13_gram1_left.bind (run row8434Orientation.signs 7 0xa041904191a451a4a17440717031) = box8434_13_gram2_run0 :=
  box8434_13_gram2_run0_eq

private def box8434_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_13_gram2_run0 0 0 1 8 (111609922075424) false).map Grid.toRows)
private def box8434_13_gram2_left : Option (Grid 12) := box8434_13_gram2_leftRows.map Grid.ofRows
private theorem box8434_13_gram2_left_eq : splitChild? row8434Orientation.signs box8434_13_gram2_run0 0 0 1 8 (111609922075424) false = box8434_13_gram2_left := by decide +kernel

private def box8434_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_13_gram2_run0 0 0 1 8 (111609922075424) true).map Grid.toRows)
private def box8434_13_gram2_right : Option (Grid 12) := box8434_13_gram2_rightRows.map Grid.ofRows
private theorem box8434_13_gram2_right_eq : splitChild? row8434Orientation.signs box8434_13_gram2_run0 0 0 1 8 (111609922075424) true = box8434_13_gram2_right := by decide +kernel

private def box8434_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram2_left.bind (run row8434Orientation.signs 6 0x7296769172a861a8a8949841))).map Grid.toRows)
private def box8434_13_gram3_run0 : Option (Grid 12) := box8434_13_gram3_run0Rows.map Grid.ofRows
private theorem box8434_13_gram3_run0_eq : (box8434_13_gram2_left.bind (run row8434Orientation.signs 6 0x7296769172a861a8a8949841)) = box8434_13_gram3_run0 := by decide +kernel

private theorem box8434_13_gram3_run : box8434_13_gram2_left.bind (run row8434Orientation.signs 6 0x7296769172a861a8a8949841) = box8434_13_gram3_run0 :=
  box8434_13_gram3_run0_eq

private def box8434_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_13_gram3_run0 0 0 1 7 (46138218768079) false).map Grid.toRows)
private def box8434_13_gram3_left : Option (Grid 12) := box8434_13_gram3_leftRows.map Grid.ofRows
private theorem box8434_13_gram3_left_eq : splitChild? row8434Orientation.signs box8434_13_gram3_run0 0 0 1 7 (46138218768079) false = box8434_13_gram3_left := by decide +kernel

private def box8434_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_13_gram3_run0 0 0 1 7 (46138218768079) true).map Grid.toRows)
private def box8434_13_gram3_right : Option (Grid 12) := box8434_13_gram3_rightRows.map Grid.ofRows
private theorem box8434_13_gram3_right_eq : splitChild? row8434Orientation.signs box8434_13_gram3_run0 0 0 1 7 (46138218768079) true = box8434_13_gram3_right := by decide +kernel

private def box8434_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram3_left.bind (run row8434Orientation.signs 25 0x21a55192213032102198a286928682919261617092867691829161708296928691a451a49874a17476918271607187417031))).map Grid.toRows)
private def box8434_13_gram4_run0 : Option (Grid 12) := box8434_13_gram4_run0Rows.map Grid.ofRows
private theorem box8434_13_gram4_run0_eq : (box8434_13_gram3_left.bind (run row8434Orientation.signs 25 0x21a55192213032102198a286928682919261617092867691829161708296928691a451a49874a17476918271607187417031)) = box8434_13_gram4_run0 := by decide +kernel

private theorem box8434_13_gram4_run : box8434_13_gram3_left.bind (run row8434Orientation.signs 25 0x21a55192213032102198a286928682919261617092867691829161708296928691a451a49874a17476918271607187417031) = box8434_13_gram4_run0 :=
  box8434_13_gram4_run0_eq

def box8434_13_gram4 : Tree 12 := .close 25 0x21a55192213032102198a286928682919261617092867691829161708296928691a451a49874a17476918271607187417031
private theorem box8434_13_gram4_checked : box8434_13_gram4.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box8434_13_gram4_run (by decide +kernel)

private def box8434_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram3_right.bind (run row8434Orientation.signs 13 0x9280926060988296809690869874907480716071407187417031))).map Grid.toRows)
private def box8434_13_gram5_run0 : Option (Grid 12) := box8434_13_gram5_run0Rows.map Grid.ofRows
private theorem box8434_13_gram5_run0_eq : (box8434_13_gram3_right.bind (run row8434Orientation.signs 13 0x9280926060988296809690869874907480716071407187417031)) = box8434_13_gram5_run0 := by decide +kernel

private theorem box8434_13_gram5_run : box8434_13_gram3_right.bind (run row8434Orientation.signs 13 0x9280926060988296809690869874907480716071407187417031) = box8434_13_gram5_run0 :=
  box8434_13_gram5_run0_eq

def box8434_13_gram5 : Tree 12 := .close 13 0x9280926060988296809690869874907480716071407187417031
private theorem box8434_13_gram5_checked : box8434_13_gram5.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_gram3_right = true :=
  Tree.checkToFrom_close_eq box8434_13_gram5_run (by decide +kernel)

def box8434_13_gram3 : Tree 12 := .split 6 0x7296769172a861a8a8949841 1 7 (46138218768079) box8434_13_gram4 box8434_13_gram5
private theorem box8434_13_gram3_checked : box8434_13_gram3.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box8434_13_gram3_run box8434_13_gram3_left_eq box8434_13_gram3_right_eq box8434_13_gram4_checked box8434_13_gram5_checked

private def box8434_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram2_right.bind (run row8434Orientation.signs 4 0x769161a8a8949841))).map Grid.toRows)
private def box8434_13_gram6_run0 : Option (Grid 12) := box8434_13_gram6_run0Rows.map Grid.ofRows
private theorem box8434_13_gram6_run0_eq : (box8434_13_gram2_right.bind (run row8434Orientation.signs 4 0x769161a8a8949841)) = box8434_13_gram6_run0 := by decide +kernel

private theorem box8434_13_gram6_run : box8434_13_gram2_right.bind (run row8434Orientation.signs 4 0x769161a8a8949841) = box8434_13_gram6_run0 :=
  box8434_13_gram6_run0_eq

private def box8434_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_13_gram6_run0 0 0 1 7 (46138218768079) false).map Grid.toRows)
private def box8434_13_gram6_left : Option (Grid 12) := box8434_13_gram6_leftRows.map Grid.ofRows
private theorem box8434_13_gram6_left_eq : splitChild? row8434Orientation.signs box8434_13_gram6_run0 0 0 1 7 (46138218768079) false = box8434_13_gram6_left := by decide +kernel

private def box8434_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_13_gram6_run0 0 0 1 7 (46138218768079) true).map Grid.toRows)
private def box8434_13_gram6_right : Option (Grid 12) := box8434_13_gram6_rightRows.map Grid.ofRows
private theorem box8434_13_gram6_right_eq : splitChild? row8434Orientation.signs box8434_13_gram6_run0 0 0 1 7 (46138218768079) true = box8434_13_gram6_right := by decide +kernel

private def box8434_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram6_left.bind (run row8434Orientation.signs 9 0x91a451a4a174a0749074b073437140717031))).map Grid.toRows)
private def box8434_13_gram7_run0 : Option (Grid 12) := box8434_13_gram7_run0Rows.map Grid.ofRows
private theorem box8434_13_gram7_run0_eq : (box8434_13_gram6_left.bind (run row8434Orientation.signs 9 0x91a451a4a174a0749074b073437140717031)) = box8434_13_gram7_run0 := by decide +kernel

private theorem box8434_13_gram7_run : box8434_13_gram6_left.bind (run row8434Orientation.signs 9 0x91a451a4a174a0749074b073437140717031) = box8434_13_gram7_run0 :=
  box8434_13_gram7_run0_eq

private def box8434_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_13_gram7_run0 0 0 1 8 (127834932702115) false).map Grid.toRows)
private def box8434_13_gram7_left : Option (Grid 12) := box8434_13_gram7_leftRows.map Grid.ofRows
private theorem box8434_13_gram7_left_eq : splitChild? row8434Orientation.signs box8434_13_gram7_run0 0 0 1 8 (127834932702115) false = box8434_13_gram7_left := by decide +kernel

private def box8434_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_13_gram7_run0 0 0 1 8 (127834932702115) true).map Grid.toRows)
private def box8434_13_gram7_right : Option (Grid 12) := box8434_13_gram7_rightRows.map Grid.ofRows
private theorem box8434_13_gram7_right_eq : splitChild? row8434Orientation.signs box8434_13_gram7_run0 0 0 1 8 (127834932702115) true = box8434_13_gram7_right := by decide +kernel

private def box8434_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram7_left.bind (run row8434Orientation.signs 12 0x769153b7532050626591607161a8b487a894987476918741))).map Grid.toRows)
private def box8434_13_gram8_run0 : Option (Grid 12) := box8434_13_gram8_run0Rows.map Grid.ofRows
private theorem box8434_13_gram8_run0_eq : (box8434_13_gram7_left.bind (run row8434Orientation.signs 12 0x769153b7532050626591607161a8b487a894987476918741)) = box8434_13_gram8_run0 := by decide +kernel

private theorem box8434_13_gram8_run : box8434_13_gram7_left.bind (run row8434Orientation.signs 12 0x769153b7532050626591607161a8b487a894987476918741) = box8434_13_gram8_run0 :=
  box8434_13_gram8_run0_eq

private def box8434_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_13_gram8_run0 0 0 1 7 (36910255435203) false).map Grid.toRows)
private def box8434_13_gram8_left : Option (Grid 12) := box8434_13_gram8_leftRows.map Grid.ofRows
private theorem box8434_13_gram8_left_eq : splitChild? row8434Orientation.signs box8434_13_gram8_run0 0 0 1 7 (36910255435203) false = box8434_13_gram8_left := by decide +kernel

private def box8434_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_13_gram8_run0 0 0 1 7 (36910255435203) true).map Grid.toRows)
private def box8434_13_gram8_right : Option (Grid 12) := box8434_13_gram8_rightRows.map Grid.ofRows
private theorem box8434_13_gram8_right_eq : splitChild? row8434Orientation.signs box8434_13_gram8_run0 0 0 1 7 (36910255435203) true = box8434_13_gram8_right := by decide +kernel

private def box8434_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram8_left.bind (run row8434Orientation.signs 12 0x605250a16591607151a0617051b9b187b174a07487417031))).map Grid.toRows)
private def box8434_13_gram9_run0 : Option (Grid 12) := box8434_13_gram9_run0Rows.map Grid.ofRows
private theorem box8434_13_gram9_run0_eq : (box8434_13_gram8_left.bind (run row8434Orientation.signs 12 0x605250a16591607151a0617051b9b187b174a07487417031)) = box8434_13_gram9_run0 := by decide +kernel

private theorem box8434_13_gram9_run : box8434_13_gram8_left.bind (run row8434Orientation.signs 12 0x605250a16591607151a0617051b9b187b174a07487417031) = box8434_13_gram9_run0 :=
  box8434_13_gram9_run0_eq

def box8434_13_gram9 : Tree 12 := .close 12 0x605250a16591607151a0617051b9b187b174a07487417031
private theorem box8434_13_gram9_checked : box8434_13_gram9.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box8434_13_gram9_run (by decide +kernel)

private def box8434_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram8_right.bind (run row8434Orientation.signs 16 0x40b7b487b095b074507454a350626591a3714371907140718741703161705340))).map Grid.toRows)
private def box8434_13_gram10_run0 : Option (Grid 12) := box8434_13_gram10_run0Rows.map Grid.ofRows
private theorem box8434_13_gram10_run0_eq : (box8434_13_gram8_right.bind (run row8434Orientation.signs 16 0x40b7b487b095b074507454a350626591a3714371907140718741703161705340)) = box8434_13_gram10_run0 := by decide +kernel

private theorem box8434_13_gram10_run : box8434_13_gram8_right.bind (run row8434Orientation.signs 16 0x40b7b487b095b074507454a350626591a3714371907140718741703161705340) = box8434_13_gram10_run0 :=
  box8434_13_gram10_run0_eq

def box8434_13_gram10 : Tree 12 := .close 16 0x40b7b487b095b074507454a350626591a3714371907140718741703161705340
private theorem box8434_13_gram10_checked : box8434_13_gram10.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box8434_13_gram10_run (by decide +kernel)

def box8434_13_gram8 : Tree 12 := .split 12 0x769153b7532050626591607161a8b487a894987476918741 1 7 (36910255435203) box8434_13_gram9 box8434_13_gram10
private theorem box8434_13_gram8_checked : box8434_13_gram8.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_gram7_left = true :=
  Tree.checkToFrom_split_eq box8434_13_gram8_run box8434_13_gram8_left_eq box8434_13_gram8_right_eq box8434_13_gram9_checked box8434_13_gram10_checked

private def box8434_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram7_right.bind (run row8434Orientation.signs 32 0x6052659151a0617050b9a0b5b0a5a07490745062605290b170b1659151a051b950b9b0a5ba74506250a1ba916591b971b071607151b9b187b174b074769161a8b487a8418741))).map Grid.toRows)
private def box8434_13_gram11_run0 : Option (Grid 12) := box8434_13_gram11_run0Rows.map Grid.ofRows
private theorem box8434_13_gram11_run0_eq : (box8434_13_gram7_right.bind (run row8434Orientation.signs 32 0x6052659151a0617050b9a0b5b0a5a07490745062605290b170b1659151a051b950b9b0a5ba74506250a1ba916591b971b071607151b9b187b174b074769161a8b487a8418741)) = box8434_13_gram11_run0 := by decide +kernel

private def box8434_13_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram11_run0.bind (run row8434Orientation.signs 3 0x6052659151a0))).map Grid.toRows)
private def box8434_13_gram11_run32 : Option (Grid 12) := box8434_13_gram11_run32Rows.map Grid.ofRows
private theorem box8434_13_gram11_run32_eq : (box8434_13_gram11_run0.bind (run row8434Orientation.signs 3 0x6052659151a0)) = box8434_13_gram11_run32 := by decide +kernel

private theorem box8434_13_gram11_run : box8434_13_gram7_right.bind (run row8434Orientation.signs 35 0x6052659151a0617050b9a0b5b0a5a07490745062605290b170b1659151a051b950b9b0a5ba74506250a1ba916591b971b071607151b9b187b174b074769161a8b487a8418741) = box8434_13_gram11_run32 :=
  run_from_eq row8434Orientation.signs 32 3 0x6052659151a0617050b9a0b5b0a5a07490745062605290b170b1659151a051b950b9b0a5ba74506250a1ba916591b971b071607151b9b187b174b074769161a8b487a8418741 box8434_13_gram11_run0_eq (box8434_13_gram11_run32_eq)

def box8434_13_gram11 : Tree 12 := .close 35 0x6052659151a0617050b9a0b5b0a5a07490745062605290b170b1659151a051b950b9b0a5ba74506250a1ba916591b971b071607151b9b187b174b074769161a8b487a8418741
private theorem box8434_13_gram11_checked : box8434_13_gram11.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box8434_13_gram11_run (by decide +kernel)

def box8434_13_gram7 : Tree 12 := .split 9 0x91a451a4a174a0749074b073437140717031 1 8 (127834932702115) box8434_13_gram8 box8434_13_gram11
private theorem box8434_13_gram7_checked : box8434_13_gram7.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box8434_13_gram7_run box8434_13_gram7_left_eq box8434_13_gram7_right_eq box8434_13_gram8_checked box8434_13_gram11_checked

private def box8434_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram6_right.bind (run row8434Orientation.signs 22 0x54a054705062605250a16591607151a06170506250a17691607161a891a4a8949874a174a074407187417031))).map Grid.toRows)
private def box8434_13_gram12_run0 : Option (Grid 12) := box8434_13_gram12_run0Rows.map Grid.ofRows
private theorem box8434_13_gram12_run0_eq : (box8434_13_gram6_right.bind (run row8434Orientation.signs 22 0x54a054705062605250a16591607151a06170506250a17691607161a891a4a8949874a174a074407187417031)) = box8434_13_gram12_run0 := by decide +kernel

private theorem box8434_13_gram12_run : box8434_13_gram6_right.bind (run row8434Orientation.signs 22 0x54a054705062605250a16591607151a06170506250a17691607161a891a4a8949874a174a074407187417031) = box8434_13_gram12_run0 :=
  box8434_13_gram12_run0_eq

def box8434_13_gram12 : Tree 12 := .close 22 0x54a054705062605250a16591607151a06170506250a17691607161a891a4a8949874a174a074407187417031
private theorem box8434_13_gram12_checked : box8434_13_gram12.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box8434_13_gram12_run (by decide +kernel)

def box8434_13_gram6 : Tree 12 := .split 4 0x769161a8a8949841 1 7 (46138218768079) box8434_13_gram7 box8434_13_gram12
private theorem box8434_13_gram6_checked : box8434_13_gram6.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box8434_13_gram6_run box8434_13_gram6_left_eq box8434_13_gram6_right_eq box8434_13_gram7_checked box8434_13_gram12_checked

def box8434_13_gram2 : Tree 12 := .split 7 0xa041904191a451a4a17440717031 1 8 (111609922075424) box8434_13_gram3 box8434_13_gram6
private theorem box8434_13_gram2_checked : box8434_13_gram2.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box8434_13_gram2_run box8434_13_gram2_left_eq box8434_13_gram2_right_eq box8434_13_gram3_checked box8434_13_gram6_checked

private def box8434_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram1_right.bind (run row8434Orientation.signs 8 0x98a1904176a8a1749174b073a0737031))).map Grid.toRows)
private def box8434_13_gram13_run0 : Option (Grid 12) := box8434_13_gram13_run0Rows.map Grid.ofRows
private theorem box8434_13_gram13_run0_eq : (box8434_13_gram1_right.bind (run row8434Orientation.signs 8 0x98a1904176a8a1749174b073a0737031)) = box8434_13_gram13_run0 := by decide +kernel

private theorem box8434_13_gram13_run : box8434_13_gram1_right.bind (run row8434Orientation.signs 8 0x98a1904176a8a1749174b073a0737031) = box8434_13_gram13_run0 :=
  box8434_13_gram13_run0_eq

private def box8434_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_13_gram13_run0 0 0 1 8 (125100071920244) false).map Grid.toRows)
private def box8434_13_gram13_left : Option (Grid 12) := box8434_13_gram13_leftRows.map Grid.ofRows
private theorem box8434_13_gram13_left_eq : splitChild? row8434Orientation.signs box8434_13_gram13_run0 0 0 1 8 (125100071920244) false = box8434_13_gram13_left := by decide +kernel

private def box8434_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_13_gram13_run0 0 0 1 8 (125100071920244) true).map Grid.toRows)
private def box8434_13_gram13_right : Option (Grid 12) := box8434_13_gram13_rightRows.map Grid.ofRows
private theorem box8434_13_gram13_right_eq : splitChild? row8434Orientation.signs box8434_13_gram13_run0 0 0 1 8 (125100071920244) true = box8434_13_gram13_right := by decide +kernel

private def box8434_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram13_left.bind (run row8434Orientation.signs 32 0x605265915091607151a0617051b950b961a8a097908691a451a4a8947694b1849874a174b074a074b0435062437190718071607140718741703176a864a861a8b487a894718498748741))).map Grid.toRows)
private def box8434_13_gram14_run0 : Option (Grid 12) := box8434_13_gram14_run0Rows.map Grid.ofRows
private theorem box8434_13_gram14_run0_eq : (box8434_13_gram13_left.bind (run row8434Orientation.signs 32 0x605265915091607151a0617051b950b961a8a097908691a451a4a8947694b1849874a174b074a074b0435062437190718071607140718741703176a864a861a8b487a894718498748741)) = box8434_13_gram14_run0 := by decide +kernel

private def box8434_13_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram14_run0.bind (run row8434Orientation.signs 5 0x605265915091607151a0))).map Grid.toRows)
private def box8434_13_gram14_run32 : Option (Grid 12) := box8434_13_gram14_run32Rows.map Grid.ofRows
private theorem box8434_13_gram14_run32_eq : (box8434_13_gram14_run0.bind (run row8434Orientation.signs 5 0x605265915091607151a0)) = box8434_13_gram14_run32 := by decide +kernel

private theorem box8434_13_gram14_run : box8434_13_gram13_left.bind (run row8434Orientation.signs 37 0x605265915091607151a0617051b950b961a8a097908691a451a4a8947694b1849874a174b074a074b0435062437190718071607140718741703176a864a861a8b487a894718498748741) = box8434_13_gram14_run32 :=
  run_from_eq row8434Orientation.signs 32 5 0x605265915091607151a0617051b950b961a8a097908691a451a4a8947694b1849874a174b074a074b0435062437190718071607140718741703176a864a861a8b487a894718498748741 box8434_13_gram14_run0_eq (box8434_13_gram14_run32_eq)

def box8434_13_gram14 : Tree 12 := .close 37 0x605265915091607151a0617051b950b961a8a097908691a451a4a8947694b1849874a174b074a074b0435062437190718071607140718741703176a864a861a8b487a894718498748741
private theorem box8434_13_gram14_checked : box8434_13_gram14.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box8434_13_gram14_run (by decide +kernel)

private def box8434_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram13_right.bind (run row8434Orientation.signs 1 0x61a8))).map Grid.toRows)
private def box8434_13_gram15_run0 : Option (Grid 12) := box8434_13_gram15_run0Rows.map Grid.ofRows
private theorem box8434_13_gram15_run0_eq : (box8434_13_gram13_right.bind (run row8434Orientation.signs 1 0x61a8)) = box8434_13_gram15_run0 := by decide +kernel

private theorem box8434_13_gram15_run : box8434_13_gram13_right.bind (run row8434Orientation.signs 1 0x61a8) = box8434_13_gram15_run0 :=
  box8434_13_gram15_run0_eq

private def box8434_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_13_gram15_run0 0 0 1 7 (83050072099581) false).map Grid.toRows)
private def box8434_13_gram15_left : Option (Grid 12) := box8434_13_gram15_leftRows.map Grid.ofRows
private theorem box8434_13_gram15_left_eq : splitChild? row8434Orientation.signs box8434_13_gram15_run0 0 0 1 7 (83050072099581) false = box8434_13_gram15_left := by decide +kernel

private def box8434_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_13_gram15_run0 0 0 1 7 (83050072099581) true).map Grid.toRows)
private def box8434_13_gram15_right : Option (Grid 12) := box8434_13_gram15_rightRows.map Grid.ofRows
private theorem box8434_13_gram15_right_eq : splitChild? row8434Orientation.signs box8434_13_gram15_run0 0 0 1 7 (83050072099581) true = box8434_13_gram15_right := by decide +kernel

private def box8434_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram15_left.bind (run row8434Orientation.signs 25 0xb095b074b04350626052659151a061a860a8b48791a451a4a8949874a174a074507450624371907180716071407187417031))).map Grid.toRows)
private def box8434_13_gram16_run0 : Option (Grid 12) := box8434_13_gram16_run0Rows.map Grid.ofRows
private theorem box8434_13_gram16_run0_eq : (box8434_13_gram15_left.bind (run row8434Orientation.signs 25 0xb095b074b04350626052659151a061a860a8b48791a451a4a8949874a174a074507450624371907180716071407187417031)) = box8434_13_gram16_run0 := by decide +kernel

private theorem box8434_13_gram16_run : box8434_13_gram15_left.bind (run row8434Orientation.signs 25 0xb095b074b04350626052659151a061a860a8b48791a451a4a8949874a174a074507450624371907180716071407187417031) = box8434_13_gram16_run0 :=
  box8434_13_gram16_run0_eq

def box8434_13_gram16 : Tree 12 := .close 25 0xb095b074b04350626052659151a061a860a8b48791a451a4a8949874a174a074507450624371907180716071407187417031
private theorem box8434_13_gram16_checked : box8434_13_gram16.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box8434_13_gram16_run (by decide +kernel)

private def box8434_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram15_right.bind (run row8434Orientation.signs 25 0x806260526591509151a08270723061a860a8a097829651a4a8949874a1749174907471437291437190718071407187417031))).map Grid.toRows)
private def box8434_13_gram17_run0 : Option (Grid 12) := box8434_13_gram17_run0Rows.map Grid.ofRows
private theorem box8434_13_gram17_run0_eq : (box8434_13_gram15_right.bind (run row8434Orientation.signs 25 0x806260526591509151a08270723061a860a8a097829651a4a8949874a1749174907471437291437190718071407187417031)) = box8434_13_gram17_run0 := by decide +kernel

private theorem box8434_13_gram17_run : box8434_13_gram15_right.bind (run row8434Orientation.signs 25 0x806260526591509151a08270723061a860a8a097829651a4a8949874a1749174907471437291437190718071407187417031) = box8434_13_gram17_run0 :=
  box8434_13_gram17_run0_eq

def box8434_13_gram17 : Tree 12 := .close 25 0x806260526591509151a08270723061a860a8a097829651a4a8949874a1749174907471437291437190718071407187417031
private theorem box8434_13_gram17_checked : box8434_13_gram17.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box8434_13_gram17_run (by decide +kernel)

def box8434_13_gram15 : Tree 12 := .split 1 0x61a8 1 7 (83050072099581) box8434_13_gram16 box8434_13_gram17
private theorem box8434_13_gram15_checked : box8434_13_gram15.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_gram13_right = true :=
  Tree.checkToFrom_split_eq box8434_13_gram15_run box8434_13_gram15_left_eq box8434_13_gram15_right_eq box8434_13_gram16_checked box8434_13_gram17_checked

def box8434_13_gram13 : Tree 12 := .split 8 0x98a1904176a8a1749174b073a0737031 1 8 (125100071920244) box8434_13_gram14 box8434_13_gram15
private theorem box8434_13_gram13_checked : box8434_13_gram13.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box8434_13_gram13_run box8434_13_gram13_left_eq box8434_13_gram13_right_eq box8434_13_gram14_checked box8434_13_gram15_checked

def box8434_13_gram1 : Tree 12 := .split 3 0xa18471846184 1 7 (64594145433830) box8434_13_gram2 box8434_13_gram13
theorem box8434_13_gram1_checked : box8434_13_gram1.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box8434_13_gram1_run box8434_13_gram1_left_eq box8434_13_gram1_right_eq box8434_13_gram2_checked box8434_13_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
