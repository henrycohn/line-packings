module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box08.Bounds

/-! # Gram checks for row 30597 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30597_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram28_right.bind (run row30597Orientation.signs 1 0x3210))).map Grid.toRows)
private def box30597_8_gram32_run0 : Option (Grid 12) := box30597_8_gram32_run0Rows.map Grid.ofRows
private theorem box30597_8_gram32_run0_eq : (box30597_8_gram28_right.bind (run row30597Orientation.signs 1 0x3210)) = box30597_8_gram32_run0 := by decide +kernel

private theorem box30597_8_gram32_run : box30597_8_gram28_right.bind (run row30597Orientation.signs 1 0x3210) = box30597_8_gram32_run0 :=
  box30597_8_gram32_run0_eq

private def box30597_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram32_run0 0 0 1 10 (170836284419294) false).map Grid.toRows)
private def box30597_8_gram32_left : Option (Grid 12) := box30597_8_gram32_leftRows.map Grid.ofRows
private theorem box30597_8_gram32_left_eq : splitChild? row30597Orientation.signs box30597_8_gram32_run0 0 0 1 10 (170836284419294) false = box30597_8_gram32_left := by decide +kernel

private def box30597_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram32_run0 0 0 1 10 (170836284419294) true).map Grid.toRows)
private def box30597_8_gram32_right : Option (Grid 12) := box30597_8_gram32_rightRows.map Grid.ofRows
private theorem box30597_8_gram32_right_eq : splitChild? row30597Orientation.signs box30597_8_gram32_run0 0 0 1 10 (170836284419294) true = box30597_8_gram32_right := by decide +kernel

private theorem box30597_8_gram33_run : box30597_8_gram32_left.bind (run row30597Orientation.signs 0 0x0) = box30597_8_gram32_left :=
  run_from_zero row30597Orientation.signs 0 box30597_8_gram32_left

private def box30597_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram32_left 0 0 1 2 (143829313395112) false).map Grid.toRows)
private def box30597_8_gram33_left : Option (Grid 12) := box30597_8_gram33_leftRows.map Grid.ofRows
private theorem box30597_8_gram33_left_eq : splitChild? row30597Orientation.signs box30597_8_gram32_left 0 0 1 2 (143829313395112) false = box30597_8_gram33_left := by decide +kernel

private def box30597_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram32_left 0 0 1 2 (143829313395112) true).map Grid.toRows)
private def box30597_8_gram33_right : Option (Grid 12) := box30597_8_gram33_rightRows.map Grid.ofRows
private theorem box30597_8_gram33_right_eq : splitChild? row30597Orientation.signs box30597_8_gram32_left 0 0 1 2 (143829313395112) true = box30597_8_gram33_right := by decide +kernel

private def box30597_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram33_left.bind (run row30597Orientation.signs 4 0x64525471b0627152))).map Grid.toRows)
private def box30597_8_gram34_run0 : Option (Grid 12) := box30597_8_gram34_run0Rows.map Grid.ofRows
private theorem box30597_8_gram34_run0_eq : (box30597_8_gram33_left.bind (run row30597Orientation.signs 4 0x64525471b0627152)) = box30597_8_gram34_run0 := by decide +kernel

private theorem box30597_8_gram34_run : box30597_8_gram33_left.bind (run row30597Orientation.signs 4 0x64525471b0627152) = box30597_8_gram34_run0 :=
  box30597_8_gram34_run0_eq

private def box30597_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram34_run0 0 0 1 10 (152698023478487) false).map Grid.toRows)
private def box30597_8_gram34_left : Option (Grid 12) := box30597_8_gram34_leftRows.map Grid.ofRows
private theorem box30597_8_gram34_left_eq : splitChild? row30597Orientation.signs box30597_8_gram34_run0 0 0 1 10 (152698023478487) false = box30597_8_gram34_left := by decide +kernel

private def box30597_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram34_run0 0 0 1 10 (152698023478487) true).map Grid.toRows)
private def box30597_8_gram34_right : Option (Grid 12) := box30597_8_gram34_rightRows.map Grid.ofRows
private theorem box30597_8_gram34_right_eq : splitChild? row30597Orientation.signs box30597_8_gram34_run0 0 0 1 10 (152698023478487) true = box30597_8_gram34_right := by decide +kernel

private theorem box30597_8_gram35_run : box30597_8_gram34_left.bind (run row30597Orientation.signs 0 0x0) = box30597_8_gram34_left :=
  run_from_zero row30597Orientation.signs 0 box30597_8_gram34_left

private def box30597_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram34_left 0 0 1 2 (128460966828724) false).map Grid.toRows)
private def box30597_8_gram35_left : Option (Grid 12) := box30597_8_gram35_leftRows.map Grid.ofRows
private theorem box30597_8_gram35_left_eq : splitChild? row30597Orientation.signs box30597_8_gram34_left 0 0 1 2 (128460966828724) false = box30597_8_gram35_left := by decide +kernel

private def box30597_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram34_left 0 0 1 2 (128460966828724) true).map Grid.toRows)
private def box30597_8_gram35_right : Option (Grid 12) := box30597_8_gram35_rightRows.map Grid.ofRows
private theorem box30597_8_gram35_right_eq : splitChild? row30597Orientation.signs box30597_8_gram34_left 0 0 1 2 (128460966828724) true = box30597_8_gram35_right := by decide +kernel

private def box30597_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram35_left.bind (run row30597Orientation.signs 31 0x714040b9b0619041b16040b9b093904191b79764b4a2a421b32131204076647542755471b761b0613270a475a765b1a27152615270526052a251a6215021))).map Grid.toRows)
private def box30597_8_gram36_run0 : Option (Grid 12) := box30597_8_gram36_run0Rows.map Grid.ofRows
private theorem box30597_8_gram36_run0_eq : (box30597_8_gram35_left.bind (run row30597Orientation.signs 31 0x714040b9b0619041b16040b9b093904191b79764b4a2a421b32131204076647542755471b761b0613270a475a765b1a27152615270526052a251a6215021)) = box30597_8_gram36_run0 := by decide +kernel

private theorem box30597_8_gram36_run : box30597_8_gram35_left.bind (run row30597Orientation.signs 31 0x714040b9b0619041b16040b9b093904191b79764b4a2a421b32131204076647542755471b761b0613270a475a765b1a27152615270526052a251a6215021) = box30597_8_gram36_run0 :=
  box30597_8_gram36_run0_eq

def box30597_8_gram36 : Tree 12 := .close 31 0x714040b9b0619041b16040b9b093904191b79764b4a2a421b32131204076647542755471b761b0613270a475a765b1a27152615270526052a251a6215021
private theorem box30597_8_gram36_checked : box30597_8_gram36.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram35_left = true :=
  Tree.checkToFrom_close_eq box30597_8_gram36_run (by decide +kernel)

private def box30597_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram35_right.bind (run row30597Orientation.signs 32 0xb073706373b163b1b761b06131b0b3706370b760b16073a8b093b370a37073a8b0939041a37073a891b79764b321a3213120647554714071b761b061a75132704075b1a27152615270526052a251a05150213210))).map Grid.toRows)
private def box30597_8_gram37_run0 : Option (Grid 12) := box30597_8_gram37_run0Rows.map Grid.ofRows
private theorem box30597_8_gram37_run0_eq : (box30597_8_gram35_right.bind (run row30597Orientation.signs 32 0xb073706373b163b1b761b06131b0b3706370b760b16073a8b093b370a37073a8b0939041a37073a891b79764b321a3213120647554714071b761b061a75132704075b1a27152615270526052a251a05150213210)) = box30597_8_gram37_run0 := by decide +kernel

private def box30597_8_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram37_run0.bind (run row30597Orientation.signs 10 0xb073706373b163b1b761b06131b0b3706370b760))).map Grid.toRows)
private def box30597_8_gram37_run32 : Option (Grid 12) := box30597_8_gram37_run32Rows.map Grid.ofRows
private theorem box30597_8_gram37_run32_eq : (box30597_8_gram37_run0.bind (run row30597Orientation.signs 10 0xb073706373b163b1b761b06131b0b3706370b760)) = box30597_8_gram37_run32 := by decide +kernel

private theorem box30597_8_gram37_run : box30597_8_gram35_right.bind (run row30597Orientation.signs 42 0xb073706373b163b1b761b06131b0b3706370b760b16073a8b093b370a37073a8b0939041a37073a891b79764b321a3213120647554714071b761b061a75132704075b1a27152615270526052a251a05150213210) = box30597_8_gram37_run32 :=
  run_from_eq row30597Orientation.signs 32 10 0xb073706373b163b1b761b06131b0b3706370b760b16073a8b093b370a37073a8b0939041a37073a891b79764b321a3213120647554714071b761b061a75132704075b1a27152615270526052a251a05150213210 box30597_8_gram37_run0_eq (box30597_8_gram37_run32_eq)

def box30597_8_gram37 : Tree 12 := .close 42 0xb073706373b163b1b761b06131b0b3706370b760b16073a8b093b370a37073a8b0939041a37073a891b79764b321a3213120647554714071b761b061a75132704075b1a27152615270526052a251a05150213210
private theorem box30597_8_gram37_checked : box30597_8_gram37.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram35_right = true :=
  Tree.checkToFrom_close_eq box30597_8_gram37_run (by decide +kernel)

def box30597_8_gram35 : Tree 12 := .split 0 0x0 1 2 (128460966828724) box30597_8_gram36 box30597_8_gram37
private theorem box30597_8_gram35_checked : box30597_8_gram35.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram34_left = true :=
  Tree.checkToFrom_split_eq box30597_8_gram35_run box30597_8_gram35_left_eq box30597_8_gram35_right_eq box30597_8_gram36_checked box30597_8_gram37_checked

private theorem box30597_8_gram38_run : box30597_8_gram34_right.bind (run row30597Orientation.signs 0 0x0) = box30597_8_gram34_right :=
  run_from_zero row30597Orientation.signs 0 box30597_8_gram34_right

private def box30597_8_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram34_right 0 0 1 2 (128460966828724) false).map Grid.toRows)
private def box30597_8_gram38_left : Option (Grid 12) := box30597_8_gram38_leftRows.map Grid.ofRows
private theorem box30597_8_gram38_left_eq : splitChild? row30597Orientation.signs box30597_8_gram34_right 0 0 1 2 (128460966828724) false = box30597_8_gram38_left := by decide +kernel

private def box30597_8_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram34_right 0 0 1 2 (128460966828724) true).map Grid.toRows)
private def box30597_8_gram38_right : Option (Grid 12) := box30597_8_gram38_rightRows.map Grid.ofRows
private theorem box30597_8_gram38_right_eq : splitChild? row30597Orientation.signs box30597_8_gram34_right 0 0 1 2 (128460966828724) true = box30597_8_gram38_right := by decide +kernel

private def box30597_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram38_left.bind (run row30597Orientation.signs 32 0xa086806363b1a061a6b031b0b3706370b760b16073a8b093b370a37073a890b7b0939041a37073a891b79764b321a3203120407664755471b761b061a7513270b1a27152615270526052a251a051a6215021))).map Grid.toRows)
private def box30597_8_gram39_run0 : Option (Grid 12) := box30597_8_gram39_run0Rows.map Grid.ofRows
private theorem box30597_8_gram39_run0_eq : (box30597_8_gram38_left.bind (run row30597Orientation.signs 32 0xa086806363b1a061a6b031b0b3706370b760b16073a8b093b370a37073a890b7b0939041a37073a891b79764b321a3203120407664755471b761b061a7513270b1a27152615270526052a251a051a6215021)) = box30597_8_gram39_run0 := by decide +kernel

private def box30597_8_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram39_run0.bind (run row30597Orientation.signs 9 0xa086806363b1a061a6b031b0b3706370b760))).map Grid.toRows)
private def box30597_8_gram39_run32 : Option (Grid 12) := box30597_8_gram39_run32Rows.map Grid.ofRows
private theorem box30597_8_gram39_run32_eq : (box30597_8_gram39_run0.bind (run row30597Orientation.signs 9 0xa086806363b1a061a6b031b0b3706370b760)) = box30597_8_gram39_run32 := by decide +kernel

private theorem box30597_8_gram39_run : box30597_8_gram38_left.bind (run row30597Orientation.signs 41 0xa086806363b1a061a6b031b0b3706370b760b16073a8b093b370a37073a890b7b0939041a37073a891b79764b321a3203120407664755471b761b061a7513270b1a27152615270526052a251a051a6215021) = box30597_8_gram39_run32 :=
  run_from_eq row30597Orientation.signs 32 9 0xa086806363b1a061a6b031b0b3706370b760b16073a8b093b370a37073a890b7b0939041a37073a891b79764b321a3203120407664755471b761b061a7513270b1a27152615270526052a251a051a6215021 box30597_8_gram39_run0_eq (box30597_8_gram39_run32_eq)

def box30597_8_gram39 : Tree 12 := .close 41 0xa086806363b1a061a6b031b0b3706370b760b16073a8b093b370a37073a890b7b0939041a37073a891b79764b321a3203120407664755471b761b061a7513270b1a27152615270526052a251a051a6215021
private theorem box30597_8_gram39_checked : box30597_8_gram39.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram38_left = true :=
  Tree.checkToFrom_close_eq box30597_8_gram39_run (by decide +kernel)

private def box30597_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram38_right.bind (run row30597Orientation.signs 32 0x631031b663b1b3706370317073a8b093b3716371a37073a89041a37073a891b79764a3213120407664755471b761b061a75132706320b1a27152615270526052a251a05150213210))).map Grid.toRows)
private def box30597_8_gram40_run0 : Option (Grid 12) := box30597_8_gram40_run0Rows.map Grid.ofRows
private theorem box30597_8_gram40_run0_eq : (box30597_8_gram38_right.bind (run row30597Orientation.signs 32 0x631031b663b1b3706370317073a8b093b3716371a37073a89041a37073a891b79764a3213120407664755471b761b061a75132706320b1a27152615270526052a251a05150213210)) = box30597_8_gram40_run0 := by decide +kernel

private def box30597_8_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram40_run0.bind (run row30597Orientation.signs 4 0x631031b663b1b370))).map Grid.toRows)
private def box30597_8_gram40_run32 : Option (Grid 12) := box30597_8_gram40_run32Rows.map Grid.ofRows
private theorem box30597_8_gram40_run32_eq : (box30597_8_gram40_run0.bind (run row30597Orientation.signs 4 0x631031b663b1b370)) = box30597_8_gram40_run32 := by decide +kernel

private theorem box30597_8_gram40_run : box30597_8_gram38_right.bind (run row30597Orientation.signs 36 0x631031b663b1b3706370317073a8b093b3716371a37073a89041a37073a891b79764a3213120407664755471b761b061a75132706320b1a27152615270526052a251a05150213210) = box30597_8_gram40_run32 :=
  run_from_eq row30597Orientation.signs 32 4 0x631031b663b1b3706370317073a8b093b3716371a37073a89041a37073a891b79764a3213120407664755471b761b061a75132706320b1a27152615270526052a251a05150213210 box30597_8_gram40_run0_eq (box30597_8_gram40_run32_eq)

def box30597_8_gram40 : Tree 12 := .close 36 0x631031b663b1b3706370317073a8b093b3716371a37073a89041a37073a891b79764a3213120407664755471b761b061a75132706320b1a27152615270526052a251a05150213210
private theorem box30597_8_gram40_checked : box30597_8_gram40.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram38_right = true :=
  Tree.checkToFrom_close_eq box30597_8_gram40_run (by decide +kernel)

def box30597_8_gram38 : Tree 12 := .split 0 0x0 1 2 (128460966828724) box30597_8_gram39 box30597_8_gram40
private theorem box30597_8_gram38_checked : box30597_8_gram38.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram34_right = true :=
  Tree.checkToFrom_split_eq box30597_8_gram38_run box30597_8_gram38_left_eq box30597_8_gram38_right_eq box30597_8_gram39_checked box30597_8_gram40_checked

def box30597_8_gram34 : Tree 12 := .split 4 0x64525471b0627152 1 10 (152698023478487) box30597_8_gram35 box30597_8_gram38
private theorem box30597_8_gram34_checked : box30597_8_gram34.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram33_left = true :=
  Tree.checkToFrom_split_eq box30597_8_gram34_run box30597_8_gram34_left_eq box30597_8_gram34_right_eq box30597_8_gram35_checked box30597_8_gram38_checked

private def box30597_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram33_right.bind (run row30597Orientation.signs 3 0xb1a5b0623120))).map Grid.toRows)
private def box30597_8_gram41_run0 : Option (Grid 12) := box30597_8_gram41_run0Rows.map Grid.ofRows
private theorem box30597_8_gram41_run0_eq : (box30597_8_gram33_right.bind (run row30597Orientation.signs 3 0xb1a5b0623120)) = box30597_8_gram41_run0 := by decide +kernel

private theorem box30597_8_gram41_run : box30597_8_gram33_right.bind (run row30597Orientation.signs 3 0xb1a5b0623120) = box30597_8_gram41_run0 :=
  box30597_8_gram41_run0_eq

private def box30597_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram41_run0 0 0 1 10 (152698023478487) false).map Grid.toRows)
private def box30597_8_gram41_left : Option (Grid 12) := box30597_8_gram41_leftRows.map Grid.ofRows
private theorem box30597_8_gram41_left_eq : splitChild? row30597Orientation.signs box30597_8_gram41_run0 0 0 1 10 (152698023478487) false = box30597_8_gram41_left := by decide +kernel

private def box30597_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram41_run0 0 0 1 10 (152698023478487) true).map Grid.toRows)
private def box30597_8_gram41_right : Option (Grid 12) := box30597_8_gram41_rightRows.map Grid.ofRows
private theorem box30597_8_gram41_right_eq : splitChild? row30597Orientation.signs box30597_8_gram41_run0 0 0 1 10 (152698023478487) true = box30597_8_gram41_right := by decide +kernel

private theorem box30597_8_gram42_run : box30597_8_gram41_left.bind (run row30597Orientation.signs 0 0x0) = box30597_8_gram41_left :=
  run_from_zero row30597Orientation.signs 0 box30597_8_gram41_left

private def box30597_8_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram41_left 0 0 1 2 (159197659961499) false).map Grid.toRows)
private def box30597_8_gram42_left : Option (Grid 12) := box30597_8_gram42_leftRows.map Grid.ofRows
private theorem box30597_8_gram42_left_eq : splitChild? row30597Orientation.signs box30597_8_gram41_left 0 0 1 2 (159197659961499) false = box30597_8_gram42_left := by decide +kernel

private def box30597_8_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram41_left 0 0 1 2 (159197659961499) true).map Grid.toRows)
private def box30597_8_gram42_right : Option (Grid 12) := box30597_8_gram42_rightRows.map Grid.ofRows
private theorem box30597_8_gram42_right_eq : splitChild? row30597Orientation.signs box30597_8_gram41_left 0 0 1 2 (159197659961499) true = box30597_8_gram42_right := by decide +kernel

private def box30597_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram42_left.bind (run row30597Orientation.signs 27 0xb210b083b371317073a8b871b8618061a37081a781757354537085a773545471b761a75153705310b1a2715261527052a251a0515021))).map Grid.toRows)
private def box30597_8_gram43_run0 : Option (Grid 12) := box30597_8_gram43_run0Rows.map Grid.ofRows
private theorem box30597_8_gram43_run0_eq : (box30597_8_gram42_left.bind (run row30597Orientation.signs 27 0xb210b083b371317073a8b871b8618061a37081a781757354537085a773545471b761a75153705310b1a2715261527052a251a0515021)) = box30597_8_gram43_run0 := by decide +kernel

private theorem box30597_8_gram43_run : box30597_8_gram42_left.bind (run row30597Orientation.signs 27 0xb210b083b371317073a8b871b8618061a37081a781757354537085a773545471b761a75153705310b1a2715261527052a251a0515021) = box30597_8_gram43_run0 :=
  box30597_8_gram43_run0_eq

def box30597_8_gram43 : Tree 12 := .close 27 0xb210b083b371317073a8b871b8618061a37081a781757354537085a773545471b761a75153705310b1a2715261527052a251a0515021
private theorem box30597_8_gram43_checked : box30597_8_gram43.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram42_left = true :=
  Tree.checkToFrom_close_eq box30597_8_gram43_run (by decide +kernel)

private def box30597_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram42_right.bind (run row30597Orientation.signs 32 0xb083807373b17381b371b8618061317073a881a7a781b871a37081a7a78581757354a061537085a7a6757354b072705260525471b7615061a751537053106175b1a2715261527052a2515021))).map Grid.toRows)
private def box30597_8_gram44_run0 : Option (Grid 12) := box30597_8_gram44_run0Rows.map Grid.ofRows
private theorem box30597_8_gram44_run0_eq : (box30597_8_gram42_right.bind (run row30597Orientation.signs 32 0xb083807373b17381b371b8618061317073a881a7a781b871a37081a7a78581757354a061537085a7a6757354b072705260525471b7615061a751537053106175b1a2715261527052a2515021)) = box30597_8_gram44_run0 := by decide +kernel

private def box30597_8_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram44_run0.bind (run row30597Orientation.signs 6 0xb083807373b17381b371b861))).map Grid.toRows)
private def box30597_8_gram44_run32 : Option (Grid 12) := box30597_8_gram44_run32Rows.map Grid.ofRows
private theorem box30597_8_gram44_run32_eq : (box30597_8_gram44_run0.bind (run row30597Orientation.signs 6 0xb083807373b17381b371b861)) = box30597_8_gram44_run32 := by decide +kernel

private theorem box30597_8_gram44_run : box30597_8_gram42_right.bind (run row30597Orientation.signs 38 0xb083807373b17381b371b8618061317073a881a7a781b871a37081a7a78581757354a061537085a7a6757354b072705260525471b7615061a751537053106175b1a2715261527052a2515021) = box30597_8_gram44_run32 :=
  run_from_eq row30597Orientation.signs 32 6 0xb083807373b17381b371b8618061317073a881a7a781b871a37081a7a78581757354a061537085a7a6757354b072705260525471b7615061a751537053106175b1a2715261527052a2515021 box30597_8_gram44_run0_eq (box30597_8_gram44_run32_eq)

def box30597_8_gram44 : Tree 12 := .close 38 0xb083807373b17381b371b8618061317073a881a7a781b871a37081a7a78581757354a061537085a7a6757354b072705260525471b7615061a751537053106175b1a2715261527052a2515021
private theorem box30597_8_gram44_checked : box30597_8_gram44.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram42_right = true :=
  Tree.checkToFrom_close_eq box30597_8_gram44_run (by decide +kernel)

def box30597_8_gram42 : Tree 12 := .split 0 0x0 1 2 (159197659961499) box30597_8_gram43 box30597_8_gram44
private theorem box30597_8_gram42_checked : box30597_8_gram42.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram41_left = true :=
  Tree.checkToFrom_split_eq box30597_8_gram42_run box30597_8_gram42_left_eq box30597_8_gram42_right_eq box30597_8_gram43_checked box30597_8_gram44_checked

private theorem box30597_8_gram45_run : box30597_8_gram41_right.bind (run row30597Orientation.signs 0 0x0) = box30597_8_gram41_right :=
  run_from_zero row30597Orientation.signs 0 box30597_8_gram41_right

private def box30597_8_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram41_right 0 0 1 2 (159197659961499) false).map Grid.toRows)
private def box30597_8_gram45_left : Option (Grid 12) := box30597_8_gram45_leftRows.map Grid.ofRows
private theorem box30597_8_gram45_left_eq : splitChild? row30597Orientation.signs box30597_8_gram41_right 0 0 1 2 (159197659961499) false = box30597_8_gram45_left := by decide +kernel

private def box30597_8_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram41_right 0 0 1 2 (159197659961499) true).map Grid.toRows)
private def box30597_8_gram45_right : Option (Grid 12) := box30597_8_gram45_rightRows.map Grid.ofRows
private theorem box30597_8_gram45_right_eq : splitChild? row30597Orientation.signs box30597_8_gram41_right 0 0 1 2 (159197659961499) true = box30597_8_gram45_right := by decide +kernel

private def box30597_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram45_left.bind (run row30597Orientation.signs 32 0xb761b730b12073a8b083b371b8618061a370317073a881a7a370816080a780a681a580757354b0a2537085a7a67573545471b761a75153705310b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_8_gram46_run0 : Option (Grid 12) := box30597_8_gram46_run0Rows.map Grid.ofRows
private theorem box30597_8_gram46_run0_eq : (box30597_8_gram45_left.bind (run row30597Orientation.signs 32 0xb761b730b12073a8b083b371b8618061a370317073a881a7a370816080a780a681a580757354b0a2537085a7a67573545471b761a75153705310b1a27152615270526052a251a0515021)) = box30597_8_gram46_run0 := by decide +kernel

private def box30597_8_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram46_run0.bind (run row30597Orientation.signs 5 0xb761b730b12073a8b083))).map Grid.toRows)
private def box30597_8_gram46_run32 : Option (Grid 12) := box30597_8_gram46_run32Rows.map Grid.ofRows
private theorem box30597_8_gram46_run32_eq : (box30597_8_gram46_run0.bind (run row30597Orientation.signs 5 0xb761b730b12073a8b083)) = box30597_8_gram46_run32 := by decide +kernel

private theorem box30597_8_gram46_run : box30597_8_gram45_left.bind (run row30597Orientation.signs 37 0xb761b730b12073a8b083b371b8618061a370317073a881a7a370816080a780a681a580757354b0a2537085a7a67573545471b761a75153705310b1a27152615270526052a251a0515021) = box30597_8_gram46_run32 :=
  run_from_eq row30597Orientation.signs 32 5 0xb761b730b12073a8b083b371b8618061a370317073a881a7a370816080a780a681a580757354b0a2537085a7a67573545471b761a75153705310b1a27152615270526052a251a0515021 box30597_8_gram46_run0_eq (box30597_8_gram46_run32_eq)

def box30597_8_gram46 : Tree 12 := .close 37 0xb761b730b12073a8b083b371b8618061a370317073a881a7a370816080a780a681a580757354b0a2537085a7a67573545471b761a75153705310b1a27152615270526052a251a0515021
private theorem box30597_8_gram46_checked : box30597_8_gram46.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram45_left = true :=
  Tree.checkToFrom_close_eq box30597_8_gram46_run (by decide +kernel)

private def box30597_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram45_right.bind (run row30597Orientation.signs 3 0x75a8a7517152))).map Grid.toRows)
private def box30597_8_gram47_run0 : Option (Grid 12) := box30597_8_gram47_run0Rows.map Grid.ofRows
private theorem box30597_8_gram47_run0_eq : (box30597_8_gram45_right.bind (run row30597Orientation.signs 3 0x75a8a7517152)) = box30597_8_gram47_run0 := by decide +kernel

private theorem box30597_8_gram47_run : box30597_8_gram45_right.bind (run row30597Orientation.signs 3 0x75a8a7517152) = box30597_8_gram47_run0 :=
  box30597_8_gram47_run0_eq

def box30597_8_gram47 : Tree 12 := .close 3 0x75a8a7517152
private theorem box30597_8_gram47_checked : box30597_8_gram47.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram45_right = true :=
  Tree.checkToFrom_close_eq box30597_8_gram47_run (by decide +kernel)

def box30597_8_gram45 : Tree 12 := .split 0 0x0 1 2 (159197659961499) box30597_8_gram46 box30597_8_gram47
private theorem box30597_8_gram45_checked : box30597_8_gram45.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram41_right = true :=
  Tree.checkToFrom_split_eq box30597_8_gram45_run box30597_8_gram45_left_eq box30597_8_gram45_right_eq box30597_8_gram46_checked box30597_8_gram47_checked

def box30597_8_gram41 : Tree 12 := .split 3 0xb1a5b0623120 1 10 (152698023478487) box30597_8_gram42 box30597_8_gram45
private theorem box30597_8_gram41_checked : box30597_8_gram41.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram33_right = true :=
  Tree.checkToFrom_split_eq box30597_8_gram41_run box30597_8_gram41_left_eq box30597_8_gram41_right_eq box30597_8_gram42_checked box30597_8_gram45_checked

def box30597_8_gram33 : Tree 12 := .split 0 0x0 1 2 (143829313395112) box30597_8_gram34 box30597_8_gram41
private theorem box30597_8_gram33_checked : box30597_8_gram33.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram32_left = true :=
  Tree.checkToFrom_split_eq box30597_8_gram33_run box30597_8_gram33_left_eq box30597_8_gram33_right_eq box30597_8_gram34_checked box30597_8_gram41_checked

private theorem box30597_8_gram48_run : box30597_8_gram32_right.bind (run row30597Orientation.signs 0 0x0) = box30597_8_gram32_right :=
  run_from_zero row30597Orientation.signs 0 box30597_8_gram32_right

private def box30597_8_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram32_right 0 0 1 2 (143829313395112) false).map Grid.toRows)
private def box30597_8_gram48_left : Option (Grid 12) := box30597_8_gram48_leftRows.map Grid.ofRows
private theorem box30597_8_gram48_left_eq : splitChild? row30597Orientation.signs box30597_8_gram32_right 0 0 1 2 (143829313395112) false = box30597_8_gram48_left := by decide +kernel

private def box30597_8_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram32_right 0 0 1 2 (143829313395112) true).map Grid.toRows)
private def box30597_8_gram48_right : Option (Grid 12) := box30597_8_gram48_rightRows.map Grid.ofRows
private theorem box30597_8_gram48_right_eq : splitChild? row30597Orientation.signs box30597_8_gram32_right 0 0 1 2 (143829313395112) true = box30597_8_gram48_right := by decide +kernel

private def box30597_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram48_left.bind (run row30597Orientation.signs 6 0x64755471b162b06271526152))).map Grid.toRows)
private def box30597_8_gram49_run0 : Option (Grid 12) := box30597_8_gram49_run0Rows.map Grid.ofRows
private theorem box30597_8_gram49_run0_eq : (box30597_8_gram48_left.bind (run row30597Orientation.signs 6 0x64755471b162b06271526152)) = box30597_8_gram49_run0 := by decide +kernel

private theorem box30597_8_gram49_run : box30597_8_gram48_left.bind (run row30597Orientation.signs 6 0x64755471b162b06271526152) = box30597_8_gram49_run0 :=
  box30597_8_gram49_run0_eq

private def box30597_8_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram49_run0 0 0 1 10 (188974545360101) false).map Grid.toRows)
private def box30597_8_gram49_left : Option (Grid 12) := box30597_8_gram49_leftRows.map Grid.ofRows
private theorem box30597_8_gram49_left_eq : splitChild? row30597Orientation.signs box30597_8_gram49_run0 0 0 1 10 (188974545360101) false = box30597_8_gram49_left := by decide +kernel

private def box30597_8_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram49_run0 0 0 1 10 (188974545360101) true).map Grid.toRows)
private def box30597_8_gram49_right : Option (Grid 12) := box30597_8_gram49_rightRows.map Grid.ofRows
private theorem box30597_8_gram49_right_eq : splitChild? row30597Orientation.signs box30597_8_gram49_run0 0 0 1 10 (188974545360101) true = box30597_8_gram49_right := by decide +kernel

private theorem box30597_8_gram50_run : box30597_8_gram49_left.bind (run row30597Orientation.signs 0 0x0) = box30597_8_gram49_left :=
  run_from_zero row30597Orientation.signs 0 box30597_8_gram49_left

private def box30597_8_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram49_left 0 0 1 2 (128460966828724) false).map Grid.toRows)
private def box30597_8_gram50_left : Option (Grid 12) := box30597_8_gram50_leftRows.map Grid.ofRows
private theorem box30597_8_gram50_left_eq : splitChild? row30597Orientation.signs box30597_8_gram49_left 0 0 1 2 (128460966828724) false = box30597_8_gram50_left := by decide +kernel

private def box30597_8_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram49_left 0 0 1 2 (128460966828724) true).map Grid.toRows)
private def box30597_8_gram50_right : Option (Grid 12) := box30597_8_gram50_rightRows.map Grid.ofRows
private theorem box30597_8_gram50_right_eq : splitChild? row30597Orientation.signs box30597_8_gram49_left 0 0 1 2 (128460966828724) true = box30597_8_gram50_right := by decide +kernel

private def box30597_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram50_left.bind (run row30597Orientation.signs 32 0x70a8806363b1b1603160b09363b1b37073a890b7b093637163519041b370a370537073a891b79764a3203120407664755471b761b061a7516370327064104075b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_8_gram51_run0 : Option (Grid 12) := box30597_8_gram51_run0Rows.map Grid.ofRows
private theorem box30597_8_gram51_run0_eq : (box30597_8_gram50_left.bind (run row30597Orientation.signs 32 0x70a8806363b1b1603160b09363b1b37073a890b7b093637163519041b370a370537073a891b79764a3203120407664755471b761b061a7516370327064104075b1a27152615270526052a251a0515021)) = box30597_8_gram51_run0 := by decide +kernel

private def box30597_8_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram51_run0.bind (run row30597Orientation.signs 8 0x70a8806363b1b1603160b09363b1b370))).map Grid.toRows)
private def box30597_8_gram51_run32 : Option (Grid 12) := box30597_8_gram51_run32Rows.map Grid.ofRows
private theorem box30597_8_gram51_run32_eq : (box30597_8_gram51_run0.bind (run row30597Orientation.signs 8 0x70a8806363b1b1603160b09363b1b370)) = box30597_8_gram51_run32 := by decide +kernel

private theorem box30597_8_gram51_run : box30597_8_gram50_left.bind (run row30597Orientation.signs 40 0x70a8806363b1b1603160b09363b1b37073a890b7b093637163519041b370a370537073a891b79764a3203120407664755471b761b061a7516370327064104075b1a27152615270526052a251a0515021) = box30597_8_gram51_run32 :=
  run_from_eq row30597Orientation.signs 32 8 0x70a8806363b1b1603160b09363b1b37073a890b7b093637163519041b370a370537073a891b79764a3203120407664755471b761b061a7516370327064104075b1a27152615270526052a251a0515021 box30597_8_gram51_run0_eq (box30597_8_gram51_run32_eq)

def box30597_8_gram51 : Tree 12 := .close 40 0x70a8806363b1b1603160b09363b1b37073a890b7b093637163519041b370a370537073a891b79764a3203120407664755471b761b061a7516370327064104075b1a27152615270526052a251a0515021
private theorem box30597_8_gram51_checked : box30597_8_gram51.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram50_left = true :=
  Tree.checkToFrom_close_eq box30597_8_gram51_run (by decide +kernel)

private def box30597_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram50_right.bind (run row30597Orientation.signs 32 0xb760b73070b3b073b37073a8b083b8618061b370a37073a881a781a5a785a37085ba73a8b8618160a32080a7b576b761b061a7513270b1a2b0a27152615270526052a251a05150213210))).map Grid.toRows)
private def box30597_8_gram52_run0 : Option (Grid 12) := box30597_8_gram52_run0Rows.map Grid.ofRows
private theorem box30597_8_gram52_run0_eq : (box30597_8_gram50_right.bind (run row30597Orientation.signs 32 0xb760b73070b3b073b37073a8b083b8618061b370a37073a881a781a5a785a37085ba73a8b8618160a32080a7b576b761b061a7513270b1a2b0a27152615270526052a251a05150213210)) = box30597_8_gram52_run0 := by decide +kernel

private def box30597_8_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram52_run0.bind (run row30597Orientation.signs 5 0xb760b73070b3b073b370))).map Grid.toRows)
private def box30597_8_gram52_run32 : Option (Grid 12) := box30597_8_gram52_run32Rows.map Grid.ofRows
private theorem box30597_8_gram52_run32_eq : (box30597_8_gram52_run0.bind (run row30597Orientation.signs 5 0xb760b73070b3b073b370)) = box30597_8_gram52_run32 := by decide +kernel

private theorem box30597_8_gram52_run : box30597_8_gram50_right.bind (run row30597Orientation.signs 37 0xb760b73070b3b073b37073a8b083b8618061b370a37073a881a781a5a785a37085ba73a8b8618160a32080a7b576b761b061a7513270b1a2b0a27152615270526052a251a05150213210) = box30597_8_gram52_run32 :=
  run_from_eq row30597Orientation.signs 32 5 0xb760b73070b3b073b37073a8b083b8618061b370a37073a881a781a5a785a37085ba73a8b8618160a32080a7b576b761b061a7513270b1a2b0a27152615270526052a251a05150213210 box30597_8_gram52_run0_eq (box30597_8_gram52_run32_eq)

def box30597_8_gram52 : Tree 12 := .close 37 0xb760b73070b3b073b37073a8b083b8618061b370a37073a881a781a5a785a37085ba73a8b8618160a32080a7b576b761b061a7513270b1a2b0a27152615270526052a251a05150213210
private theorem box30597_8_gram52_checked : box30597_8_gram52.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram50_right = true :=
  Tree.checkToFrom_close_eq box30597_8_gram52_run (by decide +kernel)

def box30597_8_gram50 : Tree 12 := .split 0 0x0 1 2 (128460966828724) box30597_8_gram51 box30597_8_gram52
private theorem box30597_8_gram50_checked : box30597_8_gram50.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram49_left = true :=
  Tree.checkToFrom_split_eq box30597_8_gram50_run box30597_8_gram50_left_eq box30597_8_gram50_right_eq box30597_8_gram51_checked box30597_8_gram52_checked

private def box30597_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram49_right.bind (run row30597Orientation.signs 4 0xb572b761b1a2a451))).map Grid.toRows)
private def box30597_8_gram53_run0 : Option (Grid 12) := box30597_8_gram53_run0Rows.map Grid.ofRows
private theorem box30597_8_gram53_run0_eq : (box30597_8_gram49_right.bind (run row30597Orientation.signs 4 0xb572b761b1a2a451)) = box30597_8_gram53_run0 := by decide +kernel

private theorem box30597_8_gram53_run : box30597_8_gram49_right.bind (run row30597Orientation.signs 4 0xb572b761b1a2a451) = box30597_8_gram53_run0 :=
  box30597_8_gram53_run0_eq

private def box30597_8_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram53_run0 0 0 1 2 (128460966828724) false).map Grid.toRows)
private def box30597_8_gram53_left : Option (Grid 12) := box30597_8_gram53_leftRows.map Grid.ofRows
private theorem box30597_8_gram53_left_eq : splitChild? row30597Orientation.signs box30597_8_gram53_run0 0 0 1 2 (128460966828724) false = box30597_8_gram53_left := by decide +kernel

private def box30597_8_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram53_run0 0 0 1 2 (128460966828724) true).map Grid.toRows)
private def box30597_8_gram53_right : Option (Grid 12) := box30597_8_gram53_rightRows.map Grid.ofRows
private theorem box30597_8_gram53_right_eq : splitChild? row30597Orientation.signs box30597_8_gram53_run0 0 0 1 2 (128460966828724) true = box30597_8_gram53_right := by decide +kernel

private def box30597_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram53_left.bind (run row30597Orientation.signs 32 0x987497545473985397538453954354315370312085ba32ba43b973a895b7a3b753b7b8a7b5a7a387b8a5a785738543858475a765a26595749754b492a6b073b0b370a37053703270b760b5609730923085ba73a895b753b792b732b792a6b8a5a785a675b47596749274975490b3b093a9b2b872a762b261a6b073b0a670b370a37053703270b760b560b1609730923085ba73a895b790b7a7858275b093b1a2b0a2b861b26173b0b370a3703270b760b560b160973085ba82ba73a890b781a781a5a785b093a942b861b370a370b760b16085ba73a890b781a781a5a785817595749764b093b861b370a370816085ba73a896b790b780a7a7859764b8618160a32085ba96b780a7b57664754275976464715471b861b761b061a7513270816064104075b1a2b0a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_8_gram54_run0 : Option (Grid 12) := box30597_8_gram54_run0Rows.map Grid.ofRows
private theorem box30597_8_gram54_run0_eq : (box30597_8_gram53_left.bind (run row30597Orientation.signs 32 0x987497545473985397538453954354315370312085ba32ba43b973a895b7a3b753b7b8a7b5a7a387b8a5a785738543858475a765a26595749754b492a6b073b0b370a37053703270b760b5609730923085ba73a895b753b792b732b792a6b8a5a785a675b47596749274975490b3b093a9b2b872a762b261a6b073b0a670b370a37053703270b760b560b1609730923085ba73a895b790b7a7858275b093b1a2b0a2b861b26173b0b370a3703270b760b560b160973085ba82ba73a890b781a781a5a785b093a942b861b370a370b760b16085ba73a890b781a781a5a785817595749764b093b861b370a370816085ba73a896b790b780a7a7859764b8618160a32085ba96b780a7b57664754275976464715471b861b761b061a7513270816064104075b1a2b0a27152615270526052a251a0515021)) = box30597_8_gram54_run0 := by decide +kernel

private def box30597_8_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram54_run0.bind (run row30597Orientation.signs 32 0x987497545473985397538453954354315370312085ba32ba43b973a895b7a3b753b7b8a7b5a7a387b8a5a785738543858475a765a26595749754b492a6b073b0b370a37053703270b760b5609730923085ba73a895b753b792b732b792a6b8a5a785a675b47596749274975490b3b093a9b2b872a762b261a6b073b0a670b370a37053703270b760b560b1609730923085ba73a895b790b7a7858275b093b1a2b0a2b861b26173b0b370a3703270b760b560b160973085ba82ba73a890b781a781a5a785b093a942b861b370a370b760b16085ba73a890b781a781a5a785817595749764b093b861b370a370816085ba73a896b790b7))).map Grid.toRows)
private def box30597_8_gram54_run32 : Option (Grid 12) := box30597_8_gram54_run32Rows.map Grid.ofRows
private theorem box30597_8_gram54_run32_eq : (box30597_8_gram54_run0.bind (run row30597Orientation.signs 32 0x987497545473985397538453954354315370312085ba32ba43b973a895b7a3b753b7b8a7b5a7a387b8a5a785738543858475a765a26595749754b492a6b073b0b370a37053703270b760b5609730923085ba73a895b753b792b732b792a6b8a5a785a675b47596749274975490b3b093a9b2b872a762b261a6b073b0a670b370a37053703270b760b560b1609730923085ba73a895b790b7a7858275b093b1a2b0a2b861b26173b0b370a3703270b760b560b160973085ba82ba73a890b781a781a5a785b093a942b861b370a370b760b16085ba73a890b781a781a5a785817595749764b093b861b370a370816085ba73a896b790b7)) = box30597_8_gram54_run32 := by decide +kernel

private def box30597_8_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram54_run32.bind (run row30597Orientation.signs 32 0x987497545473985397538453954354315370312085ba32ba43b973a895b7a3b753b7b8a7b5a7a387b8a5a785738543858475a765a26595749754b492a6b073b0b370a37053703270b760b5609730923085ba73a895b753b792b732b792a6b8a5a785a675b47596749274975490b3b093a9b2b872a762b261a6b073b0a670b370a37053703270b760b560b1609730923085ba73a895b790b7a7858275b093b1a2b0a2b861b26173b0b370a3703270b760b560b1609730))).map Grid.toRows)
private def box30597_8_gram54_run64 : Option (Grid 12) := box30597_8_gram54_run64Rows.map Grid.ofRows
private theorem box30597_8_gram54_run64_eq : (box30597_8_gram54_run32.bind (run row30597Orientation.signs 32 0x987497545473985397538453954354315370312085ba32ba43b973a895b7a3b753b7b8a7b5a7a387b8a5a785738543858475a765a26595749754b492a6b073b0b370a37053703270b760b5609730923085ba73a895b753b792b732b792a6b8a5a785a675b47596749274975490b3b093a9b2b872a762b261a6b073b0a670b370a37053703270b760b560b1609730923085ba73a895b790b7a7858275b093b1a2b0a2b861b26173b0b370a3703270b760b560b1609730)) = box30597_8_gram54_run64 := by decide +kernel

private def box30597_8_gram54_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram54_run64.bind (run row30597Orientation.signs 32 0x987497545473985397538453954354315370312085ba32ba43b973a895b7a3b753b7b8a7b5a7a387b8a5a785738543858475a765a26595749754b492a6b073b0b370a37053703270b760b5609730923085ba73a895b753b792b732b792a6b8a5a785a675b47596749274975490b3b093a9b2b872a762))).map Grid.toRows)
private def box30597_8_gram54_run96 : Option (Grid 12) := box30597_8_gram54_run96Rows.map Grid.ofRows
private theorem box30597_8_gram54_run96_eq : (box30597_8_gram54_run64.bind (run row30597Orientation.signs 32 0x987497545473985397538453954354315370312085ba32ba43b973a895b7a3b753b7b8a7b5a7a387b8a5a785738543858475a765a26595749754b492a6b073b0b370a37053703270b760b5609730923085ba73a895b753b792b732b792a6b8a5a785a675b47596749274975490b3b093a9b2b872a762)) = box30597_8_gram54_run96 := by decide +kernel

private def box30597_8_gram54_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram54_run96.bind (run row30597Orientation.signs 27 0x987497545473985397538453954354315370312085ba32ba43b973a895b7a3b753b7b8a7b5a7a387b8a5a785738543858475a765a265))).map Grid.toRows)
private def box30597_8_gram54_run128 : Option (Grid 12) := box30597_8_gram54_run128Rows.map Grid.ofRows
private theorem box30597_8_gram54_run128_eq : (box30597_8_gram54_run96.bind (run row30597Orientation.signs 27 0x987497545473985397538453954354315370312085ba32ba43b973a895b7a3b753b7b8a7b5a7a387b8a5a785738543858475a765a265)) = box30597_8_gram54_run128 := by decide +kernel

private theorem box30597_8_gram54_run : box30597_8_gram53_left.bind (run row30597Orientation.signs 155 0x987497545473985397538453954354315370312085ba32ba43b973a895b7a3b753b7b8a7b5a7a387b8a5a785738543858475a765a26595749754b492a6b073b0b370a37053703270b760b5609730923085ba73a895b753b792b732b792a6b8a5a785a675b47596749274975490b3b093a9b2b872a762b261a6b073b0a670b370a37053703270b760b560b1609730923085ba73a895b790b7a7858275b093b1a2b0a2b861b26173b0b370a3703270b760b560b160973085ba82ba73a890b781a781a5a785b093a942b861b370a370b760b16085ba73a890b781a781a5a785817595749764b093b861b370a370816085ba73a896b790b780a7a7859764b8618160a32085ba96b780a7b57664754275976464715471b861b761b061a7513270816064104075b1a2b0a27152615270526052a251a0515021) = box30597_8_gram54_run128 :=
  run_from_eq row30597Orientation.signs 32 123 0x987497545473985397538453954354315370312085ba32ba43b973a895b7a3b753b7b8a7b5a7a387b8a5a785738543858475a765a26595749754b492a6b073b0b370a37053703270b760b5609730923085ba73a895b753b792b732b792a6b8a5a785a675b47596749274975490b3b093a9b2b872a762b261a6b073b0a670b370a37053703270b760b560b1609730923085ba73a895b790b7a7858275b093b1a2b0a2b861b26173b0b370a3703270b760b560b160973085ba82ba73a890b781a781a5a785b093a942b861b370a370b760b16085ba73a890b781a781a5a785817595749764b093b861b370a370816085ba73a896b790b780a7a7859764b8618160a32085ba96b780a7b57664754275976464715471b861b761b061a7513270816064104075b1a2b0a27152615270526052a251a0515021 box30597_8_gram54_run0_eq (run_from_eq row30597Orientation.signs 32 91 0x987497545473985397538453954354315370312085ba32ba43b973a895b7a3b753b7b8a7b5a7a387b8a5a785738543858475a765a26595749754b492a6b073b0b370a37053703270b760b5609730923085ba73a895b753b792b732b792a6b8a5a785a675b47596749274975490b3b093a9b2b872a762b261a6b073b0a670b370a37053703270b760b560b1609730923085ba73a895b790b7a7858275b093b1a2b0a2b861b26173b0b370a3703270b760b560b160973085ba82ba73a890b781a781a5a785b093a942b861b370a370b760b16085ba73a890b781a781a5a785817595749764b093b861b370a370816085ba73a896b790b7 box30597_8_gram54_run32_eq (run_from_eq row30597Orientation.signs 32 59 0x987497545473985397538453954354315370312085ba32ba43b973a895b7a3b753b7b8a7b5a7a387b8a5a785738543858475a765a26595749754b492a6b073b0b370a37053703270b760b5609730923085ba73a895b753b792b732b792a6b8a5a785a675b47596749274975490b3b093a9b2b872a762b261a6b073b0a670b370a37053703270b760b560b1609730923085ba73a895b790b7a7858275b093b1a2b0a2b861b26173b0b370a3703270b760b560b1609730 box30597_8_gram54_run64_eq (run_from_eq row30597Orientation.signs 32 27 0x987497545473985397538453954354315370312085ba32ba43b973a895b7a3b753b7b8a7b5a7a387b8a5a785738543858475a765a26595749754b492a6b073b0b370a37053703270b760b5609730923085ba73a895b753b792b732b792a6b8a5a785a675b47596749274975490b3b093a9b2b872a762 box30597_8_gram54_run96_eq (box30597_8_gram54_run128_eq))))

def box30597_8_gram54 : Tree 12 := .close 155 0x987497545473985397538453954354315370312085ba32ba43b973a895b7a3b753b7b8a7b5a7a387b8a5a785738543858475a765a26595749754b492a6b073b0b370a37053703270b760b5609730923085ba73a895b753b792b732b792a6b8a5a785a675b47596749274975490b3b093a9b2b872a762b261a6b073b0a670b370a37053703270b760b560b1609730923085ba73a895b790b7a7858275b093b1a2b0a2b861b26173b0b370a3703270b760b560b160973085ba82ba73a890b781a781a5a785b093a942b861b370a370b760b16085ba73a890b781a781a5a785817595749764b093b861b370a370816085ba73a896b790b780a7a7859764b8618160a32085ba96b780a7b57664754275976464715471b861b761b061a7513270816064104075b1a2b0a27152615270526052a251a0515021
private theorem box30597_8_gram54_checked : box30597_8_gram54.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram53_left = true :=
  Tree.checkToFrom_close_eq box30597_8_gram54_run (by decide +kernel)

private def box30597_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram53_right.bind (run row30597Orientation.signs 22 0x75a8857181a781a5a785816085ba80a7b571b861b761a7518160b175b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_8_gram55_run0 : Option (Grid 12) := box30597_8_gram55_run0Rows.map Grid.ofRows
private theorem box30597_8_gram55_run0_eq : (box30597_8_gram53_right.bind (run row30597Orientation.signs 22 0x75a8857181a781a5a785816085ba80a7b571b861b761a7518160b175b1a27152615270526052a251a0515021)) = box30597_8_gram55_run0 := by decide +kernel

private theorem box30597_8_gram55_run : box30597_8_gram53_right.bind (run row30597Orientation.signs 22 0x75a8857181a781a5a785816085ba80a7b571b861b761a7518160b175b1a27152615270526052a251a0515021) = box30597_8_gram55_run0 :=
  box30597_8_gram55_run0_eq

def box30597_8_gram55 : Tree 12 := .close 22 0x75a8857181a781a5a785816085ba80a7b571b861b761a7518160b175b1a27152615270526052a251a0515021
private theorem box30597_8_gram55_checked : box30597_8_gram55.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram53_right = true :=
  Tree.checkToFrom_close_eq box30597_8_gram55_run (by decide +kernel)

def box30597_8_gram53 : Tree 12 := .split 4 0xb572b761b1a2a451 1 2 (128460966828724) box30597_8_gram54 box30597_8_gram55
private theorem box30597_8_gram53_checked : box30597_8_gram53.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram49_right = true :=
  Tree.checkToFrom_split_eq box30597_8_gram53_run box30597_8_gram53_left_eq box30597_8_gram53_right_eq box30597_8_gram54_checked box30597_8_gram55_checked

def box30597_8_gram49 : Tree 12 := .split 6 0x64755471b162b06271526152 1 10 (188974545360101) box30597_8_gram50 box30597_8_gram53
private theorem box30597_8_gram49_checked : box30597_8_gram49.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram48_left = true :=
  Tree.checkToFrom_split_eq box30597_8_gram49_run box30597_8_gram49_left_eq box30597_8_gram49_right_eq box30597_8_gram50_checked box30597_8_gram53_checked

private def box30597_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram48_right.bind (run row30597Orientation.signs 2 0xb1627152))).map Grid.toRows)
private def box30597_8_gram56_run0 : Option (Grid 12) := box30597_8_gram56_run0Rows.map Grid.ofRows
private theorem box30597_8_gram56_run0_eq : (box30597_8_gram48_right.bind (run row30597Orientation.signs 2 0xb1627152)) = box30597_8_gram56_run0 := by decide +kernel

private theorem box30597_8_gram56_run : box30597_8_gram48_right.bind (run row30597Orientation.signs 2 0xb1627152) = box30597_8_gram56_run0 :=
  box30597_8_gram56_run0_eq

private def box30597_8_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram56_run0 0 0 1 10 (188974545360101) false).map Grid.toRows)
private def box30597_8_gram56_left : Option (Grid 12) := box30597_8_gram56_leftRows.map Grid.ofRows
private theorem box30597_8_gram56_left_eq : splitChild? row30597Orientation.signs box30597_8_gram56_run0 0 0 1 10 (188974545360101) false = box30597_8_gram56_left := by decide +kernel

private def box30597_8_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram56_run0 0 0 1 10 (188974545360101) true).map Grid.toRows)
private def box30597_8_gram56_right : Option (Grid 12) := box30597_8_gram56_rightRows.map Grid.ofRows
private theorem box30597_8_gram56_right_eq : splitChild? row30597Orientation.signs box30597_8_gram56_run0 0 0 1 10 (188974545360101) true = box30597_8_gram56_right := by decide +kernel

private def box30597_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram56_left.bind (run row30597Orientation.signs 3 0x81a585a7a751))).map Grid.toRows)
private def box30597_8_gram57_run0 : Option (Grid 12) := box30597_8_gram57_run0Rows.map Grid.ofRows
private theorem box30597_8_gram57_run0_eq : (box30597_8_gram56_left.bind (run row30597Orientation.signs 3 0x81a585a7a751)) = box30597_8_gram57_run0 := by decide +kernel

private theorem box30597_8_gram57_run : box30597_8_gram56_left.bind (run row30597Orientation.signs 3 0x81a585a7a751) = box30597_8_gram57_run0 :=
  box30597_8_gram57_run0_eq

private def box30597_8_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram57_run0 0 0 1 2 (159197659961499) false).map Grid.toRows)
private def box30597_8_gram57_left : Option (Grid 12) := box30597_8_gram57_leftRows.map Grid.ofRows
private theorem box30597_8_gram57_left_eq : splitChild? row30597Orientation.signs box30597_8_gram57_run0 0 0 1 2 (159197659961499) false = box30597_8_gram57_left := by decide +kernel

private def box30597_8_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram57_run0 0 0 1 2 (159197659961499) true).map Grid.toRows)
private def box30597_8_gram57_right : Option (Grid 12) := box30597_8_gram57_rightRows.map Grid.ofRows
private theorem box30597_8_gram57_right_eq : splitChild? row30597Orientation.signs box30597_8_gram57_run0 0 0 1 2 (159197659961499) true = box30597_8_gram57_right := by decide +kernel

private def box30597_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram57_left.bind (run row30597Orientation.signs 19 0x81a5857185ba81a7b576b861b761a751816080a78075b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_8_gram58_run0 : Option (Grid 12) := box30597_8_gram58_run0Rows.map Grid.ofRows
private theorem box30597_8_gram58_run0_eq : (box30597_8_gram57_left.bind (run row30597Orientation.signs 19 0x81a5857185ba81a7b576b861b761a751816080a78075b1a27152615270526052a251a0515021)) = box30597_8_gram58_run0 := by decide +kernel

private theorem box30597_8_gram58_run : box30597_8_gram57_left.bind (run row30597Orientation.signs 19 0x81a5857185ba81a7b576b861b761a751816080a78075b1a27152615270526052a251a0515021) = box30597_8_gram58_run0 :=
  box30597_8_gram58_run0_eq

def box30597_8_gram58 : Tree 12 := .close 19 0x81a5857185ba81a7b576b861b761a751816080a78075b1a27152615270526052a251a0515021
private theorem box30597_8_gram58_checked : box30597_8_gram58.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram57_left = true :=
  Tree.checkToFrom_close_eq box30597_8_gram58_run (by decide +kernel)

private def box30597_8_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram57_right.bind (run row30597Orientation.signs 7 0x81a681a5a6758571a75181757152))).map Grid.toRows)
private def box30597_8_gram59_run0 : Option (Grid 12) := box30597_8_gram59_run0Rows.map Grid.ofRows
private theorem box30597_8_gram59_run0_eq : (box30597_8_gram57_right.bind (run row30597Orientation.signs 7 0x81a681a5a6758571a75181757152)) = box30597_8_gram59_run0 := by decide +kernel

private theorem box30597_8_gram59_run : box30597_8_gram57_right.bind (run row30597Orientation.signs 7 0x81a681a5a6758571a75181757152) = box30597_8_gram59_run0 :=
  box30597_8_gram59_run0_eq

def box30597_8_gram59 : Tree 12 := .close 7 0x81a681a5a6758571a75181757152
private theorem box30597_8_gram59_checked : box30597_8_gram59.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram57_right = true :=
  Tree.checkToFrom_close_eq box30597_8_gram59_run (by decide +kernel)

def box30597_8_gram57 : Tree 12 := .split 3 0x81a585a7a751 1 2 (159197659961499) box30597_8_gram58 box30597_8_gram59
private theorem box30597_8_gram57_checked : box30597_8_gram57.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram56_left = true :=
  Tree.checkToFrom_split_eq box30597_8_gram57_run box30597_8_gram57_left_eq box30597_8_gram57_right_eq box30597_8_gram58_checked box30597_8_gram59_checked

private def box30597_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram56_right.bind (run row30597Orientation.signs 7 0x71a881a5857181a5817585a7a751))).map Grid.toRows)
private def box30597_8_gram60_run0 : Option (Grid 12) := box30597_8_gram60_run0Rows.map Grid.ofRows
private theorem box30597_8_gram60_run0_eq : (box30597_8_gram56_right.bind (run row30597Orientation.signs 7 0x71a881a5857181a5817585a7a751)) = box30597_8_gram60_run0 := by decide +kernel

private theorem box30597_8_gram60_run : box30597_8_gram56_right.bind (run row30597Orientation.signs 7 0x71a881a5857181a5817585a7a751) = box30597_8_gram60_run0 :=
  box30597_8_gram60_run0_eq

def box30597_8_gram60 : Tree 12 := .close 7 0x71a881a5857181a5817585a7a751
private theorem box30597_8_gram60_checked : box30597_8_gram60.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram56_right = true :=
  Tree.checkToFrom_close_eq box30597_8_gram60_run (by decide +kernel)

def box30597_8_gram56 : Tree 12 := .split 2 0xb1627152 1 10 (188974545360101) box30597_8_gram57 box30597_8_gram60
private theorem box30597_8_gram56_checked : box30597_8_gram56.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram48_right = true :=
  Tree.checkToFrom_split_eq box30597_8_gram56_run box30597_8_gram56_left_eq box30597_8_gram56_right_eq box30597_8_gram57_checked box30597_8_gram60_checked

def box30597_8_gram48 : Tree 12 := .split 0 0x0 1 2 (143829313395112) box30597_8_gram49 box30597_8_gram56
private theorem box30597_8_gram48_checked : box30597_8_gram48.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram32_right = true :=
  Tree.checkToFrom_split_eq box30597_8_gram48_run box30597_8_gram48_left_eq box30597_8_gram48_right_eq box30597_8_gram49_checked box30597_8_gram56_checked

def box30597_8_gram32 : Tree 12 := .split 1 0x3210 1 10 (170836284419294) box30597_8_gram33 box30597_8_gram48
theorem box30597_8_gram32_checked : box30597_8_gram32.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram28_right = true :=
  Tree.checkToFrom_split_eq box30597_8_gram32_run box30597_8_gram32_left_eq box30597_8_gram32_right_eq box30597_8_gram33_checked box30597_8_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
