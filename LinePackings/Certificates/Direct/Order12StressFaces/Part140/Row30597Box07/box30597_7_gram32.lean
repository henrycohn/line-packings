module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box07.Bounds

/-! # Gram checks for row 30597 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30597_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram28_right.bind (run row30597Orientation.signs 1 0x3210))).map Grid.toRows)
private def box30597_7_gram32_run0 : Option (Grid 12) := box30597_7_gram32_run0Rows.map Grid.ofRows
private theorem box30597_7_gram32_run0_eq : (box30597_7_gram28_right.bind (run row30597Orientation.signs 1 0x3210)) = box30597_7_gram32_run0 := by decide +kernel

private theorem box30597_7_gram32_run : box30597_7_gram28_right.bind (run row30597Orientation.signs 1 0x3210) = box30597_7_gram32_run0 :=
  box30597_7_gram32_run0_eq

private def box30597_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram32_run0 0 0 1 10 (169756072252495) false).map Grid.toRows)
private def box30597_7_gram32_left : Option (Grid 12) := box30597_7_gram32_leftRows.map Grid.ofRows
private theorem box30597_7_gram32_left_eq : splitChild? row30597Orientation.signs box30597_7_gram32_run0 0 0 1 10 (169756072252495) false = box30597_7_gram32_left := by decide +kernel

private def box30597_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram32_run0 0 0 1 10 (169756072252495) true).map Grid.toRows)
private def box30597_7_gram32_right : Option (Grid 12) := box30597_7_gram32_rightRows.map Grid.ofRows
private theorem box30597_7_gram32_right_eq : splitChild? row30597Orientation.signs box30597_7_gram32_run0 0 0 1 10 (169756072252495) true = box30597_7_gram32_right := by decide +kernel

private theorem box30597_7_gram33_run : box30597_7_gram32_left.bind (run row30597Orientation.signs 0 0x0) = box30597_7_gram32_left :=
  run_from_zero row30597Orientation.signs 0 box30597_7_gram32_left

private def box30597_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram32_left 0 0 1 2 (144471243503125) false).map Grid.toRows)
private def box30597_7_gram33_left : Option (Grid 12) := box30597_7_gram33_leftRows.map Grid.ofRows
private theorem box30597_7_gram33_left_eq : splitChild? row30597Orientation.signs box30597_7_gram32_left 0 0 1 2 (144471243503125) false = box30597_7_gram33_left := by decide +kernel

private def box30597_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram32_left 0 0 1 2 (144471243503125) true).map Grid.toRows)
private def box30597_7_gram33_right : Option (Grid 12) := box30597_7_gram33_rightRows.map Grid.ofRows
private theorem box30597_7_gram33_right_eq : splitChild? row30597Orientation.signs box30597_7_gram32_left 0 0 1 2 (144471243503125) true = box30597_7_gram33_right := by decide +kernel

private def box30597_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram33_left.bind (run row30597Orientation.signs 4 0x64525471b0627152))).map Grid.toRows)
private def box30597_7_gram34_run0 : Option (Grid 12) := box30597_7_gram34_run0Rows.map Grid.ofRows
private theorem box30597_7_gram34_run0_eq : (box30597_7_gram33_left.bind (run row30597Orientation.signs 4 0x64525471b0627152)) = box30597_7_gram34_run0 := by decide +kernel

private theorem box30597_7_gram34_run : box30597_7_gram33_left.bind (run row30597Orientation.signs 4 0x64525471b0627152) = box30597_7_gram34_run0 :=
  box30597_7_gram34_run0_eq

private def box30597_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram34_run0 0 0 1 10 (151262423181755) false).map Grid.toRows)
private def box30597_7_gram34_left : Option (Grid 12) := box30597_7_gram34_leftRows.map Grid.ofRows
private theorem box30597_7_gram34_left_eq : splitChild? row30597Orientation.signs box30597_7_gram34_run0 0 0 1 10 (151262423181755) false = box30597_7_gram34_left := by decide +kernel

private def box30597_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram34_run0 0 0 1 10 (151262423181755) true).map Grid.toRows)
private def box30597_7_gram34_right : Option (Grid 12) := box30597_7_gram34_rightRows.map Grid.ofRows
private theorem box30597_7_gram34_right_eq : splitChild? row30597Orientation.signs box30597_7_gram34_run0 0 0 1 10 (151262423181755) true = box30597_7_gram34_right := by decide +kernel

private theorem box30597_7_gram35_run : box30597_7_gram34_left.bind (run row30597Orientation.signs 0 0x0) = box30597_7_gram34_left :=
  run_from_zero row30597Orientation.signs 0 box30597_7_gram34_left

private def box30597_7_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram34_left 0 0 1 2 (128845370068629) false).map Grid.toRows)
private def box30597_7_gram35_left : Option (Grid 12) := box30597_7_gram35_leftRows.map Grid.ofRows
private theorem box30597_7_gram35_left_eq : splitChild? row30597Orientation.signs box30597_7_gram34_left 0 0 1 2 (128845370068629) false = box30597_7_gram35_left := by decide +kernel

private def box30597_7_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram34_left 0 0 1 2 (128845370068629) true).map Grid.toRows)
private def box30597_7_gram35_right : Option (Grid 12) := box30597_7_gram35_rightRows.map Grid.ofRows
private theorem box30597_7_gram35_right_eq : splitChild? row30597Orientation.signs box30597_7_gram34_left 0 0 1 2 (128845370068629) true = box30597_7_gram35_right := by decide +kernel

private def box30597_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram35_left.bind (run row30597Orientation.signs 30 0x40b9b0619041b16040b9b093904191b79764b4a2a421b32131204076647542755471b761b0613270a475a765b1a27152615270526052a251a6215021))).map Grid.toRows)
private def box30597_7_gram36_run0 : Option (Grid 12) := box30597_7_gram36_run0Rows.map Grid.ofRows
private theorem box30597_7_gram36_run0_eq : (box30597_7_gram35_left.bind (run row30597Orientation.signs 30 0x40b9b0619041b16040b9b093904191b79764b4a2a421b32131204076647542755471b761b0613270a475a765b1a27152615270526052a251a6215021)) = box30597_7_gram36_run0 := by decide +kernel

private theorem box30597_7_gram36_run : box30597_7_gram35_left.bind (run row30597Orientation.signs 30 0x40b9b0619041b16040b9b093904191b79764b4a2a421b32131204076647542755471b761b0613270a475a765b1a27152615270526052a251a6215021) = box30597_7_gram36_run0 :=
  box30597_7_gram36_run0_eq

def box30597_7_gram36 : Tree 12 := .close 30 0x40b9b0619041b16040b9b093904191b79764b4a2a421b32131204076647542755471b761b0613270a475a765b1a27152615270526052a251a6215021
private theorem box30597_7_gram36_checked : box30597_7_gram36.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram35_left = true :=
  Tree.checkToFrom_close_eq box30597_7_gram36_run (by decide +kernel)

private def box30597_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram35_right.bind (run row30597Orientation.signs 32 0x63b131b0b3706370b760b16073a8b0936351b370a370537073a8b0939041b321a37073a891b79764a3213120647554714071b761b061a75132704075b1a27152615270526052a251a05150213210))).map Grid.toRows)
private def box30597_7_gram37_run0 : Option (Grid 12) := box30597_7_gram37_run0Rows.map Grid.ofRows
private theorem box30597_7_gram37_run0_eq : (box30597_7_gram35_right.bind (run row30597Orientation.signs 32 0x63b131b0b3706370b760b16073a8b0936351b370a370537073a8b0939041b321a37073a891b79764a3213120647554714071b761b061a75132704075b1a27152615270526052a251a05150213210)) = box30597_7_gram37_run0 := by decide +kernel

private def box30597_7_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram37_run0.bind (run row30597Orientation.signs 7 0x63b131b0b3706370b760b16073a8))).map Grid.toRows)
private def box30597_7_gram37_run32 : Option (Grid 12) := box30597_7_gram37_run32Rows.map Grid.ofRows
private theorem box30597_7_gram37_run32_eq : (box30597_7_gram37_run0.bind (run row30597Orientation.signs 7 0x63b131b0b3706370b760b16073a8)) = box30597_7_gram37_run32 := by decide +kernel

private theorem box30597_7_gram37_run : box30597_7_gram35_right.bind (run row30597Orientation.signs 39 0x63b131b0b3706370b760b16073a8b0936351b370a370537073a8b0939041b321a37073a891b79764a3213120647554714071b761b061a75132704075b1a27152615270526052a251a05150213210) = box30597_7_gram37_run32 :=
  run_from_eq row30597Orientation.signs 32 7 0x63b131b0b3706370b760b16073a8b0936351b370a370537073a8b0939041b321a37073a891b79764a3213120647554714071b761b061a75132704075b1a27152615270526052a251a05150213210 box30597_7_gram37_run0_eq (box30597_7_gram37_run32_eq)

def box30597_7_gram37 : Tree 12 := .close 39 0x63b131b0b3706370b760b16073a8b0936351b370a370537073a8b0939041b321a37073a891b79764a3213120647554714071b761b061a75132704075b1a27152615270526052a251a05150213210
private theorem box30597_7_gram37_checked : box30597_7_gram37.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram35_right = true :=
  Tree.checkToFrom_close_eq box30597_7_gram37_run (by decide +kernel)

def box30597_7_gram35 : Tree 12 := .split 0 0x0 1 2 (128845370068629) box30597_7_gram36 box30597_7_gram37
private theorem box30597_7_gram35_checked : box30597_7_gram35.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram34_left = true :=
  Tree.checkToFrom_split_eq box30597_7_gram35_run box30597_7_gram35_left_eq box30597_7_gram35_right_eq box30597_7_gram36_checked box30597_7_gram37_checked

private theorem box30597_7_gram38_run : box30597_7_gram34_right.bind (run row30597Orientation.signs 0 0x0) = box30597_7_gram34_right :=
  run_from_zero row30597Orientation.signs 0 box30597_7_gram34_right

private def box30597_7_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram34_right 0 0 1 2 (128845370068629) false).map Grid.toRows)
private def box30597_7_gram38_left : Option (Grid 12) := box30597_7_gram38_leftRows.map Grid.ofRows
private theorem box30597_7_gram38_left_eq : splitChild? row30597Orientation.signs box30597_7_gram34_right 0 0 1 2 (128845370068629) false = box30597_7_gram38_left := by decide +kernel

private def box30597_7_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram34_right 0 0 1 2 (128845370068629) true).map Grid.toRows)
private def box30597_7_gram38_right : Option (Grid 12) := box30597_7_gram38_rightRows.map Grid.ofRows
private theorem box30597_7_gram38_right_eq : splitChild? row30597Orientation.signs box30597_7_gram34_right 0 0 1 2 (128845370068629) true = box30597_7_gram38_right := by decide +kernel

private def box30597_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram38_left.bind (run row30597Orientation.signs 32 0xb7a0a780b760a0b6b093806363b16321b370b760b160635073a890b7b0939041b370a370537073a891b79764b3214021a320532031204076647542755471b761b061a75163703270b1a27152615270526052a251a051a6215021))).map Grid.toRows)
private def box30597_7_gram39_run0 : Option (Grid 12) := box30597_7_gram39_run0Rows.map Grid.ofRows
private theorem box30597_7_gram39_run0_eq : (box30597_7_gram38_left.bind (run row30597Orientation.signs 32 0xb7a0a780b760a0b6b093806363b16321b370b760b160635073a890b7b0939041b370a370537073a891b79764b3214021a320532031204076647542755471b761b061a75163703270b1a27152615270526052a251a051a6215021)) = box30597_7_gram39_run0 := by decide +kernel

private def box30597_7_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram39_run0.bind (run row30597Orientation.signs 13 0xb7a0a780b760a0b6b093806363b16321b370b760b160635073a8))).map Grid.toRows)
private def box30597_7_gram39_run32 : Option (Grid 12) := box30597_7_gram39_run32Rows.map Grid.ofRows
private theorem box30597_7_gram39_run32_eq : (box30597_7_gram39_run0.bind (run row30597Orientation.signs 13 0xb7a0a780b760a0b6b093806363b16321b370b760b160635073a8)) = box30597_7_gram39_run32 := by decide +kernel

private theorem box30597_7_gram39_run : box30597_7_gram38_left.bind (run row30597Orientation.signs 45 0xb7a0a780b760a0b6b093806363b16321b370b760b160635073a890b7b0939041b370a370537073a891b79764b3214021a320532031204076647542755471b761b061a75163703270b1a27152615270526052a251a051a6215021) = box30597_7_gram39_run32 :=
  run_from_eq row30597Orientation.signs 32 13 0xb7a0a780b760a0b6b093806363b16321b370b760b160635073a890b7b0939041b370a370537073a891b79764b3214021a320532031204076647542755471b761b061a75163703270b1a27152615270526052a251a051a6215021 box30597_7_gram39_run0_eq (box30597_7_gram39_run32_eq)

def box30597_7_gram39 : Tree 12 := .close 45 0xb7a0a780b760a0b6b093806363b16321b370b760b160635073a890b7b0939041b370a370537073a891b79764b3214021a320532031204076647542755471b761b061a75163703270b1a27152615270526052a251a051a6215021
private theorem box30597_7_gram39_checked : box30597_7_gram39.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram38_left = true :=
  Tree.checkToFrom_close_eq box30597_7_gram39_run (by decide +kernel)

private def box30597_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram38_right.bind (run row30597Orientation.signs 32 0xb073b06363b1b061b37063703170b16073a8b093b3716351a3705370317073a89041a37073a891b79764a3213120647554714071b761b061a75132704075b1a27152615270526052a251a05150213210))).map Grid.toRows)
private def box30597_7_gram40_run0 : Option (Grid 12) := box30597_7_gram40_run0Rows.map Grid.ofRows
private theorem box30597_7_gram40_run0_eq : (box30597_7_gram38_right.bind (run row30597Orientation.signs 32 0xb073b06363b1b061b37063703170b16073a8b093b3716351a3705370317073a89041a37073a891b79764a3213120647554714071b761b061a75132704075b1a27152615270526052a251a05150213210)) = box30597_7_gram40_run0 := by decide +kernel

private def box30597_7_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram40_run0.bind (run row30597Orientation.signs 8 0xb073b06363b1b061b37063703170b160))).map Grid.toRows)
private def box30597_7_gram40_run32 : Option (Grid 12) := box30597_7_gram40_run32Rows.map Grid.ofRows
private theorem box30597_7_gram40_run32_eq : (box30597_7_gram40_run0.bind (run row30597Orientation.signs 8 0xb073b06363b1b061b37063703170b160)) = box30597_7_gram40_run32 := by decide +kernel

private theorem box30597_7_gram40_run : box30597_7_gram38_right.bind (run row30597Orientation.signs 40 0xb073b06363b1b061b37063703170b16073a8b093b3716351a3705370317073a89041a37073a891b79764a3213120647554714071b761b061a75132704075b1a27152615270526052a251a05150213210) = box30597_7_gram40_run32 :=
  run_from_eq row30597Orientation.signs 32 8 0xb073b06363b1b061b37063703170b16073a8b093b3716351a3705370317073a89041a37073a891b79764a3213120647554714071b761b061a75132704075b1a27152615270526052a251a05150213210 box30597_7_gram40_run0_eq (box30597_7_gram40_run32_eq)

def box30597_7_gram40 : Tree 12 := .close 40 0xb073b06363b1b061b37063703170b16073a8b093b3716351a3705370317073a89041a37073a891b79764a3213120647554714071b761b061a75132704075b1a27152615270526052a251a05150213210
private theorem box30597_7_gram40_checked : box30597_7_gram40.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram38_right = true :=
  Tree.checkToFrom_close_eq box30597_7_gram40_run (by decide +kernel)

def box30597_7_gram38 : Tree 12 := .split 0 0x0 1 2 (128845370068629) box30597_7_gram39 box30597_7_gram40
private theorem box30597_7_gram38_checked : box30597_7_gram38.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram34_right = true :=
  Tree.checkToFrom_split_eq box30597_7_gram38_run box30597_7_gram38_left_eq box30597_7_gram38_right_eq box30597_7_gram39_checked box30597_7_gram40_checked

def box30597_7_gram34 : Tree 12 := .split 4 0x64525471b0627152 1 10 (151262423181755) box30597_7_gram35 box30597_7_gram38
private theorem box30597_7_gram34_checked : box30597_7_gram34.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram33_left = true :=
  Tree.checkToFrom_split_eq box30597_7_gram34_run box30597_7_gram34_left_eq box30597_7_gram34_right_eq box30597_7_gram35_checked box30597_7_gram38_checked

private def box30597_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram33_right.bind (run row30597Orientation.signs 3 0xb1a5b0623120))).map Grid.toRows)
private def box30597_7_gram41_run0 : Option (Grid 12) := box30597_7_gram41_run0Rows.map Grid.ofRows
private theorem box30597_7_gram41_run0_eq : (box30597_7_gram33_right.bind (run row30597Orientation.signs 3 0xb1a5b0623120)) = box30597_7_gram41_run0 := by decide +kernel

private theorem box30597_7_gram41_run : box30597_7_gram33_right.bind (run row30597Orientation.signs 3 0xb1a5b0623120) = box30597_7_gram41_run0 :=
  box30597_7_gram41_run0_eq

private def box30597_7_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram41_run0 0 0 1 10 (151262423181755) false).map Grid.toRows)
private def box30597_7_gram41_left : Option (Grid 12) := box30597_7_gram41_leftRows.map Grid.ofRows
private theorem box30597_7_gram41_left_eq : splitChild? row30597Orientation.signs box30597_7_gram41_run0 0 0 1 10 (151262423181755) false = box30597_7_gram41_left := by decide +kernel

private def box30597_7_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram41_run0 0 0 1 10 (151262423181755) true).map Grid.toRows)
private def box30597_7_gram41_right : Option (Grid 12) := box30597_7_gram41_rightRows.map Grid.ofRows
private theorem box30597_7_gram41_right_eq : splitChild? row30597Orientation.signs box30597_7_gram41_run0 0 0 1 10 (151262423181755) true = box30597_7_gram41_right := by decide +kernel

private theorem box30597_7_gram42_run : box30597_7_gram41_left.bind (run row30597Orientation.signs 0 0x0) = box30597_7_gram41_left :=
  run_from_zero row30597Orientation.signs 0 box30597_7_gram41_left

private def box30597_7_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram41_left 0 0 1 2 (160097116937621) false).map Grid.toRows)
private def box30597_7_gram42_left : Option (Grid 12) := box30597_7_gram42_leftRows.map Grid.ofRows
private theorem box30597_7_gram42_left_eq : splitChild? row30597Orientation.signs box30597_7_gram41_left 0 0 1 2 (160097116937621) false = box30597_7_gram42_left := by decide +kernel

private def box30597_7_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram41_left 0 0 1 2 (160097116937621) true).map Grid.toRows)
private def box30597_7_gram42_right : Option (Grid 12) := box30597_7_gram42_rightRows.map Grid.ofRows
private theorem box30597_7_gram42_right_eq : splitChild? row30597Orientation.signs box30597_7_gram41_left 0 0 1 2 (160097116937621) true = box30597_7_gram42_right := by decide +kernel

private def box30597_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram42_left.bind (run row30597Orientation.signs 29 0xb210b083b371317073a8b8618061a37081a781757354a061537085a7a67573545471b761a751a65153705310b1a27152615270526052a2515021))).map Grid.toRows)
private def box30597_7_gram43_run0 : Option (Grid 12) := box30597_7_gram43_run0Rows.map Grid.ofRows
private theorem box30597_7_gram43_run0_eq : (box30597_7_gram42_left.bind (run row30597Orientation.signs 29 0xb210b083b371317073a8b8618061a37081a781757354a061537085a7a67573545471b761a751a65153705310b1a27152615270526052a2515021)) = box30597_7_gram43_run0 := by decide +kernel

private theorem box30597_7_gram43_run : box30597_7_gram42_left.bind (run row30597Orientation.signs 29 0xb210b083b371317073a8b8618061a37081a781757354a061537085a7a67573545471b761a751a65153705310b1a27152615270526052a2515021) = box30597_7_gram43_run0 :=
  box30597_7_gram43_run0_eq

def box30597_7_gram43 : Tree 12 := .close 29 0xb210b083b371317073a8b8618061a37081a781757354a061537085a7a67573545471b761a751a65153705310b1a27152615270526052a2515021
private theorem box30597_7_gram43_checked : box30597_7_gram43.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram42_left = true :=
  Tree.checkToFrom_close_eq box30597_7_gram43_run (by decide +kernel)

private def box30597_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram42_right.bind (run row30597Orientation.signs 17 0xa785857185bab5a681a5a675b871857181a7817585a7b761a751b1a271526152a251))).map Grid.toRows)
private def box30597_7_gram44_run0 : Option (Grid 12) := box30597_7_gram44_run0Rows.map Grid.ofRows
private theorem box30597_7_gram44_run0_eq : (box30597_7_gram42_right.bind (run row30597Orientation.signs 17 0xa785857185bab5a681a5a675b871857181a7817585a7b761a751b1a271526152a251)) = box30597_7_gram44_run0 := by decide +kernel

private theorem box30597_7_gram44_run : box30597_7_gram42_right.bind (run row30597Orientation.signs 17 0xa785857185bab5a681a5a675b871857181a7817585a7b761a751b1a271526152a251) = box30597_7_gram44_run0 :=
  box30597_7_gram44_run0_eq

def box30597_7_gram44 : Tree 12 := .close 17 0xa785857185bab5a681a5a675b871857181a7817585a7b761a751b1a271526152a251
private theorem box30597_7_gram44_checked : box30597_7_gram44.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram42_right = true :=
  Tree.checkToFrom_close_eq box30597_7_gram44_run (by decide +kernel)

def box30597_7_gram42 : Tree 12 := .split 0 0x0 1 2 (160097116937621) box30597_7_gram43 box30597_7_gram44
private theorem box30597_7_gram42_checked : box30597_7_gram42.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram41_left = true :=
  Tree.checkToFrom_split_eq box30597_7_gram42_run box30597_7_gram42_left_eq box30597_7_gram42_right_eq box30597_7_gram43_checked box30597_7_gram44_checked

private def box30597_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram41_right.bind (run row30597Orientation.signs 1 0x81a5))).map Grid.toRows)
private def box30597_7_gram45_run0 : Option (Grid 12) := box30597_7_gram45_run0Rows.map Grid.ofRows
private theorem box30597_7_gram45_run0_eq : (box30597_7_gram41_right.bind (run row30597Orientation.signs 1 0x81a5)) = box30597_7_gram45_run0 := by decide +kernel

private theorem box30597_7_gram45_run : box30597_7_gram41_right.bind (run row30597Orientation.signs 1 0x81a5) = box30597_7_gram45_run0 :=
  box30597_7_gram45_run0_eq

private def box30597_7_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram45_run0 0 0 1 2 (160097116937621) false).map Grid.toRows)
private def box30597_7_gram45_left : Option (Grid 12) := box30597_7_gram45_leftRows.map Grid.ofRows
private theorem box30597_7_gram45_left_eq : splitChild? row30597Orientation.signs box30597_7_gram45_run0 0 0 1 2 (160097116937621) false = box30597_7_gram45_left := by decide +kernel

private def box30597_7_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram45_run0 0 0 1 2 (160097116937621) true).map Grid.toRows)
private def box30597_7_gram45_right : Option (Grid 12) := box30597_7_gram45_rightRows.map Grid.ofRows
private theorem box30597_7_gram45_right_eq : splitChild? row30597Orientation.signs box30597_7_gram45_run0 0 0 1 2 (160097116937621) true = box30597_7_gram45_right := by decide +kernel

private def box30597_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram45_left.bind (run row30597Orientation.signs 32 0xb760b73073a8b083b371b8618061a370317073a881a7a370816080a780757354b0a2537085a773545471b761a75153705310b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_7_gram46_run0 : Option (Grid 12) := box30597_7_gram46_run0Rows.map Grid.ofRows
private theorem box30597_7_gram46_run0_eq : (box30597_7_gram45_left.bind (run row30597Orientation.signs 32 0xb760b73073a8b083b371b8618061a370317073a881a7a370816080a780757354b0a2537085a773545471b761a75153705310b1a27152615270526052a251a0515021)) = box30597_7_gram46_run0 := by decide +kernel

private def box30597_7_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram46_run0.bind (run row30597Orientation.signs 1 0xb760))).map Grid.toRows)
private def box30597_7_gram46_run32 : Option (Grid 12) := box30597_7_gram46_run32Rows.map Grid.ofRows
private theorem box30597_7_gram46_run32_eq : (box30597_7_gram46_run0.bind (run row30597Orientation.signs 1 0xb760)) = box30597_7_gram46_run32 := by decide +kernel

private theorem box30597_7_gram46_run : box30597_7_gram45_left.bind (run row30597Orientation.signs 33 0xb760b73073a8b083b371b8618061a370317073a881a7a370816080a780757354b0a2537085a773545471b761a75153705310b1a27152615270526052a251a0515021) = box30597_7_gram46_run32 :=
  run_from_eq row30597Orientation.signs 32 1 0xb760b73073a8b083b371b8618061a370317073a881a7a370816080a780757354b0a2537085a773545471b761a75153705310b1a27152615270526052a251a0515021 box30597_7_gram46_run0_eq (box30597_7_gram46_run32_eq)

def box30597_7_gram46 : Tree 12 := .close 33 0xb760b73073a8b083b371b8618061a370317073a881a7a370816080a780757354b0a2537085a773545471b761a75153705310b1a27152615270526052a251a0515021
private theorem box30597_7_gram46_checked : box30597_7_gram46.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram45_left = true :=
  Tree.checkToFrom_close_eq box30597_7_gram46_run (by decide +kernel)

private def box30597_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram45_right.bind (run row30597Orientation.signs 3 0x75a8a7517152))).map Grid.toRows)
private def box30597_7_gram47_run0 : Option (Grid 12) := box30597_7_gram47_run0Rows.map Grid.ofRows
private theorem box30597_7_gram47_run0_eq : (box30597_7_gram45_right.bind (run row30597Orientation.signs 3 0x75a8a7517152)) = box30597_7_gram47_run0 := by decide +kernel

private theorem box30597_7_gram47_run : box30597_7_gram45_right.bind (run row30597Orientation.signs 3 0x75a8a7517152) = box30597_7_gram47_run0 :=
  box30597_7_gram47_run0_eq

def box30597_7_gram47 : Tree 12 := .close 3 0x75a8a7517152
private theorem box30597_7_gram47_checked : box30597_7_gram47.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram45_right = true :=
  Tree.checkToFrom_close_eq box30597_7_gram47_run (by decide +kernel)

def box30597_7_gram45 : Tree 12 := .split 1 0x81a5 1 2 (160097116937621) box30597_7_gram46 box30597_7_gram47
private theorem box30597_7_gram45_checked : box30597_7_gram45.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram41_right = true :=
  Tree.checkToFrom_split_eq box30597_7_gram45_run box30597_7_gram45_left_eq box30597_7_gram45_right_eq box30597_7_gram46_checked box30597_7_gram47_checked

def box30597_7_gram41 : Tree 12 := .split 3 0xb1a5b0623120 1 10 (151262423181755) box30597_7_gram42 box30597_7_gram45
private theorem box30597_7_gram41_checked : box30597_7_gram41.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram33_right = true :=
  Tree.checkToFrom_split_eq box30597_7_gram41_run box30597_7_gram41_left_eq box30597_7_gram41_right_eq box30597_7_gram42_checked box30597_7_gram45_checked

def box30597_7_gram33 : Tree 12 := .split 0 0x0 1 2 (144471243503125) box30597_7_gram34 box30597_7_gram41
private theorem box30597_7_gram33_checked : box30597_7_gram33.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram32_left = true :=
  Tree.checkToFrom_split_eq box30597_7_gram33_run box30597_7_gram33_left_eq box30597_7_gram33_right_eq box30597_7_gram34_checked box30597_7_gram41_checked

private def box30597_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram32_right.bind (run row30597Orientation.signs 1 0xb7a2))).map Grid.toRows)
private def box30597_7_gram48_run0 : Option (Grid 12) := box30597_7_gram48_run0Rows.map Grid.ofRows
private theorem box30597_7_gram48_run0_eq : (box30597_7_gram32_right.bind (run row30597Orientation.signs 1 0xb7a2)) = box30597_7_gram48_run0 := by decide +kernel

private theorem box30597_7_gram48_run : box30597_7_gram32_right.bind (run row30597Orientation.signs 1 0xb7a2) = box30597_7_gram48_run0 :=
  box30597_7_gram48_run0_eq

private def box30597_7_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram48_run0 0 0 1 2 (144471243503125) false).map Grid.toRows)
private def box30597_7_gram48_left : Option (Grid 12) := box30597_7_gram48_leftRows.map Grid.ofRows
private theorem box30597_7_gram48_left_eq : splitChild? row30597Orientation.signs box30597_7_gram48_run0 0 0 1 2 (144471243503125) false = box30597_7_gram48_left := by decide +kernel

private def box30597_7_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram48_run0 0 0 1 2 (144471243503125) true).map Grid.toRows)
private def box30597_7_gram48_right : Option (Grid 12) := box30597_7_gram48_rightRows.map Grid.ofRows
private theorem box30597_7_gram48_right_eq : splitChild? row30597Orientation.signs box30597_7_gram48_run0 0 0 1 2 (144471243503125) true = box30597_7_gram48_right := by decide +kernel

private def box30597_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram48_left.bind (run row30597Orientation.signs 5 0x5471b162b06271526152))).map Grid.toRows)
private def box30597_7_gram49_run0 : Option (Grid 12) := box30597_7_gram49_run0Rows.map Grid.ofRows
private theorem box30597_7_gram49_run0_eq : (box30597_7_gram48_left.bind (run row30597Orientation.signs 5 0x5471b162b06271526152)) = box30597_7_gram49_run0 := by decide +kernel

private theorem box30597_7_gram49_run : box30597_7_gram48_left.bind (run row30597Orientation.signs 5 0x5471b162b06271526152) = box30597_7_gram49_run0 :=
  box30597_7_gram49_run0_eq

private def box30597_7_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram49_run0 0 0 1 10 (188249721323235) false).map Grid.toRows)
private def box30597_7_gram49_left : Option (Grid 12) := box30597_7_gram49_leftRows.map Grid.ofRows
private theorem box30597_7_gram49_left_eq : splitChild? row30597Orientation.signs box30597_7_gram49_run0 0 0 1 10 (188249721323235) false = box30597_7_gram49_left := by decide +kernel

private def box30597_7_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram49_run0 0 0 1 10 (188249721323235) true).map Grid.toRows)
private def box30597_7_gram49_right : Option (Grid 12) := box30597_7_gram49_rightRows.map Grid.ofRows
private theorem box30597_7_gram49_right_eq : splitChild? row30597Orientation.signs box30597_7_gram49_run0 0 0 1 10 (188249721323235) true = box30597_7_gram49_right := by decide +kernel

private theorem box30597_7_gram50_run : box30597_7_gram49_left.bind (run row30597Orientation.signs 0 0x0) = box30597_7_gram49_left :=
  run_from_zero row30597Orientation.signs 0 box30597_7_gram49_left

private def box30597_7_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram49_left 0 0 1 2 (128845370068629) false).map Grid.toRows)
private def box30597_7_gram50_left : Option (Grid 12) := box30597_7_gram50_leftRows.map Grid.ofRows
private theorem box30597_7_gram50_left_eq : splitChild? row30597Orientation.signs box30597_7_gram49_left 0 0 1 2 (128845370068629) false = box30597_7_gram50_left := by decide +kernel

private def box30597_7_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram49_left 0 0 1 2 (128845370068629) true).map Grid.toRows)
private def box30597_7_gram50_right : Option (Grid 12) := box30597_7_gram50_rightRows.map Grid.ofRows
private theorem box30597_7_gram50_right_eq : splitChild? row30597Orientation.signs box30597_7_gram49_left 0 0 1 2 (128845370068629) true = box30597_7_gram50_right := by decide +kernel

private def box30597_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram50_left.bind (run row30597Orientation.signs 32 0xa086806363b1a6b0b1603160b09363b1b37073a890b7b093637163519041b370a370537073a891b79764b3214021a3203120647542755471b761b061a7516370327064104075b1a27152615270526052a251a051a6215021))).map Grid.toRows)
private def box30597_7_gram51_run0 : Option (Grid 12) := box30597_7_gram51_run0Rows.map Grid.ofRows
private theorem box30597_7_gram51_run0_eq : (box30597_7_gram50_left.bind (run row30597Orientation.signs 32 0xa086806363b1a6b0b1603160b09363b1b37073a890b7b093637163519041b370a370537073a891b79764b3214021a3203120647542755471b761b061a7516370327064104075b1a27152615270526052a251a051a6215021)) = box30597_7_gram51_run0 := by decide +kernel

private def box30597_7_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram51_run0.bind (run row30597Orientation.signs 12 0xa086806363b1a6b0b1603160b09363b1b37073a890b7b093))).map Grid.toRows)
private def box30597_7_gram51_run32 : Option (Grid 12) := box30597_7_gram51_run32Rows.map Grid.ofRows
private theorem box30597_7_gram51_run32_eq : (box30597_7_gram51_run0.bind (run row30597Orientation.signs 12 0xa086806363b1a6b0b1603160b09363b1b37073a890b7b093)) = box30597_7_gram51_run32 := by decide +kernel

private theorem box30597_7_gram51_run : box30597_7_gram50_left.bind (run row30597Orientation.signs 44 0xa086806363b1a6b0b1603160b09363b1b37073a890b7b093637163519041b370a370537073a891b79764b3214021a3203120647542755471b761b061a7516370327064104075b1a27152615270526052a251a051a6215021) = box30597_7_gram51_run32 :=
  run_from_eq row30597Orientation.signs 32 12 0xa086806363b1a6b0b1603160b09363b1b37073a890b7b093637163519041b370a370537073a891b79764b3214021a3203120647542755471b761b061a7516370327064104075b1a27152615270526052a251a051a6215021 box30597_7_gram51_run0_eq (box30597_7_gram51_run32_eq)

def box30597_7_gram51 : Tree 12 := .close 44 0xa086806363b1a6b0b1603160b09363b1b37073a890b7b093637163519041b370a370537073a891b79764b3214021a3203120647542755471b761b061a7516370327064104075b1a27152615270526052a251a051a6215021
private theorem box30597_7_gram51_checked : box30597_7_gram51.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram50_left = true :=
  Tree.checkToFrom_close_eq box30597_7_gram51_run (by decide +kernel)

private def box30597_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram50_right.bind (run row30597Orientation.signs 32 0xb073b072b76173b0b160b73073a8b083b8618061b370a37073a881a781a5a785a37085ba73a8b8618160a32080a7b576b761b061a7513270b1a2b0a27152615270526052a251a05150213210))).map Grid.toRows)
private def box30597_7_gram52_run0 : Option (Grid 12) := box30597_7_gram52_run0Rows.map Grid.ofRows
private theorem box30597_7_gram52_run0_eq : (box30597_7_gram50_right.bind (run row30597Orientation.signs 32 0xb073b072b76173b0b160b73073a8b083b8618061b370a37073a881a781a5a785a37085ba73a8b8618160a32080a7b576b761b061a7513270b1a2b0a27152615270526052a251a05150213210)) = box30597_7_gram52_run0 := by decide +kernel

private def box30597_7_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram52_run0.bind (run row30597Orientation.signs 6 0xb073b072b76173b0b160b730))).map Grid.toRows)
private def box30597_7_gram52_run32 : Option (Grid 12) := box30597_7_gram52_run32Rows.map Grid.ofRows
private theorem box30597_7_gram52_run32_eq : (box30597_7_gram52_run0.bind (run row30597Orientation.signs 6 0xb073b072b76173b0b160b730)) = box30597_7_gram52_run32 := by decide +kernel

private theorem box30597_7_gram52_run : box30597_7_gram50_right.bind (run row30597Orientation.signs 38 0xb073b072b76173b0b160b73073a8b083b8618061b370a37073a881a781a5a785a37085ba73a8b8618160a32080a7b576b761b061a7513270b1a2b0a27152615270526052a251a05150213210) = box30597_7_gram52_run32 :=
  run_from_eq row30597Orientation.signs 32 6 0xb073b072b76173b0b160b73073a8b083b8618061b370a37073a881a781a5a785a37085ba73a8b8618160a32080a7b576b761b061a7513270b1a2b0a27152615270526052a251a05150213210 box30597_7_gram52_run0_eq (box30597_7_gram52_run32_eq)

def box30597_7_gram52 : Tree 12 := .close 38 0xb073b072b76173b0b160b73073a8b083b8618061b370a37073a881a781a5a785a37085ba73a8b8618160a32080a7b576b761b061a7513270b1a2b0a27152615270526052a251a05150213210
private theorem box30597_7_gram52_checked : box30597_7_gram52.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram50_right = true :=
  Tree.checkToFrom_close_eq box30597_7_gram52_run (by decide +kernel)

def box30597_7_gram50 : Tree 12 := .split 0 0x0 1 2 (128845370068629) box30597_7_gram51 box30597_7_gram52
private theorem box30597_7_gram50_checked : box30597_7_gram50.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram49_left = true :=
  Tree.checkToFrom_split_eq box30597_7_gram50_run box30597_7_gram50_left_eq box30597_7_gram50_right_eq box30597_7_gram51_checked box30597_7_gram52_checked

private def box30597_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram49_right.bind (run row30597Orientation.signs 3 0xb572b761b1a2))).map Grid.toRows)
private def box30597_7_gram53_run0 : Option (Grid 12) := box30597_7_gram53_run0Rows.map Grid.ofRows
private theorem box30597_7_gram53_run0_eq : (box30597_7_gram49_right.bind (run row30597Orientation.signs 3 0xb572b761b1a2)) = box30597_7_gram53_run0 := by decide +kernel

private theorem box30597_7_gram53_run : box30597_7_gram49_right.bind (run row30597Orientation.signs 3 0xb572b761b1a2) = box30597_7_gram53_run0 :=
  box30597_7_gram53_run0_eq

private def box30597_7_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram53_run0 0 0 1 2 (128845370068629) false).map Grid.toRows)
private def box30597_7_gram53_left : Option (Grid 12) := box30597_7_gram53_leftRows.map Grid.ofRows
private theorem box30597_7_gram53_left_eq : splitChild? row30597Orientation.signs box30597_7_gram53_run0 0 0 1 2 (128845370068629) false = box30597_7_gram53_left := by decide +kernel

private def box30597_7_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram53_run0 0 0 1 2 (128845370068629) true).map Grid.toRows)
private def box30597_7_gram53_right : Option (Grid 12) := box30597_7_gram53_rightRows.map Grid.ofRows
private theorem box30597_7_gram53_right_eq : splitChild? row30597Orientation.signs box30597_7_gram53_run0 0 0 1 2 (128845370068629) true = box30597_7_gram53_right := by decide +kernel

private def box30597_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram53_left.bind (run row30597Orientation.signs 32 0x6174715464735473537263b173b032b0b2a05370b760b160316032ba43b973a8a386b475b073b1a2b0a2b492a76263b1b261a6b073b0b370a3706370b760b560b160316092303120921063b973a832b7a7859674917490b3b09373b0b370a3703270b760973085ba73a890b7a785b093b861b370a37085ba73a890b781a7a785907595749764b861a370816085ba73a896b780a7a785b4759764b86195418160a32085ba80a7b576647542755471b861b761b061a7513270816064104075b1a2b0a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_7_gram54_run0 : Option (Grid 12) := box30597_7_gram54_run0Rows.map Grid.ofRows
private theorem box30597_7_gram54_run0_eq : (box30597_7_gram53_left.bind (run row30597Orientation.signs 32 0x6174715464735473537263b173b032b0b2a05370b760b160316032ba43b973a8a386b475b073b1a2b0a2b492a76263b1b261a6b073b0b370a3706370b760b560b160316092303120921063b973a832b7a7859674917490b3b09373b0b370a3703270b760973085ba73a890b7a785b093b861b370a37085ba73a890b781a7a785907595749764b861a370816085ba73a896b780a7a785b4759764b86195418160a32085ba80a7b576647542755471b861b761b061a7513270816064104075b1a2b0a27152615270526052a251a0515021)) = box30597_7_gram54_run0 := by decide +kernel

private def box30597_7_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram54_run0.bind (run row30597Orientation.signs 32 0x6174715464735473537263b173b032b0b2a05370b760b160316032ba43b973a8a386b475b073b1a2b0a2b492a76263b1b261a6b073b0b370a3706370b760b560b160316092303120921063b973a832b7a7859674917490b3b09373b0b370a3703270b760973085ba73a890b7a785b093b861b370a37085ba73a890b781a7a785907595749764b861a370816085ba73a8))).map Grid.toRows)
private def box30597_7_gram54_run32 : Option (Grid 12) := box30597_7_gram54_run32Rows.map Grid.ofRows
private theorem box30597_7_gram54_run32_eq : (box30597_7_gram54_run0.bind (run row30597Orientation.signs 32 0x6174715464735473537263b173b032b0b2a05370b760b160316032ba43b973a8a386b475b073b1a2b0a2b492a76263b1b261a6b073b0b370a3706370b760b560b160316092303120921063b973a832b7a7859674917490b3b09373b0b370a3703270b760973085ba73a890b7a785b093b861b370a37085ba73a890b781a7a785907595749764b861a370816085ba73a8)) = box30597_7_gram54_run32 := by decide +kernel

private def box30597_7_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram54_run32.bind (run row30597Orientation.signs 32 0x6174715464735473537263b173b032b0b2a05370b760b160316032ba43b973a8a386b475b073b1a2b0a2b492a76263b1b261a6b073b0b370a3706370b760b560b160316092303120921063b973a832b7))).map Grid.toRows)
private def box30597_7_gram54_run64 : Option (Grid 12) := box30597_7_gram54_run64Rows.map Grid.ofRows
private theorem box30597_7_gram54_run64_eq : (box30597_7_gram54_run32.bind (run row30597Orientation.signs 32 0x6174715464735473537263b173b032b0b2a05370b760b160316032ba43b973a8a386b475b073b1a2b0a2b492a76263b1b261a6b073b0b370a3706370b760b560b160316092303120921063b973a832b7)) = box30597_7_gram54_run64 := by decide +kernel

private def box30597_7_gram54_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram54_run64.bind (run row30597Orientation.signs 8 0x6174715464735473537263b173b032b0))).map Grid.toRows)
private def box30597_7_gram54_run96 : Option (Grid 12) := box30597_7_gram54_run96Rows.map Grid.ofRows
private theorem box30597_7_gram54_run96_eq : (box30597_7_gram54_run64.bind (run row30597Orientation.signs 8 0x6174715464735473537263b173b032b0)) = box30597_7_gram54_run96 := by decide +kernel

private theorem box30597_7_gram54_run : box30597_7_gram53_left.bind (run row30597Orientation.signs 104 0x6174715464735473537263b173b032b0b2a05370b760b160316032ba43b973a8a386b475b073b1a2b0a2b492a76263b1b261a6b073b0b370a3706370b760b560b160316092303120921063b973a832b7a7859674917490b3b09373b0b370a3703270b760973085ba73a890b7a785b093b861b370a37085ba73a890b781a7a785907595749764b861a370816085ba73a896b780a7a785b4759764b86195418160a32085ba80a7b576647542755471b861b761b061a7513270816064104075b1a2b0a27152615270526052a251a0515021) = box30597_7_gram54_run96 :=
  run_from_eq row30597Orientation.signs 32 72 0x6174715464735473537263b173b032b0b2a05370b760b160316032ba43b973a8a386b475b073b1a2b0a2b492a76263b1b261a6b073b0b370a3706370b760b560b160316092303120921063b973a832b7a7859674917490b3b09373b0b370a3703270b760973085ba73a890b7a785b093b861b370a37085ba73a890b781a7a785907595749764b861a370816085ba73a896b780a7a785b4759764b86195418160a32085ba80a7b576647542755471b861b761b061a7513270816064104075b1a2b0a27152615270526052a251a0515021 box30597_7_gram54_run0_eq (run_from_eq row30597Orientation.signs 32 40 0x6174715464735473537263b173b032b0b2a05370b760b160316032ba43b973a8a386b475b073b1a2b0a2b492a76263b1b261a6b073b0b370a3706370b760b560b160316092303120921063b973a832b7a7859674917490b3b09373b0b370a3703270b760973085ba73a890b7a785b093b861b370a37085ba73a890b781a7a785907595749764b861a370816085ba73a8 box30597_7_gram54_run32_eq (run_from_eq row30597Orientation.signs 32 8 0x6174715464735473537263b173b032b0b2a05370b760b160316032ba43b973a8a386b475b073b1a2b0a2b492a76263b1b261a6b073b0b370a3706370b760b560b160316092303120921063b973a832b7 box30597_7_gram54_run64_eq (box30597_7_gram54_run96_eq)))

def box30597_7_gram54 : Tree 12 := .close 104 0x6174715464735473537263b173b032b0b2a05370b760b160316032ba43b973a8a386b475b073b1a2b0a2b492a76263b1b261a6b073b0b370a3706370b760b560b160316092303120921063b973a832b7a7859674917490b3b09373b0b370a3703270b760973085ba73a890b7a785b093b861b370a37085ba73a890b781a7a785907595749764b861a370816085ba73a896b780a7a785b4759764b86195418160a32085ba80a7b576647542755471b861b761b061a7513270816064104075b1a2b0a27152615270526052a251a0515021
private theorem box30597_7_gram54_checked : box30597_7_gram54.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram53_left = true :=
  Tree.checkToFrom_close_eq box30597_7_gram54_run (by decide +kernel)

private def box30597_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram53_right.bind (run row30597Orientation.signs 32 0x51a885a781a7a18781a571a5a7858175857185ba81a781a5a785b861816085ba80a7b175b571b861b761a7518160b175b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_7_gram55_run0 : Option (Grid 12) := box30597_7_gram55_run0Rows.map Grid.ofRows
private theorem box30597_7_gram55_run0_eq : (box30597_7_gram53_right.bind (run row30597Orientation.signs 32 0x51a885a781a7a18781a571a5a7858175857185ba81a781a5a785b861816085ba80a7b175b571b861b761a7518160b175b1a27152615270526052a251a0515021)) = box30597_7_gram55_run0 := by decide +kernel

private theorem box30597_7_gram55_run : box30597_7_gram53_right.bind (run row30597Orientation.signs 32 0x51a885a781a7a18781a571a5a7858175857185ba81a781a5a785b861816085ba80a7b175b571b861b761a7518160b175b1a27152615270526052a251a0515021) = box30597_7_gram55_run0 :=
  box30597_7_gram55_run0_eq

def box30597_7_gram55 : Tree 12 := .close 32 0x51a885a781a7a18781a571a5a7858175857185ba81a781a5a785b861816085ba80a7b175b571b861b761a7518160b175b1a27152615270526052a251a0515021
private theorem box30597_7_gram55_checked : box30597_7_gram55.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram53_right = true :=
  Tree.checkToFrom_close_eq box30597_7_gram55_run (by decide +kernel)

def box30597_7_gram53 : Tree 12 := .split 3 0xb572b761b1a2 1 2 (128845370068629) box30597_7_gram54 box30597_7_gram55
private theorem box30597_7_gram53_checked : box30597_7_gram53.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram49_right = true :=
  Tree.checkToFrom_split_eq box30597_7_gram53_run box30597_7_gram53_left_eq box30597_7_gram53_right_eq box30597_7_gram54_checked box30597_7_gram55_checked

def box30597_7_gram49 : Tree 12 := .split 5 0x5471b162b06271526152 1 10 (188249721323235) box30597_7_gram50 box30597_7_gram53
private theorem box30597_7_gram49_checked : box30597_7_gram49.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram48_left = true :=
  Tree.checkToFrom_split_eq box30597_7_gram49_run box30597_7_gram49_left_eq box30597_7_gram49_right_eq box30597_7_gram50_checked box30597_7_gram53_checked

private def box30597_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram48_right.bind (run row30597Orientation.signs 10 0xb1758175b571b76185a7a751b1a2b16271526152))).map Grid.toRows)
private def box30597_7_gram56_run0 : Option (Grid 12) := box30597_7_gram56_run0Rows.map Grid.ofRows
private theorem box30597_7_gram56_run0_eq : (box30597_7_gram48_right.bind (run row30597Orientation.signs 10 0xb1758175b571b76185a7a751b1a2b16271526152)) = box30597_7_gram56_run0 := by decide +kernel

private theorem box30597_7_gram56_run : box30597_7_gram48_right.bind (run row30597Orientation.signs 10 0xb1758175b571b76185a7a751b1a2b16271526152) = box30597_7_gram56_run0 :=
  box30597_7_gram56_run0_eq

private def box30597_7_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram56_run0 0 0 1 10 (188249721323235) false).map Grid.toRows)
private def box30597_7_gram56_left : Option (Grid 12) := box30597_7_gram56_leftRows.map Grid.ofRows
private theorem box30597_7_gram56_left_eq : splitChild? row30597Orientation.signs box30597_7_gram56_run0 0 0 1 10 (188249721323235) false = box30597_7_gram56_left := by decide +kernel

private def box30597_7_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram56_run0 0 0 1 10 (188249721323235) true).map Grid.toRows)
private def box30597_7_gram56_right : Option (Grid 12) := box30597_7_gram56_rightRows.map Grid.ofRows
private theorem box30597_7_gram56_right_eq : splitChild? row30597Orientation.signs box30597_7_gram56_run0 0 0 1 10 (188249721323235) true = box30597_7_gram56_right := by decide +kernel

private def box30597_7_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram56_left.bind (run row30597Orientation.signs 3 0x81a585a7a751))).map Grid.toRows)
private def box30597_7_gram57_run0 : Option (Grid 12) := box30597_7_gram57_run0Rows.map Grid.ofRows
private theorem box30597_7_gram57_run0_eq : (box30597_7_gram56_left.bind (run row30597Orientation.signs 3 0x81a585a7a751)) = box30597_7_gram57_run0 := by decide +kernel

private theorem box30597_7_gram57_run : box30597_7_gram56_left.bind (run row30597Orientation.signs 3 0x81a585a7a751) = box30597_7_gram57_run0 :=
  box30597_7_gram57_run0_eq

private def box30597_7_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram57_run0 0 0 1 2 (160097116937621) false).map Grid.toRows)
private def box30597_7_gram57_left : Option (Grid 12) := box30597_7_gram57_leftRows.map Grid.ofRows
private theorem box30597_7_gram57_left_eq : splitChild? row30597Orientation.signs box30597_7_gram57_run0 0 0 1 2 (160097116937621) false = box30597_7_gram57_left := by decide +kernel

private def box30597_7_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram57_run0 0 0 1 2 (160097116937621) true).map Grid.toRows)
private def box30597_7_gram57_right : Option (Grid 12) := box30597_7_gram57_rightRows.map Grid.ofRows
private theorem box30597_7_gram57_right_eq : splitChild? row30597Orientation.signs box30597_7_gram57_run0 0 0 1 2 (160097116937621) true = box30597_7_gram57_right := by decide +kernel

private def box30597_7_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram57_left.bind (run row30597Orientation.signs 20 0x71a5a785857185ba81a7b576b861b761a751816080a78075b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_7_gram58_run0 : Option (Grid 12) := box30597_7_gram58_run0Rows.map Grid.ofRows
private theorem box30597_7_gram58_run0_eq : (box30597_7_gram57_left.bind (run row30597Orientation.signs 20 0x71a5a785857185ba81a7b576b861b761a751816080a78075b1a27152615270526052a251a0515021)) = box30597_7_gram58_run0 := by decide +kernel

private theorem box30597_7_gram58_run : box30597_7_gram57_left.bind (run row30597Orientation.signs 20 0x71a5a785857185ba81a7b576b861b761a751816080a78075b1a27152615270526052a251a0515021) = box30597_7_gram58_run0 :=
  box30597_7_gram58_run0_eq

def box30597_7_gram58 : Tree 12 := .close 20 0x71a5a785857185ba81a7b576b861b761a751816080a78075b1a27152615270526052a251a0515021
private theorem box30597_7_gram58_checked : box30597_7_gram58.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram57_left = true :=
  Tree.checkToFrom_close_eq box30597_7_gram58_run (by decide +kernel)

private def box30597_7_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram57_right.bind (run row30597Orientation.signs 6 0xa18585a1857181a781757152))).map Grid.toRows)
private def box30597_7_gram59_run0 : Option (Grid 12) := box30597_7_gram59_run0Rows.map Grid.ofRows
private theorem box30597_7_gram59_run0_eq : (box30597_7_gram57_right.bind (run row30597Orientation.signs 6 0xa18585a1857181a781757152)) = box30597_7_gram59_run0 := by decide +kernel

private theorem box30597_7_gram59_run : box30597_7_gram57_right.bind (run row30597Orientation.signs 6 0xa18585a1857181a781757152) = box30597_7_gram59_run0 :=
  box30597_7_gram59_run0_eq

def box30597_7_gram59 : Tree 12 := .close 6 0xa18585a1857181a781757152
private theorem box30597_7_gram59_checked : box30597_7_gram59.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram57_right = true :=
  Tree.checkToFrom_close_eq box30597_7_gram59_run (by decide +kernel)

def box30597_7_gram57 : Tree 12 := .split 3 0x81a585a7a751 1 2 (160097116937621) box30597_7_gram58 box30597_7_gram59
private theorem box30597_7_gram57_checked : box30597_7_gram57.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram56_left = true :=
  Tree.checkToFrom_split_eq box30597_7_gram57_run box30597_7_gram57_left_eq box30597_7_gram57_right_eq box30597_7_gram58_checked box30597_7_gram59_checked

private def box30597_7_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram56_right.bind (run row30597Orientation.signs 14 0xa18781a571a5a7858175857185ba81a58175b571b86185a7b1a7a751))).map Grid.toRows)
private def box30597_7_gram60_run0 : Option (Grid 12) := box30597_7_gram60_run0Rows.map Grid.ofRows
private theorem box30597_7_gram60_run0_eq : (box30597_7_gram56_right.bind (run row30597Orientation.signs 14 0xa18781a571a5a7858175857185ba81a58175b571b86185a7b1a7a751)) = box30597_7_gram60_run0 := by decide +kernel

private theorem box30597_7_gram60_run : box30597_7_gram56_right.bind (run row30597Orientation.signs 14 0xa18781a571a5a7858175857185ba81a58175b571b86185a7b1a7a751) = box30597_7_gram60_run0 :=
  box30597_7_gram60_run0_eq

def box30597_7_gram60 : Tree 12 := .close 14 0xa18781a571a5a7858175857185ba81a58175b571b86185a7b1a7a751
private theorem box30597_7_gram60_checked : box30597_7_gram60.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram56_right = true :=
  Tree.checkToFrom_close_eq box30597_7_gram60_run (by decide +kernel)

def box30597_7_gram56 : Tree 12 := .split 10 0xb1758175b571b76185a7a751b1a2b16271526152 1 10 (188249721323235) box30597_7_gram57 box30597_7_gram60
private theorem box30597_7_gram56_checked : box30597_7_gram56.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram48_right = true :=
  Tree.checkToFrom_split_eq box30597_7_gram56_run box30597_7_gram56_left_eq box30597_7_gram56_right_eq box30597_7_gram57_checked box30597_7_gram60_checked

def box30597_7_gram48 : Tree 12 := .split 1 0xb7a2 1 2 (144471243503125) box30597_7_gram49 box30597_7_gram56
private theorem box30597_7_gram48_checked : box30597_7_gram48.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram32_right = true :=
  Tree.checkToFrom_split_eq box30597_7_gram48_run box30597_7_gram48_left_eq box30597_7_gram48_right_eq box30597_7_gram49_checked box30597_7_gram56_checked

def box30597_7_gram32 : Tree 12 := .split 1 0x3210 1 10 (169756072252495) box30597_7_gram33 box30597_7_gram48
theorem box30597_7_gram32_checked : box30597_7_gram32.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram28_right = true :=
  Tree.checkToFrom_split_eq box30597_7_gram32_run box30597_7_gram32_left_eq box30597_7_gram32_right_eq box30597_7_gram33_checked box30597_7_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
