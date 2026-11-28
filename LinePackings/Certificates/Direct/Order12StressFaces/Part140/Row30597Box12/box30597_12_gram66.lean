module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box12.Bounds

/-! # Gram checks for row 30597 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30597_12_gram66_run : box30597_12_gram46_right.bind (run row30597Orientation.signs 0 0x0) = box30597_12_gram46_right :=
  run_from_zero row30597Orientation.signs 0 box30597_12_gram46_right

private def box30597_12_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram46_right 0 0 1 2 (141172672540706) false).map Grid.toRows)
private def box30597_12_gram66_left : Option (Grid 12) := box30597_12_gram66_leftRows.map Grid.ofRows
private theorem box30597_12_gram66_left_eq : splitChild? row30597Orientation.signs box30597_12_gram46_right 0 0 1 2 (141172672540706) false = box30597_12_gram66_left := by decide +kernel

private def box30597_12_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram46_right 0 0 1 2 (141172672540706) true).map Grid.toRows)
private def box30597_12_gram66_right : Option (Grid 12) := box30597_12_gram66_rightRows.map Grid.ofRows
private theorem box30597_12_gram66_right_eq : splitChild? row30597Orientation.signs box30597_12_gram46_right 0 0 1 2 (141172672540706) true = box30597_12_gram66_right := by decide +kernel

private def box30597_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram66_left.bind (run row30597Orientation.signs 2 0x54717152))).map Grid.toRows)
private def box30597_12_gram67_run0 : Option (Grid 12) := box30597_12_gram67_run0Rows.map Grid.ofRows
private theorem box30597_12_gram67_run0_eq : (box30597_12_gram66_left.bind (run row30597Orientation.signs 2 0x54717152)) = box30597_12_gram67_run0 := by decide +kernel

private theorem box30597_12_gram67_run : box30597_12_gram66_left.bind (run row30597Orientation.signs 2 0x54717152) = box30597_12_gram67_run0 :=
  box30597_12_gram67_run0_eq

private def box30597_12_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram67_run0 0 0 1 10 (191964277306581) false).map Grid.toRows)
private def box30597_12_gram67_left : Option (Grid 12) := box30597_12_gram67_leftRows.map Grid.ofRows
private theorem box30597_12_gram67_left_eq : splitChild? row30597Orientation.signs box30597_12_gram67_run0 0 0 1 10 (191964277306581) false = box30597_12_gram67_left := by decide +kernel

private def box30597_12_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram67_run0 0 0 1 10 (191964277306581) true).map Grid.toRows)
private def box30597_12_gram67_right : Option (Grid 12) := box30597_12_gram67_rightRows.map Grid.ofRows
private theorem box30597_12_gram67_right_eq : splitChild? row30597Orientation.signs box30597_12_gram67_run0 0 0 1 10 (191964277306581) true = box30597_12_gram67_right := by decide +kernel

private theorem box30597_12_gram68_run : box30597_12_gram67_left.bind (run row30597Orientation.signs 0 0x0) = box30597_12_gram67_left :=
  run_from_zero row30597Orientation.signs 0 box30597_12_gram67_left

private def box30597_12_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram67_left 0 0 1 2 (126852106170244) false).map Grid.toRows)
private def box30597_12_gram68_left : Option (Grid 12) := box30597_12_gram68_leftRows.map Grid.ofRows
private theorem box30597_12_gram68_left_eq : splitChild? row30597Orientation.signs box30597_12_gram67_left 0 0 1 2 (126852106170244) false = box30597_12_gram68_left := by decide +kernel

private def box30597_12_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram67_left 0 0 1 2 (126852106170244) true).map Grid.toRows)
private def box30597_12_gram68_right : Option (Grid 12) := box30597_12_gram68_rightRows.map Grid.ofRows
private theorem box30597_12_gram68_right_eq : splitChild? row30597Orientation.signs box30597_12_gram67_left 0 0 1 2 (126852106170244) true = box30597_12_gram68_right := by decide +kernel

private def box30597_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram68_left.bind (run row30597Orientation.signs 32 0x73a8a37073a86321a370635073a8a370537073a89764a320532031204076647542755471a751327064104075a4b2b1a2a7627152615270526052a251a051a6215021))).map Grid.toRows)
private def box30597_12_gram69_run0 : Option (Grid 12) := box30597_12_gram69_run0Rows.map Grid.ofRows
private theorem box30597_12_gram69_run0_eq : (box30597_12_gram68_left.bind (run row30597Orientation.signs 32 0x73a8a37073a86321a370635073a8a370537073a89764a320532031204076647542755471a751327064104075a4b2b1a2a7627152615270526052a251a051a6215021)) = box30597_12_gram69_run0 := by decide +kernel

private def box30597_12_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram69_run0.bind (run row30597Orientation.signs 1 0x73a8))).map Grid.toRows)
private def box30597_12_gram69_run32 : Option (Grid 12) := box30597_12_gram69_run32Rows.map Grid.ofRows
private theorem box30597_12_gram69_run32_eq : (box30597_12_gram69_run0.bind (run row30597Orientation.signs 1 0x73a8)) = box30597_12_gram69_run32 := by decide +kernel

private theorem box30597_12_gram69_run : box30597_12_gram68_left.bind (run row30597Orientation.signs 33 0x73a8a37073a86321a370635073a8a370537073a89764a320532031204076647542755471a751327064104075a4b2b1a2a7627152615270526052a251a051a6215021) = box30597_12_gram69_run32 :=
  run_from_eq row30597Orientation.signs 32 1 0x73a8a37073a86321a370635073a8a370537073a89764a320532031204076647542755471a751327064104075a4b2b1a2a7627152615270526052a251a051a6215021 box30597_12_gram69_run0_eq (box30597_12_gram69_run32_eq)

private def box30597_12_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram69_run32 0 0 1 10 (183651140995552) false).map Grid.toRows)
private def box30597_12_gram69_left : Option (Grid 12) := box30597_12_gram69_leftRows.map Grid.ofRows
private theorem box30597_12_gram69_left_eq : splitChild? row30597Orientation.signs box30597_12_gram69_run32 0 0 1 10 (183651140995552) false = box30597_12_gram69_left := by decide +kernel

private def box30597_12_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram69_run32 0 0 1 10 (183651140995552) true).map Grid.toRows)
private def box30597_12_gram69_right : Option (Grid 12) := box30597_12_gram69_rightRows.map Grid.ofRows
private theorem box30597_12_gram69_right_eq : splitChild? row30597Orientation.signs box30597_12_gram69_run32 0 0 1 10 (183651140995552) true = box30597_12_gram69_right := by decide +kernel

private def box30597_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram69_left.bind (run row30597Orientation.signs 32 0xa08780a6a675a765806363b1a6b0a7808670b1603160b0938063b1a263b1b361b2616370316073a890b7b0939043b1a263b1b761b361b261b061a370637043b973a8b4a2b1a2a762b361a751a251a051a621a421a3706370))).map Grid.toRows)
private def box30597_12_gram70_run0 : Option (Grid 12) := box30597_12_gram70_run0Rows.map Grid.ofRows
private theorem box30597_12_gram70_run0_eq : (box30597_12_gram69_left.bind (run row30597Orientation.signs 32 0xa08780a6a675a765806363b1a6b0a7808670b1603160b0938063b1a263b1b361b2616370316073a890b7b0939043b1a263b1b761b361b261b061a370637043b973a8b4a2b1a2a762b361a751a251a051a621a421a3706370)) = box30597_12_gram70_run0 := by decide +kernel

private def box30597_12_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram70_run0.bind (run row30597Orientation.signs 12 0xa08780a6a675a765806363b1a6b0a7808670b1603160b093))).map Grid.toRows)
private def box30597_12_gram70_run32 : Option (Grid 12) := box30597_12_gram70_run32Rows.map Grid.ofRows
private theorem box30597_12_gram70_run32_eq : (box30597_12_gram70_run0.bind (run row30597Orientation.signs 12 0xa08780a6a675a765806363b1a6b0a7808670b1603160b093)) = box30597_12_gram70_run32 := by decide +kernel

private theorem box30597_12_gram70_run : box30597_12_gram69_left.bind (run row30597Orientation.signs 44 0xa08780a6a675a765806363b1a6b0a7808670b1603160b0938063b1a263b1b361b2616370316073a890b7b0939043b1a263b1b761b361b261b061a370637043b973a8b4a2b1a2a762b361a751a251a051a621a421a3706370) = box30597_12_gram70_run32 :=
  run_from_eq row30597Orientation.signs 32 12 0xa08780a6a675a765806363b1a6b0a7808670b1603160b0938063b1a263b1b361b2616370316073a890b7b0939043b1a263b1b761b361b261b061a370637043b973a8b4a2b1a2a762b361a751a251a051a621a421a3706370 box30597_12_gram70_run0_eq (box30597_12_gram70_run32_eq)

def box30597_12_gram70 : Tree 12 := .close 44 0xa08780a6a675a765806363b1a6b0a7808670b1603160b0938063b1a263b1b361b2616370316073a890b7b0939043b1a263b1b761b361b261b061a370637043b973a8b4a2b1a2a762b361a751a251a051a621a421a3706370
private theorem box30597_12_gram70_checked : box30597_12_gram70.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram69_left = true :=
  Tree.checkToFrom_close_eq box30597_12_gram70_run (by decide +kernel)

private def box30597_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram69_right.bind (run row30597Orientation.signs 32 0x70a88063a76263b1a6b08670b1603160b093806363b1b3616370b160316073a890b7b09363b1b361a3706370316073a890b763b1b761b361b061b1a2a762a751a251a051a3706370))).map Grid.toRows)
private def box30597_12_gram71_run0 : Option (Grid 12) := box30597_12_gram71_run0Rows.map Grid.ofRows
private theorem box30597_12_gram71_run0_eq : (box30597_12_gram69_right.bind (run row30597Orientation.signs 32 0x70a88063a76263b1a6b08670b1603160b093806363b1b3616370b160316073a890b7b09363b1b361a3706370316073a890b763b1b761b361b061b1a2a762a751a251a051a3706370)) = box30597_12_gram71_run0 := by decide +kernel

private def box30597_12_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram71_run0.bind (run row30597Orientation.signs 4 0x70a88063a76263b1))).map Grid.toRows)
private def box30597_12_gram71_run32 : Option (Grid 12) := box30597_12_gram71_run32Rows.map Grid.ofRows
private theorem box30597_12_gram71_run32_eq : (box30597_12_gram71_run0.bind (run row30597Orientation.signs 4 0x70a88063a76263b1)) = box30597_12_gram71_run32 := by decide +kernel

private theorem box30597_12_gram71_run : box30597_12_gram69_right.bind (run row30597Orientation.signs 36 0x70a88063a76263b1a6b08670b1603160b093806363b1b3616370b160316073a890b7b09363b1b361a3706370316073a890b763b1b761b361b061b1a2a762a751a251a051a3706370) = box30597_12_gram71_run32 :=
  run_from_eq row30597Orientation.signs 32 4 0x70a88063a76263b1a6b08670b1603160b093806363b1b3616370b160316073a890b7b09363b1b361a3706370316073a890b763b1b761b361b061b1a2a762a751a251a051a3706370 box30597_12_gram71_run0_eq (box30597_12_gram71_run32_eq)

def box30597_12_gram71 : Tree 12 := .close 36 0x70a88063a76263b1a6b08670b1603160b093806363b1b3616370b160316073a890b7b09363b1b361a3706370316073a890b763b1b761b361b061b1a2a762a751a251a051a3706370
private theorem box30597_12_gram71_checked : box30597_12_gram71.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram69_right = true :=
  Tree.checkToFrom_close_eq box30597_12_gram71_run (by decide +kernel)

def box30597_12_gram69 : Tree 12 := .split 33 0x73a8a37073a86321a370635073a8a370537073a89764a320532031204076647542755471a751327064104075a4b2b1a2a7627152615270526052a251a051a6215021 1 10 (183651140995552) box30597_12_gram70 box30597_12_gram71
private theorem box30597_12_gram69_checked : box30597_12_gram69.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram68_left = true :=
  Tree.checkToFrom_split_eq box30597_12_gram69_run box30597_12_gram69_left_eq box30597_12_gram69_right_eq box30597_12_gram70_checked box30597_12_gram71_checked

private def box30597_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram68_right.bind (run row30597Orientation.signs 32 0x73a880a7a785a37085ba73a8b861816080a7a78585bab861a370816080a7a78585ba73a8b861816080a781a5a7856351a370537085ba73a8b8618160a3205320312080a7b576b761a7513270b1a27152615270526052a251a05150213210))).map Grid.toRows)
private def box30597_12_gram72_run0 : Option (Grid 12) := box30597_12_gram72_run0Rows.map Grid.ofRows
private theorem box30597_12_gram72_run0_eq : (box30597_12_gram68_right.bind (run row30597Orientation.signs 32 0x73a880a7a785a37085ba73a8b861816080a7a78585bab861a370816080a7a78585ba73a8b861816080a781a5a7856351a370537085ba73a8b8618160a3205320312080a7b576b761a7513270b1a27152615270526052a251a05150213210)) = box30597_12_gram72_run0 := by decide +kernel

private def box30597_12_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram72_run0.bind (run row30597Orientation.signs 15 0x73a880a7a785a37085ba73a8b861816080a7a78585bab861a370816080a7))).map Grid.toRows)
private def box30597_12_gram72_run32 : Option (Grid 12) := box30597_12_gram72_run32Rows.map Grid.ofRows
private theorem box30597_12_gram72_run32_eq : (box30597_12_gram72_run0.bind (run row30597Orientation.signs 15 0x73a880a7a785a37085ba73a8b861816080a7a78585bab861a370816080a7)) = box30597_12_gram72_run32 := by decide +kernel

private theorem box30597_12_gram72_run : box30597_12_gram68_right.bind (run row30597Orientation.signs 47 0x73a880a7a785a37085ba73a8b861816080a7a78585bab861a370816080a7a78585ba73a8b861816080a781a5a7856351a370537085ba73a8b8618160a3205320312080a7b576b761a7513270b1a27152615270526052a251a05150213210) = box30597_12_gram72_run32 :=
  run_from_eq row30597Orientation.signs 32 15 0x73a880a7a785a37085ba73a8b861816080a7a78585bab861a370816080a7a78585ba73a8b861816080a781a5a7856351a370537085ba73a8b8618160a3205320312080a7b576b761a7513270b1a27152615270526052a251a05150213210 box30597_12_gram72_run0_eq (box30597_12_gram72_run32_eq)

private def box30597_12_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram72_run32 0 0 1 10 (183651140995552) false).map Grid.toRows)
private def box30597_12_gram72_left : Option (Grid 12) := box30597_12_gram72_leftRows.map Grid.ofRows
private theorem box30597_12_gram72_left_eq : splitChild? row30597Orientation.signs box30597_12_gram72_run32 0 0 1 10 (183651140995552) false = box30597_12_gram72_left := by decide +kernel

private def box30597_12_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram72_run32 0 0 1 10 (183651140995552) true).map Grid.toRows)
private def box30597_12_gram72_right : Option (Grid 12) := box30597_12_gram72_rightRows.map Grid.ofRows
private theorem box30597_12_gram72_right_eq : splitChild? row30597Orientation.signs box30597_12_gram72_run32 0 0 1 10 (183651140995552) true = box30597_12_gram72_right := by decide +kernel

private def box30597_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram72_left.bind (run row30597Orientation.signs 32 0x60b360737063b0a273b163b1b761b3616370b1603160312073a870a8a387a087a785b073806373b163b18671a370637032707360316085ba73a881a7b57681a5a78563b1b871b861b761b370a37031708160312085ba73a880a7b1a2b0a2b861a751a251a051a370637032708160))).map Grid.toRows)
private def box30597_12_gram73_run0 : Option (Grid 12) := box30597_12_gram73_run0Rows.map Grid.ofRows
private theorem box30597_12_gram73_run0_eq : (box30597_12_gram72_left.bind (run row30597Orientation.signs 32 0x60b360737063b0a273b163b1b761b3616370b1603160312073a870a8a387a087a785b073806373b163b18671a370637032707360316085ba73a881a7b57681a5a78563b1b871b861b761b370a37031708160312085ba73a880a7b1a2b0a2b861a751a251a051a370637032708160)) = box30597_12_gram73_run0 := by decide +kernel

private def box30597_12_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram73_run0.bind (run row30597Orientation.signs 23 0x60b360737063b0a273b163b1b761b3616370b1603160312073a870a8a387a087a785b073806373b163b18671a370))).map Grid.toRows)
private def box30597_12_gram73_run32 : Option (Grid 12) := box30597_12_gram73_run32Rows.map Grid.ofRows
private theorem box30597_12_gram73_run32_eq : (box30597_12_gram73_run0.bind (run row30597Orientation.signs 23 0x60b360737063b0a273b163b1b761b3616370b1603160312073a870a8a387a087a785b073806373b163b18671a370)) = box30597_12_gram73_run32 := by decide +kernel

private theorem box30597_12_gram73_run : box30597_12_gram72_left.bind (run row30597Orientation.signs 55 0x60b360737063b0a273b163b1b761b3616370b1603160312073a870a8a387a087a785b073806373b163b18671a370637032707360316085ba73a881a7b57681a5a78563b1b871b861b761b370a37031708160312085ba73a880a7b1a2b0a2b861a751a251a051a370637032708160) = box30597_12_gram73_run32 :=
  run_from_eq row30597Orientation.signs 32 23 0x60b360737063b0a273b163b1b761b3616370b1603160312073a870a8a387a087a785b073806373b163b18671a370637032707360316085ba73a881a7b57681a5a78563b1b871b861b761b370a37031708160312085ba73a880a7b1a2b0a2b861a751a251a051a370637032708160 box30597_12_gram73_run0_eq (box30597_12_gram73_run32_eq)

def box30597_12_gram73 : Tree 12 := .close 55 0x60b360737063b0a273b163b1b761b3616370b1603160312073a870a8a387a087a785b073806373b163b18671a370637032707360316085ba73a881a7b57681a5a78563b1b871b861b761b370a37031708160312085ba73a880a7b1a2b0a2b861a751a251a051a370637032708160
private theorem box30597_12_gram73_checked : box30597_12_gram73.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram72_left = true :=
  Tree.checkToFrom_close_eq box30597_12_gram73_run (by decide +kernel)

private def box30597_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram72_right.bind (run row30597Orientation.signs 32 0xa08780a6a78580637063a76263b18671a6b0b160316085ba73a881a781a5a785b073b1a263b1b861b76173b0b2a0a3706370b760b1603160312085ba73a881a781a5a785b07363b185a1b8718671b861b761b370a37063703270317073a881a781a5b1a2b0a2a751a251a051))).map Grid.toRows)
private def box30597_12_gram74_run0 : Option (Grid 12) := box30597_12_gram74_run0Rows.map Grid.ofRows
private theorem box30597_12_gram74_run0_eq : (box30597_12_gram72_right.bind (run row30597Orientation.signs 32 0xa08780a6a78580637063a76263b18671a6b0b160316085ba73a881a781a5a785b073b1a263b1b861b76173b0b2a0a3706370b760b1603160312085ba73a881a781a5a785b07363b185a1b8718671b861b761b370a37063703270317073a881a781a5b1a2b0a2a751a251a051)) = box30597_12_gram74_run0 := by decide +kernel

private def box30597_12_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram74_run0.bind (run row30597Orientation.signs 22 0xa08780a6a78580637063a76263b18671a6b0b160316085ba73a881a781a5a785b073b1a263b1b861b76173b0))).map Grid.toRows)
private def box30597_12_gram74_run32 : Option (Grid 12) := box30597_12_gram74_run32Rows.map Grid.ofRows
private theorem box30597_12_gram74_run32_eq : (box30597_12_gram74_run0.bind (run row30597Orientation.signs 22 0xa08780a6a78580637063a76263b18671a6b0b160316085ba73a881a781a5a785b073b1a263b1b861b76173b0)) = box30597_12_gram74_run32 := by decide +kernel

private theorem box30597_12_gram74_run : box30597_12_gram72_right.bind (run row30597Orientation.signs 54 0xa08780a6a78580637063a76263b18671a6b0b160316085ba73a881a781a5a785b073b1a263b1b861b76173b0b2a0a3706370b760b1603160312085ba73a881a781a5a785b07363b185a1b8718671b861b761b370a37063703270317073a881a781a5b1a2b0a2a751a251a051) = box30597_12_gram74_run32 :=
  run_from_eq row30597Orientation.signs 32 22 0xa08780a6a78580637063a76263b18671a6b0b160316085ba73a881a781a5a785b073b1a263b1b861b76173b0b2a0a3706370b760b1603160312085ba73a881a781a5a785b07363b185a1b8718671b861b761b370a37063703270317073a881a781a5b1a2b0a2a751a251a051 box30597_12_gram74_run0_eq (box30597_12_gram74_run32_eq)

def box30597_12_gram74 : Tree 12 := .close 54 0xa08780a6a78580637063a76263b18671a6b0b160316085ba73a881a781a5a785b073b1a263b1b861b76173b0b2a0a3706370b760b1603160312085ba73a881a781a5a785b07363b185a1b8718671b861b761b370a37063703270317073a881a781a5b1a2b0a2a751a251a051
private theorem box30597_12_gram74_checked : box30597_12_gram74.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram72_right = true :=
  Tree.checkToFrom_close_eq box30597_12_gram74_run (by decide +kernel)

def box30597_12_gram72 : Tree 12 := .split 47 0x73a880a7a785a37085ba73a8b861816080a7a78585bab861a370816080a7a78585ba73a8b861816080a781a5a7856351a370537085ba73a8b8618160a3205320312080a7b576b761a7513270b1a27152615270526052a251a05150213210 1 10 (183651140995552) box30597_12_gram73 box30597_12_gram74
private theorem box30597_12_gram72_checked : box30597_12_gram72.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram68_right = true :=
  Tree.checkToFrom_split_eq box30597_12_gram72_run box30597_12_gram72_left_eq box30597_12_gram72_right_eq box30597_12_gram73_checked box30597_12_gram74_checked

def box30597_12_gram68 : Tree 12 := .split 0 0x0 1 2 (126852106170244) box30597_12_gram69 box30597_12_gram72
private theorem box30597_12_gram68_checked : box30597_12_gram68.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram67_left = true :=
  Tree.checkToFrom_split_eq box30597_12_gram68_run box30597_12_gram68_left_eq box30597_12_gram68_right_eq box30597_12_gram69_checked box30597_12_gram72_checked

private theorem box30597_12_gram75_run : box30597_12_gram67_right.bind (run row30597Orientation.signs 0 0x0) = box30597_12_gram67_right :=
  run_from_zero row30597Orientation.signs 0 box30597_12_gram67_right

private def box30597_12_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram67_right 0 0 1 2 (126852106170244) false).map Grid.toRows)
private def box30597_12_gram75_left : Option (Grid 12) := box30597_12_gram75_leftRows.map Grid.ofRows
private theorem box30597_12_gram75_left_eq : splitChild? row30597Orientation.signs box30597_12_gram67_right 0 0 1 2 (126852106170244) false = box30597_12_gram75_left := by decide +kernel

private def box30597_12_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram67_right 0 0 1 2 (126852106170244) true).map Grid.toRows)
private def box30597_12_gram75_right : Option (Grid 12) := box30597_12_gram75_rightRows.map Grid.ofRows
private theorem box30597_12_gram75_right_eq : splitChild? row30597Orientation.signs box30597_12_gram67_right 0 0 1 2 (126852106170244) true = box30597_12_gram75_right := by decide +kernel

private def box30597_12_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram75_left.bind (run row30597Orientation.signs 26 0x90b7327073a89764a320312085a7647542755471b761b061a751327064104075a4b2b1a2b0a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_12_gram76_run0 : Option (Grid 12) := box30597_12_gram76_run0Rows.map Grid.ofRows
private theorem box30597_12_gram76_run0_eq : (box30597_12_gram75_left.bind (run row30597Orientation.signs 26 0x90b7327073a89764a320312085a7647542755471b761b061a751327064104075a4b2b1a2b0a27152615270526052a251a0515021)) = box30597_12_gram76_run0 := by decide +kernel

private theorem box30597_12_gram76_run : box30597_12_gram75_left.bind (run row30597Orientation.signs 26 0x90b7327073a89764a320312085a7647542755471b761b061a751327064104075a4b2b1a2b0a27152615270526052a251a0515021) = box30597_12_gram76_run0 :=
  box30597_12_gram76_run0_eq

private def box30597_12_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram76_run0 0 0 1 10 (200277413617610) false).map Grid.toRows)
private def box30597_12_gram76_left : Option (Grid 12) := box30597_12_gram76_leftRows.map Grid.ofRows
private theorem box30597_12_gram76_left_eq : splitChild? row30597Orientation.signs box30597_12_gram76_run0 0 0 1 10 (200277413617610) false = box30597_12_gram76_left := by decide +kernel

private def box30597_12_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram76_run0 0 0 1 10 (200277413617610) true).map Grid.toRows)
private def box30597_12_gram76_right : Option (Grid 12) := box30597_12_gram76_rightRows.map Grid.ofRows
private theorem box30597_12_gram76_right_eq : splitChild? row30597Orientation.signs box30597_12_gram76_run0 0 0 1 10 (200277413617610) true = box30597_12_gram76_right := by decide +kernel

private def box30597_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram76_left.bind (run row30597Orientation.signs 32 0x71545473716363b15431637053707360b1603160312043b973a8a3b65376a6754375b0737063b4a2b1a2b492a76263b1a471b361a6b0b2a063703270b7607360b16031609230a3203120921073a8a3875376a785917490b3b093b1a2b0a2a76263b1b3613261a6b0b2a06370537032707360b16031609730a32085ba73a890b3b093b1a263b1b361b2613261b8a0b87063703270b760b5607360b1603160a320321073a880a7a785b093806363b1b36163703270b1603160a320321085ba73a890b6b09363b1b861b361a3706370327081603160963073a890b780a781a5a785b09363b1b370a3706370316085ba73a896b790b7b576b09363b1b861b761b37063708160a32073a890b780a7b093b1a2b0a2a762a751a251a051a621b370a320))).map Grid.toRows)
private def box30597_12_gram77_run0 : Option (Grid 12) := box30597_12_gram77_run0Rows.map Grid.ofRows
private theorem box30597_12_gram77_run0_eq : (box30597_12_gram76_left.bind (run row30597Orientation.signs 32 0x71545473716363b15431637053707360b1603160312043b973a8a3b65376a6754375b0737063b4a2b1a2b492a76263b1a471b361a6b0b2a063703270b7607360b16031609230a3203120921073a8a3875376a785917490b3b093b1a2b0a2a76263b1b3613261a6b0b2a06370537032707360b16031609730a32085ba73a890b3b093b1a263b1b361b2613261b8a0b87063703270b760b5607360b1603160a320321073a880a7a785b093806363b1b36163703270b1603160a320321085ba73a890b6b09363b1b861b361a3706370327081603160963073a890b780a781a5a785b09363b1b370a3706370316085ba73a896b790b7b576b09363b1b861b761b37063708160a32073a890b780a7b093b1a2b0a2a762a751a251a051a621b370a320)) = box30597_12_gram77_run0 := by decide +kernel

private def box30597_12_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram77_run0.bind (run row30597Orientation.signs 32 0x71545473716363b15431637053707360b1603160312043b973a8a3b65376a6754375b0737063b4a2b1a2b492a76263b1a471b361a6b0b2a063703270b7607360b16031609230a3203120921073a8a3875376a785917490b3b093b1a2b0a2a76263b1b3613261a6b0b2a06370537032707360b16031609730a32085ba73a890b3b093b1a263b1b361b2613261b8a0b87063703270b760b5607360b1603160a320321073a880a7a785b093806363b1b36163703270b1603160a320321085ba73a890b6b09363b1b861b361a3706370327081603160963073a890b780a781a5a785))).map Grid.toRows)
private def box30597_12_gram77_run32 : Option (Grid 12) := box30597_12_gram77_run32Rows.map Grid.ofRows
private theorem box30597_12_gram77_run32_eq : (box30597_12_gram77_run0.bind (run row30597Orientation.signs 32 0x71545473716363b15431637053707360b1603160312043b973a8a3b65376a6754375b0737063b4a2b1a2b492a76263b1a471b361a6b0b2a063703270b7607360b16031609230a3203120921073a8a3875376a785917490b3b093b1a2b0a2a76263b1b3613261a6b0b2a06370537032707360b16031609730a32085ba73a890b3b093b1a263b1b361b2613261b8a0b87063703270b760b5607360b1603160a320321073a880a7a785b093806363b1b36163703270b1603160a320321085ba73a890b6b09363b1b861b361a3706370327081603160963073a890b780a781a5a785)) = box30597_12_gram77_run32 := by decide +kernel

private def box30597_12_gram77_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram77_run32.bind (run row30597Orientation.signs 32 0x71545473716363b15431637053707360b1603160312043b973a8a3b65376a6754375b0737063b4a2b1a2b492a76263b1a471b361a6b0b2a063703270b7607360b16031609230a3203120921073a8a3875376a785917490b3b093b1a2b0a2a76263b1b3613261a6b0b2a06370537032707360b16031609730a32085ba73a890b3b093b1a263b1b361b2613261b8a0b87063703270b760b5607360b1603160a320))).map Grid.toRows)
private def box30597_12_gram77_run64 : Option (Grid 12) := box30597_12_gram77_run64Rows.map Grid.ofRows
private theorem box30597_12_gram77_run64_eq : (box30597_12_gram77_run32.bind (run row30597Orientation.signs 32 0x71545473716363b15431637053707360b1603160312043b973a8a3b65376a6754375b0737063b4a2b1a2b492a76263b1a471b361a6b0b2a063703270b7607360b16031609230a3203120921073a8a3875376a785917490b3b093b1a2b0a2a76263b1b3613261a6b0b2a06370537032707360b16031609730a32085ba73a890b3b093b1a263b1b361b2613261b8a0b87063703270b760b5607360b1603160a320)) = box30597_12_gram77_run64 := by decide +kernel

private def box30597_12_gram77_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram77_run64.bind (run row30597Orientation.signs 32 0x71545473716363b15431637053707360b1603160312043b973a8a3b65376a6754375b0737063b4a2b1a2b492a76263b1a471b361a6b0b2a063703270b7607360b16031609230a3203120921073a8a3875376a785917490b3b093b1a2b0a2a762))).map Grid.toRows)
private def box30597_12_gram77_run96 : Option (Grid 12) := box30597_12_gram77_run96Rows.map Grid.ofRows
private theorem box30597_12_gram77_run96_eq : (box30597_12_gram77_run64.bind (run row30597Orientation.signs 32 0x71545473716363b15431637053707360b1603160312043b973a8a3b65376a6754375b0737063b4a2b1a2b492a76263b1a471b361a6b0b2a063703270b7607360b16031609230a3203120921073a8a3875376a785917490b3b093b1a2b0a2a762)) = box30597_12_gram77_run96 := by decide +kernel

private def box30597_12_gram77_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram77_run96.bind (run row30597Orientation.signs 16 0x71545473716363b15431637053707360b1603160312043b973a8a3b65376a675))).map Grid.toRows)
private def box30597_12_gram77_run128 : Option (Grid 12) := box30597_12_gram77_run128Rows.map Grid.ofRows
private theorem box30597_12_gram77_run128_eq : (box30597_12_gram77_run96.bind (run row30597Orientation.signs 16 0x71545473716363b15431637053707360b1603160312043b973a8a3b65376a675)) = box30597_12_gram77_run128 := by decide +kernel

private theorem box30597_12_gram77_run : box30597_12_gram76_left.bind (run row30597Orientation.signs 144 0x71545473716363b15431637053707360b1603160312043b973a8a3b65376a6754375b0737063b4a2b1a2b492a76263b1a471b361a6b0b2a063703270b7607360b16031609230a3203120921073a8a3875376a785917490b3b093b1a2b0a2a76263b1b3613261a6b0b2a06370537032707360b16031609730a32085ba73a890b3b093b1a263b1b361b2613261b8a0b87063703270b760b5607360b1603160a320321073a880a7a785b093806363b1b36163703270b1603160a320321085ba73a890b6b09363b1b861b361a3706370327081603160963073a890b780a781a5a785b09363b1b370a3706370316085ba73a896b790b7b576b09363b1b861b761b37063708160a32073a890b780a7b093b1a2b0a2a762a751a251a051a621b370a320) = box30597_12_gram77_run128 :=
  run_from_eq row30597Orientation.signs 32 112 0x71545473716363b15431637053707360b1603160312043b973a8a3b65376a6754375b0737063b4a2b1a2b492a76263b1a471b361a6b0b2a063703270b7607360b16031609230a3203120921073a8a3875376a785917490b3b093b1a2b0a2a76263b1b3613261a6b0b2a06370537032707360b16031609730a32085ba73a890b3b093b1a263b1b361b2613261b8a0b87063703270b760b5607360b1603160a320321073a880a7a785b093806363b1b36163703270b1603160a320321085ba73a890b6b09363b1b861b361a3706370327081603160963073a890b780a781a5a785b09363b1b370a3706370316085ba73a896b790b7b576b09363b1b861b761b37063708160a32073a890b780a7b093b1a2b0a2a762a751a251a051a621b370a320 box30597_12_gram77_run0_eq (run_from_eq row30597Orientation.signs 32 80 0x71545473716363b15431637053707360b1603160312043b973a8a3b65376a6754375b0737063b4a2b1a2b492a76263b1a471b361a6b0b2a063703270b7607360b16031609230a3203120921073a8a3875376a785917490b3b093b1a2b0a2a76263b1b3613261a6b0b2a06370537032707360b16031609730a32085ba73a890b3b093b1a263b1b361b2613261b8a0b87063703270b760b5607360b1603160a320321073a880a7a785b093806363b1b36163703270b1603160a320321085ba73a890b6b09363b1b861b361a3706370327081603160963073a890b780a781a5a785 box30597_12_gram77_run32_eq (run_from_eq row30597Orientation.signs 32 48 0x71545473716363b15431637053707360b1603160312043b973a8a3b65376a6754375b0737063b4a2b1a2b492a76263b1a471b361a6b0b2a063703270b7607360b16031609230a3203120921073a8a3875376a785917490b3b093b1a2b0a2a76263b1b3613261a6b0b2a06370537032707360b16031609730a32085ba73a890b3b093b1a263b1b361b2613261b8a0b87063703270b760b5607360b1603160a320 box30597_12_gram77_run64_eq (run_from_eq row30597Orientation.signs 32 16 0x71545473716363b15431637053707360b1603160312043b973a8a3b65376a6754375b0737063b4a2b1a2b492a76263b1a471b361a6b0b2a063703270b7607360b16031609230a3203120921073a8a3875376a785917490b3b093b1a2b0a2a762 box30597_12_gram77_run96_eq (box30597_12_gram77_run128_eq))))

def box30597_12_gram77 : Tree 12 := .close 144 0x71545473716363b15431637053707360b1603160312043b973a8a3b65376a6754375b0737063b4a2b1a2b492a76263b1a471b361a6b0b2a063703270b7607360b16031609230a3203120921073a8a3875376a785917490b3b093b1a2b0a2a76263b1b3613261a6b0b2a06370537032707360b16031609730a32085ba73a890b3b093b1a263b1b361b2613261b8a0b87063703270b760b5607360b1603160a320321073a880a7a785b093806363b1b36163703270b1603160a320321085ba73a890b6b09363b1b861b361a3706370327081603160963073a890b780a781a5a785b09363b1b370a3706370316085ba73a896b790b7b576b09363b1b861b761b37063708160a32073a890b780a7b093b1a2b0a2a762a751a251a051a621b370a320
private theorem box30597_12_gram77_checked : box30597_12_gram77.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram76_left = true :=
  Tree.checkToFrom_close_eq box30597_12_gram77_run (by decide +kernel)

private def box30597_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram76_right.bind (run row30597Orientation.signs 32 0x90b785a7a7857385b093b370537073a890b785a7a785b093a37085a7a78585a7a78585a7a78585a7a78590b785a7a78573a885a7a785b370a37085bab86173a881a781a5a78585bab576b861b7618160a32080a781a5b1a2b0a2a751a451a251a051))).map Grid.toRows)
private def box30597_12_gram78_run0 : Option (Grid 12) := box30597_12_gram78_run0Rows.map Grid.ofRows
private theorem box30597_12_gram78_run0_eq : (box30597_12_gram76_right.bind (run row30597Orientation.signs 32 0x90b785a7a7857385b093b370537073a890b785a7a785b093a37085a7a78585a7a78585a7a78585a7a78590b785a7a78573a885a7a785b370a37085bab86173a881a781a5a78585bab576b861b7618160a32080a781a5b1a2b0a2a751a451a251a051)) = box30597_12_gram78_run0 := by decide +kernel

private def box30597_12_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram78_run0.bind (run row30597Orientation.signs 17 0x90b785a7a7857385b093b370537073a890b785a7a785b093a37085a7a78585a7a785))).map Grid.toRows)
private def box30597_12_gram78_run32 : Option (Grid 12) := box30597_12_gram78_run32Rows.map Grid.ofRows
private theorem box30597_12_gram78_run32_eq : (box30597_12_gram78_run0.bind (run row30597Orientation.signs 17 0x90b785a7a7857385b093b370537073a890b785a7a785b093a37085a7a78585a7a785)) = box30597_12_gram78_run32 := by decide +kernel

private theorem box30597_12_gram78_run : box30597_12_gram76_right.bind (run row30597Orientation.signs 49 0x90b785a7a7857385b093b370537073a890b785a7a785b093a37085a7a78585a7a78585a7a78585a7a78590b785a7a78573a885a7a785b370a37085bab86173a881a781a5a78585bab576b861b7618160a32080a781a5b1a2b0a2a751a451a251a051) = box30597_12_gram78_run32 :=
  run_from_eq row30597Orientation.signs 32 17 0x90b785a7a7857385b093b370537073a890b785a7a785b093a37085a7a78585a7a78585a7a78585a7a78590b785a7a78573a885a7a785b370a37085bab86173a881a781a5a78585bab576b861b7618160a32080a781a5b1a2b0a2a751a451a251a051 box30597_12_gram78_run0_eq (box30597_12_gram78_run32_eq)

private def box30597_12_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram78_run32 0 0 1 2 (119691822985013) false).map Grid.toRows)
private def box30597_12_gram78_left : Option (Grid 12) := box30597_12_gram78_leftRows.map Grid.ofRows
private theorem box30597_12_gram78_left_eq : splitChild? row30597Orientation.signs box30597_12_gram78_run32 0 0 1 2 (119691822985013) false = box30597_12_gram78_left := by decide +kernel

private def box30597_12_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram78_run32 0 0 1 2 (119691822985013) true).map Grid.toRows)
private def box30597_12_gram78_right : Option (Grid 12) := box30597_12_gram78_rightRows.map Grid.ofRows
private theorem box30597_12_gram78_right_eq : splitChild? row30597Orientation.signs box30597_12_gram78_run32 0 0 1 2 (119691822985013) true = box30597_12_gram78_right := by decide +kernel

private def box30597_12_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram78_left.bind (run row30597Orientation.signs 32 0xa185817585748453537043b973a885a7a7857354b4a2a4715471b261a751b370a3705370b76043b985a7a7857385b093b4a2b1a2b0a27152615270526052a251a051a4215021b3705370))).map Grid.toRows)
private def box30597_12_gram79_run0 : Option (Grid 12) := box30597_12_gram79_run0Rows.map Grid.ofRows
private theorem box30597_12_gram79_run0_eq : (box30597_12_gram78_left.bind (run row30597Orientation.signs 32 0xa185817585748453537043b973a885a7a7857354b4a2a4715471b261a751b370a3705370b76043b985a7a7857385b093b4a2b1a2b0a27152615270526052a251a051a4215021b3705370)) = box30597_12_gram79_run0 := by decide +kernel

private def box30597_12_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram79_run0.bind (run row30597Orientation.signs 5 0xa1858175857484535370))).map Grid.toRows)
private def box30597_12_gram79_run32 : Option (Grid 12) := box30597_12_gram79_run32Rows.map Grid.ofRows
private theorem box30597_12_gram79_run32_eq : (box30597_12_gram79_run0.bind (run row30597Orientation.signs 5 0xa1858175857484535370)) = box30597_12_gram79_run32 := by decide +kernel

private theorem box30597_12_gram79_run : box30597_12_gram78_left.bind (run row30597Orientation.signs 37 0xa185817585748453537043b973a885a7a7857354b4a2a4715471b261a751b370a3705370b76043b985a7a7857385b093b4a2b1a2b0a27152615270526052a251a051a4215021b3705370) = box30597_12_gram79_run32 :=
  run_from_eq row30597Orientation.signs 32 5 0xa185817585748453537043b973a885a7a7857354b4a2a4715471b261a751b370a3705370b76043b985a7a7857385b093b4a2b1a2b0a27152615270526052a251a051a4215021b3705370 box30597_12_gram79_run0_eq (box30597_12_gram79_run32_eq)

def box30597_12_gram79 : Tree 12 := .close 37 0xa185817585748453537043b973a885a7a7857354b4a2a4715471b261a751b370a3705370b76043b985a7a7857385b093b4a2b1a2b0a27152615270526052a251a051a4215021b3705370
private theorem box30597_12_gram79_checked : box30597_12_gram79.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram78_left = true :=
  Tree.checkToFrom_close_eq box30597_12_gram79_run (by decide +kernel)

private def box30597_12_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram78_right.bind (run row30597Orientation.signs 12 0xa18781a571a5a785a1758571a75185a781a5a78581757152))).map Grid.toRows)
private def box30597_12_gram80_run0 : Option (Grid 12) := box30597_12_gram80_run0Rows.map Grid.ofRows
private theorem box30597_12_gram80_run0_eq : (box30597_12_gram78_right.bind (run row30597Orientation.signs 12 0xa18781a571a5a785a1758571a75185a781a5a78581757152)) = box30597_12_gram80_run0 := by decide +kernel

private theorem box30597_12_gram80_run : box30597_12_gram78_right.bind (run row30597Orientation.signs 12 0xa18781a571a5a785a1758571a75185a781a5a78581757152) = box30597_12_gram80_run0 :=
  box30597_12_gram80_run0_eq

def box30597_12_gram80 : Tree 12 := .close 12 0xa18781a571a5a785a1758571a75185a781a5a78581757152
private theorem box30597_12_gram80_checked : box30597_12_gram80.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram78_right = true :=
  Tree.checkToFrom_close_eq box30597_12_gram80_run (by decide +kernel)

def box30597_12_gram78 : Tree 12 := .split 49 0x90b785a7a7857385b093b370537073a890b785a7a785b093a37085a7a78585a7a78585a7a78585a7a78590b785a7a78573a885a7a785b370a37085bab86173a881a781a5a78585bab576b861b7618160a32080a781a5b1a2b0a2a751a451a251a051 1 2 (119691822985013) box30597_12_gram79 box30597_12_gram80
private theorem box30597_12_gram78_checked : box30597_12_gram78.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram76_right = true :=
  Tree.checkToFrom_split_eq box30597_12_gram78_run box30597_12_gram78_left_eq box30597_12_gram78_right_eq box30597_12_gram79_checked box30597_12_gram80_checked

def box30597_12_gram76 : Tree 12 := .split 26 0x90b7327073a89764a320312085a7647542755471b761b061a751327064104075a4b2b1a2b0a27152615270526052a251a0515021 1 10 (200277413617610) box30597_12_gram77 box30597_12_gram78
private theorem box30597_12_gram76_checked : box30597_12_gram76.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram75_left = true :=
  Tree.checkToFrom_split_eq box30597_12_gram76_run box30597_12_gram76_left_eq box30597_12_gram76_right_eq box30597_12_gram77_checked box30597_12_gram78_checked

private def box30597_12_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram75_right.bind (run row30597Orientation.signs 32 0x81a5a1758175857185a781a571a5a785817585a7a78585a7a78585bab86181a7b57681a5a78585bab861816080a7b175b571b761a751b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_12_gram81_run0 : Option (Grid 12) := box30597_12_gram81_run0Rows.map Grid.ofRows
private theorem box30597_12_gram81_run0_eq : (box30597_12_gram75_right.bind (run row30597Orientation.signs 32 0x81a5a1758175857185a781a571a5a785817585a7a78585a7a78585bab86181a7b57681a5a78585bab861816080a7b175b571b761a751b1a27152615270526052a251a0515021)) = box30597_12_gram81_run0 := by decide +kernel

private def box30597_12_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram81_run0.bind (run row30597Orientation.signs 3 0x81a5a1758175))).map Grid.toRows)
private def box30597_12_gram81_run32 : Option (Grid 12) := box30597_12_gram81_run32Rows.map Grid.ofRows
private theorem box30597_12_gram81_run32_eq : (box30597_12_gram81_run0.bind (run row30597Orientation.signs 3 0x81a5a1758175)) = box30597_12_gram81_run32 := by decide +kernel

private theorem box30597_12_gram81_run : box30597_12_gram75_right.bind (run row30597Orientation.signs 35 0x81a5a1758175857185a781a571a5a785817585a7a78585a7a78585bab86181a7b57681a5a78585bab861816080a7b175b571b761a751b1a27152615270526052a251a0515021) = box30597_12_gram81_run32 :=
  run_from_eq row30597Orientation.signs 32 3 0x81a5a1758175857185a781a571a5a785817585a7a78585a7a78585bab86181a7b57681a5a78585bab861816080a7b175b571b761a751b1a27152615270526052a251a0515021 box30597_12_gram81_run0_eq (box30597_12_gram81_run32_eq)

def box30597_12_gram81 : Tree 12 := .close 35 0x81a5a1758175857185a781a571a5a785817585a7a78585a7a78585bab86181a7b57681a5a78585bab861816080a7b175b571b761a751b1a27152615270526052a251a0515021
private theorem box30597_12_gram81_checked : box30597_12_gram81.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram75_right = true :=
  Tree.checkToFrom_close_eq box30597_12_gram81_run (by decide +kernel)

def box30597_12_gram75 : Tree 12 := .split 0 0x0 1 2 (126852106170244) box30597_12_gram76 box30597_12_gram81
private theorem box30597_12_gram75_checked : box30597_12_gram75.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram67_right = true :=
  Tree.checkToFrom_split_eq box30597_12_gram75_run box30597_12_gram75_left_eq box30597_12_gram75_right_eq box30597_12_gram76_checked box30597_12_gram81_checked

def box30597_12_gram67 : Tree 12 := .split 2 0x54717152 1 10 (191964277306581) box30597_12_gram68 box30597_12_gram75
private theorem box30597_12_gram67_checked : box30597_12_gram67.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram66_left = true :=
  Tree.checkToFrom_split_eq box30597_12_gram67_run box30597_12_gram67_left_eq box30597_12_gram67_right_eq box30597_12_gram68_checked box30597_12_gram75_checked

private def box30597_12_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram66_right.bind (run row30597Orientation.signs 7 0xb571b7616175b1a2b16271526152))).map Grid.toRows)
private def box30597_12_gram82_run0 : Option (Grid 12) := box30597_12_gram82_run0Rows.map Grid.ofRows
private theorem box30597_12_gram82_run0_eq : (box30597_12_gram66_right.bind (run row30597Orientation.signs 7 0xb571b7616175b1a2b16271526152)) = box30597_12_gram82_run0 := by decide +kernel

private theorem box30597_12_gram82_run : box30597_12_gram66_right.bind (run row30597Orientation.signs 7 0xb571b7616175b1a2b16271526152) = box30597_12_gram82_run0 :=
  box30597_12_gram82_run0_eq

private def box30597_12_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram82_run0 0 0 1 10 (191964277306581) false).map Grid.toRows)
private def box30597_12_gram82_left : Option (Grid 12) := box30597_12_gram82_leftRows.map Grid.ofRows
private theorem box30597_12_gram82_left_eq : splitChild? row30597Orientation.signs box30597_12_gram82_run0 0 0 1 10 (191964277306581) false = box30597_12_gram82_left := by decide +kernel

private def box30597_12_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram82_run0 0 0 1 10 (191964277306581) true).map Grid.toRows)
private def box30597_12_gram82_right : Option (Grid 12) := box30597_12_gram82_rightRows.map Grid.ofRows
private theorem box30597_12_gram82_right_eq : splitChild? row30597Orientation.signs box30597_12_gram82_run0 0 0 1 10 (191964277306581) true = box30597_12_gram82_right := by decide +kernel

private def box30597_12_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram82_left.bind (run row30597Orientation.signs 3 0xb175b576a751))).map Grid.toRows)
private def box30597_12_gram83_run0 : Option (Grid 12) := box30597_12_gram83_run0Rows.map Grid.ofRows
private theorem box30597_12_gram83_run0_eq : (box30597_12_gram82_left.bind (run row30597Orientation.signs 3 0xb175b576a751)) = box30597_12_gram83_run0 := by decide +kernel

private theorem box30597_12_gram83_run : box30597_12_gram82_left.bind (run row30597Orientation.signs 3 0xb175b576a751) = box30597_12_gram83_run0 :=
  box30597_12_gram83_run0_eq

private def box30597_12_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram83_run0 0 0 1 2 (155493238911167) false).map Grid.toRows)
private def box30597_12_gram83_left : Option (Grid 12) := box30597_12_gram83_leftRows.map Grid.ofRows
private theorem box30597_12_gram83_left_eq : splitChild? row30597Orientation.signs box30597_12_gram83_run0 0 0 1 2 (155493238911167) false = box30597_12_gram83_left := by decide +kernel

private def box30597_12_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram83_run0 0 0 1 2 (155493238911167) true).map Grid.toRows)
private def box30597_12_gram83_right : Option (Grid 12) := box30597_12_gram83_rightRows.map Grid.ofRows
private theorem box30597_12_gram83_right_eq : splitChild? row30597Orientation.signs box30597_12_gram83_run0 0 0 1 2 (155493238911167) true = box30597_12_gram83_right := by decide +kernel

private def box30597_12_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram83_left.bind (run row30597Orientation.signs 27 0x71a881a5857185ba81a781a5a785b871b861816085ba80a7b576b175b871b761a751816080a7b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_12_gram84_run0 : Option (Grid 12) := box30597_12_gram84_run0Rows.map Grid.ofRows
private theorem box30597_12_gram84_run0_eq : (box30597_12_gram83_left.bind (run row30597Orientation.signs 27 0x71a881a5857185ba81a781a5a785b871b861816085ba80a7b576b175b871b761a751816080a7b1a27152615270526052a251a0515021)) = box30597_12_gram84_run0 := by decide +kernel

private theorem box30597_12_gram84_run : box30597_12_gram83_left.bind (run row30597Orientation.signs 27 0x71a881a5857185ba81a781a5a785b871b861816085ba80a7b576b175b871b761a751816080a7b1a27152615270526052a251a0515021) = box30597_12_gram84_run0 :=
  box30597_12_gram84_run0_eq

def box30597_12_gram84 : Tree 12 := .close 27 0x71a881a5857185ba81a781a5a785b871b861816085ba80a7b576b175b871b761a751816080a7b1a27152615270526052a251a0515021
private theorem box30597_12_gram84_checked : box30597_12_gram84.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram83_left = true :=
  Tree.checkToFrom_close_eq box30597_12_gram84_run (by decide +kernel)

private def box30597_12_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram83_right.bind (run row30597Orientation.signs 3 0x75a8a7517152))).map Grid.toRows)
private def box30597_12_gram85_run0 : Option (Grid 12) := box30597_12_gram85_run0Rows.map Grid.ofRows
private theorem box30597_12_gram85_run0_eq : (box30597_12_gram83_right.bind (run row30597Orientation.signs 3 0x75a8a7517152)) = box30597_12_gram85_run0 := by decide +kernel

private theorem box30597_12_gram85_run : box30597_12_gram83_right.bind (run row30597Orientation.signs 3 0x75a8a7517152) = box30597_12_gram85_run0 :=
  box30597_12_gram85_run0_eq

def box30597_12_gram85 : Tree 12 := .close 3 0x75a8a7517152
private theorem box30597_12_gram85_checked : box30597_12_gram85.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram83_right = true :=
  Tree.checkToFrom_close_eq box30597_12_gram85_run (by decide +kernel)

def box30597_12_gram83 : Tree 12 := .split 3 0xb175b576a751 1 2 (155493238911167) box30597_12_gram84 box30597_12_gram85
private theorem box30597_12_gram83_checked : box30597_12_gram83.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram82_left = true :=
  Tree.checkToFrom_split_eq box30597_12_gram83_run box30597_12_gram83_left_eq box30597_12_gram83_right_eq box30597_12_gram84_checked box30597_12_gram85_checked

private def box30597_12_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram82_right.bind (run row30597Orientation.signs 19 0x71a881a5857181a781a5a785817585bab861b1a781a5b1758175b761b5a785a7b1a7b175a751))).map Grid.toRows)
private def box30597_12_gram86_run0 : Option (Grid 12) := box30597_12_gram86_run0Rows.map Grid.ofRows
private theorem box30597_12_gram86_run0_eq : (box30597_12_gram82_right.bind (run row30597Orientation.signs 19 0x71a881a5857181a781a5a785817585bab861b1a781a5b1758175b761b5a785a7b1a7b175a751)) = box30597_12_gram86_run0 := by decide +kernel

private theorem box30597_12_gram86_run : box30597_12_gram82_right.bind (run row30597Orientation.signs 19 0x71a881a5857181a781a5a785817585bab861b1a781a5b1758175b761b5a785a7b1a7b175a751) = box30597_12_gram86_run0 :=
  box30597_12_gram86_run0_eq

def box30597_12_gram86 : Tree 12 := .close 19 0x71a881a5857181a781a5a785817585bab861b1a781a5b1758175b761b5a785a7b1a7b175a751
private theorem box30597_12_gram86_checked : box30597_12_gram86.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram82_right = true :=
  Tree.checkToFrom_close_eq box30597_12_gram86_run (by decide +kernel)

def box30597_12_gram82 : Tree 12 := .split 7 0xb571b7616175b1a2b16271526152 1 10 (191964277306581) box30597_12_gram83 box30597_12_gram86
private theorem box30597_12_gram82_checked : box30597_12_gram82.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram66_right = true :=
  Tree.checkToFrom_split_eq box30597_12_gram82_run box30597_12_gram82_left_eq box30597_12_gram82_right_eq box30597_12_gram83_checked box30597_12_gram86_checked

def box30597_12_gram66 : Tree 12 := .split 0 0x0 1 2 (141172672540706) box30597_12_gram67 box30597_12_gram82
theorem box30597_12_gram66_checked : box30597_12_gram66.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram46_right = true :=
  Tree.checkToFrom_split_eq box30597_12_gram66_run box30597_12_gram66_left_eq box30597_12_gram66_right_eq box30597_12_gram67_checked box30597_12_gram82_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
