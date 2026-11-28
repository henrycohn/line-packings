module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box11.Bounds

/-! # Gram checks for row 30597 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30597_11_gram41_run : box30597_11_gram40_left.bind (run row30597Orientation.signs 0 0x0) = box30597_11_gram40_left :=
  run_from_zero row30597Orientation.signs 0 box30597_11_gram40_left

private def box30597_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram40_left 0 0 1 2 (141850756277336) false).map Grid.toRows)
private def box30597_11_gram41_left : Option (Grid 12) := box30597_11_gram41_leftRows.map Grid.ofRows
private theorem box30597_11_gram41_left_eq : splitChild? row30597Orientation.signs box30597_11_gram40_left 0 0 1 2 (141850756277336) false = box30597_11_gram41_left := by decide +kernel

private def box30597_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram40_left 0 0 1 2 (141850756277336) true).map Grid.toRows)
private def box30597_11_gram41_right : Option (Grid 12) := box30597_11_gram41_rightRows.map Grid.ofRows
private theorem box30597_11_gram41_right_eq : splitChild? row30597Orientation.signs box30597_11_gram40_left 0 0 1 2 (141850756277336) true = box30597_11_gram41_right := by decide +kernel

private def box30597_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram41_left.bind (run row30597Orientation.signs 4 0x6475645254717152))).map Grid.toRows)
private def box30597_11_gram42_run0 : Option (Grid 12) := box30597_11_gram42_run0Rows.map Grid.ofRows
private theorem box30597_11_gram42_run0_eq : (box30597_11_gram41_left.bind (run row30597Orientation.signs 4 0x6475645254717152)) = box30597_11_gram42_run0 := by decide +kernel

private theorem box30597_11_gram42_run : box30597_11_gram41_left.bind (run row30597Orientation.signs 4 0x6475645254717152) = box30597_11_gram42_run0 :=
  box30597_11_gram42_run0_eq

private def box30597_11_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram42_run0 0 0 1 10 (157166829876614) false).map Grid.toRows)
private def box30597_11_gram42_left : Option (Grid 12) := box30597_11_gram42_leftRows.map Grid.ofRows
private theorem box30597_11_gram42_left_eq : splitChild? row30597Orientation.signs box30597_11_gram42_run0 0 0 1 10 (157166829876614) false = box30597_11_gram42_left := by decide +kernel

private def box30597_11_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram42_run0 0 0 1 10 (157166829876614) true).map Grid.toRows)
private def box30597_11_gram42_right : Option (Grid 12) := box30597_11_gram42_rightRows.map Grid.ofRows
private theorem box30597_11_gram42_right_eq : splitChild? row30597Orientation.signs box30597_11_gram42_run0 0 0 1 10 (157166829876614) true = box30597_11_gram42_right := by decide +kernel

private theorem box30597_11_gram43_run : box30597_11_gram42_left.bind (run row30597Orientation.signs 0 0x0) = box30597_11_gram42_left :=
  run_from_zero row30597Orientation.signs 0 box30597_11_gram42_left

private def box30597_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram42_left 0 0 1 2 (127265493931334) false).map Grid.toRows)
private def box30597_11_gram43_left : Option (Grid 12) := box30597_11_gram43_leftRows.map Grid.ofRows
private theorem box30597_11_gram43_left_eq : splitChild? row30597Orientation.signs box30597_11_gram42_left 0 0 1 2 (127265493931334) false = box30597_11_gram43_left := by decide +kernel

private def box30597_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram42_left 0 0 1 2 (127265493931334) true).map Grid.toRows)
private def box30597_11_gram43_right : Option (Grid 12) := box30597_11_gram43_rightRows.map Grid.ofRows
private theorem box30597_11_gram43_right_eq : splitChild? row30597Orientation.signs box30597_11_gram42_left 0 0 1 2 (127265493931334) true = box30597_11_gram43_right := by decide +kernel

private def box30597_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram43_left.bind (run row30597Orientation.signs 19 0x9764a42131204076647542755471b7613270a475a765b1a27152615270526052a251a6215021))).map Grid.toRows)
private def box30597_11_gram44_run0 : Option (Grid 12) := box30597_11_gram44_run0Rows.map Grid.ofRows
private theorem box30597_11_gram44_run0_eq : (box30597_11_gram43_left.bind (run row30597Orientation.signs 19 0x9764a42131204076647542755471b7613270a475a765b1a27152615270526052a251a6215021)) = box30597_11_gram44_run0 := by decide +kernel

private theorem box30597_11_gram44_run : box30597_11_gram43_left.bind (run row30597Orientation.signs 19 0x9764a42131204076647542755471b7613270a475a765b1a27152615270526052a251a6215021) = box30597_11_gram44_run0 :=
  box30597_11_gram44_run0_eq

private def box30597_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram44_run0 0 0 1 10 (148657782519099) false).map Grid.toRows)
private def box30597_11_gram44_left : Option (Grid 12) := box30597_11_gram44_leftRows.map Grid.ofRows
private theorem box30597_11_gram44_left_eq : splitChild? row30597Orientation.signs box30597_11_gram44_run0 0 0 1 10 (148657782519099) false = box30597_11_gram44_left := by decide +kernel

private def box30597_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram44_run0 0 0 1 10 (148657782519099) true).map Grid.toRows)
private def box30597_11_gram44_right : Option (Grid 12) := box30597_11_gram44_rightRows.map Grid.ofRows
private theorem box30597_11_gram44_right_eq : splitChild? row30597Orientation.signs box30597_11_gram44_run0 0 0 1 10 (148657782519099) true = box30597_11_gram44_right := by decide +kernel

private def box30597_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram44_left.bind (run row30597Orientation.signs 18 0x40b9b061904140b991b790b7b093b4a2b1a2b761b261b0619041b32191b7b1a2a251a421))).map Grid.toRows)
private def box30597_11_gram45_run0 : Option (Grid 12) := box30597_11_gram45_run0Rows.map Grid.ofRows
private theorem box30597_11_gram45_run0_eq : (box30597_11_gram44_left.bind (run row30597Orientation.signs 18 0x40b9b061904140b991b790b7b093b4a2b1a2b761b261b0619041b32191b7b1a2a251a421)) = box30597_11_gram45_run0 := by decide +kernel

private theorem box30597_11_gram45_run : box30597_11_gram44_left.bind (run row30597Orientation.signs 18 0x40b9b061904140b991b790b7b093b4a2b1a2b761b261b0619041b32191b7b1a2a251a421) = box30597_11_gram45_run0 :=
  box30597_11_gram45_run0_eq

def box30597_11_gram45 : Tree 12 := .close 18 0x40b9b061904140b991b790b7b093b4a2b1a2b761b261b0619041b32191b7b1a2a251a421
private theorem box30597_11_gram45_checked : box30597_11_gram45.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram44_left = true :=
  Tree.checkToFrom_close_eq box30597_11_gram45_run (by decide +kernel)

private def box30597_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram44_right.bind (run row30597Orientation.signs 20 0x40b9b061904140b991b790b7b093b4a2b1a2b761b261b0619041b32191b761a5b1a2a451a251a621))).map Grid.toRows)
private def box30597_11_gram46_run0 : Option (Grid 12) := box30597_11_gram46_run0Rows.map Grid.ofRows
private theorem box30597_11_gram46_run0_eq : (box30597_11_gram44_right.bind (run row30597Orientation.signs 20 0x40b9b061904140b991b790b7b093b4a2b1a2b761b261b0619041b32191b761a5b1a2a451a251a621)) = box30597_11_gram46_run0 := by decide +kernel

private theorem box30597_11_gram46_run : box30597_11_gram44_right.bind (run row30597Orientation.signs 20 0x40b9b061904140b991b790b7b093b4a2b1a2b761b261b0619041b32191b761a5b1a2a451a251a621) = box30597_11_gram46_run0 :=
  box30597_11_gram46_run0_eq

def box30597_11_gram46 : Tree 12 := .close 20 0x40b9b061904140b991b790b7b093b4a2b1a2b761b261b0619041b32191b761a5b1a2a451a251a621
private theorem box30597_11_gram46_checked : box30597_11_gram46.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram44_right = true :=
  Tree.checkToFrom_close_eq box30597_11_gram46_run (by decide +kernel)

def box30597_11_gram44 : Tree 12 := .split 19 0x9764a42131204076647542755471b7613270a475a765b1a27152615270526052a251a6215021 1 10 (148657782519099) box30597_11_gram45 box30597_11_gram46
private theorem box30597_11_gram44_checked : box30597_11_gram44.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram43_left = true :=
  Tree.checkToFrom_split_eq box30597_11_gram44_run box30597_11_gram44_left_eq box30597_11_gram44_right_eq box30597_11_gram45_checked box30597_11_gram46_checked

private def box30597_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram43_right.bind (run row30597Orientation.signs 32 0xb761b7a0a780b170b76070a8a087a765b093806363b1a6b0b370b760b16090b7b0939043b3616370317043b973a8b361a3706370317073a86351b321a370537073a8a37073a89764b4a2a471a3703120a47564754275735454714071b761b061a75153703270732053104076b1a27152615270526052a251a051a621502131203210))).map Grid.toRows)
private def box30597_11_gram47_run0 : Option (Grid 12) := box30597_11_gram47_run0Rows.map Grid.ofRows
private theorem box30597_11_gram47_run0_eq : (box30597_11_gram43_right.bind (run row30597Orientation.signs 32 0xb761b7a0a780b170b76070a8a087a765b093806363b1a6b0b370b760b16090b7b0939043b3616370317043b973a8b361a3706370317073a86351b321a370537073a8a37073a89764b4a2a471a3703120a47564754275735454714071b761b061a75153703270732053104076b1a27152615270526052a251a051a621502131203210)) = box30597_11_gram47_run0 := by decide +kernel

private def box30597_11_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram47_run0.bind (run row30597Orientation.signs 32 0xb761b7a0a780b170b76070a8a087a765b093806363b1a6b0b370b760b16090b7b0939043b3616370317043b973a8b361a3706370317073a86351b321a370537073a8))).map Grid.toRows)
private def box30597_11_gram47_run32 : Option (Grid 12) := box30597_11_gram47_run32Rows.map Grid.ofRows
private theorem box30597_11_gram47_run32_eq : (box30597_11_gram47_run0.bind (run row30597Orientation.signs 32 0xb761b7a0a780b170b76070a8a087a765b093806363b1a6b0b370b760b16090b7b0939043b3616370317043b973a8b361a3706370317073a86351b321a370537073a8)) = box30597_11_gram47_run32 := by decide +kernel

private def box30597_11_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram47_run32.bind (run row30597Orientation.signs 1 0xb761))).map Grid.toRows)
private def box30597_11_gram47_run64 : Option (Grid 12) := box30597_11_gram47_run64Rows.map Grid.ofRows
private theorem box30597_11_gram47_run64_eq : (box30597_11_gram47_run32.bind (run row30597Orientation.signs 1 0xb761)) = box30597_11_gram47_run64 := by decide +kernel

private theorem box30597_11_gram47_run : box30597_11_gram43_right.bind (run row30597Orientation.signs 65 0xb761b7a0a780b170b76070a8a087a765b093806363b1a6b0b370b760b16090b7b0939043b3616370317043b973a8b361a3706370317073a86351b321a370537073a8a37073a89764b4a2a471a3703120a47564754275735454714071b761b061a75153703270732053104076b1a27152615270526052a251a051a621502131203210) = box30597_11_gram47_run64 :=
  run_from_eq row30597Orientation.signs 32 33 0xb761b7a0a780b170b76070a8a087a765b093806363b1a6b0b370b760b16090b7b0939043b3616370317043b973a8b361a3706370317073a86351b321a370537073a8a37073a89764b4a2a471a3703120a47564754275735454714071b761b061a75153703270732053104076b1a27152615270526052a251a051a621502131203210 box30597_11_gram47_run0_eq (run_from_eq row30597Orientation.signs 32 1 0xb761b7a0a780b170b76070a8a087a765b093806363b1a6b0b370b760b16090b7b0939043b3616370317043b973a8b361a3706370317073a86351b321a370537073a8 box30597_11_gram47_run32_eq (box30597_11_gram47_run64_eq))

def box30597_11_gram47 : Tree 12 := .close 65 0xb761b7a0a780b170b76070a8a087a765b093806363b1a6b0b370b760b16090b7b0939043b3616370317043b973a8b361a3706370317073a86351b321a370537073a8a37073a89764b4a2a471a3703120a47564754275735454714071b761b061a75153703270732053104076b1a27152615270526052a251a051a621502131203210
private theorem box30597_11_gram47_checked : box30597_11_gram47.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram43_right = true :=
  Tree.checkToFrom_close_eq box30597_11_gram47_run (by decide +kernel)

def box30597_11_gram43 : Tree 12 := .split 0 0x0 1 2 (127265493931334) box30597_11_gram44 box30597_11_gram47
private theorem box30597_11_gram43_checked : box30597_11_gram43.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram42_left = true :=
  Tree.checkToFrom_split_eq box30597_11_gram43_run box30597_11_gram43_left_eq box30597_11_gram43_right_eq box30597_11_gram44_checked box30597_11_gram47_checked

private theorem box30597_11_gram48_run : box30597_11_gram42_right.bind (run row30597Orientation.signs 0 0x0) = box30597_11_gram42_right :=
  run_from_zero row30597Orientation.signs 0 box30597_11_gram42_right

private def box30597_11_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram42_right 0 0 1 2 (127265493931334) false).map Grid.toRows)
private def box30597_11_gram48_left : Option (Grid 12) := box30597_11_gram48_leftRows.map Grid.ofRows
private theorem box30597_11_gram48_left_eq : splitChild? row30597Orientation.signs box30597_11_gram42_right 0 0 1 2 (127265493931334) false = box30597_11_gram48_left := by decide +kernel

private def box30597_11_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram42_right 0 0 1 2 (127265493931334) true).map Grid.toRows)
private def box30597_11_gram48_right : Option (Grid 12) := box30597_11_gram48_rightRows.map Grid.ofRows
private theorem box30597_11_gram48_right_eq : splitChild? row30597Orientation.signs box30597_11_gram42_right 0 0 1 2 (127265493931334) true = box30597_11_gram48_right := by decide +kernel

private def box30597_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram48_left.bind (run row30597Orientation.signs 32 0x70a8a765806363b1a6b0b1603160b093b1a263b1b261b370b760b16073a890b7b093b361a370637073a890b7b093904343b9b361a370637073a86321a370635073a8a370537073a8a37073a8a37073a89764b4a2a421a320532031204076a475647542755471b761b061a7513270b1a2a7627152615270526052a251a051a6215021))).map Grid.toRows)
private def box30597_11_gram49_run0 : Option (Grid 12) := box30597_11_gram49_run0Rows.map Grid.ofRows
private theorem box30597_11_gram49_run0_eq : (box30597_11_gram48_left.bind (run row30597Orientation.signs 32 0x70a8a765806363b1a6b0b1603160b093b1a263b1b261b370b760b16073a890b7b093b361a370637073a890b7b093904343b9b361a370637073a86321a370635073a8a370537073a8a37073a8a37073a89764b4a2a421a320532031204076a475647542755471b761b061a7513270b1a2a7627152615270526052a251a051a6215021)) = box30597_11_gram49_run0 := by decide +kernel

private def box30597_11_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram49_run0.bind (run row30597Orientation.signs 32 0x70a8a765806363b1a6b0b1603160b093b1a263b1b261b370b760b16073a890b7b093b361a370637073a890b7b093904343b9b361a370637073a86321a370635073a8))).map Grid.toRows)
private def box30597_11_gram49_run32 : Option (Grid 12) := box30597_11_gram49_run32Rows.map Grid.ofRows
private theorem box30597_11_gram49_run32_eq : (box30597_11_gram49_run0.bind (run row30597Orientation.signs 32 0x70a8a765806363b1a6b0b1603160b093b1a263b1b261b370b760b16073a890b7b093b361a370637073a890b7b093904343b9b361a370637073a86321a370635073a8)) = box30597_11_gram49_run32 := by decide +kernel

private def box30597_11_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram49_run32.bind (run row30597Orientation.signs 1 0x70a8))).map Grid.toRows)
private def box30597_11_gram49_run64 : Option (Grid 12) := box30597_11_gram49_run64Rows.map Grid.ofRows
private theorem box30597_11_gram49_run64_eq : (box30597_11_gram49_run32.bind (run row30597Orientation.signs 1 0x70a8)) = box30597_11_gram49_run64 := by decide +kernel

private theorem box30597_11_gram49_run : box30597_11_gram48_left.bind (run row30597Orientation.signs 65 0x70a8a765806363b1a6b0b1603160b093b1a263b1b261b370b760b16073a890b7b093b361a370637073a890b7b093904343b9b361a370637073a86321a370635073a8a370537073a8a37073a8a37073a89764b4a2a421a320532031204076a475647542755471b761b061a7513270b1a2a7627152615270526052a251a051a6215021) = box30597_11_gram49_run64 :=
  run_from_eq row30597Orientation.signs 32 33 0x70a8a765806363b1a6b0b1603160b093b1a263b1b261b370b760b16073a890b7b093b361a370637073a890b7b093904343b9b361a370637073a86321a370635073a8a370537073a8a37073a8a37073a89764b4a2a421a320532031204076a475647542755471b761b061a7513270b1a2a7627152615270526052a251a051a6215021 box30597_11_gram49_run0_eq (run_from_eq row30597Orientation.signs 32 1 0x70a8a765806363b1a6b0b1603160b093b1a263b1b261b370b760b16073a890b7b093b361a370637073a890b7b093904343b9b361a370637073a86321a370635073a8 box30597_11_gram49_run32_eq (box30597_11_gram49_run64_eq))

def box30597_11_gram49 : Tree 12 := .close 65 0x70a8a765806363b1a6b0b1603160b093b1a263b1b261b370b760b16073a890b7b093b361a370637073a890b7b093904343b9b361a370637073a86321a370635073a8a370537073a8a37073a8a37073a89764b4a2a421a320532031204076a475647542755471b761b061a7513270b1a2a7627152615270526052a251a051a6215021
private theorem box30597_11_gram49_checked : box30597_11_gram49.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram48_left = true :=
  Tree.checkToFrom_close_eq box30597_11_gram49_run (by decide +kernel)

private def box30597_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram48_right.bind (run row30597Orientation.signs 30 0x70a8806363b1316063b1b3616370317073a8a37073a863716351a370537073a8a32053203120a7513270b1a27152615270526052a251a05150213210))).map Grid.toRows)
private def box30597_11_gram50_run0 : Option (Grid 12) := box30597_11_gram50_run0Rows.map Grid.ofRows
private theorem box30597_11_gram50_run0_eq : (box30597_11_gram48_right.bind (run row30597Orientation.signs 30 0x70a8806363b1316063b1b3616370317073a8a37073a863716351a370537073a8a32053203120a7513270b1a27152615270526052a251a05150213210)) = box30597_11_gram50_run0 := by decide +kernel

private theorem box30597_11_gram50_run : box30597_11_gram48_right.bind (run row30597Orientation.signs 30 0x70a8806363b1316063b1b3616370317073a8a37073a863716351a370537073a8a32053203120a7513270b1a27152615270526052a251a05150213210) = box30597_11_gram50_run0 :=
  box30597_11_gram50_run0_eq

def box30597_11_gram50 : Tree 12 := .close 30 0x70a8806363b1316063b1b3616370317073a8a37073a863716351a370537073a8a32053203120a7513270b1a27152615270526052a251a05150213210
private theorem box30597_11_gram50_checked : box30597_11_gram50.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram48_right = true :=
  Tree.checkToFrom_close_eq box30597_11_gram50_run (by decide +kernel)

def box30597_11_gram48 : Tree 12 := .split 0 0x0 1 2 (127265493931334) box30597_11_gram49 box30597_11_gram50
private theorem box30597_11_gram48_checked : box30597_11_gram48.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram42_right = true :=
  Tree.checkToFrom_split_eq box30597_11_gram48_run box30597_11_gram48_left_eq box30597_11_gram48_right_eq box30597_11_gram49_checked box30597_11_gram50_checked

def box30597_11_gram42 : Tree 12 := .split 4 0x6475645254717152 1 10 (157166829876614) box30597_11_gram43 box30597_11_gram48
private theorem box30597_11_gram42_checked : box30597_11_gram42.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram41_left = true :=
  Tree.checkToFrom_split_eq box30597_11_gram42_run box30597_11_gram42_left_eq box30597_11_gram42_right_eq box30597_11_gram43_checked box30597_11_gram48_checked

private def box30597_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram41_right.bind (run row30597Orientation.signs 2 0xb1a53120))).map Grid.toRows)
private def box30597_11_gram51_run0 : Option (Grid 12) := box30597_11_gram51_run0Rows.map Grid.ofRows
private theorem box30597_11_gram51_run0_eq : (box30597_11_gram41_right.bind (run row30597Orientation.signs 2 0xb1a53120)) = box30597_11_gram51_run0 := by decide +kernel

private theorem box30597_11_gram51_run : box30597_11_gram41_right.bind (run row30597Orientation.signs 2 0xb1a53120) = box30597_11_gram51_run0 :=
  box30597_11_gram51_run0_eq

private def box30597_11_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram51_run0 0 0 1 10 (157166829876614) false).map Grid.toRows)
private def box30597_11_gram51_left : Option (Grid 12) := box30597_11_gram51_leftRows.map Grid.ofRows
private theorem box30597_11_gram51_left_eq : splitChild? row30597Orientation.signs box30597_11_gram51_run0 0 0 1 10 (157166829876614) false = box30597_11_gram51_left := by decide +kernel

private def box30597_11_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram51_run0 0 0 1 10 (157166829876614) true).map Grid.toRows)
private def box30597_11_gram51_right : Option (Grid 12) := box30597_11_gram51_rightRows.map Grid.ofRows
private theorem box30597_11_gram51_right_eq : splitChild? row30597Orientation.signs box30597_11_gram51_run0 0 0 1 10 (157166829876614) true = box30597_11_gram51_right := by decide +kernel

private theorem box30597_11_gram52_run : box30597_11_gram51_left.bind (run row30597Orientation.signs 0 0x0) = box30597_11_gram51_left :=
  run_from_zero row30597Orientation.signs 0 box30597_11_gram51_left

private def box30597_11_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram51_left 0 0 1 2 (156436018623337) false).map Grid.toRows)
private def box30597_11_gram52_left : Option (Grid 12) := box30597_11_gram52_leftRows.map Grid.ofRows
private theorem box30597_11_gram52_left_eq : splitChild? row30597Orientation.signs box30597_11_gram51_left 0 0 1 2 (156436018623337) false = box30597_11_gram52_left := by decide +kernel

private def box30597_11_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram51_left 0 0 1 2 (156436018623337) true).map Grid.toRows)
private def box30597_11_gram52_right : Option (Grid 12) := box30597_11_gram52_rightRows.map Grid.ofRows
private theorem box30597_11_gram52_right_eq : splitChild? row30597Orientation.signs box30597_11_gram51_left 0 0 1 2 (156436018623337) true = box30597_11_gram52_right := by decide +kernel

private def box30597_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram52_left.bind (run row30597Orientation.signs 32 0xb073b763b0637063b07273b163b1b3716371b731316073a863b1b371a3706370317073a86351a370537073a8a37073545471b761a75153705310b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_11_gram53_run0 : Option (Grid 12) := box30597_11_gram53_run0Rows.map Grid.ofRows
private theorem box30597_11_gram53_run0_eq : (box30597_11_gram52_left.bind (run row30597Orientation.signs 32 0xb073b763b0637063b07273b163b1b3716371b731316073a863b1b371a3706370317073a86351a370537073a8a37073545471b761a75153705310b1a27152615270526052a251a0515021)) = box30597_11_gram53_run0 := by decide +kernel

private def box30597_11_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram53_run0.bind (run row30597Orientation.signs 5 0xb073b763b0637063b072))).map Grid.toRows)
private def box30597_11_gram53_run32 : Option (Grid 12) := box30597_11_gram53_run32Rows.map Grid.ofRows
private theorem box30597_11_gram53_run32_eq : (box30597_11_gram53_run0.bind (run row30597Orientation.signs 5 0xb073b763b0637063b072)) = box30597_11_gram53_run32 := by decide +kernel

private theorem box30597_11_gram53_run : box30597_11_gram52_left.bind (run row30597Orientation.signs 37 0xb073b763b0637063b07273b163b1b3716371b731316073a863b1b371a3706370317073a86351a370537073a8a37073545471b761a75153705310b1a27152615270526052a251a0515021) = box30597_11_gram53_run32 :=
  run_from_eq row30597Orientation.signs 32 5 0xb073b763b0637063b07273b163b1b3716371b731316073a863b1b371a3706370317073a86351a370537073a8a37073545471b761a75153705310b1a27152615270526052a251a0515021 box30597_11_gram53_run0_eq (box30597_11_gram53_run32_eq)

def box30597_11_gram53 : Tree 12 := .close 37 0xb073b763b0637063b07273b163b1b3716371b731316073a863b1b371a3706370317073a86351a370537073a8a37073545471b761a75153705310b1a27152615270526052a251a0515021
private theorem box30597_11_gram53_checked : box30597_11_gram53.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram52_left = true :=
  Tree.checkToFrom_close_eq box30597_11_gram53_run (by decide +kernel)

private def box30597_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram52_right.bind (run row30597Orientation.signs 28 0xb210b083b371b8618061317073a881a7a7858175a37085a773545471b761b061a061a75153705310b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_11_gram54_run0 : Option (Grid 12) := box30597_11_gram54_run0Rows.map Grid.ofRows
private theorem box30597_11_gram54_run0_eq : (box30597_11_gram52_right.bind (run row30597Orientation.signs 28 0xb210b083b371b8618061317073a881a7a7858175a37085a773545471b761b061a061a75153705310b1a27152615270526052a251a0515021)) = box30597_11_gram54_run0 := by decide +kernel

private theorem box30597_11_gram54_run : box30597_11_gram52_right.bind (run row30597Orientation.signs 28 0xb210b083b371b8618061317073a881a7a7858175a37085a773545471b761b061a061a75153705310b1a27152615270526052a251a0515021) = box30597_11_gram54_run0 :=
  box30597_11_gram54_run0_eq

def box30597_11_gram54 : Tree 12 := .close 28 0xb210b083b371b8618061317073a881a7a7858175a37085a773545471b761b061a061a75153705310b1a27152615270526052a251a0515021
private theorem box30597_11_gram54_checked : box30597_11_gram54.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram52_right = true :=
  Tree.checkToFrom_close_eq box30597_11_gram54_run (by decide +kernel)

def box30597_11_gram52 : Tree 12 := .split 0 0x0 1 2 (156436018623337) box30597_11_gram53 box30597_11_gram54
private theorem box30597_11_gram52_checked : box30597_11_gram52.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram51_left = true :=
  Tree.checkToFrom_split_eq box30597_11_gram52_run box30597_11_gram52_left_eq box30597_11_gram52_right_eq box30597_11_gram53_checked box30597_11_gram54_checked

private def box30597_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram51_right.bind (run row30597Orientation.signs 1 0x81a5))).map Grid.toRows)
private def box30597_11_gram55_run0 : Option (Grid 12) := box30597_11_gram55_run0Rows.map Grid.ofRows
private theorem box30597_11_gram55_run0_eq : (box30597_11_gram51_right.bind (run row30597Orientation.signs 1 0x81a5)) = box30597_11_gram55_run0 := by decide +kernel

private theorem box30597_11_gram55_run : box30597_11_gram51_right.bind (run row30597Orientation.signs 1 0x81a5) = box30597_11_gram55_run0 :=
  box30597_11_gram55_run0_eq

private def box30597_11_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram55_run0 0 0 1 2 (156436018623337) false).map Grid.toRows)
private def box30597_11_gram55_left : Option (Grid 12) := box30597_11_gram55_leftRows.map Grid.ofRows
private theorem box30597_11_gram55_left_eq : splitChild? row30597Orientation.signs box30597_11_gram55_run0 0 0 1 2 (156436018623337) false = box30597_11_gram55_left := by decide +kernel

private def box30597_11_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram55_run0 0 0 1 2 (156436018623337) true).map Grid.toRows)
private def box30597_11_gram55_right : Option (Grid 12) := box30597_11_gram55_rightRows.map Grid.ofRows
private theorem box30597_11_gram55_right_eq : splitChild? row30597Orientation.signs box30597_11_gram55_run0 0 0 1 2 (156436018623337) true = box30597_11_gram55_right := by decide +kernel

private def box30597_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram55_left.bind (run row30597Orientation.signs 32 0x50b6b576b073706373b163b1b761b361b731316073a8b17363b1b371a3706370317073a8a37073a86351a370537073a8a3707354b0a25471b761a75153705310b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_11_gram56_run0 : Option (Grid 12) := box30597_11_gram56_run0Rows.map Grid.ofRows
private theorem box30597_11_gram56_run0_eq : (box30597_11_gram55_left.bind (run row30597Orientation.signs 32 0x50b6b576b073706373b163b1b761b361b731316073a8b17363b1b371a3706370317073a8a37073a86351a370537073a8a3707354b0a25471b761a75153705310b1a27152615270526052a251a0515021)) = box30597_11_gram56_run0 := by decide +kernel

private def box30597_11_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram56_run0.bind (run row30597Orientation.signs 8 0x50b6b576b073706373b163b1b761b361))).map Grid.toRows)
private def box30597_11_gram56_run32 : Option (Grid 12) := box30597_11_gram56_run32Rows.map Grid.ofRows
private theorem box30597_11_gram56_run32_eq : (box30597_11_gram56_run0.bind (run row30597Orientation.signs 8 0x50b6b576b073706373b163b1b761b361)) = box30597_11_gram56_run32 := by decide +kernel

private theorem box30597_11_gram56_run : box30597_11_gram55_left.bind (run row30597Orientation.signs 40 0x50b6b576b073706373b163b1b761b361b731316073a8b17363b1b371a3706370317073a8a37073a86351a370537073a8a3707354b0a25471b761a75153705310b1a27152615270526052a251a0515021) = box30597_11_gram56_run32 :=
  run_from_eq row30597Orientation.signs 32 8 0x50b6b576b073706373b163b1b761b361b731316073a8b17363b1b371a3706370317073a8a37073a86351a370537073a8a3707354b0a25471b761a75153705310b1a27152615270526052a251a0515021 box30597_11_gram56_run0_eq (box30597_11_gram56_run32_eq)

def box30597_11_gram56 : Tree 12 := .close 40 0x50b6b576b073706373b163b1b761b361b731316073a8b17363b1b371a3706370317073a8a37073a86351a370537073a8a3707354b0a25471b761a75153705310b1a27152615270526052a251a0515021
private theorem box30597_11_gram56_checked : box30597_11_gram56.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram55_left = true :=
  Tree.checkToFrom_close_eq box30597_11_gram56_run (by decide +kernel)

private def box30597_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram55_right.bind (run row30597Orientation.signs 15 0x71a881a58571816080a780a6a67570528061a751715261526052a0515021))).map Grid.toRows)
private def box30597_11_gram57_run0 : Option (Grid 12) := box30597_11_gram57_run0Rows.map Grid.ofRows
private theorem box30597_11_gram57_run0_eq : (box30597_11_gram55_right.bind (run row30597Orientation.signs 15 0x71a881a58571816080a780a6a67570528061a751715261526052a0515021)) = box30597_11_gram57_run0 := by decide +kernel

private theorem box30597_11_gram57_run : box30597_11_gram55_right.bind (run row30597Orientation.signs 15 0x71a881a58571816080a780a6a67570528061a751715261526052a0515021) = box30597_11_gram57_run0 :=
  box30597_11_gram57_run0_eq

def box30597_11_gram57 : Tree 12 := .close 15 0x71a881a58571816080a780a6a67570528061a751715261526052a0515021
private theorem box30597_11_gram57_checked : box30597_11_gram57.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram55_right = true :=
  Tree.checkToFrom_close_eq box30597_11_gram57_run (by decide +kernel)

def box30597_11_gram55 : Tree 12 := .split 1 0x81a5 1 2 (156436018623337) box30597_11_gram56 box30597_11_gram57
private theorem box30597_11_gram55_checked : box30597_11_gram55.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram51_right = true :=
  Tree.checkToFrom_split_eq box30597_11_gram55_run box30597_11_gram55_left_eq box30597_11_gram55_right_eq box30597_11_gram56_checked box30597_11_gram57_checked

def box30597_11_gram51 : Tree 12 := .split 2 0xb1a53120 1 10 (157166829876614) box30597_11_gram52 box30597_11_gram55
private theorem box30597_11_gram51_checked : box30597_11_gram51.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram41_right = true :=
  Tree.checkToFrom_split_eq box30597_11_gram51_run box30597_11_gram51_left_eq box30597_11_gram51_right_eq box30597_11_gram52_checked box30597_11_gram55_checked

def box30597_11_gram41 : Tree 12 := .split 0 0x0 1 2 (141850756277336) box30597_11_gram42 box30597_11_gram51
theorem box30597_11_gram41_checked : box30597_11_gram41.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram40_left = true :=
  Tree.checkToFrom_split_eq box30597_11_gram41_run box30597_11_gram41_left_eq box30597_11_gram41_right_eq box30597_11_gram42_checked box30597_11_gram51_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
