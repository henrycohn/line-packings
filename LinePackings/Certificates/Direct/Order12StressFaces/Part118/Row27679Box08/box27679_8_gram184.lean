module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box08.Bounds

/-! # Gram checks for row 27679 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_8_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram98_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
private def box27679_8_gram184_run0 : Option (Grid 12) := box27679_8_gram184_run0Rows.map Grid.ofRows
private theorem box27679_8_gram184_run0_eq : (box27679_8_gram98_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_8_gram184_run0 := by decide +kernel

private theorem box27679_8_gram184_run : box27679_8_gram98_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_8_gram184_run0 :=
  box27679_8_gram184_run0_eq

private def box27679_8_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram184_run0 0 0 1 7 (-60887503889422) false).map Grid.toRows)
private def box27679_8_gram184_left : Option (Grid 12) := box27679_8_gram184_leftRows.map Grid.ofRows
private theorem box27679_8_gram184_left_eq : splitChild? row27679Orientation.signs box27679_8_gram184_run0 0 0 1 7 (-60887503889422) false = box27679_8_gram184_left := by decide +kernel

private def box27679_8_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram184_run0 0 0 1 7 (-60887503889422) true).map Grid.toRows)
private def box27679_8_gram184_right : Option (Grid 12) := box27679_8_gram184_rightRows.map Grid.ofRows
private theorem box27679_8_gram184_right_eq : splitChild? row27679Orientation.signs box27679_8_gram184_run0 0 0 1 7 (-60887503889422) true = box27679_8_gram184_right := by decide +kernel

private theorem box27679_8_gram185_run : box27679_8_gram184_left.bind (run row27679Orientation.signs 0 0x0) = box27679_8_gram184_left :=
  run_from_zero row27679Orientation.signs 0 box27679_8_gram184_left

private def box27679_8_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram184_left 0 0 3 4 (187070581378776) false).map Grid.toRows)
private def box27679_8_gram185_left : Option (Grid 12) := box27679_8_gram185_leftRows.map Grid.ofRows
private theorem box27679_8_gram185_left_eq : splitChild? row27679Orientation.signs box27679_8_gram184_left 0 0 3 4 (187070581378776) false = box27679_8_gram185_left := by decide +kernel

private def box27679_8_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram184_left 0 0 3 4 (187070581378776) true).map Grid.toRows)
private def box27679_8_gram185_right : Option (Grid 12) := box27679_8_gram185_rightRows.map Grid.ofRows
private theorem box27679_8_gram185_right_eq : splitChild? row27679Orientation.signs box27679_8_gram184_left 0 0 3 4 (187070581378776) true = box27679_8_gram185_right := by decide +kernel

private theorem box27679_8_gram186_run : box27679_8_gram185_left.bind (run row27679Orientation.signs 0 0x0) = box27679_8_gram185_left :=
  run_from_zero row27679Orientation.signs 0 box27679_8_gram185_left

private def box27679_8_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram185_left 0 0 1 7 (-80215738635087) false).map Grid.toRows)
private def box27679_8_gram186_left : Option (Grid 12) := box27679_8_gram186_leftRows.map Grid.ofRows
private theorem box27679_8_gram186_left_eq : splitChild? row27679Orientation.signs box27679_8_gram185_left 0 0 1 7 (-80215738635087) false = box27679_8_gram186_left := by decide +kernel

private def box27679_8_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram185_left 0 0 1 7 (-80215738635087) true).map Grid.toRows)
private def box27679_8_gram186_right : Option (Grid 12) := box27679_8_gram186_rightRows.map Grid.ofRows
private theorem box27679_8_gram186_right_eq : splitChild? row27679Orientation.signs box27679_8_gram185_left 0 0 1 7 (-80215738635087) true = box27679_8_gram186_right := by decide +kernel

private def box27679_8_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram186_left.bind (run row27679Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27679_8_gram187_run0 : Option (Grid 12) := box27679_8_gram187_run0Rows.map Grid.ofRows
private theorem box27679_8_gram187_run0_eq : (box27679_8_gram186_left.bind (run row27679Orientation.signs 1 0x7341)) = box27679_8_gram187_run0 := by decide +kernel

private theorem box27679_8_gram187_run : box27679_8_gram186_left.bind (run row27679Orientation.signs 1 0x7341) = box27679_8_gram187_run0 :=
  box27679_8_gram187_run0_eq

private def box27679_8_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram187_run0 0 0 3 4 (177049468917710) false).map Grid.toRows)
private def box27679_8_gram187_left : Option (Grid 12) := box27679_8_gram187_leftRows.map Grid.ofRows
private theorem box27679_8_gram187_left_eq : splitChild? row27679Orientation.signs box27679_8_gram187_run0 0 0 3 4 (177049468917710) false = box27679_8_gram187_left := by decide +kernel

private def box27679_8_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram187_run0 0 0 3 4 (177049468917710) true).map Grid.toRows)
private def box27679_8_gram187_right : Option (Grid 12) := box27679_8_gram187_rightRows.map Grid.ofRows
private theorem box27679_8_gram187_right_eq : splitChild? row27679Orientation.signs box27679_8_gram187_run0 0 0 3 4 (177049468917710) true = box27679_8_gram187_right := by decide +kernel

private def box27679_8_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram187_left.bind (run row27679Orientation.signs 8 0x9140b193819398439143904380434031))).map Grid.toRows)
private def box27679_8_gram188_run0 : Option (Grid 12) := box27679_8_gram188_run0Rows.map Grid.ofRows
private theorem box27679_8_gram188_run0_eq : (box27679_8_gram187_left.bind (run row27679Orientation.signs 8 0x9140b193819398439143904380434031)) = box27679_8_gram188_run0 := by decide +kernel

private theorem box27679_8_gram188_run : box27679_8_gram187_left.bind (run row27679Orientation.signs 8 0x9140b193819398439143904380434031) = box27679_8_gram188_run0 :=
  box27679_8_gram188_run0_eq

private def box27679_8_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram188_run0 0 0 1 7 (-89879856007920) false).map Grid.toRows)
private def box27679_8_gram188_left : Option (Grid 12) := box27679_8_gram188_leftRows.map Grid.ofRows
private theorem box27679_8_gram188_left_eq : splitChild? row27679Orientation.signs box27679_8_gram188_run0 0 0 1 7 (-89879856007920) false = box27679_8_gram188_left := by decide +kernel

private def box27679_8_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram188_run0 0 0 1 7 (-89879856007920) true).map Grid.toRows)
private def box27679_8_gram188_right : Option (Grid 12) := box27679_8_gram188_rightRows.map Grid.ofRows
private theorem box27679_8_gram188_right_eq : splitChild? row27679Orientation.signs box27679_8_gram188_run0 0 0 1 7 (-89879856007920) true = box27679_8_gram188_right := by decide +kernel

private def box27679_8_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram188_left.bind (run row27679Orientation.signs 23 0x75bab57175bab57175bab571b781b490b190b084b490b08475637632b4903270b0847031b490b184b08484737341))).map Grid.toRows)
private def box27679_8_gram189_run0 : Option (Grid 12) := box27679_8_gram189_run0Rows.map Grid.ofRows
private theorem box27679_8_gram189_run0_eq : (box27679_8_gram188_left.bind (run row27679Orientation.signs 23 0x75bab57175bab57175bab571b781b490b190b084b490b08475637632b4903270b0847031b490b184b08484737341)) = box27679_8_gram189_run0 := by decide +kernel

private theorem box27679_8_gram189_run : box27679_8_gram188_left.bind (run row27679Orientation.signs 23 0x75bab57175bab57175bab571b781b490b190b084b490b08475637632b4903270b0847031b490b184b08484737341) = box27679_8_gram189_run0 :=
  box27679_8_gram189_run0_eq

private def box27679_8_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram189_run0 0 0 3 4 (172038912687177) false).map Grid.toRows)
private def box27679_8_gram189_left : Option (Grid 12) := box27679_8_gram189_leftRows.map Grid.ofRows
private theorem box27679_8_gram189_left_eq : splitChild? row27679Orientation.signs box27679_8_gram189_run0 0 0 3 4 (172038912687177) false = box27679_8_gram189_left := by decide +kernel

private def box27679_8_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram189_run0 0 0 3 4 (172038912687177) true).map Grid.toRows)
private def box27679_8_gram189_right : Option (Grid 12) := box27679_8_gram189_rightRows.map Grid.ofRows
private theorem box27679_8_gram189_right_eq : splitChild? row27679Orientation.signs box27679_8_gram189_run0 0 0 3 4 (172038912687177) true = box27679_8_gram189_right := by decide +kernel

private def box27679_8_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram189_left.bind (run row27679Orientation.signs 27 0x71baa17575325371b790b19075ba75965296b08452737632b57195719741b790b19092703270974075ba914390438043b57170414031))).map Grid.toRows)
private def box27679_8_gram190_run0 : Option (Grid 12) := box27679_8_gram190_run0Rows.map Grid.ofRows
private theorem box27679_8_gram190_run0_eq : (box27679_8_gram189_left.bind (run row27679Orientation.signs 27 0x71baa17575325371b790b19075ba75965296b08452737632b57195719741b790b19092703270974075ba914390438043b57170414031)) = box27679_8_gram190_run0 := by decide +kernel

private theorem box27679_8_gram190_run : box27679_8_gram189_left.bind (run row27679Orientation.signs 27 0x71baa17575325371b790b19075ba75965296b08452737632b57195719741b790b19092703270974075ba914390438043b57170414031) = box27679_8_gram190_run0 :=
  box27679_8_gram190_run0_eq

def box27679_8_gram190 : Tree 12 := .close 27 0x71baa17575325371b790b19075ba75965296b08452737632b57195719741b790b19092703270974075ba914390438043b57170414031
private theorem box27679_8_gram190_checked : box27679_8_gram190.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram189_left = true :=
  Tree.checkToFrom_close_eq box27679_8_gram190_run (by decide +kernel)

private def box27679_8_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram189_right.bind (run row27679Orientation.signs 32 0xb5a77596b7a5b584756376537632b781957185715471537197419731b490b1903270813075bab784b584b08484737563854391439043804385715471734170414031))).map Grid.toRows)
private def box27679_8_gram191_run0 : Option (Grid 12) := box27679_8_gram191_run0Rows.map Grid.ofRows
private theorem box27679_8_gram191_run0_eq : (box27679_8_gram189_right.bind (run row27679Orientation.signs 32 0xb5a77596b7a5b584756376537632b781957185715471537197419731b490b1903270813075bab784b584b08484737563854391439043804385715471734170414031)) = box27679_8_gram191_run0 := by decide +kernel

private def box27679_8_gram191_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram191_run0.bind (run row27679Orientation.signs 1 0xb5a7))).map Grid.toRows)
private def box27679_8_gram191_run32 : Option (Grid 12) := box27679_8_gram191_run32Rows.map Grid.ofRows
private theorem box27679_8_gram191_run32_eq : (box27679_8_gram191_run0.bind (run row27679Orientation.signs 1 0xb5a7)) = box27679_8_gram191_run32 := by decide +kernel

private theorem box27679_8_gram191_run : box27679_8_gram189_right.bind (run row27679Orientation.signs 33 0xb5a77596b7a5b584756376537632b781957185715471537197419731b490b1903270813075bab784b584b08484737563854391439043804385715471734170414031) = box27679_8_gram191_run32 :=
  run_from_eq row27679Orientation.signs 32 1 0xb5a77596b7a5b584756376537632b781957185715471537197419731b490b1903270813075bab784b584b08484737563854391439043804385715471734170414031 box27679_8_gram191_run0_eq (box27679_8_gram191_run32_eq)

def box27679_8_gram191 : Tree 12 := .close 33 0xb5a77596b7a5b584756376537632b781957185715471537197419731b490b1903270813075bab784b584b08484737563854391439043804385715471734170414031
private theorem box27679_8_gram191_checked : box27679_8_gram191.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram189_right = true :=
  Tree.checkToFrom_close_eq box27679_8_gram191_run (by decide +kernel)

def box27679_8_gram189 : Tree 12 := .split 23 0x75bab57175bab57175bab571b781b490b190b084b490b08475637632b4903270b0847031b490b184b08484737341 3 4 (172038912687177) box27679_8_gram190 box27679_8_gram191
private theorem box27679_8_gram189_checked : box27679_8_gram189.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram188_left = true :=
  Tree.checkToFrom_split_eq box27679_8_gram189_run box27679_8_gram189_left_eq box27679_8_gram189_right_eq box27679_8_gram190_checked box27679_8_gram191_checked

private def box27679_8_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram188_right.bind (run row27679Orientation.signs 31 0x10636072769161a5a673a371a187a165a873a673a371a165a673a173a365a6736173607376323270a365a673763270313270a397a3879741734170417031))).map Grid.toRows)
private def box27679_8_gram192_run0 : Option (Grid 12) := box27679_8_gram192_run0Rows.map Grid.ofRows
private theorem box27679_8_gram192_run0_eq : (box27679_8_gram188_right.bind (run row27679Orientation.signs 31 0x10636072769161a5a673a371a187a165a873a673a371a165a673a173a365a6736173607376323270a365a673763270313270a397a3879741734170417031)) = box27679_8_gram192_run0 := by decide +kernel

private theorem box27679_8_gram192_run : box27679_8_gram188_right.bind (run row27679Orientation.signs 31 0x10636072769161a5a673a371a187a165a873a673a371a165a673a173a365a6736173607376323270a365a673763270313270a397a3879741734170417031) = box27679_8_gram192_run0 :=
  box27679_8_gram192_run0_eq

def box27679_8_gram192 : Tree 12 := .close 31 0x10636072769161a5a673a371a187a165a873a673a371a165a673a173a365a6736173607376323270a365a673763270313270a397a3879741734170417031
private theorem box27679_8_gram192_checked : box27679_8_gram192.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram188_right = true :=
  Tree.checkToFrom_close_eq box27679_8_gram192_run (by decide +kernel)

def box27679_8_gram188 : Tree 12 := .split 8 0x9140b193819398439143904380434031 1 7 (-89879856007920) box27679_8_gram189 box27679_8_gram192
private theorem box27679_8_gram188_checked : box27679_8_gram188.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram187_left = true :=
  Tree.checkToFrom_split_eq box27679_8_gram188_run box27679_8_gram188_left_eq box27679_8_gram188_right_eq box27679_8_gram189_checked box27679_8_gram192_checked

private def box27679_8_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram187_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_8_gram193_run0 : Option (Grid 12) := box27679_8_gram193_run0Rows.map Grid.ofRows
private theorem box27679_8_gram193_run0_eq : (box27679_8_gram187_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_8_gram193_run0 := by decide +kernel

private theorem box27679_8_gram193_run : box27679_8_gram187_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_8_gram193_run0 :=
  box27679_8_gram193_run0_eq

def box27679_8_gram193 : Tree 12 := .close 1 0x7043
private theorem box27679_8_gram193_checked : box27679_8_gram193.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram187_right = true :=
  Tree.checkToFrom_close_eq box27679_8_gram193_run (by decide +kernel)

def box27679_8_gram187 : Tree 12 := .split 1 0x7341 3 4 (177049468917710) box27679_8_gram188 box27679_8_gram193
private theorem box27679_8_gram187_checked : box27679_8_gram187.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram186_left = true :=
  Tree.checkToFrom_split_eq box27679_8_gram187_run box27679_8_gram187_left_eq box27679_8_gram187_right_eq box27679_8_gram188_checked box27679_8_gram193_checked

private def box27679_8_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram186_right.bind (run row27679Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27679_8_gram194_run0 : Option (Grid 12) := box27679_8_gram194_run0Rows.map Grid.ofRows
private theorem box27679_8_gram194_run0_eq : (box27679_8_gram186_right.bind (run row27679Orientation.signs 1 0x7341)) = box27679_8_gram194_run0 := by decide +kernel

private theorem box27679_8_gram194_run : box27679_8_gram186_right.bind (run row27679Orientation.signs 1 0x7341) = box27679_8_gram194_run0 :=
  box27679_8_gram194_run0_eq

private def box27679_8_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram194_run0 0 0 3 4 (177049468917710) false).map Grid.toRows)
private def box27679_8_gram194_left : Option (Grid 12) := box27679_8_gram194_leftRows.map Grid.ofRows
private theorem box27679_8_gram194_left_eq : splitChild? row27679Orientation.signs box27679_8_gram194_run0 0 0 3 4 (177049468917710) false = box27679_8_gram194_left := by decide +kernel

private def box27679_8_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram194_run0 0 0 3 4 (177049468917710) true).map Grid.toRows)
private def box27679_8_gram194_right : Option (Grid 12) := box27679_8_gram194_rightRows.map Grid.ofRows
private theorem box27679_8_gram194_right_eq : splitChild? row27679Orientation.signs box27679_8_gram194_run0 0 0 3 4 (177049468917710) true = box27679_8_gram194_right := by decide +kernel

private def box27679_8_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram194_left.bind (run row27679Orientation.signs 18 0xa8b7b084b781b490a1b8a8b7b184b084b7818430b184b193819398439143904380434031))).map Grid.toRows)
private def box27679_8_gram195_run0 : Option (Grid 12) := box27679_8_gram195_run0Rows.map Grid.ofRows
private theorem box27679_8_gram195_run0_eq : (box27679_8_gram194_left.bind (run row27679Orientation.signs 18 0xa8b7b084b781b490a1b8a8b7b184b084b7818430b184b193819398439143904380434031)) = box27679_8_gram195_run0 := by decide +kernel

private theorem box27679_8_gram195_run : box27679_8_gram194_left.bind (run row27679Orientation.signs 18 0xa8b7b084b781b490a1b8a8b7b184b084b7818430b184b193819398439143904380434031) = box27679_8_gram195_run0 :=
  box27679_8_gram195_run0_eq

private def box27679_8_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram195_run0 0 0 1 7 (-70551621262255) false).map Grid.toRows)
private def box27679_8_gram195_left : Option (Grid 12) := box27679_8_gram195_leftRows.map Grid.ofRows
private theorem box27679_8_gram195_left_eq : splitChild? row27679Orientation.signs box27679_8_gram195_run0 0 0 1 7 (-70551621262255) false = box27679_8_gram195_left := by decide +kernel

private def box27679_8_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram195_run0 0 0 1 7 (-70551621262255) true).map Grid.toRows)
private def box27679_8_gram195_right : Option (Grid 12) := box27679_8_gram195_rightRows.map Grid.ofRows
private theorem box27679_8_gram195_right_eq : splitChild? row27679Orientation.signs box27679_8_gram195_run0 0 0 1 7 (-70551621262255) true = box27679_8_gram195_right := by decide +kernel

private def box27679_8_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram195_left.bind (run row27679Orientation.signs 26 0x719661a5a6737632a371a3413270a187a165a67361737632a471a37170313270a8b7a397a187b78197417341704197317031b190))).map Grid.toRows)
private def box27679_8_gram196_run0 : Option (Grid 12) := box27679_8_gram196_run0Rows.map Grid.ofRows
private theorem box27679_8_gram196_run0_eq : (box27679_8_gram195_left.bind (run row27679Orientation.signs 26 0x719661a5a6737632a371a3413270a187a165a67361737632a471a37170313270a8b7a397a187b78197417341704197317031b190)) = box27679_8_gram196_run0 := by decide +kernel

private theorem box27679_8_gram196_run : box27679_8_gram195_left.bind (run row27679Orientation.signs 26 0x719661a5a6737632a371a3413270a187a165a67361737632a471a37170313270a8b7a397a187b78197417341704197317031b190) = box27679_8_gram196_run0 :=
  box27679_8_gram196_run0_eq

def box27679_8_gram196 : Tree 12 := .close 26 0x719661a5a6737632a371a3413270a187a165a67361737632a471a37170313270a8b7a397a187b78197417341704197317031b190
private theorem box27679_8_gram196_checked : box27679_8_gram196.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram195_left = true :=
  Tree.checkToFrom_close_eq box27679_8_gram196_run (by decide +kernel)

private def box27679_8_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram195_right.bind (run row27679Orientation.signs 23 0x763276a1a671a6513270a18761a5a165a67361737632a37170313270a8b7a397a187b7819741734197317031b190))).map Grid.toRows)
private def box27679_8_gram197_run0 : Option (Grid 12) := box27679_8_gram197_run0Rows.map Grid.ofRows
private theorem box27679_8_gram197_run0_eq : (box27679_8_gram195_right.bind (run row27679Orientation.signs 23 0x763276a1a671a6513270a18761a5a165a67361737632a37170313270a8b7a397a187b7819741734197317031b190)) = box27679_8_gram197_run0 := by decide +kernel

private theorem box27679_8_gram197_run : box27679_8_gram195_right.bind (run row27679Orientation.signs 23 0x763276a1a671a6513270a18761a5a165a67361737632a37170313270a8b7a397a187b7819741734197317031b190) = box27679_8_gram197_run0 :=
  box27679_8_gram197_run0_eq

def box27679_8_gram197 : Tree 12 := .close 23 0x763276a1a671a6513270a18761a5a165a67361737632a37170313270a8b7a397a187b7819741734197317031b190
private theorem box27679_8_gram197_checked : box27679_8_gram197.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram195_right = true :=
  Tree.checkToFrom_close_eq box27679_8_gram197_run (by decide +kernel)

def box27679_8_gram195 : Tree 12 := .split 18 0xa8b7b084b781b490a1b8a8b7b184b084b7818430b184b193819398439143904380434031 1 7 (-70551621262255) box27679_8_gram196 box27679_8_gram197
private theorem box27679_8_gram195_checked : box27679_8_gram195.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram194_left = true :=
  Tree.checkToFrom_split_eq box27679_8_gram195_run box27679_8_gram195_left_eq box27679_8_gram195_right_eq box27679_8_gram196_checked box27679_8_gram197_checked

private def box27679_8_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram194_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_8_gram198_run0 : Option (Grid 12) := box27679_8_gram198_run0Rows.map Grid.ofRows
private theorem box27679_8_gram198_run0_eq : (box27679_8_gram194_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_8_gram198_run0 := by decide +kernel

private theorem box27679_8_gram198_run : box27679_8_gram194_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_8_gram198_run0 :=
  box27679_8_gram198_run0_eq

def box27679_8_gram198 : Tree 12 := .close 1 0x7043
private theorem box27679_8_gram198_checked : box27679_8_gram198.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram194_right = true :=
  Tree.checkToFrom_close_eq box27679_8_gram198_run (by decide +kernel)

def box27679_8_gram194 : Tree 12 := .split 1 0x7341 3 4 (177049468917710) box27679_8_gram195 box27679_8_gram198
private theorem box27679_8_gram194_checked : box27679_8_gram194.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram186_right = true :=
  Tree.checkToFrom_split_eq box27679_8_gram194_run box27679_8_gram194_left_eq box27679_8_gram194_right_eq box27679_8_gram195_checked box27679_8_gram198_checked

def box27679_8_gram186 : Tree 12 := .split 0 0x0 1 7 (-80215738635087) box27679_8_gram187 box27679_8_gram194
private theorem box27679_8_gram186_checked : box27679_8_gram186.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram185_left = true :=
  Tree.checkToFrom_split_eq box27679_8_gram186_run box27679_8_gram186_left_eq box27679_8_gram186_right_eq box27679_8_gram187_checked box27679_8_gram194_checked

private def box27679_8_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram185_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_8_gram199_run0 : Option (Grid 12) := box27679_8_gram199_run0Rows.map Grid.ofRows
private theorem box27679_8_gram199_run0_eq : (box27679_8_gram185_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_8_gram199_run0 := by decide +kernel

private theorem box27679_8_gram199_run : box27679_8_gram185_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_8_gram199_run0 :=
  box27679_8_gram199_run0_eq

def box27679_8_gram199 : Tree 12 := .close 1 0x7043
private theorem box27679_8_gram199_checked : box27679_8_gram199.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram185_right = true :=
  Tree.checkToFrom_close_eq box27679_8_gram199_run (by decide +kernel)

def box27679_8_gram185 : Tree 12 := .split 0 0x0 3 4 (187070581378776) box27679_8_gram186 box27679_8_gram199
private theorem box27679_8_gram185_checked : box27679_8_gram185.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram184_left = true :=
  Tree.checkToFrom_split_eq box27679_8_gram185_run box27679_8_gram185_left_eq box27679_8_gram185_right_eq box27679_8_gram186_checked box27679_8_gram199_checked

private def box27679_8_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram184_right.bind (run row27679Orientation.signs 17 0x2130327070323270a8b77032b7817031b184b1938193b78391839843914343717341))).map Grid.toRows)
private def box27679_8_gram200_run0 : Option (Grid 12) := box27679_8_gram200_run0Rows.map Grid.ofRows
private theorem box27679_8_gram200_run0_eq : (box27679_8_gram184_right.bind (run row27679Orientation.signs 17 0x2130327070323270a8b77032b7817031b184b1938193b78391839843914343717341)) = box27679_8_gram200_run0 := by decide +kernel

private theorem box27679_8_gram200_run : box27679_8_gram184_right.bind (run row27679Orientation.signs 17 0x2130327070323270a8b77032b7817031b184b1938193b78391839843914343717341) = box27679_8_gram200_run0 :=
  box27679_8_gram200_run0_eq

private def box27679_8_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram200_run0 0 0 1 7 (-41559269143757) false).map Grid.toRows)
private def box27679_8_gram200_left : Option (Grid 12) := box27679_8_gram200_leftRows.map Grid.ofRows
private theorem box27679_8_gram200_left_eq : splitChild? row27679Orientation.signs box27679_8_gram200_run0 0 0 1 7 (-41559269143757) false = box27679_8_gram200_left := by decide +kernel

private def box27679_8_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram200_run0 0 0 1 7 (-41559269143757) true).map Grid.toRows)
private def box27679_8_gram200_right : Option (Grid 12) := box27679_8_gram200_rightRows.map Grid.ofRows
private theorem box27679_8_gram200_right_eq : splitChild? row27679Orientation.signs box27679_8_gram200_run0 0 0 1 7 (-41559269143757) true = box27679_8_gram200_right := by decide +kernel

private def box27679_8_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram200_left.bind (run row27679Orientation.signs 27 0xa761a651a18771a561a5a165a6736173756376323210a3b8a8b7a3972173b781974121303210a187b184817321739743914343717341))).map Grid.toRows)
private def box27679_8_gram201_run0 : Option (Grid 12) := box27679_8_gram201_run0Rows.map Grid.ofRows
private theorem box27679_8_gram201_run0_eq : (box27679_8_gram200_left.bind (run row27679Orientation.signs 27 0xa761a651a18771a561a5a165a6736173756376323210a3b8a8b7a3972173b781974121303210a187b184817321739743914343717341)) = box27679_8_gram201_run0 := by decide +kernel

private theorem box27679_8_gram201_run : box27679_8_gram200_left.bind (run row27679Orientation.signs 27 0xa761a651a18771a561a5a165a6736173756376323210a3b8a8b7a3972173b781974121303210a187b184817321739743914343717341) = box27679_8_gram201_run0 :=
  box27679_8_gram201_run0_eq

def box27679_8_gram201 : Tree 12 := .close 27 0xa761a651a18771a561a5a165a6736173756376323210a3b8a8b7a3972173b781974121303210a187b184817321739743914343717341
private theorem box27679_8_gram201_checked : box27679_8_gram201.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram200_left = true :=
  Tree.checkToFrom_close_eq box27679_8_gram201_run (by decide +kernel)

private def box27679_8_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram200_right.bind (run row27679Orientation.signs 2 0x80438471))).map Grid.toRows)
private def box27679_8_gram202_run0 : Option (Grid 12) := box27679_8_gram202_run0Rows.map Grid.ofRows
private theorem box27679_8_gram202_run0_eq : (box27679_8_gram200_right.bind (run row27679Orientation.signs 2 0x80438471)) = box27679_8_gram202_run0 := by decide +kernel

private theorem box27679_8_gram202_run : box27679_8_gram200_right.bind (run row27679Orientation.signs 2 0x80438471) = box27679_8_gram202_run0 :=
  box27679_8_gram202_run0_eq

def box27679_8_gram202 : Tree 12 := .close 2 0x80438471
private theorem box27679_8_gram202_checked : box27679_8_gram202.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram200_right = true :=
  Tree.checkToFrom_close_eq box27679_8_gram202_run (by decide +kernel)

def box27679_8_gram200 : Tree 12 := .split 17 0x2130327070323270a8b77032b7817031b184b1938193b78391839843914343717341 1 7 (-41559269143757) box27679_8_gram201 box27679_8_gram202
private theorem box27679_8_gram200_checked : box27679_8_gram200.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram184_right = true :=
  Tree.checkToFrom_split_eq box27679_8_gram200_run box27679_8_gram200_left_eq box27679_8_gram200_right_eq box27679_8_gram201_checked box27679_8_gram202_checked

def box27679_8_gram184 : Tree 12 := .split 1 0xb384 1 7 (-60887503889422) box27679_8_gram185 box27679_8_gram200
theorem box27679_8_gram184_checked : box27679_8_gram184.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram98_right = true :=
  Tree.checkToFrom_split_eq box27679_8_gram184_run box27679_8_gram184_left_eq box27679_8_gram184_right_eq box27679_8_gram185_checked box27679_8_gram200_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
