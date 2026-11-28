module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram880_right.bind (run row27686Orientation.signs 6 0x87a3a3419230917343713270))).map Grid.toRows)
private def box27686_30_gram900_run0 : Option (Grid 12) := box27686_30_gram900_run0Rows.map Grid.ofRows
private theorem box27686_30_gram900_run0_eq : (box27686_30_gram880_right.bind (run row27686Orientation.signs 6 0x87a3a3419230917343713270)) = box27686_30_gram900_run0 := by decide +kernel

private theorem box27686_30_gram900_run : box27686_30_gram880_right.bind (run row27686Orientation.signs 6 0x87a3a3419230917343713270) = box27686_30_gram900_run0 :=
  box27686_30_gram900_run0_eq

private def box27686_30_gram900_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram900_run0 0 0 1 7 (-108467895340889) false).map Grid.toRows)
private def box27686_30_gram900_left : Option (Grid 12) := box27686_30_gram900_leftRows.map Grid.ofRows
private theorem box27686_30_gram900_left_eq : splitChild? row27686Orientation.signs box27686_30_gram900_run0 0 0 1 7 (-108467895340889) false = box27686_30_gram900_left := by decide +kernel

private def box27686_30_gram900_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram900_run0 0 0 1 7 (-108467895340889) true).map Grid.toRows)
private def box27686_30_gram900_right : Option (Grid 12) := box27686_30_gram900_rightRows.map Grid.ofRows
private theorem box27686_30_gram900_right_eq : splitChild? row27686Orientation.signs box27686_30_gram900_run0 0 0 1 7 (-108467895340889) true = box27686_30_gram900_right := by decide +kernel

private def box27686_30_gram901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram900_left.bind (run row27686Orientation.signs 16 0x97409073984080738471974084a787a38493a34140315073a471437197417031))).map Grid.toRows)
private def box27686_30_gram901_run0 : Option (Grid 12) := box27686_30_gram901_run0Rows.map Grid.ofRows
private theorem box27686_30_gram901_run0_eq : (box27686_30_gram900_left.bind (run row27686Orientation.signs 16 0x97409073984080738471974084a787a38493a34140315073a471437197417031)) = box27686_30_gram901_run0 := by decide +kernel

private theorem box27686_30_gram901_run : box27686_30_gram900_left.bind (run row27686Orientation.signs 16 0x97409073984080738471974084a787a38493a34140315073a471437197417031) = box27686_30_gram901_run0 :=
  box27686_30_gram901_run0_eq

private def box27686_30_gram901_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram901_run0 0 0 1 10 (152108529444469) false).map Grid.toRows)
private def box27686_30_gram901_left : Option (Grid 12) := box27686_30_gram901_leftRows.map Grid.ofRows
private theorem box27686_30_gram901_left_eq : splitChild? row27686Orientation.signs box27686_30_gram901_run0 0 0 1 10 (152108529444469) false = box27686_30_gram901_left := by decide +kernel

private def box27686_30_gram901_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram901_run0 0 0 1 10 (152108529444469) true).map Grid.toRows)
private def box27686_30_gram901_right : Option (Grid 12) := box27686_30_gram901_rightRows.map Grid.ofRows
private theorem box27686_30_gram901_right_eq : splitChild? row27686Orientation.signs box27686_30_gram901_run0 0 0 1 10 (152108529444469) true = box27686_30_gram901_right := by decide +kernel

private def box27686_30_gram902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram901_left.bind (run row27686Orientation.signs 3 0x75a1a471a051))).map Grid.toRows)
private def box27686_30_gram902_run0 : Option (Grid 12) := box27686_30_gram902_run0Rows.map Grid.ofRows
private theorem box27686_30_gram902_run0_eq : (box27686_30_gram901_left.bind (run row27686Orientation.signs 3 0x75a1a471a051)) = box27686_30_gram902_run0 := by decide +kernel

private theorem box27686_30_gram902_run : box27686_30_gram901_left.bind (run row27686Orientation.signs 3 0x75a1a471a051) = box27686_30_gram902_run0 :=
  box27686_30_gram902_run0_eq

private def box27686_30_gram902_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram902_run0 0 0 3 7 (15942756206754) false).map Grid.toRows)
private def box27686_30_gram902_left : Option (Grid 12) := box27686_30_gram902_leftRows.map Grid.ofRows
private theorem box27686_30_gram902_left_eq : splitChild? row27686Orientation.signs box27686_30_gram902_run0 0 0 3 7 (15942756206754) false = box27686_30_gram902_left := by decide +kernel

private def box27686_30_gram902_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram902_run0 0 0 3 7 (15942756206754) true).map Grid.toRows)
private def box27686_30_gram902_right : Option (Grid 12) := box27686_30_gram902_rightRows.map Grid.ofRows
private theorem box27686_30_gram902_right_eq : splitChild? row27686Orientation.signs box27686_30_gram902_run0 0 0 3 7 (15942756206754) true = box27686_30_gram902_right := by decide +kernel

private def box27686_30_gram903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram902_left.bind (run row27686Orientation.signs 32 0xa15252b6b573b273b732b3a9b265b573b781a940b3a9a9b8b7a8ba81b198b1939873a27352739173817321739073b39887a387939873a34140313270a940974087a38793a073907343717031))).map Grid.toRows)
private def box27686_30_gram903_run0 : Option (Grid 12) := box27686_30_gram903_run0Rows.map Grid.ofRows
private theorem box27686_30_gram903_run0_eq : (box27686_30_gram902_left.bind (run row27686Orientation.signs 32 0xa15252b6b573b273b732b3a9b265b573b781a940b3a9a9b8b7a8ba81b198b1939873a27352739173817321739073b39887a387939873a34140313270a940974087a38793a073907343717031)) = box27686_30_gram903_run0 := by decide +kernel

private def box27686_30_gram903_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram903_run0.bind (run row27686Orientation.signs 6 0xa15252b6b573b273b732b3a9))).map Grid.toRows)
private def box27686_30_gram903_run32 : Option (Grid 12) := box27686_30_gram903_run32Rows.map Grid.ofRows
private theorem box27686_30_gram903_run32_eq : (box27686_30_gram903_run0.bind (run row27686Orientation.signs 6 0xa15252b6b573b273b732b3a9)) = box27686_30_gram903_run32 := by decide +kernel

private theorem box27686_30_gram903_run : box27686_30_gram902_left.bind (run row27686Orientation.signs 38 0xa15252b6b573b273b732b3a9b265b573b781a940b3a9a9b8b7a8ba81b198b1939873a27352739173817321739073b39887a387939873a34140313270a940974087a38793a073907343717031) = box27686_30_gram903_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xa15252b6b573b273b732b3a9b265b573b781a940b3a9a9b8b7a8ba81b198b1939873a27352739173817321739073b39887a387939873a34140313270a940974087a38793a073907343717031 box27686_30_gram903_run0_eq (box27686_30_gram903_run32_eq)

def box27686_30_gram903 : Tree 12 := .close 38 0xa15252b6b573b273b732b3a9b265b573b781a940b3a9a9b8b7a8ba81b198b1939873a27352739173817321739073b39887a387939873a34140313270a940974087a38793a073907343717031
private theorem box27686_30_gram903_checked : box27686_30_gram903.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram902_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram903_run (by decide +kernel)

private def box27686_30_gram904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram902_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b3a952b6b265b7a3b2a3b573ba81a940b3a9b7a8b198b1938193ba83b78352739173907332a0a94097409140b3a9b3988793a9839873a273a0739073a34140313270a94097408793a0739073537143717031))).map Grid.toRows)
private def box27686_30_gram904_run0 : Option (Grid 12) := box27686_30_gram904_run0Rows.map Grid.ofRows
private theorem box27686_30_gram904_run0_eq : (box27686_30_gram902_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b3a952b6b265b7a3b2a3b573ba81a940b3a9b7a8b198b1938193ba83b78352739173907332a0a94097409140b3a9b3988793a9839873a273a0739073a34140313270a94097408793a0739073537143717031)) = box27686_30_gram904_run0 := by decide +kernel

private def box27686_30_gram904_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram904_run0.bind (run row27686Orientation.signs 14 0x52b6b265b573b273b732b3a952b6b265b7a3b2a3b573ba81a940b3a9))).map Grid.toRows)
private def box27686_30_gram904_run32 : Option (Grid 12) := box27686_30_gram904_run32Rows.map Grid.ofRows
private theorem box27686_30_gram904_run32_eq : (box27686_30_gram904_run0.bind (run row27686Orientation.signs 14 0x52b6b265b573b273b732b3a952b6b265b7a3b2a3b573ba81a940b3a9)) = box27686_30_gram904_run32 := by decide +kernel

private theorem box27686_30_gram904_run : box27686_30_gram902_right.bind (run row27686Orientation.signs 46 0x52b6b265b573b273b732b3a952b6b265b7a3b2a3b573ba81a940b3a9b7a8b198b1938193ba83b78352739173907332a0a94097409140b3a9b3988793a9839873a273a0739073a34140313270a94097408793a0739073537143717031) = box27686_30_gram904_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x52b6b265b573b273b732b3a952b6b265b7a3b2a3b573ba81a940b3a9b7a8b198b1938193ba83b78352739173907332a0a94097409140b3a9b3988793a9839873a273a0739073a34140313270a94097408793a0739073537143717031 box27686_30_gram904_run0_eq (box27686_30_gram904_run32_eq)

def box27686_30_gram904 : Tree 12 := .close 46 0x52b6b265b573b273b732b3a952b6b265b7a3b2a3b573ba81a940b3a9b7a8b198b1938193ba83b78352739173907332a0a94097409140b3a9b3988793a9839873a273a0739073a34140313270a94097408793a0739073537143717031
private theorem box27686_30_gram904_checked : box27686_30_gram904.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram902_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram904_run (by decide +kernel)

def box27686_30_gram902 : Tree 12 := .split 3 0x75a1a471a051 3 7 (15942756206754) box27686_30_gram903 box27686_30_gram904
private theorem box27686_30_gram902_checked : box27686_30_gram902.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram901_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram902_run box27686_30_gram902_left_eq box27686_30_gram902_right_eq box27686_30_gram903_checked box27686_30_gram904_checked

private def box27686_30_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram901_right.bind (run row27686Orientation.signs 7 0xb3a887a35371a34175a1a471a051))).map Grid.toRows)
private def box27686_30_gram905_run0 : Option (Grid 12) := box27686_30_gram905_run0Rows.map Grid.ofRows
private theorem box27686_30_gram905_run0_eq : (box27686_30_gram901_right.bind (run row27686Orientation.signs 7 0xb3a887a35371a34175a1a471a051)) = box27686_30_gram905_run0 := by decide +kernel

private theorem box27686_30_gram905_run : box27686_30_gram901_right.bind (run row27686Orientation.signs 7 0xb3a887a35371a34175a1a471a051) = box27686_30_gram905_run0 :=
  box27686_30_gram905_run0_eq

private def box27686_30_gram905_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram905_run0 0 0 3 7 (15942756206754) false).map Grid.toRows)
private def box27686_30_gram905_left : Option (Grid 12) := box27686_30_gram905_leftRows.map Grid.ofRows
private theorem box27686_30_gram905_left_eq : splitChild? row27686Orientation.signs box27686_30_gram905_run0 0 0 3 7 (15942756206754) false = box27686_30_gram905_left := by decide +kernel

private def box27686_30_gram905_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram905_run0 0 0 3 7 (15942756206754) true).map Grid.toRows)
private def box27686_30_gram905_right : Option (Grid 12) := box27686_30_gram905_rightRows.map Grid.ofRows
private theorem box27686_30_gram905_right_eq : splitChild? row27686Orientation.signs box27686_30_gram905_run0 0 0 3 7 (15942756206754) true = box27686_30_gram905_right := by decide +kernel

private def box27686_30_gram906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram905_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b3a9a9b8b7a8b375b26587939873b5735273ba81b78132a0a9409740b7a8b398b19875a38793b1938193ba8398739173a0739073a3414031327097409140b39887a3987343717031))).map Grid.toRows)
private def box27686_30_gram906_run0 : Option (Grid 12) := box27686_30_gram906_run0Rows.map Grid.ofRows
private theorem box27686_30_gram906_run0_eq : (box27686_30_gram905_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b3a9a9b8b7a8b375b26587939873b5735273ba81b78132a0a9409740b7a8b398b19875a38793b1938193ba8398739173a0739073a3414031327097409140b39887a3987343717031)) = box27686_30_gram906_run0 := by decide +kernel

private def box27686_30_gram906_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram906_run0.bind (run row27686Orientation.signs 8 0x52b6b573b273b732b3a9a9b8b7a8b375))).map Grid.toRows)
private def box27686_30_gram906_run32 : Option (Grid 12) := box27686_30_gram906_run32Rows.map Grid.ofRows
private theorem box27686_30_gram906_run32_eq : (box27686_30_gram906_run0.bind (run row27686Orientation.signs 8 0x52b6b573b273b732b3a9a9b8b7a8b375)) = box27686_30_gram906_run32 := by decide +kernel

private theorem box27686_30_gram906_run : box27686_30_gram905_left.bind (run row27686Orientation.signs 40 0x52b6b573b273b732b3a9a9b8b7a8b375b26587939873b5735273ba81b78132a0a9409740b7a8b398b19875a38793b1938193ba8398739173a0739073a3414031327097409140b39887a3987343717031) = box27686_30_gram906_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x52b6b573b273b732b3a9a9b8b7a8b375b26587939873b5735273ba81b78132a0a9409740b7a8b398b19875a38793b1938193ba8398739173a0739073a3414031327097409140b39887a3987343717031 box27686_30_gram906_run0_eq (box27686_30_gram906_run32_eq)

def box27686_30_gram906 : Tree 12 := .close 40 0x52b6b573b273b732b3a9a9b8b7a8b375b26587939873b5735273ba81b78132a0a9409740b7a8b398b19875a38793b1938193ba8398739173a0739073a3414031327097409140b39887a3987343717031
private theorem box27686_30_gram906_checked : box27686_30_gram906.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram905_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram906_run (by decide +kernel)

private def box27686_30_gram907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram905_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b3a9a9b8b7a8b265b5735273ba81b781a940b7a8b398b19875a38793b1938193ba83987391739740b3989873a0739073a34140313270974043717031))).map Grid.toRows)
private def box27686_30_gram907_run0 : Option (Grid 12) := box27686_30_gram907_run0Rows.map Grid.ofRows
private theorem box27686_30_gram907_run0_eq : (box27686_30_gram905_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b3a9a9b8b7a8b265b5735273ba81b781a940b7a8b398b19875a38793b1938193ba83987391739740b3989873a0739073a34140313270974043717031)) = box27686_30_gram907_run0 := by decide +kernel

private def box27686_30_gram907_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram907_run0.bind (run row27686Orientation.signs 2 0x52b6b573))).map Grid.toRows)
private def box27686_30_gram907_run32 : Option (Grid 12) := box27686_30_gram907_run32Rows.map Grid.ofRows
private theorem box27686_30_gram907_run32_eq : (box27686_30_gram907_run0.bind (run row27686Orientation.signs 2 0x52b6b573)) = box27686_30_gram907_run32 := by decide +kernel

private theorem box27686_30_gram907_run : box27686_30_gram905_right.bind (run row27686Orientation.signs 34 0x52b6b573b273b732b3a9a9b8b7a8b265b5735273ba81b781a940b7a8b398b19875a38793b1938193ba83987391739740b3989873a0739073a34140313270974043717031) = box27686_30_gram907_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x52b6b573b273b732b3a9a9b8b7a8b265b5735273ba81b781a940b7a8b398b19875a38793b1938193ba83987391739740b3989873a0739073a34140313270974043717031 box27686_30_gram907_run0_eq (box27686_30_gram907_run32_eq)

def box27686_30_gram907 : Tree 12 := .close 34 0x52b6b573b273b732b3a9a9b8b7a8b265b5735273ba81b781a940b7a8b398b19875a38793b1938193ba83987391739740b3989873a0739073a34140313270974043717031
private theorem box27686_30_gram907_checked : box27686_30_gram907.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram905_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram907_run (by decide +kernel)

def box27686_30_gram905 : Tree 12 := .split 7 0xb3a887a35371a34175a1a471a051 3 7 (15942756206754) box27686_30_gram906 box27686_30_gram907
private theorem box27686_30_gram905_checked : box27686_30_gram905.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram901_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram905_run box27686_30_gram905_left_eq box27686_30_gram905_right_eq box27686_30_gram906_checked box27686_30_gram907_checked

def box27686_30_gram901 : Tree 12 := .split 16 0x97409073984080738471974084a787a38493a34140315073a471437197417031 1 10 (152108529444469) box27686_30_gram902 box27686_30_gram905
private theorem box27686_30_gram901_checked : box27686_30_gram901.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram900_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram901_run box27686_30_gram901_left_eq box27686_30_gram901_right_eq box27686_30_gram902_checked box27686_30_gram905_checked

private def box27686_30_gram908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram900_right.bind (run row27686Orientation.signs 15 0x984084938073847184a787a3a3414031981080739143a471437197417031))).map Grid.toRows)
private def box27686_30_gram908_run0 : Option (Grid 12) := box27686_30_gram908_run0Rows.map Grid.ofRows
private theorem box27686_30_gram908_run0_eq : (box27686_30_gram900_right.bind (run row27686Orientation.signs 15 0x984084938073847184a787a3a3414031981080739143a471437197417031)) = box27686_30_gram908_run0 := by decide +kernel

private theorem box27686_30_gram908_run : box27686_30_gram900_right.bind (run row27686Orientation.signs 15 0x984084938073847184a787a3a3414031981080739143a471437197417031) = box27686_30_gram908_run0 :=
  box27686_30_gram908_run0_eq

private def box27686_30_gram908_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram908_run0 0 0 1 10 (152108529444469) false).map Grid.toRows)
private def box27686_30_gram908_left : Option (Grid 12) := box27686_30_gram908_leftRows.map Grid.ofRows
private theorem box27686_30_gram908_left_eq : splitChild? row27686Orientation.signs box27686_30_gram908_run0 0 0 1 10 (152108529444469) false = box27686_30_gram908_left := by decide +kernel

private def box27686_30_gram908_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram908_run0 0 0 1 10 (152108529444469) true).map Grid.toRows)
private def box27686_30_gram908_right : Option (Grid 12) := box27686_30_gram908_rightRows.map Grid.ofRows
private theorem box27686_30_gram908_right_eq : splitChild? row27686Orientation.signs box27686_30_gram908_run0 0 0 1 10 (152108529444469) true = box27686_30_gram908_right := by decide +kernel

private theorem box27686_30_gram909_run : box27686_30_gram908_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram908_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram908_left

private def box27686_30_gram909_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram908_left 0 0 3 7 (15942756206754) false).map Grid.toRows)
private def box27686_30_gram909_left : Option (Grid 12) := box27686_30_gram909_leftRows.map Grid.ofRows
private theorem box27686_30_gram909_left_eq : splitChild? row27686Orientation.signs box27686_30_gram908_left 0 0 3 7 (15942756206754) false = box27686_30_gram909_left := by decide +kernel

private def box27686_30_gram909_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram908_left 0 0 3 7 (15942756206754) true).map Grid.toRows)
private def box27686_30_gram909_right : Option (Grid 12) := box27686_30_gram909_rightRows.map Grid.ofRows
private theorem box27686_30_gram909_right_eq : splitChild? row27686Orientation.signs box27686_30_gram908_left 0 0 3 7 (15942756206754) true = box27686_30_gram909_right := by decide +kernel

private def box27686_30_gram910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram909_left.bind (run row27686Orientation.signs 5 0xb7838793987397407031))).map Grid.toRows)
private def box27686_30_gram910_run0 : Option (Grid 12) := box27686_30_gram910_run0Rows.map Grid.ofRows
private theorem box27686_30_gram910_run0_eq : (box27686_30_gram909_left.bind (run row27686Orientation.signs 5 0xb7838793987397407031)) = box27686_30_gram910_run0 := by decide +kernel

private theorem box27686_30_gram910_run : box27686_30_gram909_left.bind (run row27686Orientation.signs 5 0xb7838793987397407031) = box27686_30_gram910_run0 :=
  box27686_30_gram910_run0_eq

private def box27686_30_gram910_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram910_run0 0 0 1 7 (-102854215098940) false).map Grid.toRows)
private def box27686_30_gram910_left : Option (Grid 12) := box27686_30_gram910_leftRows.map Grid.ofRows
private theorem box27686_30_gram910_left_eq : splitChild? row27686Orientation.signs box27686_30_gram910_run0 0 0 1 7 (-102854215098940) false = box27686_30_gram910_left := by decide +kernel

private def box27686_30_gram910_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram910_run0 0 0 1 7 (-102854215098940) true).map Grid.toRows)
private def box27686_30_gram910_right : Option (Grid 12) := box27686_30_gram910_rightRows.map Grid.ofRows
private theorem box27686_30_gram910_right_eq : splitChild? row27686Orientation.signs box27686_30_gram910_run0 0 0 1 7 (-102854215098940) true = box27686_30_gram910_right := by decide +kernel

private def box27686_30_gram911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram910_left.bind (run row27686Orientation.signs 32 0x21b661a5b175b7a3b2a3ba32b732b261a621b3a9b398b19861a5b265b184b193b7839873b573a273a6536352a9409740b398b79484938193a983987352732173a07363725371a34140313270974087a39143904375a1a471a37143717031))).map Grid.toRows)
private def box27686_30_gram911_run0 : Option (Grid 12) := box27686_30_gram911_run0Rows.map Grid.ofRows
private theorem box27686_30_gram911_run0_eq : (box27686_30_gram910_left.bind (run row27686Orientation.signs 32 0x21b661a5b175b7a3b2a3ba32b732b261a621b3a9b398b19861a5b265b184b193b7839873b573a273a6536352a9409740b398b79484938193a983987352732173a07363725371a34140313270974087a39143904375a1a471a37143717031)) = box27686_30_gram911_run0 := by decide +kernel

private def box27686_30_gram911_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram911_run0.bind (run row27686Orientation.signs 15 0x21b661a5b175b7a3b2a3ba32b732b261a621b3a9b398b19861a5b265b184))).map Grid.toRows)
private def box27686_30_gram911_run32 : Option (Grid 12) := box27686_30_gram911_run32Rows.map Grid.ofRows
private theorem box27686_30_gram911_run32_eq : (box27686_30_gram911_run0.bind (run row27686Orientation.signs 15 0x21b661a5b175b7a3b2a3ba32b732b261a621b3a9b398b19861a5b265b184)) = box27686_30_gram911_run32 := by decide +kernel

private theorem box27686_30_gram911_run : box27686_30_gram910_left.bind (run row27686Orientation.signs 47 0x21b661a5b175b7a3b2a3ba32b732b261a621b3a9b398b19861a5b265b184b193b7839873b573a273a6536352a9409740b398b79484938193a983987352732173a07363725371a34140313270974087a39143904375a1a471a37143717031) = box27686_30_gram911_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x21b661a5b175b7a3b2a3ba32b732b261a621b3a9b398b19861a5b265b184b193b7839873b573a273a6536352a9409740b398b79484938193a983987352732173a07363725371a34140313270974087a39143904375a1a471a37143717031 box27686_30_gram911_run0_eq (box27686_30_gram911_run32_eq)

def box27686_30_gram911 : Tree 12 := .close 47 0x21b661a5b175b7a3b2a3ba32b732b261a621b3a9b398b19861a5b265b184b193b7839873b573a273a6536352a9409740b398b79484938193a983987352732173a07363725371a34140313270974087a39143904375a1a471a37143717031
private theorem box27686_30_gram911_checked : box27686_30_gram911.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram910_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram911_run (by decide +kernel)

private def box27686_30_gram912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram910_right.bind (run row27686Orientation.signs 32 0x76323261763163b996b861a5b375b7a39673b573b3a2ba32b7329671b261a6218621b398b19861a5b265b794b1848493b1938193b7839873b573827391732173a6537692635297409140b398b79487a392a390a39873a2735273a07363725371a341403192a032a03270a940974087a3a073907375a1a471a371637143717031))).map Grid.toRows)
private def box27686_30_gram912_run0 : Option (Grid 12) := box27686_30_gram912_run0Rows.map Grid.ofRows
private theorem box27686_30_gram912_run0_eq : (box27686_30_gram910_right.bind (run row27686Orientation.signs 32 0x76323261763163b996b861a5b375b7a39673b573b3a2ba32b7329671b261a6218621b398b19861a5b265b794b1848493b1938193b7839873b573827391732173a6537692635297409140b398b79487a392a390a39873a2735273a07363725371a341403192a032a03270a940974087a3a073907375a1a471a371637143717031)) = box27686_30_gram912_run0 := by decide +kernel

private def box27686_30_gram912_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram912_run0.bind (run row27686Orientation.signs 32 0x76323261763163b996b861a5b375b7a39673b573b3a2ba32b7329671b261a6218621b398b19861a5b265b794b1848493b1938193b7839873b573827391732173))).map Grid.toRows)
private def box27686_30_gram912_run32 : Option (Grid 12) := box27686_30_gram912_run32Rows.map Grid.ofRows
private theorem box27686_30_gram912_run32_eq : (box27686_30_gram912_run0.bind (run row27686Orientation.signs 32 0x76323261763163b996b861a5b375b7a39673b573b3a2ba32b7329671b261a6218621b398b19861a5b265b794b1848493b1938193b7839873b573827391732173)) = box27686_30_gram912_run32 := by decide +kernel

private theorem box27686_30_gram912_run : box27686_30_gram910_right.bind (run row27686Orientation.signs 64 0x76323261763163b996b861a5b375b7a39673b573b3a2ba32b7329671b261a6218621b398b19861a5b265b794b1848493b1938193b7839873b573827391732173a6537692635297409140b398b79487a392a390a39873a2735273a07363725371a341403192a032a03270a940974087a3a073907375a1a471a371637143717031) = box27686_30_gram912_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x76323261763163b996b861a5b375b7a39673b573b3a2ba32b7329671b261a6218621b398b19861a5b265b794b1848493b1938193b7839873b573827391732173a6537692635297409140b398b79487a392a390a39873a2735273a07363725371a341403192a032a03270a940974087a3a073907375a1a471a371637143717031 box27686_30_gram912_run0_eq (box27686_30_gram912_run32_eq)

def box27686_30_gram912 : Tree 12 := .close 64 0x76323261763163b996b861a5b375b7a39673b573b3a2ba32b7329671b261a6218621b398b19861a5b265b794b1848493b1938193b7839873b573827391732173a6537692635297409140b398b79487a392a390a39873a2735273a07363725371a341403192a032a03270a940974087a3a073907375a1a471a371637143717031
private theorem box27686_30_gram912_checked : box27686_30_gram912.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram910_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram912_run (by decide +kernel)

def box27686_30_gram910 : Tree 12 := .split 5 0xb7838793987397407031 1 7 (-102854215098940) box27686_30_gram911 box27686_30_gram912
private theorem box27686_30_gram910_checked : box27686_30_gram910.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram909_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram910_run box27686_30_gram910_left_eq box27686_30_gram910_right_eq box27686_30_gram911_checked box27686_30_gram912_checked

private def box27686_30_gram913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram909_right.bind (run row27686Orientation.signs 11 0xb7839740b3988793987390739740a341403143717031))).map Grid.toRows)
private def box27686_30_gram913_run0 : Option (Grid 12) := box27686_30_gram913_run0Rows.map Grid.ofRows
private theorem box27686_30_gram913_run0_eq : (box27686_30_gram909_right.bind (run row27686Orientation.signs 11 0xb7839740b3988793987390739740a341403143717031)) = box27686_30_gram913_run0 := by decide +kernel

private theorem box27686_30_gram913_run : box27686_30_gram909_right.bind (run row27686Orientation.signs 11 0xb7839740b3988793987390739740a341403143717031) = box27686_30_gram913_run0 :=
  box27686_30_gram913_run0_eq

private def box27686_30_gram913_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram913_run0 0 0 1 7 (-102854215098940) false).map Grid.toRows)
private def box27686_30_gram913_left : Option (Grid 12) := box27686_30_gram913_leftRows.map Grid.ofRows
private theorem box27686_30_gram913_left_eq : splitChild? row27686Orientation.signs box27686_30_gram913_run0 0 0 1 7 (-102854215098940) false = box27686_30_gram913_left := by decide +kernel

private def box27686_30_gram913_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram913_run0 0 0 1 7 (-102854215098940) true).map Grid.toRows)
private def box27686_30_gram913_right : Option (Grid 12) := box27686_30_gram913_rightRows.map Grid.ofRows
private theorem box27686_30_gram913_right_eq : splitChild? row27686Orientation.signs box27686_30_gram913_run0 0 0 1 7 (-102854215098940) true = box27686_30_gram913_right := by decide +kernel

private def box27686_30_gram914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram913_left.bind (run row27686Orientation.signs 27 0x705252b6b2a3ba83b5735031b3a9b398b79497a3a9839873a27352735371a3413270a9409740a0739073507375a1a471a37143717031))).map Grid.toRows)
private def box27686_30_gram914_run0 : Option (Grid 12) := box27686_30_gram914_run0Rows.map Grid.ofRows
private theorem box27686_30_gram914_run0_eq : (box27686_30_gram913_left.bind (run row27686Orientation.signs 27 0x705252b6b2a3ba83b5735031b3a9b398b79497a3a9839873a27352735371a3413270a9409740a0739073507375a1a471a37143717031)) = box27686_30_gram914_run0 := by decide +kernel

private theorem box27686_30_gram914_run : box27686_30_gram913_left.bind (run row27686Orientation.signs 27 0x705252b6b2a3ba83b5735031b3a9b398b79497a3a9839873a27352735371a3413270a9409740a0739073507375a1a471a37143717031) = box27686_30_gram914_run0 :=
  box27686_30_gram914_run0_eq

def box27686_30_gram914 : Tree 12 := .close 27 0x705252b6b2a3ba83b5735031b3a9b398b79497a3a9839873a27352735371a3413270a9409740a0739073507375a1a471a37143717031
private theorem box27686_30_gram914_checked : box27686_30_gram914.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram913_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram914_run (by decide +kernel)

private def box27686_30_gram915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram913_right.bind (run row27686Orientation.signs 32 0x63b8b3a8ba9898b696a5b375b7a3ba93b573b3a2b732ba81b7819571b261a6218621a94086b9b398b19895b661a5b265b193819398739673b573827391732173a65376929672635297409140b398b794b18487a392a390a3a9839873a273527363725371a341403192a032a03270a940974087a38493a073765375a1a471a371637143717031))).map Grid.toRows)
private def box27686_30_gram915_run0 : Option (Grid 12) := box27686_30_gram915_run0Rows.map Grid.ofRows
private theorem box27686_30_gram915_run0_eq : (box27686_30_gram913_right.bind (run row27686Orientation.signs 32 0x63b8b3a8ba9898b696a5b375b7a3ba93b573b3a2b732ba81b7819571b261a6218621a94086b9b398b19895b661a5b265b193819398739673b573827391732173a65376929672635297409140b398b794b18487a392a390a3a9839873a273527363725371a341403192a032a03270a940974087a38493a073765375a1a471a371637143717031)) = box27686_30_gram915_run0 := by decide +kernel

private def box27686_30_gram915_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram915_run0.bind (run row27686Orientation.signs 32 0x63b8b3a8ba9898b696a5b375b7a3ba93b573b3a2b732ba81b7819571b261a6218621a94086b9b398b19895b661a5b265b193819398739673b573827391732173a65376929672))).map Grid.toRows)
private def box27686_30_gram915_run32 : Option (Grid 12) := box27686_30_gram915_run32Rows.map Grid.ofRows
private theorem box27686_30_gram915_run32_eq : (box27686_30_gram915_run0.bind (run row27686Orientation.signs 32 0x63b8b3a8ba9898b696a5b375b7a3ba93b573b3a2b732ba81b7819571b261a6218621a94086b9b398b19895b661a5b265b193819398739673b573827391732173a65376929672)) = box27686_30_gram915_run32 := by decide +kernel

private def box27686_30_gram915_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram915_run32.bind (run row27686Orientation.signs 3 0x63b8b3a8ba98))).map Grid.toRows)
private def box27686_30_gram915_run64 : Option (Grid 12) := box27686_30_gram915_run64Rows.map Grid.ofRows
private theorem box27686_30_gram915_run64_eq : (box27686_30_gram915_run32.bind (run row27686Orientation.signs 3 0x63b8b3a8ba98)) = box27686_30_gram915_run64 := by decide +kernel

private theorem box27686_30_gram915_run : box27686_30_gram913_right.bind (run row27686Orientation.signs 67 0x63b8b3a8ba9898b696a5b375b7a3ba93b573b3a2b732ba81b7819571b261a6218621a94086b9b398b19895b661a5b265b193819398739673b573827391732173a65376929672635297409140b398b794b18487a392a390a3a9839873a273527363725371a341403192a032a03270a940974087a38493a073765375a1a471a371637143717031) = box27686_30_gram915_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x63b8b3a8ba9898b696a5b375b7a3ba93b573b3a2b732ba81b7819571b261a6218621a94086b9b398b19895b661a5b265b193819398739673b573827391732173a65376929672635297409140b398b794b18487a392a390a3a9839873a273527363725371a341403192a032a03270a940974087a38493a073765375a1a471a371637143717031 box27686_30_gram915_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x63b8b3a8ba9898b696a5b375b7a3ba93b573b3a2b732ba81b7819571b261a6218621a94086b9b398b19895b661a5b265b193819398739673b573827391732173a65376929672 box27686_30_gram915_run32_eq (box27686_30_gram915_run64_eq))

def box27686_30_gram915 : Tree 12 := .close 67 0x63b8b3a8ba9898b696a5b375b7a3ba93b573b3a2b732ba81b7819571b261a6218621a94086b9b398b19895b661a5b265b193819398739673b573827391732173a65376929672635297409140b398b794b18487a392a390a3a9839873a273527363725371a341403192a032a03270a940974087a38493a073765375a1a471a371637143717031
private theorem box27686_30_gram915_checked : box27686_30_gram915.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram913_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram915_run (by decide +kernel)

def box27686_30_gram913 : Tree 12 := .split 11 0xb7839740b3988793987390739740a341403143717031 1 7 (-102854215098940) box27686_30_gram914 box27686_30_gram915
private theorem box27686_30_gram913_checked : box27686_30_gram913.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram909_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram913_run box27686_30_gram913_left_eq box27686_30_gram913_right_eq box27686_30_gram914_checked box27686_30_gram915_checked

def box27686_30_gram909 : Tree 12 := .split 0 0x0 3 7 (15942756206754) box27686_30_gram910 box27686_30_gram913
private theorem box27686_30_gram909_checked : box27686_30_gram909.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram908_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram909_run box27686_30_gram909_left_eq box27686_30_gram909_right_eq box27686_30_gram910_checked box27686_30_gram913_checked

private def box27686_30_gram916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram908_right.bind (run row27686Orientation.signs 7 0xa341a940a07375a182a1a471a341))).map Grid.toRows)
private def box27686_30_gram916_run0 : Option (Grid 12) := box27686_30_gram916_run0Rows.map Grid.ofRows
private theorem box27686_30_gram916_run0_eq : (box27686_30_gram908_right.bind (run row27686Orientation.signs 7 0xa341a940a07375a182a1a471a341)) = box27686_30_gram916_run0 := by decide +kernel

private theorem box27686_30_gram916_run : box27686_30_gram908_right.bind (run row27686Orientation.signs 7 0xa341a940a07375a182a1a471a341) = box27686_30_gram916_run0 :=
  box27686_30_gram916_run0_eq

private def box27686_30_gram916_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram916_run0 0 0 3 7 (15942756206754) false).map Grid.toRows)
private def box27686_30_gram916_left : Option (Grid 12) := box27686_30_gram916_leftRows.map Grid.ofRows
private theorem box27686_30_gram916_left_eq : splitChild? row27686Orientation.signs box27686_30_gram916_run0 0 0 3 7 (15942756206754) false = box27686_30_gram916_left := by decide +kernel

private def box27686_30_gram916_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram916_run0 0 0 3 7 (15942756206754) true).map Grid.toRows)
private def box27686_30_gram916_right : Option (Grid 12) := box27686_30_gram916_rightRows.map Grid.ofRows
private theorem box27686_30_gram916_right_eq : splitChild? row27686Orientation.signs box27686_30_gram916_run0 0 0 3 7 (15942756206754) true = box27686_30_gram916_right := by decide +kernel

private def box27686_30_gram917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram916_left.bind (run row27686Orientation.signs 32 0x21b821a5b175b265b573b562b162b352b73252b661a5b265b573b792b56252b6b26597a392a3b5735273b792537192a0a940a9b8b7a8b2a8b26575a392a3b573ba81b7815371b7a8b398b198b193ba839873a27382735273917321739740b3a8b39887a375a381a390a398735371a341403132a03270a940974087a390a3a07343717031))).map Grid.toRows)
private def box27686_30_gram917_run0 : Option (Grid 12) := box27686_30_gram917_run0Rows.map Grid.ofRows
private theorem box27686_30_gram917_run0_eq : (box27686_30_gram916_left.bind (run row27686Orientation.signs 32 0x21b821a5b175b265b573b562b162b352b73252b661a5b265b573b792b56252b6b26597a392a3b5735273b792537192a0a940a9b8b7a8b2a8b26575a392a3b573ba81b7815371b7a8b398b198b193ba839873a27382735273917321739740b3a8b39887a375a381a390a398735371a341403132a03270a940974087a390a3a07343717031)) = box27686_30_gram917_run0 := by decide +kernel

private def box27686_30_gram917_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram917_run0.bind (run row27686Orientation.signs 32 0x21b821a5b175b265b573b562b162b352b73252b661a5b265b573b792b56252b6b26597a392a3b5735273b792537192a0a940a9b8b7a8b2a8b26575a392a3b573ba81b781))).map Grid.toRows)
private def box27686_30_gram917_run32 : Option (Grid 12) := box27686_30_gram917_run32Rows.map Grid.ofRows
private theorem box27686_30_gram917_run32_eq : (box27686_30_gram917_run0.bind (run row27686Orientation.signs 32 0x21b821a5b175b265b573b562b162b352b73252b661a5b265b573b792b56252b6b26597a392a3b5735273b792537192a0a940a9b8b7a8b2a8b26575a392a3b573ba81b781)) = box27686_30_gram917_run32 := by decide +kernel

private def box27686_30_gram917_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram917_run32.bind (run row27686Orientation.signs 2 0x21b821a5))).map Grid.toRows)
private def box27686_30_gram917_run64 : Option (Grid 12) := box27686_30_gram917_run64Rows.map Grid.ofRows
private theorem box27686_30_gram917_run64_eq : (box27686_30_gram917_run32.bind (run row27686Orientation.signs 2 0x21b821a5)) = box27686_30_gram917_run64 := by decide +kernel

private theorem box27686_30_gram917_run : box27686_30_gram916_left.bind (run row27686Orientation.signs 66 0x21b821a5b175b265b573b562b162b352b73252b661a5b265b573b792b56252b6b26597a392a3b5735273b792537192a0a940a9b8b7a8b2a8b26575a392a3b573ba81b7815371b7a8b398b198b193ba839873a27382735273917321739740b3a8b39887a375a381a390a398735371a341403132a03270a940974087a390a3a07343717031) = box27686_30_gram917_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x21b821a5b175b265b573b562b162b352b73252b661a5b265b573b792b56252b6b26597a392a3b5735273b792537192a0a940a9b8b7a8b2a8b26575a392a3b573ba81b7815371b7a8b398b198b193ba839873a27382735273917321739740b3a8b39887a375a381a390a398735371a341403132a03270a940974087a390a3a07343717031 box27686_30_gram917_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x21b821a5b175b265b573b562b162b352b73252b661a5b265b573b792b56252b6b26597a392a3b5735273b792537192a0a940a9b8b7a8b2a8b26575a392a3b573ba81b781 box27686_30_gram917_run32_eq (box27686_30_gram917_run64_eq))

def box27686_30_gram917 : Tree 12 := .close 66 0x21b821a5b175b265b573b562b162b352b73252b661a5b265b573b792b56252b6b26597a392a3b5735273b792537192a0a940a9b8b7a8b2a8b26575a392a3b573ba81b7815371b7a8b398b198b193ba839873a27382735273917321739740b3a8b39887a375a381a390a398735371a341403132a03270a940974087a390a3a07343717031
private theorem box27686_30_gram917_checked : box27686_30_gram917.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram916_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram917_run (by decide +kernel)

private def box27686_30_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram916_right.bind (run row27686Orientation.signs 32 0x85b48573b5628732753282b185a184715471b490b2a8b19852b621a5b175b26590a3ba93b4938193b5739173b073b562b162b0626052b732b7a852b6b375b2658793b573b7926152a9b8b2a8b39852b6b2659873b573b792ba8192a0a94097409140b2a8b19852b6b26592a390a38193b083b5739173ba81b7819140a9b8b7a8b2a8b398b19890a3879381939873ba81a94097409140b19890a3b1939873a27382735273917332a0a94097409140b3a8b39887a375a381a390a398732173a073a341503140313270a940974087a390a384935073537143717031))).map Grid.toRows)
private def box27686_30_gram918_run0 : Option (Grid 12) := box27686_30_gram918_run0Rows.map Grid.ofRows
private theorem box27686_30_gram918_run0_eq : (box27686_30_gram916_right.bind (run row27686Orientation.signs 32 0x85b48573b5628732753282b185a184715471b490b2a8b19852b621a5b175b26590a3ba93b4938193b5739173b073b562b162b0626052b732b7a852b6b375b2658793b573b7926152a9b8b2a8b39852b6b2659873b573b792ba8192a0a94097409140b2a8b19852b6b26592a390a38193b083b5739173ba81b7819140a9b8b7a8b2a8b398b19890a3879381939873ba81a94097409140b19890a3b1939873a27382735273917332a0a94097409140b3a8b39887a375a381a390a398732173a073a341503140313270a940974087a390a384935073537143717031)) = box27686_30_gram918_run0 := by decide +kernel

private def box27686_30_gram918_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram918_run0.bind (run row27686Orientation.signs 32 0x85b48573b5628732753282b185a184715471b490b2a8b19852b621a5b175b26590a3ba93b4938193b5739173b073b562b162b0626052b732b7a852b6b375b2658793b573b7926152a9b8b2a8b39852b6b2659873b573b792ba8192a0a94097409140b2a8b19852b6b26592a390a38193b083b5739173ba81b7819140a9b8b7a8b2a8b398b19890a3879381939873ba81a94097409140b19890a3))).map Grid.toRows)
private def box27686_30_gram918_run32 : Option (Grid 12) := box27686_30_gram918_run32Rows.map Grid.ofRows
private theorem box27686_30_gram918_run32_eq : (box27686_30_gram918_run0.bind (run row27686Orientation.signs 32 0x85b48573b5628732753282b185a184715471b490b2a8b19852b621a5b175b26590a3ba93b4938193b5739173b073b562b162b0626052b732b7a852b6b375b2658793b573b7926152a9b8b2a8b39852b6b2659873b573b792ba8192a0a94097409140b2a8b19852b6b26592a390a38193b083b5739173ba81b7819140a9b8b7a8b2a8b398b19890a3879381939873ba81a94097409140b19890a3)) = box27686_30_gram918_run32 := by decide +kernel

private def box27686_30_gram918_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram918_run32.bind (run row27686Orientation.signs 32 0x85b48573b5628732753282b185a184715471b490b2a8b19852b621a5b175b26590a3ba93b4938193b5739173b073b562b162b0626052b732b7a852b6b375b2658793b573b7926152a9b8b2a8b39852b6b2659873b573b792ba81))).map Grid.toRows)
private def box27686_30_gram918_run64 : Option (Grid 12) := box27686_30_gram918_run64Rows.map Grid.ofRows
private theorem box27686_30_gram918_run64_eq : (box27686_30_gram918_run32.bind (run row27686Orientation.signs 32 0x85b48573b5628732753282b185a184715471b490b2a8b19852b621a5b175b26590a3ba93b4938193b5739173b073b562b162b0626052b732b7a852b6b375b2658793b573b7926152a9b8b2a8b39852b6b2659873b573b792ba81)) = box27686_30_gram918_run64 := by decide +kernel

private def box27686_30_gram918_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram918_run64.bind (run row27686Orientation.signs 13 0x85b48573b5628732753282b185a184715471b490b2a8b19852b6))).map Grid.toRows)
private def box27686_30_gram918_run96 : Option (Grid 12) := box27686_30_gram918_run96Rows.map Grid.ofRows
private theorem box27686_30_gram918_run96_eq : (box27686_30_gram918_run64.bind (run row27686Orientation.signs 13 0x85b48573b5628732753282b185a184715471b490b2a8b19852b6)) = box27686_30_gram918_run96 := by decide +kernel

private theorem box27686_30_gram918_run : box27686_30_gram916_right.bind (run row27686Orientation.signs 109 0x85b48573b5628732753282b185a184715471b490b2a8b19852b621a5b175b26590a3ba93b4938193b5739173b073b562b162b0626052b732b7a852b6b375b2658793b573b7926152a9b8b2a8b39852b6b2659873b573b792ba8192a0a94097409140b2a8b19852b6b26592a390a38193b083b5739173ba81b7819140a9b8b7a8b2a8b398b19890a3879381939873ba81a94097409140b19890a3b1939873a27382735273917332a0a94097409140b3a8b39887a375a381a390a398732173a073a341503140313270a940974087a390a384935073537143717031) = box27686_30_gram918_run96 :=
  run_from_eq row27686Orientation.signs 32 77 0x85b48573b5628732753282b185a184715471b490b2a8b19852b621a5b175b26590a3ba93b4938193b5739173b073b562b162b0626052b732b7a852b6b375b2658793b573b7926152a9b8b2a8b39852b6b2659873b573b792ba8192a0a94097409140b2a8b19852b6b26592a390a38193b083b5739173ba81b7819140a9b8b7a8b2a8b398b19890a3879381939873ba81a94097409140b19890a3b1939873a27382735273917332a0a94097409140b3a8b39887a375a381a390a398732173a073a341503140313270a940974087a390a384935073537143717031 box27686_30_gram918_run0_eq (run_from_eq row27686Orientation.signs 32 45 0x85b48573b5628732753282b185a184715471b490b2a8b19852b621a5b175b26590a3ba93b4938193b5739173b073b562b162b0626052b732b7a852b6b375b2658793b573b7926152a9b8b2a8b39852b6b2659873b573b792ba8192a0a94097409140b2a8b19852b6b26592a390a38193b083b5739173ba81b7819140a9b8b7a8b2a8b398b19890a3879381939873ba81a94097409140b19890a3 box27686_30_gram918_run32_eq (run_from_eq row27686Orientation.signs 32 13 0x85b48573b5628732753282b185a184715471b490b2a8b19852b621a5b175b26590a3ba93b4938193b5739173b073b562b162b0626052b732b7a852b6b375b2658793b573b7926152a9b8b2a8b39852b6b2659873b573b792ba81 box27686_30_gram918_run64_eq (box27686_30_gram918_run96_eq)))

def box27686_30_gram918 : Tree 12 := .close 109 0x85b48573b5628732753282b185a184715471b490b2a8b19852b621a5b175b26590a3ba93b4938193b5739173b073b562b162b0626052b732b7a852b6b375b2658793b573b7926152a9b8b2a8b39852b6b2659873b573b792ba8192a0a94097409140b2a8b19852b6b26592a390a38193b083b5739173ba81b7819140a9b8b7a8b2a8b398b19890a3879381939873ba81a94097409140b19890a3b1939873a27382735273917332a0a94097409140b3a8b39887a375a381a390a398732173a073a341503140313270a940974087a390a384935073537143717031
private theorem box27686_30_gram918_checked : box27686_30_gram918.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram916_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram918_run (by decide +kernel)

def box27686_30_gram916 : Tree 12 := .split 7 0xa341a940a07375a182a1a471a341 3 7 (15942756206754) box27686_30_gram917 box27686_30_gram918
private theorem box27686_30_gram916_checked : box27686_30_gram916.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram908_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram916_run box27686_30_gram916_left_eq box27686_30_gram916_right_eq box27686_30_gram917_checked box27686_30_gram918_checked

def box27686_30_gram908 : Tree 12 := .split 15 0x984084938073847184a787a3a3414031981080739143a471437197417031 1 10 (152108529444469) box27686_30_gram909 box27686_30_gram916
private theorem box27686_30_gram908_checked : box27686_30_gram908.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram900_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram908_run box27686_30_gram908_left_eq box27686_30_gram908_right_eq box27686_30_gram909_checked box27686_30_gram916_checked

def box27686_30_gram900 : Tree 12 := .split 6 0x87a3a3419230917343713270 1 7 (-108467895340889) box27686_30_gram901 box27686_30_gram908
theorem box27686_30_gram900_checked : box27686_30_gram900.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram880_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram900_run box27686_30_gram900_left_eq box27686_30_gram900_right_eq box27686_30_gram901_checked box27686_30_gram908_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
