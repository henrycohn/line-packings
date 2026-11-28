module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box15.Bounds

/-! # Gram checks for row 12134 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12134_15_gram158_run : box12134_15_gram157_left.bind (run row12134Orientation.signs 0 0x0) = box12134_15_gram157_left :=
  run_from_zero row12134Orientation.signs 0 box12134_15_gram157_left

private def box12134_15_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram157_left 0 0 3 10 (-74831993377562) false).map Grid.toRows)
private def box12134_15_gram158_left : Option (Grid 12) := box12134_15_gram158_leftRows.map Grid.ofRows
private theorem box12134_15_gram158_left_eq : splitChild? row12134Orientation.signs box12134_15_gram157_left 0 0 3 10 (-74831993377562) false = box12134_15_gram158_left := by decide +kernel

private def box12134_15_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram157_left 0 0 3 10 (-74831993377562) true).map Grid.toRows)
private def box12134_15_gram158_right : Option (Grid 12) := box12134_15_gram158_rightRows.map Grid.ofRows
private theorem box12134_15_gram158_right_eq : splitChild? row12134Orientation.signs box12134_15_gram157_left 0 0 3 10 (-74831993377562) true = box12134_15_gram158_right := by decide +kernel

private theorem box12134_15_gram159_run : box12134_15_gram158_left.bind (run row12134Orientation.signs 0 0x0) = box12134_15_gram158_left :=
  run_from_zero row12134Orientation.signs 0 box12134_15_gram158_left

private def box12134_15_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram158_left 0 0 9 10 (74831993377561) false).map Grid.toRows)
private def box12134_15_gram159_left : Option (Grid 12) := box12134_15_gram159_leftRows.map Grid.ofRows
private theorem box12134_15_gram159_left_eq : splitChild? row12134Orientation.signs box12134_15_gram158_left 0 0 9 10 (74831993377561) false = box12134_15_gram159_left := by decide +kernel

private def box12134_15_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram158_left 0 0 9 10 (74831993377561) true).map Grid.toRows)
private def box12134_15_gram159_right : Option (Grid 12) := box12134_15_gram159_rightRows.map Grid.ofRows
private theorem box12134_15_gram159_right_eq : splitChild? row12134Orientation.signs box12134_15_gram158_left 0 0 9 10 (74831993377561) true = box12134_15_gram159_right := by decide +kernel

private def box12134_15_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram159_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_15_gram160_run0 : Option (Grid 12) := box12134_15_gram160_run0Rows.map Grid.ofRows
private theorem box12134_15_gram160_run0_eq : (box12134_15_gram159_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_15_gram160_run0 := by decide +kernel

private theorem box12134_15_gram160_run : box12134_15_gram159_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_15_gram160_run0 :=
  box12134_15_gram160_run0_eq

def box12134_15_gram160 : Tree 12 := .close 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_15_gram160_checked : box12134_15_gram160.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram159_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram160_run (by decide +kernel)

private theorem box12134_15_gram161_run : box12134_15_gram159_right.bind (run row12134Orientation.signs 0 0x0) = box12134_15_gram159_right :=
  run_from_zero row12134Orientation.signs 0 box12134_15_gram159_right

private def box12134_15_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram159_right 0 0 3 9 (142265425513499) false).map Grid.toRows)
private def box12134_15_gram161_left : Option (Grid 12) := box12134_15_gram161_leftRows.map Grid.ofRows
private theorem box12134_15_gram161_left_eq : splitChild? row12134Orientation.signs box12134_15_gram159_right 0 0 3 9 (142265425513499) false = box12134_15_gram161_left := by decide +kernel

private def box12134_15_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram159_right 0 0 3 9 (142265425513499) true).map Grid.toRows)
private def box12134_15_gram161_right : Option (Grid 12) := box12134_15_gram161_rightRows.map Grid.ofRows
private theorem box12134_15_gram161_right_eq : splitChild? row12134Orientation.signs box12134_15_gram159_right 0 0 3 9 (142265425513499) true = box12134_15_gram161_right := by decide +kernel

private theorem box12134_15_gram162_run : box12134_15_gram161_left.bind (run row12134Orientation.signs 0 0x0) = box12134_15_gram161_left :=
  run_from_zero row12134Orientation.signs 0 box12134_15_gram161_left

private def box12134_15_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram161_left 0 0 3 10 (-97309804089542) false).map Grid.toRows)
private def box12134_15_gram162_left : Option (Grid 12) := box12134_15_gram162_leftRows.map Grid.ofRows
private theorem box12134_15_gram162_left_eq : splitChild? row12134Orientation.signs box12134_15_gram161_left 0 0 3 10 (-97309804089542) false = box12134_15_gram162_left := by decide +kernel

private def box12134_15_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram161_left 0 0 3 10 (-97309804089542) true).map Grid.toRows)
private def box12134_15_gram162_right : Option (Grid 12) := box12134_15_gram162_rightRows.map Grid.ofRows
private theorem box12134_15_gram162_right_eq : splitChild? row12134Orientation.signs box12134_15_gram161_left 0 0 3 10 (-97309804089542) true = box12134_15_gram162_right := by decide +kernel

private def box12134_15_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram162_left.bind (run row12134Orientation.signs 4 0x9183817387a3a893))).map Grid.toRows)
private def box12134_15_gram163_run0 : Option (Grid 12) := box12134_15_gram163_run0Rows.map Grid.ofRows
private theorem box12134_15_gram163_run0_eq : (box12134_15_gram162_left.bind (run row12134Orientation.signs 4 0x9183817387a3a893)) = box12134_15_gram163_run0 := by decide +kernel

private theorem box12134_15_gram163_run : box12134_15_gram162_left.bind (run row12134Orientation.signs 4 0x9183817387a3a893) = box12134_15_gram163_run0 :=
  box12134_15_gram163_run0_eq

private def box12134_15_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram163_run0 0 0 9 10 (97309804089540) false).map Grid.toRows)
private def box12134_15_gram163_left : Option (Grid 12) := box12134_15_gram163_leftRows.map Grid.ofRows
private theorem box12134_15_gram163_left_eq : splitChild? row12134Orientation.signs box12134_15_gram163_run0 0 0 9 10 (97309804089540) false = box12134_15_gram163_left := by decide +kernel

private def box12134_15_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram163_run0 0 0 9 10 (97309804089540) true).map Grid.toRows)
private def box12134_15_gram163_right : Option (Grid 12) := box12134_15_gram163_rightRows.map Grid.ofRows
private theorem box12134_15_gram163_right_eq : splitChild? row12134Orientation.signs box12134_15_gram163_run0 0 0 9 10 (97309804089540) true = box12134_15_gram163_right := by decide +kernel

private def box12134_15_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram163_left.bind (run row12134Orientation.signs 10 0x91a3a197917497bab79497a39783b4a987a3a893))).map Grid.toRows)
private def box12134_15_gram164_run0 : Option (Grid 12) := box12134_15_gram164_run0Rows.map Grid.ofRows
private theorem box12134_15_gram164_run0_eq : (box12134_15_gram163_left.bind (run row12134Orientation.signs 10 0x91a3a197917497bab79497a39783b4a987a3a893)) = box12134_15_gram164_run0 := by decide +kernel

private theorem box12134_15_gram164_run : box12134_15_gram163_left.bind (run row12134Orientation.signs 10 0x91a3a197917497bab79497a39783b4a987a3a893) = box12134_15_gram164_run0 :=
  box12134_15_gram164_run0_eq

def box12134_15_gram164 : Tree 12 := .close 10 0x91a3a197917497bab79497a39783b4a987a3a893
private theorem box12134_15_gram164_checked : box12134_15_gram164.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram163_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram164_run (by decide +kernel)

private def box12134_15_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram163_right.bind (run row12134Orientation.signs 8 0xa0739031978391837083817387a3a893))).map Grid.toRows)
private def box12134_15_gram165_run0 : Option (Grid 12) := box12134_15_gram165_run0Rows.map Grid.ofRows
private theorem box12134_15_gram165_run0_eq : (box12134_15_gram163_right.bind (run row12134Orientation.signs 8 0xa0739031978391837083817387a3a893)) = box12134_15_gram165_run0 := by decide +kernel

private theorem box12134_15_gram165_run : box12134_15_gram163_right.bind (run row12134Orientation.signs 8 0xa0739031978391837083817387a3a893) = box12134_15_gram165_run0 :=
  box12134_15_gram165_run0_eq

private def box12134_15_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram165_run0 0 0 9 10 (108548709445530) false).map Grid.toRows)
private def box12134_15_gram165_left : Option (Grid 12) := box12134_15_gram165_leftRows.map Grid.ofRows
private theorem box12134_15_gram165_left_eq : splitChild? row12134Orientation.signs box12134_15_gram165_run0 0 0 9 10 (108548709445530) false = box12134_15_gram165_left := by decide +kernel

private def box12134_15_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram165_run0 0 0 9 10 (108548709445530) true).map Grid.toRows)
private def box12134_15_gram165_right : Option (Grid 12) := box12134_15_gram165_rightRows.map Grid.ofRows
private theorem box12134_15_gram165_right_eq : splitChild? row12134Orientation.signs box12134_15_gram165_run0 0 0 9 10 (108548709445530) true = box12134_15_gram165_right := by decide +kernel

private def box12134_15_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram165_left.bind (run row12134Orientation.signs 13 0x719497a397839741874097bab79470848493403197bab4a943a9))).map Grid.toRows)
private def box12134_15_gram166_run0 : Option (Grid 12) := box12134_15_gram166_run0Rows.map Grid.ofRows
private theorem box12134_15_gram166_run0_eq : (box12134_15_gram165_left.bind (run row12134Orientation.signs 13 0x719497a397839741874097bab79470848493403197bab4a943a9)) = box12134_15_gram166_run0 := by decide +kernel

private theorem box12134_15_gram166_run : box12134_15_gram165_left.bind (run row12134Orientation.signs 13 0x719497a397839741874097bab79470848493403197bab4a943a9) = box12134_15_gram166_run0 :=
  box12134_15_gram166_run0_eq

def box12134_15_gram166 : Tree 12 := .close 13 0x719497a397839741874097bab79470848493403197bab4a943a9
private theorem box12134_15_gram166_checked : box12134_15_gram166.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram165_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram166_run (by decide +kernel)

private def box12134_15_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram165_right.bind (run row12134Orientation.signs 12 0x30a1a031a194a09491838173403143a987a390a3a893a093))).map Grid.toRows)
private def box12134_15_gram167_run0 : Option (Grid 12) := box12134_15_gram167_run0Rows.map Grid.ofRows
private theorem box12134_15_gram167_run0_eq : (box12134_15_gram165_right.bind (run row12134Orientation.signs 12 0x30a1a031a194a09491838173403143a987a390a3a893a093)) = box12134_15_gram167_run0 := by decide +kernel

private theorem box12134_15_gram167_run : box12134_15_gram165_right.bind (run row12134Orientation.signs 12 0x30a1a031a194a09491838173403143a987a390a3a893a093) = box12134_15_gram167_run0 :=
  box12134_15_gram167_run0_eq

def box12134_15_gram167 : Tree 12 := .close 12 0x30a1a031a194a09491838173403143a987a390a3a893a093
private theorem box12134_15_gram167_checked : box12134_15_gram167.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram165_right = true :=
  Tree.checkToFrom_close_eq box12134_15_gram167_run (by decide +kernel)

def box12134_15_gram165 : Tree 12 := .split 8 0xa0739031978391837083817387a3a893 9 10 (108548709445530) box12134_15_gram166 box12134_15_gram167
private theorem box12134_15_gram165_checked : box12134_15_gram165.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram163_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram165_run box12134_15_gram165_left_eq box12134_15_gram165_right_eq box12134_15_gram166_checked box12134_15_gram167_checked

def box12134_15_gram163 : Tree 12 := .split 4 0x9183817387a3a893 9 10 (97309804089540) box12134_15_gram164 box12134_15_gram165
private theorem box12134_15_gram163_checked : box12134_15_gram163.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram162_left = true :=
  Tree.checkToFrom_split_eq box12134_15_gram163_run box12134_15_gram163_left_eq box12134_15_gram163_right_eq box12134_15_gram164_checked box12134_15_gram165_checked

private def box12134_15_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram162_right.bind (run row12134Orientation.signs 5 0xa073708387a3a893a173))).map Grid.toRows)
private def box12134_15_gram168_run0 : Option (Grid 12) := box12134_15_gram168_run0Rows.map Grid.ofRows
private theorem box12134_15_gram168_run0_eq : (box12134_15_gram162_right.bind (run row12134Orientation.signs 5 0xa073708387a3a893a173)) = box12134_15_gram168_run0 := by decide +kernel

private theorem box12134_15_gram168_run : box12134_15_gram162_right.bind (run row12134Orientation.signs 5 0xa073708387a3a893a173) = box12134_15_gram168_run0 :=
  box12134_15_gram168_run0_eq

private def box12134_15_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram168_run0 0 0 9 10 (97309804089540) false).map Grid.toRows)
private def box12134_15_gram168_left : Option (Grid 12) := box12134_15_gram168_leftRows.map Grid.ofRows
private theorem box12134_15_gram168_left_eq : splitChild? row12134Orientation.signs box12134_15_gram168_run0 0 0 9 10 (97309804089540) false = box12134_15_gram168_left := by decide +kernel

private def box12134_15_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram168_run0 0 0 9 10 (97309804089540) true).map Grid.toRows)
private def box12134_15_gram168_right : Option (Grid 12) := box12134_15_gram168_rightRows.map Grid.ofRows
private theorem box12134_15_gram168_right_eq : splitChild? row12134Orientation.signs box12134_15_gram168_run0 0 0 9 10 (97309804089540) true = box12134_15_gram168_right := by decide +kernel

private def box12134_15_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram168_left.bind (run row12134Orientation.signs 32 0xb062b231b0312130321060a9b276b1a4a09421b3b1a390a3a193a07390414031324043104210a6b7a19772b6b276b1a4a19470849174b7a342a3849391734031431097ba43bab3a9b3a772b6b276b0a4b794b39497a39783a0434031b4a943a997a487a3a893))).map Grid.toRows)
private def box12134_15_gram169_run0 : Option (Grid 12) := box12134_15_gram169_run0Rows.map Grid.ofRows
private theorem box12134_15_gram169_run0_eq : (box12134_15_gram168_left.bind (run row12134Orientation.signs 32 0xb062b231b0312130321060a9b276b1a4a09421b3b1a390a3a193a07390414031324043104210a6b7a19772b6b276b1a4a19470849174b7a342a3849391734031431097ba43bab3a9b3a772b6b276b0a4b794b39497a39783a0434031b4a943a997a487a3a893)) = box12134_15_gram169_run0 := by decide +kernel

private def box12134_15_gram169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram169_run0.bind (run row12134Orientation.signs 19 0xb062b231b0312130321060a9b276b1a4a09421b3b1a390a3a193a07390414031324043104210))).map Grid.toRows)
private def box12134_15_gram169_run32 : Option (Grid 12) := box12134_15_gram169_run32Rows.map Grid.ofRows
private theorem box12134_15_gram169_run32_eq : (box12134_15_gram169_run0.bind (run row12134Orientation.signs 19 0xb062b231b0312130321060a9b276b1a4a09421b3b1a390a3a193a07390414031324043104210)) = box12134_15_gram169_run32 := by decide +kernel

private theorem box12134_15_gram169_run : box12134_15_gram168_left.bind (run row12134Orientation.signs 51 0xb062b231b0312130321060a9b276b1a4a09421b3b1a390a3a193a07390414031324043104210a6b7a19772b6b276b1a4a19470849174b7a342a3849391734031431097ba43bab3a9b3a772b6b276b0a4b794b39497a39783a0434031b4a943a997a487a3a893) = box12134_15_gram169_run32 :=
  run_from_eq row12134Orientation.signs 32 19 0xb062b231b0312130321060a9b276b1a4a09421b3b1a390a3a193a07390414031324043104210a6b7a19772b6b276b1a4a19470849174b7a342a3849391734031431097ba43bab3a9b3a772b6b276b0a4b794b39497a39783a0434031b4a943a997a487a3a893 box12134_15_gram169_run0_eq (box12134_15_gram169_run32_eq)

def box12134_15_gram169 : Tree 12 := .close 51 0xb062b231b0312130321060a9b276b1a4a09421b3b1a390a3a193a07390414031324043104210a6b7a19772b6b276b1a4a19470849174b7a342a3849391734031431097ba43bab3a9b3a772b6b276b0a4b794b39497a39783a0434031b4a943a997a487a3a893
private theorem box12134_15_gram169_checked : box12134_15_gram169.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram168_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram169_run (by decide +kernel)

private def box12134_15_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram168_right.bind (run row12134Orientation.signs 29 0x304143b940a9b3a790a4b794a09497a390a39783a07340318740431090a470848493a043403143bab3a9b3a7b794b3949783b4a943a987a3a893))).map Grid.toRows)
private def box12134_15_gram170_run0 : Option (Grid 12) := box12134_15_gram170_run0Rows.map Grid.ofRows
private theorem box12134_15_gram170_run0_eq : (box12134_15_gram168_right.bind (run row12134Orientation.signs 29 0x304143b940a9b3a790a4b794a09497a390a39783a07340318740431090a470848493a043403143bab3a9b3a7b794b3949783b4a943a987a3a893)) = box12134_15_gram170_run0 := by decide +kernel

private theorem box12134_15_gram170_run : box12134_15_gram168_right.bind (run row12134Orientation.signs 29 0x304143b940a9b3a790a4b794a09497a390a39783a07340318740431090a470848493a043403143bab3a9b3a7b794b3949783b4a943a987a3a893) = box12134_15_gram170_run0 :=
  box12134_15_gram170_run0_eq

def box12134_15_gram170 : Tree 12 := .close 29 0x304143b940a9b3a790a4b794a09497a390a39783a07340318740431090a470848493a043403143bab3a9b3a7b794b3949783b4a943a987a3a893
private theorem box12134_15_gram170_checked : box12134_15_gram170.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram168_right = true :=
  Tree.checkToFrom_close_eq box12134_15_gram170_run (by decide +kernel)

def box12134_15_gram168 : Tree 12 := .split 5 0xa073708387a3a893a173 9 10 (97309804089540) box12134_15_gram169 box12134_15_gram170
private theorem box12134_15_gram168_checked : box12134_15_gram168.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram162_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram168_run box12134_15_gram168_left_eq box12134_15_gram168_right_eq box12134_15_gram169_checked box12134_15_gram170_checked

def box12134_15_gram162 : Tree 12 := .split 0 0x0 3 10 (-97309804089542) box12134_15_gram163 box12134_15_gram168
private theorem box12134_15_gram162_checked : box12134_15_gram162.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram161_left = true :=
  Tree.checkToFrom_split_eq box12134_15_gram162_run box12134_15_gram162_left_eq box12134_15_gram162_right_eq box12134_15_gram163_checked box12134_15_gram168_checked

private def box12134_15_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram161_right.bind (run row12134Orientation.signs 2 0x81939031))).map Grid.toRows)
private def box12134_15_gram171_run0 : Option (Grid 12) := box12134_15_gram171_run0Rows.map Grid.ofRows
private theorem box12134_15_gram171_run0_eq : (box12134_15_gram161_right.bind (run row12134Orientation.signs 2 0x81939031)) = box12134_15_gram171_run0 := by decide +kernel

private theorem box12134_15_gram171_run : box12134_15_gram161_right.bind (run row12134Orientation.signs 2 0x81939031) = box12134_15_gram171_run0 :=
  box12134_15_gram171_run0_eq

private def box12134_15_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram171_run0 0 0 3 10 (-97309804089542) false).map Grid.toRows)
private def box12134_15_gram171_left : Option (Grid 12) := box12134_15_gram171_leftRows.map Grid.ofRows
private theorem box12134_15_gram171_left_eq : splitChild? row12134Orientation.signs box12134_15_gram171_run0 0 0 3 10 (-97309804089542) false = box12134_15_gram171_left := by decide +kernel

private def box12134_15_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram171_run0 0 0 3 10 (-97309804089542) true).map Grid.toRows)
private def box12134_15_gram171_right : Option (Grid 12) := box12134_15_gram171_rightRows.map Grid.ofRows
private theorem box12134_15_gram171_right_eq : splitChild? row12134Orientation.signs box12134_15_gram171_run0 0 0 3 10 (-97309804089542) true = box12134_15_gram171_right := by decide +kernel

private def box12134_15_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram171_left.bind (run row12134Orientation.signs 3 0x817387a3a893))).map Grid.toRows)
private def box12134_15_gram172_run0 : Option (Grid 12) := box12134_15_gram172_run0Rows.map Grid.ofRows
private theorem box12134_15_gram172_run0_eq : (box12134_15_gram171_left.bind (run row12134Orientation.signs 3 0x817387a3a893)) = box12134_15_gram172_run0 := by decide +kernel

private theorem box12134_15_gram172_run : box12134_15_gram171_left.bind (run row12134Orientation.signs 3 0x817387a3a893) = box12134_15_gram172_run0 :=
  box12134_15_gram172_run0_eq

private def box12134_15_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram172_run0 0 0 9 10 (97309804089540) false).map Grid.toRows)
private def box12134_15_gram172_left : Option (Grid 12) := box12134_15_gram172_leftRows.map Grid.ofRows
private theorem box12134_15_gram172_left_eq : splitChild? row12134Orientation.signs box12134_15_gram172_run0 0 0 9 10 (97309804089540) false = box12134_15_gram172_left := by decide +kernel

private def box12134_15_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram172_run0 0 0 9 10 (97309804089540) true).map Grid.toRows)
private def box12134_15_gram172_right : Option (Grid 12) := box12134_15_gram172_rightRows.map Grid.ofRows
private theorem box12134_15_gram172_right_eq : splitChild? row12134Orientation.signs box12134_15_gram172_run0 0 0 9 10 (97309804089540) true = box12134_15_gram172_right := by decide +kernel

private def box12134_15_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram172_left.bind (run row12134Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box12134_15_gram173_run0 : Option (Grid 12) := box12134_15_gram173_run0Rows.map Grid.ofRows
private theorem box12134_15_gram173_run0_eq : (box12134_15_gram172_left.bind (run row12134Orientation.signs 1 0x97a4)) = box12134_15_gram173_run0 := by decide +kernel

private theorem box12134_15_gram173_run : box12134_15_gram172_left.bind (run row12134Orientation.signs 1 0x97a4) = box12134_15_gram173_run0 :=
  box12134_15_gram173_run0_eq

private def box12134_15_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram173_run0 0 0 3 9 (153504330869489) false).map Grid.toRows)
private def box12134_15_gram173_left : Option (Grid 12) := box12134_15_gram173_leftRows.map Grid.ofRows
private theorem box12134_15_gram173_left_eq : splitChild? row12134Orientation.signs box12134_15_gram173_run0 0 0 3 9 (153504330869489) false = box12134_15_gram173_left := by decide +kernel

private def box12134_15_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram173_run0 0 0 3 9 (153504330869489) true).map Grid.toRows)
private def box12134_15_gram173_right : Option (Grid 12) := box12134_15_gram173_rightRows.map Grid.ofRows
private theorem box12134_15_gram173_right_eq : splitChild? row12134Orientation.signs box12134_15_gram173_run0 0 0 3 9 (153504330869489) true = box12134_15_gram173_right := by decide +kernel

private def box12134_15_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram173_left.bind (run row12134Orientation.signs 12 0x9184917497a38493978391838173847143a987a3a8938193))).map Grid.toRows)
private def box12134_15_gram174_run0 : Option (Grid 12) := box12134_15_gram174_run0Rows.map Grid.ofRows
private theorem box12134_15_gram174_run0_eq : (box12134_15_gram173_left.bind (run row12134Orientation.signs 12 0x9184917497a38493978391838173847143a987a3a8938193)) = box12134_15_gram174_run0 := by decide +kernel

private theorem box12134_15_gram174_run : box12134_15_gram173_left.bind (run row12134Orientation.signs 12 0x9184917497a38493978391838173847143a987a3a8938193) = box12134_15_gram174_run0 :=
  box12134_15_gram174_run0_eq

def box12134_15_gram174 : Tree 12 := .close 12 0x9184917497a38493978391838173847143a987a3a8938193
private theorem box12134_15_gram174_checked : box12134_15_gram174.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram173_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram174_run (by decide +kernel)

private def box12134_15_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram173_right.bind (run row12134Orientation.signs 9 0x917497a3978391838173974187a3a8939183))).map Grid.toRows)
private def box12134_15_gram175_run0 : Option (Grid 12) := box12134_15_gram175_run0Rows.map Grid.ofRows
private theorem box12134_15_gram175_run0_eq : (box12134_15_gram173_right.bind (run row12134Orientation.signs 9 0x917497a3978391838173974187a3a8939183)) = box12134_15_gram175_run0 := by decide +kernel

private theorem box12134_15_gram175_run : box12134_15_gram173_right.bind (run row12134Orientation.signs 9 0x917497a3978391838173974187a3a8939183) = box12134_15_gram175_run0 :=
  box12134_15_gram175_run0_eq

def box12134_15_gram175 : Tree 12 := .close 9 0x917497a3978391838173974187a3a8939183
private theorem box12134_15_gram175_checked : box12134_15_gram175.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram173_right = true :=
  Tree.checkToFrom_close_eq box12134_15_gram175_run (by decide +kernel)

def box12134_15_gram173 : Tree 12 := .split 1 0x97a4 3 9 (153504330869489) box12134_15_gram174 box12134_15_gram175
private theorem box12134_15_gram173_checked : box12134_15_gram173.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram172_left = true :=
  Tree.checkToFrom_split_eq box12134_15_gram173_run box12134_15_gram173_left_eq box12134_15_gram173_right_eq box12134_15_gram174_checked box12134_15_gram175_checked

private def box12134_15_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram172_right.bind (run row12134Orientation.signs 23 0x91849174978391838471874181a0a890849090a4a0944081a19490a3849391838173a073708143a987a3a893a093))).map Grid.toRows)
private def box12134_15_gram176_run0 : Option (Grid 12) := box12134_15_gram176_run0Rows.map Grid.ofRows
private theorem box12134_15_gram176_run0_eq : (box12134_15_gram172_right.bind (run row12134Orientation.signs 23 0x91849174978391838471874181a0a890849090a4a0944081a19490a3849391838173a073708143a987a3a893a093)) = box12134_15_gram176_run0 := by decide +kernel

private theorem box12134_15_gram176_run : box12134_15_gram172_right.bind (run row12134Orientation.signs 23 0x91849174978391838471874181a0a890849090a4a0944081a19490a3849391838173a073708143a987a3a893a093) = box12134_15_gram176_run0 :=
  box12134_15_gram176_run0_eq

def box12134_15_gram176 : Tree 12 := .close 23 0x91849174978391838471874181a0a890849090a4a0944081a19490a3849391838173a073708143a987a3a893a093
private theorem box12134_15_gram176_checked : box12134_15_gram176.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram172_right = true :=
  Tree.checkToFrom_close_eq box12134_15_gram176_run (by decide +kernel)

def box12134_15_gram172 : Tree 12 := .split 3 0x817387a3a893 9 10 (97309804089540) box12134_15_gram173 box12134_15_gram176
private theorem box12134_15_gram172_checked : box12134_15_gram172.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram171_left = true :=
  Tree.checkToFrom_split_eq box12134_15_gram172_run box12134_15_gram172_left_eq box12134_15_gram172_right_eq box12134_15_gram173_checked box12134_15_gram176_checked

private theorem box12134_15_gram177_run : box12134_15_gram171_right.bind (run row12134Orientation.signs 0 0x0) = box12134_15_gram171_right :=
  run_from_zero row12134Orientation.signs 0 box12134_15_gram171_right

private def box12134_15_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram171_right 0 0 9 10 (97309804089540) false).map Grid.toRows)
private def box12134_15_gram177_left : Option (Grid 12) := box12134_15_gram177_leftRows.map Grid.ofRows
private theorem box12134_15_gram177_left_eq : splitChild? row12134Orientation.signs box12134_15_gram171_right 0 0 9 10 (97309804089540) false = box12134_15_gram177_left := by decide +kernel

private def box12134_15_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram171_right 0 0 9 10 (97309804089540) true).map Grid.toRows)
private def box12134_15_gram177_right : Option (Grid 12) := box12134_15_gram177_rightRows.map Grid.ofRows
private theorem box12134_15_gram177_right_eq : splitChild? row12134Orientation.signs box12134_15_gram171_right 0 0 9 10 (97309804089540) true = box12134_15_gram177_right := by decide +kernel

private def box12134_15_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram177_left.bind (run row12134Orientation.signs 32 0x32a772b6b276a2b5b562b231723021303210b19470a39183817321a0a197a0949174b7a387a390a39173a0734031a890431097ba43ba70a9b3a790a4b79497a390a39783a073a094708487a384934031a890431090a490a3a093a07340314310b3a990a4b39470848493a04340314310a07370814031b4a943a987a3a893))).map Grid.toRows)
private def box12134_15_gram178_run0 : Option (Grid 12) := box12134_15_gram178_run0Rows.map Grid.ofRows
private theorem box12134_15_gram178_run0_eq : (box12134_15_gram177_left.bind (run row12134Orientation.signs 32 0x32a772b6b276a2b5b562b231723021303210b19470a39183817321a0a197a0949174b7a387a390a39173a0734031a890431097ba43ba70a9b3a790a4b79497a390a39783a073a094708487a384934031a890431090a490a3a093a07340314310b3a990a4b39470848493a04340314310a07370814031b4a943a987a3a893)) = box12134_15_gram178_run0 := by decide +kernel

private def box12134_15_gram178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram178_run0.bind (run row12134Orientation.signs 31 0x32a772b6b276a2b5b562b231723021303210b19470a39183817321a0a197a0949174b7a387a390a39173a0734031a890431097ba43ba70a9b3a790a4b794))).map Grid.toRows)
private def box12134_15_gram178_run32 : Option (Grid 12) := box12134_15_gram178_run32Rows.map Grid.ofRows
private theorem box12134_15_gram178_run32_eq : (box12134_15_gram178_run0.bind (run row12134Orientation.signs 31 0x32a772b6b276a2b5b562b231723021303210b19470a39183817321a0a197a0949174b7a387a390a39173a0734031a890431097ba43ba70a9b3a790a4b794)) = box12134_15_gram178_run32 := by decide +kernel

private theorem box12134_15_gram178_run : box12134_15_gram177_left.bind (run row12134Orientation.signs 63 0x32a772b6b276a2b5b562b231723021303210b19470a39183817321a0a197a0949174b7a387a390a39173a0734031a890431097ba43ba70a9b3a790a4b79497a390a39783a073a094708487a384934031a890431090a490a3a093a07340314310b3a990a4b39470848493a04340314310a07370814031b4a943a987a3a893) = box12134_15_gram178_run32 :=
  run_from_eq row12134Orientation.signs 32 31 0x32a772b6b276a2b5b562b231723021303210b19470a39183817321a0a197a0949174b7a387a390a39173a0734031a890431097ba43ba70a9b3a790a4b79497a390a39783a073a094708487a384934031a890431090a490a3a093a07340314310b3a990a4b39470848493a04340314310a07370814031b4a943a987a3a893 box12134_15_gram178_run0_eq (box12134_15_gram178_run32_eq)

def box12134_15_gram178 : Tree 12 := .close 63 0x32a772b6b276a2b5b562b231723021303210b19470a39183817321a0a197a0949174b7a387a390a39173a0734031a890431097ba43ba70a9b3a790a4b79497a390a39783a073a094708487a384934031a890431090a490a3a093a07340314310b3a990a4b39470848493a04340314310a07370814031b4a943a987a3a893
private theorem box12134_15_gram178_checked : box12134_15_gram178.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram177_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram178_run (by decide +kernel)

private def box12134_15_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram177_right.bind (run row12134Orientation.signs 25 0xa91091a490a4a19490a391838173a073a130a094708487a384934031a890431090a490a3a0737081403143a987a3a893a093))).map Grid.toRows)
private def box12134_15_gram179_run0 : Option (Grid 12) := box12134_15_gram179_run0Rows.map Grid.ofRows
private theorem box12134_15_gram179_run0_eq : (box12134_15_gram177_right.bind (run row12134Orientation.signs 25 0xa91091a490a4a19490a391838173a073a130a094708487a384934031a890431090a490a3a0737081403143a987a3a893a093)) = box12134_15_gram179_run0 := by decide +kernel

private theorem box12134_15_gram179_run : box12134_15_gram177_right.bind (run row12134Orientation.signs 25 0xa91091a490a4a19490a391838173a073a130a094708487a384934031a890431090a490a3a0737081403143a987a3a893a093) = box12134_15_gram179_run0 :=
  box12134_15_gram179_run0_eq

def box12134_15_gram179 : Tree 12 := .close 25 0xa91091a490a4a19490a391838173a073a130a094708487a384934031a890431090a490a3a0737081403143a987a3a893a093
private theorem box12134_15_gram179_checked : box12134_15_gram179.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram177_right = true :=
  Tree.checkToFrom_close_eq box12134_15_gram179_run (by decide +kernel)

def box12134_15_gram177 : Tree 12 := .split 0 0x0 9 10 (97309804089540) box12134_15_gram178 box12134_15_gram179
private theorem box12134_15_gram177_checked : box12134_15_gram177.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram171_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram177_run box12134_15_gram177_left_eq box12134_15_gram177_right_eq box12134_15_gram178_checked box12134_15_gram179_checked

def box12134_15_gram171 : Tree 12 := .split 2 0x81939031 3 10 (-97309804089542) box12134_15_gram172 box12134_15_gram177
private theorem box12134_15_gram171_checked : box12134_15_gram171.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram161_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram171_run box12134_15_gram171_left_eq box12134_15_gram171_right_eq box12134_15_gram172_checked box12134_15_gram177_checked

def box12134_15_gram161 : Tree 12 := .split 0 0x0 3 9 (142265425513499) box12134_15_gram162 box12134_15_gram171
private theorem box12134_15_gram161_checked : box12134_15_gram161.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram159_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram161_run box12134_15_gram161_left_eq box12134_15_gram161_right_eq box12134_15_gram162_checked box12134_15_gram171_checked

def box12134_15_gram159 : Tree 12 := .split 0 0x0 9 10 (74831993377561) box12134_15_gram160 box12134_15_gram161
private theorem box12134_15_gram159_checked : box12134_15_gram159.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram158_left = true :=
  Tree.checkToFrom_split_eq box12134_15_gram159_run box12134_15_gram159_left_eq box12134_15_gram159_right_eq box12134_15_gram160_checked box12134_15_gram161_checked

private theorem box12134_15_gram180_run : box12134_15_gram158_right.bind (run row12134Orientation.signs 0 0x0) = box12134_15_gram158_right :=
  run_from_zero row12134Orientation.signs 0 box12134_15_gram158_right

private def box12134_15_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram158_right 0 0 9 10 (74831993377561) false).map Grid.toRows)
private def box12134_15_gram180_left : Option (Grid 12) := box12134_15_gram180_leftRows.map Grid.ofRows
private theorem box12134_15_gram180_left_eq : splitChild? row12134Orientation.signs box12134_15_gram158_right 0 0 9 10 (74831993377561) false = box12134_15_gram180_left := by decide +kernel

private def box12134_15_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram158_right 0 0 9 10 (74831993377561) true).map Grid.toRows)
private def box12134_15_gram180_right : Option (Grid 12) := box12134_15_gram180_rightRows.map Grid.ofRows
private theorem box12134_15_gram180_right_eq : splitChild? row12134Orientation.signs box12134_15_gram158_right 0 0 9 10 (74831993377561) true = box12134_15_gram180_right := by decide +kernel

private def box12134_15_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram180_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_15_gram181_run0 : Option (Grid 12) := box12134_15_gram181_run0Rows.map Grid.ofRows
private theorem box12134_15_gram181_run0_eq : (box12134_15_gram180_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_15_gram181_run0 := by decide +kernel

private theorem box12134_15_gram181_run : box12134_15_gram180_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_15_gram181_run0 :=
  box12134_15_gram181_run0_eq

def box12134_15_gram181 : Tree 12 := .close 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_15_gram181_checked : box12134_15_gram181.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram180_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram181_run (by decide +kernel)

private def box12134_15_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram180_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_15_gram182_run0 : Option (Grid 12) := box12134_15_gram182_run0Rows.map Grid.ofRows
private theorem box12134_15_gram182_run0_eq : (box12134_15_gram180_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_15_gram182_run0 := by decide +kernel

private theorem box12134_15_gram182_run : box12134_15_gram180_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_15_gram182_run0 :=
  box12134_15_gram182_run0_eq

private def box12134_15_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram182_run0 0 0 3 10 (-52354182665582) false).map Grid.toRows)
private def box12134_15_gram182_left : Option (Grid 12) := box12134_15_gram182_leftRows.map Grid.ofRows
private theorem box12134_15_gram182_left_eq : splitChild? row12134Orientation.signs box12134_15_gram182_run0 0 0 3 10 (-52354182665582) false = box12134_15_gram182_left := by decide +kernel

private def box12134_15_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram182_run0 0 0 3 10 (-52354182665582) true).map Grid.toRows)
private def box12134_15_gram182_right : Option (Grid 12) := box12134_15_gram182_rightRows.map Grid.ofRows
private theorem box12134_15_gram182_right_eq : splitChild? row12134Orientation.signs box12134_15_gram182_run0 0 0 3 10 (-52354182665582) true = box12134_15_gram182_right := by decide +kernel

private theorem box12134_15_gram183_run : box12134_15_gram182_left.bind (run row12134Orientation.signs 0 0x0) = box12134_15_gram182_left :=
  run_from_zero row12134Orientation.signs 0 box12134_15_gram182_left

private def box12134_15_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram182_left 0 0 3 9 (142265425513499) false).map Grid.toRows)
private def box12134_15_gram183_left : Option (Grid 12) := box12134_15_gram183_leftRows.map Grid.ofRows
private theorem box12134_15_gram183_left_eq : splitChild? row12134Orientation.signs box12134_15_gram182_left 0 0 3 9 (142265425513499) false = box12134_15_gram183_left := by decide +kernel

private def box12134_15_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram182_left 0 0 3 9 (142265425513499) true).map Grid.toRows)
private def box12134_15_gram183_right : Option (Grid 12) := box12134_15_gram183_rightRows.map Grid.ofRows
private theorem box12134_15_gram183_right_eq : splitChild? row12134Orientation.signs box12134_15_gram182_left 0 0 3 9 (142265425513499) true = box12134_15_gram183_right := by decide +kernel

private def box12134_15_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram183_left.bind (run row12134Orientation.signs 4 0x40314310403143a9))).map Grid.toRows)
private def box12134_15_gram184_run0 : Option (Grid 12) := box12134_15_gram184_run0Rows.map Grid.ofRows
private theorem box12134_15_gram184_run0_eq : (box12134_15_gram183_left.bind (run row12134Orientation.signs 4 0x40314310403143a9)) = box12134_15_gram184_run0 := by decide +kernel

private theorem box12134_15_gram184_run : box12134_15_gram183_left.bind (run row12134Orientation.signs 4 0x40314310403143a9) = box12134_15_gram184_run0 :=
  box12134_15_gram184_run0_eq

private def box12134_15_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram184_run0 0 0 9 10 (97309804089540) false).map Grid.toRows)
private def box12134_15_gram184_left : Option (Grid 12) := box12134_15_gram184_leftRows.map Grid.ofRows
private theorem box12134_15_gram184_left_eq : splitChild? row12134Orientation.signs box12134_15_gram184_run0 0 0 9 10 (97309804089540) false = box12134_15_gram184_left := by decide +kernel

private def box12134_15_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram184_run0 0 0 9 10 (97309804089540) true).map Grid.toRows)
private def box12134_15_gram184_right : Option (Grid 12) := box12134_15_gram184_rightRows.map Grid.ofRows
private theorem box12134_15_gram184_right_eq : splitChild? row12134Orientation.signs box12134_15_gram184_run0 0 0 9 10 (97309804089540) true = box12134_15_gram184_right := by decide +kernel

private def box12134_15_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram184_left.bind (run row12134Orientation.signs 32 0xb0626032b2313240213043103210429772b6b09421b39041b231923142314031324021304310421097ba43bab3a7b276b3a4b0a4b794b194917497a39783a073914390434031874032402130431042107084849340313240431042104031431043bab3a7b79442a397834031431043bab4a9b3a9b3a7b765b39487a375a3a89340314310))).map Grid.toRows)
private def box12134_15_gram185_run0 : Option (Grid 12) := box12134_15_gram185_run0Rows.map Grid.ofRows
private theorem box12134_15_gram185_run0_eq : (box12134_15_gram184_left.bind (run row12134Orientation.signs 32 0xb0626032b2313240213043103210429772b6b09421b39041b231923142314031324021304310421097ba43bab3a7b276b3a4b0a4b794b194917497a39783a073914390434031874032402130431042107084849340313240431042104031431043bab3a7b79442a397834031431043bab4a9b3a9b3a7b765b39487a375a3a89340314310)) = box12134_15_gram185_run0 := by decide +kernel

private def box12134_15_gram185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram185_run0.bind (run row12134Orientation.signs 32 0xb0626032b2313240213043103210429772b6b09421b39041b231923142314031324021304310421097ba43bab3a7b276b3a4b0a4b794b194917497a39783a07391439043))).map Grid.toRows)
private def box12134_15_gram185_run32 : Option (Grid 12) := box12134_15_gram185_run32Rows.map Grid.ofRows
private theorem box12134_15_gram185_run32_eq : (box12134_15_gram185_run0.bind (run row12134Orientation.signs 32 0xb0626032b2313240213043103210429772b6b09421b39041b231923142314031324021304310421097ba43bab3a7b276b3a4b0a4b794b194917497a39783a07391439043)) = box12134_15_gram185_run32 := by decide +kernel

private def box12134_15_gram185_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram185_run32.bind (run row12134Orientation.signs 2 0xb0626032))).map Grid.toRows)
private def box12134_15_gram185_run64 : Option (Grid 12) := box12134_15_gram185_run64Rows.map Grid.ofRows
private theorem box12134_15_gram185_run64_eq : (box12134_15_gram185_run32.bind (run row12134Orientation.signs 2 0xb0626032)) = box12134_15_gram185_run64 := by decide +kernel

private theorem box12134_15_gram185_run : box12134_15_gram184_left.bind (run row12134Orientation.signs 66 0xb0626032b2313240213043103210429772b6b09421b39041b231923142314031324021304310421097ba43bab3a7b276b3a4b0a4b794b194917497a39783a073914390434031874032402130431042107084849340313240431042104031431043bab3a7b79442a397834031431043bab4a9b3a9b3a7b765b39487a375a3a89340314310) = box12134_15_gram185_run64 :=
  run_from_eq row12134Orientation.signs 32 34 0xb0626032b2313240213043103210429772b6b09421b39041b231923142314031324021304310421097ba43bab3a7b276b3a4b0a4b794b194917497a39783a073914390434031874032402130431042107084849340313240431042104031431043bab3a7b79442a397834031431043bab4a9b3a9b3a7b765b39487a375a3a89340314310 box12134_15_gram185_run0_eq (run_from_eq row12134Orientation.signs 32 2 0xb0626032b2313240213043103210429772b6b09421b39041b231923142314031324021304310421097ba43bab3a7b276b3a4b0a4b794b194917497a39783a07391439043 box12134_15_gram185_run32_eq (box12134_15_gram185_run64_eq))

def box12134_15_gram185 : Tree 12 := .close 66 0xb0626032b2313240213043103210429772b6b09421b39041b231923142314031324021304310421097ba43bab3a7b276b3a4b0a4b794b194917497a39783a073914390434031874032402130431042107084849340313240431042104031431043bab3a7b79442a397834031431043bab4a9b3a9b3a7b765b39487a375a3a89340314310
private theorem box12134_15_gram185_checked : box12134_15_gram185.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram184_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram185_run (by decide +kernel)

private def box12134_15_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram184_right.bind (run row12134Orientation.signs 24 0x304143bab3a9b3a793a4a394431043bab3a7b79497834031431043bab4a9b3a9b3a7b765b39487a375a3a89340314310))).map Grid.toRows)
private def box12134_15_gram186_run0 : Option (Grid 12) := box12134_15_gram186_run0Rows.map Grid.ofRows
private theorem box12134_15_gram186_run0_eq : (box12134_15_gram184_right.bind (run row12134Orientation.signs 24 0x304143bab3a9b3a793a4a394431043bab3a7b79497834031431043bab4a9b3a9b3a7b765b39487a375a3a89340314310)) = box12134_15_gram186_run0 := by decide +kernel

private theorem box12134_15_gram186_run : box12134_15_gram184_right.bind (run row12134Orientation.signs 24 0x304143bab3a9b3a793a4a394431043bab3a7b79497834031431043bab4a9b3a9b3a7b765b39487a375a3a89340314310) = box12134_15_gram186_run0 :=
  box12134_15_gram186_run0_eq

def box12134_15_gram186 : Tree 12 := .close 24 0x304143bab3a9b3a793a4a394431043bab3a7b79497834031431043bab4a9b3a9b3a7b765b39487a375a3a89340314310
private theorem box12134_15_gram186_checked : box12134_15_gram186.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram184_right = true :=
  Tree.checkToFrom_close_eq box12134_15_gram186_run (by decide +kernel)

def box12134_15_gram184 : Tree 12 := .split 4 0x40314310403143a9 9 10 (97309804089540) box12134_15_gram185 box12134_15_gram186
private theorem box12134_15_gram184_checked : box12134_15_gram184.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram183_left = true :=
  Tree.checkToFrom_split_eq box12134_15_gram184_run box12134_15_gram184_left_eq box12134_15_gram184_right_eq box12134_15_gram185_checked box12134_15_gram186_checked

private def box12134_15_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram183_right.bind (run row12134Orientation.signs 2 0xb3a78193))).map Grid.toRows)
private def box12134_15_gram187_run0 : Option (Grid 12) := box12134_15_gram187_run0Rows.map Grid.ofRows
private theorem box12134_15_gram187_run0_eq : (box12134_15_gram183_right.bind (run row12134Orientation.signs 2 0xb3a78193)) = box12134_15_gram187_run0 := by decide +kernel

private theorem box12134_15_gram187_run : box12134_15_gram183_right.bind (run row12134Orientation.signs 2 0xb3a78193) = box12134_15_gram187_run0 :=
  box12134_15_gram187_run0_eq

private def box12134_15_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram187_run0 0 0 9 10 (97309804089540) false).map Grid.toRows)
private def box12134_15_gram187_left : Option (Grid 12) := box12134_15_gram187_leftRows.map Grid.ofRows
private theorem box12134_15_gram187_left_eq : splitChild? row12134Orientation.signs box12134_15_gram187_run0 0 0 9 10 (97309804089540) false = box12134_15_gram187_left := by decide +kernel

private def box12134_15_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram187_run0 0 0 9 10 (97309804089540) true).map Grid.toRows)
private def box12134_15_gram187_right : Option (Grid 12) := box12134_15_gram187_rightRows.map Grid.ofRows
private theorem box12134_15_gram187_right_eq : splitChild? row12134Orientation.signs box12134_15_gram187_run0 0 0 9 10 (97309804089540) true = box12134_15_gram187_right := by decide +kernel

private def box12134_15_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram187_left.bind (run row12134Orientation.signs 32 0xb0a9a0b490b4b0a490a4a073b062704260324271b23132402130b3a7b1a4b794a194b2a372a3978374834231403142a0849087403240a13021304310a09487a390a38493a07391434231403142a021a0a8903240a13021304310421070a9b3a790a4b794a09490a39783a0738043403142a087403240213043104210a09470848493a073904340313240431042107093a0439043904140314310b39442a397834031b4a943a987a3a893))).map Grid.toRows)
private def box12134_15_gram188_run0 : Option (Grid 12) := box12134_15_gram188_run0Rows.map Grid.ofRows
private theorem box12134_15_gram188_run0_eq : (box12134_15_gram187_left.bind (run row12134Orientation.signs 32 0xb0a9a0b490b4b0a490a4a073b062704260324271b23132402130b3a7b1a4b794a194b2a372a3978374834231403142a0849087403240a13021304310a09487a390a38493a07391434231403142a021a0a8903240a13021304310421070a9b3a790a4b794a09490a39783a0738043403142a087403240213043104210a09470848493a073904340313240431042107093a0439043904140314310b39442a397834031b4a943a987a3a893)) = box12134_15_gram188_run0 := by decide +kernel

private def box12134_15_gram188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram188_run0.bind (run row12134Orientation.signs 32 0xb0a9a0b490b4b0a490a4a073b062704260324271b23132402130b3a7b1a4b794a194b2a372a3978374834231403142a0849087403240a13021304310a09487a390a38493a07391434231403142a021a0a8903240a13021304310421070a9b3a790a4b794a09490a39783))).map Grid.toRows)
private def box12134_15_gram188_run32 : Option (Grid 12) := box12134_15_gram188_run32Rows.map Grid.ofRows
private theorem box12134_15_gram188_run32_eq : (box12134_15_gram188_run0.bind (run row12134Orientation.signs 32 0xb0a9a0b490b4b0a490a4a073b062704260324271b23132402130b3a7b1a4b794a194b2a372a3978374834231403142a0849087403240a13021304310a09487a390a38493a07391434231403142a021a0a8903240a13021304310421070a9b3a790a4b794a09490a39783)) = box12134_15_gram188_run32 := by decide +kernel

private def box12134_15_gram188_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram188_run32.bind (run row12134Orientation.signs 21 0xb0a9a0b490b4b0a490a4a073b062704260324271b23132402130b3a7b1a4b794a194b2a372a397837483))).map Grid.toRows)
private def box12134_15_gram188_run64 : Option (Grid 12) := box12134_15_gram188_run64Rows.map Grid.ofRows
private theorem box12134_15_gram188_run64_eq : (box12134_15_gram188_run32.bind (run row12134Orientation.signs 21 0xb0a9a0b490b4b0a490a4a073b062704260324271b23132402130b3a7b1a4b794a194b2a372a397837483)) = box12134_15_gram188_run64 := by decide +kernel

private theorem box12134_15_gram188_run : box12134_15_gram187_left.bind (run row12134Orientation.signs 85 0xb0a9a0b490b4b0a490a4a073b062704260324271b23132402130b3a7b1a4b794a194b2a372a3978374834231403142a0849087403240a13021304310a09487a390a38493a07391434231403142a021a0a8903240a13021304310421070a9b3a790a4b794a09490a39783a0738043403142a087403240213043104210a09470848493a073904340313240431042107093a0439043904140314310b39442a397834031b4a943a987a3a893) = box12134_15_gram188_run64 :=
  run_from_eq row12134Orientation.signs 32 53 0xb0a9a0b490b4b0a490a4a073b062704260324271b23132402130b3a7b1a4b794a194b2a372a3978374834231403142a0849087403240a13021304310a09487a390a38493a07391434231403142a021a0a8903240a13021304310421070a9b3a790a4b794a09490a39783a0738043403142a087403240213043104210a09470848493a073904340313240431042107093a0439043904140314310b39442a397834031b4a943a987a3a893 box12134_15_gram188_run0_eq (run_from_eq row12134Orientation.signs 32 21 0xb0a9a0b490b4b0a490a4a073b062704260324271b23132402130b3a7b1a4b794a194b2a372a3978374834231403142a0849087403240a13021304310a09487a390a38493a07391434231403142a021a0a8903240a13021304310421070a9b3a790a4b794a09490a39783 box12134_15_gram188_run32_eq (box12134_15_gram188_run64_eq))

def box12134_15_gram188 : Tree 12 := .close 85 0xb0a9a0b490b4b0a490a4a073b062704260324271b23132402130b3a7b1a4b794a194b2a372a3978374834231403142a0849087403240a13021304310a09487a390a38493a07391434231403142a021a0a8903240a13021304310421070a9b3a790a4b794a09490a39783a0738043403142a087403240213043104210a09470848493a073904340313240431042107093a0439043904140314310b39442a397834031b4a943a987a3a893
private theorem box12134_15_gram188_checked : box12134_15_gram188.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram187_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram188_run (by decide +kernel)

private def box12134_15_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram187_right.bind (run row12134Orientation.signs 29 0xa930a320321090a4a09490a3a073403121a0a130431043bab3a9b394a09470848493a0434031431090a490a3a07370814031b4a943a987a3a893))).map Grid.toRows)
private def box12134_15_gram189_run0 : Option (Grid 12) := box12134_15_gram189_run0Rows.map Grid.ofRows
private theorem box12134_15_gram189_run0_eq : (box12134_15_gram187_right.bind (run row12134Orientation.signs 29 0xa930a320321090a4a09490a3a073403121a0a130431043bab3a9b394a09470848493a0434031431090a490a3a07370814031b4a943a987a3a893)) = box12134_15_gram189_run0 := by decide +kernel

private theorem box12134_15_gram189_run : box12134_15_gram187_right.bind (run row12134Orientation.signs 29 0xa930a320321090a4a09490a3a073403121a0a130431043bab3a9b394a09470848493a0434031431090a490a3a07370814031b4a943a987a3a893) = box12134_15_gram189_run0 :=
  box12134_15_gram189_run0_eq

def box12134_15_gram189 : Tree 12 := .close 29 0xa930a320321090a4a09490a3a073403121a0a130431043bab3a9b394a09470848493a0434031431090a490a3a07370814031b4a943a987a3a893
private theorem box12134_15_gram189_checked : box12134_15_gram189.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram187_right = true :=
  Tree.checkToFrom_close_eq box12134_15_gram189_run (by decide +kernel)

def box12134_15_gram187 : Tree 12 := .split 2 0xb3a78193 9 10 (97309804089540) box12134_15_gram188 box12134_15_gram189
private theorem box12134_15_gram187_checked : box12134_15_gram187.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram183_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram187_run box12134_15_gram187_left_eq box12134_15_gram187_right_eq box12134_15_gram188_checked box12134_15_gram189_checked

def box12134_15_gram183 : Tree 12 := .split 0 0x0 3 9 (142265425513499) box12134_15_gram184 box12134_15_gram187
private theorem box12134_15_gram183_checked : box12134_15_gram183.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram182_left = true :=
  Tree.checkToFrom_split_eq box12134_15_gram183_run box12134_15_gram183_left_eq box12134_15_gram183_right_eq box12134_15_gram184_checked box12134_15_gram187_checked

private theorem box12134_15_gram190_run : box12134_15_gram182_right.bind (run row12134Orientation.signs 0 0x0) = box12134_15_gram182_right :=
  run_from_zero row12134Orientation.signs 0 box12134_15_gram182_right

private def box12134_15_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram182_right 0 0 3 9 (142265425513499) false).map Grid.toRows)
private def box12134_15_gram190_left : Option (Grid 12) := box12134_15_gram190_leftRows.map Grid.ofRows
private theorem box12134_15_gram190_left_eq : splitChild? row12134Orientation.signs box12134_15_gram182_right 0 0 3 9 (142265425513499) false = box12134_15_gram190_left := by decide +kernel

private def box12134_15_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram182_right 0 0 3 9 (142265425513499) true).map Grid.toRows)
private def box12134_15_gram190_right : Option (Grid 12) := box12134_15_gram190_rightRows.map Grid.ofRows
private theorem box12134_15_gram190_right_eq : splitChild? row12134Orientation.signs box12134_15_gram182_right 0 0 3 9 (142265425513499) true = box12134_15_gram190_right := by decide +kernel

private def box12134_15_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram190_left.bind (run row12134Orientation.signs 17 0x93a44310403143bab3a9b3a7a39443104031431040314310b39440314310403143a9))).map Grid.toRows)
private def box12134_15_gram191_run0 : Option (Grid 12) := box12134_15_gram191_run0Rows.map Grid.ofRows
private theorem box12134_15_gram191_run0_eq : (box12134_15_gram190_left.bind (run row12134Orientation.signs 17 0x93a44310403143bab3a9b3a7a39443104031431040314310b39440314310403143a9)) = box12134_15_gram191_run0 := by decide +kernel

private theorem box12134_15_gram191_run : box12134_15_gram190_left.bind (run row12134Orientation.signs 17 0x93a44310403143bab3a9b3a7a39443104031431040314310b39440314310403143a9) = box12134_15_gram191_run0 :=
  box12134_15_gram191_run0_eq

def box12134_15_gram191 : Tree 12 := .close 17 0x93a44310403143bab3a9b3a7a39443104031431040314310b39440314310403143a9
private theorem box12134_15_gram191_checked : box12134_15_gram191.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram190_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram191_run (by decide +kernel)

private theorem box12134_15_gram192_run : box12134_15_gram190_right.bind (run row12134Orientation.signs 0 0x0) = box12134_15_gram190_right :=
  run_from_zero row12134Orientation.signs 0 box12134_15_gram190_right

private def box12134_15_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram190_right 0 0 9 10 (97309804089540) false).map Grid.toRows)
private def box12134_15_gram192_left : Option (Grid 12) := box12134_15_gram192_leftRows.map Grid.ofRows
private theorem box12134_15_gram192_left_eq : splitChild? row12134Orientation.signs box12134_15_gram190_right 0 0 9 10 (97309804089540) false = box12134_15_gram192_left := by decide +kernel

private def box12134_15_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram190_right 0 0 9 10 (97309804089540) true).map Grid.toRows)
private def box12134_15_gram192_right : Option (Grid 12) := box12134_15_gram192_rightRows.map Grid.ofRows
private theorem box12134_15_gram192_right_eq : splitChild? row12134Orientation.signs box12134_15_gram190_right 0 0 9 10 (97309804089540) true = box12134_15_gram192_right := by decide +kernel

private def box12134_15_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram192_left.bind (run row12134Orientation.signs 6 0x304143a993a44310403143a9))).map Grid.toRows)
private def box12134_15_gram193_run0 : Option (Grid 12) := box12134_15_gram193_run0Rows.map Grid.ofRows
private theorem box12134_15_gram193_run0_eq : (box12134_15_gram192_left.bind (run row12134Orientation.signs 6 0x304143a993a44310403143a9)) = box12134_15_gram193_run0 := by decide +kernel

private theorem box12134_15_gram193_run : box12134_15_gram192_left.bind (run row12134Orientation.signs 6 0x304143a993a44310403143a9) = box12134_15_gram193_run0 :=
  box12134_15_gram193_run0_eq

def box12134_15_gram193 : Tree 12 := .close 6 0x304143a993a44310403143a9
private theorem box12134_15_gram193_checked : box12134_15_gram193.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram192_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram193_run (by decide +kernel)

private def box12134_15_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram192_right.bind (run row12134Orientation.signs 2 0x304143a9))).map Grid.toRows)
private def box12134_15_gram194_run0 : Option (Grid 12) := box12134_15_gram194_run0Rows.map Grid.ofRows
private theorem box12134_15_gram194_run0_eq : (box12134_15_gram192_right.bind (run row12134Orientation.signs 2 0x304143a9)) = box12134_15_gram194_run0 := by decide +kernel

private theorem box12134_15_gram194_run : box12134_15_gram192_right.bind (run row12134Orientation.signs 2 0x304143a9) = box12134_15_gram194_run0 :=
  box12134_15_gram194_run0_eq

def box12134_15_gram194 : Tree 12 := .close 2 0x304143a9
private theorem box12134_15_gram194_checked : box12134_15_gram194.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram192_right = true :=
  Tree.checkToFrom_close_eq box12134_15_gram194_run (by decide +kernel)

def box12134_15_gram192 : Tree 12 := .split 0 0x0 9 10 (97309804089540) box12134_15_gram193 box12134_15_gram194
private theorem box12134_15_gram192_checked : box12134_15_gram192.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram190_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram192_run box12134_15_gram192_left_eq box12134_15_gram192_right_eq box12134_15_gram193_checked box12134_15_gram194_checked

def box12134_15_gram190 : Tree 12 := .split 0 0x0 3 9 (142265425513499) box12134_15_gram191 box12134_15_gram192
private theorem box12134_15_gram190_checked : box12134_15_gram190.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram182_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram190_run box12134_15_gram190_left_eq box12134_15_gram190_right_eq box12134_15_gram191_checked box12134_15_gram192_checked

def box12134_15_gram182 : Tree 12 := .split 1 0xb4a9 3 10 (-52354182665582) box12134_15_gram183 box12134_15_gram190
private theorem box12134_15_gram182_checked : box12134_15_gram182.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram180_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram182_run box12134_15_gram182_left_eq box12134_15_gram182_right_eq box12134_15_gram183_checked box12134_15_gram190_checked

def box12134_15_gram180 : Tree 12 := .split 0 0x0 9 10 (74831993377561) box12134_15_gram181 box12134_15_gram182
private theorem box12134_15_gram180_checked : box12134_15_gram180.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram158_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram180_run box12134_15_gram180_left_eq box12134_15_gram180_right_eq box12134_15_gram181_checked box12134_15_gram182_checked

def box12134_15_gram158 : Tree 12 := .split 0 0x0 3 10 (-74831993377562) box12134_15_gram159 box12134_15_gram180
theorem box12134_15_gram158_checked : box12134_15_gram158.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram157_left = true :=
  Tree.checkToFrom_split_eq box12134_15_gram158_run box12134_15_gram158_left_eq box12134_15_gram158_right_eq box12134_15_gram159_checked box12134_15_gram180_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
