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
private theorem box12134_15_gram74_run : box12134_15_gram60_right.bind (run row12134Orientation.signs 0 0x0) = box12134_15_gram60_right :=
  run_from_zero row12134Orientation.signs 0 box12134_15_gram60_right

private def box12134_15_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram60_right 0 0 9 10 (74831993377561) false).map Grid.toRows)
private def box12134_15_gram74_left : Option (Grid 12) := box12134_15_gram74_leftRows.map Grid.ofRows
private theorem box12134_15_gram74_left_eq : splitChild? row12134Orientation.signs box12134_15_gram60_right 0 0 9 10 (74831993377561) false = box12134_15_gram74_left := by decide +kernel

private def box12134_15_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram60_right 0 0 9 10 (74831993377561) true).map Grid.toRows)
private def box12134_15_gram74_right : Option (Grid 12) := box12134_15_gram74_rightRows.map Grid.ofRows
private theorem box12134_15_gram74_right_eq : splitChild? row12134Orientation.signs box12134_15_gram60_right 0 0 9 10 (74831993377561) true = box12134_15_gram74_right := by decide +kernel

private def box12134_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram74_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_15_gram75_run0 : Option (Grid 12) := box12134_15_gram75_run0Rows.map Grid.ofRows
private theorem box12134_15_gram75_run0_eq : (box12134_15_gram74_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_15_gram75_run0 := by decide +kernel

private theorem box12134_15_gram75_run : box12134_15_gram74_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_15_gram75_run0 :=
  box12134_15_gram75_run0_eq

def box12134_15_gram75 : Tree 12 := .close 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_15_gram75_checked : box12134_15_gram75.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram74_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram75_run (by decide +kernel)

private def box12134_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram74_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_15_gram76_run0 : Option (Grid 12) := box12134_15_gram76_run0Rows.map Grid.ofRows
private theorem box12134_15_gram76_run0_eq : (box12134_15_gram74_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_15_gram76_run0 := by decide +kernel

private theorem box12134_15_gram76_run : box12134_15_gram74_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_15_gram76_run0 :=
  box12134_15_gram76_run0_eq

private def box12134_15_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram76_run0 0 0 3 10 (-52354182665582) false).map Grid.toRows)
private def box12134_15_gram76_left : Option (Grid 12) := box12134_15_gram76_leftRows.map Grid.ofRows
private theorem box12134_15_gram76_left_eq : splitChild? row12134Orientation.signs box12134_15_gram76_run0 0 0 3 10 (-52354182665582) false = box12134_15_gram76_left := by decide +kernel

private def box12134_15_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram76_run0 0 0 3 10 (-52354182665582) true).map Grid.toRows)
private def box12134_15_gram76_right : Option (Grid 12) := box12134_15_gram76_rightRows.map Grid.ofRows
private theorem box12134_15_gram76_right_eq : splitChild? row12134Orientation.signs box12134_15_gram76_run0 0 0 3 10 (-52354182665582) true = box12134_15_gram76_right := by decide +kernel

private def box12134_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram76_left.bind (run row12134Orientation.signs 4 0x97bab3a7b76575a3))).map Grid.toRows)
private def box12134_15_gram77_run0 : Option (Grid 12) := box12134_15_gram77_run0Rows.map Grid.ofRows
private theorem box12134_15_gram77_run0_eq : (box12134_15_gram76_left.bind (run row12134Orientation.signs 4 0x97bab3a7b76575a3)) = box12134_15_gram77_run0 := by decide +kernel

private theorem box12134_15_gram77_run : box12134_15_gram76_left.bind (run row12134Orientation.signs 4 0x97bab3a7b76575a3) = box12134_15_gram77_run0 :=
  box12134_15_gram77_run0_eq

private def box12134_15_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram77_run0 0 0 3 9 (97309804089540) false).map Grid.toRows)
private def box12134_15_gram77_left : Option (Grid 12) := box12134_15_gram77_leftRows.map Grid.ofRows
private theorem box12134_15_gram77_left_eq : splitChild? row12134Orientation.signs box12134_15_gram77_run0 0 0 3 9 (97309804089540) false = box12134_15_gram77_left := by decide +kernel

private def box12134_15_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram77_run0 0 0 3 9 (97309804089540) true).map Grid.toRows)
private def box12134_15_gram77_right : Option (Grid 12) := box12134_15_gram77_rightRows.map Grid.ofRows
private theorem box12134_15_gram77_right_eq : splitChild? row12134Orientation.signs box12134_15_gram77_run0 0 0 3 9 (97309804089540) true = box12134_15_gram77_right := by decide +kernel

private def box12134_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram77_left.bind (run row12134Orientation.signs 20 0xa3b9b3a7b794b4934310a3b9b3a9b3944031431043b9b3a7b7949783403143b943a9b39487a3a893))).map Grid.toRows)
private def box12134_15_gram78_run0 : Option (Grid 12) := box12134_15_gram78_run0Rows.map Grid.ofRows
private theorem box12134_15_gram78_run0_eq : (box12134_15_gram77_left.bind (run row12134Orientation.signs 20 0xa3b9b3a7b794b4934310a3b9b3a9b3944031431043b9b3a7b7949783403143b943a9b39487a3a893)) = box12134_15_gram78_run0 := by decide +kernel

private theorem box12134_15_gram78_run : box12134_15_gram77_left.bind (run row12134Orientation.signs 20 0xa3b9b3a7b794b4934310a3b9b3a9b3944031431043b9b3a7b7949783403143b943a9b39487a3a893) = box12134_15_gram78_run0 :=
  box12134_15_gram78_run0_eq

def box12134_15_gram78 : Tree 12 := .close 20 0xa3b9b3a7b794b4934310a3b9b3a9b3944031431043b9b3a7b7949783403143b943a9b39487a3a893
private theorem box12134_15_gram78_checked : box12134_15_gram78.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram77_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram78_run (by decide +kernel)

private def box12134_15_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram77_right.bind (run row12134Orientation.signs 32 0x97ba43bab3a7b794b394b194a274917472a39783914342314031874032402130431042314031324021304310421043bab3a7b794b39442a384939783a073804340318740324021304310421043bab3a7b765b39475a342a384938043708140318740534032404310421043ba53985098b3a7b765b394708475a342a384938193903140315340431043ba95b85398b3a7b7659174b8a375a39143504340315340431043bab3a995b85398b3a7b765b394b8a375a34031431043ba95b85398b394b8a34031431043ba95b8b3a7b765b39475a34031431053984031431097834031b8a943a953a887a3a893))).map Grid.toRows)
private def box12134_15_gram79_run0 : Option (Grid 12) := box12134_15_gram79_run0Rows.map Grid.ofRows
private theorem box12134_15_gram79_run0_eq : (box12134_15_gram77_right.bind (run row12134Orientation.signs 32 0x97ba43bab3a7b794b394b194a274917472a39783914342314031874032402130431042314031324021304310421043bab3a7b794b39442a384939783a073804340318740324021304310421043bab3a7b765b39475a342a384938043708140318740534032404310421043ba53985098b3a7b765b394708475a342a384938193903140315340431043ba95b85398b3a7b7659174b8a375a39143504340315340431043bab3a995b85398b3a7b765b394b8a375a34031431043ba95b85398b394b8a34031431043ba95b8b3a7b765b39475a34031431053984031431097834031b8a943a953a887a3a893)) = box12134_15_gram79_run0 := by decide +kernel

private def box12134_15_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram79_run0.bind (run row12134Orientation.signs 32 0x97ba43bab3a7b794b394b194a274917472a39783914342314031874032402130431042314031324021304310421043bab3a7b794b39442a384939783a073804340318740324021304310421043bab3a7b765b39475a342a384938043708140318740534032404310421043ba53985098b3a7b765b394708475a342a384938193903140315340431043ba95b85398b3a7b7659174b8a375a39143504340315340431043bab3a995b85398))).map Grid.toRows)
private def box12134_15_gram79_run32 : Option (Grid 12) := box12134_15_gram79_run32Rows.map Grid.ofRows
private theorem box12134_15_gram79_run32_eq : (box12134_15_gram79_run0.bind (run row12134Orientation.signs 32 0x97ba43bab3a7b794b394b194a274917472a39783914342314031874032402130431042314031324021304310421043bab3a7b794b39442a384939783a073804340318740324021304310421043bab3a7b765b39475a342a384938043708140318740534032404310421043ba53985098b3a7b765b394708475a342a384938193903140315340431043ba95b85398b3a7b7659174b8a375a39143504340315340431043bab3a995b85398)) = box12134_15_gram79_run32 := by decide +kernel

private def box12134_15_gram79_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram79_run32.bind (run row12134Orientation.signs 32 0x97ba43bab3a7b794b394b194a274917472a39783914342314031874032402130431042314031324021304310421043bab3a7b794b39442a384939783a073804340318740324021304310421043bab3a7b765b39475a342a3849380437081403187405340324043104210))).map Grid.toRows)
private def box12134_15_gram79_run64 : Option (Grid 12) := box12134_15_gram79_run64Rows.map Grid.ofRows
private theorem box12134_15_gram79_run64_eq : (box12134_15_gram79_run32.bind (run row12134Orientation.signs 32 0x97ba43bab3a7b794b394b194a274917472a39783914342314031874032402130431042314031324021304310421043bab3a7b794b39442a384939783a073804340318740324021304310421043bab3a7b765b39475a342a3849380437081403187405340324043104210)) = box12134_15_gram79_run64 := by decide +kernel

private def box12134_15_gram79_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram79_run64.bind (run row12134Orientation.signs 21 0x97ba43bab3a7b794b394b194a274917472a3978391434231403187403240213043104231403132402130))).map Grid.toRows)
private def box12134_15_gram79_run96 : Option (Grid 12) := box12134_15_gram79_run96Rows.map Grid.ofRows
private theorem box12134_15_gram79_run96_eq : (box12134_15_gram79_run64.bind (run row12134Orientation.signs 21 0x97ba43bab3a7b794b394b194a274917472a3978391434231403187403240213043104231403132402130)) = box12134_15_gram79_run96 := by decide +kernel

private theorem box12134_15_gram79_run : box12134_15_gram77_right.bind (run row12134Orientation.signs 117 0x97ba43bab3a7b794b394b194a274917472a39783914342314031874032402130431042314031324021304310421043bab3a7b794b39442a384939783a073804340318740324021304310421043bab3a7b765b39475a342a384938043708140318740534032404310421043ba53985098b3a7b765b394708475a342a384938193903140315340431043ba95b85398b3a7b7659174b8a375a39143504340315340431043bab3a995b85398b3a7b765b394b8a375a34031431043ba95b85398b394b8a34031431043ba95b8b3a7b765b39475a34031431053984031431097834031b8a943a953a887a3a893) = box12134_15_gram79_run96 :=
  run_from_eq row12134Orientation.signs 32 85 0x97ba43bab3a7b794b394b194a274917472a39783914342314031874032402130431042314031324021304310421043bab3a7b794b39442a384939783a073804340318740324021304310421043bab3a7b765b39475a342a384938043708140318740534032404310421043ba53985098b3a7b765b394708475a342a384938193903140315340431043ba95b85398b3a7b7659174b8a375a39143504340315340431043bab3a995b85398b3a7b765b394b8a375a34031431043ba95b85398b394b8a34031431043ba95b8b3a7b765b39475a34031431053984031431097834031b8a943a953a887a3a893 box12134_15_gram79_run0_eq (run_from_eq row12134Orientation.signs 32 53 0x97ba43bab3a7b794b394b194a274917472a39783914342314031874032402130431042314031324021304310421043bab3a7b794b39442a384939783a073804340318740324021304310421043bab3a7b765b39475a342a384938043708140318740534032404310421043ba53985098b3a7b765b394708475a342a384938193903140315340431043ba95b85398b3a7b7659174b8a375a39143504340315340431043bab3a995b85398 box12134_15_gram79_run32_eq (run_from_eq row12134Orientation.signs 32 21 0x97ba43bab3a7b794b394b194a274917472a39783914342314031874032402130431042314031324021304310421043bab3a7b794b39442a384939783a073804340318740324021304310421043bab3a7b765b39475a342a3849380437081403187405340324043104210 box12134_15_gram79_run64_eq (box12134_15_gram79_run96_eq)))

private def box12134_15_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram79_run96 0 0 9 10 (97309804089540) false).map Grid.toRows)
private def box12134_15_gram79_left : Option (Grid 12) := box12134_15_gram79_leftRows.map Grid.ofRows
private theorem box12134_15_gram79_left_eq : splitChild? row12134Orientation.signs box12134_15_gram79_run96 0 0 9 10 (97309804089540) false = box12134_15_gram79_left := by decide +kernel

private def box12134_15_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram79_run96 0 0 9 10 (97309804089540) true).map Grid.toRows)
private def box12134_15_gram79_right : Option (Grid 12) := box12134_15_gram79_rightRows.map Grid.ofRows
private theorem box12134_15_gram79_right_eq : splitChild? row12134Orientation.signs box12134_15_gram79_run96 0 0 9 10 (97309804089540) true = box12134_15_gram79_right := by decide +kernel

private def box12134_15_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram79_left.bind (run row12134Orientation.signs 32 0xb0626032b23132402130431043bab3a7429772b6b27697a4b0a4b794b394b194a0949274917497a3b4a372a342a3b4939143a043904374a2b231923142314031324021304310))).map Grid.toRows)
private def box12134_15_gram80_run0 : Option (Grid 12) := box12134_15_gram80_run0Rows.map Grid.ofRows
private theorem box12134_15_gram80_run0_eq : (box12134_15_gram79_left.bind (run row12134Orientation.signs 32 0xb0626032b23132402130431043bab3a7429772b6b27697a4b0a4b794b394b194a0949274917497a3b4a372a342a3b4939143a043904374a2b231923142314031324021304310)) = box12134_15_gram80_run0 := by decide +kernel

private def box12134_15_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram80_run0.bind (run row12134Orientation.signs 3 0xb0626032b231))).map Grid.toRows)
private def box12134_15_gram80_run32 : Option (Grid 12) := box12134_15_gram80_run32Rows.map Grid.ofRows
private theorem box12134_15_gram80_run32_eq : (box12134_15_gram80_run0.bind (run row12134Orientation.signs 3 0xb0626032b231)) = box12134_15_gram80_run32 := by decide +kernel

private theorem box12134_15_gram80_run : box12134_15_gram79_left.bind (run row12134Orientation.signs 35 0xb0626032b23132402130431043bab3a7429772b6b27697a4b0a4b794b394b194a0949274917497a3b4a372a342a3b4939143a043904374a2b231923142314031324021304310) = box12134_15_gram80_run32 :=
  run_from_eq row12134Orientation.signs 32 3 0xb0626032b23132402130431043bab3a7429772b6b27697a4b0a4b794b394b194a0949274917497a3b4a372a342a3b4939143a043904374a2b231923142314031324021304310 box12134_15_gram80_run0_eq (box12134_15_gram80_run32_eq)

def box12134_15_gram80 : Tree 12 := .close 35 0xb0626032b23132402130431043bab3a7429772b6b27697a4b0a4b794b394b194a0949274917497a3b4a372a342a3b4939143a043904374a2b231923142314031324021304310
private theorem box12134_15_gram80_checked : box12134_15_gram80.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram79_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram80_run (by decide +kernel)

private def box12134_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram79_right.bind (run row12134Orientation.signs 11 0xb3a9b3a793a4b794a394b4a3b49374a2423121304310))).map Grid.toRows)
private def box12134_15_gram81_run0 : Option (Grid 12) := box12134_15_gram81_run0Rows.map Grid.ofRows
private theorem box12134_15_gram81_run0_eq : (box12134_15_gram79_right.bind (run row12134Orientation.signs 11 0xb3a9b3a793a4b794a394b4a3b49374a2423121304310)) = box12134_15_gram81_run0 := by decide +kernel

private theorem box12134_15_gram81_run : box12134_15_gram79_right.bind (run row12134Orientation.signs 11 0xb3a9b3a793a4b794a394b4a3b49374a2423121304310) = box12134_15_gram81_run0 :=
  box12134_15_gram81_run0_eq

def box12134_15_gram81 : Tree 12 := .close 11 0xb3a9b3a793a4b794a394b4a3b49374a2423121304310
private theorem box12134_15_gram81_checked : box12134_15_gram81.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram79_right = true :=
  Tree.checkToFrom_close_eq box12134_15_gram81_run (by decide +kernel)

def box12134_15_gram79 : Tree 12 := .split 117 0x97ba43bab3a7b794b394b194a274917472a39783914342314031874032402130431042314031324021304310421043bab3a7b794b39442a384939783a073804340318740324021304310421043bab3a7b765b39475a342a384938043708140318740534032404310421043ba53985098b3a7b765b394708475a342a384938193903140315340431043ba95b85398b3a7b7659174b8a375a39143504340315340431043bab3a995b85398b3a7b765b394b8a375a34031431043ba95b85398b394b8a34031431043ba95b8b3a7b765b39475a34031431053984031431097834031b8a943a953a887a3a893 9 10 (97309804089540) box12134_15_gram80 box12134_15_gram81
private theorem box12134_15_gram79_checked : box12134_15_gram79.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram77_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram79_run box12134_15_gram79_left_eq box12134_15_gram79_right_eq box12134_15_gram80_checked box12134_15_gram81_checked

def box12134_15_gram77 : Tree 12 := .split 4 0x97bab3a7b76575a3 3 9 (97309804089540) box12134_15_gram78 box12134_15_gram79
private theorem box12134_15_gram77_checked : box12134_15_gram77.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram76_left = true :=
  Tree.checkToFrom_split_eq box12134_15_gram77_run box12134_15_gram77_left_eq box12134_15_gram77_right_eq box12134_15_gram78_checked box12134_15_gram79_checked

private def box12134_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram76_right.bind (run row12134Orientation.signs 5 0xb3944310403143a9b3a7))).map Grid.toRows)
private def box12134_15_gram82_run0 : Option (Grid 12) := box12134_15_gram82_run0Rows.map Grid.ofRows
private theorem box12134_15_gram82_run0_eq : (box12134_15_gram76_right.bind (run row12134Orientation.signs 5 0xb3944310403143a9b3a7)) = box12134_15_gram82_run0 := by decide +kernel

private theorem box12134_15_gram82_run : box12134_15_gram76_right.bind (run row12134Orientation.signs 5 0xb3944310403143a9b3a7) = box12134_15_gram82_run0 :=
  box12134_15_gram82_run0_eq

private def box12134_15_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram82_run0 0 0 3 9 (97309804089540) false).map Grid.toRows)
private def box12134_15_gram82_left : Option (Grid 12) := box12134_15_gram82_leftRows.map Grid.ofRows
private theorem box12134_15_gram82_left_eq : splitChild? row12134Orientation.signs box12134_15_gram82_run0 0 0 3 9 (97309804089540) false = box12134_15_gram82_left := by decide +kernel

private def box12134_15_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram82_run0 0 0 3 9 (97309804089540) true).map Grid.toRows)
private def box12134_15_gram82_right : Option (Grid 12) := box12134_15_gram82_rightRows.map Grid.ofRows
private theorem box12134_15_gram82_right_eq : splitChild? row12134Orientation.signs box12134_15_gram82_run0 0 0 3 9 (97309804089540) true = box12134_15_gram82_right := by decide +kernel

private def box12134_15_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram82_left.bind (run row12134Orientation.signs 10 0x4031431040314310403143bab3a9b765b39475a3))).map Grid.toRows)
private def box12134_15_gram83_run0 : Option (Grid 12) := box12134_15_gram83_run0Rows.map Grid.ofRows
private theorem box12134_15_gram83_run0_eq : (box12134_15_gram82_left.bind (run row12134Orientation.signs 10 0x4031431040314310403143bab3a9b765b39475a3)) = box12134_15_gram83_run0 := by decide +kernel

private theorem box12134_15_gram83_run : box12134_15_gram82_left.bind (run row12134Orientation.signs 10 0x4031431040314310403143bab3a9b765b39475a3) = box12134_15_gram83_run0 :=
  box12134_15_gram83_run0_eq

private def box12134_15_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram83_run0 0 0 9 10 (97309804089540) false).map Grid.toRows)
private def box12134_15_gram83_left : Option (Grid 12) := box12134_15_gram83_leftRows.map Grid.ofRows
private theorem box12134_15_gram83_left_eq : splitChild? row12134Orientation.signs box12134_15_gram83_run0 0 0 9 10 (97309804089540) false = box12134_15_gram83_left := by decide +kernel

private def box12134_15_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram83_run0 0 0 9 10 (97309804089540) true).map Grid.toRows)
private def box12134_15_gram83_right : Option (Grid 12) := box12134_15_gram83_rightRows.map Grid.ofRows
private theorem box12134_15_gram83_right_eq : splitChild? row12134Orientation.signs box12134_15_gram83_run0 0 0 9 10 (97309804089540) true = box12134_15_gram83_right := by decide +kernel

private def box12134_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram83_left.bind (run row12134Orientation.signs 20 0x95b890a4b394b8a3a0434310b39440314310a04140314310a19391434031431040314310b4a943a9))).map Grid.toRows)
private def box12134_15_gram84_run0 : Option (Grid 12) := box12134_15_gram84_run0Rows.map Grid.ofRows
private theorem box12134_15_gram84_run0_eq : (box12134_15_gram83_left.bind (run row12134Orientation.signs 20 0x95b890a4b394b8a3a0434310b39440314310a04140314310a19391434031431040314310b4a943a9)) = box12134_15_gram84_run0 := by decide +kernel

private theorem box12134_15_gram84_run : box12134_15_gram83_left.bind (run row12134Orientation.signs 20 0x95b890a4b394b8a3a0434310b39440314310a04140314310a19391434031431040314310b4a943a9) = box12134_15_gram84_run0 :=
  box12134_15_gram84_run0_eq

private def box12134_15_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram84_run0 0 0 3 10 (-41115277309592) false).map Grid.toRows)
private def box12134_15_gram84_left : Option (Grid 12) := box12134_15_gram84_leftRows.map Grid.ofRows
private theorem box12134_15_gram84_left_eq : splitChild? row12134Orientation.signs box12134_15_gram84_run0 0 0 3 10 (-41115277309592) false = box12134_15_gram84_left := by decide +kernel

private def box12134_15_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram84_run0 0 0 3 10 (-41115277309592) true).map Grid.toRows)
private def box12134_15_gram84_right : Option (Grid 12) := box12134_15_gram84_rightRows.map Grid.ofRows
private theorem box12134_15_gram84_right_eq : splitChild? row12134Orientation.signs box12134_15_gram84_run0 0 0 3 10 (-41115277309592) true = box12134_15_gram84_right := by decide +kernel

private def box12134_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram84_left.bind (run row12134Orientation.signs 4 0x304143bab3a7b7a3))).map Grid.toRows)
private def box12134_15_gram85_run0 : Option (Grid 12) := box12134_15_gram85_run0Rows.map Grid.ofRows
private theorem box12134_15_gram85_run0_eq : (box12134_15_gram84_left.bind (run row12134Orientation.signs 4 0x304143bab3a7b7a3)) = box12134_15_gram85_run0 := by decide +kernel

private theorem box12134_15_gram85_run : box12134_15_gram84_left.bind (run row12134Orientation.signs 4 0x304143bab3a7b7a3) = box12134_15_gram85_run0 :=
  box12134_15_gram85_run0_eq

def box12134_15_gram85 : Tree 12 := .close 4 0x304143bab3a7b7a3
private theorem box12134_15_gram85_checked : box12134_15_gram85.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram84_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram85_run (by decide +kernel)

private def box12134_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram84_right.bind (run row12134Orientation.signs 32 0x80b480a3a8938493a943a043403184b04310b4a943a9b0766095b0a490a4a39465746054b8a375a354a390a380a3a893a943a043704365b2403154a0849095805340431064b943a995b853985098b27696b5b3a493a490a4a094b8a3b7a390a370a3a893a04340319580))).map Grid.toRows)
private def box12134_15_gram86_run0 : Option (Grid 12) := box12134_15_gram86_run0Rows.map Grid.ofRows
private theorem box12134_15_gram86_run0_eq : (box12134_15_gram84_right.bind (run row12134Orientation.signs 32 0x80b480a3a8938493a943a043403184b04310b4a943a9b0766095b0a490a4a39465746054b8a375a354a390a380a3a893a943a043704365b2403154a0849095805340431064b943a995b853985098b27696b5b3a493a490a4a094b8a3b7a390a370a3a893a04340319580)) = box12134_15_gram86_run0 := by decide +kernel

private def box12134_15_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram86_run0.bind (run row12134Orientation.signs 21 0x80b480a3a8938493a943a043403184b04310b4a943a9b0766095b0a490a4a39465746054b8a375a354a3))).map Grid.toRows)
private def box12134_15_gram86_run32 : Option (Grid 12) := box12134_15_gram86_run32Rows.map Grid.ofRows
private theorem box12134_15_gram86_run32_eq : (box12134_15_gram86_run0.bind (run row12134Orientation.signs 21 0x80b480a3a8938493a943a043403184b04310b4a943a9b0766095b0a490a4a39465746054b8a375a354a3)) = box12134_15_gram86_run32 := by decide +kernel

private theorem box12134_15_gram86_run : box12134_15_gram84_right.bind (run row12134Orientation.signs 53 0x80b480a3a8938493a943a043403184b04310b4a943a9b0766095b0a490a4a39465746054b8a375a354a390a380a3a893a943a043704365b2403154a0849095805340431064b943a995b853985098b27696b5b3a493a490a4a094b8a3b7a390a370a3a893a04340319580) = box12134_15_gram86_run32 :=
  run_from_eq row12134Orientation.signs 32 21 0x80b480a3a8938493a943a043403184b04310b4a943a9b0766095b0a490a4a39465746054b8a375a354a390a380a3a893a943a043704365b2403154a0849095805340431064b943a995b853985098b27696b5b3a493a490a4a094b8a3b7a390a370a3a893a04340319580 box12134_15_gram86_run0_eq (box12134_15_gram86_run32_eq)

def box12134_15_gram86 : Tree 12 := .close 53 0x80b480a3a8938493a943a043403184b04310b4a943a9b0766095b0a490a4a39465746054b8a375a354a390a380a3a893a943a043704365b2403154a0849095805340431064b943a995b853985098b27696b5b3a493a490a4a094b8a3b7a390a370a3a893a04340319580
private theorem box12134_15_gram86_checked : box12134_15_gram86.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram84_right = true :=
  Tree.checkToFrom_close_eq box12134_15_gram86_run (by decide +kernel)

def box12134_15_gram84 : Tree 12 := .split 20 0x95b890a4b394b8a3a0434310b39440314310a04140314310a19391434031431040314310b4a943a9 3 10 (-41115277309592) box12134_15_gram85 box12134_15_gram86
private theorem box12134_15_gram84_checked : box12134_15_gram84.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram83_left = true :=
  Tree.checkToFrom_split_eq box12134_15_gram84_run box12134_15_gram84_left_eq box12134_15_gram84_right_eq box12134_15_gram85_checked box12134_15_gram86_checked

private def box12134_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram83_right.bind (run row12134Orientation.signs 7 0x304143bab4a9b3a9b3a7a3944310))).map Grid.toRows)
private def box12134_15_gram87_run0 : Option (Grid 12) := box12134_15_gram87_run0Rows.map Grid.ofRows
private theorem box12134_15_gram87_run0_eq : (box12134_15_gram83_right.bind (run row12134Orientation.signs 7 0x304143bab4a9b3a9b3a7a3944310)) = box12134_15_gram87_run0 := by decide +kernel

private theorem box12134_15_gram87_run : box12134_15_gram83_right.bind (run row12134Orientation.signs 7 0x304143bab4a9b3a9b3a7a3944310) = box12134_15_gram87_run0 :=
  box12134_15_gram87_run0_eq

def box12134_15_gram87 : Tree 12 := .close 7 0x304143bab4a9b3a9b3a7a3944310
private theorem box12134_15_gram87_checked : box12134_15_gram87.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram83_right = true :=
  Tree.checkToFrom_close_eq box12134_15_gram87_run (by decide +kernel)

def box12134_15_gram83 : Tree 12 := .split 10 0x4031431040314310403143bab3a9b765b39475a3 9 10 (97309804089540) box12134_15_gram84 box12134_15_gram87
private theorem box12134_15_gram83_checked : box12134_15_gram83.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram82_left = true :=
  Tree.checkToFrom_split_eq box12134_15_gram83_run box12134_15_gram83_left_eq box12134_15_gram83_right_eq box12134_15_gram84_checked box12134_15_gram87_checked

private def box12134_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram82_right.bind (run row12134Orientation.signs 21 0x40314310b76575a3403153404310403143105098904390314031431040314310539840314310403143a9))).map Grid.toRows)
private def box12134_15_gram88_run0 : Option (Grid 12) := box12134_15_gram88_run0Rows.map Grid.ofRows
private theorem box12134_15_gram88_run0_eq : (box12134_15_gram82_right.bind (run row12134Orientation.signs 21 0x40314310b76575a3403153404310403143105098904390314031431040314310539840314310403143a9)) = box12134_15_gram88_run0 := by decide +kernel

private theorem box12134_15_gram88_run : box12134_15_gram82_right.bind (run row12134Orientation.signs 21 0x40314310b76575a3403153404310403143105098904390314031431040314310539840314310403143a9) = box12134_15_gram88_run0 :=
  box12134_15_gram88_run0_eq

private def box12134_15_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram88_run0 0 0 9 10 (97309804089540) false).map Grid.toRows)
private def box12134_15_gram88_left : Option (Grid 12) := box12134_15_gram88_leftRows.map Grid.ofRows
private theorem box12134_15_gram88_left_eq : splitChild? row12134Orientation.signs box12134_15_gram88_run0 0 0 9 10 (97309804089540) false = box12134_15_gram88_left := by decide +kernel

private def box12134_15_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram88_run0 0 0 9 10 (97309804089540) true).map Grid.toRows)
private def box12134_15_gram88_right : Option (Grid 12) := box12134_15_gram88_rightRows.map Grid.ofRows
private theorem box12134_15_gram88_right_eq : splitChild? row12134Orientation.signs box12134_15_gram88_run0 0 0 9 10 (97309804089540) true = box12134_15_gram88_right := by decide +kernel

private def box12134_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram88_left.bind (run row12134Orientation.signs 15 0xb3a7b3a4a394b7a3431043bab3a7b3a493a4b394a39440314310403143a9))).map Grid.toRows)
private def box12134_15_gram89_run0 : Option (Grid 12) := box12134_15_gram89_run0Rows.map Grid.ofRows
private theorem box12134_15_gram89_run0_eq : (box12134_15_gram88_left.bind (run row12134Orientation.signs 15 0xb3a7b3a4a394b7a3431043bab3a7b3a493a4b394a39440314310403143a9)) = box12134_15_gram89_run0 := by decide +kernel

private theorem box12134_15_gram89_run : box12134_15_gram88_left.bind (run row12134Orientation.signs 15 0xb3a7b3a4a394b7a3431043bab3a7b3a493a4b394a39440314310403143a9) = box12134_15_gram89_run0 :=
  box12134_15_gram89_run0_eq

def box12134_15_gram89 : Tree 12 := .close 15 0xb3a7b3a4a394b7a3431043bab3a7b3a493a4b394a39440314310403143a9
private theorem box12134_15_gram89_checked : box12134_15_gram89.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram88_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram89_run (by decide +kernel)

private def box12134_15_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram88_right.bind (run row12134Orientation.signs 6 0xa3b9b3a9b3a793a4a3944310))).map Grid.toRows)
private def box12134_15_gram90_run0 : Option (Grid 12) := box12134_15_gram90_run0Rows.map Grid.ofRows
private theorem box12134_15_gram90_run0_eq : (box12134_15_gram88_right.bind (run row12134Orientation.signs 6 0xa3b9b3a9b3a793a4a3944310)) = box12134_15_gram90_run0 := by decide +kernel

private theorem box12134_15_gram90_run : box12134_15_gram88_right.bind (run row12134Orientation.signs 6 0xa3b9b3a9b3a793a4a3944310) = box12134_15_gram90_run0 :=
  box12134_15_gram90_run0_eq

def box12134_15_gram90 : Tree 12 := .close 6 0xa3b9b3a9b3a793a4a3944310
private theorem box12134_15_gram90_checked : box12134_15_gram90.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram88_right = true :=
  Tree.checkToFrom_close_eq box12134_15_gram90_run (by decide +kernel)

def box12134_15_gram88 : Tree 12 := .split 21 0x40314310b76575a3403153404310403143105098904390314031431040314310539840314310403143a9 9 10 (97309804089540) box12134_15_gram89 box12134_15_gram90
private theorem box12134_15_gram88_checked : box12134_15_gram88.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram82_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram88_run box12134_15_gram88_left_eq box12134_15_gram88_right_eq box12134_15_gram89_checked box12134_15_gram90_checked

def box12134_15_gram82 : Tree 12 := .split 5 0xb3944310403143a9b3a7 3 9 (97309804089540) box12134_15_gram83 box12134_15_gram88
private theorem box12134_15_gram82_checked : box12134_15_gram82.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram76_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram82_run box12134_15_gram82_left_eq box12134_15_gram82_right_eq box12134_15_gram83_checked box12134_15_gram88_checked

def box12134_15_gram76 : Tree 12 := .split 1 0xb4a9 3 10 (-52354182665582) box12134_15_gram77 box12134_15_gram82
private theorem box12134_15_gram76_checked : box12134_15_gram76.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram74_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram76_run box12134_15_gram76_left_eq box12134_15_gram76_right_eq box12134_15_gram77_checked box12134_15_gram82_checked

def box12134_15_gram74 : Tree 12 := .split 0 0x0 9 10 (74831993377561) box12134_15_gram75 box12134_15_gram76
theorem box12134_15_gram74_checked : box12134_15_gram74.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram60_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram74_run box12134_15_gram74_left_eq box12134_15_gram74_right_eq box12134_15_gram75_checked box12134_15_gram76_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
