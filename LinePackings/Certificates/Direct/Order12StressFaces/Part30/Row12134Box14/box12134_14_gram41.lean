module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box14.Bounds

/-! # Gram checks for row 12134 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram40_left.bind (run row12134Orientation.signs 1 0xb394))).map Grid.toRows)
private def box12134_14_gram41_run0 : Option (Grid 12) := box12134_14_gram41_run0Rows.map Grid.ofRows
private theorem box12134_14_gram41_run0_eq : (box12134_14_gram40_left.bind (run row12134Orientation.signs 1 0xb394)) = box12134_14_gram41_run0 := by decide +kernel

private theorem box12134_14_gram41_run : box12134_14_gram40_left.bind (run row12134Orientation.signs 1 0xb394) = box12134_14_gram41_run0 :=
  box12134_14_gram41_run0_eq

private def box12134_14_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram41_run0 0 0 3 10 (-73916127129659) false).map Grid.toRows)
private def box12134_14_gram41_left : Option (Grid 12) := box12134_14_gram41_leftRows.map Grid.ofRows
private theorem box12134_14_gram41_left_eq : splitChild? row12134Orientation.signs box12134_14_gram41_run0 0 0 3 10 (-73916127129659) false = box12134_14_gram41_left := by decide +kernel

private def box12134_14_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram41_run0 0 0 3 10 (-73916127129659) true).map Grid.toRows)
private def box12134_14_gram41_right : Option (Grid 12) := box12134_14_gram41_rightRows.map Grid.ofRows
private theorem box12134_14_gram41_right_eq : splitChild? row12134Orientation.signs box12134_14_gram41_run0 0 0 3 10 (-73916127129659) true = box12134_14_gram41_right := by decide +kernel

private def box12134_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram41_left.bind (run row12134Orientation.signs 2 0x43b9b3a7))).map Grid.toRows)
private def box12134_14_gram42_run0 : Option (Grid 12) := box12134_14_gram42_run0Rows.map Grid.ofRows
private theorem box12134_14_gram42_run0_eq : (box12134_14_gram41_left.bind (run row12134Orientation.signs 2 0x43b9b3a7)) = box12134_14_gram42_run0 := by decide +kernel

private theorem box12134_14_gram42_run : box12134_14_gram41_left.bind (run row12134Orientation.signs 2 0x43b9b3a7) = box12134_14_gram42_run0 :=
  box12134_14_gram42_run0_eq

private def box12134_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram42_run0 0 0 9 10 (73916127129659) false).map Grid.toRows)
private def box12134_14_gram42_left : Option (Grid 12) := box12134_14_gram42_leftRows.map Grid.ofRows
private theorem box12134_14_gram42_left_eq : splitChild? row12134Orientation.signs box12134_14_gram42_run0 0 0 9 10 (73916127129659) false = box12134_14_gram42_left := by decide +kernel

private def box12134_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram42_run0 0 0 9 10 (73916127129659) true).map Grid.toRows)
private def box12134_14_gram42_right : Option (Grid 12) := box12134_14_gram42_rightRows.map Grid.ofRows
private theorem box12134_14_gram42_right_eq : splitChild? row12134Orientation.signs box12134_14_gram42_run0 0 0 9 10 (73916127129659) true = box12134_14_gram42_right := by decide +kernel

private def box12134_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram42_left.bind (run row12134Orientation.signs 23 0xa7939783874093ba84b9a3b9b3a7a9b4b894b79497a387a3a8938493403184b9a3b9b4a9a9b4b394b4a943a997a4))).map Grid.toRows)
private def box12134_14_gram43_run0 : Option (Grid 12) := box12134_14_gram43_run0Rows.map Grid.ofRows
private theorem box12134_14_gram43_run0_eq : (box12134_14_gram42_left.bind (run row12134Orientation.signs 23 0xa7939783874093ba84b9a3b9b3a7a9b4b894b79497a387a3a8938493403184b9a3b9b4a9a9b4b394b4a943a997a4)) = box12134_14_gram43_run0 := by decide +kernel

private theorem box12134_14_gram43_run : box12134_14_gram42_left.bind (run row12134Orientation.signs 23 0xa7939783874093ba84b9a3b9b3a7a9b4b894b79497a387a3a8938493403184b9a3b9b4a9a9b4b394b4a943a997a4) = box12134_14_gram43_run0 :=
  box12134_14_gram43_run0_eq

def box12134_14_gram43 : Tree 12 := .close 23 0xa7939783874093ba84b9a3b9b3a7a9b4b894b79497a387a3a8938493403184b9a3b9b4a9a9b4b394b4a943a997a4
private theorem box12134_14_gram43_checked : box12134_14_gram43.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram42_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram43_run (by decide +kernel)

private def box12134_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram42_right.bind (run row12134Orientation.signs 8 0xb39443104031431040314310403197ba))).map Grid.toRows)
private def box12134_14_gram44_run0 : Option (Grid 12) := box12134_14_gram44_run0Rows.map Grid.ofRows
private theorem box12134_14_gram44_run0_eq : (box12134_14_gram42_right.bind (run row12134Orientation.signs 8 0xb39443104031431040314310403197ba)) = box12134_14_gram44_run0 := by decide +kernel

private theorem box12134_14_gram44_run : box12134_14_gram42_right.bind (run row12134Orientation.signs 8 0xb39443104031431040314310403197ba) = box12134_14_gram44_run0 :=
  box12134_14_gram44_run0_eq

private def box12134_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram44_run0 0 0 3 9 (51347244694184) false).map Grid.toRows)
private def box12134_14_gram44_left : Option (Grid 12) := box12134_14_gram44_leftRows.map Grid.ofRows
private theorem box12134_14_gram44_left_eq : splitChild? row12134Orientation.signs box12134_14_gram44_run0 0 0 3 9 (51347244694184) false = box12134_14_gram44_left := by decide +kernel

private def box12134_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram44_run0 0 0 3 9 (51347244694184) true).map Grid.toRows)
private def box12134_14_gram44_right : Option (Grid 12) := box12134_14_gram44_rightRows.map Grid.ofRows
private theorem box12134_14_gram44_right_eq : splitChild? row12134Orientation.signs box12134_14_gram44_run0 0 0 3 9 (51347244694184) true = box12134_14_gram44_right := by decide +kernel

private def box12134_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram44_left.bind (run row12134Orientation.signs 3 0xa3b9b3a9b394))).map Grid.toRows)
private def box12134_14_gram45_run0 : Option (Grid 12) := box12134_14_gram45_run0Rows.map Grid.ofRows
private theorem box12134_14_gram45_run0_eq : (box12134_14_gram44_left.bind (run row12134Orientation.signs 3 0xa3b9b3a9b394)) = box12134_14_gram45_run0 := by decide +kernel

private theorem box12134_14_gram45_run : box12134_14_gram44_left.bind (run row12134Orientation.signs 3 0xa3b9b3a9b394) = box12134_14_gram45_run0 :=
  box12134_14_gram45_run0_eq

def box12134_14_gram45 : Tree 12 := .close 3 0xa3b9b3a9b394
private theorem box12134_14_gram45_checked : box12134_14_gram45.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram44_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram45_run (by decide +kernel)

private def box12134_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram44_right.bind (run row12134Orientation.signs 12 0xb3a9b3a7b794a9b3b4939783a3b9b3a9b39487a3a893b493))).map Grid.toRows)
private def box12134_14_gram46_run0 : Option (Grid 12) := box12134_14_gram46_run0Rows.map Grid.ofRows
private theorem box12134_14_gram46_run0_eq : (box12134_14_gram44_right.bind (run row12134Orientation.signs 12 0xb3a9b3a7b794a9b3b4939783a3b9b3a9b39487a3a893b493)) = box12134_14_gram46_run0 := by decide +kernel

private theorem box12134_14_gram46_run : box12134_14_gram44_right.bind (run row12134Orientation.signs 12 0xb3a9b3a7b794a9b3b4939783a3b9b3a9b39487a3a893b493) = box12134_14_gram46_run0 :=
  box12134_14_gram46_run0_eq

def box12134_14_gram46 : Tree 12 := .close 12 0xb3a9b3a7b794a9b3b4939783a3b9b3a9b39487a3a893b493
private theorem box12134_14_gram46_checked : box12134_14_gram46.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram44_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram46_run (by decide +kernel)

def box12134_14_gram44 : Tree 12 := .split 8 0xb39443104031431040314310403197ba 3 9 (51347244694184) box12134_14_gram45 box12134_14_gram46
private theorem box12134_14_gram44_checked : box12134_14_gram44.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram42_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram44_run box12134_14_gram44_left_eq box12134_14_gram44_right_eq box12134_14_gram45_checked box12134_14_gram46_checked

def box12134_14_gram42 : Tree 12 := .split 2 0x43b9b3a7 9 10 (73916127129659) box12134_14_gram43 box12134_14_gram44
private theorem box12134_14_gram42_checked : box12134_14_gram42.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram41_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram42_run box12134_14_gram42_left_eq box12134_14_gram42_right_eq box12134_14_gram43_checked box12134_14_gram44_checked

private theorem box12134_14_gram47_run : box12134_14_gram41_right.bind (run row12134Orientation.signs 0 0x0) = box12134_14_gram41_right :=
  run_from_zero row12134Orientation.signs 0 box12134_14_gram41_right

private def box12134_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram41_right 0 0 9 10 (73916127129659) false).map Grid.toRows)
private def box12134_14_gram47_left : Option (Grid 12) := box12134_14_gram47_leftRows.map Grid.ofRows
private theorem box12134_14_gram47_left_eq : splitChild? row12134Orientation.signs box12134_14_gram41_right 0 0 9 10 (73916127129659) false = box12134_14_gram47_left := by decide +kernel

private def box12134_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram41_right 0 0 9 10 (73916127129659) true).map Grid.toRows)
private def box12134_14_gram47_right : Option (Grid 12) := box12134_14_gram47_rightRows.map Grid.ofRows
private theorem box12134_14_gram47_right_eq : splitChild? row12134Orientation.signs box12134_14_gram41_right 0 0 9 10 (73916127129659) true = box12134_14_gram47_right := by decide +kernel

private def box12134_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram47_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_14_gram48_run0 : Option (Grid 12) := box12134_14_gram48_run0Rows.map Grid.ofRows
private theorem box12134_14_gram48_run0_eq : (box12134_14_gram47_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_14_gram48_run0 := by decide +kernel

private theorem box12134_14_gram48_run : box12134_14_gram47_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_14_gram48_run0 :=
  box12134_14_gram48_run0_eq

def box12134_14_gram48 : Tree 12 := .close 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_14_gram48_checked : box12134_14_gram48.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram47_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram48_run (by decide +kernel)

private def box12134_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram47_right.bind (run row12134Orientation.signs 2 0x84b9b4a9))).map Grid.toRows)
private def box12134_14_gram49_run0 : Option (Grid 12) := box12134_14_gram49_run0Rows.map Grid.ofRows
private theorem box12134_14_gram49_run0_eq : (box12134_14_gram47_right.bind (run row12134Orientation.signs 2 0x84b9b4a9)) = box12134_14_gram49_run0 := by decide +kernel

private theorem box12134_14_gram49_run : box12134_14_gram47_right.bind (run row12134Orientation.signs 2 0x84b9b4a9) = box12134_14_gram49_run0 :=
  box12134_14_gram49_run0_eq

private def box12134_14_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram49_run0 0 0 3 9 (51347244694184) false).map Grid.toRows)
private def box12134_14_gram49_left : Option (Grid 12) := box12134_14_gram49_leftRows.map Grid.ofRows
private theorem box12134_14_gram49_left_eq : splitChild? row12134Orientation.signs box12134_14_gram49_run0 0 0 3 9 (51347244694184) false = box12134_14_gram49_left := by decide +kernel

private def box12134_14_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram49_run0 0 0 3 9 (51347244694184) true).map Grid.toRows)
private def box12134_14_gram49_right : Option (Grid 12) := box12134_14_gram49_rightRows.map Grid.ofRows
private theorem box12134_14_gram49_right_eq : splitChild? row12134Orientation.signs box12134_14_gram49_run0 0 0 3 9 (51347244694184) true = box12134_14_gram49_right := by decide +kernel

private def box12134_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram49_left.bind (run row12134Orientation.signs 8 0x4398b39484b953984398b89484938193))).map Grid.toRows)
private def box12134_14_gram50_run0 : Option (Grid 12) := box12134_14_gram50_run0Rows.map Grid.ofRows
private theorem box12134_14_gram50_run0_eq : (box12134_14_gram49_left.bind (run row12134Orientation.signs 8 0x4398b39484b953984398b89484938193)) = box12134_14_gram50_run0 := by decide +kernel

private theorem box12134_14_gram50_run : box12134_14_gram49_left.bind (run row12134Orientation.signs 8 0x4398b39484b953984398b89484938193) = box12134_14_gram50_run0 :=
  box12134_14_gram50_run0_eq

private def box12134_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram50_run0 0 0 3 10 (-51347244694185) false).map Grid.toRows)
private def box12134_14_gram50_left : Option (Grid 12) := box12134_14_gram50_leftRows.map Grid.ofRows
private theorem box12134_14_gram50_left_eq : splitChild? row12134Orientation.signs box12134_14_gram50_run0 0 0 3 10 (-51347244694185) false = box12134_14_gram50_left := by decide +kernel

private def box12134_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram50_run0 0 0 3 10 (-51347244694185) true).map Grid.toRows)
private def box12134_14_gram50_right : Option (Grid 12) := box12134_14_gram50_rightRows.map Grid.ofRows
private theorem box12134_14_gram50_right_eq : splitChild? row12134Orientation.signs box12134_14_gram50_run0 0 0 3 10 (-51347244694185) true = box12134_14_gram50_right := by decide +kernel

private def box12134_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram50_left.bind (run row12134Orientation.signs 2 0xa3b9b3a7))).map Grid.toRows)
private def box12134_14_gram51_run0 : Option (Grid 12) := box12134_14_gram51_run0Rows.map Grid.ofRows
private theorem box12134_14_gram51_run0_eq : (box12134_14_gram50_left.bind (run row12134Orientation.signs 2 0xa3b9b3a7)) = box12134_14_gram51_run0 := by decide +kernel

private theorem box12134_14_gram51_run : box12134_14_gram50_left.bind (run row12134Orientation.signs 2 0xa3b9b3a7) = box12134_14_gram51_run0 :=
  box12134_14_gram51_run0_eq

def box12134_14_gram51 : Tree 12 := .close 2 0xa3b9b3a7
private theorem box12134_14_gram51_checked : box12134_14_gram51.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram50_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram51_run (by decide +kernel)

private def box12134_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram50_right.bind (run row12134Orientation.signs 32 0x327472543254429375834273874374a242713240213084b9439832a5a27421747254b8a3b4a354a384934293719342719231423154802130421097ba53ba84b95398439872a532a5b894b39475a3b4a321939753a253a94340315340213084b995b84398a29772a532a591a4b8a375a3b49384937193a1839753a25381435043923140315340213084b94398a29772a532a591a4b39475a3b493a183a25381435043923140315340213084b9439842a7a29772a532a591a475a3b493a183a2538143403154805340431084b953985098a29772a575a3b493849392719031403153402130431095b872a532a591a4b8a375a3a1835043403197ba43bab3a953a8b3a7b76597a387a375a3a893a983))).map Grid.toRows)
private def box12134_14_gram52_run0 : Option (Grid 12) := box12134_14_gram52_run0Rows.map Grid.ofRows
private theorem box12134_14_gram52_run0_eq : (box12134_14_gram50_right.bind (run row12134Orientation.signs 32 0x327472543254429375834273874374a242713240213084b9439832a5a27421747254b8a3b4a354a384934293719342719231423154802130421097ba53ba84b95398439872a532a5b894b39475a3b4a321939753a253a94340315340213084b995b84398a29772a532a591a4b8a375a3b49384937193a1839753a25381435043923140315340213084b94398a29772a532a591a4b39475a3b493a183a25381435043923140315340213084b9439842a7a29772a532a591a475a3b493a183a2538143403154805340431084b953985098a29772a575a3b493849392719031403153402130431095b872a532a591a4b8a375a3a1835043403197ba43bab3a953a8b3a7b76597a387a375a3a893a983)) = box12134_14_gram52_run0 := by decide +kernel

private def box12134_14_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram52_run0.bind (run row12134Orientation.signs 32 0x327472543254429375834273874374a242713240213084b9439832a5a27421747254b8a3b4a354a384934293719342719231423154802130421097ba53ba84b95398439872a532a5b894b39475a3b4a321939753a253a94340315340213084b995b84398a29772a532a591a4b8a375a3b49384937193a1839753a25381435043923140315340213084b94398a29772a532a591a4b39475a3b493a183a25381435043923140315340213084b9439842a7a29772a532a591a475a3b493a183a2538143403154805340431084b95398))).map Grid.toRows)
private def box12134_14_gram52_run32 : Option (Grid 12) := box12134_14_gram52_run32Rows.map Grid.ofRows
private theorem box12134_14_gram52_run32_eq : (box12134_14_gram52_run0.bind (run row12134Orientation.signs 32 0x327472543254429375834273874374a242713240213084b9439832a5a27421747254b8a3b4a354a384934293719342719231423154802130421097ba53ba84b95398439872a532a5b894b39475a3b4a321939753a253a94340315340213084b995b84398a29772a532a591a4b8a375a3b49384937193a1839753a25381435043923140315340213084b94398a29772a532a591a4b39475a3b493a183a25381435043923140315340213084b9439842a7a29772a532a591a475a3b493a183a2538143403154805340431084b95398)) = box12134_14_gram52_run32 := by decide +kernel

private def box12134_14_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram52_run32.bind (run row12134Orientation.signs 32 0x327472543254429375834273874374a242713240213084b9439832a5a27421747254b8a3b4a354a384934293719342719231423154802130421097ba53ba84b95398439872a532a5b894b39475a3b4a321939753a253a94340315340213084b995b84398a29772a532a591a4b8a375a3b49384937193a1839753a25381435043923140315340213084b94398a297))).map Grid.toRows)
private def box12134_14_gram52_run64 : Option (Grid 12) := box12134_14_gram52_run64Rows.map Grid.ofRows
private theorem box12134_14_gram52_run64_eq : (box12134_14_gram52_run32.bind (run row12134Orientation.signs 32 0x327472543254429375834273874374a242713240213084b9439832a5a27421747254b8a3b4a354a384934293719342719231423154802130421097ba53ba84b95398439872a532a5b894b39475a3b4a321939753a253a94340315340213084b995b84398a29772a532a591a4b8a375a3b49384937193a1839753a25381435043923140315340213084b94398a297)) = box12134_14_gram52_run64 := by decide +kernel

private def box12134_14_gram52_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram52_run64.bind (run row12134Orientation.signs 32 0x327472543254429375834273874374a242713240213084b9439832a5a27421747254b8a3b4a354a384934293719342719231423154802130421097ba53ba84b95398439872a532a5b894b39475a3))).map Grid.toRows)
private def box12134_14_gram52_run96 : Option (Grid 12) := box12134_14_gram52_run96Rows.map Grid.ofRows
private theorem box12134_14_gram52_run96_eq : (box12134_14_gram52_run64.bind (run row12134Orientation.signs 32 0x327472543254429375834273874374a242713240213084b9439832a5a27421747254b8a3b4a354a384934293719342719231423154802130421097ba53ba84b95398439872a532a5b894b39475a3)) = box12134_14_gram52_run96 := by decide +kernel

private def box12134_14_gram52_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram52_run96.bind (run row12134Orientation.signs 7 0x3274725432544293758342738743))).map Grid.toRows)
private def box12134_14_gram52_run128 : Option (Grid 12) := box12134_14_gram52_run128Rows.map Grid.ofRows
private theorem box12134_14_gram52_run128_eq : (box12134_14_gram52_run96.bind (run row12134Orientation.signs 7 0x3274725432544293758342738743)) = box12134_14_gram52_run128 := by decide +kernel

private theorem box12134_14_gram52_run : box12134_14_gram50_right.bind (run row12134Orientation.signs 135 0x327472543254429375834273874374a242713240213084b9439832a5a27421747254b8a3b4a354a384934293719342719231423154802130421097ba53ba84b95398439872a532a5b894b39475a3b4a321939753a253a94340315340213084b995b84398a29772a532a591a4b8a375a3b49384937193a1839753a25381435043923140315340213084b94398a29772a532a591a4b39475a3b493a183a25381435043923140315340213084b9439842a7a29772a532a591a475a3b493a183a2538143403154805340431084b953985098a29772a575a3b493849392719031403153402130431095b872a532a591a4b8a375a3a1835043403197ba43bab3a953a8b3a7b76597a387a375a3a893a983) = box12134_14_gram52_run128 :=
  run_from_eq row12134Orientation.signs 32 103 0x327472543254429375834273874374a242713240213084b9439832a5a27421747254b8a3b4a354a384934293719342719231423154802130421097ba53ba84b95398439872a532a5b894b39475a3b4a321939753a253a94340315340213084b995b84398a29772a532a591a4b8a375a3b49384937193a1839753a25381435043923140315340213084b94398a29772a532a591a4b39475a3b493a183a25381435043923140315340213084b9439842a7a29772a532a591a475a3b493a183a2538143403154805340431084b953985098a29772a575a3b493849392719031403153402130431095b872a532a591a4b8a375a3a1835043403197ba43bab3a953a8b3a7b76597a387a375a3a893a983 box12134_14_gram52_run0_eq (run_from_eq row12134Orientation.signs 32 71 0x327472543254429375834273874374a242713240213084b9439832a5a27421747254b8a3b4a354a384934293719342719231423154802130421097ba53ba84b95398439872a532a5b894b39475a3b4a321939753a253a94340315340213084b995b84398a29772a532a591a4b8a375a3b49384937193a1839753a25381435043923140315340213084b94398a29772a532a591a4b39475a3b493a183a25381435043923140315340213084b9439842a7a29772a532a591a475a3b493a183a2538143403154805340431084b95398 box12134_14_gram52_run32_eq (run_from_eq row12134Orientation.signs 32 39 0x327472543254429375834273874374a242713240213084b9439832a5a27421747254b8a3b4a354a384934293719342719231423154802130421097ba53ba84b95398439872a532a5b894b39475a3b4a321939753a253a94340315340213084b995b84398a29772a532a591a4b8a375a3b49384937193a1839753a25381435043923140315340213084b94398a297 box12134_14_gram52_run64_eq (run_from_eq row12134Orientation.signs 32 7 0x327472543254429375834273874374a242713240213084b9439832a5a27421747254b8a3b4a354a384934293719342719231423154802130421097ba53ba84b95398439872a532a5b894b39475a3 box12134_14_gram52_run96_eq (box12134_14_gram52_run128_eq))))

def box12134_14_gram52 : Tree 12 := .close 135 0x327472543254429375834273874374a242713240213084b9439832a5a27421747254b8a3b4a354a384934293719342719231423154802130421097ba53ba84b95398439872a532a5b894b39475a3b4a321939753a253a94340315340213084b995b84398a29772a532a591a4b8a375a3b49384937193a1839753a25381435043923140315340213084b94398a29772a532a591a4b39475a3b493a183a25381435043923140315340213084b9439842a7a29772a532a591a475a3b493a183a2538143403154805340431084b953985098a29772a575a3b493849392719031403153402130431095b872a532a591a4b8a375a3a1835043403197ba43bab3a953a8b3a7b76597a387a375a3a893a983
private theorem box12134_14_gram52_checked : box12134_14_gram52.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram50_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram52_run (by decide +kernel)

def box12134_14_gram50 : Tree 12 := .split 8 0x4398b39484b953984398b89484938193 3 10 (-51347244694185) box12134_14_gram51 box12134_14_gram52
private theorem box12134_14_gram50_checked : box12134_14_gram50.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram49_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram50_run box12134_14_gram50_left_eq box12134_14_gram50_right_eq box12134_14_gram51_checked box12134_14_gram52_checked

private def box12134_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram49_right.bind (run row12134Orientation.signs 3 0x403143a98193))).map Grid.toRows)
private def box12134_14_gram53_run0 : Option (Grid 12) := box12134_14_gram53_run0Rows.map Grid.ofRows
private theorem box12134_14_gram53_run0_eq : (box12134_14_gram49_right.bind (run row12134Orientation.signs 3 0x403143a98193)) = box12134_14_gram53_run0 := by decide +kernel

private theorem box12134_14_gram53_run : box12134_14_gram49_right.bind (run row12134Orientation.signs 3 0x403143a98193) = box12134_14_gram53_run0 :=
  box12134_14_gram53_run0_eq

private def box12134_14_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram53_run0 0 0 3 10 (-51347244694185) false).map Grid.toRows)
private def box12134_14_gram53_left : Option (Grid 12) := box12134_14_gram53_leftRows.map Grid.ofRows
private theorem box12134_14_gram53_left_eq : splitChild? row12134Orientation.signs box12134_14_gram53_run0 0 0 3 10 (-51347244694185) false = box12134_14_gram53_left := by decide +kernel

private def box12134_14_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram53_run0 0 0 3 10 (-51347244694185) true).map Grid.toRows)
private def box12134_14_gram53_right : Option (Grid 12) := box12134_14_gram53_rightRows.map Grid.ofRows
private theorem box12134_14_gram53_right_eq : splitChild? row12134Orientation.signs box12134_14_gram53_run0 0 0 3 10 (-51347244694185) true = box12134_14_gram53_right := by decide +kernel

private def box12134_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram53_left.bind (run row12134Orientation.signs 11 0xa3b9b3a7b794b394978397ba43b943a9b3a787a3a893))).map Grid.toRows)
private def box12134_14_gram54_run0 : Option (Grid 12) := box12134_14_gram54_run0Rows.map Grid.ofRows
private theorem box12134_14_gram54_run0_eq : (box12134_14_gram53_left.bind (run row12134Orientation.signs 11 0xa3b9b3a7b794b394978397ba43b943a9b3a787a3a893)) = box12134_14_gram54_run0 := by decide +kernel

private theorem box12134_14_gram54_run : box12134_14_gram53_left.bind (run row12134Orientation.signs 11 0xa3b9b3a7b794b394978397ba43b943a9b3a787a3a893) = box12134_14_gram54_run0 :=
  box12134_14_gram54_run0_eq

def box12134_14_gram54 : Tree 12 := .close 11 0xa3b9b3a7b794b394978397ba43b943a9b3a787a3a893
private theorem box12134_14_gram54_checked : box12134_14_gram54.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram53_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram54_run (by decide +kernel)

private def box12134_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram53_right.bind (run row12134Orientation.signs 17 0x9174b08397ba43bab3a991a4b3949783a1834031431043a9b3a787a3a89340314310))).map Grid.toRows)
private def box12134_14_gram55_run0 : Option (Grid 12) := box12134_14_gram55_run0Rows.map Grid.ofRows
private theorem box12134_14_gram55_run0_eq : (box12134_14_gram53_right.bind (run row12134Orientation.signs 17 0x9174b08397ba43bab3a991a4b3949783a1834031431043a9b3a787a3a89340314310)) = box12134_14_gram55_run0 := by decide +kernel

private theorem box12134_14_gram55_run : box12134_14_gram53_right.bind (run row12134Orientation.signs 17 0x9174b08397ba43bab3a991a4b3949783a1834031431043a9b3a787a3a89340314310) = box12134_14_gram55_run0 :=
  box12134_14_gram55_run0_eq

private def box12134_14_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram55_run0 0 0 9 10 (96485009565133) false).map Grid.toRows)
private def box12134_14_gram55_left : Option (Grid 12) := box12134_14_gram55_leftRows.map Grid.ofRows
private theorem box12134_14_gram55_left_eq : splitChild? row12134Orientation.signs box12134_14_gram55_run0 0 0 9 10 (96485009565133) false = box12134_14_gram55_left := by decide +kernel

private def box12134_14_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram55_run0 0 0 9 10 (96485009565133) true).map Grid.toRows)
private def box12134_14_gram55_right : Option (Grid 12) := box12134_14_gram55_rightRows.map Grid.ofRows
private theorem box12134_14_gram55_right_eq : splitChild? row12134Orientation.signs box12134_14_gram55_run0 0 0 9 10 (96485009565133) true = box12134_14_gram55_right := by decide +kernel

private def box12134_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram55_left.bind (run row12134Orientation.signs 14 0x91a4a193a0414031431097ba84b995b891a4b8a3b7a3a193b4a9b3a9))).map Grid.toRows)
private def box12134_14_gram56_run0 : Option (Grid 12) := box12134_14_gram56_run0Rows.map Grid.ofRows
private theorem box12134_14_gram56_run0_eq : (box12134_14_gram55_left.bind (run row12134Orientation.signs 14 0x91a4a193a0414031431097ba84b995b891a4b8a3b7a3a193b4a9b3a9)) = box12134_14_gram56_run0 := by decide +kernel

private theorem box12134_14_gram56_run : box12134_14_gram55_left.bind (run row12134Orientation.signs 14 0x91a4a193a0414031431097ba84b995b891a4b8a3b7a3a193b4a9b3a9) = box12134_14_gram56_run0 :=
  box12134_14_gram56_run0_eq

private def box12134_14_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram56_run0 0 0 3 9 (62631685911921) false).map Grid.toRows)
private def box12134_14_gram56_left : Option (Grid 12) := box12134_14_gram56_leftRows.map Grid.ofRows
private theorem box12134_14_gram56_left_eq : splitChild? row12134Orientation.signs box12134_14_gram56_run0 0 0 3 9 (62631685911921) false = box12134_14_gram56_left := by decide +kernel

private def box12134_14_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram56_run0 0 0 3 9 (62631685911921) true).map Grid.toRows)
private def box12134_14_gram56_right : Option (Grid 12) := box12134_14_gram56_rightRows.map Grid.ofRows
private theorem box12134_14_gram56_right_eq : splitChild? row12134Orientation.signs box12134_14_gram56_run0 0 0 3 9 (62631685911921) true = box12134_14_gram56_right := by decide +kernel

private def box12134_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram56_left.bind (run row12134Orientation.signs 32 0xb062b2712130321072b66095b265b1a4b0846574217484934293804374a260729652645270425432b2719271427190314031958021304310321064b9509842a74297219772b6b76591a47593a193b27192719031534021305398509865a772b696b532a5b765b1a491a47593a1937193b27190314031958054805340213095b8539843985098a697a29796b572a532a5b1a491a47593a1937193927190314031958053402130431097ba84b9b8a995b853985098a29772a532a5b76591a4b89475938493a193719397839271903140315340431043a995b853985098a29791a4b89487a372a3a8938493a193719397839231903140314310))).map Grid.toRows)
private def box12134_14_gram57_run0 : Option (Grid 12) := box12134_14_gram57_run0Rows.map Grid.ofRows
private theorem box12134_14_gram57_run0_eq : (box12134_14_gram56_left.bind (run row12134Orientation.signs 32 0xb062b2712130321072b66095b265b1a4b0846574217484934293804374a260729652645270425432b2719271427190314031958021304310321064b9509842a74297219772b6b76591a47593a193b27192719031534021305398509865a772b696b532a5b765b1a491a47593a1937193b27190314031958054805340213095b8539843985098a697a29796b572a532a5b1a491a47593a1937193927190314031958053402130431097ba84b9b8a995b853985098a29772a532a5b76591a4b89475938493a193719397839271903140315340431043a995b853985098a29791a4b89487a372a3a8938493a193719397839231903140314310)) = box12134_14_gram57_run0 := by decide +kernel

private def box12134_14_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram57_run0.bind (run row12134Orientation.signs 32 0xb062b2712130321072b66095b265b1a4b0846574217484934293804374a260729652645270425432b2719271427190314031958021304310321064b9509842a74297219772b6b76591a47593a193b27192719031534021305398509865a772b696b532a5b765b1a491a47593a1937193b27190314031958054805340213095b8539843985098a697a29796b572a532a5b1a491a47593a1937193927190314031958053402130431097ba84b9b8a995b853985098a29772a5))).map Grid.toRows)
private def box12134_14_gram57_run32 : Option (Grid 12) := box12134_14_gram57_run32Rows.map Grid.ofRows
private theorem box12134_14_gram57_run32_eq : (box12134_14_gram57_run0.bind (run row12134Orientation.signs 32 0xb062b2712130321072b66095b265b1a4b0846574217484934293804374a260729652645270425432b2719271427190314031958021304310321064b9509842a74297219772b6b76591a47593a193b27192719031534021305398509865a772b696b532a5b765b1a491a47593a1937193b27190314031958054805340213095b8539843985098a697a29796b572a532a5b1a491a47593a1937193927190314031958053402130431097ba84b9b8a995b853985098a29772a5)) = box12134_14_gram57_run32 := by decide +kernel

private def box12134_14_gram57_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram57_run32.bind (run row12134Orientation.signs 32 0xb062b2712130321072b66095b265b1a4b0846574217484934293804374a260729652645270425432b2719271427190314031958021304310321064b9509842a74297219772b6b76591a47593a193b27192719031534021305398509865a772b696b532a5b765b1a491a47593a1937193b271903140319580))).map Grid.toRows)
private def box12134_14_gram57_run64 : Option (Grid 12) := box12134_14_gram57_run64Rows.map Grid.ofRows
private theorem box12134_14_gram57_run64_eq : (box12134_14_gram57_run32.bind (run row12134Orientation.signs 32 0xb062b2712130321072b66095b265b1a4b0846574217484934293804374a260729652645270425432b2719271427190314031958021304310321064b9509842a74297219772b6b76591a47593a193b27192719031534021305398509865a772b696b532a5b765b1a491a47593a1937193b271903140319580)) = box12134_14_gram57_run64 := by decide +kernel

private def box12134_14_gram57_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram57_run64.bind (run row12134Orientation.signs 28 0xb062b2712130321072b66095b265b1a4b0846574217484934293804374a260729652645270425432b2719271427190314031958021304310))).map Grid.toRows)
private def box12134_14_gram57_run96 : Option (Grid 12) := box12134_14_gram57_run96Rows.map Grid.ofRows
private theorem box12134_14_gram57_run96_eq : (box12134_14_gram57_run64.bind (run row12134Orientation.signs 28 0xb062b2712130321072b66095b265b1a4b0846574217484934293804374a260729652645270425432b2719271427190314031958021304310)) = box12134_14_gram57_run96 := by decide +kernel

private theorem box12134_14_gram57_run : box12134_14_gram56_left.bind (run row12134Orientation.signs 124 0xb062b2712130321072b66095b265b1a4b0846574217484934293804374a260729652645270425432b2719271427190314031958021304310321064b9509842a74297219772b6b76591a47593a193b27192719031534021305398509865a772b696b532a5b765b1a491a47593a1937193b27190314031958054805340213095b8539843985098a697a29796b572a532a5b1a491a47593a1937193927190314031958053402130431097ba84b9b8a995b853985098a29772a532a5b76591a4b89475938493a193719397839271903140315340431043a995b853985098a29791a4b89487a372a3a8938493a193719397839231903140314310) = box12134_14_gram57_run96 :=
  run_from_eq row12134Orientation.signs 32 92 0xb062b2712130321072b66095b265b1a4b0846574217484934293804374a260729652645270425432b2719271427190314031958021304310321064b9509842a74297219772b6b76591a47593a193b27192719031534021305398509865a772b696b532a5b765b1a491a47593a1937193b27190314031958054805340213095b8539843985098a697a29796b572a532a5b1a491a47593a1937193927190314031958053402130431097ba84b9b8a995b853985098a29772a532a5b76591a4b89475938493a193719397839271903140315340431043a995b853985098a29791a4b89487a372a3a8938493a193719397839231903140314310 box12134_14_gram57_run0_eq (run_from_eq row12134Orientation.signs 32 60 0xb062b2712130321072b66095b265b1a4b0846574217484934293804374a260729652645270425432b2719271427190314031958021304310321064b9509842a74297219772b6b76591a47593a193b27192719031534021305398509865a772b696b532a5b765b1a491a47593a1937193b27190314031958054805340213095b8539843985098a697a29796b572a532a5b1a491a47593a1937193927190314031958053402130431097ba84b9b8a995b853985098a29772a5 box12134_14_gram57_run32_eq (run_from_eq row12134Orientation.signs 32 28 0xb062b2712130321072b66095b265b1a4b0846574217484934293804374a260729652645270425432b2719271427190314031958021304310321064b9509842a74297219772b6b76591a47593a193b27192719031534021305398509865a772b696b532a5b765b1a491a47593a1937193b271903140319580 box12134_14_gram57_run64_eq (box12134_14_gram57_run96_eq)))

def box12134_14_gram57 : Tree 12 := .close 124 0xb062b2712130321072b66095b265b1a4b0846574217484934293804374a260729652645270425432b2719271427190314031958021304310321064b9509842a74297219772b6b76591a47593a193b27192719031534021305398509865a772b696b532a5b765b1a491a47593a1937193b27190314031958054805340213095b8539843985098a697a29796b572a532a5b1a491a47593a1937193927190314031958053402130431097ba84b9b8a995b853985098a29772a532a5b76591a4b89475938493a193719397839271903140315340431043a995b853985098a29791a4b89487a372a3a8938493a193719397839231903140314310
private theorem box12134_14_gram57_checked : box12134_14_gram57.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram56_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram57_run (by decide +kernel)

private def box12134_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram56_right.bind (run row12134Orientation.signs 13 0xb39490314031431091a4a1934031431043a991a4a19340314310))).map Grid.toRows)
private def box12134_14_gram58_run0 : Option (Grid 12) := box12134_14_gram58_run0Rows.map Grid.ofRows
private theorem box12134_14_gram58_run0_eq : (box12134_14_gram56_right.bind (run row12134Orientation.signs 13 0xb39490314031431091a4a1934031431043a991a4a19340314310)) = box12134_14_gram58_run0 := by decide +kernel

private theorem box12134_14_gram58_run : box12134_14_gram56_right.bind (run row12134Orientation.signs 13 0xb39490314031431091a4a1934031431043a991a4a19340314310) = box12134_14_gram58_run0 :=
  box12134_14_gram58_run0_eq

private def box12134_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram58_run0 0 0 3 10 (-40062803476448) false).map Grid.toRows)
private def box12134_14_gram58_left : Option (Grid 12) := box12134_14_gram58_leftRows.map Grid.ofRows
private theorem box12134_14_gram58_left_eq : splitChild? row12134Orientation.signs box12134_14_gram58_run0 0 0 3 10 (-40062803476448) false = box12134_14_gram58_left := by decide +kernel

private def box12134_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram58_run0 0 0 3 10 (-40062803476448) true).map Grid.toRows)
private def box12134_14_gram58_right : Option (Grid 12) := box12134_14_gram58_rightRows.map Grid.ofRows
private theorem box12134_14_gram58_right_eq : splitChild? row12134Orientation.signs box12134_14_gram58_run0 0 0 3 10 (-40062803476448) true = box12134_14_gram58_right := by decide +kernel

private def box12134_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram58_left.bind (run row12134Orientation.signs 2 0xa3b9b3a7))).map Grid.toRows)
private def box12134_14_gram59_run0 : Option (Grid 12) := box12134_14_gram59_run0Rows.map Grid.ofRows
private theorem box12134_14_gram59_run0_eq : (box12134_14_gram58_left.bind (run row12134Orientation.signs 2 0xa3b9b3a7)) = box12134_14_gram59_run0 := by decide +kernel

private theorem box12134_14_gram59_run : box12134_14_gram58_left.bind (run row12134Orientation.signs 2 0xa3b9b3a7) = box12134_14_gram59_run0 :=
  box12134_14_gram59_run0_eq

def box12134_14_gram59 : Tree 12 := .close 2 0xa3b9b3a7
private theorem box12134_14_gram59_checked : box12134_14_gram59.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram58_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram59_run (by decide +kernel)

private def box12134_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram58_right.bind (run row12134Orientation.signs 32 0x70b6b076b0a4a09460746054b7a3b4a354a390a3709397837483a04370439031403154a0431053ba84b964b943a953985098b3a796b591a4b8a387a370a3a8938493a1939143a043403195804310))).map Grid.toRows)
private def box12134_14_gram60_run0 : Option (Grid 12) := box12134_14_gram60_run0Rows.map Grid.ofRows
private theorem box12134_14_gram60_run0_eq : (box12134_14_gram58_right.bind (run row12134Orientation.signs 32 0x70b6b076b0a4a09460746054b7a3b4a354a390a3709397837483a04370439031403154a0431053ba84b964b943a953985098b3a796b591a4b8a387a370a3a8938493a1939143a043403195804310)) = box12134_14_gram60_run0 := by decide +kernel

private def box12134_14_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram60_run0.bind (run row12134Orientation.signs 7 0x70b6b076b0a4a09460746054b7a3))).map Grid.toRows)
private def box12134_14_gram60_run32 : Option (Grid 12) := box12134_14_gram60_run32Rows.map Grid.ofRows
private theorem box12134_14_gram60_run32_eq : (box12134_14_gram60_run0.bind (run row12134Orientation.signs 7 0x70b6b076b0a4a09460746054b7a3)) = box12134_14_gram60_run32 := by decide +kernel

private theorem box12134_14_gram60_run : box12134_14_gram58_right.bind (run row12134Orientation.signs 39 0x70b6b076b0a4a09460746054b7a3b4a354a390a3709397837483a04370439031403154a0431053ba84b964b943a953985098b3a796b591a4b8a387a370a3a8938493a1939143a043403195804310) = box12134_14_gram60_run32 :=
  run_from_eq row12134Orientation.signs 32 7 0x70b6b076b0a4a09460746054b7a3b4a354a390a3709397837483a04370439031403154a0431053ba84b964b943a953985098b3a796b591a4b8a387a370a3a8938493a1939143a043403195804310 box12134_14_gram60_run0_eq (box12134_14_gram60_run32_eq)

def box12134_14_gram60 : Tree 12 := .close 39 0x70b6b076b0a4a09460746054b7a3b4a354a390a3709397837483a04370439031403154a0431053ba84b964b943a953985098b3a796b591a4b8a387a370a3a8938493a1939143a043403195804310
private theorem box12134_14_gram60_checked : box12134_14_gram60.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram58_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram60_run (by decide +kernel)

def box12134_14_gram58 : Tree 12 := .split 13 0xb39490314031431091a4a1934031431043a991a4a19340314310 3 10 (-40062803476448) box12134_14_gram59 box12134_14_gram60
private theorem box12134_14_gram58_checked : box12134_14_gram58.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram56_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram58_run box12134_14_gram58_left_eq box12134_14_gram58_right_eq box12134_14_gram59_checked box12134_14_gram60_checked

def box12134_14_gram56 : Tree 12 := .split 14 0x91a4a193a0414031431097ba84b995b891a4b8a3b7a3a193b4a9b3a9 3 9 (62631685911921) box12134_14_gram57 box12134_14_gram58
private theorem box12134_14_gram56_checked : box12134_14_gram56.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram55_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram56_run box12134_14_gram56_left_eq box12134_14_gram56_right_eq box12134_14_gram57_checked box12134_14_gram58_checked

private def box12134_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram55_right.bind (run row12134Orientation.signs 12 0xb3a7b394a394b7a343104031431043bab4a9b3a940314310))).map Grid.toRows)
private def box12134_14_gram61_run0 : Option (Grid 12) := box12134_14_gram61_run0Rows.map Grid.ofRows
private theorem box12134_14_gram61_run0_eq : (box12134_14_gram55_right.bind (run row12134Orientation.signs 12 0xb3a7b394a394b7a343104031431043bab4a9b3a940314310)) = box12134_14_gram61_run0 := by decide +kernel

private theorem box12134_14_gram61_run : box12134_14_gram55_right.bind (run row12134Orientation.signs 12 0xb3a7b394a394b7a343104031431043bab4a9b3a940314310) = box12134_14_gram61_run0 :=
  box12134_14_gram61_run0_eq

def box12134_14_gram61 : Tree 12 := .close 12 0xb3a7b394a394b7a343104031431043bab4a9b3a940314310
private theorem box12134_14_gram61_checked : box12134_14_gram61.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram55_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram61_run (by decide +kernel)

def box12134_14_gram55 : Tree 12 := .split 17 0x9174b08397ba43bab3a991a4b3949783a1834031431043a9b3a787a3a89340314310 9 10 (96485009565133) box12134_14_gram56 box12134_14_gram61
private theorem box12134_14_gram55_checked : box12134_14_gram55.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram53_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram55_run box12134_14_gram55_left_eq box12134_14_gram55_right_eq box12134_14_gram56_checked box12134_14_gram61_checked

def box12134_14_gram53 : Tree 12 := .split 3 0x403143a98193 3 10 (-51347244694185) box12134_14_gram54 box12134_14_gram55
private theorem box12134_14_gram53_checked : box12134_14_gram53.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram49_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram53_run box12134_14_gram53_left_eq box12134_14_gram53_right_eq box12134_14_gram54_checked box12134_14_gram55_checked

def box12134_14_gram49 : Tree 12 := .split 2 0x84b9b4a9 3 9 (51347244694184) box12134_14_gram50 box12134_14_gram53
private theorem box12134_14_gram49_checked : box12134_14_gram49.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram47_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram49_run box12134_14_gram49_left_eq box12134_14_gram49_right_eq box12134_14_gram50_checked box12134_14_gram53_checked

def box12134_14_gram47 : Tree 12 := .split 0 0x0 9 10 (73916127129659) box12134_14_gram48 box12134_14_gram49
private theorem box12134_14_gram47_checked : box12134_14_gram47.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram41_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram47_run box12134_14_gram47_left_eq box12134_14_gram47_right_eq box12134_14_gram48_checked box12134_14_gram49_checked

def box12134_14_gram41 : Tree 12 := .split 1 0xb394 3 10 (-73916127129659) box12134_14_gram42 box12134_14_gram47
theorem box12134_14_gram41_checked : box12134_14_gram41.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram40_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram41_run box12134_14_gram41_left_eq box12134_14_gram41_right_eq box12134_14_gram42_checked box12134_14_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
