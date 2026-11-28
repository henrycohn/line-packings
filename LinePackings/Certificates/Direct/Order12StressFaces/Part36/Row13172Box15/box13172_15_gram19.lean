module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box15.Bounds

/-! # Gram checks for row 13172 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13172_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram18_left.bind (run row13172Orientation.signs 1 0x4031))).map Grid.toRows)
private def box13172_15_gram19_run0 : Option (Grid 12) := box13172_15_gram19_run0Rows.map Grid.ofRows
private theorem box13172_15_gram19_run0_eq : (box13172_15_gram18_left.bind (run row13172Orientation.signs 1 0x4031)) = box13172_15_gram19_run0 := by decide +kernel

private theorem box13172_15_gram19_run : box13172_15_gram18_left.bind (run row13172Orientation.signs 1 0x4031) = box13172_15_gram19_run0 :=
  box13172_15_gram19_run0_eq

private def box13172_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram19_run0 0 0 3 10 (-109499246756313) false).map Grid.toRows)
private def box13172_15_gram19_left : Option (Grid 12) := box13172_15_gram19_leftRows.map Grid.ofRows
private theorem box13172_15_gram19_left_eq : splitChild? row13172Orientation.signs box13172_15_gram19_run0 0 0 3 10 (-109499246756313) false = box13172_15_gram19_left := by decide +kernel

private def box13172_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram19_run0 0 0 3 10 (-109499246756313) true).map Grid.toRows)
private def box13172_15_gram19_right : Option (Grid 12) := box13172_15_gram19_rightRows.map Grid.ofRows
private theorem box13172_15_gram19_right_eq : splitChild? row13172Orientation.signs box13172_15_gram19_run0 0 0 3 10 (-109499246756313) true = box13172_15_gram19_right := by decide +kernel

private def box13172_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram19_left.bind (run row13172Orientation.signs 16 0x53a7b3a8a574a8b35483a8738473873053a7704340717043b3a7b3a470a3a073))).map Grid.toRows)
private def box13172_15_gram20_run0 : Option (Grid 12) := box13172_15_gram20_run0Rows.map Grid.ofRows
private theorem box13172_15_gram20_run0_eq : (box13172_15_gram19_left.bind (run row13172Orientation.signs 16 0x53a7b3a8a574a8b35483a8738473873053a7704340717043b3a7b3a470a3a073)) = box13172_15_gram20_run0 := by decide +kernel

private theorem box13172_15_gram20_run : box13172_15_gram19_left.bind (run row13172Orientation.signs 16 0x53a7b3a8a574a8b35483a8738473873053a7704340717043b3a7b3a470a3a073) = box13172_15_gram20_run0 :=
  box13172_15_gram20_run0_eq

private def box13172_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram20_run0 0 0 3 4 (49462201062340) false).map Grid.toRows)
private def box13172_15_gram20_left : Option (Grid 12) := box13172_15_gram20_leftRows.map Grid.ofRows
private theorem box13172_15_gram20_left_eq : splitChild? row13172Orientation.signs box13172_15_gram20_run0 0 0 3 4 (49462201062340) false = box13172_15_gram20_left := by decide +kernel

private def box13172_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram20_run0 0 0 3 4 (49462201062340) true).map Grid.toRows)
private def box13172_15_gram20_right : Option (Grid 12) := box13172_15_gram20_rightRows.map Grid.ofRows
private theorem box13172_15_gram20_right_eq : splitChild? row13172Orientation.signs box13172_15_gram20_run0 0 0 3 4 (49462201062340) true = box13172_15_gram20_right := by decide +kernel

private def box13172_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram20_left.bind (run row13172Orientation.signs 21 0x5384537484b374a354a3a58374835483a873847387538453a3b4b3a45384a574537474a3548384738431))).map Grid.toRows)
private def box13172_15_gram21_run0 : Option (Grid 12) := box13172_15_gram21_run0Rows.map Grid.ofRows
private theorem box13172_15_gram21_run0_eq : (box13172_15_gram20_left.bind (run row13172Orientation.signs 21 0x5384537484b374a354a3a58374835483a873847387538453a3b4b3a45384a574537474a3548384738431)) = box13172_15_gram21_run0 := by decide +kernel

private theorem box13172_15_gram21_run : box13172_15_gram20_left.bind (run row13172Orientation.signs 21 0x5384537484b374a354a3a58374835483a873847387538453a3b4b3a45384a574537474a3548384738431) = box13172_15_gram21_run0 :=
  box13172_15_gram21_run0_eq

def box13172_15_gram21 : Tree 12 := .close 21 0x5384537484b374a354a3a58374835483a873847387538453a3b4b3a45384a574537474a3548384738431
private theorem box13172_15_gram21_checked : box13172_15_gram21.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box13172_15_gram21_run (by decide +kernel)

private def box13172_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram20_right.bind (run row13172Orientation.signs 12 0x8753b3a7b7835483a5745374548384738753537454838473))).map Grid.toRows)
private def box13172_15_gram22_run0 : Option (Grid 12) := box13172_15_gram22_run0Rows.map Grid.ofRows
private theorem box13172_15_gram22_run0_eq : (box13172_15_gram20_right.bind (run row13172Orientation.signs 12 0x8753b3a7b7835483a5745374548384738753537454838473)) = box13172_15_gram22_run0 := by decide +kernel

private theorem box13172_15_gram22_run : box13172_15_gram20_right.bind (run row13172Orientation.signs 12 0x8753b3a7b7835483a5745374548384738753537454838473) = box13172_15_gram22_run0 :=
  box13172_15_gram22_run0_eq

private def box13172_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram22_run0 0 0 3 10 (-119519207845626) false).map Grid.toRows)
private def box13172_15_gram22_left : Option (Grid 12) := box13172_15_gram22_leftRows.map Grid.ofRows
private theorem box13172_15_gram22_left_eq : splitChild? row13172Orientation.signs box13172_15_gram22_run0 0 0 3 10 (-119519207845626) false = box13172_15_gram22_left := by decide +kernel

private def box13172_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram22_run0 0 0 3 10 (-119519207845626) true).map Grid.toRows)
private def box13172_15_gram22_right : Option (Grid 12) := box13172_15_gram22_rightRows.map Grid.ofRows
private theorem box13172_15_gram22_right_eq : splitChild? row13172Orientation.signs box13172_15_gram22_run0 0 0 3 10 (-119519207845626) true = box13172_15_gram22_right := by decide +kernel

private def box13172_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram22_left.bind (run row13172Orientation.signs 12 0x53a8a574537454b3537454b3b3a853a8b3a7b7a5a583a873))).map Grid.toRows)
private def box13172_15_gram23_run0 : Option (Grid 12) := box13172_15_gram23_run0Rows.map Grid.ofRows
private theorem box13172_15_gram23_run0_eq : (box13172_15_gram22_left.bind (run row13172Orientation.signs 12 0x53a8a574537454b3537454b3b3a853a8b3a7b7a5a583a873)) = box13172_15_gram23_run0 := by decide +kernel

private theorem box13172_15_gram23_run : box13172_15_gram22_left.bind (run row13172Orientation.signs 12 0x53a8a574537454b3537454b3b3a853a8b3a7b7a5a583a873) = box13172_15_gram23_run0 :=
  box13172_15_gram23_run0_eq

private def box13172_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram23_run0 0 0 3 4 (59255115616709) false).map Grid.toRows)
private def box13172_15_gram23_left : Option (Grid 12) := box13172_15_gram23_leftRows.map Grid.ofRows
private theorem box13172_15_gram23_left_eq : splitChild? row13172Orientation.signs box13172_15_gram23_run0 0 0 3 4 (59255115616709) false = box13172_15_gram23_left := by decide +kernel

private def box13172_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram23_run0 0 0 3 4 (59255115616709) true).map Grid.toRows)
private def box13172_15_gram23_right : Option (Grid 12) := box13172_15_gram23_rightRows.map Grid.ofRows
private theorem box13172_15_gram23_right_eq : splitChild? row13172Orientation.signs box13172_15_gram23_run0 0 0 3 4 (59255115616709) true = box13172_15_gram23_right := by decide +kernel

private def box13172_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram23_left.bind (run row13172Orientation.signs 8 0x83755384537474a37483548384738453))).map Grid.toRows)
private def box13172_15_gram24_run0 : Option (Grid 12) := box13172_15_gram24_run0Rows.map Grid.ofRows
private theorem box13172_15_gram24_run0_eq : (box13172_15_gram23_left.bind (run row13172Orientation.signs 8 0x83755384537474a37483548384738453)) = box13172_15_gram24_run0 := by decide +kernel

private theorem box13172_15_gram24_run : box13172_15_gram23_left.bind (run row13172Orientation.signs 8 0x83755384537474a37483548384738453) = box13172_15_gram24_run0 :=
  box13172_15_gram24_run0_eq

def box13172_15_gram24 : Tree 12 := .close 8 0x83755384537474a37483548384738453
private theorem box13172_15_gram24_checked : box13172_15_gram24.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram23_left = true :=
  Tree.checkToFrom_close_eq box13172_15_gram24_run (by decide +kernel)

private def box13172_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram23_right.bind (run row13172Orientation.signs 32 0xa9b853a842b5a574537474835483a87387538453b296927121709743914353a897859384a574537454b374837183875384539543814353a89384a574537454b374838473845370434031))).map Grid.toRows)
private def box13172_15_gram25_run0 : Option (Grid 12) := box13172_15_gram25_run0Rows.map Grid.ofRows
private theorem box13172_15_gram25_run0_eq : (box13172_15_gram23_right.bind (run row13172Orientation.signs 32 0xa9b853a842b5a574537474835483a87387538453b296927121709743914353a897859384a574537454b374837183875384539543814353a89384a574537454b374838473845370434031)) = box13172_15_gram25_run0 := by decide +kernel

private def box13172_15_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram25_run0.bind (run row13172Orientation.signs 5 0xa9b853a842b5a5745374))).map Grid.toRows)
private def box13172_15_gram25_run32 : Option (Grid 12) := box13172_15_gram25_run32Rows.map Grid.ofRows
private theorem box13172_15_gram25_run32_eq : (box13172_15_gram25_run0.bind (run row13172Orientation.signs 5 0xa9b853a842b5a5745374)) = box13172_15_gram25_run32 := by decide +kernel

private theorem box13172_15_gram25_run : box13172_15_gram23_right.bind (run row13172Orientation.signs 37 0xa9b853a842b5a574537474835483a87387538453b296927121709743914353a897859384a574537454b374837183875384539543814353a89384a574537454b374838473845370434031) = box13172_15_gram25_run32 :=
  run_from_eq row13172Orientation.signs 32 5 0xa9b853a842b5a574537474835483a87387538453b296927121709743914353a897859384a574537454b374837183875384539543814353a89384a574537454b374838473845370434031 box13172_15_gram25_run0_eq (box13172_15_gram25_run32_eq)

private def box13172_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram25_run32 0 0 3 10 (-124529188390282) false).map Grid.toRows)
private def box13172_15_gram25_left : Option (Grid 12) := box13172_15_gram25_leftRows.map Grid.ofRows
private theorem box13172_15_gram25_left_eq : splitChild? row13172Orientation.signs box13172_15_gram25_run32 0 0 3 10 (-124529188390282) false = box13172_15_gram25_left := by decide +kernel

private def box13172_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram25_run32 0 0 3 10 (-124529188390282) true).map Grid.toRows)
private def box13172_15_gram25_right : Option (Grid 12) := box13172_15_gram25_rightRows.map Grid.ofRows
private theorem box13172_15_gram25_right_eq : splitChild? row13172Orientation.signs box13172_15_gram25_run32 0 0 3 10 (-124529188390282) true = box13172_15_gram25_right := by decide +kernel

private def box13172_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram25_left.bind (run row13172Orientation.signs 32 0xa296a2858275a98472a3a573a8538453a2538253a962a5323240a9b853a832a792a6a29672b542b5b7a55374a9b3a8b3a5b354b392b382b3a58374838453b253a253b9433240a9b853a8b296b3a49384537454b3a5837483a87387538453b943a53242703240b3a853a8b3a7a29693845374b7a374835483a87384539243704342703240))).map Grid.toRows)
private def box13172_15_gram26_run0 : Option (Grid 12) := box13172_15_gram26_run0Rows.map Grid.ofRows
private theorem box13172_15_gram26_run0_eq : (box13172_15_gram25_left.bind (run row13172Orientation.signs 32 0xa296a2858275a98472a3a573a8538453a2538253a962a5323240a9b853a832a792a6a29672b542b5b7a55374a9b3a8b3a5b354b392b382b3a58374838453b253a253b9433240a9b853a8b296b3a49384537454b3a5837483a87387538453b943a53242703240b3a853a8b3a7a29693845374b7a374835483a87384539243704342703240)) = box13172_15_gram26_run0 := by decide +kernel

private def box13172_15_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram26_run0.bind (run row13172Orientation.signs 32 0xa296a2858275a98472a3a573a8538453a2538253a962a5323240a9b853a832a792a6a29672b542b5b7a55374a9b3a8b3a5b354b392b382b3a58374838453b253a253b943))).map Grid.toRows)
private def box13172_15_gram26_run32 : Option (Grid 12) := box13172_15_gram26_run32Rows.map Grid.ofRows
private theorem box13172_15_gram26_run32_eq : (box13172_15_gram26_run0.bind (run row13172Orientation.signs 32 0xa296a2858275a98472a3a573a8538453a2538253a962a5323240a9b853a832a792a6a29672b542b5b7a55374a9b3a8b3a5b354b392b382b3a58374838453b253a253b943)) = box13172_15_gram26_run32 := by decide +kernel

private def box13172_15_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram26_run32.bind (run row13172Orientation.signs 2 0xa296a285))).map Grid.toRows)
private def box13172_15_gram26_run64 : Option (Grid 12) := box13172_15_gram26_run64Rows.map Grid.ofRows
private theorem box13172_15_gram26_run64_eq : (box13172_15_gram26_run32.bind (run row13172Orientation.signs 2 0xa296a285)) = box13172_15_gram26_run64 := by decide +kernel

private theorem box13172_15_gram26_run : box13172_15_gram25_left.bind (run row13172Orientation.signs 66 0xa296a2858275a98472a3a573a8538453a2538253a962a5323240a9b853a832a792a6a29672b542b5b7a55374a9b3a8b3a5b354b392b382b3a58374838453b253a253b9433240a9b853a8b296b3a49384537454b3a5837483a87387538453b943a53242703240b3a853a8b3a7a29693845374b7a374835483a87384539243704342703240) = box13172_15_gram26_run64 :=
  run_from_eq row13172Orientation.signs 32 34 0xa296a2858275a98472a3a573a8538453a2538253a962a5323240a9b853a832a792a6a29672b542b5b7a55374a9b3a8b3a5b354b392b382b3a58374838453b253a253b9433240a9b853a8b296b3a49384537454b3a5837483a87387538453b943a53242703240b3a853a8b3a7a29693845374b7a374835483a87384539243704342703240 box13172_15_gram26_run0_eq (run_from_eq row13172Orientation.signs 32 2 0xa296a2858275a98472a3a573a8538453a2538253a962a5323240a9b853a832a792a6a29672b542b5b7a55374a9b3a8b3a5b354b392b382b3a58374838453b253a253b943 box13172_15_gram26_run32_eq (box13172_15_gram26_run64_eq))

def box13172_15_gram26 : Tree 12 := .close 66 0xa296a2858275a98472a3a573a8538453a2538253a962a5323240a9b853a832a792a6a29672b542b5b7a55374a9b3a8b3a5b354b392b382b3a58374838453b253a253b9433240a9b853a8b296b3a49384537454b3a5837483a87387538453b943a53242703240b3a853a8b3a7a29693845374b7a374835483a87384539243704342703240
private theorem box13172_15_gram26_checked : box13172_15_gram26.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram25_left = true :=
  Tree.checkToFrom_close_eq box13172_15_gram26_run (by decide +kernel)

private def box13172_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram25_right.bind (run row13172Orientation.signs 5 0x875353a8a574537474a3))).map Grid.toRows)
private def box13172_15_gram27_run0 : Option (Grid 12) := box13172_15_gram27_run0Rows.map Grid.ofRows
private theorem box13172_15_gram27_run0_eq : (box13172_15_gram25_right.bind (run row13172Orientation.signs 5 0x875353a8a574537474a3)) = box13172_15_gram27_run0 := by decide +kernel

private theorem box13172_15_gram27_run : box13172_15_gram25_right.bind (run row13172Orientation.signs 5 0x875353a8a574537474a3) = box13172_15_gram27_run0 :=
  box13172_15_gram27_run0_eq

def box13172_15_gram27 : Tree 12 := .close 5 0x875353a8a574537474a3
private theorem box13172_15_gram27_checked : box13172_15_gram27.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram25_right = true :=
  Tree.checkToFrom_close_eq box13172_15_gram27_run (by decide +kernel)

def box13172_15_gram25 : Tree 12 := .split 37 0xa9b853a842b5a574537474835483a87387538453b296927121709743914353a897859384a574537454b374837183875384539543814353a89384a574537454b374838473845370434031 3 10 (-124529188390282) box13172_15_gram26 box13172_15_gram27
private theorem box13172_15_gram25_checked : box13172_15_gram25.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram23_right = true :=
  Tree.checkToFrom_split_eq box13172_15_gram25_run box13172_15_gram25_left_eq box13172_15_gram25_right_eq box13172_15_gram26_checked box13172_15_gram27_checked

def box13172_15_gram23 : Tree 12 := .split 12 0x53a8a574537454b3537454b3b3a853a8b3a7b7a5a583a873 3 4 (59255115616709) box13172_15_gram24 box13172_15_gram25
private theorem box13172_15_gram23_checked : box13172_15_gram23.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram22_left = true :=
  Tree.checkToFrom_split_eq box13172_15_gram23_run box13172_15_gram23_left_eq box13172_15_gram23_right_eq box13172_15_gram24_checked box13172_15_gram25_checked

private def box13172_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram22_right.bind (run row13172Orientation.signs 21 0x5384537484b384a374a354a3a58374835483a87384738753845343bab3a853a8b3a4a574537474a3a873))).map Grid.toRows)
private def box13172_15_gram28_run0 : Option (Grid 12) := box13172_15_gram28_run0Rows.map Grid.ofRows
private theorem box13172_15_gram28_run0_eq : (box13172_15_gram22_right.bind (run row13172Orientation.signs 21 0x5384537484b384a374a354a3a58374835483a87384738753845343bab3a853a8b3a4a574537474a3a873)) = box13172_15_gram28_run0 := by decide +kernel

private theorem box13172_15_gram28_run : box13172_15_gram22_right.bind (run row13172Orientation.signs 21 0x5384537484b384a374a354a3a58374835483a87384738753845343bab3a853a8b3a4a574537474a3a873) = box13172_15_gram28_run0 :=
  box13172_15_gram28_run0_eq

def box13172_15_gram28 : Tree 12 := .close 21 0x5384537484b384a374a354a3a58374835483a87384738753845343bab3a853a8b3a4a574537474a3a873
private theorem box13172_15_gram28_checked : box13172_15_gram28.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram22_right = true :=
  Tree.checkToFrom_close_eq box13172_15_gram28_run (by decide +kernel)

def box13172_15_gram22 : Tree 12 := .split 12 0x8753b3a7b7835483a5745374548384738753537454838473 3 10 (-119519207845626) box13172_15_gram23 box13172_15_gram28
private theorem box13172_15_gram22_checked : box13172_15_gram22.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram20_right = true :=
  Tree.checkToFrom_split_eq box13172_15_gram22_run box13172_15_gram22_left_eq box13172_15_gram22_right_eq box13172_15_gram23_checked box13172_15_gram28_checked

def box13172_15_gram20 : Tree 12 := .split 16 0x53a7b3a8a574a8b35483a8738473873053a7704340717043b3a7b3a470a3a073 3 4 (49462201062340) box13172_15_gram21 box13172_15_gram22
private theorem box13172_15_gram20_checked : box13172_15_gram20.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram19_left = true :=
  Tree.checkToFrom_split_eq box13172_15_gram20_run box13172_15_gram20_left_eq box13172_15_gram20_right_eq box13172_15_gram21_checked box13172_15_gram22_checked

private def box13172_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram19_right.bind (run row13172Orientation.signs 7 0x87307043407170437032b3a732a7))).map Grid.toRows)
private def box13172_15_gram29_run0 : Option (Grid 12) := box13172_15_gram29_run0Rows.map Grid.ofRows
private theorem box13172_15_gram29_run0_eq : (box13172_15_gram19_right.bind (run row13172Orientation.signs 7 0x87307043407170437032b3a732a7)) = box13172_15_gram29_run0 := by decide +kernel

private theorem box13172_15_gram29_run : box13172_15_gram19_right.bind (run row13172Orientation.signs 7 0x87307043407170437032b3a732a7) = box13172_15_gram29_run0 :=
  box13172_15_gram29_run0_eq

private def box13172_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram29_run0 0 0 3 4 (49462201062340) false).map Grid.toRows)
private def box13172_15_gram29_left : Option (Grid 12) := box13172_15_gram29_leftRows.map Grid.ofRows
private theorem box13172_15_gram29_left_eq : splitChild? row13172Orientation.signs box13172_15_gram29_run0 0 0 3 4 (49462201062340) false = box13172_15_gram29_left := by decide +kernel

private def box13172_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram29_run0 0 0 3 4 (49462201062340) true).map Grid.toRows)
private def box13172_15_gram29_right : Option (Grid 12) := box13172_15_gram29_rightRows.map Grid.ofRows
private theorem box13172_15_gram29_right_eq : splitChild? row13172Orientation.signs box13172_15_gram29_run0 0 0 3 4 (49462201062340) true = box13172_15_gram29_right := by decide +kernel

private def box13172_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram29_left.bind (run row13172Orientation.signs 3 0x43b8b3a48473))).map Grid.toRows)
private def box13172_15_gram30_run0 : Option (Grid 12) := box13172_15_gram30_run0Rows.map Grid.ofRows
private theorem box13172_15_gram30_run0_eq : (box13172_15_gram29_left.bind (run row13172Orientation.signs 3 0x43b8b3a48473)) = box13172_15_gram30_run0 := by decide +kernel

private theorem box13172_15_gram30_run : box13172_15_gram29_left.bind (run row13172Orientation.signs 3 0x43b8b3a48473) = box13172_15_gram30_run0 :=
  box13172_15_gram30_run0_eq

def box13172_15_gram30 : Tree 12 := .close 3 0x43b8b3a48473
private theorem box13172_15_gram30_checked : box13172_15_gram30.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram29_left = true :=
  Tree.checkToFrom_close_eq box13172_15_gram30_run (by decide +kernel)

private def box13172_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram29_right.bind (run row13172Orientation.signs 6 0xa043a031a0737043a0414031))).map Grid.toRows)
private def box13172_15_gram31_run0 : Option (Grid 12) := box13172_15_gram31_run0Rows.map Grid.ofRows
private theorem box13172_15_gram31_run0_eq : (box13172_15_gram29_right.bind (run row13172Orientation.signs 6 0xa043a031a0737043a0414031)) = box13172_15_gram31_run0 := by decide +kernel

private theorem box13172_15_gram31_run : box13172_15_gram29_right.bind (run row13172Orientation.signs 6 0xa043a031a0737043a0414031) = box13172_15_gram31_run0 :=
  box13172_15_gram31_run0_eq

def box13172_15_gram31 : Tree 12 := .close 6 0xa043a031a0737043a0414031
private theorem box13172_15_gram31_checked : box13172_15_gram31.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram29_right = true :=
  Tree.checkToFrom_close_eq box13172_15_gram31_run (by decide +kernel)

def box13172_15_gram29 : Tree 12 := .split 7 0x87307043407170437032b3a732a7 3 4 (49462201062340) box13172_15_gram30 box13172_15_gram31
private theorem box13172_15_gram29_checked : box13172_15_gram29.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram19_right = true :=
  Tree.checkToFrom_split_eq box13172_15_gram29_run box13172_15_gram29_left_eq box13172_15_gram29_right_eq box13172_15_gram30_checked box13172_15_gram31_checked

def box13172_15_gram19 : Tree 12 := .split 1 0x4031 3 10 (-109499246756313) box13172_15_gram20 box13172_15_gram29
theorem box13172_15_gram19_checked : box13172_15_gram19.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram18_left = true :=
  Tree.checkToFrom_split_eq box13172_15_gram19_run box13172_15_gram19_left_eq box13172_15_gram19_right_eq box13172_15_gram20_checked box13172_15_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
