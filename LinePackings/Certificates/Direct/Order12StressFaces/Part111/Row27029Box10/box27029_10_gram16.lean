module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box10.Bounds

/-! # Gram checks for row 27029 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram15_left.bind (run row27029Orientation.signs 2 0xa053a3b8))).map Grid.toRows)
private def box27029_10_gram16_run0 : Option (Grid 12) := box27029_10_gram16_run0Rows.map Grid.ofRows
private theorem box27029_10_gram16_run0_eq : (box27029_10_gram15_left.bind (run row27029Orientation.signs 2 0xa053a3b8)) = box27029_10_gram16_run0 := by decide +kernel

private theorem box27029_10_gram16_run : box27029_10_gram15_left.bind (run row27029Orientation.signs 2 0xa053a3b8) = box27029_10_gram16_run0 :=
  box27029_10_gram16_run0_eq

private def box27029_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram16_run0 0 0 1 11 (101240488248526) false).map Grid.toRows)
private def box27029_10_gram16_left : Option (Grid 12) := box27029_10_gram16_leftRows.map Grid.ofRows
private theorem box27029_10_gram16_left_eq : splitChild? row27029Orientation.signs box27029_10_gram16_run0 0 0 1 11 (101240488248526) false = box27029_10_gram16_left := by decide +kernel

private def box27029_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram16_run0 0 0 1 11 (101240488248526) true).map Grid.toRows)
private def box27029_10_gram16_right : Option (Grid 12) := box27029_10_gram16_rightRows.map Grid.ofRows
private theorem box27029_10_gram16_right_eq : splitChild? row27029Orientation.signs box27029_10_gram16_run0 0 0 1 11 (101240488248526) true = box27029_10_gram16_right := by decide +kernel

private def box27029_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram16_left.bind (run row27029Orientation.signs 2 0xa051a1b5))).map Grid.toRows)
private def box27029_10_gram17_run0 : Option (Grid 12) := box27029_10_gram17_run0Rows.map Grid.ofRows
private theorem box27029_10_gram17_run0_eq : (box27029_10_gram16_left.bind (run row27029Orientation.signs 2 0xa051a1b5)) = box27029_10_gram17_run0 := by decide +kernel

private theorem box27029_10_gram17_run : box27029_10_gram16_left.bind (run row27029Orientation.signs 2 0xa051a1b5) = box27029_10_gram17_run0 :=
  box27029_10_gram17_run0_eq

private def box27029_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram17_run0 0 0 3 11 (-79713096845182) false).map Grid.toRows)
private def box27029_10_gram17_left : Option (Grid 12) := box27029_10_gram17_leftRows.map Grid.ofRows
private theorem box27029_10_gram17_left_eq : splitChild? row27029Orientation.signs box27029_10_gram17_run0 0 0 3 11 (-79713096845182) false = box27029_10_gram17_left := by decide +kernel

private def box27029_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram17_run0 0 0 3 11 (-79713096845182) true).map Grid.toRows)
private def box27029_10_gram17_right : Option (Grid 12) := box27029_10_gram17_rightRows.map Grid.ofRows
private theorem box27029_10_gram17_right_eq : splitChild? row27029Orientation.signs box27029_10_gram17_run0 0 0 3 11 (-79713096845182) true = box27029_10_gram17_right := by decide +kernel

private def box27029_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram17_left.bind (run row27029Orientation.signs 2 0xa3b8b483))).map Grid.toRows)
private def box27029_10_gram18_run0 : Option (Grid 12) := box27029_10_gram18_run0Rows.map Grid.ofRows
private theorem box27029_10_gram18_run0_eq : (box27029_10_gram17_left.bind (run row27029Orientation.signs 2 0xa3b8b483)) = box27029_10_gram18_run0 := by decide +kernel

private theorem box27029_10_gram18_run : box27029_10_gram17_left.bind (run row27029Orientation.signs 2 0xa3b8b483) = box27029_10_gram18_run0 :=
  box27029_10_gram18_run0_eq

private def box27029_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram18_run0 0 0 1 11 (90579369261901) false).map Grid.toRows)
private def box27029_10_gram18_left : Option (Grid 12) := box27029_10_gram18_leftRows.map Grid.ofRows
private theorem box27029_10_gram18_left_eq : splitChild? row27029Orientation.signs box27029_10_gram18_run0 0 0 1 11 (90579369261901) false = box27029_10_gram18_left := by decide +kernel

private def box27029_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram18_run0 0 0 1 11 (90579369261901) true).map Grid.toRows)
private def box27029_10_gram18_right : Option (Grid 12) := box27029_10_gram18_rightRows.map Grid.ofRows
private theorem box27029_10_gram18_right_eq : splitChild? row27029Orientation.signs box27029_10_gram18_run0 0 0 1 11 (90579369261901) true = box27029_10_gram18_right := by decide +kernel

private def box27029_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram18_left.bind (run row27029Orientation.signs 32 0xa05454a3a043a0b150b154a15471a341a4317431b0317483a143a481a341b041a4b0b4a0a3b873b8a1b871b5ba7584b381b3a05353b1a0b1b781b751b431b031))).map Grid.toRows)
private def box27029_10_gram19_run0 : Option (Grid 12) := box27029_10_gram19_run0Rows.map Grid.ofRows
private theorem box27029_10_gram19_run0_eq : (box27029_10_gram18_left.bind (run row27029Orientation.signs 32 0xa05454a3a043a0b150b154a15471a341a4317431b0317483a143a481a341b041a4b0b4a0a3b873b8a1b871b5ba7584b381b3a05353b1a0b1b781b751b431b031)) = box27029_10_gram19_run0 := by decide +kernel

private theorem box27029_10_gram19_run : box27029_10_gram18_left.bind (run row27029Orientation.signs 32 0xa05454a3a043a0b150b154a15471a341a4317431b0317483a143a481a341b041a4b0b4a0a3b873b8a1b871b5ba7584b381b3a05353b1a0b1b781b751b431b031) = box27029_10_gram19_run0 :=
  box27029_10_gram19_run0_eq

def box27029_10_gram19 : Tree 12 := .close 32 0xa05454a3a043a0b150b154a15471a341a4317431b0317483a143a481a341b041a4b0b4a0a3b873b8a1b871b5ba7584b381b3a05353b1a0b1b781b751b431b031
private theorem box27029_10_gram19_checked : box27029_10_gram19.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram18_left = true :=
  Tree.checkToFrom_close_eq box27029_10_gram19_run (by decide +kernel)

private def box27029_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram18_right.bind (run row27029Orientation.signs 5 0xa05373b8a0b1b751b051))).map Grid.toRows)
private def box27029_10_gram20_run0 : Option (Grid 12) := box27029_10_gram20_run0Rows.map Grid.ofRows
private theorem box27029_10_gram20_run0_eq : (box27029_10_gram18_right.bind (run row27029Orientation.signs 5 0xa05373b8a0b1b751b051)) = box27029_10_gram20_run0 := by decide +kernel

private theorem box27029_10_gram20_run : box27029_10_gram18_right.bind (run row27029Orientation.signs 5 0xa05373b8a0b1b751b051) = box27029_10_gram20_run0 :=
  box27029_10_gram20_run0_eq

private def box27029_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram20_run0 0 0 3 11 (-88930993175337) false).map Grid.toRows)
private def box27029_10_gram20_left : Option (Grid 12) := box27029_10_gram20_leftRows.map Grid.ofRows
private theorem box27029_10_gram20_left_eq : splitChild? row27029Orientation.signs box27029_10_gram20_run0 0 0 3 11 (-88930993175337) false = box27029_10_gram20_left := by decide +kernel

private def box27029_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram20_run0 0 0 3 11 (-88930993175337) true).map Grid.toRows)
private def box27029_10_gram20_right : Option (Grid 12) := box27029_10_gram20_rightRows.map Grid.ofRows
private theorem box27029_10_gram20_right_eq : splitChild? row27029Orientation.signs box27029_10_gram20_run0 0 0 3 11 (-88930993175337) true = box27029_10_gram20_right := by decide +kernel

private def box27029_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram20_left.bind (run row27029Orientation.signs 14 0xb3a4a4b3b4a3a341b431b4a0a4b3a053a341a4b0b4a0a3b8b043b431))).map Grid.toRows)
private def box27029_10_gram21_run0 : Option (Grid 12) := box27029_10_gram21_run0Rows.map Grid.ofRows
private theorem box27029_10_gram21_run0_eq : (box27029_10_gram20_left.bind (run row27029Orientation.signs 14 0xb3a4a4b3b4a3a341b431b4a0a4b3a053a341a4b0b4a0a3b8b043b431)) = box27029_10_gram21_run0 := by decide +kernel

private theorem box27029_10_gram21_run : box27029_10_gram20_left.bind (run row27029Orientation.signs 14 0xb3a4a4b3b4a3a341b431b4a0a4b3a053a341a4b0b4a0a3b8b043b431) = box27029_10_gram21_run0 :=
  box27029_10_gram21_run0_eq

def box27029_10_gram21 : Tree 12 := .close 14 0xb3a4a4b3b4a3a341b431b4a0a4b3a053a341a4b0b4a0a3b8b043b431
private theorem box27029_10_gram21_checked : box27029_10_gram21.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram20_left = true :=
  Tree.checkToFrom_close_eq box27029_10_gram21_run (by decide +kernel)

private def box27029_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram20_right.bind (run row27029Orientation.signs 18 0x81a4a184a4b384b3b4a3ba53a341a431a4b0b410a3b8a1b8ba7581b3b75353b1b431b031))).map Grid.toRows)
private def box27029_10_gram22_run0 : Option (Grid 12) := box27029_10_gram22_run0Rows.map Grid.ofRows
private theorem box27029_10_gram22_run0_eq : (box27029_10_gram20_right.bind (run row27029Orientation.signs 18 0x81a4a184a4b384b3b4a3ba53a341a431a4b0b410a3b8a1b8ba7581b3b75353b1b431b031)) = box27029_10_gram22_run0 := by decide +kernel

private theorem box27029_10_gram22_run : box27029_10_gram20_right.bind (run row27029Orientation.signs 18 0x81a4a184a4b384b3b4a3ba53a341a431a4b0b410a3b8a1b8ba7581b3b75353b1b431b031) = box27029_10_gram22_run0 :=
  box27029_10_gram22_run0_eq

def box27029_10_gram22 : Tree 12 := .close 18 0x81a4a184a4b384b3b4a3ba53a341a431a4b0b410a3b8a1b8ba7581b3b75353b1b431b031
private theorem box27029_10_gram22_checked : box27029_10_gram22.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram20_right = true :=
  Tree.checkToFrom_close_eq box27029_10_gram22_run (by decide +kernel)

def box27029_10_gram20 : Tree 12 := .split 5 0xa05373b8a0b1b751b051 3 11 (-88930993175337) box27029_10_gram21 box27029_10_gram22
private theorem box27029_10_gram20_checked : box27029_10_gram20.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram18_right = true :=
  Tree.checkToFrom_split_eq box27029_10_gram20_run box27029_10_gram20_left_eq box27029_10_gram20_right_eq box27029_10_gram21_checked box27029_10_gram22_checked

def box27029_10_gram18 : Tree 12 := .split 2 0xa3b8b483 1 11 (90579369261901) box27029_10_gram19 box27029_10_gram20
private theorem box27029_10_gram18_checked : box27029_10_gram18.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram17_left = true :=
  Tree.checkToFrom_split_eq box27029_10_gram18_run box27029_10_gram18_left_eq box27029_10_gram18_right_eq box27029_10_gram19_checked box27029_10_gram20_checked

private def box27029_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram17_right.bind (run row27029Orientation.signs 21 0x32104283827121b084b3a341b431b031b043b4a1a451ba75a175b75171b5b781b45181b3b25353b1b431))).map Grid.toRows)
private def box27029_10_gram23_run0 : Option (Grid 12) := box27029_10_gram23_run0Rows.map Grid.ofRows
private theorem box27029_10_gram23_run0_eq : (box27029_10_gram17_right.bind (run row27029Orientation.signs 21 0x32104283827121b084b3a341b431b031b043b4a1a451ba75a175b75171b5b781b45181b3b25353b1b431)) = box27029_10_gram23_run0 := by decide +kernel

private theorem box27029_10_gram23_run : box27029_10_gram17_right.bind (run row27029Orientation.signs 21 0x32104283827121b084b3a341b431b031b043b4a1a451ba75a175b75171b5b781b45181b3b25353b1b431) = box27029_10_gram23_run0 :=
  box27029_10_gram23_run0_eq

private def box27029_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram23_run0 0 0 1 11 (90579369261901) false).map Grid.toRows)
private def box27029_10_gram23_left : Option (Grid 12) := box27029_10_gram23_leftRows.map Grid.ofRows
private theorem box27029_10_gram23_left_eq : splitChild? row27029Orientation.signs box27029_10_gram23_run0 0 0 1 11 (90579369261901) false = box27029_10_gram23_left := by decide +kernel

private def box27029_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram23_run0 0 0 1 11 (90579369261901) true).map Grid.toRows)
private def box27029_10_gram23_right : Option (Grid 12) := box27029_10_gram23_rightRows.map Grid.ofRows
private theorem box27029_10_gram23_right_eq : splitChild? row27029Orientation.signs box27029_10_gram23_run0 0 0 1 11 (90579369261901) true = box27029_10_gram23_right := by decide +kernel

private def box27029_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram23_left.bind (run row27029Orientation.signs 29 0x3240321042a992b6329593549254a4b3b9a395a34251423121b05410b210321095baa3b8b2a7ba7593b4a3b150b1b781b751b431b031502121b0))).map Grid.toRows)
private def box27029_10_gram24_run0 : Option (Grid 12) := box27029_10_gram24_run0Rows.map Grid.ofRows
private theorem box27029_10_gram24_run0_eq : (box27029_10_gram23_left.bind (run row27029Orientation.signs 29 0x3240321042a992b6329593549254a4b3b9a395a34251423121b05410b210321095baa3b8b2a7ba7593b4a3b150b1b781b751b431b031502121b0)) = box27029_10_gram24_run0 := by decide +kernel

private theorem box27029_10_gram24_run : box27029_10_gram23_left.bind (run row27029Orientation.signs 29 0x3240321042a992b6329593549254a4b3b9a395a34251423121b05410b210321095baa3b8b2a7ba7593b4a3b150b1b781b751b431b031502121b0) = box27029_10_gram24_run0 :=
  box27029_10_gram24_run0_eq

def box27029_10_gram24 : Tree 12 := .close 29 0x3240321042a992b6329593549254a4b3b9a395a34251423121b05410b210321095baa3b8b2a7ba7593b4a3b150b1b781b751b431b031502121b0
private theorem box27029_10_gram24_checked : box27029_10_gram24.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram23_left = true :=
  Tree.checkToFrom_close_eq box27029_10_gram24_run (by decide +kernel)

private def box27029_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram23_right.bind (run row27029Orientation.signs 32 0xa094a4b3b493a053b943a043b9629062935252b1a0b1b281827121303210b296329593a4a394a4b3b9a395a3b953925360b2935221303210a3b8b2963295ba75a175a3b493a4a4b3b9a395a3b95392539352b75121303210a3b871b53295ba75a3b493a49354a4b395a39253b78121b0541095baa3b8ba75a3b493b4a4b381b353b150b1b751b431b031))).map Grid.toRows)
private def box27029_10_gram25_run0 : Option (Grid 12) := box27029_10_gram25_run0Rows.map Grid.ofRows
private theorem box27029_10_gram25_run0_eq : (box27029_10_gram23_right.bind (run row27029Orientation.signs 32 0xa094a4b3b493a053b943a043b9629062935252b1a0b1b281827121303210b296329593a4a394a4b3b9a395a3b953925360b2935221303210a3b8b2963295ba75a175a3b493a4a4b3b9a395a3b95392539352b75121303210a3b871b53295ba75a3b493a49354a4b395a39253b78121b0541095baa3b8ba75a3b493b4a4b381b353b150b1b751b431b031)) = box27029_10_gram25_run0 := by decide +kernel

private def box27029_10_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram25_run0.bind (run row27029Orientation.signs 32 0xa094a4b3b493a053b943a043b9629062935252b1a0b1b281827121303210b296329593a4a394a4b3b9a395a3b953925360b2935221303210a3b8b2963295ba75a175a3b493a4a4b3b9a3))).map Grid.toRows)
private def box27029_10_gram25_run32 : Option (Grid 12) := box27029_10_gram25_run32Rows.map Grid.ofRows
private theorem box27029_10_gram25_run32_eq : (box27029_10_gram25_run0.bind (run row27029Orientation.signs 32 0xa094a4b3b493a053b943a043b9629062935252b1a0b1b281827121303210b296329593a4a394a4b3b9a395a3b953925360b2935221303210a3b8b2963295ba75a175a3b493a4a4b3b9a3)) = box27029_10_gram25_run32 := by decide +kernel

private def box27029_10_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram25_run32.bind (run row27029Orientation.signs 5 0xa094a4b3b493a053b943))).map Grid.toRows)
private def box27029_10_gram25_run64 : Option (Grid 12) := box27029_10_gram25_run64Rows.map Grid.ofRows
private theorem box27029_10_gram25_run64_eq : (box27029_10_gram25_run32.bind (run row27029Orientation.signs 5 0xa094a4b3b493a053b943)) = box27029_10_gram25_run64 := by decide +kernel

private theorem box27029_10_gram25_run : box27029_10_gram23_right.bind (run row27029Orientation.signs 69 0xa094a4b3b493a053b943a043b9629062935252b1a0b1b281827121303210b296329593a4a394a4b3b9a395a3b953925360b2935221303210a3b8b2963295ba75a175a3b493a4a4b3b9a395a3b95392539352b75121303210a3b871b53295ba75a3b493a49354a4b395a39253b78121b0541095baa3b8ba75a3b493b4a4b381b353b150b1b751b431b031) = box27029_10_gram25_run64 :=
  run_from_eq row27029Orientation.signs 32 37 0xa094a4b3b493a053b943a043b9629062935252b1a0b1b281827121303210b296329593a4a394a4b3b9a395a3b953925360b2935221303210a3b8b2963295ba75a175a3b493a4a4b3b9a395a3b95392539352b75121303210a3b871b53295ba75a3b493a49354a4b395a39253b78121b0541095baa3b8ba75a3b493b4a4b381b353b150b1b751b431b031 box27029_10_gram25_run0_eq (run_from_eq row27029Orientation.signs 32 5 0xa094a4b3b493a053b943a043b9629062935252b1a0b1b281827121303210b296329593a4a394a4b3b9a395a3b953925360b2935221303210a3b8b2963295ba75a175a3b493a4a4b3b9a3 box27029_10_gram25_run32_eq (box27029_10_gram25_run64_eq))

def box27029_10_gram25 : Tree 12 := .close 69 0xa094a4b3b493a053b943a043b9629062935252b1a0b1b281827121303210b296329593a4a394a4b3b9a395a3b953925360b2935221303210a3b8b2963295ba75a175a3b493a4a4b3b9a395a3b95392539352b75121303210a3b871b53295ba75a3b493a49354a4b395a39253b78121b0541095baa3b8ba75a3b493b4a4b381b353b150b1b751b431b031
private theorem box27029_10_gram25_checked : box27029_10_gram25.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram23_right = true :=
  Tree.checkToFrom_close_eq box27029_10_gram25_run (by decide +kernel)

def box27029_10_gram23 : Tree 12 := .split 21 0x32104283827121b084b3a341b431b031b043b4a1a451ba75a175b75171b5b781b45181b3b25353b1b431 1 11 (90579369261901) box27029_10_gram24 box27029_10_gram25
private theorem box27029_10_gram23_checked : box27029_10_gram23.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram17_right = true :=
  Tree.checkToFrom_split_eq box27029_10_gram23_run box27029_10_gram23_left_eq box27029_10_gram23_right_eq box27029_10_gram24_checked box27029_10_gram25_checked

def box27029_10_gram17 : Tree 12 := .split 2 0xa051a1b5 3 11 (-79713096845182) box27029_10_gram18 box27029_10_gram23
private theorem box27029_10_gram17_checked : box27029_10_gram17.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box27029_10_gram17_run box27029_10_gram17_left_eq box27029_10_gram17_right_eq box27029_10_gram18_checked box27029_10_gram23_checked

private def box27029_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram16_right.bind (run row27029Orientation.signs 1 0xb051))).map Grid.toRows)
private def box27029_10_gram26_run0 : Option (Grid 12) := box27029_10_gram26_run0Rows.map Grid.ofRows
private theorem box27029_10_gram26_run0_eq : (box27029_10_gram16_right.bind (run row27029Orientation.signs 1 0xb051)) = box27029_10_gram26_run0 := by decide +kernel

private theorem box27029_10_gram26_run : box27029_10_gram16_right.bind (run row27029Orientation.signs 1 0xb051) = box27029_10_gram26_run0 :=
  box27029_10_gram26_run0_eq

private def box27029_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram26_run0 0 0 3 11 (-79713096845182) false).map Grid.toRows)
private def box27029_10_gram26_left : Option (Grid 12) := box27029_10_gram26_leftRows.map Grid.ofRows
private theorem box27029_10_gram26_left_eq : splitChild? row27029Orientation.signs box27029_10_gram26_run0 0 0 3 11 (-79713096845182) false = box27029_10_gram26_left := by decide +kernel

private def box27029_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram26_run0 0 0 3 11 (-79713096845182) true).map Grid.toRows)
private def box27029_10_gram26_right : Option (Grid 12) := box27029_10_gram26_rightRows.map Grid.ofRows
private theorem box27029_10_gram26_right_eq : splitChild? row27029Orientation.signs box27029_10_gram26_run0 0 0 3 11 (-79713096845182) true = box27029_10_gram26_right := by decide +kernel

private def box27029_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram26_left.bind (run row27029Orientation.signs 7 0xa0515410a05350b1a3b8b043b431))).map Grid.toRows)
private def box27029_10_gram27_run0 : Option (Grid 12) := box27029_10_gram27_run0Rows.map Grid.ofRows
private theorem box27029_10_gram27_run0_eq : (box27029_10_gram26_left.bind (run row27029Orientation.signs 7 0xa0515410a05350b1a3b8b043b431)) = box27029_10_gram27_run0 := by decide +kernel

private theorem box27029_10_gram27_run : box27029_10_gram26_left.bind (run row27029Orientation.signs 7 0xa0515410a05350b1a3b8b043b431) = box27029_10_gram27_run0 :=
  box27029_10_gram27_run0_eq

private def box27029_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram27_run0 0 0 1 11 (111901607235151) false).map Grid.toRows)
private def box27029_10_gram27_left : Option (Grid 12) := box27029_10_gram27_leftRows.map Grid.ofRows
private theorem box27029_10_gram27_left_eq : splitChild? row27029Orientation.signs box27029_10_gram27_run0 0 0 1 11 (111901607235151) false = box27029_10_gram27_left := by decide +kernel

private def box27029_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram27_run0 0 0 1 11 (111901607235151) true).map Grid.toRows)
private def box27029_10_gram27_right : Option (Grid 12) := box27029_10_gram27_rightRows.map Grid.ofRows
private theorem box27029_10_gram27_right_eq : splitChild? row27029Orientation.signs box27029_10_gram27_run0 0 0 1 11 (111901607235151) true = box27029_10_gram27_right := by decide +kernel

private def box27029_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram27_left.bind (run row27029Orientation.signs 19 0xa1b5ba43a143a341a3b8a4b3ba43a341a4b3a341a4b3a341a4b0b4a0a1b5a0b1b451b431b031))).map Grid.toRows)
private def box27029_10_gram28_run0 : Option (Grid 12) := box27029_10_gram28_run0Rows.map Grid.ofRows
private theorem box27029_10_gram28_run0_eq : (box27029_10_gram27_left.bind (run row27029Orientation.signs 19 0xa1b5ba43a143a341a3b8a4b3ba43a341a4b3a341a4b3a341a4b0b4a0a1b5a0b1b451b431b031)) = box27029_10_gram28_run0 := by decide +kernel

private theorem box27029_10_gram28_run : box27029_10_gram27_left.bind (run row27029Orientation.signs 19 0xa1b5ba43a143a341a3b8a4b3ba43a341a4b3a341a4b3a341a4b0b4a0a1b5a0b1b451b431b031) = box27029_10_gram28_run0 :=
  box27029_10_gram28_run0_eq

def box27029_10_gram28 : Tree 12 := .close 19 0xa1b5ba43a143a341a3b8a4b3ba43a341a4b3a341a4b3a341a4b0b4a0a1b5a0b1b451b431b031
private theorem box27029_10_gram28_checked : box27029_10_gram28.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram27_left = true :=
  Tree.checkToFrom_close_eq box27029_10_gram28_run (by decide +kernel)

private def box27029_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram27_right.bind (run row27029Orientation.signs 11 0xa3b4a4b3ba43a341a4b0b4a0a0b1b451b051b431b031))).map Grid.toRows)
private def box27029_10_gram29_run0 : Option (Grid 12) := box27029_10_gram29_run0Rows.map Grid.ofRows
private theorem box27029_10_gram29_run0_eq : (box27029_10_gram27_right.bind (run row27029Orientation.signs 11 0xa3b4a4b3ba43a341a4b0b4a0a0b1b451b051b431b031)) = box27029_10_gram29_run0 := by decide +kernel

private theorem box27029_10_gram29_run : box27029_10_gram27_right.bind (run row27029Orientation.signs 11 0xa3b4a4b3ba43a341a4b0b4a0a0b1b451b051b431b031) = box27029_10_gram29_run0 :=
  box27029_10_gram29_run0_eq

def box27029_10_gram29 : Tree 12 := .close 11 0xa3b4a4b3ba43a341a4b0b4a0a0b1b451b051b431b031
private theorem box27029_10_gram29_checked : box27029_10_gram29.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram27_right = true :=
  Tree.checkToFrom_close_eq box27029_10_gram29_run (by decide +kernel)

def box27029_10_gram27 : Tree 12 := .split 7 0xa0515410a05350b1a3b8b043b431 1 11 (111901607235151) box27029_10_gram28 box27029_10_gram29
private theorem box27029_10_gram27_checked : box27029_10_gram27.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram26_left = true :=
  Tree.checkToFrom_split_eq box27029_10_gram27_run box27029_10_gram27_left_eq box27029_10_gram27_right_eq box27029_10_gram28_checked box27029_10_gram29_checked

private def box27029_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram26_right.bind (run row27029Orientation.signs 1 0xa051))).map Grid.toRows)
private def box27029_10_gram30_run0 : Option (Grid 12) := box27029_10_gram30_run0Rows.map Grid.ofRows
private theorem box27029_10_gram30_run0_eq : (box27029_10_gram26_right.bind (run row27029Orientation.signs 1 0xa051)) = box27029_10_gram30_run0 := by decide +kernel

private theorem box27029_10_gram30_run : box27029_10_gram26_right.bind (run row27029Orientation.signs 1 0xa051) = box27029_10_gram30_run0 :=
  box27029_10_gram30_run0_eq

private def box27029_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram30_run0 0 0 1 11 (111901607235151) false).map Grid.toRows)
private def box27029_10_gram30_left : Option (Grid 12) := box27029_10_gram30_leftRows.map Grid.ofRows
private theorem box27029_10_gram30_left_eq : splitChild? row27029Orientation.signs box27029_10_gram30_run0 0 0 1 11 (111901607235151) false = box27029_10_gram30_left := by decide +kernel

private def box27029_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram30_run0 0 0 1 11 (111901607235151) true).map Grid.toRows)
private def box27029_10_gram30_right : Option (Grid 12) := box27029_10_gram30_rightRows.map Grid.ofRows
private theorem box27029_10_gram30_right_eq : splitChild? row27029Orientation.signs box27029_10_gram30_run0 0 0 1 11 (111901607235151) true = box27029_10_gram30_right := by decide +kernel

private def box27029_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram30_left.bind (run row27029Orientation.signs 32 0x10b3b051504154a0a053a043a041a3b8ba75a3b4a8b3a4b3b4a3b783b753a143a3b873a5ba75a3b4a4b3b783b75373b873a5ba75a3b4b783ba53b75373a5a3b4a341a4b884b3b431b41053b150b1b451b031))).map Grid.toRows)
private def box27029_10_gram31_run0 : Option (Grid 12) := box27029_10_gram31_run0Rows.map Grid.ofRows
private theorem box27029_10_gram31_run0_eq : (box27029_10_gram30_left.bind (run row27029Orientation.signs 32 0x10b3b051504154a0a053a043a041a3b8ba75a3b4a8b3a4b3b4a3b783b753a143a3b873a5ba75a3b4a4b3b783b75373b873a5ba75a3b4b783ba53b75373a5a3b4a341a4b884b3b431b41053b150b1b451b031)) = box27029_10_gram31_run0 := by decide +kernel

private def box27029_10_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram31_run0.bind (run row27029Orientation.signs 9 0x10b3b051504154a0a053a043a041a3b8ba75))).map Grid.toRows)
private def box27029_10_gram31_run32 : Option (Grid 12) := box27029_10_gram31_run32Rows.map Grid.ofRows
private theorem box27029_10_gram31_run32_eq : (box27029_10_gram31_run0.bind (run row27029Orientation.signs 9 0x10b3b051504154a0a053a043a041a3b8ba75)) = box27029_10_gram31_run32 := by decide +kernel

private theorem box27029_10_gram31_run : box27029_10_gram30_left.bind (run row27029Orientation.signs 41 0x10b3b051504154a0a053a043a041a3b8ba75a3b4a8b3a4b3b4a3b783b753a143a3b873a5ba75a3b4a4b3b783b75373b873a5ba75a3b4b783ba53b75373a5a3b4a341a4b884b3b431b41053b150b1b451b031) = box27029_10_gram31_run32 :=
  run_from_eq row27029Orientation.signs 32 9 0x10b3b051504154a0a053a043a041a3b8ba75a3b4a8b3a4b3b4a3b783b753a143a3b873a5ba75a3b4a4b3b783b75373b873a5ba75a3b4b783ba53b75373a5a3b4a341a4b884b3b431b41053b150b1b451b031 box27029_10_gram31_run0_eq (box27029_10_gram31_run32_eq)

def box27029_10_gram31 : Tree 12 := .close 41 0x10b3b051504154a0a053a043a041a3b8ba75a3b4a8b3a4b3b4a3b783b753a143a3b873a5ba75a3b4a4b3b783b75373b873a5ba75a3b4b783ba53b75373a5a3b4a341a4b884b3b431b41053b150b1b451b031
private theorem box27029_10_gram31_checked : box27029_10_gram31.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram30_left = true :=
  Tree.checkToFrom_close_eq box27029_10_gram31_run (by decide +kernel)

private def box27029_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram30_right.bind (run row27029Orientation.signs 7 0xb053b451a4b0541050b1b431b031))).map Grid.toRows)
private def box27029_10_gram32_run0 : Option (Grid 12) := box27029_10_gram32_run0Rows.map Grid.ofRows
private theorem box27029_10_gram32_run0_eq : (box27029_10_gram30_right.bind (run row27029Orientation.signs 7 0xb053b451a4b0541050b1b431b031)) = box27029_10_gram32_run0 := by decide +kernel

private theorem box27029_10_gram32_run : box27029_10_gram30_right.bind (run row27029Orientation.signs 7 0xb053b451a4b0541050b1b431b031) = box27029_10_gram32_run0 :=
  box27029_10_gram32_run0_eq

private def box27029_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram32_run0 0 0 3 11 (-70495200515027) false).map Grid.toRows)
private def box27029_10_gram32_left : Option (Grid 12) := box27029_10_gram32_leftRows.map Grid.ofRows
private theorem box27029_10_gram32_left_eq : splitChild? row27029Orientation.signs box27029_10_gram32_run0 0 0 3 11 (-70495200515027) false = box27029_10_gram32_left := by decide +kernel

private def box27029_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram32_run0 0 0 3 11 (-70495200515027) true).map Grid.toRows)
private def box27029_10_gram32_right : Option (Grid 12) := box27029_10_gram32_rightRows.map Grid.ofRows
private theorem box27029_10_gram32_right_eq : splitChild? row27029Orientation.signs box27029_10_gram32_run0 0 0 3 11 (-70495200515027) true = box27029_10_gram32_right := by decide +kernel

private def box27029_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram32_left.bind (run row27029Orientation.signs 13 0xa143a341a1b5a4b3ba43b451a4b05410a3b8b04350b1b431b031))).map Grid.toRows)
private def box27029_10_gram33_run0 : Option (Grid 12) := box27029_10_gram33_run0Rows.map Grid.ofRows
private theorem box27029_10_gram33_run0_eq : (box27029_10_gram32_left.bind (run row27029Orientation.signs 13 0xa143a341a1b5a4b3ba43b451a4b05410a3b8b04350b1b431b031)) = box27029_10_gram33_run0 := by decide +kernel

private theorem box27029_10_gram33_run : box27029_10_gram32_left.bind (run row27029Orientation.signs 13 0xa143a341a1b5a4b3ba43b451a4b05410a3b8b04350b1b431b031) = box27029_10_gram33_run0 :=
  box27029_10_gram33_run0_eq

def box27029_10_gram33 : Tree 12 := .close 13 0xa143a341a1b5a4b3ba43b451a4b05410a3b8b04350b1b431b031
private theorem box27029_10_gram33_checked : box27029_10_gram33.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram32_left = true :=
  Tree.checkToFrom_close_eq box27029_10_gram33_run (by decide +kernel)

private def box27029_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram32_right.bind (run row27029Orientation.signs 14 0x10a3a143a043a3b8a3b4a084ba438043a341a4b8a0b4a4b384b3b431))).map Grid.toRows)
private def box27029_10_gram34_run0 : Option (Grid 12) := box27029_10_gram34_run0Rows.map Grid.ofRows
private theorem box27029_10_gram34_run0_eq : (box27029_10_gram32_right.bind (run row27029Orientation.signs 14 0x10a3a143a043a3b8a3b4a084ba438043a341a4b8a0b4a4b384b3b431)) = box27029_10_gram34_run0 := by decide +kernel

private theorem box27029_10_gram34_run : box27029_10_gram32_right.bind (run row27029Orientation.signs 14 0x10a3a143a043a3b8a3b4a084ba438043a341a4b8a0b4a4b384b3b431) = box27029_10_gram34_run0 :=
  box27029_10_gram34_run0_eq

def box27029_10_gram34 : Tree 12 := .close 14 0x10a3a143a043a3b8a3b4a084ba438043a341a4b8a0b4a4b384b3b431
private theorem box27029_10_gram34_checked : box27029_10_gram34.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram32_right = true :=
  Tree.checkToFrom_close_eq box27029_10_gram34_run (by decide +kernel)

def box27029_10_gram32 : Tree 12 := .split 7 0xb053b451a4b0541050b1b431b031 3 11 (-70495200515027) box27029_10_gram33 box27029_10_gram34
private theorem box27029_10_gram32_checked : box27029_10_gram32.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram30_right = true :=
  Tree.checkToFrom_split_eq box27029_10_gram32_run box27029_10_gram32_left_eq box27029_10_gram32_right_eq box27029_10_gram33_checked box27029_10_gram34_checked

def box27029_10_gram30 : Tree 12 := .split 1 0xa051 1 11 (111901607235151) box27029_10_gram31 box27029_10_gram32
private theorem box27029_10_gram30_checked : box27029_10_gram30.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram26_right = true :=
  Tree.checkToFrom_split_eq box27029_10_gram30_run box27029_10_gram30_left_eq box27029_10_gram30_right_eq box27029_10_gram31_checked box27029_10_gram32_checked

def box27029_10_gram26 : Tree 12 := .split 1 0xb051 3 11 (-79713096845182) box27029_10_gram27 box27029_10_gram30
private theorem box27029_10_gram26_checked : box27029_10_gram26.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box27029_10_gram26_run box27029_10_gram26_left_eq box27029_10_gram26_right_eq box27029_10_gram27_checked box27029_10_gram30_checked

def box27029_10_gram16 : Tree 12 := .split 2 0xa053a3b8 1 11 (101240488248526) box27029_10_gram17 box27029_10_gram26
theorem box27029_10_gram16_checked : box27029_10_gram16.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram15_left = true :=
  Tree.checkToFrom_split_eq box27029_10_gram16_run box27029_10_gram16_left_eq box27029_10_gram16_right_eq box27029_10_gram17_checked box27029_10_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
