module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12076Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12076Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12076 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12076_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12076Pattern row12076Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box12076_11_start : Option (Grid 12) := box12076_11_startRows.map Grid.ofRows
private theorem box12076_11_start_eq : (some (angleStart row12076Pattern row12076Cuts (207851678114774, 208221114021707))) = box12076_11_start := by decide +kernel

private def box12076_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_11_start.bind (run row12076Orientation.signs 13 0xa3b7b3a761302130a3b7b3a73260a3b7b3a760323260a1747263))).map Grid.toRows)
private def box12076_11_gram0_run0 : Option (Grid 12) := box12076_11_gram0_run0Rows.map Grid.ofRows
private theorem box12076_11_gram0_run0_eq : (box12076_11_start.bind (run row12076Orientation.signs 13 0xa3b7b3a761302130a3b7b3a73260a3b7b3a760323260a1747263)) = box12076_11_gram0_run0 := by decide +kernel

private theorem box12076_11_gram0_run : box12076_11_start.bind (run row12076Orientation.signs 13 0xa3b7b3a761302130a3b7b3a73260a3b7b3a760323260a1747263) = box12076_11_gram0_run0 :=
  box12076_11_gram0_run0_eq

private def box12076_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_11_gram0_run0 0 0 6 10 (-116858542213403) false).map Grid.toRows)
private def box12076_11_gram0_left : Option (Grid 12) := box12076_11_gram0_leftRows.map Grid.ofRows
private theorem box12076_11_gram0_left_eq : splitChild? row12076Orientation.signs box12076_11_gram0_run0 0 0 6 10 (-116858542213403) false = box12076_11_gram0_left := by decide +kernel

private def box12076_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_11_gram0_run0 0 0 6 10 (-116858542213403) true).map Grid.toRows)
private def box12076_11_gram0_right : Option (Grid 12) := box12076_11_gram0_rightRows.map Grid.ofRows
private theorem box12076_11_gram0_right_eq : splitChild? row12076Orientation.signs box12076_11_gram0_run0 0 0 6 10 (-116858542213403) true = box12076_11_gram0_right := by decide +kernel

private def box12076_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_11_gram0_left.bind (run row12076Orientation.signs 5 0xa7b6a6b776baa6b776ba))).map Grid.toRows)
private def box12076_11_gram1_run0 : Option (Grid 12) := box12076_11_gram1_run0Rows.map Grid.ofRows
private theorem box12076_11_gram1_run0_eq : (box12076_11_gram0_left.bind (run row12076Orientation.signs 5 0xa7b6a6b776baa6b776ba)) = box12076_11_gram1_run0 := by decide +kernel

private theorem box12076_11_gram1_run : box12076_11_gram0_left.bind (run row12076Orientation.signs 5 0xa7b6a6b776baa6b776ba) = box12076_11_gram1_run0 :=
  box12076_11_gram1_run0_eq

def box12076_11_gram1 : Tree 12 := .close 5 0xa7b6a6b776baa6b776ba
private theorem box12076_11_gram1_checked : box12076_11_gram1.checkToFrom row12076Orientation.signs (fun _ => false) box12076_11_gram0_left = true :=
  Tree.checkToFrom_close_eq box12076_11_gram1_run (by decide +kernel)

private theorem box12076_11_gram2_run : box12076_11_gram0_right.bind (run row12076Orientation.signs 0 0x0) = box12076_11_gram0_right :=
  run_from_zero row12076Orientation.signs 0 box12076_11_gram0_right

private def box12076_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_11_gram0_right 0 0 8 10 (-102540643550480) false).map Grid.toRows)
private def box12076_11_gram2_left : Option (Grid 12) := box12076_11_gram2_leftRows.map Grid.ofRows
private theorem box12076_11_gram2_left_eq : splitChild? row12076Orientation.signs box12076_11_gram0_right 0 0 8 10 (-102540643550480) false = box12076_11_gram2_left := by decide +kernel

private def box12076_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_11_gram0_right 0 0 8 10 (-102540643550480) true).map Grid.toRows)
private def box12076_11_gram2_right : Option (Grid 12) := box12076_11_gram2_rightRows.map Grid.ofRows
private theorem box12076_11_gram2_right_eq : splitChild? row12076Orientation.signs box12076_11_gram0_right 0 0 8 10 (-102540643550480) true = box12076_11_gram2_right := by decide +kernel

private def box12076_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_11_gram2_left.bind (run row12076Orientation.signs 1 0xb4a8))).map Grid.toRows)
private def box12076_11_gram3_run0 : Option (Grid 12) := box12076_11_gram3_run0Rows.map Grid.ofRows
private theorem box12076_11_gram3_run0_eq : (box12076_11_gram2_left.bind (run row12076Orientation.signs 1 0xb4a8)) = box12076_11_gram3_run0 := by decide +kernel

private theorem box12076_11_gram3_run : box12076_11_gram2_left.bind (run row12076Orientation.signs 1 0xb4a8) = box12076_11_gram3_run0 :=
  box12076_11_gram3_run0_eq

private def box12076_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_11_gram3_run0 0 0 6 10 (-71177256309251) false).map Grid.toRows)
private def box12076_11_gram3_left : Option (Grid 12) := box12076_11_gram3_leftRows.map Grid.ofRows
private theorem box12076_11_gram3_left_eq : splitChild? row12076Orientation.signs box12076_11_gram3_run0 0 0 6 10 (-71177256309251) false = box12076_11_gram3_left := by decide +kernel

private def box12076_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_11_gram3_run0 0 0 6 10 (-71177256309251) true).map Grid.toRows)
private def box12076_11_gram3_right : Option (Grid 12) := box12076_11_gram3_rightRows.map Grid.ofRows
private theorem box12076_11_gram3_right_eq : splitChild? row12076Orientation.signs box12076_11_gram3_run0 0 0 6 10 (-71177256309251) true = box12076_11_gram3_right := by decide +kernel

private def box12076_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_11_gram3_left.bind (run row12076Orientation.signs 4 0x63baa3b7b3a7a386))).map Grid.toRows)
private def box12076_11_gram4_run0 : Option (Grid 12) := box12076_11_gram4_run0Rows.map Grid.ofRows
private theorem box12076_11_gram4_run0_eq : (box12076_11_gram3_left.bind (run row12076Orientation.signs 4 0x63baa3b7b3a7a386)) = box12076_11_gram4_run0 := by decide +kernel

private theorem box12076_11_gram4_run : box12076_11_gram3_left.bind (run row12076Orientation.signs 4 0x63baa3b7b3a7a386) = box12076_11_gram4_run0 :=
  box12076_11_gram4_run0_eq

def box12076_11_gram4 : Tree 12 := .close 4 0x63baa3b7b3a7a386
private theorem box12076_11_gram4_checked : box12076_11_gram4.checkToFrom row12076Orientation.signs (fun _ => false) box12076_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box12076_11_gram4_run (by decide +kernel)

private def box12076_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_11_gram3_right.bind (run row12076Orientation.signs 2 0x82a6a896))).map Grid.toRows)
private def box12076_11_gram5_run0 : Option (Grid 12) := box12076_11_gram5_run0Rows.map Grid.ofRows
private theorem box12076_11_gram5_run0_eq : (box12076_11_gram3_right.bind (run row12076Orientation.signs 2 0x82a6a896)) = box12076_11_gram5_run0 := by decide +kernel

private theorem box12076_11_gram5_run : box12076_11_gram3_right.bind (run row12076Orientation.signs 2 0x82a6a896) = box12076_11_gram5_run0 :=
  box12076_11_gram5_run0_eq

private def box12076_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_11_gram5_run0 0 0 8 10 (-133806163852712) false).map Grid.toRows)
private def box12076_11_gram5_left : Option (Grid 12) := box12076_11_gram5_leftRows.map Grid.ofRows
private theorem box12076_11_gram5_left_eq : splitChild? row12076Orientation.signs box12076_11_gram5_run0 0 0 8 10 (-133806163852712) false = box12076_11_gram5_left := by decide +kernel

private def box12076_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_11_gram5_run0 0 0 8 10 (-133806163852712) true).map Grid.toRows)
private def box12076_11_gram5_right : Option (Grid 12) := box12076_11_gram5_rightRows.map Grid.ofRows
private theorem box12076_11_gram5_right_eq : splitChild? row12076Orientation.signs box12076_11_gram5_run0 0 0 8 10 (-133806163852712) true = box12076_11_gram5_right := by decide +kernel

private def box12076_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_11_gram5_left.bind (run row12076Orientation.signs 32 0xa16461a2a192a13232a061302130a0b863a832a86498a3b7b3a782a632a6a896a986a3869286a2856194b084a683a073b063706391a2403184ba43bab4a864a863a8a3b7b3a782a6a986a38682a5a285))).map Grid.toRows)
private def box12076_11_gram6_run0 : Option (Grid 12) := box12076_11_gram6_run0Rows.map Grid.ofRows
private theorem box12076_11_gram6_run0_eq : (box12076_11_gram5_left.bind (run row12076Orientation.signs 32 0xa16461a2a192a13232a061302130a0b863a832a86498a3b7b3a782a632a6a896a986a3869286a2856194b084a683a073b063706391a2403184ba43bab4a864a863a8a3b7b3a782a6a986a38682a5a285)) = box12076_11_gram6_run0 := by decide +kernel

private def box12076_11_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_11_gram6_run0.bind (run row12076Orientation.signs 8 0xa16461a2a192a13232a061302130a0b8))).map Grid.toRows)
private def box12076_11_gram6_run32 : Option (Grid 12) := box12076_11_gram6_run32Rows.map Grid.ofRows
private theorem box12076_11_gram6_run32_eq : (box12076_11_gram6_run0.bind (run row12076Orientation.signs 8 0xa16461a2a192a13232a061302130a0b8)) = box12076_11_gram6_run32 := by decide +kernel

private theorem box12076_11_gram6_run : box12076_11_gram5_left.bind (run row12076Orientation.signs 40 0xa16461a2a192a13232a061302130a0b863a832a86498a3b7b3a782a632a6a896a986a3869286a2856194b084a683a073b063706391a2403184ba43bab4a864a863a8a3b7b3a782a6a986a38682a5a285) = box12076_11_gram6_run32 :=
  run_from_eq row12076Orientation.signs 32 8 0xa16461a2a192a13232a061302130a0b863a832a86498a3b7b3a782a632a6a896a986a3869286a2856194b084a683a073b063706391a2403184ba43bab4a864a863a8a3b7b3a782a6a986a38682a5a285 box12076_11_gram6_run0_eq (box12076_11_gram6_run32_eq)

def box12076_11_gram6 : Tree 12 := .close 40 0xa16461a2a192a13232a061302130a0b863a832a86498a3b7b3a782a632a6a896a986a3869286a2856194b084a683a073b063706391a2403184ba43bab4a864a863a8a3b7b3a782a6a986a38682a5a285
private theorem box12076_11_gram6_checked : box12076_11_gram6.checkToFrom row12076Orientation.signs (fun _ => false) box12076_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box12076_11_gram6_run (by decide +kernel)

private theorem box12076_11_gram7_run : box12076_11_gram5_right.bind (run row12076Orientation.signs 0 0x0) = box12076_11_gram5_right :=
  run_from_zero row12076Orientation.signs 0 box12076_11_gram5_right

private def box12076_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_11_gram5_right 0 0 6 10 (-48336613357175) false).map Grid.toRows)
private def box12076_11_gram7_left : Option (Grid 12) := box12076_11_gram7_leftRows.map Grid.ofRows
private theorem box12076_11_gram7_left_eq : splitChild? row12076Orientation.signs box12076_11_gram5_right 0 0 6 10 (-48336613357175) false = box12076_11_gram7_left := by decide +kernel

private def box12076_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_11_gram5_right 0 0 6 10 (-48336613357175) true).map Grid.toRows)
private def box12076_11_gram7_right : Option (Grid 12) := box12076_11_gram7_rightRows.map Grid.ofRows
private theorem box12076_11_gram7_right_eq : splitChild? row12076Orientation.signs box12076_11_gram5_right 0 0 6 10 (-48336613357175) true = box12076_11_gram7_right := by decide +kernel

private def box12076_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_11_gram7_left.bind (run row12076Orientation.signs 7 0x304143bab3a7b3a6a386a37676ba))).map Grid.toRows)
private def box12076_11_gram8_run0 : Option (Grid 12) := box12076_11_gram8_run0Rows.map Grid.ofRows
private theorem box12076_11_gram8_run0_eq : (box12076_11_gram7_left.bind (run row12076Orientation.signs 7 0x304143bab3a7b3a6a386a37676ba)) = box12076_11_gram8_run0 := by decide +kernel

private theorem box12076_11_gram8_run : box12076_11_gram7_left.bind (run row12076Orientation.signs 7 0x304143bab3a7b3a6a386a37676ba) = box12076_11_gram8_run0 :=
  box12076_11_gram8_run0_eq

def box12076_11_gram8 : Tree 12 := .close 7 0x304143bab3a7b3a6a386a37676ba
private theorem box12076_11_gram8_checked : box12076_11_gram8.checkToFrom row12076Orientation.signs (fun _ => false) box12076_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box12076_11_gram8_run (by decide +kernel)

private def box12076_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_11_gram7_right.bind (run row12076Orientation.signs 5 0xa28597a476ba82a6a986))).map Grid.toRows)
private def box12076_11_gram9_run0 : Option (Grid 12) := box12076_11_gram9_run0Rows.map Grid.ofRows
private theorem box12076_11_gram9_run0_eq : (box12076_11_gram7_right.bind (run row12076Orientation.signs 5 0xa28597a476ba82a6a986)) = box12076_11_gram9_run0 := by decide +kernel

private theorem box12076_11_gram9_run : box12076_11_gram7_right.bind (run row12076Orientation.signs 5 0xa28597a476ba82a6a986) = box12076_11_gram9_run0 :=
  box12076_11_gram9_run0_eq

private def box12076_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_11_gram9_run0 0 0 8 10 (-118173403701596) false).map Grid.toRows)
private def box12076_11_gram9_left : Option (Grid 12) := box12076_11_gram9_leftRows.map Grid.ofRows
private theorem box12076_11_gram9_left_eq : splitChild? row12076Orientation.signs box12076_11_gram9_run0 0 0 8 10 (-118173403701596) false = box12076_11_gram9_left := by decide +kernel

private def box12076_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_11_gram9_run0 0 0 8 10 (-118173403701596) true).map Grid.toRows)
private def box12076_11_gram9_right : Option (Grid 12) := box12076_11_gram9_rightRows.map Grid.ofRows
private theorem box12076_11_gram9_right_eq : splitChild? row12076Orientation.signs box12076_11_gram9_run0 0 0 8 10 (-118173403701596) true = box12076_11_gram9_right := by decide +kernel

private def box12076_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_11_gram9_left.bind (run row12076Orientation.signs 28 0x91a2a163a3b7b3a77295619487a391a2213075a863a832a86498a3b7b3a792a682a6a28587ba84ba65a964a8a3b7b3a797a682a6a986a386))).map Grid.toRows)
private def box12076_11_gram10_run0 : Option (Grid 12) := box12076_11_gram10_run0Rows.map Grid.ofRows
private theorem box12076_11_gram10_run0_eq : (box12076_11_gram9_left.bind (run row12076Orientation.signs 28 0x91a2a163a3b7b3a77295619487a391a2213075a863a832a86498a3b7b3a792a682a6a28587ba84ba65a964a8a3b7b3a797a682a6a986a386)) = box12076_11_gram10_run0 := by decide +kernel

private theorem box12076_11_gram10_run : box12076_11_gram9_left.bind (run row12076Orientation.signs 28 0x91a2a163a3b7b3a77295619487a391a2213075a863a832a86498a3b7b3a792a682a6a28587ba84ba65a964a8a3b7b3a797a682a6a986a386) = box12076_11_gram10_run0 :=
  box12076_11_gram10_run0_eq

private def box12076_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_11_gram10_run0 0 0 6 10 (-36916291881137) false).map Grid.toRows)
private def box12076_11_gram10_left : Option (Grid 12) := box12076_11_gram10_leftRows.map Grid.ofRows
private theorem box12076_11_gram10_left_eq : splitChild? row12076Orientation.signs box12076_11_gram10_run0 0 0 6 10 (-36916291881137) false = box12076_11_gram10_left := by decide +kernel

private def box12076_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_11_gram10_run0 0 0 6 10 (-36916291881137) true).map Grid.toRows)
private def box12076_11_gram10_right : Option (Grid 12) := box12076_11_gram10_rightRows.map Grid.ofRows
private theorem box12076_11_gram10_right_eq : splitChild? row12076Orientation.signs box12076_11_gram10_run0 0 0 6 10 (-36916291881137) true = box12076_11_gram10_right := by decide +kernel

private def box12076_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_11_gram10_left.bind (run row12076Orientation.signs 6 0xa67376ba63baa3b7b3a7a386))).map Grid.toRows)
private def box12076_11_gram11_run0 : Option (Grid 12) := box12076_11_gram11_run0Rows.map Grid.ofRows
private theorem box12076_11_gram11_run0_eq : (box12076_11_gram10_left.bind (run row12076Orientation.signs 6 0xa67376ba63baa3b7b3a7a386)) = box12076_11_gram11_run0 := by decide +kernel

private theorem box12076_11_gram11_run : box12076_11_gram10_left.bind (run row12076Orientation.signs 6 0xa67376ba63baa3b7b3a7a386) = box12076_11_gram11_run0 :=
  box12076_11_gram11_run0_eq

def box12076_11_gram11 : Tree 12 := .close 6 0xa67376ba63baa3b7b3a7a386
private theorem box12076_11_gram11_checked : box12076_11_gram11.checkToFrom row12076Orientation.signs (fun _ => false) box12076_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box12076_11_gram11_run (by decide +kernel)

private def box12076_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_11_gram10_right.bind (run row12076Orientation.signs 25 0x619491746174978391a261a2a192615251329721213065a832a8a3b7b3a787a693a692a682a672a632a6a986a38651a29741))).map Grid.toRows)
private def box12076_11_gram12_run0 : Option (Grid 12) := box12076_11_gram12_run0Rows.map Grid.ofRows
private theorem box12076_11_gram12_run0_eq : (box12076_11_gram10_right.bind (run row12076Orientation.signs 25 0x619491746174978391a261a2a192615251329721213065a832a8a3b7b3a787a693a692a682a672a632a6a986a38651a29741)) = box12076_11_gram12_run0 := by decide +kernel

private theorem box12076_11_gram12_run : box12076_11_gram10_right.bind (run row12076Orientation.signs 25 0x619491746174978391a261a2a192615251329721213065a832a8a3b7b3a787a693a692a682a672a632a6a986a38651a29741) = box12076_11_gram12_run0 :=
  box12076_11_gram12_run0_eq

def box12076_11_gram12 : Tree 12 := .close 25 0x619491746174978391a261a2a192615251329721213065a832a8a3b7b3a787a693a692a682a672a632a6a986a38651a29741
private theorem box12076_11_gram12_checked : box12076_11_gram12.checkToFrom row12076Orientation.signs (fun _ => false) box12076_11_gram10_right = true :=
  Tree.checkToFrom_close_eq box12076_11_gram12_run (by decide +kernel)

def box12076_11_gram10 : Tree 12 := .split 28 0x91a2a163a3b7b3a77295619487a391a2213075a863a832a86498a3b7b3a792a682a6a28587ba84ba65a964a8a3b7b3a797a682a6a986a386 6 10 (-36916291881137) box12076_11_gram11 box12076_11_gram12
private theorem box12076_11_gram10_checked : box12076_11_gram10.checkToFrom row12076Orientation.signs (fun _ => false) box12076_11_gram9_left = true :=
  Tree.checkToFrom_split_eq box12076_11_gram10_run box12076_11_gram10_left_eq box12076_11_gram10_right_eq box12076_11_gram11_checked box12076_11_gram12_checked

private theorem box12076_11_gram13_run : box12076_11_gram9_right.bind (run row12076Orientation.signs 0 0x0) = box12076_11_gram9_right :=
  run_from_zero row12076Orientation.signs 0 box12076_11_gram9_right

private def box12076_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_11_gram9_right 0 0 6 10 (-36916291881137) false).map Grid.toRows)
private def box12076_11_gram13_left : Option (Grid 12) := box12076_11_gram13_leftRows.map Grid.ofRows
private theorem box12076_11_gram13_left_eq : splitChild? row12076Orientation.signs box12076_11_gram9_right 0 0 6 10 (-36916291881137) false = box12076_11_gram13_left := by decide +kernel

private def box12076_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_11_gram9_right 0 0 6 10 (-36916291881137) true).map Grid.toRows)
private def box12076_11_gram13_right : Option (Grid 12) := box12076_11_gram13_rightRows.map Grid.ofRows
private theorem box12076_11_gram13_right_eq : splitChild? row12076Orientation.signs box12076_11_gram9_right 0 0 6 10 (-36916291881137) true = box12076_11_gram13_right := by decide +kernel

private def box12076_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_11_gram13_left.bind (run row12076Orientation.signs 21 0x2041423140312130321043bab3a74297219797a672a632a642969286a376a28576ba64a982a6a986a386))).map Grid.toRows)
private def box12076_11_gram14_run0 : Option (Grid 12) := box12076_11_gram14_run0Rows.map Grid.ofRows
private theorem box12076_11_gram14_run0_eq : (box12076_11_gram13_left.bind (run row12076Orientation.signs 21 0x2041423140312130321043bab3a74297219797a672a632a642969286a376a28576ba64a982a6a986a386)) = box12076_11_gram14_run0 := by decide +kernel

private theorem box12076_11_gram14_run : box12076_11_gram13_left.bind (run row12076Orientation.signs 21 0x2041423140312130321043bab3a74297219797a672a632a642969286a376a28576ba64a982a6a986a386) = box12076_11_gram14_run0 :=
  box12076_11_gram14_run0_eq

def box12076_11_gram14 : Tree 12 := .close 21 0x2041423140312130321043bab3a74297219797a672a632a642969286a376a28576ba64a982a6a986a386
private theorem box12076_11_gram14_checked : box12076_11_gram14.checkToFrom row12076Orientation.signs (fun _ => false) box12076_11_gram13_left = true :=
  Tree.checkToFrom_close_eq box12076_11_gram14_run (by decide +kernel)

private def box12076_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_11_gram13_right.bind (run row12076Orientation.signs 21 0x764161a961a791a6a164617272a67295a28561a4a194617391a276ba64a975a897a687a692a682a6a986))).map Grid.toRows)
private def box12076_11_gram15_run0 : Option (Grid 12) := box12076_11_gram15_run0Rows.map Grid.ofRows
private theorem box12076_11_gram15_run0_eq : (box12076_11_gram13_right.bind (run row12076Orientation.signs 21 0x764161a961a791a6a164617272a67295a28561a4a194617391a276ba64a975a897a687a692a682a6a986)) = box12076_11_gram15_run0 := by decide +kernel

private theorem box12076_11_gram15_run : box12076_11_gram13_right.bind (run row12076Orientation.signs 21 0x764161a961a791a6a164617272a67295a28561a4a194617391a276ba64a975a897a687a692a682a6a986) = box12076_11_gram15_run0 :=
  box12076_11_gram15_run0_eq

def box12076_11_gram15 : Tree 12 := .close 21 0x764161a961a791a6a164617272a67295a28561a4a194617391a276ba64a975a897a687a692a682a6a986
private theorem box12076_11_gram15_checked : box12076_11_gram15.checkToFrom row12076Orientation.signs (fun _ => false) box12076_11_gram13_right = true :=
  Tree.checkToFrom_close_eq box12076_11_gram15_run (by decide +kernel)

def box12076_11_gram13 : Tree 12 := .split 0 0x0 6 10 (-36916291881137) box12076_11_gram14 box12076_11_gram15
private theorem box12076_11_gram13_checked : box12076_11_gram13.checkToFrom row12076Orientation.signs (fun _ => false) box12076_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box12076_11_gram13_run box12076_11_gram13_left_eq box12076_11_gram13_right_eq box12076_11_gram14_checked box12076_11_gram15_checked

def box12076_11_gram9 : Tree 12 := .split 5 0xa28597a476ba82a6a986 8 10 (-118173403701596) box12076_11_gram10 box12076_11_gram13
private theorem box12076_11_gram9_checked : box12076_11_gram9.checkToFrom row12076Orientation.signs (fun _ => false) box12076_11_gram7_right = true :=
  Tree.checkToFrom_split_eq box12076_11_gram9_run box12076_11_gram9_left_eq box12076_11_gram9_right_eq box12076_11_gram10_checked box12076_11_gram13_checked

def box12076_11_gram7 : Tree 12 := .split 0 0x0 6 10 (-48336613357175) box12076_11_gram8 box12076_11_gram9
private theorem box12076_11_gram7_checked : box12076_11_gram7.checkToFrom row12076Orientation.signs (fun _ => false) box12076_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box12076_11_gram7_run box12076_11_gram7_left_eq box12076_11_gram7_right_eq box12076_11_gram8_checked box12076_11_gram9_checked

def box12076_11_gram5 : Tree 12 := .split 2 0x82a6a896 8 10 (-133806163852712) box12076_11_gram6 box12076_11_gram7
private theorem box12076_11_gram5_checked : box12076_11_gram5.checkToFrom row12076Orientation.signs (fun _ => false) box12076_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box12076_11_gram5_run box12076_11_gram5_left_eq box12076_11_gram5_right_eq box12076_11_gram6_checked box12076_11_gram7_checked

def box12076_11_gram3 : Tree 12 := .split 1 0xb4a8 6 10 (-71177256309251) box12076_11_gram4 box12076_11_gram5
private theorem box12076_11_gram3_checked : box12076_11_gram3.checkToFrom row12076Orientation.signs (fun _ => false) box12076_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box12076_11_gram3_run box12076_11_gram3_left_eq box12076_11_gram3_right_eq box12076_11_gram4_checked box12076_11_gram5_checked

private theorem box12076_11_gram16_run : box12076_11_gram2_right.bind (run row12076Orientation.signs 0 0x0) = box12076_11_gram2_right :=
  run_from_zero row12076Orientation.signs 0 box12076_11_gram2_right

private def box12076_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_11_gram2_right 0 0 6 10 (-71177256309251) false).map Grid.toRows)
private def box12076_11_gram16_left : Option (Grid 12) := box12076_11_gram16_leftRows.map Grid.ofRows
private theorem box12076_11_gram16_left_eq : splitChild? row12076Orientation.signs box12076_11_gram2_right 0 0 6 10 (-71177256309251) false = box12076_11_gram16_left := by decide +kernel

private def box12076_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_11_gram2_right 0 0 6 10 (-71177256309251) true).map Grid.toRows)
private def box12076_11_gram16_right : Option (Grid 12) := box12076_11_gram16_rightRows.map Grid.ofRows
private theorem box12076_11_gram16_right_eq : splitChild? row12076Orientation.signs box12076_11_gram2_right 0 0 6 10 (-71177256309251) true = box12076_11_gram16_right := by decide +kernel

private def box12076_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_11_gram16_left.bind (run row12076Orientation.signs 2 0xa37676ba))).map Grid.toRows)
private def box12076_11_gram17_run0 : Option (Grid 12) := box12076_11_gram17_run0Rows.map Grid.ofRows
private theorem box12076_11_gram17_run0_eq : (box12076_11_gram16_left.bind (run row12076Orientation.signs 2 0xa37676ba)) = box12076_11_gram17_run0 := by decide +kernel

private theorem box12076_11_gram17_run : box12076_11_gram16_left.bind (run row12076Orientation.signs 2 0xa37676ba) = box12076_11_gram17_run0 :=
  box12076_11_gram17_run0_eq

private def box12076_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_11_gram17_run0 0 0 8 10 (-64018306977789) false).map Grid.toRows)
private def box12076_11_gram17_left : Option (Grid 12) := box12076_11_gram17_leftRows.map Grid.ofRows
private theorem box12076_11_gram17_left_eq : splitChild? row12076Orientation.signs box12076_11_gram17_run0 0 0 8 10 (-64018306977789) false = box12076_11_gram17_left := by decide +kernel

private def box12076_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_11_gram17_run0 0 0 8 10 (-64018306977789) true).map Grid.toRows)
private def box12076_11_gram17_right : Option (Grid 12) := box12076_11_gram17_rightRows.map Grid.ofRows
private theorem box12076_11_gram17_right_eq : splitChild? row12076Orientation.signs box12076_11_gram17_run0 0 0 8 10 (-64018306977789) true = box12076_11_gram17_right := by decide +kernel

private theorem box12076_11_gram18_run : box12076_11_gram17_left.bind (run row12076Orientation.signs 0 0x0) = box12076_11_gram17_left :=
  run_from_zero row12076Orientation.signs 0 box12076_11_gram17_left

private def box12076_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_11_gram17_left 0 0 6 10 (-94017899261327) false).map Grid.toRows)
private def box12076_11_gram18_left : Option (Grid 12) := box12076_11_gram18_leftRows.map Grid.ofRows
private theorem box12076_11_gram18_left_eq : splitChild? row12076Orientation.signs box12076_11_gram17_left 0 0 6 10 (-94017899261327) false = box12076_11_gram18_left := by decide +kernel

private def box12076_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_11_gram17_left 0 0 6 10 (-94017899261327) true).map Grid.toRows)
private def box12076_11_gram18_right : Option (Grid 12) := box12076_11_gram18_rightRows.map Grid.ofRows
private theorem box12076_11_gram18_right_eq : splitChild? row12076Orientation.signs box12076_11_gram17_left 0 0 6 10 (-94017899261327) true = box12076_11_gram18_right := by decide +kernel

private def box12076_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_11_gram18_left.bind (run row12076Orientation.signs 5 0x63baa3b7b3a7b3a6a386))).map Grid.toRows)
private def box12076_11_gram19_run0 : Option (Grid 12) := box12076_11_gram19_run0Rows.map Grid.ofRows
private theorem box12076_11_gram19_run0_eq : (box12076_11_gram18_left.bind (run row12076Orientation.signs 5 0x63baa3b7b3a7b3a6a386)) = box12076_11_gram19_run0 := by decide +kernel

private theorem box12076_11_gram19_run : box12076_11_gram18_left.bind (run row12076Orientation.signs 5 0x63baa3b7b3a7b3a6a386) = box12076_11_gram19_run0 :=
  box12076_11_gram19_run0_eq

def box12076_11_gram19 : Tree 12 := .close 5 0x63baa3b7b3a7b3a6a386
private theorem box12076_11_gram19_checked : box12076_11_gram19.checkToFrom row12076Orientation.signs (fun _ => false) box12076_11_gram18_left = true :=
  Tree.checkToFrom_close_eq box12076_11_gram19_run (by decide +kernel)

private def box12076_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_11_gram18_right.bind (run row12076Orientation.signs 21 0x972121303210219791749783876363a89386a37687a3726363a897a693a672a6a37676ba97b6b9a6a986))).map Grid.toRows)
private def box12076_11_gram20_run0 : Option (Grid 12) := box12076_11_gram20_run0Rows.map Grid.ofRows
private theorem box12076_11_gram20_run0_eq : (box12076_11_gram18_right.bind (run row12076Orientation.signs 21 0x972121303210219791749783876363a89386a37687a3726363a897a693a672a6a37676ba97b6b9a6a986)) = box12076_11_gram20_run0 := by decide +kernel

private theorem box12076_11_gram20_run : box12076_11_gram18_right.bind (run row12076Orientation.signs 21 0x972121303210219791749783876363a89386a37687a3726363a897a693a672a6a37676ba97b6b9a6a986) = box12076_11_gram20_run0 :=
  box12076_11_gram20_run0_eq

def box12076_11_gram20 : Tree 12 := .close 21 0x972121303210219791749783876363a89386a37687a3726363a897a693a672a6a37676ba97b6b9a6a986
private theorem box12076_11_gram20_checked : box12076_11_gram20.checkToFrom row12076Orientation.signs (fun _ => false) box12076_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box12076_11_gram20_run (by decide +kernel)

def box12076_11_gram18 : Tree 12 := .split 0 0x0 6 10 (-94017899261327) box12076_11_gram19 box12076_11_gram20
private theorem box12076_11_gram18_checked : box12076_11_gram18.checkToFrom row12076Orientation.signs (fun _ => false) box12076_11_gram17_left = true :=
  Tree.checkToFrom_split_eq box12076_11_gram18_run box12076_11_gram18_left_eq box12076_11_gram18_right_eq box12076_11_gram19_checked box12076_11_gram20_checked

private def box12076_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_11_gram17_right.bind (run row12076Orientation.signs 2 0x87ba87a3))).map Grid.toRows)
private def box12076_11_gram21_run0 : Option (Grid 12) := box12076_11_gram21_run0Rows.map Grid.ofRows
private theorem box12076_11_gram21_run0_eq : (box12076_11_gram17_right.bind (run row12076Orientation.signs 2 0x87ba87a3)) = box12076_11_gram21_run0 := by decide +kernel

private theorem box12076_11_gram21_run : box12076_11_gram17_right.bind (run row12076Orientation.signs 2 0x87ba87a3) = box12076_11_gram21_run0 :=
  box12076_11_gram21_run0_eq

private def box12076_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_11_gram21_run0 0 0 6 10 (-94017899261327) false).map Grid.toRows)
private def box12076_11_gram21_left : Option (Grid 12) := box12076_11_gram21_leftRows.map Grid.ofRows
private theorem box12076_11_gram21_left_eq : splitChild? row12076Orientation.signs box12076_11_gram21_run0 0 0 6 10 (-94017899261327) false = box12076_11_gram21_left := by decide +kernel

private def box12076_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_11_gram21_run0 0 0 6 10 (-94017899261327) true).map Grid.toRows)
private def box12076_11_gram21_right : Option (Grid 12) := box12076_11_gram21_rightRows.map Grid.ofRows
private theorem box12076_11_gram21_right_eq : splitChild? row12076Orientation.signs box12076_11_gram21_run0 0 0 6 10 (-94017899261327) true = box12076_11_gram21_right := by decide +kernel

private def box12076_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_11_gram21_left.bind (run row12076Orientation.signs 27 0x621061a7a19491726172974176baa6b772a6928682a397839172213076ba32a8a3b7b3a797b6b9a697a6b3a693a672a6a98682a5a263))).map Grid.toRows)
private def box12076_11_gram22_run0 : Option (Grid 12) := box12076_11_gram22_run0Rows.map Grid.ofRows
private theorem box12076_11_gram22_run0_eq : (box12076_11_gram21_left.bind (run row12076Orientation.signs 27 0x621061a7a19491726172974176baa6b772a6928682a397839172213076ba32a8a3b7b3a797b6b9a697a6b3a693a672a6a98682a5a263)) = box12076_11_gram22_run0 := by decide +kernel

private theorem box12076_11_gram22_run : box12076_11_gram21_left.bind (run row12076Orientation.signs 27 0x621061a7a19491726172974176baa6b772a6928682a397839172213076ba32a8a3b7b3a797b6b9a697a6b3a693a672a6a98682a5a263) = box12076_11_gram22_run0 :=
  box12076_11_gram22_run0_eq

def box12076_11_gram22 : Tree 12 := .close 27 0x621061a7a19491726172974176baa6b772a6928682a397839172213076ba32a8a3b7b3a797b6b9a697a6b3a693a672a6a98682a5a263
private theorem box12076_11_gram22_checked : box12076_11_gram22.checkToFrom row12076Orientation.signs (fun _ => false) box12076_11_gram21_left = true :=
  Tree.checkToFrom_close_eq box12076_11_gram22_run (by decide +kernel)

private def box12076_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_11_gram21_right.bind (run row12076Orientation.signs 16 0xa17661a4a1949172617297a672a6a17661a4617276ba64a997b6b9a672a6a986))).map Grid.toRows)
private def box12076_11_gram23_run0 : Option (Grid 12) := box12076_11_gram23_run0Rows.map Grid.ofRows
private theorem box12076_11_gram23_run0_eq : (box12076_11_gram21_right.bind (run row12076Orientation.signs 16 0xa17661a4a1949172617297a672a6a17661a4617276ba64a997b6b9a672a6a986)) = box12076_11_gram23_run0 := by decide +kernel

private theorem box12076_11_gram23_run : box12076_11_gram21_right.bind (run row12076Orientation.signs 16 0xa17661a4a1949172617297a672a6a17661a4617276ba64a997b6b9a672a6a986) = box12076_11_gram23_run0 :=
  box12076_11_gram23_run0_eq

def box12076_11_gram23 : Tree 12 := .close 16 0xa17661a4a1949172617297a672a6a17661a4617276ba64a997b6b9a672a6a986
private theorem box12076_11_gram23_checked : box12076_11_gram23.checkToFrom row12076Orientation.signs (fun _ => false) box12076_11_gram21_right = true :=
  Tree.checkToFrom_close_eq box12076_11_gram23_run (by decide +kernel)

def box12076_11_gram21 : Tree 12 := .split 2 0x87ba87a3 6 10 (-94017899261327) box12076_11_gram22 box12076_11_gram23
private theorem box12076_11_gram21_checked : box12076_11_gram21.checkToFrom row12076Orientation.signs (fun _ => false) box12076_11_gram17_right = true :=
  Tree.checkToFrom_split_eq box12076_11_gram21_run box12076_11_gram21_left_eq box12076_11_gram21_right_eq box12076_11_gram22_checked box12076_11_gram23_checked

def box12076_11_gram17 : Tree 12 := .split 2 0xa37676ba 8 10 (-64018306977789) box12076_11_gram18 box12076_11_gram21
private theorem box12076_11_gram17_checked : box12076_11_gram17.checkToFrom row12076Orientation.signs (fun _ => false) box12076_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box12076_11_gram17_run box12076_11_gram17_left_eq box12076_11_gram17_right_eq box12076_11_gram18_checked box12076_11_gram21_checked

private theorem box12076_11_gram24_run : box12076_11_gram16_right.bind (run row12076Orientation.signs 0 0x0) = box12076_11_gram16_right :=
  run_from_zero row12076Orientation.signs 0 box12076_11_gram16_right

private def box12076_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_11_gram16_right 0 0 8 10 (-64018306977789) false).map Grid.toRows)
private def box12076_11_gram24_left : Option (Grid 12) := box12076_11_gram24_leftRows.map Grid.ofRows
private theorem box12076_11_gram24_left_eq : splitChild? row12076Orientation.signs box12076_11_gram16_right 0 0 8 10 (-64018306977789) false = box12076_11_gram24_left := by decide +kernel

private def box12076_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_11_gram16_right 0 0 8 10 (-64018306977789) true).map Grid.toRows)
private def box12076_11_gram24_right : Option (Grid 12) := box12076_11_gram24_rightRows.map Grid.ofRows
private theorem box12076_11_gram24_right_eq : splitChild? row12076Orientation.signs box12076_11_gram16_right 0 0 8 10 (-64018306977789) true = box12076_11_gram24_right := by decide +kernel

private theorem box12076_11_gram25_run : box12076_11_gram24_left.bind (run row12076Orientation.signs 0 0x0) = box12076_11_gram24_left :=
  run_from_zero row12076Orientation.signs 0 box12076_11_gram24_left

private def box12076_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_11_gram24_left 0 0 6 10 (-48336613357175) false).map Grid.toRows)
private def box12076_11_gram25_left : Option (Grid 12) := box12076_11_gram25_leftRows.map Grid.ofRows
private theorem box12076_11_gram25_left_eq : splitChild? row12076Orientation.signs box12076_11_gram24_left 0 0 6 10 (-48336613357175) false = box12076_11_gram25_left := by decide +kernel

private def box12076_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_11_gram24_left 0 0 6 10 (-48336613357175) true).map Grid.toRows)
private def box12076_11_gram25_right : Option (Grid 12) := box12076_11_gram25_rightRows.map Grid.ofRows
private theorem box12076_11_gram25_right_eq : splitChild? row12076Orientation.signs box12076_11_gram24_left 0 0 6 10 (-48336613357175) true = box12076_11_gram25_right := by decide +kernel

private def box12076_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_11_gram25_left.bind (run row12076Orientation.signs 9 0x403172a6a376437697ba76ba64a9b9a6a986))).map Grid.toRows)
private def box12076_11_gram26_run0 : Option (Grid 12) := box12076_11_gram26_run0Rows.map Grid.ofRows
private theorem box12076_11_gram26_run0_eq : (box12076_11_gram25_left.bind (run row12076Orientation.signs 9 0x403172a6a376437697ba76ba64a9b9a6a986)) = box12076_11_gram26_run0 := by decide +kernel

private theorem box12076_11_gram26_run : box12076_11_gram25_left.bind (run row12076Orientation.signs 9 0x403172a6a376437697ba76ba64a9b9a6a986) = box12076_11_gram26_run0 :=
  box12076_11_gram26_run0_eq

private def box12076_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_11_gram26_run0 0 0 8 10 (-83279475264135) false).map Grid.toRows)
private def box12076_11_gram26_left : Option (Grid 12) := box12076_11_gram26_leftRows.map Grid.ofRows
private theorem box12076_11_gram26_left_eq : splitChild? row12076Orientation.signs box12076_11_gram26_run0 0 0 8 10 (-83279475264135) false = box12076_11_gram26_left := by decide +kernel

private def box12076_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_11_gram26_run0 0 0 8 10 (-83279475264135) true).map Grid.toRows)
private def box12076_11_gram26_right : Option (Grid 12) := box12076_11_gram26_rightRows.map Grid.ofRows
private theorem box12076_11_gram26_right_eq : splitChild? row12076Orientation.signs box12076_11_gram26_run0 0 0 8 10 (-83279475264135) true = box12076_11_gram26_right := by decide +kernel

private def box12076_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_11_gram26_left.bind (run row12076Orientation.signs 11 0x97212130321021979174978387bab8a697a693a6a986))).map Grid.toRows)
private def box12076_11_gram27_run0 : Option (Grid 12) := box12076_11_gram27_run0Rows.map Grid.ofRows
private theorem box12076_11_gram27_run0_eq : (box12076_11_gram26_left.bind (run row12076Orientation.signs 11 0x97212130321021979174978387bab8a697a693a6a986)) = box12076_11_gram27_run0 := by decide +kernel

private theorem box12076_11_gram27_run : box12076_11_gram26_left.bind (run row12076Orientation.signs 11 0x97212130321021979174978387bab8a697a693a6a986) = box12076_11_gram27_run0 :=
  box12076_11_gram27_run0_eq

def box12076_11_gram27 : Tree 12 := .close 11 0x97212130321021979174978387bab8a697a693a6a986
private theorem box12076_11_gram27_checked : box12076_11_gram27.checkToFrom row12076Orientation.signs (fun _ => false) box12076_11_gram26_left = true :=
  Tree.checkToFrom_close_eq box12076_11_gram27_run (by decide +kernel)

private def box12076_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_11_gram26_right.bind (run row12076Orientation.signs 19 0xa17661a4a1949172617272302130a17661a4706440313260431064a963a897a6a98640314310))).map Grid.toRows)
private def box12076_11_gram28_run0 : Option (Grid 12) := box12076_11_gram28_run0Rows.map Grid.ofRows
private theorem box12076_11_gram28_run0_eq : (box12076_11_gram26_right.bind (run row12076Orientation.signs 19 0xa17661a4a1949172617272302130a17661a4706440313260431064a963a897a6a98640314310)) = box12076_11_gram28_run0 := by decide +kernel

private theorem box12076_11_gram28_run : box12076_11_gram26_right.bind (run row12076Orientation.signs 19 0xa17661a4a1949172617272302130a17661a4706440313260431064a963a897a6a98640314310) = box12076_11_gram28_run0 :=
  box12076_11_gram28_run0_eq

def box12076_11_gram28 : Tree 12 := .close 19 0xa17661a4a1949172617272302130a17661a4706440313260431064a963a897a6a98640314310
private theorem box12076_11_gram28_checked : box12076_11_gram28.checkToFrom row12076Orientation.signs (fun _ => false) box12076_11_gram26_right = true :=
  Tree.checkToFrom_close_eq box12076_11_gram28_run (by decide +kernel)

def box12076_11_gram26 : Tree 12 := .split 9 0x403172a6a376437697ba76ba64a9b9a6a986 8 10 (-83279475264135) box12076_11_gram27 box12076_11_gram28
private theorem box12076_11_gram26_checked : box12076_11_gram26.checkToFrom row12076Orientation.signs (fun _ => false) box12076_11_gram25_left = true :=
  Tree.checkToFrom_split_eq box12076_11_gram26_run box12076_11_gram26_left_eq box12076_11_gram26_right_eq box12076_11_gram27_checked box12076_11_gram28_checked

private theorem box12076_11_gram29_run : box12076_11_gram25_right.bind (run row12076Orientation.signs 0 0x0) = box12076_11_gram25_right :=
  run_from_zero row12076Orientation.signs 0 box12076_11_gram25_right

private def box12076_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_11_gram25_right 0 0 8 10 (-83279475264135) false).map Grid.toRows)
private def box12076_11_gram29_left : Option (Grid 12) := box12076_11_gram29_leftRows.map Grid.ofRows
private theorem box12076_11_gram29_left_eq : splitChild? row12076Orientation.signs box12076_11_gram25_right 0 0 8 10 (-83279475264135) false = box12076_11_gram29_left := by decide +kernel

private def box12076_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_11_gram25_right 0 0 8 10 (-83279475264135) true).map Grid.toRows)
private def box12076_11_gram29_right : Option (Grid 12) := box12076_11_gram29_rightRows.map Grid.ofRows
private theorem box12076_11_gram29_right_eq : splitChild? row12076Orientation.signs box12076_11_gram25_right 0 0 8 10 (-83279475264135) true = box12076_11_gram29_right := by decide +kernel

private def box12076_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_11_gram29_left.bind (run row12076Orientation.signs 2 0x75a887ba))).map Grid.toRows)
private def box12076_11_gram30_run0 : Option (Grid 12) := box12076_11_gram30_run0Rows.map Grid.ofRows
private theorem box12076_11_gram30_run0_eq : (box12076_11_gram29_left.bind (run row12076Orientation.signs 2 0x75a887ba)) = box12076_11_gram30_run0 := by decide +kernel

private theorem box12076_11_gram30_run : box12076_11_gram29_left.bind (run row12076Orientation.signs 2 0x75a887ba) = box12076_11_gram30_run0 :=
  box12076_11_gram30_run0_eq

private def box12076_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_11_gram30_run0 0 0 6 10 (-36916291881137) false).map Grid.toRows)
private def box12076_11_gram30_left : Option (Grid 12) := box12076_11_gram30_leftRows.map Grid.ofRows
private theorem box12076_11_gram30_left_eq : splitChild? row12076Orientation.signs box12076_11_gram30_run0 0 0 6 10 (-36916291881137) false = box12076_11_gram30_left := by decide +kernel

private def box12076_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_11_gram30_run0 0 0 6 10 (-36916291881137) true).map Grid.toRows)
private def box12076_11_gram30_right : Option (Grid 12) := box12076_11_gram30_rightRows.map Grid.ofRows
private theorem box12076_11_gram30_right_eq : splitChild? row12076Orientation.signs box12076_11_gram30_run0 0 0 6 10 (-36916291881137) true = box12076_11_gram30_right := by decide +kernel

private def box12076_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_11_gram30_left.bind (run row12076Orientation.signs 18 0x71646172647121303210219797a674a672a67295a28561a497ba76ba64a9b9a682a6a986))).map Grid.toRows)
private def box12076_11_gram31_run0 : Option (Grid 12) := box12076_11_gram31_run0Rows.map Grid.ofRows
private theorem box12076_11_gram31_run0_eq : (box12076_11_gram30_left.bind (run row12076Orientation.signs 18 0x71646172647121303210219797a674a672a67295a28561a497ba76ba64a9b9a682a6a986)) = box12076_11_gram31_run0 := by decide +kernel

private theorem box12076_11_gram31_run : box12076_11_gram30_left.bind (run row12076Orientation.signs 18 0x71646172647121303210219797a674a672a67295a28561a497ba76ba64a9b9a682a6a986) = box12076_11_gram31_run0 :=
  box12076_11_gram31_run0_eq

def box12076_11_gram31 : Tree 12 := .close 18 0x71646172647121303210219797a674a672a67295a28561a497ba76ba64a9b9a682a6a986
private theorem box12076_11_gram31_checked : box12076_11_gram31.checkToFrom row12076Orientation.signs (fun _ => false) box12076_11_gram30_left = true :=
  Tree.checkToFrom_close_eq box12076_11_gram31_run (by decide +kernel)

private def box12076_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_11_gram30_right.bind (run row12076Orientation.signs 10 0x764161a761a4a164a17661a4617376ba64a9a986))).map Grid.toRows)
private def box12076_11_gram32_run0 : Option (Grid 12) := box12076_11_gram32_run0Rows.map Grid.ofRows
private theorem box12076_11_gram32_run0_eq : (box12076_11_gram30_right.bind (run row12076Orientation.signs 10 0x764161a761a4a164a17661a4617376ba64a9a986)) = box12076_11_gram32_run0 := by decide +kernel

private theorem box12076_11_gram32_run : box12076_11_gram30_right.bind (run row12076Orientation.signs 10 0x764161a761a4a164a17661a4617376ba64a9a986) = box12076_11_gram32_run0 :=
  box12076_11_gram32_run0_eq

def box12076_11_gram32 : Tree 12 := .close 10 0x764161a761a4a164a17661a4617376ba64a9a986
private theorem box12076_11_gram32_checked : box12076_11_gram32.checkToFrom row12076Orientation.signs (fun _ => false) box12076_11_gram30_right = true :=
  Tree.checkToFrom_close_eq box12076_11_gram32_run (by decide +kernel)

def box12076_11_gram30 : Tree 12 := .split 2 0x75a887ba 6 10 (-36916291881137) box12076_11_gram31 box12076_11_gram32
private theorem box12076_11_gram30_checked : box12076_11_gram30.checkToFrom row12076Orientation.signs (fun _ => false) box12076_11_gram29_left = true :=
  Tree.checkToFrom_split_eq box12076_11_gram30_run box12076_11_gram30_left_eq box12076_11_gram30_right_eq box12076_11_gram31_checked box12076_11_gram32_checked

private def box12076_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_11_gram29_right.bind (run row12076Orientation.signs 7 0x729575a861a497ba87ba64a9a986))).map Grid.toRows)
private def box12076_11_gram33_run0 : Option (Grid 12) := box12076_11_gram33_run0Rows.map Grid.ofRows
private theorem box12076_11_gram33_run0_eq : (box12076_11_gram29_right.bind (run row12076Orientation.signs 7 0x729575a861a497ba87ba64a9a986)) = box12076_11_gram33_run0 := by decide +kernel

private theorem box12076_11_gram33_run : box12076_11_gram29_right.bind (run row12076Orientation.signs 7 0x729575a861a497ba87ba64a9a986) = box12076_11_gram33_run0 :=
  box12076_11_gram33_run0_eq

private def box12076_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_11_gram33_run0 0 0 6 10 (-36916291881137) false).map Grid.toRows)
private def box12076_11_gram33_left : Option (Grid 12) := box12076_11_gram33_leftRows.map Grid.ofRows
private theorem box12076_11_gram33_left_eq : splitChild? row12076Orientation.signs box12076_11_gram33_run0 0 0 6 10 (-36916291881137) false = box12076_11_gram33_left := by decide +kernel

private def box12076_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_11_gram33_run0 0 0 6 10 (-36916291881137) true).map Grid.toRows)
private def box12076_11_gram33_right : Option (Grid 12) := box12076_11_gram33_rightRows.map Grid.ofRows
private theorem box12076_11_gram33_right_eq : splitChild? row12076Orientation.signs box12076_11_gram33_run0 0 0 6 10 (-36916291881137) true = box12076_11_gram33_right := by decide +kernel

private def box12076_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_11_gram33_left.bind (run row12076Orientation.signs 8 0xa1766174a164647176ba64a9a98661a4))).map Grid.toRows)
private def box12076_11_gram34_run0 : Option (Grid 12) := box12076_11_gram34_run0Rows.map Grid.ofRows
private theorem box12076_11_gram34_run0_eq : (box12076_11_gram33_left.bind (run row12076Orientation.signs 8 0xa1766174a164647176ba64a9a98661a4)) = box12076_11_gram34_run0 := by decide +kernel

private theorem box12076_11_gram34_run : box12076_11_gram33_left.bind (run row12076Orientation.signs 8 0xa1766174a164647176ba64a9a98661a4) = box12076_11_gram34_run0 :=
  box12076_11_gram34_run0_eq

def box12076_11_gram34 : Tree 12 := .close 8 0xa1766174a164647176ba64a9a98661a4
private theorem box12076_11_gram34_checked : box12076_11_gram34.checkToFrom row12076Orientation.signs (fun _ => false) box12076_11_gram33_left = true :=
  Tree.checkToFrom_close_eq box12076_11_gram34_run (by decide +kernel)

private def box12076_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_11_gram33_right.bind (run row12076Orientation.signs 15 0x71a6a19661949174a1646173917297ba76ba74bab4a964a9b9a6b4a6a986))).map Grid.toRows)
private def box12076_11_gram35_run0 : Option (Grid 12) := box12076_11_gram35_run0Rows.map Grid.ofRows
private theorem box12076_11_gram35_run0_eq : (box12076_11_gram33_right.bind (run row12076Orientation.signs 15 0x71a6a19661949174a1646173917297ba76ba74bab4a964a9b9a6b4a6a986)) = box12076_11_gram35_run0 := by decide +kernel

private theorem box12076_11_gram35_run : box12076_11_gram33_right.bind (run row12076Orientation.signs 15 0x71a6a19661949174a1646173917297ba76ba74bab4a964a9b9a6b4a6a986) = box12076_11_gram35_run0 :=
  box12076_11_gram35_run0_eq

def box12076_11_gram35 : Tree 12 := .close 15 0x71a6a19661949174a1646173917297ba76ba74bab4a964a9b9a6b4a6a986
private theorem box12076_11_gram35_checked : box12076_11_gram35.checkToFrom row12076Orientation.signs (fun _ => false) box12076_11_gram33_right = true :=
  Tree.checkToFrom_close_eq box12076_11_gram35_run (by decide +kernel)

def box12076_11_gram33 : Tree 12 := .split 7 0x729575a861a497ba87ba64a9a986 6 10 (-36916291881137) box12076_11_gram34 box12076_11_gram35
private theorem box12076_11_gram33_checked : box12076_11_gram33.checkToFrom row12076Orientation.signs (fun _ => false) box12076_11_gram29_right = true :=
  Tree.checkToFrom_split_eq box12076_11_gram33_run box12076_11_gram33_left_eq box12076_11_gram33_right_eq box12076_11_gram34_checked box12076_11_gram35_checked

def box12076_11_gram29 : Tree 12 := .split 0 0x0 8 10 (-83279475264135) box12076_11_gram30 box12076_11_gram33
private theorem box12076_11_gram29_checked : box12076_11_gram29.checkToFrom row12076Orientation.signs (fun _ => false) box12076_11_gram25_right = true :=
  Tree.checkToFrom_split_eq box12076_11_gram29_run box12076_11_gram29_left_eq box12076_11_gram29_right_eq box12076_11_gram30_checked box12076_11_gram33_checked

def box12076_11_gram25 : Tree 12 := .split 0 0x0 6 10 (-48336613357175) box12076_11_gram26 box12076_11_gram29
private theorem box12076_11_gram25_checked : box12076_11_gram25.checkToFrom row12076Orientation.signs (fun _ => false) box12076_11_gram24_left = true :=
  Tree.checkToFrom_split_eq box12076_11_gram25_run box12076_11_gram25_left_eq box12076_11_gram25_right_eq box12076_11_gram26_checked box12076_11_gram29_checked

private def box12076_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_11_gram24_right.bind (run row12076Orientation.signs 1 0x87ba))).map Grid.toRows)
private def box12076_11_gram36_run0 : Option (Grid 12) := box12076_11_gram36_run0Rows.map Grid.ofRows
private theorem box12076_11_gram36_run0_eq : (box12076_11_gram24_right.bind (run row12076Orientation.signs 1 0x87ba)) = box12076_11_gram36_run0 := by decide +kernel

private theorem box12076_11_gram36_run : box12076_11_gram24_right.bind (run row12076Orientation.signs 1 0x87ba) = box12076_11_gram36_run0 :=
  box12076_11_gram36_run0_eq

private def box12076_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_11_gram36_run0 0 0 6 10 (-48336613357175) false).map Grid.toRows)
private def box12076_11_gram36_left : Option (Grid 12) := box12076_11_gram36_leftRows.map Grid.ofRows
private theorem box12076_11_gram36_left_eq : splitChild? row12076Orientation.signs box12076_11_gram36_run0 0 0 6 10 (-48336613357175) false = box12076_11_gram36_left := by decide +kernel

private def box12076_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_11_gram36_run0 0 0 6 10 (-48336613357175) true).map Grid.toRows)
private def box12076_11_gram36_right : Option (Grid 12) := box12076_11_gram36_rightRows.map Grid.ofRows
private theorem box12076_11_gram36_right_eq : splitChild? row12076Orientation.signs box12076_11_gram36_run0 0 0 6 10 (-48336613357175) true = box12076_11_gram36_right := by decide +kernel

private def box12076_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_11_gram36_left.bind (run row12076Orientation.signs 20 0x612061a7219791a461a4a19460749172403197a643a672a6a376a17661a497ba76ba64a9b9a6a986))).map Grid.toRows)
private def box12076_11_gram37_run0 : Option (Grid 12) := box12076_11_gram37_run0Rows.map Grid.ofRows
private theorem box12076_11_gram37_run0_eq : (box12076_11_gram36_left.bind (run row12076Orientation.signs 20 0x612061a7219791a461a4a19460749172403197a643a672a6a376a17661a497ba76ba64a9b9a6a986)) = box12076_11_gram37_run0 := by decide +kernel

private theorem box12076_11_gram37_run : box12076_11_gram36_left.bind (run row12076Orientation.signs 20 0x612061a7219791a461a4a19460749172403197a643a672a6a376a17661a497ba76ba64a9b9a6a986) = box12076_11_gram37_run0 :=
  box12076_11_gram37_run0_eq

def box12076_11_gram37 : Tree 12 := .close 20 0x612061a7219791a461a4a19460749172403197a643a672a6a376a17661a497ba76ba64a9b9a6a986
private theorem box12076_11_gram37_checked : box12076_11_gram37.checkToFrom row12076Orientation.signs (fun _ => false) box12076_11_gram36_left = true :=
  Tree.checkToFrom_close_eq box12076_11_gram37_run (by decide +kernel)

private def box12076_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_11_gram36_right.bind (run row12076Orientation.signs 18 0x97212130321097ba219772959174a96497ba64a997a691a4a96476ba64a975a8b9a6a986))).map Grid.toRows)
private def box12076_11_gram38_run0 : Option (Grid 12) := box12076_11_gram38_run0Rows.map Grid.ofRows
private theorem box12076_11_gram38_run0_eq : (box12076_11_gram36_right.bind (run row12076Orientation.signs 18 0x97212130321097ba219772959174a96497ba64a997a691a4a96476ba64a975a8b9a6a986)) = box12076_11_gram38_run0 := by decide +kernel

private theorem box12076_11_gram38_run : box12076_11_gram36_right.bind (run row12076Orientation.signs 18 0x97212130321097ba219772959174a96497ba64a997a691a4a96476ba64a975a8b9a6a986) = box12076_11_gram38_run0 :=
  box12076_11_gram38_run0_eq

def box12076_11_gram38 : Tree 12 := .close 18 0x97212130321097ba219772959174a96497ba64a997a691a4a96476ba64a975a8b9a6a986
private theorem box12076_11_gram38_checked : box12076_11_gram38.checkToFrom row12076Orientation.signs (fun _ => false) box12076_11_gram36_right = true :=
  Tree.checkToFrom_close_eq box12076_11_gram38_run (by decide +kernel)

def box12076_11_gram36 : Tree 12 := .split 1 0x87ba 6 10 (-48336613357175) box12076_11_gram37 box12076_11_gram38
private theorem box12076_11_gram36_checked : box12076_11_gram36.checkToFrom row12076Orientation.signs (fun _ => false) box12076_11_gram24_right = true :=
  Tree.checkToFrom_split_eq box12076_11_gram36_run box12076_11_gram36_left_eq box12076_11_gram36_right_eq box12076_11_gram37_checked box12076_11_gram38_checked

def box12076_11_gram24 : Tree 12 := .split 0 0x0 8 10 (-64018306977789) box12076_11_gram25 box12076_11_gram36
private theorem box12076_11_gram24_checked : box12076_11_gram24.checkToFrom row12076Orientation.signs (fun _ => false) box12076_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box12076_11_gram24_run box12076_11_gram24_left_eq box12076_11_gram24_right_eq box12076_11_gram25_checked box12076_11_gram36_checked

def box12076_11_gram16 : Tree 12 := .split 0 0x0 6 10 (-71177256309251) box12076_11_gram17 box12076_11_gram24
private theorem box12076_11_gram16_checked : box12076_11_gram16.checkToFrom row12076Orientation.signs (fun _ => false) box12076_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box12076_11_gram16_run box12076_11_gram16_left_eq box12076_11_gram16_right_eq box12076_11_gram17_checked box12076_11_gram24_checked

def box12076_11_gram2 : Tree 12 := .split 0 0x0 8 10 (-102540643550480) box12076_11_gram3 box12076_11_gram16
private theorem box12076_11_gram2_checked : box12076_11_gram2.checkToFrom row12076Orientation.signs (fun _ => false) box12076_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box12076_11_gram2_run box12076_11_gram2_left_eq box12076_11_gram2_right_eq box12076_11_gram3_checked box12076_11_gram16_checked

def box12076_11_gram0 : Tree 12 := .split 13 0xa3b7b3a761302130a3b7b3a73260a3b7b3a760323260a1747263 6 10 (-116858542213403) box12076_11_gram1 box12076_11_gram2
private theorem box12076_11_gram0_checked : box12076_11_gram0.checkToFrom row12076Orientation.signs (fun _ => false) box12076_11_start = true :=
  Tree.checkToFrom_split_eq box12076_11_gram0_run box12076_11_gram0_left_eq box12076_11_gram0_right_eq box12076_11_gram1_checked box12076_11_gram2_checked

def box12076_11 : CoherenceTree 12 := .box box12076_11_gram0

theorem box12076_11_checked : box12076_11.withAngles row12076Pattern row12076Orientation.signs row12076Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12076Pattern) (s := row12076Orientation.signs) (cuts := row12076Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box12076_11_gram0)
    box12076_11_start_eq box12076_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
