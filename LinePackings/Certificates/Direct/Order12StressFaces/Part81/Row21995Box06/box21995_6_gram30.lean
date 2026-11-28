module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box06.Bounds

/-! # Gram checks for row 21995 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_6_gram30_run : box21995_6_gram20_right.bind (run row21995Orientation.signs 0 0x0) = box21995_6_gram20_right :=
  run_from_zero row21995Orientation.signs 0 box21995_6_gram20_right

private def box21995_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram20_right 0 0 1 11 (78285928836310) false).map Grid.toRows)
private def box21995_6_gram30_left : Option (Grid 12) := box21995_6_gram30_leftRows.map Grid.ofRows
private theorem box21995_6_gram30_left_eq : splitChild? row21995Orientation.signs box21995_6_gram20_right 0 0 1 11 (78285928836310) false = box21995_6_gram30_left := by decide +kernel

private def box21995_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram20_right 0 0 1 11 (78285928836310) true).map Grid.toRows)
private def box21995_6_gram30_right : Option (Grid 12) := box21995_6_gram30_rightRows.map Grid.ofRows
private theorem box21995_6_gram30_right_eq : splitChild? row21995Orientation.signs box21995_6_gram20_right 0 0 1 11 (78285928836310) true = box21995_6_gram30_right := by decide +kernel

private theorem box21995_6_gram31_run : box21995_6_gram30_left.bind (run row21995Orientation.signs 0 0x0) = box21995_6_gram30_left :=
  run_from_zero row21995Orientation.signs 0 box21995_6_gram30_left

private def box21995_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram30_left 0 0 0 5 (195613790125226) false).map Grid.toRows)
private def box21995_6_gram31_left : Option (Grid 12) := box21995_6_gram31_leftRows.map Grid.ofRows
private theorem box21995_6_gram31_left_eq : splitChild? row21995Orientation.signs box21995_6_gram30_left 0 0 0 5 (195613790125226) false = box21995_6_gram31_left := by decide +kernel

private def box21995_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram30_left 0 0 0 5 (195613790125226) true).map Grid.toRows)
private def box21995_6_gram31_right : Option (Grid 12) := box21995_6_gram31_rightRows.map Grid.ofRows
private theorem box21995_6_gram31_right_eq : splitChild? row21995Orientation.signs box21995_6_gram30_left 0 0 0 5 (195613790125226) true = box21995_6_gram31_right := by decide +kernel

private def box21995_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram31_left.bind (run row21995Orientation.signs 7 0xb69082538053b051325021505310))).map Grid.toRows)
private def box21995_6_gram32_run0 : Option (Grid 12) := box21995_6_gram32_run0Rows.map Grid.ofRows
private theorem box21995_6_gram32_run0_eq : (box21995_6_gram31_left.bind (run row21995Orientation.signs 7 0xb69082538053b051325021505310)) = box21995_6_gram32_run0 := by decide +kernel

private theorem box21995_6_gram32_run : box21995_6_gram31_left.bind (run row21995Orientation.signs 7 0xb69082538053b051325021505310) = box21995_6_gram32_run0 :=
  box21995_6_gram32_run0_eq

private def box21995_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram32_run0 0 0 1 11 (72463746761277) false).map Grid.toRows)
private def box21995_6_gram32_left : Option (Grid 12) := box21995_6_gram32_leftRows.map Grid.ofRows
private theorem box21995_6_gram32_left_eq : splitChild? row21995Orientation.signs box21995_6_gram32_run0 0 0 1 11 (72463746761277) false = box21995_6_gram32_left := by decide +kernel

private def box21995_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram32_run0 0 0 1 11 (72463746761277) true).map Grid.toRows)
private def box21995_6_gram32_right : Option (Grid 12) := box21995_6_gram32_rightRows.map Grid.ofRows
private theorem box21995_6_gram32_right_eq : splitChild? row21995Orientation.signs box21995_6_gram32_run0 0 0 1 11 (72463746761277) true = box21995_6_gram32_right := by decide +kernel

private def box21995_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram32_left.bind (run row21995Orientation.signs 32 0xa1b8a164a854a5b184b154b18451a6b061b0b4a0b690b46084baa1b48493908354b1a0b140b1b4a14391b460a1b8a1b498b3a132a2b191b0b690b460b310a3b8a8b2a3b2a0b2b351b251b051))).map Grid.toRows)
private def box21995_6_gram33_run0 : Option (Grid 12) := box21995_6_gram33_run0Rows.map Grid.ofRows
private theorem box21995_6_gram33_run0_eq : (box21995_6_gram32_left.bind (run row21995Orientation.signs 32 0xa1b8a164a854a5b184b154b18451a6b061b0b4a0b690b46084baa1b48493908354b1a0b140b1b4a14391b460a1b8a1b498b3a132a2b191b0b690b460b310a3b8a8b2a3b2a0b2b351b251b051)) = box21995_6_gram33_run0 := by decide +kernel

private def box21995_6_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram33_run0.bind (run row21995Orientation.signs 6 0xa1b8a164a854a5b184b154b1))).map Grid.toRows)
private def box21995_6_gram33_run32 : Option (Grid 12) := box21995_6_gram33_run32Rows.map Grid.ofRows
private theorem box21995_6_gram33_run32_eq : (box21995_6_gram33_run0.bind (run row21995Orientation.signs 6 0xa1b8a164a854a5b184b154b1)) = box21995_6_gram33_run32 := by decide +kernel

private theorem box21995_6_gram33_run : box21995_6_gram32_left.bind (run row21995Orientation.signs 38 0xa1b8a164a854a5b184b154b18451a6b061b0b4a0b690b46084baa1b48493908354b1a0b140b1b4a14391b460a1b8a1b498b3a132a2b191b0b690b460b310a3b8a8b2a3b2a0b2b351b251b051) = box21995_6_gram33_run32 :=
  run_from_eq row21995Orientation.signs 32 6 0xa1b8a164a854a5b184b154b18451a6b061b0b4a0b690b46084baa1b48493908354b1a0b140b1b4a14391b460a1b8a1b498b3a132a2b191b0b690b460b310a3b8a8b2a3b2a0b2b351b251b051 box21995_6_gram33_run0_eq (box21995_6_gram33_run32_eq)

def box21995_6_gram33 : Tree 12 := .close 38 0xa1b8a164a854a5b184b154b18451a6b061b0b4a0b690b46084baa1b48493908354b1a0b140b1b4a14391b460a1b8a1b498b3a132a2b191b0b690b460b310a3b8a8b2a3b2a0b2b351b251b051
private theorem box21995_6_gram33_checked : box21995_6_gram33.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram32_left = true :=
  Tree.checkToFrom_close_eq box21995_6_gram33_run (by decide +kernel)

private def box21995_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram32_right.bind (run row21995Orientation.signs 15 0x54b1b4604051b690908354b1b460a3b898b3a8b2a3b2b690b310b251b051))).map Grid.toRows)
private def box21995_6_gram34_run0 : Option (Grid 12) := box21995_6_gram34_run0Rows.map Grid.ofRows
private theorem box21995_6_gram34_run0_eq : (box21995_6_gram32_right.bind (run row21995Orientation.signs 15 0x54b1b4604051b690908354b1b460a3b898b3a8b2a3b2b690b310b251b051)) = box21995_6_gram34_run0 := by decide +kernel

private theorem box21995_6_gram34_run : box21995_6_gram32_right.bind (run row21995Orientation.signs 15 0x54b1b4604051b690908354b1b460a3b898b3a8b2a3b2b690b310b251b051) = box21995_6_gram34_run0 :=
  box21995_6_gram34_run0_eq

private def box21995_6_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram34_run0 0 0 0 5 (190233717944317) false).map Grid.toRows)
private def box21995_6_gram34_left : Option (Grid 12) := box21995_6_gram34_leftRows.map Grid.ofRows
private theorem box21995_6_gram34_left_eq : splitChild? row21995Orientation.signs box21995_6_gram34_run0 0 0 0 5 (190233717944317) false = box21995_6_gram34_left := by decide +kernel

private def box21995_6_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram34_run0 0 0 0 5 (190233717944317) true).map Grid.toRows)
private def box21995_6_gram34_right : Option (Grid 12) := box21995_6_gram34_rightRows.map Grid.ofRows
private theorem box21995_6_gram34_right_eq : splitChild? row21995Orientation.signs box21995_6_gram34_run0 0 0 0 5 (190233717944317) true = box21995_6_gram34_right := by decide +kernel

private def box21995_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram34_left.bind (run row21995Orientation.signs 11 0xb1a4b460a1b8a1b4a8b2a132a2b182b1b25140512150))).map Grid.toRows)
private def box21995_6_gram35_run0 : Option (Grid 12) := box21995_6_gram35_run0Rows.map Grid.ofRows
private theorem box21995_6_gram35_run0_eq : (box21995_6_gram34_left.bind (run row21995Orientation.signs 11 0xb1a4b460a1b8a1b4a8b2a132a2b182b1b25140512150)) = box21995_6_gram35_run0 := by decide +kernel

private theorem box21995_6_gram35_run : box21995_6_gram34_left.bind (run row21995Orientation.signs 11 0xb1a4b460a1b8a1b4a8b2a132a2b182b1b25140512150) = box21995_6_gram35_run0 :=
  box21995_6_gram35_run0_eq

def box21995_6_gram35 : Tree 12 := .close 11 0xb1a4b460a1b8a1b4a8b2a132a2b182b1b25140512150
private theorem box21995_6_gram35_checked : box21995_6_gram35.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram34_left = true :=
  Tree.checkToFrom_close_eq box21995_6_gram35_run (by decide +kernel)

private def box21995_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram34_right.bind (run row21995Orientation.signs 10 0xb1a4b460a1b8a1b4a8b2a132a2b1b251b0512150))).map Grid.toRows)
private def box21995_6_gram36_run0 : Option (Grid 12) := box21995_6_gram36_run0Rows.map Grid.ofRows
private theorem box21995_6_gram36_run0_eq : (box21995_6_gram34_right.bind (run row21995Orientation.signs 10 0xb1a4b460a1b8a1b4a8b2a132a2b1b251b0512150)) = box21995_6_gram36_run0 := by decide +kernel

private theorem box21995_6_gram36_run : box21995_6_gram34_right.bind (run row21995Orientation.signs 10 0xb1a4b460a1b8a1b4a8b2a132a2b1b251b0512150) = box21995_6_gram36_run0 :=
  box21995_6_gram36_run0_eq

def box21995_6_gram36 : Tree 12 := .close 10 0xb1a4b460a1b8a1b4a8b2a132a2b1b251b0512150
private theorem box21995_6_gram36_checked : box21995_6_gram36.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram34_right = true :=
  Tree.checkToFrom_close_eq box21995_6_gram36_run (by decide +kernel)

def box21995_6_gram34 : Tree 12 := .split 15 0x54b1b4604051b690908354b1b460a3b898b3a8b2a3b2b690b310b251b051 0 5 (190233717944317) box21995_6_gram35 box21995_6_gram36
private theorem box21995_6_gram34_checked : box21995_6_gram34.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram32_right = true :=
  Tree.checkToFrom_split_eq box21995_6_gram34_run box21995_6_gram34_left_eq box21995_6_gram34_right_eq box21995_6_gram35_checked box21995_6_gram36_checked

def box21995_6_gram32 : Tree 12 := .split 7 0xb69082538053b051325021505310 1 11 (72463746761277) box21995_6_gram33 box21995_6_gram34
private theorem box21995_6_gram32_checked : box21995_6_gram32.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram31_left = true :=
  Tree.checkToFrom_split_eq box21995_6_gram32_run box21995_6_gram32_left_eq box21995_6_gram32_right_eq box21995_6_gram33_checked box21995_6_gram34_checked

private def box21995_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram31_right.bind (run row21995Orientation.signs 16 0x82532153b4603210a3b82153a8b2a3b2b6908053b351b251b051325021505310))).map Grid.toRows)
private def box21995_6_gram37_run0 : Option (Grid 12) := box21995_6_gram37_run0Rows.map Grid.ofRows
private theorem box21995_6_gram37_run0_eq : (box21995_6_gram31_right.bind (run row21995Orientation.signs 16 0x82532153b4603210a3b82153a8b2a3b2b6908053b351b251b051325021505310)) = box21995_6_gram37_run0 := by decide +kernel

private theorem box21995_6_gram37_run : box21995_6_gram31_right.bind (run row21995Orientation.signs 16 0x82532153b4603210a3b82153a8b2a3b2b6908053b351b251b051325021505310) = box21995_6_gram37_run0 :=
  box21995_6_gram37_run0_eq

private def box21995_6_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram37_run0 0 0 1 11 (72463746761277) false).map Grid.toRows)
private def box21995_6_gram37_left : Option (Grid 12) := box21995_6_gram37_leftRows.map Grid.ofRows
private theorem box21995_6_gram37_left_eq : splitChild? row21995Orientation.signs box21995_6_gram37_run0 0 0 1 11 (72463746761277) false = box21995_6_gram37_left := by decide +kernel

private def box21995_6_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram37_run0 0 0 1 11 (72463746761277) true).map Grid.toRows)
private def box21995_6_gram37_right : Option (Grid 12) := box21995_6_gram37_rightRows.map Grid.ofRows
private theorem box21995_6_gram37_right_eq : splitChild? row21995Orientation.signs box21995_6_gram37_run0 0 0 1 11 (72463746761277) true = box21995_6_gram37_right := by decide +kernel

private def box21995_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram37_left.bind (run row21995Orientation.signs 30 0xa64161b0b690a69061a4a094a164a064908340b161b0b4a0b690a690946098b39083a0b1b310a1b8a1b498b3a8b2a0b2a132a2b180b1b351b251b051))).map Grid.toRows)
private def box21995_6_gram38_run0 : Option (Grid 12) := box21995_6_gram38_run0Rows.map Grid.ofRows
private theorem box21995_6_gram38_run0_eq : (box21995_6_gram37_left.bind (run row21995Orientation.signs 30 0xa64161b0b690a69061a4a094a164a064908340b161b0b4a0b690a690946098b39083a0b1b310a1b8a1b498b3a8b2a0b2a132a2b180b1b351b251b051)) = box21995_6_gram38_run0 := by decide +kernel

private theorem box21995_6_gram38_run : box21995_6_gram37_left.bind (run row21995Orientation.signs 30 0xa64161b0b690a69061a4a094a164a064908340b161b0b4a0b690a690946098b39083a0b1b310a1b8a1b498b3a8b2a0b2a132a2b180b1b351b251b051) = box21995_6_gram38_run0 :=
  box21995_6_gram38_run0_eq

def box21995_6_gram38 : Tree 12 := .close 30 0xa64161b0b690a69061a4a094a164a064908340b161b0b4a0b690a690946098b39083a0b1b310a1b8a1b498b3a8b2a0b2a132a2b180b1b351b251b051
private theorem box21995_6_gram38_checked : box21995_6_gram38.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram37_left = true :=
  Tree.checkToFrom_close_eq box21995_6_gram38_run (by decide +kernel)

private def box21995_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram37_right.bind (run row21995Orientation.signs 27 0xa164a690a1b8a132a2b1a0b1a891a091a164a132a6b091b061b0b690a2b3a0b39083b310a3b898b3a8b2a3b2a0b280b1b351b251b051))).map Grid.toRows)
private def box21995_6_gram39_run0 : Option (Grid 12) := box21995_6_gram39_run0Rows.map Grid.ofRows
private theorem box21995_6_gram39_run0_eq : (box21995_6_gram37_right.bind (run row21995Orientation.signs 27 0xa164a690a1b8a132a2b1a0b1a891a091a164a132a6b091b061b0b690a2b3a0b39083b310a3b898b3a8b2a3b2a0b280b1b351b251b051)) = box21995_6_gram39_run0 := by decide +kernel

private theorem box21995_6_gram39_run : box21995_6_gram37_right.bind (run row21995Orientation.signs 27 0xa164a690a1b8a132a2b1a0b1a891a091a164a132a6b091b061b0b690a2b3a0b39083b310a3b898b3a8b2a3b2a0b280b1b351b251b051) = box21995_6_gram39_run0 :=
  box21995_6_gram39_run0_eq

def box21995_6_gram39 : Tree 12 := .close 27 0xa164a690a1b8a132a2b1a0b1a891a091a164a132a6b091b061b0b690a2b3a0b39083b310a3b898b3a8b2a3b2a0b280b1b351b251b051
private theorem box21995_6_gram39_checked : box21995_6_gram39.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram37_right = true :=
  Tree.checkToFrom_close_eq box21995_6_gram39_run (by decide +kernel)

def box21995_6_gram37 : Tree 12 := .split 16 0x82532153b4603210a3b82153a8b2a3b2b6908053b351b251b051325021505310 1 11 (72463746761277) box21995_6_gram38 box21995_6_gram39
private theorem box21995_6_gram37_checked : box21995_6_gram37.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram31_right = true :=
  Tree.checkToFrom_split_eq box21995_6_gram37_run box21995_6_gram37_left_eq box21995_6_gram37_right_eq box21995_6_gram38_checked box21995_6_gram39_checked

def box21995_6_gram31 : Tree 12 := .split 0 0x0 0 5 (195613790125226) box21995_6_gram32 box21995_6_gram37
private theorem box21995_6_gram31_checked : box21995_6_gram31.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram30_left = true :=
  Tree.checkToFrom_split_eq box21995_6_gram31_run box21995_6_gram31_left_eq box21995_6_gram31_right_eq box21995_6_gram32_checked box21995_6_gram37_checked

private theorem box21995_6_gram40_run : box21995_6_gram30_right.bind (run row21995Orientation.signs 0 0x0) = box21995_6_gram30_right :=
  run_from_zero row21995Orientation.signs 0 box21995_6_gram30_right

private def box21995_6_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram30_right 0 0 0 5 (195613790125226) false).map Grid.toRows)
private def box21995_6_gram40_left : Option (Grid 12) := box21995_6_gram40_leftRows.map Grid.ofRows
private theorem box21995_6_gram40_left_eq : splitChild? row21995Orientation.signs box21995_6_gram30_right 0 0 0 5 (195613790125226) false = box21995_6_gram40_left := by decide +kernel

private def box21995_6_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram30_right 0 0 0 5 (195613790125226) true).map Grid.toRows)
private def box21995_6_gram40_right : Option (Grid 12) := box21995_6_gram40_rightRows.map Grid.ofRows
private theorem box21995_6_gram40_right_eq : splitChild? row21995Orientation.signs box21995_6_gram30_right 0 0 0 5 (195613790125226) true = box21995_6_gram40_right := by decide +kernel

private def box21995_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram40_left.bind (run row21995Orientation.signs 3 0x321021505310))).map Grid.toRows)
private def box21995_6_gram41_run0 : Option (Grid 12) := box21995_6_gram41_run0Rows.map Grid.ofRows
private theorem box21995_6_gram41_run0_eq : (box21995_6_gram40_left.bind (run row21995Orientation.signs 3 0x321021505310)) = box21995_6_gram41_run0 := by decide +kernel

private theorem box21995_6_gram41_run : box21995_6_gram40_left.bind (run row21995Orientation.signs 3 0x321021505310) = box21995_6_gram41_run0 :=
  box21995_6_gram41_run0_eq

private def box21995_6_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram41_run0 0 0 1 11 (84108110911343) false).map Grid.toRows)
private def box21995_6_gram41_left : Option (Grid 12) := box21995_6_gram41_leftRows.map Grid.ofRows
private theorem box21995_6_gram41_left_eq : splitChild? row21995Orientation.signs box21995_6_gram41_run0 0 0 1 11 (84108110911343) false = box21995_6_gram41_left := by decide +kernel

private def box21995_6_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram41_run0 0 0 1 11 (84108110911343) true).map Grid.toRows)
private def box21995_6_gram41_right : Option (Grid 12) := box21995_6_gram41_rightRows.map Grid.ofRows
private theorem box21995_6_gram41_right_eq : splitChild? row21995Orientation.signs box21995_6_gram41_run0 0 0 1 11 (84108110911343) true = box21995_6_gram41_right := by decide +kernel

private def box21995_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram41_left.bind (run row21995Orientation.signs 31 0x7385753254b1b46073857532405154b1b460738575324051738554b1b4604051b6909083753254b1b460a3b8738598b3a8b2b690b31085b180b1b251b051))).map Grid.toRows)
private def box21995_6_gram42_run0 : Option (Grid 12) := box21995_6_gram42_run0Rows.map Grid.ofRows
private theorem box21995_6_gram42_run0_eq : (box21995_6_gram41_left.bind (run row21995Orientation.signs 31 0x7385753254b1b46073857532405154b1b460738575324051738554b1b4604051b6909083753254b1b460a3b8738598b3a8b2b690b31085b180b1b251b051)) = box21995_6_gram42_run0 := by decide +kernel

private theorem box21995_6_gram42_run : box21995_6_gram41_left.bind (run row21995Orientation.signs 31 0x7385753254b1b46073857532405154b1b460738575324051738554b1b4604051b6909083753254b1b460a3b8738598b3a8b2b690b31085b180b1b251b051) = box21995_6_gram42_run0 :=
  box21995_6_gram42_run0_eq

private def box21995_6_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram42_run0 0 0 0 5 (190233717944317) false).map Grid.toRows)
private def box21995_6_gram42_left : Option (Grid 12) := box21995_6_gram42_leftRows.map Grid.ofRows
private theorem box21995_6_gram42_left_eq : splitChild? row21995Orientation.signs box21995_6_gram42_run0 0 0 0 5 (190233717944317) false = box21995_6_gram42_left := by decide +kernel

private def box21995_6_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram42_run0 0 0 0 5 (190233717944317) true).map Grid.toRows)
private def box21995_6_gram42_right : Option (Grid 12) := box21995_6_gram42_rightRows.map Grid.ofRows
private theorem box21995_6_gram42_right_eq : splitChild? row21995Orientation.signs box21995_6_gram42_run0 0 0 0 5 (190233717944317) true = box21995_6_gram42_right := by decide +kernel

private def box21995_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram42_left.bind (run row21995Orientation.signs 32 0xa072a0b1a271a23171baa3b8a1b8a8b7a187a194a164a2b3b7327132b781a6b091b061b0b6909460b3103210a0877385908380537053a8b2a0b2b7327532713282b1b351b251b0514051325021505310))).map Grid.toRows)
private def box21995_6_gram43_run0 : Option (Grid 12) := box21995_6_gram43_run0Rows.map Grid.ofRows
private theorem box21995_6_gram43_run0_eq : (box21995_6_gram42_left.bind (run row21995Orientation.signs 32 0xa072a0b1a271a23171baa3b8a1b8a8b7a187a194a164a2b3b7327132b781a6b091b061b0b6909460b3103210a0877385908380537053a8b2a0b2b7327532713282b1b351b251b0514051325021505310)) = box21995_6_gram43_run0 := by decide +kernel

private def box21995_6_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram43_run0.bind (run row21995Orientation.signs 8 0xa072a0b1a271a23171baa3b8a1b8a8b7))).map Grid.toRows)
private def box21995_6_gram43_run32 : Option (Grid 12) := box21995_6_gram43_run32Rows.map Grid.ofRows
private theorem box21995_6_gram43_run32_eq : (box21995_6_gram43_run0.bind (run row21995Orientation.signs 8 0xa072a0b1a271a23171baa3b8a1b8a8b7)) = box21995_6_gram43_run32 := by decide +kernel

private theorem box21995_6_gram43_run : box21995_6_gram42_left.bind (run row21995Orientation.signs 40 0xa072a0b1a271a23171baa3b8a1b8a8b7a187a194a164a2b3b7327132b781a6b091b061b0b6909460b3103210a0877385908380537053a8b2a0b2b7327532713282b1b351b251b0514051325021505310) = box21995_6_gram43_run32 :=
  run_from_eq row21995Orientation.signs 32 8 0xa072a0b1a271a23171baa3b8a1b8a8b7a187a194a164a2b3b7327132b781a6b091b061b0b6909460b3103210a0877385908380537053a8b2a0b2b7327532713282b1b351b251b0514051325021505310 box21995_6_gram43_run0_eq (box21995_6_gram43_run32_eq)

def box21995_6_gram43 : Tree 12 := .close 40 0xa072a0b1a271a23171baa3b8a1b8a8b7a187a194a164a2b3b7327132b781a6b091b061b0b6909460b3103210a0877385908380537053a8b2a0b2b7327532713282b1b351b251b0514051325021505310
private theorem box21995_6_gram43_checked : box21995_6_gram43.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram42_left = true :=
  Tree.checkToFrom_close_eq box21995_6_gram43_run (by decide +kernel)

private def box21995_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram42_right.bind (run row21995Orientation.signs 32 0xba81a871a82181ba71baa1b8a194a164a8b2b732a1327132a6b091b061b0b6909460b3103210a3b87385a2b3a0b3908382538053a3b2a0b2b351b251b05121505310))).map Grid.toRows)
private def box21995_6_gram44_run0 : Option (Grid 12) := box21995_6_gram44_run0Rows.map Grid.ofRows
private theorem box21995_6_gram44_run0_eq : (box21995_6_gram42_right.bind (run row21995Orientation.signs 32 0xba81a871a82181ba71baa1b8a194a164a8b2b732a1327132a6b091b061b0b6909460b3103210a3b87385a2b3a0b3908382538053a3b2a0b2b351b251b05121505310)) = box21995_6_gram44_run0 := by decide +kernel

private def box21995_6_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram44_run0.bind (run row21995Orientation.signs 1 0xba81))).map Grid.toRows)
private def box21995_6_gram44_run32 : Option (Grid 12) := box21995_6_gram44_run32Rows.map Grid.ofRows
private theorem box21995_6_gram44_run32_eq : (box21995_6_gram44_run0.bind (run row21995Orientation.signs 1 0xba81)) = box21995_6_gram44_run32 := by decide +kernel

private theorem box21995_6_gram44_run : box21995_6_gram42_right.bind (run row21995Orientation.signs 33 0xba81a871a82181ba71baa1b8a194a164a8b2b732a1327132a6b091b061b0b6909460b3103210a3b87385a2b3a0b3908382538053a3b2a0b2b351b251b05121505310) = box21995_6_gram44_run32 :=
  run_from_eq row21995Orientation.signs 32 1 0xba81a871a82181ba71baa1b8a194a164a8b2b732a1327132a6b091b061b0b6909460b3103210a3b87385a2b3a0b3908382538053a3b2a0b2b351b251b05121505310 box21995_6_gram44_run0_eq (box21995_6_gram44_run32_eq)

def box21995_6_gram44 : Tree 12 := .close 33 0xba81a871a82181ba71baa1b8a194a164a8b2b732a1327132a6b091b061b0b6909460b3103210a3b87385a2b3a0b3908382538053a3b2a0b2b351b251b05121505310
private theorem box21995_6_gram44_checked : box21995_6_gram44.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram42_right = true :=
  Tree.checkToFrom_close_eq box21995_6_gram44_run (by decide +kernel)

def box21995_6_gram42 : Tree 12 := .split 31 0x7385753254b1b46073857532405154b1b460738575324051738554b1b4604051b6909083753254b1b460a3b8738598b3a8b2b690b31085b180b1b251b051 0 5 (190233717944317) box21995_6_gram43 box21995_6_gram44
private theorem box21995_6_gram42_checked : box21995_6_gram42.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram41_left = true :=
  Tree.checkToFrom_split_eq box21995_6_gram42_run box21995_6_gram42_left_eq box21995_6_gram42_right_eq box21995_6_gram43_checked box21995_6_gram44_checked

private def box21995_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram41_right.bind (run row21995Orientation.signs 32 0x7385753254b1b46040517385753254b1b4607385753240517385753254b1b4607385753240517385753254b1b46073857532b690738590837532a3b8738598b3a8b2b3108253805385b1b251b051))).map Grid.toRows)
private def box21995_6_gram45_run0 : Option (Grid 12) := box21995_6_gram45_run0Rows.map Grid.ofRows
private theorem box21995_6_gram45_run0_eq : (box21995_6_gram41_right.bind (run row21995Orientation.signs 32 0x7385753254b1b46040517385753254b1b4607385753240517385753254b1b4607385753240517385753254b1b46073857532b690738590837532a3b8738598b3a8b2b3108253805385b1b251b051)) = box21995_6_gram45_run0 := by decide +kernel

private def box21995_6_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram45_run0.bind (run row21995Orientation.signs 7 0x7385753254b1b460405173857532))).map Grid.toRows)
private def box21995_6_gram45_run32 : Option (Grid 12) := box21995_6_gram45_run32Rows.map Grid.ofRows
private theorem box21995_6_gram45_run32_eq : (box21995_6_gram45_run0.bind (run row21995Orientation.signs 7 0x7385753254b1b460405173857532)) = box21995_6_gram45_run32 := by decide +kernel

private theorem box21995_6_gram45_run : box21995_6_gram41_right.bind (run row21995Orientation.signs 39 0x7385753254b1b46040517385753254b1b4607385753240517385753254b1b4607385753240517385753254b1b46073857532b690738590837532a3b8738598b3a8b2b3108253805385b1b251b051) = box21995_6_gram45_run32 :=
  run_from_eq row21995Orientation.signs 32 7 0x7385753254b1b46040517385753254b1b4607385753240517385753254b1b4607385753240517385753254b1b46073857532b690738590837532a3b8738598b3a8b2b3108253805385b1b251b051 box21995_6_gram45_run0_eq (box21995_6_gram45_run32_eq)

private def box21995_6_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram45_run32 0 0 0 5 (190233717944317) false).map Grid.toRows)
private def box21995_6_gram45_left : Option (Grid 12) := box21995_6_gram45_leftRows.map Grid.ofRows
private theorem box21995_6_gram45_left_eq : splitChild? row21995Orientation.signs box21995_6_gram45_run32 0 0 0 5 (190233717944317) false = box21995_6_gram45_left := by decide +kernel

private def box21995_6_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram45_run32 0 0 0 5 (190233717944317) true).map Grid.toRows)
private def box21995_6_gram45_right : Option (Grid 12) := box21995_6_gram45_rightRows.map Grid.ofRows
private theorem box21995_6_gram45_right_eq : splitChild? row21995Orientation.signs box21995_6_gram45_run32 0 0 0 5 (190233717944317) true = box21995_6_gram45_right := by decide +kernel

private def box21995_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram45_left.bind (run row21995Orientation.signs 32 0xb7a1b75171baa1b8a18771a4a194a164a8b2b732a132713274b1a2b1b781a6b091b061b0b690b4609460321074baa3b8a187a0877385a1b49083825380537053a8b2a3b2a0b2b7327532713282b1b351b251b0514051325021505310))).map Grid.toRows)
private def box21995_6_gram46_run0 : Option (Grid 12) := box21995_6_gram46_run0Rows.map Grid.ofRows
private theorem box21995_6_gram46_run0_eq : (box21995_6_gram45_left.bind (run row21995Orientation.signs 32 0xb7a1b75171baa1b8a18771a4a194a164a8b2b732a132713274b1a2b1b781a6b091b061b0b690b4609460321074baa3b8a187a0877385a1b49083825380537053a8b2a3b2a0b2b7327532713282b1b351b251b0514051325021505310)) = box21995_6_gram46_run0 := by decide +kernel

private def box21995_6_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram46_run0.bind (run row21995Orientation.signs 14 0xb7a1b75171baa1b8a18771a4a194a164a8b2b732a132713274b1a2b1))).map Grid.toRows)
private def box21995_6_gram46_run32 : Option (Grid 12) := box21995_6_gram46_run32Rows.map Grid.ofRows
private theorem box21995_6_gram46_run32_eq : (box21995_6_gram46_run0.bind (run row21995Orientation.signs 14 0xb7a1b75171baa1b8a18771a4a194a164a8b2b732a132713274b1a2b1)) = box21995_6_gram46_run32 := by decide +kernel

private theorem box21995_6_gram46_run : box21995_6_gram45_left.bind (run row21995Orientation.signs 46 0xb7a1b75171baa1b8a18771a4a194a164a8b2b732a132713274b1a2b1b781a6b091b061b0b690b4609460321074baa3b8a187a0877385a1b49083825380537053a8b2a3b2a0b2b7327532713282b1b351b251b0514051325021505310) = box21995_6_gram46_run32 :=
  run_from_eq row21995Orientation.signs 32 14 0xb7a1b75171baa1b8a18771a4a194a164a8b2b732a132713274b1a2b1b781a6b091b061b0b690b4609460321074baa3b8a187a0877385a1b49083825380537053a8b2a3b2a0b2b7327532713282b1b351b251b0514051325021505310 box21995_6_gram46_run0_eq (box21995_6_gram46_run32_eq)

def box21995_6_gram46 : Tree 12 := .close 46 0xb7a1b75171baa1b8a18771a4a194a164a8b2b732a132713274b1a2b1b781a6b091b061b0b690b4609460321074baa3b8a187a0877385a1b49083825380537053a8b2a3b2a0b2b7327532713282b1b351b251b0514051325021505310
private theorem box21995_6_gram46_checked : box21995_6_gram46.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram45_left = true :=
  Tree.checkToFrom_close_eq box21995_6_gram46_run (by decide +kernel)

private def box21995_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram45_right.bind (run row21995Orientation.signs 32 0xa18771a4a194a1327132a2b1a89174919781a321a1b091b0946074ba71baa3b87385a164a2b3a0b39083a8b297627652b7327532a13271324051a6b092b061b0b690b460b3103210a3b8738598b3a2b3a0b3908382538053a8b265b2a3b2a0b27532b351b251b051325021505310))).map Grid.toRows)
private def box21995_6_gram47_run0 : Option (Grid 12) := box21995_6_gram47_run0Rows.map Grid.ofRows
private theorem box21995_6_gram47_run0_eq : (box21995_6_gram45_right.bind (run row21995Orientation.signs 32 0xa18771a4a194a1327132a2b1a89174919781a321a1b091b0946074ba71baa3b87385a164a2b3a0b39083a8b297627652b7327532a13271324051a6b092b061b0b690b460b3103210a3b8738598b3a2b3a0b3908382538053a8b265b2a3b2a0b27532b351b251b051325021505310)) = box21995_6_gram47_run0 := by decide +kernel

private def box21995_6_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram47_run0.bind (run row21995Orientation.signs 23 0xa18771a4a194a1327132a2b1a89174919781a321a1b091b0946074ba71baa3b87385a164a2b3a0b39083a8b29762))).map Grid.toRows)
private def box21995_6_gram47_run32 : Option (Grid 12) := box21995_6_gram47_run32Rows.map Grid.ofRows
private theorem box21995_6_gram47_run32_eq : (box21995_6_gram47_run0.bind (run row21995Orientation.signs 23 0xa18771a4a194a1327132a2b1a89174919781a321a1b091b0946074ba71baa3b87385a164a2b3a0b39083a8b29762)) = box21995_6_gram47_run32 := by decide +kernel

private theorem box21995_6_gram47_run : box21995_6_gram45_right.bind (run row21995Orientation.signs 55 0xa18771a4a194a1327132a2b1a89174919781a321a1b091b0946074ba71baa3b87385a164a2b3a0b39083a8b297627652b7327532a13271324051a6b092b061b0b690b460b3103210a3b8738598b3a2b3a0b3908382538053a8b265b2a3b2a0b27532b351b251b051325021505310) = box21995_6_gram47_run32 :=
  run_from_eq row21995Orientation.signs 32 23 0xa18771a4a194a1327132a2b1a89174919781a321a1b091b0946074ba71baa3b87385a164a2b3a0b39083a8b297627652b7327532a13271324051a6b092b061b0b690b460b3103210a3b8738598b3a2b3a0b3908382538053a8b265b2a3b2a0b27532b351b251b051325021505310 box21995_6_gram47_run0_eq (box21995_6_gram47_run32_eq)

def box21995_6_gram47 : Tree 12 := .close 55 0xa18771a4a194a1327132a2b1a89174919781a321a1b091b0946074ba71baa3b87385a164a2b3a0b39083a8b297627652b7327532a13271324051a6b092b061b0b690b460b3103210a3b8738598b3a2b3a0b3908382538053a8b265b2a3b2a0b27532b351b251b051325021505310
private theorem box21995_6_gram47_checked : box21995_6_gram47.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram45_right = true :=
  Tree.checkToFrom_close_eq box21995_6_gram47_run (by decide +kernel)

def box21995_6_gram45 : Tree 12 := .split 39 0x7385753254b1b46040517385753254b1b4607385753240517385753254b1b4607385753240517385753254b1b46073857532b690738590837532a3b8738598b3a8b2b3108253805385b1b251b051 0 5 (190233717944317) box21995_6_gram46 box21995_6_gram47
private theorem box21995_6_gram45_checked : box21995_6_gram45.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram41_right = true :=
  Tree.checkToFrom_split_eq box21995_6_gram45_run box21995_6_gram45_left_eq box21995_6_gram45_right_eq box21995_6_gram46_checked box21995_6_gram47_checked

def box21995_6_gram41 : Tree 12 := .split 3 0x321021505310 1 11 (84108110911343) box21995_6_gram42 box21995_6_gram45
private theorem box21995_6_gram41_checked : box21995_6_gram41.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram40_left = true :=
  Tree.checkToFrom_split_eq box21995_6_gram41_run box21995_6_gram41_left_eq box21995_6_gram41_right_eq box21995_6_gram42_checked box21995_6_gram45_checked

private def box21995_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram40_right.bind (run row21995Orientation.signs 5 0xb690b051325021505310))).map Grid.toRows)
private def box21995_6_gram48_run0 : Option (Grid 12) := box21995_6_gram48_run0Rows.map Grid.ofRows
private theorem box21995_6_gram48_run0_eq : (box21995_6_gram40_right.bind (run row21995Orientation.signs 5 0xb690b051325021505310)) = box21995_6_gram48_run0 := by decide +kernel

private theorem box21995_6_gram48_run : box21995_6_gram40_right.bind (run row21995Orientation.signs 5 0xb690b051325021505310) = box21995_6_gram48_run0 :=
  box21995_6_gram48_run0_eq

private def box21995_6_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram48_run0 0 0 1 11 (84108110911343) false).map Grid.toRows)
private def box21995_6_gram48_left : Option (Grid 12) := box21995_6_gram48_leftRows.map Grid.ofRows
private theorem box21995_6_gram48_left_eq : splitChild? row21995Orientation.signs box21995_6_gram48_run0 0 0 1 11 (84108110911343) false = box21995_6_gram48_left := by decide +kernel

private def box21995_6_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram48_run0 0 0 1 11 (84108110911343) true).map Grid.toRows)
private def box21995_6_gram48_right : Option (Grid 12) := box21995_6_gram48_rightRows.map Grid.ofRows
private theorem box21995_6_gram48_right_eq : splitChild? row21995Orientation.signs box21995_6_gram48_run0 0 0 1 11 (84108110911343) true = box21995_6_gram48_right := by decide +kernel

private def box21995_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram48_left.bind (run row21995Orientation.signs 22 0xa3b5a5b1a16454b1a6b0b460a0b361b0b690a3b89083a8b243b0b46098b382538053a0b285b1b351b251b051))).map Grid.toRows)
private def box21995_6_gram49_run0 : Option (Grid 12) := box21995_6_gram49_run0Rows.map Grid.ofRows
private theorem box21995_6_gram49_run0_eq : (box21995_6_gram48_left.bind (run row21995Orientation.signs 22 0xa3b5a5b1a16454b1a6b0b460a0b361b0b690a3b89083a8b243b0b46098b382538053a0b285b1b351b251b051)) = box21995_6_gram49_run0 := by decide +kernel

private theorem box21995_6_gram49_run : box21995_6_gram48_left.bind (run row21995Orientation.signs 22 0xa3b5a5b1a16454b1a6b0b460a0b361b0b690a3b89083a8b243b0b46098b382538053a0b285b1b351b251b051) = box21995_6_gram49_run0 :=
  box21995_6_gram49_run0_eq

private def box21995_6_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram49_run0 0 0 0 5 (200993862306134) false).map Grid.toRows)
private def box21995_6_gram49_left : Option (Grid 12) := box21995_6_gram49_leftRows.map Grid.ofRows
private theorem box21995_6_gram49_left_eq : splitChild? row21995Orientation.signs box21995_6_gram49_run0 0 0 0 5 (200993862306134) false = box21995_6_gram49_left := by decide +kernel

private def box21995_6_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram49_run0 0 0 0 5 (200993862306134) true).map Grid.toRows)
private def box21995_6_gram49_right : Option (Grid 12) := box21995_6_gram49_rightRows.map Grid.ofRows
private theorem box21995_6_gram49_right_eq : splitChild? row21995Orientation.signs box21995_6_gram49_run0 0 0 0 5 (200993862306134) true = box21995_6_gram49_right := by decide +kernel

private def box21995_6_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram49_left.bind (run row21995Orientation.signs 27 0x41baa1b8b1a4a164a893a342a2b142b1b4a1a690b460a1b898b3a0b3a8b2a3b2a0b2a132a2b1b3514351b251b0514051325021505310))).map Grid.toRows)
private def box21995_6_gram50_run0 : Option (Grid 12) := box21995_6_gram50_run0Rows.map Grid.ofRows
private theorem box21995_6_gram50_run0_eq : (box21995_6_gram49_left.bind (run row21995Orientation.signs 27 0x41baa1b8b1a4a164a893a342a2b142b1b4a1a690b460a1b898b3a0b3a8b2a3b2a0b2a132a2b1b3514351b251b0514051325021505310)) = box21995_6_gram50_run0 := by decide +kernel

private theorem box21995_6_gram50_run : box21995_6_gram49_left.bind (run row21995Orientation.signs 27 0x41baa1b8b1a4a164a893a342a2b142b1b4a1a690b460a1b898b3a0b3a8b2a3b2a0b2a132a2b1b3514351b251b0514051325021505310) = box21995_6_gram50_run0 :=
  box21995_6_gram50_run0_eq

def box21995_6_gram50 : Tree 12 := .close 27 0x41baa1b8b1a4a164a893a342a2b142b1b4a1a690b460a1b898b3a0b3a8b2a3b2a0b2a132a2b1b3514351b251b0514051325021505310
private theorem box21995_6_gram50_checked : box21995_6_gram50.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram49_left = true :=
  Tree.checkToFrom_close_eq box21995_6_gram50_run (by decide +kernel)

private def box21995_6_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram49_right.bind (run row21995Orientation.signs 18 0x91a4a194a164a6b091b09460a1b8a0b390838053a8b2a0b2a132a2b1b251b05121505310))).map Grid.toRows)
private def box21995_6_gram51_run0 : Option (Grid 12) := box21995_6_gram51_run0Rows.map Grid.ofRows
private theorem box21995_6_gram51_run0_eq : (box21995_6_gram49_right.bind (run row21995Orientation.signs 18 0x91a4a194a164a6b091b09460a1b8a0b390838053a8b2a0b2a132a2b1b251b05121505310)) = box21995_6_gram51_run0 := by decide +kernel

private theorem box21995_6_gram51_run : box21995_6_gram49_right.bind (run row21995Orientation.signs 18 0x91a4a194a164a6b091b09460a1b8a0b390838053a8b2a0b2a132a2b1b251b05121505310) = box21995_6_gram51_run0 :=
  box21995_6_gram51_run0_eq

def box21995_6_gram51 : Tree 12 := .close 18 0x91a4a194a164a6b091b09460a1b8a0b390838053a8b2a0b2a132a2b1b251b05121505310
private theorem box21995_6_gram51_checked : box21995_6_gram51.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram49_right = true :=
  Tree.checkToFrom_close_eq box21995_6_gram51_run (by decide +kernel)

def box21995_6_gram49 : Tree 12 := .split 22 0xa3b5a5b1a16454b1a6b0b460a0b361b0b690a3b89083a8b243b0b46098b382538053a0b285b1b351b251b051 0 5 (200993862306134) box21995_6_gram50 box21995_6_gram51
private theorem box21995_6_gram49_checked : box21995_6_gram49.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram48_left = true :=
  Tree.checkToFrom_split_eq box21995_6_gram49_run box21995_6_gram49_left_eq box21995_6_gram49_right_eq box21995_6_gram50_checked box21995_6_gram51_checked

private def box21995_6_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram48_right.bind (run row21995Orientation.signs 18 0x54b140b1b46040b1b690b4909460a3b89083a8b2738598b38253805385b1b351b251b051))).map Grid.toRows)
private def box21995_6_gram52_run0 : Option (Grid 12) := box21995_6_gram52_run0Rows.map Grid.ofRows
private theorem box21995_6_gram52_run0_eq : (box21995_6_gram48_right.bind (run row21995Orientation.signs 18 0x54b140b1b46040b1b690b4909460a3b89083a8b2738598b38253805385b1b351b251b051)) = box21995_6_gram52_run0 := by decide +kernel

private theorem box21995_6_gram52_run : box21995_6_gram48_right.bind (run row21995Orientation.signs 18 0x54b140b1b46040b1b690b4909460a3b89083a8b2738598b38253805385b1b351b251b051) = box21995_6_gram52_run0 :=
  box21995_6_gram52_run0_eq

private def box21995_6_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram52_run0 0 0 0 5 (200993862306134) false).map Grid.toRows)
private def box21995_6_gram52_left : Option (Grid 12) := box21995_6_gram52_leftRows.map Grid.ofRows
private theorem box21995_6_gram52_left_eq : splitChild? row21995Orientation.signs box21995_6_gram52_run0 0 0 0 5 (200993862306134) false = box21995_6_gram52_left := by decide +kernel

private def box21995_6_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram52_run0 0 0 0 5 (200993862306134) true).map Grid.toRows)
private def box21995_6_gram52_right : Option (Grid 12) := box21995_6_gram52_rightRows.map Grid.ofRows
private theorem box21995_6_gram52_right_eq : splitChild? row21995Orientation.signs box21995_6_gram52_run0 0 0 0 5 (200993862306134) true = box21995_6_gram52_right := by decide +kernel

private def box21995_6_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram52_left.bind (run row21995Orientation.signs 32 0xa271a23171baa3b8a194a164a8b2b732a1327132a6b091b061b09460b7203210a3b87385a2b3a0b3908382538053a8b2a3b2a0b27532b351b251b0514051325021505310))).map Grid.toRows)
private def box21995_6_gram53_run0 : Option (Grid 12) := box21995_6_gram53_run0Rows.map Grid.ofRows
private theorem box21995_6_gram53_run0_eq : (box21995_6_gram52_left.bind (run row21995Orientation.signs 32 0xa271a23171baa3b8a194a164a8b2b732a1327132a6b091b061b09460b7203210a3b87385a2b3a0b3908382538053a8b2a3b2a0b27532b351b251b0514051325021505310)) = box21995_6_gram53_run0 := by decide +kernel

private def box21995_6_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram53_run0.bind (run row21995Orientation.signs 2 0xa271a231))).map Grid.toRows)
private def box21995_6_gram53_run32 : Option (Grid 12) := box21995_6_gram53_run32Rows.map Grid.ofRows
private theorem box21995_6_gram53_run32_eq : (box21995_6_gram53_run0.bind (run row21995Orientation.signs 2 0xa271a231)) = box21995_6_gram53_run32 := by decide +kernel

private theorem box21995_6_gram53_run : box21995_6_gram52_left.bind (run row21995Orientation.signs 34 0xa271a23171baa3b8a194a164a8b2b732a1327132a6b091b061b09460b7203210a3b87385a2b3a0b3908382538053a8b2a3b2a0b27532b351b251b0514051325021505310) = box21995_6_gram53_run32 :=
  run_from_eq row21995Orientation.signs 32 2 0xa271a23171baa3b8a194a164a8b2b732a1327132a6b091b061b09460b7203210a3b87385a2b3a0b3908382538053a8b2a3b2a0b27532b351b251b0514051325021505310 box21995_6_gram53_run0_eq (box21995_6_gram53_run32_eq)

def box21995_6_gram53 : Tree 12 := .close 34 0xa271a23171baa3b8a194a164a8b2b732a1327132a6b091b061b09460b7203210a3b87385a2b3a0b3908382538053a8b2a3b2a0b27532b351b251b0514051325021505310
private theorem box21995_6_gram53_checked : box21995_6_gram53.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram52_left = true :=
  Tree.checkToFrom_close_eq box21995_6_gram53_run (by decide +kernel)

private def box21995_6_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram52_right.bind (run row21995Orientation.signs 32 0x41baa1b881a771a4a194a1648153a132713285b174b1b781a6b091b061b0b4909460b7203210a3b8a2b3a0b39083745381538053a8b2a3b2a0b27132703240b1b3514351b251b051b490b460325021505310))).map Grid.toRows)
private def box21995_6_gram54_run0 : Option (Grid 12) := box21995_6_gram54_run0Rows.map Grid.ofRows
private theorem box21995_6_gram54_run0_eq : (box21995_6_gram52_right.bind (run row21995Orientation.signs 32 0x41baa1b881a771a4a194a1648153a132713285b174b1b781a6b091b061b0b4909460b7203210a3b8a2b3a0b39083745381538053a8b2a3b2a0b27132703240b1b3514351b251b051b490b460325021505310)) = box21995_6_gram54_run0 := by decide +kernel

private def box21995_6_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram54_run0.bind (run row21995Orientation.signs 9 0x41baa1b881a771a4a194a1648153a1327132))).map Grid.toRows)
private def box21995_6_gram54_run32 : Option (Grid 12) := box21995_6_gram54_run32Rows.map Grid.ofRows
private theorem box21995_6_gram54_run32_eq : (box21995_6_gram54_run0.bind (run row21995Orientation.signs 9 0x41baa1b881a771a4a194a1648153a1327132)) = box21995_6_gram54_run32 := by decide +kernel

private theorem box21995_6_gram54_run : box21995_6_gram52_right.bind (run row21995Orientation.signs 41 0x41baa1b881a771a4a194a1648153a132713285b174b1b781a6b091b061b0b4909460b7203210a3b8a2b3a0b39083745381538053a8b2a3b2a0b27132703240b1b3514351b251b051b490b460325021505310) = box21995_6_gram54_run32 :=
  run_from_eq row21995Orientation.signs 32 9 0x41baa1b881a771a4a194a1648153a132713285b174b1b781a6b091b061b0b4909460b7203210a3b8a2b3a0b39083745381538053a8b2a3b2a0b27132703240b1b3514351b251b051b490b460325021505310 box21995_6_gram54_run0_eq (box21995_6_gram54_run32_eq)

def box21995_6_gram54 : Tree 12 := .close 41 0x41baa1b881a771a4a194a1648153a132713285b174b1b781a6b091b061b0b4909460b7203210a3b8a2b3a0b39083745381538053a8b2a3b2a0b27132703240b1b3514351b251b051b490b460325021505310
private theorem box21995_6_gram54_checked : box21995_6_gram54.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram52_right = true :=
  Tree.checkToFrom_close_eq box21995_6_gram54_run (by decide +kernel)

def box21995_6_gram52 : Tree 12 := .split 18 0x54b140b1b46040b1b690b4909460a3b89083a8b2738598b38253805385b1b351b251b051 0 5 (200993862306134) box21995_6_gram53 box21995_6_gram54
private theorem box21995_6_gram52_checked : box21995_6_gram52.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram48_right = true :=
  Tree.checkToFrom_split_eq box21995_6_gram52_run box21995_6_gram52_left_eq box21995_6_gram52_right_eq box21995_6_gram53_checked box21995_6_gram54_checked

def box21995_6_gram48 : Tree 12 := .split 5 0xb690b051325021505310 1 11 (84108110911343) box21995_6_gram49 box21995_6_gram52
private theorem box21995_6_gram48_checked : box21995_6_gram48.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram40_right = true :=
  Tree.checkToFrom_split_eq box21995_6_gram48_run box21995_6_gram48_left_eq box21995_6_gram48_right_eq box21995_6_gram49_checked box21995_6_gram52_checked

def box21995_6_gram40 : Tree 12 := .split 0 0x0 0 5 (195613790125226) box21995_6_gram41 box21995_6_gram48
private theorem box21995_6_gram40_checked : box21995_6_gram40.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram30_right = true :=
  Tree.checkToFrom_split_eq box21995_6_gram40_run box21995_6_gram40_left_eq box21995_6_gram40_right_eq box21995_6_gram41_checked box21995_6_gram48_checked

def box21995_6_gram30 : Tree 12 := .split 0 0x0 1 11 (78285928836310) box21995_6_gram31 box21995_6_gram40
theorem box21995_6_gram30_checked : box21995_6_gram30.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram20_right = true :=
  Tree.checkToFrom_split_eq box21995_6_gram30_run box21995_6_gram30_left_eq box21995_6_gram30_right_eq box21995_6_gram31_checked box21995_6_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
