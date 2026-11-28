module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27793Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27793Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27793 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27793_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27793Pattern row27793Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box27793_5_start : Option (Grid 12) := box27793_5_startRows.map Grid.ofRows
private theorem box27793_5_start_eq : (some (angleStart row27793Pattern row27793Cuts (205635062673177, 206004498580110))) = box27793_5_start := by decide +kernel

private def box27793_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_5_start.bind (run row27793Orientation.signs 9 0x71b4a653b78171b4a78495a3a09384b1b781))).map Grid.toRows)
private def box27793_5_gram0_run0 : Option (Grid 12) := box27793_5_gram0_run0Rows.map Grid.ofRows
private theorem box27793_5_gram0_run0_eq : (box27793_5_start.bind (run row27793Orientation.signs 9 0x71b4a653b78171b4a78495a3a09384b1b781)) = box27793_5_gram0_run0 := by decide +kernel

private theorem box27793_5_gram0_run : box27793_5_start.bind (run row27793Orientation.signs 9 0x71b4a653b78171b4a78495a3a09384b1b781) = box27793_5_gram0_run0 :=
  box27793_5_gram0_run0_eq

private def box27793_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_5_gram0_run0 0 0 1 9 (124784108535140) false).map Grid.toRows)
private def box27793_5_gram0_left : Option (Grid 12) := box27793_5_gram0_leftRows.map Grid.ofRows
private theorem box27793_5_gram0_left_eq : splitChild? row27793Orientation.signs box27793_5_gram0_run0 0 0 1 9 (124784108535140) false = box27793_5_gram0_left := by decide +kernel

private def box27793_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_5_gram0_run0 0 0 1 9 (124784108535140) true).map Grid.toRows)
private def box27793_5_gram0_right : Option (Grid 12) := box27793_5_gram0_rightRows.map Grid.ofRows
private theorem box27793_5_gram0_right_eq : splitChild? row27793Orientation.signs box27793_5_gram0_run0 0 0 1 9 (124784108535140) true = box27793_5_gram0_right := by decide +kernel

private def box27793_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_5_gram0_left.bind (run row27793Orientation.signs 1 0xa193))).map Grid.toRows)
private def box27793_5_gram1_run0 : Option (Grid 12) := box27793_5_gram1_run0Rows.map Grid.ofRows
private theorem box27793_5_gram1_run0_eq : (box27793_5_gram0_left.bind (run row27793Orientation.signs 1 0xa193)) = box27793_5_gram1_run0 := by decide +kernel

private theorem box27793_5_gram1_run : box27793_5_gram0_left.bind (run row27793Orientation.signs 1 0xa193) = box27793_5_gram1_run0 :=
  box27793_5_gram1_run0_eq

private def box27793_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_5_gram1_run0 0 0 1 9 (84643217752137) false).map Grid.toRows)
private def box27793_5_gram1_left : Option (Grid 12) := box27793_5_gram1_leftRows.map Grid.ofRows
private theorem box27793_5_gram1_left_eq : splitChild? row27793Orientation.signs box27793_5_gram1_run0 0 0 1 9 (84643217752137) false = box27793_5_gram1_left := by decide +kernel

private def box27793_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_5_gram1_run0 0 0 1 9 (84643217752137) true).map Grid.toRows)
private def box27793_5_gram1_right : Option (Grid 12) := box27793_5_gram1_rightRows.map Grid.ofRows
private theorem box27793_5_gram1_right_eq : splitChild? row27793Orientation.signs box27793_5_gram1_run0 0 0 1 9 (84643217752137) true = box27793_5_gram1_right := by decide +kernel

private def box27793_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_5_gram1_left.bind (run row27793Orientation.signs 2 0xa7434391))).map Grid.toRows)
private def box27793_5_gram2_run0 : Option (Grid 12) := box27793_5_gram2_run0Rows.map Grid.ofRows
private theorem box27793_5_gram2_run0_eq : (box27793_5_gram1_left.bind (run row27793Orientation.signs 2 0xa7434391)) = box27793_5_gram2_run0 := by decide +kernel

private theorem box27793_5_gram2_run : box27793_5_gram1_left.bind (run row27793Orientation.signs 2 0xa7434391) = box27793_5_gram2_run0 :=
  box27793_5_gram2_run0_eq

def box27793_5_gram2 : Tree 12 := .close 2 0xa7434391
private theorem box27793_5_gram2_checked : box27793_5_gram2.checkToFrom row27793Orientation.signs (fun _ => false) box27793_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box27793_5_gram2_run (by decide +kernel)

private def box27793_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_5_gram1_right.bind (run row27793Orientation.signs 2 0x43919031))).map Grid.toRows)
private def box27793_5_gram3_run0 : Option (Grid 12) := box27793_5_gram3_run0Rows.map Grid.ofRows
private theorem box27793_5_gram3_run0_eq : (box27793_5_gram1_right.bind (run row27793Orientation.signs 2 0x43919031)) = box27793_5_gram3_run0 := by decide +kernel

private theorem box27793_5_gram3_run : box27793_5_gram1_right.bind (run row27793Orientation.signs 2 0x43919031) = box27793_5_gram3_run0 :=
  box27793_5_gram3_run0_eq

private def box27793_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_5_gram3_run0 0 0 5 9 (-56948189814858) false).map Grid.toRows)
private def box27793_5_gram3_left : Option (Grid 12) := box27793_5_gram3_leftRows.map Grid.ofRows
private theorem box27793_5_gram3_left_eq : splitChild? row27793Orientation.signs box27793_5_gram3_run0 0 0 5 9 (-56948189814858) false = box27793_5_gram3_left := by decide +kernel

private def box27793_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_5_gram3_run0 0 0 5 9 (-56948189814858) true).map Grid.toRows)
private def box27793_5_gram3_right : Option (Grid 12) := box27793_5_gram3_rightRows.map Grid.ofRows
private theorem box27793_5_gram3_right_eq : splitChild? row27793Orientation.signs box27793_5_gram3_run0 0 0 5 9 (-56948189814858) true = box27793_5_gram3_right := by decide +kernel

private def box27793_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_5_gram3_left.bind (run row27793Orientation.signs 32 0x762060b9b0a870a880a7a087ba6580b470b4b06476a3a063a653607270627091ba4197417341b04197314031649060b963a9b7a8a6b5b1a5b06571a4a78476a364a350a36083a063607284b1a091809170914371ba4197417341b04197314031a6b5b1a5a1b471a4a78476a398b184b14371ba41734186b986a9a6b5b1a5ba65a1b471a4a784a65398b184b1ba4163a953a9b1a5a395a195ba6595a3a953a653ba7163a953a9b695a39571a4a194a9535091))).map Grid.toRows)
private def box27793_5_gram4_run0 : Option (Grid 12) := box27793_5_gram4_run0Rows.map Grid.ofRows
private theorem box27793_5_gram4_run0_eq : (box27793_5_gram3_left.bind (run row27793Orientation.signs 32 0x762060b9b0a870a880a7a087ba6580b470b4b06476a3a063a653607270627091ba4197417341b04197314031649060b963a9b7a8a6b5b1a5b06571a4a78476a364a350a36083a063607284b1a091809170914371ba4197417341b04197314031a6b5b1a5a1b471a4a78476a398b184b14371ba41734186b986a9a6b5b1a5ba65a1b471a4a784a65398b184b1ba4163a953a9b1a5a395a195ba6595a3a953a653ba7163a953a9b695a39571a4a194a9535091)) = box27793_5_gram4_run0 := by decide +kernel

private def box27793_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_5_gram4_run0.bind (run row27793Orientation.signs 32 0x762060b9b0a870a880a7a087ba6580b470b4b06476a3a063a653607270627091ba4197417341b04197314031649060b963a9b7a8a6b5b1a5b06571a4a78476a364a350a36083a063607284b1a091809170914371ba4197417341b04197314031a6b5b1a5a1b471a4a78476a398b184b14371))).map Grid.toRows)
private def box27793_5_gram4_run32 : Option (Grid 12) := box27793_5_gram4_run32Rows.map Grid.ofRows
private theorem box27793_5_gram4_run32_eq : (box27793_5_gram4_run0.bind (run row27793Orientation.signs 32 0x762060b9b0a870a880a7a087ba6580b470b4b06476a3a063a653607270627091ba4197417341b04197314031649060b963a9b7a8a6b5b1a5b06571a4a78476a364a350a36083a063607284b1a091809170914371ba4197417341b04197314031a6b5b1a5a1b471a4a78476a398b184b14371)) = box27793_5_gram4_run32 := by decide +kernel

private def box27793_5_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_5_gram4_run32.bind (run row27793Orientation.signs 25 0x762060b9b0a870a880a7a087ba6580b470b4b06476a3a063a653607270627091ba4197417341b04197314031649060b963a9))).map Grid.toRows)
private def box27793_5_gram4_run64 : Option (Grid 12) := box27793_5_gram4_run64Rows.map Grid.ofRows
private theorem box27793_5_gram4_run64_eq : (box27793_5_gram4_run32.bind (run row27793Orientation.signs 25 0x762060b9b0a870a880a7a087ba6580b470b4b06476a3a063a653607270627091ba4197417341b04197314031649060b963a9)) = box27793_5_gram4_run64 := by decide +kernel

private theorem box27793_5_gram4_run : box27793_5_gram3_left.bind (run row27793Orientation.signs 89 0x762060b9b0a870a880a7a087ba6580b470b4b06476a3a063a653607270627091ba4197417341b04197314031649060b963a9b7a8a6b5b1a5b06571a4a78476a364a350a36083a063607284b1a091809170914371ba4197417341b04197314031a6b5b1a5a1b471a4a78476a398b184b14371ba41734186b986a9a6b5b1a5ba65a1b471a4a784a65398b184b1ba4163a953a9b1a5a395a195ba6595a3a953a653ba7163a953a9b695a39571a4a194a9535091) = box27793_5_gram4_run64 :=
  run_from_eq row27793Orientation.signs 32 57 0x762060b9b0a870a880a7a087ba6580b470b4b06476a3a063a653607270627091ba4197417341b04197314031649060b963a9b7a8a6b5b1a5b06571a4a78476a364a350a36083a063607284b1a091809170914371ba4197417341b04197314031a6b5b1a5a1b471a4a78476a398b184b14371ba41734186b986a9a6b5b1a5ba65a1b471a4a784a65398b184b1ba4163a953a9b1a5a395a195ba6595a3a953a653ba7163a953a9b695a39571a4a194a9535091 box27793_5_gram4_run0_eq (run_from_eq row27793Orientation.signs 32 25 0x762060b9b0a870a880a7a087ba6580b470b4b06476a3a063a653607270627091ba4197417341b04197314031649060b963a9b7a8a6b5b1a5b06571a4a78476a364a350a36083a063607284b1a091809170914371ba4197417341b04197314031a6b5b1a5a1b471a4a78476a398b184b14371 box27793_5_gram4_run32_eq (box27793_5_gram4_run64_eq))

def box27793_5_gram4 : Tree 12 := .close 89 0x762060b9b0a870a880a7a087ba6580b470b4b06476a3a063a653607270627091ba4197417341b04197314031649060b963a9b7a8a6b5b1a5b06571a4a78476a364a350a36083a063607284b1a091809170914371ba4197417341b04197314031a6b5b1a5a1b471a4a78476a398b184b14371ba41734186b986a9a6b5b1a5ba65a1b471a4a784a65398b184b1ba4163a953a9b1a5a395a195ba6595a3a953a653ba7163a953a9b695a39571a4a194a9535091
private theorem box27793_5_gram4_checked : box27793_5_gram4.checkToFrom row27793Orientation.signs (fun _ => false) box27793_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box27793_5_gram4_run (by decide +kernel)

private def box27793_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_5_gram3_right.bind (run row27793Orientation.signs 1 0xb695))).map Grid.toRows)
private def box27793_5_gram5_run0 : Option (Grid 12) := box27793_5_gram5_run0Rows.map Grid.ofRows
private theorem box27793_5_gram5_run0_eq : (box27793_5_gram3_right.bind (run row27793Orientation.signs 1 0xb695)) = box27793_5_gram5_run0 := by decide +kernel

private theorem box27793_5_gram5_run : box27793_5_gram3_right.bind (run row27793Orientation.signs 1 0xb695) = box27793_5_gram5_run0 :=
  box27793_5_gram5_run0_eq

def box27793_5_gram5 : Tree 12 := .close 1 0xb695
private theorem box27793_5_gram5_checked : box27793_5_gram5.checkToFrom row27793Orientation.signs (fun _ => false) box27793_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box27793_5_gram5_run (by decide +kernel)

def box27793_5_gram3 : Tree 12 := .split 2 0x43919031 5 9 (-56948189814858) box27793_5_gram4 box27793_5_gram5
private theorem box27793_5_gram3_checked : box27793_5_gram3.checkToFrom row27793Orientation.signs (fun _ => false) box27793_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box27793_5_gram3_run box27793_5_gram3_left_eq box27793_5_gram3_right_eq box27793_5_gram4_checked box27793_5_gram5_checked

def box27793_5_gram1 : Tree 12 := .split 1 0xa193 1 9 (84643217752137) box27793_5_gram2 box27793_5_gram3
private theorem box27793_5_gram1_checked : box27793_5_gram1.checkToFrom row27793Orientation.signs (fun _ => false) box27793_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27793_5_gram1_run box27793_5_gram1_left_eq box27793_5_gram1_right_eq box27793_5_gram2_checked box27793_5_gram3_checked

private theorem box27793_5_gram6_run : box27793_5_gram0_right.bind (run row27793Orientation.signs 0 0x0) = box27793_5_gram0_right :=
  run_from_zero row27793Orientation.signs 0 box27793_5_gram0_right

private def box27793_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_5_gram0_right 0 0 1 9 (164924999318143) false).map Grid.toRows)
private def box27793_5_gram6_left : Option (Grid 12) := box27793_5_gram6_leftRows.map Grid.ofRows
private theorem box27793_5_gram6_left_eq : splitChild? row27793Orientation.signs box27793_5_gram0_right 0 0 1 9 (164924999318143) false = box27793_5_gram6_left := by decide +kernel

private def box27793_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_5_gram0_right 0 0 1 9 (164924999318143) true).map Grid.toRows)
private def box27793_5_gram6_right : Option (Grid 12) := box27793_5_gram6_rightRows.map Grid.ofRows
private theorem box27793_5_gram6_right_eq : splitChild? row27793Orientation.signs box27793_5_gram0_right 0 0 1 9 (164924999318143) true = box27793_5_gram6_right := by decide +kernel

private def box27793_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_5_gram6_left.bind (run row27793Orientation.signs 4 0x709197b14391b091))).map Grid.toRows)
private def box27793_5_gram7_run0 : Option (Grid 12) := box27793_5_gram7_run0Rows.map Grid.ofRows
private theorem box27793_5_gram7_run0_eq : (box27793_5_gram6_left.bind (run row27793Orientation.signs 4 0x709197b14391b091)) = box27793_5_gram7_run0 := by decide +kernel

private theorem box27793_5_gram7_run : box27793_5_gram6_left.bind (run row27793Orientation.signs 4 0x709197b14391b091) = box27793_5_gram7_run0 :=
  box27793_5_gram7_run0_eq

private def box27793_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_5_gram7_run0 0 0 5 9 (-56948189814858) false).map Grid.toRows)
private def box27793_5_gram7_left : Option (Grid 12) := box27793_5_gram7_leftRows.map Grid.ofRows
private theorem box27793_5_gram7_left_eq : splitChild? row27793Orientation.signs box27793_5_gram7_run0 0 0 5 9 (-56948189814858) false = box27793_5_gram7_left := by decide +kernel

private def box27793_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_5_gram7_run0 0 0 5 9 (-56948189814858) true).map Grid.toRows)
private def box27793_5_gram7_right : Option (Grid 12) := box27793_5_gram7_rightRows.map Grid.ofRows
private theorem box27793_5_gram7_right_eq : splitChild? row27793Orientation.signs box27793_5_gram7_run0 0 0 5 9 (-56948189814858) true = box27793_5_gram7_right := by decide +kernel

private def box27793_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_5_gram7_left.bind (run row27793Orientation.signs 27 0x1063607276b170b163b963a9b1a5ba95b365b06571a495a360a3607276b1ba61a051b341503153a9b695a395a1956195a193a9535091))).map Grid.toRows)
private def box27793_5_gram8_run0 : Option (Grid 12) := box27793_5_gram8_run0Rows.map Grid.ofRows
private theorem box27793_5_gram8_run0_eq : (box27793_5_gram7_left.bind (run row27793Orientation.signs 27 0x1063607276b170b163b963a9b1a5ba95b365b06571a495a360a3607276b1ba61a051b341503153a9b695a395a1956195a193a9535091)) = box27793_5_gram8_run0 := by decide +kernel

private theorem box27793_5_gram8_run : box27793_5_gram7_left.bind (run row27793Orientation.signs 27 0x1063607276b170b163b963a9b1a5ba95b365b06571a495a360a3607276b1ba61a051b341503153a9b695a395a1956195a193a9535091) = box27793_5_gram8_run0 :=
  box27793_5_gram8_run0_eq

def box27793_5_gram8 : Tree 12 := .close 27 0x1063607276b170b163b963a9b1a5ba95b365b06571a495a360a3607276b1ba61a051b341503153a9b695a395a1956195a193a9535091
private theorem box27793_5_gram8_checked : box27793_5_gram8.checkToFrom row27793Orientation.signs (fun _ => false) box27793_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box27793_5_gram8_run (by decide +kernel)

private def box27793_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_5_gram7_right.bind (run row27793Orientation.signs 1 0xb695))).map Grid.toRows)
private def box27793_5_gram9_run0 : Option (Grid 12) := box27793_5_gram9_run0Rows.map Grid.ofRows
private theorem box27793_5_gram9_run0_eq : (box27793_5_gram7_right.bind (run row27793Orientation.signs 1 0xb695)) = box27793_5_gram9_run0 := by decide +kernel

private theorem box27793_5_gram9_run : box27793_5_gram7_right.bind (run row27793Orientation.signs 1 0xb695) = box27793_5_gram9_run0 :=
  box27793_5_gram9_run0_eq

def box27793_5_gram9 : Tree 12 := .close 1 0xb695
private theorem box27793_5_gram9_checked : box27793_5_gram9.checkToFrom row27793Orientation.signs (fun _ => false) box27793_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box27793_5_gram9_run (by decide +kernel)

def box27793_5_gram7 : Tree 12 := .split 4 0x709197b14391b091 5 9 (-56948189814858) box27793_5_gram8 box27793_5_gram9
private theorem box27793_5_gram7_checked : box27793_5_gram7.checkToFrom row27793Orientation.signs (fun _ => false) box27793_5_gram6_left = true :=
  Tree.checkToFrom_split_eq box27793_5_gram7_run box27793_5_gram7_left_eq box27793_5_gram7_right_eq box27793_5_gram8_checked box27793_5_gram9_checked

private def box27793_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_5_gram6_right.bind (run row27793Orientation.signs 1 0xb691))).map Grid.toRows)
private def box27793_5_gram10_run0 : Option (Grid 12) := box27793_5_gram10_run0Rows.map Grid.ofRows
private theorem box27793_5_gram10_run0_eq : (box27793_5_gram6_right.bind (run row27793Orientation.signs 1 0xb691)) = box27793_5_gram10_run0 := by decide +kernel

private theorem box27793_5_gram10_run : box27793_5_gram6_right.bind (run row27793Orientation.signs 1 0xb691) = box27793_5_gram10_run0 :=
  box27793_5_gram10_run0_eq

def box27793_5_gram10 : Tree 12 := .close 1 0xb691
private theorem box27793_5_gram10_checked : box27793_5_gram10.checkToFrom row27793Orientation.signs (fun _ => false) box27793_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box27793_5_gram10_run (by decide +kernel)

def box27793_5_gram6 : Tree 12 := .split 0 0x0 1 9 (164924999318143) box27793_5_gram7 box27793_5_gram10
private theorem box27793_5_gram6_checked : box27793_5_gram6.checkToFrom row27793Orientation.signs (fun _ => false) box27793_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27793_5_gram6_run box27793_5_gram6_left_eq box27793_5_gram6_right_eq box27793_5_gram7_checked box27793_5_gram10_checked

def box27793_5_gram0 : Tree 12 := .split 9 0x71b4a653b78171b4a78495a3a09384b1b781 1 9 (124784108535140) box27793_5_gram1 box27793_5_gram6
private theorem box27793_5_gram0_checked : box27793_5_gram0.checkToFrom row27793Orientation.signs (fun _ => false) box27793_5_start = true :=
  Tree.checkToFrom_split_eq box27793_5_gram0_run box27793_5_gram0_left_eq box27793_5_gram0_right_eq box27793_5_gram1_checked box27793_5_gram6_checked

def box27793_5 : CoherenceTree 12 := .box box27793_5_gram0

theorem box27793_5_checked : box27793_5.withAngles row27793Pattern row27793Orientation.signs row27793Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27793Pattern) (s := row27793Orientation.signs) (cuts := row27793Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27793_5_gram0)
    box27793_5_start_eq box27793_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
