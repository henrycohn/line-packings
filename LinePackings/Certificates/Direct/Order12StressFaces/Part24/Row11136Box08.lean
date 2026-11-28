module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11136Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11136Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11136 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11136_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11136Pattern row11136Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box11136_8_start : Option (Grid 12) := box11136_8_startRows.map Grid.ofRows
private theorem box11136_8_start_eq : (some (angleStart row11136Pattern row11136Cuts (207851678114774, 208221114021707))) = box11136_8_start := by decide +kernel

private def box11136_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_8_start.bind (run row11136Orientation.signs 4 0x21404021214086b9))).map Grid.toRows)
private def box11136_8_gram0_run0 : Option (Grid 12) := box11136_8_gram0_run0Rows.map Grid.ofRows
private theorem box11136_8_gram0_run0_eq : (box11136_8_start.bind (run row11136Orientation.signs 4 0x21404021214086b9)) = box11136_8_gram0_run0 := by decide +kernel

private theorem box11136_8_gram0_run : box11136_8_start.bind (run row11136Orientation.signs 4 0x21404021214086b9) = box11136_8_gram0_run0 :=
  box11136_8_gram0_run0_eq

private def box11136_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_8_gram0_run0 0 0 4 7 (-134402869487402) false).map Grid.toRows)
private def box11136_8_gram0_left : Option (Grid 12) := box11136_8_gram0_leftRows.map Grid.ofRows
private theorem box11136_8_gram0_left_eq : splitChild? row11136Orientation.signs box11136_8_gram0_run0 0 0 4 7 (-134402869487402) false = box11136_8_gram0_left := by decide +kernel

private def box11136_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_8_gram0_run0 0 0 4 7 (-134402869487402) true).map Grid.toRows)
private def box11136_8_gram0_right : Option (Grid 12) := box11136_8_gram0_rightRows.map Grid.ofRows
private theorem box11136_8_gram0_right_eq : splitChild? row11136Orientation.signs box11136_8_gram0_run0 0 0 4 7 (-134402869487402) true = box11136_8_gram0_right := by decide +kernel

private theorem box11136_8_gram1_run : box11136_8_gram0_left.bind (run row11136Orientation.signs 0 0x0) = box11136_8_gram0_left :=
  run_from_zero row11136Orientation.signs 0 box11136_8_gram0_left

private def box11136_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_8_gram0_left 0 0 4 7 (-171311991754555) false).map Grid.toRows)
private def box11136_8_gram1_left : Option (Grid 12) := box11136_8_gram1_leftRows.map Grid.ofRows
private theorem box11136_8_gram1_left_eq : splitChild? row11136Orientation.signs box11136_8_gram0_left 0 0 4 7 (-171311991754555) false = box11136_8_gram1_left := by decide +kernel

private def box11136_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_8_gram0_left 0 0 4 7 (-171311991754555) true).map Grid.toRows)
private def box11136_8_gram1_right : Option (Grid 12) := box11136_8_gram1_rightRows.map Grid.ofRows
private theorem box11136_8_gram1_right_eq : splitChild? row11136Orientation.signs box11136_8_gram0_left 0 0 4 7 (-171311991754555) true = box11136_8_gram1_right := by decide +kernel

private def box11136_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_8_gram1_left.bind (run row11136Orientation.signs 1 0x7041))).map Grid.toRows)
private def box11136_8_gram2_run0 : Option (Grid 12) := box11136_8_gram2_run0Rows.map Grid.ofRows
private theorem box11136_8_gram2_run0_eq : (box11136_8_gram1_left.bind (run row11136Orientation.signs 1 0x7041)) = box11136_8_gram2_run0 := by decide +kernel

private theorem box11136_8_gram2_run : box11136_8_gram1_left.bind (run row11136Orientation.signs 1 0x7041) = box11136_8_gram2_run0 :=
  box11136_8_gram2_run0_eq

def box11136_8_gram2 : Tree 12 := .close 1 0x7041
private theorem box11136_8_gram2_checked : box11136_8_gram2.checkToFrom row11136Orientation.signs (fun _ => false) box11136_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box11136_8_gram2_run (by decide +kernel)

private def box11136_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_8_gram1_right.bind (run row11136Orientation.signs 9 0x3210819393a882b6a2b5b254b4a754a79174))).map Grid.toRows)
private def box11136_8_gram3_run0 : Option (Grid 12) := box11136_8_gram3_run0Rows.map Grid.ofRows
private theorem box11136_8_gram3_run0_eq : (box11136_8_gram1_right.bind (run row11136Orientation.signs 9 0x3210819393a882b6a2b5b254b4a754a79174)) = box11136_8_gram3_run0 := by decide +kernel

private theorem box11136_8_gram3_run : box11136_8_gram1_right.bind (run row11136Orientation.signs 9 0x3210819393a882b6a2b5b254b4a754a79174) = box11136_8_gram3_run0 :=
  box11136_8_gram3_run0_eq

private def box11136_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_8_gram3_run0 0 0 4 7 (-152857430620979) false).map Grid.toRows)
private def box11136_8_gram3_left : Option (Grid 12) := box11136_8_gram3_leftRows.map Grid.ofRows
private theorem box11136_8_gram3_left_eq : splitChild? row11136Orientation.signs box11136_8_gram3_run0 0 0 4 7 (-152857430620979) false = box11136_8_gram3_left := by decide +kernel

private def box11136_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_8_gram3_run0 0 0 4 7 (-152857430620979) true).map Grid.toRows)
private def box11136_8_gram3_right : Option (Grid 12) := box11136_8_gram3_rightRows.map Grid.ofRows
private theorem box11136_8_gram3_right_eq : splitChild? row11136Orientation.signs box11136_8_gram3_run0 0 0 4 7 (-152857430620979) true = box11136_8_gram3_right := by decide +kernel

private def box11136_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_8_gram3_left.bind (run row11136Orientation.signs 19 0x321032a882b621b6b186b254a25482a386a9b198b9a7b6a7b4a754a7a974a674b17491749764))).map Grid.toRows)
private def box11136_8_gram4_run0 : Option (Grid 12) := box11136_8_gram4_run0Rows.map Grid.ofRows
private theorem box11136_8_gram4_run0_eq : (box11136_8_gram3_left.bind (run row11136Orientation.signs 19 0x321032a882b621b6b186b254a25482a386a9b198b9a7b6a7b4a754a7a974a674b17491749764)) = box11136_8_gram4_run0 := by decide +kernel

private theorem box11136_8_gram4_run : box11136_8_gram3_left.bind (run row11136Orientation.signs 19 0x321032a882b621b6b186b254a25482a386a9b198b9a7b6a7b4a754a7a974a674b17491749764) = box11136_8_gram4_run0 :=
  box11136_8_gram4_run0_eq

def box11136_8_gram4 : Tree 12 := .close 19 0x321032a882b621b6b186b254a25482a386a9b198b9a7b6a7b4a754a7a974a674b17491749764
private theorem box11136_8_gram4_checked : box11136_8_gram4.checkToFrom row11136Orientation.signs (fun _ => false) box11136_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box11136_8_gram4_run (by decide +kernel)

private def box11136_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_8_gram3_right.bind (run row11136Orientation.signs 26 0x321032a8a39782b621b6b186b174a964b254a25482a38193b183b34286a993a8b698b9a7b4a754a7a3974397a974a67491749764))).map Grid.toRows)
private def box11136_8_gram5_run0 : Option (Grid 12) := box11136_8_gram5_run0Rows.map Grid.ofRows
private theorem box11136_8_gram5_run0_eq : (box11136_8_gram3_right.bind (run row11136Orientation.signs 26 0x321032a8a39782b621b6b186b174a964b254a25482a38193b183b34286a993a8b698b9a7b4a754a7a3974397a974a67491749764)) = box11136_8_gram5_run0 := by decide +kernel

private theorem box11136_8_gram5_run : box11136_8_gram3_right.bind (run row11136Orientation.signs 26 0x321032a8a39782b621b6b186b174a964b254a25482a38193b183b34286a993a8b698b9a7b4a754a7a3974397a974a67491749764) = box11136_8_gram5_run0 :=
  box11136_8_gram5_run0_eq

def box11136_8_gram5 : Tree 12 := .close 26 0x321032a8a39782b621b6b186b174a964b254a25482a38193b183b34286a993a8b698b9a7b4a754a7a3974397a974a67491749764
private theorem box11136_8_gram5_checked : box11136_8_gram5.checkToFrom row11136Orientation.signs (fun _ => false) box11136_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box11136_8_gram5_run (by decide +kernel)

def box11136_8_gram3 : Tree 12 := .split 9 0x3210819393a882b6a2b5b254b4a754a79174 4 7 (-152857430620979) box11136_8_gram4 box11136_8_gram5
private theorem box11136_8_gram3_checked : box11136_8_gram3.checkToFrom row11136Orientation.signs (fun _ => false) box11136_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box11136_8_gram3_run box11136_8_gram3_left_eq box11136_8_gram3_right_eq box11136_8_gram4_checked box11136_8_gram5_checked

def box11136_8_gram1 : Tree 12 := .split 0 0x0 4 7 (-171311991754555) box11136_8_gram2 box11136_8_gram3
private theorem box11136_8_gram1_checked : box11136_8_gram1.checkToFrom row11136Orientation.signs (fun _ => false) box11136_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box11136_8_gram1_run box11136_8_gram1_left_eq box11136_8_gram1_right_eq box11136_8_gram2_checked box11136_8_gram3_checked

private def box11136_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_8_gram0_right.bind (run row11136Orientation.signs 32 0x93a874b6a675a674a964b6a765a774b6a675a674b6a765a774b6a675a674b6a765a774b6a675a674b6a765a774b6a675a674b6a765a774b6a675a674b6a765a774b6a675a674b6a765a774b6a675a674b6a765a7a6757465a67465a754a77465a67454a7746554a772a4))).map Grid.toRows)
private def box11136_8_gram6_run0 : Option (Grid 12) := box11136_8_gram6_run0Rows.map Grid.ofRows
private theorem box11136_8_gram6_run0_eq : (box11136_8_gram0_right.bind (run row11136Orientation.signs 32 0x93a874b6a675a674a964b6a765a774b6a675a674b6a765a774b6a675a674b6a765a774b6a675a674b6a765a774b6a675a674b6a765a774b6a675a674b6a765a774b6a675a674b6a765a774b6a675a674b6a765a7a6757465a67465a754a77465a67454a7746554a772a4)) = box11136_8_gram6_run0 := by decide +kernel

private def box11136_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_8_gram6_run0.bind (run row11136Orientation.signs 21 0x93a874b6a675a674a964b6a765a774b6a675a674b6a765a774b6a675a674b6a765a774b6a675a674b6a7))).map Grid.toRows)
private def box11136_8_gram6_run32 : Option (Grid 12) := box11136_8_gram6_run32Rows.map Grid.ofRows
private theorem box11136_8_gram6_run32_eq : (box11136_8_gram6_run0.bind (run row11136Orientation.signs 21 0x93a874b6a675a674a964b6a765a774b6a675a674b6a765a774b6a675a674b6a765a774b6a675a674b6a7)) = box11136_8_gram6_run32 := by decide +kernel

private theorem box11136_8_gram6_run : box11136_8_gram0_right.bind (run row11136Orientation.signs 53 0x93a874b6a675a674a964b6a765a774b6a675a674b6a765a774b6a675a674b6a765a774b6a675a674b6a765a774b6a675a674b6a765a774b6a675a674b6a765a774b6a675a674b6a765a774b6a675a674b6a765a7a6757465a67465a754a77465a67454a7746554a772a4) = box11136_8_gram6_run32 :=
  run_from_eq row11136Orientation.signs 32 21 0x93a874b6a675a674a964b6a765a774b6a675a674b6a765a774b6a675a674b6a765a774b6a675a674b6a765a774b6a675a674b6a765a774b6a675a674b6a765a774b6a675a674b6a765a774b6a675a674b6a765a7a6757465a67465a754a77465a67454a7746554a772a4 box11136_8_gram6_run0_eq (box11136_8_gram6_run32_eq)

private def box11136_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_8_gram6_run32 0 0 4 7 (-103781519146524) false).map Grid.toRows)
private def box11136_8_gram6_left : Option (Grid 12) := box11136_8_gram6_leftRows.map Grid.ofRows
private theorem box11136_8_gram6_left_eq : splitChild? row11136Orientation.signs box11136_8_gram6_run32 0 0 4 7 (-103781519146524) false = box11136_8_gram6_left := by decide +kernel

private def box11136_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_8_gram6_run32 0 0 4 7 (-103781519146524) true).map Grid.toRows)
private def box11136_8_gram6_right : Option (Grid 12) := box11136_8_gram6_rightRows.map Grid.ofRows
private theorem box11136_8_gram6_right_eq : splitChild? row11136Orientation.signs box11136_8_gram6_run32 0 0 4 7 (-103781519146524) true = box11136_8_gram6_right := by decide +kernel

private def box11136_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_8_gram6_left.bind (run row11136Orientation.signs 12 0xb496b986b47686b9b698b964b698b964b698b9a7b4a79764))).map Grid.toRows)
private def box11136_8_gram7_run0 : Option (Grid 12) := box11136_8_gram7_run0Rows.map Grid.ofRows
private theorem box11136_8_gram7_run0_eq : (box11136_8_gram6_left.bind (run row11136Orientation.signs 12 0xb496b986b47686b9b698b964b698b964b698b9a7b4a79764)) = box11136_8_gram7_run0 := by decide +kernel

private theorem box11136_8_gram7_run : box11136_8_gram6_left.bind (run row11136Orientation.signs 12 0xb496b986b47686b9b698b964b698b964b698b9a7b4a79764) = box11136_8_gram7_run0 :=
  box11136_8_gram7_run0_eq

def box11136_8_gram7 : Tree 12 := .close 12 0xb496b986b47686b9b698b964b698b964b698b9a7b4a79764
private theorem box11136_8_gram7_checked : box11136_8_gram7.checkToFrom row11136Orientation.signs (fun _ => false) box11136_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box11136_8_gram7_run (by decide +kernel)

private def box11136_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_8_gram6_right.bind (run row11136Orientation.signs 20 0x724121303120321032a993a8a3972196a276427672a461a4a194a6749274a1749174a96497647264))).map Grid.toRows)
private def box11136_8_gram8_run0 : Option (Grid 12) := box11136_8_gram8_run0Rows.map Grid.ofRows
private theorem box11136_8_gram8_run0_eq : (box11136_8_gram6_right.bind (run row11136Orientation.signs 20 0x724121303120321032a993a8a3972196a276427672a461a4a194a6749274a1749174a96497647264)) = box11136_8_gram8_run0 := by decide +kernel

private theorem box11136_8_gram8_run : box11136_8_gram6_right.bind (run row11136Orientation.signs 20 0x724121303120321032a993a8a3972196a276427672a461a4a194a6749274a1749174a96497647264) = box11136_8_gram8_run0 :=
  box11136_8_gram8_run0_eq

def box11136_8_gram8 : Tree 12 := .close 20 0x724121303120321032a993a8a3972196a276427672a461a4a194a6749274a1749174a96497647264
private theorem box11136_8_gram8_checked : box11136_8_gram8.checkToFrom row11136Orientation.signs (fun _ => false) box11136_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box11136_8_gram8_run (by decide +kernel)

def box11136_8_gram6 : Tree 12 := .split 53 0x93a874b6a675a674a964b6a765a774b6a675a674b6a765a774b6a675a674b6a765a774b6a675a674b6a765a774b6a675a674b6a765a774b6a675a674b6a765a774b6a675a674b6a765a774b6a675a674b6a765a7a6757465a67465a754a77465a67454a7746554a772a4 4 7 (-103781519146524) box11136_8_gram7 box11136_8_gram8
private theorem box11136_8_gram6_checked : box11136_8_gram6.checkToFrom row11136Orientation.signs (fun _ => false) box11136_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box11136_8_gram6_run box11136_8_gram6_left_eq box11136_8_gram6_right_eq box11136_8_gram7_checked box11136_8_gram8_checked

def box11136_8_gram0 : Tree 12 := .split 4 0x21404021214086b9 4 7 (-134402869487402) box11136_8_gram1 box11136_8_gram6
private theorem box11136_8_gram0_checked : box11136_8_gram0.checkToFrom row11136Orientation.signs (fun _ => false) box11136_8_start = true :=
  Tree.checkToFrom_split_eq box11136_8_gram0_run box11136_8_gram0_left_eq box11136_8_gram0_right_eq box11136_8_gram1_checked box11136_8_gram6_checked

def box11136_8 : CoherenceTree 12 := .box box11136_8_gram0

theorem box11136_8_checked : box11136_8.withAngles row11136Pattern row11136Orientation.signs row11136Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11136Pattern) (s := row11136Orientation.signs) (cuts := row11136Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box11136_8_gram0)
    box11136_8_start_eq box11136_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
