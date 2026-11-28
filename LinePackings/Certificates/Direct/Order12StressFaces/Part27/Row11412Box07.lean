module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11412Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11412Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11412 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11412_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11412Pattern row11412Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box11412_7_start : Option (Grid 12) := box11412_7_startRows.map Grid.ofRows
private theorem box11412_7_start_eq : (some (angleStart row11412Pattern row11412Cuts (206373934487043, 206743370393976))) = box11412_7_start := by decide +kernel

private def box11412_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_7_start.bind (run row11412Orientation.signs 13 0x76328753b3726452703260326130b4a9537632766573b2637653))).map Grid.toRows)
private def box11412_7_gram0_run0 : Option (Grid 12) := box11412_7_gram0_run0Rows.map Grid.ofRows
private theorem box11412_7_gram0_run0_eq : (box11412_7_start.bind (run row11412Orientation.signs 13 0x76328753b3726452703260326130b4a9537632766573b2637653)) = box11412_7_gram0_run0 := by decide +kernel

private theorem box11412_7_gram0_run : box11412_7_start.bind (run row11412Orientation.signs 13 0x76328753b3726452703260326130b4a9537632766573b2637653) = box11412_7_gram0_run0 :=
  box11412_7_gram0_run0_eq

private def box11412_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_7_gram0_run0 0 0 6 10 (116139792878994) false).map Grid.toRows)
private def box11412_7_gram0_left : Option (Grid 12) := box11412_7_gram0_leftRows.map Grid.ofRows
private theorem box11412_7_gram0_left_eq : splitChild? row11412Orientation.signs box11412_7_gram0_run0 0 0 6 10 (116139792878994) false = box11412_7_gram0_left := by decide +kernel

private def box11412_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_7_gram0_run0 0 0 6 10 (116139792878994) true).map Grid.toRows)
private def box11412_7_gram0_right : Option (Grid 12) := box11412_7_gram0_rightRows.map Grid.ofRows
private theorem box11412_7_gram0_right_eq : splitChild? row11412Orientation.signs box11412_7_gram0_run0 0 0 6 10 (116139792878994) true = box11412_7_gram0_right := by decide +kernel

private def box11412_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_7_gram0_left.bind (run row11412Orientation.signs 21 0x708387a585a787a585a787a585a787a585a787a585a787a585a787a585a787a564b996a885a7a375a365))).map Grid.toRows)
private def box11412_7_gram1_run0 : Option (Grid 12) := box11412_7_gram1_run0Rows.map Grid.ofRows
private theorem box11412_7_gram1_run0_eq : (box11412_7_gram0_left.bind (run row11412Orientation.signs 21 0x708387a585a787a585a787a585a787a585a787a585a787a585a787a585a787a564b996a885a7a375a365)) = box11412_7_gram1_run0 := by decide +kernel

private theorem box11412_7_gram1_run : box11412_7_gram0_left.bind (run row11412Orientation.signs 21 0x708387a585a787a585a787a585a787a585a787a585a787a585a787a585a787a564b996a885a7a375a365) = box11412_7_gram1_run0 :=
  box11412_7_gram1_run0_eq

private def box11412_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_7_gram1_run0 0 0 6 10 (70838004121503) false).map Grid.toRows)
private def box11412_7_gram1_left : Option (Grid 12) := box11412_7_gram1_leftRows.map Grid.ofRows
private theorem box11412_7_gram1_left_eq : splitChild? row11412Orientation.signs box11412_7_gram1_run0 0 0 6 10 (70838004121503) false = box11412_7_gram1_left := by decide +kernel

private def box11412_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_7_gram1_run0 0 0 6 10 (70838004121503) true).map Grid.toRows)
private def box11412_7_gram1_right : Option (Grid 12) := box11412_7_gram1_rightRows.map Grid.ofRows
private theorem box11412_7_gram1_right_eq : splitChild? row11412Orientation.signs box11412_7_gram1_run0 0 0 6 10 (70838004121503) true = box11412_7_gram1_right := by decide +kernel

private def box11412_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_7_gram1_left.bind (run row11412Orientation.signs 11 0x304143a993b6b3a693a643a640a6a37676a5a365a073))).map Grid.toRows)
private def box11412_7_gram2_run0 : Option (Grid 12) := box11412_7_gram2_run0Rows.map Grid.ofRows
private theorem box11412_7_gram2_run0_eq : (box11412_7_gram1_left.bind (run row11412Orientation.signs 11 0x304143a993b6b3a693a643a640a6a37676a5a365a073)) = box11412_7_gram2_run0 := by decide +kernel

private theorem box11412_7_gram2_run : box11412_7_gram1_left.bind (run row11412Orientation.signs 11 0x304143a993b6b3a693a643a640a6a37676a5a365a073) = box11412_7_gram2_run0 :=
  box11412_7_gram2_run0_eq

def box11412_7_gram2 : Tree 12 := .close 11 0x304143a993b6b3a693a643a640a6a37676a5a365a073
private theorem box11412_7_gram2_checked : box11412_7_gram2.checkToFrom row11412Orientation.signs (fun _ => false) box11412_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box11412_7_gram2_run (by decide +kernel)

private theorem box11412_7_gram3_run : box11412_7_gram1_right.bind (run row11412Orientation.signs 0 0x0) = box11412_7_gram1_right :=
  run_from_zero row11412Orientation.signs 0 box11412_7_gram1_right

private def box11412_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_7_gram1_right 0 0 6 7 (57801715717097) false).map Grid.toRows)
private def box11412_7_gram3_left : Option (Grid 12) := box11412_7_gram3_leftRows.map Grid.ofRows
private theorem box11412_7_gram3_left_eq : splitChild? row11412Orientation.signs box11412_7_gram1_right 0 0 6 7 (57801715717097) false = box11412_7_gram3_left := by decide +kernel

private def box11412_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_7_gram1_right 0 0 6 7 (57801715717097) true).map Grid.toRows)
private def box11412_7_gram3_right : Option (Grid 12) := box11412_7_gram3_rightRows.map Grid.ofRows
private theorem box11412_7_gram3_right_eq : splitChild? row11412Orientation.signs box11412_7_gram1_right 0 0 6 7 (57801715717097) true = box11412_7_gram3_right := by decide +kernel

private def box11412_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_7_gram3_left.bind (run row11412Orientation.signs 2 0x53a6a376))).map Grid.toRows)
private def box11412_7_gram4_run0 : Option (Grid 12) := box11412_7_gram4_run0Rows.map Grid.ofRows
private theorem box11412_7_gram4_run0_eq : (box11412_7_gram3_left.bind (run row11412Orientation.signs 2 0x53a6a376)) = box11412_7_gram4_run0 := by decide +kernel

private theorem box11412_7_gram4_run : box11412_7_gram3_left.bind (run row11412Orientation.signs 2 0x53a6a376) = box11412_7_gram4_run0 :=
  box11412_7_gram4_run0_eq

def box11412_7_gram4 : Tree 12 := .close 2 0x53a6a376
private theorem box11412_7_gram4_checked : box11412_7_gram4.checkToFrom row11412Orientation.signs (fun _ => false) box11412_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box11412_7_gram4_run (by decide +kernel)

private def box11412_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_7_gram3_right.bind (run row11412Orientation.signs 15 0x30414021213043ba42bab376b2763276a275a365a2656573726376536372))).map Grid.toRows)
private def box11412_7_gram5_run0 : Option (Grid 12) := box11412_7_gram5_run0Rows.map Grid.ofRows
private theorem box11412_7_gram5_run0_eq : (box11412_7_gram3_right.bind (run row11412Orientation.signs 15 0x30414021213043ba42bab376b2763276a275a365a2656573726376536372)) = box11412_7_gram5_run0 := by decide +kernel

private theorem box11412_7_gram5_run : box11412_7_gram3_right.bind (run row11412Orientation.signs 15 0x30414021213043ba42bab376b2763276a275a365a2656573726376536372) = box11412_7_gram5_run0 :=
  box11412_7_gram5_run0_eq

def box11412_7_gram5 : Tree 12 := .close 15 0x30414021213043ba42bab376b2763276a275a365a2656573726376536372
private theorem box11412_7_gram5_checked : box11412_7_gram5.checkToFrom row11412Orientation.signs (fun _ => false) box11412_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box11412_7_gram5_run (by decide +kernel)

def box11412_7_gram3 : Tree 12 := .split 0 0x0 6 7 (57801715717097) box11412_7_gram4 box11412_7_gram5
private theorem box11412_7_gram3_checked : box11412_7_gram3.checkToFrom row11412Orientation.signs (fun _ => false) box11412_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box11412_7_gram3_run box11412_7_gram3_left_eq box11412_7_gram3_right_eq box11412_7_gram4_checked box11412_7_gram5_checked

def box11412_7_gram1 : Tree 12 := .split 21 0x708387a585a787a585a787a585a787a585a787a585a787a585a787a585a787a564b996a885a7a375a365 6 10 (70838004121503) box11412_7_gram2 box11412_7_gram3
private theorem box11412_7_gram1_checked : box11412_7_gram1.checkToFrom row11412Orientation.signs (fun _ => false) box11412_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box11412_7_gram1_run box11412_7_gram1_left_eq box11412_7_gram1_right_eq box11412_7_gram2_checked box11412_7_gram3_checked

private theorem box11412_7_gram6_run : box11412_7_gram0_right.bind (run row11412Orientation.signs 0 0x0) = box11412_7_gram0_right :=
  run_from_zero row11412Orientation.signs 0 box11412_7_gram0_right

private def box11412_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_7_gram0_right 0 0 6 10 (161441581636485) false).map Grid.toRows)
private def box11412_7_gram6_left : Option (Grid 12) := box11412_7_gram6_leftRows.map Grid.ofRows
private theorem box11412_7_gram6_left_eq : splitChild? row11412Orientation.signs box11412_7_gram0_right 0 0 6 10 (161441581636485) false = box11412_7_gram6_left := by decide +kernel

private def box11412_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_7_gram0_right 0 0 6 10 (161441581636485) true).map Grid.toRows)
private def box11412_7_gram6_right : Option (Grid 12) := box11412_7_gram6_rightRows.map Grid.ofRows
private theorem box11412_7_gram6_right_eq : splitChild? row11412Orientation.signs box11412_7_gram0_right 0 0 6 10 (161441581636485) true = box11412_7_gram6_right := by decide +kernel

private def box11412_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_7_gram6_left.bind (run row11412Orientation.signs 4 0x613063a8a375a365))).map Grid.toRows)
private def box11412_7_gram7_run0 : Option (Grid 12) := box11412_7_gram7_run0Rows.map Grid.ofRows
private theorem box11412_7_gram7_run0_eq : (box11412_7_gram6_left.bind (run row11412Orientation.signs 4 0x613063a8a375a365)) = box11412_7_gram7_run0 := by decide +kernel

private theorem box11412_7_gram7_run : box11412_7_gram6_left.bind (run row11412Orientation.signs 4 0x613063a8a375a365) = box11412_7_gram7_run0 :=
  box11412_7_gram7_run0_eq

private def box11412_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_7_gram7_run0 0 0 6 7 (57333951578094) false).map Grid.toRows)
private def box11412_7_gram7_left : Option (Grid 12) := box11412_7_gram7_leftRows.map Grid.ofRows
private theorem box11412_7_gram7_left_eq : splitChild? row11412Orientation.signs box11412_7_gram7_run0 0 0 6 7 (57333951578094) false = box11412_7_gram7_left := by decide +kernel

private def box11412_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_7_gram7_run0 0 0 6 7 (57333951578094) true).map Grid.toRows)
private def box11412_7_gram7_right : Option (Grid 12) := box11412_7_gram7_rightRows.map Grid.ofRows
private theorem box11412_7_gram7_right_eq : splitChild? row11412Orientation.signs box11412_7_gram7_run0 0 0 6 7 (57333951578094) true = box11412_7_gram7_right := by decide +kernel

private def box11412_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_7_gram7_left.bind (run row11412Orientation.signs 7 0x5376b17365322130b376b2763276))).map Grid.toRows)
private def box11412_7_gram8_run0 : Option (Grid 12) := box11412_7_gram8_run0Rows.map Grid.ofRows
private theorem box11412_7_gram8_run0_eq : (box11412_7_gram7_left.bind (run row11412Orientation.signs 7 0x5376b17365322130b376b2763276)) = box11412_7_gram8_run0 := by decide +kernel

private theorem box11412_7_gram8_run : box11412_7_gram7_left.bind (run row11412Orientation.signs 7 0x5376b17365322130b376b2763276) = box11412_7_gram8_run0 :=
  box11412_7_gram8_run0_eq

private def box11412_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_7_gram8_run0 0 0 6 10 (138790687257739) false).map Grid.toRows)
private def box11412_7_gram8_left : Option (Grid 12) := box11412_7_gram8_leftRows.map Grid.ofRows
private theorem box11412_7_gram8_left_eq : splitChild? row11412Orientation.signs box11412_7_gram8_run0 0 0 6 10 (138790687257739) false = box11412_7_gram8_left := by decide +kernel

private def box11412_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_7_gram8_run0 0 0 6 10 (138790687257739) true).map Grid.toRows)
private def box11412_7_gram8_right : Option (Grid 12) := box11412_7_gram8_rightRows.map Grid.ofRows
private theorem box11412_7_gram8_right_eq : splitChild? row11412Orientation.signs box11412_7_gram8_run0 0 0 6 10 (138790687257739) true = box11412_7_gram8_right := by decide +kernel

private def box11412_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_7_gram8_left.bind (run row11412Orientation.signs 32 0xb27676a572a5a2656532a271b23121303210b376b1a421b3a183a1638163b231b321613063a8b376a365b1a4b154a18351836083b5736573b563a1638163613063a885a653765176a36565a7))).map Grid.toRows)
private def box11412_7_gram9_run0 : Option (Grid 12) := box11412_7_gram9_run0Rows.map Grid.ofRows
private theorem box11412_7_gram9_run0_eq : (box11412_7_gram8_left.bind (run row11412Orientation.signs 32 0xb27676a572a5a2656532a271b23121303210b376b1a421b3a183a1638163b231b321613063a8b376a365b1a4b154a18351836083b5736573b563a1638163613063a885a653765176a36565a7)) = box11412_7_gram9_run0 := by decide +kernel

private def box11412_7_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_7_gram9_run0.bind (run row11412Orientation.signs 6 0xb27676a572a5a2656532a271))).map Grid.toRows)
private def box11412_7_gram9_run32 : Option (Grid 12) := box11412_7_gram9_run32Rows.map Grid.ofRows
private theorem box11412_7_gram9_run32_eq : (box11412_7_gram9_run0.bind (run row11412Orientation.signs 6 0xb27676a572a5a2656532a271)) = box11412_7_gram9_run32 := by decide +kernel

private theorem box11412_7_gram9_run : box11412_7_gram8_left.bind (run row11412Orientation.signs 38 0xb27676a572a5a2656532a271b23121303210b376b1a421b3a183a1638163b231b321613063a8b376a365b1a4b154a18351836083b5736573b563a1638163613063a885a653765176a36565a7) = box11412_7_gram9_run32 :=
  run_from_eq row11412Orientation.signs 32 6 0xb27676a572a5a2656532a271b23121303210b376b1a421b3a183a1638163b231b321613063a8b376a365b1a4b154a18351836083b5736573b563a1638163613063a885a653765176a36565a7 box11412_7_gram9_run0_eq (box11412_7_gram9_run32_eq)

def box11412_7_gram9 : Tree 12 := .close 38 0xb27676a572a5a2656532a271b23121303210b376b1a421b3a183a1638163b231b321613063a8b376a365b1a4b154a18351836083b5736573b563a1638163613063a885a653765176a36565a7
private theorem box11412_7_gram9_checked : box11412_7_gram9.checkToFrom row11412Orientation.signs (fun _ => false) box11412_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box11412_7_gram9_run (by decide +kernel)

private def box11412_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_7_gram8_right.bind (run row11412Orientation.signs 7 0x708387a564b985a6657396ba63a8))).map Grid.toRows)
private def box11412_7_gram10_run0 : Option (Grid 12) := box11412_7_gram10_run0Rows.map Grid.ofRows
private theorem box11412_7_gram10_run0_eq : (box11412_7_gram8_right.bind (run row11412Orientation.signs 7 0x708387a564b985a6657396ba63a8)) = box11412_7_gram10_run0 := by decide +kernel

private theorem box11412_7_gram10_run : box11412_7_gram8_right.bind (run row11412Orientation.signs 7 0x708387a564b985a6657396ba63a8) = box11412_7_gram10_run0 :=
  box11412_7_gram10_run0_eq

private def box11412_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_7_gram10_run0 0 0 6 7 (39240276525437) false).map Grid.toRows)
private def box11412_7_gram10_left : Option (Grid 12) := box11412_7_gram10_leftRows.map Grid.ofRows
private theorem box11412_7_gram10_left_eq : splitChild? row11412Orientation.signs box11412_7_gram10_run0 0 0 6 7 (39240276525437) false = box11412_7_gram10_left := by decide +kernel

private def box11412_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_7_gram10_run0 0 0 6 7 (39240276525437) true).map Grid.toRows)
private def box11412_7_gram10_right : Option (Grid 12) := box11412_7_gram10_rightRows.map Grid.ofRows
private theorem box11412_7_gram10_right_eq : splitChild? row11412Orientation.signs box11412_7_gram10_run0 0 0 6 7 (39240276525437) true = box11412_7_gram10_right := by decide +kernel

private def box11412_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_7_gram10_left.bind (run row11412Orientation.signs 32 0x61a461b3a183b1326132a4b164b1a3b132b1b4a1ba71b231b3212130321064b9a1b4b1a4a19421b3a1838163b132613232b1b4a1b231b32191bab1a4a183a163b4a1a375b1545183b132b130b57653765176b0a4a183b573a073b263a1638163b063706365326132603240312130b3764376b2763276))).map Grid.toRows)
private def box11412_7_gram11_run0 : Option (Grid 12) := box11412_7_gram11_run0Rows.map Grid.ofRows
private theorem box11412_7_gram11_run0_eq : (box11412_7_gram10_left.bind (run row11412Orientation.signs 32 0x61a461b3a183b1326132a4b164b1a3b132b1b4a1ba71b231b3212130321064b9a1b4b1a4a19421b3a1838163b132613232b1b4a1b231b32191bab1a4a183a163b4a1a375b1545183b132b130b57653765176b0a4a183b573a073b263a1638163b063706365326132603240312130b3764376b2763276)) = box11412_7_gram11_run0 := by decide +kernel

private def box11412_7_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_7_gram11_run0.bind (run row11412Orientation.signs 27 0x61a461b3a183b1326132a4b164b1a3b132b1b4a1ba71b231b3212130321064b9a1b4b1a4a19421b3a1838163b132613232b1b4a1b231))).map Grid.toRows)
private def box11412_7_gram11_run32 : Option (Grid 12) := box11412_7_gram11_run32Rows.map Grid.ofRows
private theorem box11412_7_gram11_run32_eq : (box11412_7_gram11_run0.bind (run row11412Orientation.signs 27 0x61a461b3a183b1326132a4b164b1a3b132b1b4a1ba71b231b3212130321064b9a1b4b1a4a19421b3a1838163b132613232b1b4a1b231)) = box11412_7_gram11_run32 := by decide +kernel

private theorem box11412_7_gram11_run : box11412_7_gram10_left.bind (run row11412Orientation.signs 59 0x61a461b3a183b1326132a4b164b1a3b132b1b4a1ba71b231b3212130321064b9a1b4b1a4a19421b3a1838163b132613232b1b4a1b231b32191bab1a4a183a163b4a1a375b1545183b132b130b57653765176b0a4a183b573a073b263a1638163b063706365326132603240312130b3764376b2763276) = box11412_7_gram11_run32 :=
  run_from_eq row11412Orientation.signs 32 27 0x61a461b3a183b1326132a4b164b1a3b132b1b4a1ba71b231b3212130321064b9a1b4b1a4a19421b3a1838163b132613232b1b4a1b231b32191bab1a4a183a163b4a1a375b1545183b132b130b57653765176b0a4a183b573a073b263a1638163b063706365326132603240312130b3764376b2763276 box11412_7_gram11_run0_eq (box11412_7_gram11_run32_eq)

def box11412_7_gram11 : Tree 12 := .close 59 0x61a461b3a183b1326132a4b164b1a3b132b1b4a1ba71b231b3212130321064b9a1b4b1a4a19421b3a1838163b132613232b1b4a1b231b32191bab1a4a183a163b4a1a375b1545183b132b130b57653765176b0a4a183b573a073b263a1638163b063706365326132603240312130b3764376b2763276
private theorem box11412_7_gram11_checked : box11412_7_gram11.checkToFrom row11412Orientation.signs (fun _ => false) box11412_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box11412_7_gram11_run (by decide +kernel)

private def box11412_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_7_gram10_right.bind (run row11412Orientation.signs 14 0xb1a4b154a1835183b563816351636532b1326132b3765376b2763276))).map Grid.toRows)
private def box11412_7_gram12_run0 : Option (Grid 12) := box11412_7_gram12_run0Rows.map Grid.ofRows
private theorem box11412_7_gram12_run0_eq : (box11412_7_gram10_right.bind (run row11412Orientation.signs 14 0xb1a4b154a1835183b563816351636532b1326132b3765376b2763276)) = box11412_7_gram12_run0 := by decide +kernel

private theorem box11412_7_gram12_run : box11412_7_gram10_right.bind (run row11412Orientation.signs 14 0xb1a4b154a1835183b563816351636532b1326132b3765376b2763276) = box11412_7_gram12_run0 :=
  box11412_7_gram12_run0_eq

def box11412_7_gram12 : Tree 12 := .close 14 0xb1a4b154a1835183b563816351636532b1326132b3765376b2763276
private theorem box11412_7_gram12_checked : box11412_7_gram12.checkToFrom row11412Orientation.signs (fun _ => false) box11412_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box11412_7_gram12_run (by decide +kernel)

def box11412_7_gram10 : Tree 12 := .split 7 0x708387a564b985a6657396ba63a8 6 7 (39240276525437) box11412_7_gram11 box11412_7_gram12
private theorem box11412_7_gram10_checked : box11412_7_gram10.checkToFrom row11412Orientation.signs (fun _ => false) box11412_7_gram8_right = true :=
  Tree.checkToFrom_split_eq box11412_7_gram10_run box11412_7_gram10_left_eq box11412_7_gram10_right_eq box11412_7_gram11_checked box11412_7_gram12_checked

def box11412_7_gram8 : Tree 12 := .split 7 0x5376b17365322130b376b2763276 6 10 (138790687257739) box11412_7_gram9 box11412_7_gram10
private theorem box11412_7_gram8_checked : box11412_7_gram8.checkToFrom row11412Orientation.signs (fun _ => false) box11412_7_gram7_left = true :=
  Tree.checkToFrom_split_eq box11412_7_gram8_run box11412_7_gram8_left_eq box11412_7_gram8_right_eq box11412_7_gram9_checked box11412_7_gram10_checked

private def box11412_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_7_gram7_right.bind (run row11412Orientation.signs 13 0x30414021213043ba42bab376b276327672a5a275a26565737263))).map Grid.toRows)
private def box11412_7_gram13_run0 : Option (Grid 12) := box11412_7_gram13_run0Rows.map Grid.ofRows
private theorem box11412_7_gram13_run0_eq : (box11412_7_gram7_right.bind (run row11412Orientation.signs 13 0x30414021213043ba42bab376b276327672a5a275a26565737263)) = box11412_7_gram13_run0 := by decide +kernel

private theorem box11412_7_gram13_run : box11412_7_gram7_right.bind (run row11412Orientation.signs 13 0x30414021213043ba42bab376b276327672a5a275a26565737263) = box11412_7_gram13_run0 :=
  box11412_7_gram13_run0_eq

def box11412_7_gram13 : Tree 12 := .close 13 0x30414021213043ba42bab376b276327672a5a275a26565737263
private theorem box11412_7_gram13_checked : box11412_7_gram13.checkToFrom row11412Orientation.signs (fun _ => false) box11412_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box11412_7_gram13_run (by decide +kernel)

def box11412_7_gram7 : Tree 12 := .split 4 0x613063a8a375a365 6 7 (57333951578094) box11412_7_gram8 box11412_7_gram13
private theorem box11412_7_gram7_checked : box11412_7_gram7.checkToFrom row11412Orientation.signs (fun _ => false) box11412_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box11412_7_gram7_run box11412_7_gram7_left_eq box11412_7_gram7_right_eq box11412_7_gram8_checked box11412_7_gram13_checked

private def box11412_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_7_gram6_right.bind (run row11412Orientation.signs 1 0xa376))).map Grid.toRows)
private def box11412_7_gram14_run0 : Option (Grid 12) := box11412_7_gram14_run0Rows.map Grid.ofRows
private theorem box11412_7_gram14_run0_eq : (box11412_7_gram6_right.bind (run row11412Orientation.signs 1 0xa376)) = box11412_7_gram14_run0 := by decide +kernel

private theorem box11412_7_gram14_run : box11412_7_gram6_right.bind (run row11412Orientation.signs 1 0xa376) = box11412_7_gram14_run0 :=
  box11412_7_gram14_run0_eq

private def box11412_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_7_gram14_run0 0 0 6 7 (53482914945333) false).map Grid.toRows)
private def box11412_7_gram14_left : Option (Grid 12) := box11412_7_gram14_leftRows.map Grid.ofRows
private theorem box11412_7_gram14_left_eq : splitChild? row11412Orientation.signs box11412_7_gram14_run0 0 0 6 7 (53482914945333) false = box11412_7_gram14_left := by decide +kernel

private def box11412_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_7_gram14_run0 0 0 6 7 (53482914945333) true).map Grid.toRows)
private def box11412_7_gram14_right : Option (Grid 12) := box11412_7_gram14_rightRows.map Grid.ofRows
private theorem box11412_7_gram14_right_eq : splitChild? row11412Orientation.signs box11412_7_gram14_run0 0 0 6 7 (53482914945333) true = box11412_7_gram14_right := by decide +kernel

private def box11412_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_7_gram14_left.bind (run row11412Orientation.signs 25 0x87a585a787a5a37585a7537687a565a885a787a585a787a585a787a585a7827687a5875385a7537687a5213065a885a73276))).map Grid.toRows)
private def box11412_7_gram15_run0 : Option (Grid 12) := box11412_7_gram15_run0Rows.map Grid.ofRows
private theorem box11412_7_gram15_run0_eq : (box11412_7_gram14_left.bind (run row11412Orientation.signs 25 0x87a585a787a5a37585a7537687a565a885a787a585a787a585a787a585a7827687a5875385a7537687a5213065a885a73276)) = box11412_7_gram15_run0 := by decide +kernel

private theorem box11412_7_gram15_run : box11412_7_gram14_left.bind (run row11412Orientation.signs 25 0x87a585a787a5a37585a7537687a565a885a787a585a787a585a787a585a7827687a5875385a7537687a5213065a885a73276) = box11412_7_gram15_run0 :=
  box11412_7_gram15_run0_eq

private def box11412_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_7_gram15_run0 0 0 6 10 (184092476015230) false).map Grid.toRows)
private def box11412_7_gram15_left : Option (Grid 12) := box11412_7_gram15_leftRows.map Grid.ofRows
private theorem box11412_7_gram15_left_eq : splitChild? row11412Orientation.signs box11412_7_gram15_run0 0 0 6 10 (184092476015230) false = box11412_7_gram15_left := by decide +kernel

private def box11412_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_7_gram15_run0 0 0 6 10 (184092476015230) true).map Grid.toRows)
private def box11412_7_gram15_right : Option (Grid 12) := box11412_7_gram15_rightRows.map Grid.ofRows
private theorem box11412_7_gram15_right_eq : splitChild? row11412Orientation.signs box11412_7_gram15_run0 0 0 6 10 (184092476015230) true = box11412_7_gram15_right := by decide +kernel

private def box11412_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_7_gram15_left.bind (run row11412Orientation.signs 7 0xb173b376a183817263a882a6a286))).map Grid.toRows)
private def box11412_7_gram16_run0 : Option (Grid 12) := box11412_7_gram16_run0Rows.map Grid.ofRows
private theorem box11412_7_gram16_run0_eq : (box11412_7_gram15_left.bind (run row11412Orientation.signs 7 0xb173b376a183817263a882a6a286)) = box11412_7_gram16_run0 := by decide +kernel

private theorem box11412_7_gram16_run : box11412_7_gram15_left.bind (run row11412Orientation.signs 7 0xb173b376a183817263a882a6a286) = box11412_7_gram16_run0 :=
  box11412_7_gram16_run0_eq

private def box11412_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_7_gram16_run0 0 0 6 7 (37314758209056) false).map Grid.toRows)
private def box11412_7_gram16_left : Option (Grid 12) := box11412_7_gram16_leftRows.map Grid.ofRows
private theorem box11412_7_gram16_left_eq : splitChild? row11412Orientation.signs box11412_7_gram16_run0 0 0 6 7 (37314758209056) false = box11412_7_gram16_left := by decide +kernel

private def box11412_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_7_gram16_run0 0 0 6 7 (37314758209056) true).map Grid.toRows)
private def box11412_7_gram16_right : Option (Grid 12) := box11412_7_gram16_rightRows.map Grid.ofRows
private theorem box11412_7_gram16_right_eq : splitChild? row11412Orientation.signs box11412_7_gram16_run0 0 0 6 7 (37314758209056) true = box11412_7_gram16_right := by decide +kernel

private def box11412_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_7_gram16_left.bind (run row11412Orientation.signs 32 0x9154956393b263b26532513232b1b231b3212130321092ba91ba92b6a1b4b1a421b3b132b231b321a176b1a4b154a183817261722130b4a951a7a286ba76b576b376b27682763276b176a17651766172))).map Grid.toRows)
private def box11412_7_gram17_run0 : Option (Grid 12) := box11412_7_gram17_run0Rows.map Grid.ofRows
private theorem box11412_7_gram17_run0_eq : (box11412_7_gram16_left.bind (run row11412Orientation.signs 32 0x9154956393b263b26532513232b1b231b3212130321092ba91ba92b6a1b4b1a421b3b132b231b321a176b1a4b154a183817261722130b4a951a7a286ba76b576b376b27682763276b176a17651766172)) = box11412_7_gram17_run0 := by decide +kernel

private def box11412_7_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_7_gram17_run0.bind (run row11412Orientation.signs 8 0x9154956393b263b26532513232b1b231))).map Grid.toRows)
private def box11412_7_gram17_run32 : Option (Grid 12) := box11412_7_gram17_run32Rows.map Grid.ofRows
private theorem box11412_7_gram17_run32_eq : (box11412_7_gram17_run0.bind (run row11412Orientation.signs 8 0x9154956393b263b26532513232b1b231)) = box11412_7_gram17_run32 := by decide +kernel

private theorem box11412_7_gram17_run : box11412_7_gram16_left.bind (run row11412Orientation.signs 40 0x9154956393b263b26532513232b1b231b3212130321092ba91ba92b6a1b4b1a421b3b132b231b321a176b1a4b154a183817261722130b4a951a7a286ba76b576b376b27682763276b176a17651766172) = box11412_7_gram17_run32 :=
  run_from_eq row11412Orientation.signs 32 8 0x9154956393b263b26532513232b1b231b3212130321092ba91ba92b6a1b4b1a421b3b132b231b321a176b1a4b154a183817261722130b4a951a7a286ba76b576b376b27682763276b176a17651766172 box11412_7_gram17_run0_eq (box11412_7_gram17_run32_eq)

def box11412_7_gram17 : Tree 12 := .close 40 0x9154956393b263b26532513232b1b231b3212130321092ba91ba92b6a1b4b1a421b3b132b231b321a176b1a4b154a183817261722130b4a951a7a286ba76b576b376b27682763276b176a17651766172
private theorem box11412_7_gram17_checked : box11412_7_gram17.checkToFrom row11412Orientation.signs (fun _ => false) box11412_7_gram16_left = true :=
  Tree.checkToFrom_close_eq box11412_7_gram17_run (by decide +kernel)

private def box11412_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_7_gram16_right.bind (run row11412Orientation.signs 16 0xb1545183b5738172b1322130b4a9b5a785a753a787a6ba76b376a376b2763276))).map Grid.toRows)
private def box11412_7_gram18_run0 : Option (Grid 12) := box11412_7_gram18_run0Rows.map Grid.ofRows
private theorem box11412_7_gram18_run0_eq : (box11412_7_gram16_right.bind (run row11412Orientation.signs 16 0xb1545183b5738172b1322130b4a9b5a785a753a787a6ba76b376a376b2763276)) = box11412_7_gram18_run0 := by decide +kernel

private theorem box11412_7_gram18_run : box11412_7_gram16_right.bind (run row11412Orientation.signs 16 0xb1545183b5738172b1322130b4a9b5a785a753a787a6ba76b376a376b2763276) = box11412_7_gram18_run0 :=
  box11412_7_gram18_run0_eq

def box11412_7_gram18 : Tree 12 := .close 16 0xb1545183b5738172b1322130b4a9b5a785a753a787a6ba76b376a376b2763276
private theorem box11412_7_gram18_checked : box11412_7_gram18.checkToFrom row11412Orientation.signs (fun _ => false) box11412_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box11412_7_gram18_run (by decide +kernel)

def box11412_7_gram16 : Tree 12 := .split 7 0xb173b376a183817263a882a6a286 6 7 (37314758209056) box11412_7_gram17 box11412_7_gram18
private theorem box11412_7_gram16_checked : box11412_7_gram16.checkToFrom row11412Orientation.signs (fun _ => false) box11412_7_gram15_left = true :=
  Tree.checkToFrom_split_eq box11412_7_gram16_run box11412_7_gram16_left_eq box11412_7_gram16_right_eq box11412_7_gram17_checked box11412_7_gram18_checked

private def box11412_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_7_gram15_right.bind (run row11412Orientation.signs 1 0xa076))).map Grid.toRows)
private def box11412_7_gram19_run0 : Option (Grid 12) := box11412_7_gram19_run0Rows.map Grid.ofRows
private theorem box11412_7_gram19_run0_eq : (box11412_7_gram15_right.bind (run row11412Orientation.signs 1 0xa076)) = box11412_7_gram19_run0 := by decide +kernel

private theorem box11412_7_gram19_run : box11412_7_gram15_right.bind (run row11412Orientation.signs 1 0xa076) = box11412_7_gram19_run0 :=
  box11412_7_gram19_run0_eq

def box11412_7_gram19 : Tree 12 := .close 1 0xa076
private theorem box11412_7_gram19_checked : box11412_7_gram19.checkToFrom row11412Orientation.signs (fun _ => false) box11412_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box11412_7_gram19_run (by decide +kernel)

def box11412_7_gram15 : Tree 12 := .split 25 0x87a585a787a5a37585a7537687a565a885a787a585a787a585a787a585a7827687a5875385a7537687a5213065a885a73276 6 10 (184092476015230) box11412_7_gram16 box11412_7_gram19
private theorem box11412_7_gram15_checked : box11412_7_gram15.checkToFrom row11412Orientation.signs (fun _ => false) box11412_7_gram14_left = true :=
  Tree.checkToFrom_split_eq box11412_7_gram15_run box11412_7_gram15_left_eq box11412_7_gram15_right_eq box11412_7_gram16_checked box11412_7_gram19_checked

private def box11412_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_7_gram14_right.bind (run row11412Orientation.signs 1 0xa076))).map Grid.toRows)
private def box11412_7_gram20_run0 : Option (Grid 12) := box11412_7_gram20_run0Rows.map Grid.ofRows
private theorem box11412_7_gram20_run0_eq : (box11412_7_gram14_right.bind (run row11412Orientation.signs 1 0xa076)) = box11412_7_gram20_run0 := by decide +kernel

private theorem box11412_7_gram20_run : box11412_7_gram14_right.bind (run row11412Orientation.signs 1 0xa076) = box11412_7_gram20_run0 :=
  box11412_7_gram20_run0_eq

def box11412_7_gram20 : Tree 12 := .close 1 0xa076
private theorem box11412_7_gram20_checked : box11412_7_gram20.checkToFrom row11412Orientation.signs (fun _ => false) box11412_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box11412_7_gram20_run (by decide +kernel)

def box11412_7_gram14 : Tree 12 := .split 1 0xa376 6 7 (53482914945333) box11412_7_gram15 box11412_7_gram20
private theorem box11412_7_gram14_checked : box11412_7_gram14.checkToFrom row11412Orientation.signs (fun _ => false) box11412_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box11412_7_gram14_run box11412_7_gram14_left_eq box11412_7_gram14_right_eq box11412_7_gram15_checked box11412_7_gram20_checked

def box11412_7_gram6 : Tree 12 := .split 0 0x0 6 10 (161441581636485) box11412_7_gram7 box11412_7_gram14
private theorem box11412_7_gram6_checked : box11412_7_gram6.checkToFrom row11412Orientation.signs (fun _ => false) box11412_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box11412_7_gram6_run box11412_7_gram6_left_eq box11412_7_gram6_right_eq box11412_7_gram7_checked box11412_7_gram14_checked

def box11412_7_gram0 : Tree 12 := .split 13 0x76328753b3726452703260326130b4a9537632766573b2637653 6 10 (116139792878994) box11412_7_gram1 box11412_7_gram6
private theorem box11412_7_gram0_checked : box11412_7_gram0.checkToFrom row11412Orientation.signs (fun _ => false) box11412_7_start = true :=
  Tree.checkToFrom_split_eq box11412_7_gram0_run box11412_7_gram0_left_eq box11412_7_gram0_right_eq box11412_7_gram1_checked box11412_7_gram6_checked

def box11412_7 : CoherenceTree 12 := .box box11412_7_gram0

theorem box11412_7_checked : box11412_7.withAngles row11412Pattern row11412Orientation.signs row11412Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11412Pattern) (s := row11412Orientation.signs) (cuts := row11412Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box11412_7_gram0)
    box11412_7_start_eq box11412_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
