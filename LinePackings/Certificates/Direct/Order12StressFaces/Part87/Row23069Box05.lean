module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23069Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23069Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23069 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23069_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23069Pattern row23069Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box23069_5_start : Option (Grid 12) := box23069_5_startRows.map Grid.ofRows
private theorem box23069_5_start_eq : (some (angleStart row23069Pattern row23069Cuts (207112806300908, 207482242207841))) = box23069_5_start := by decide +kernel

private def box23069_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_5_start.bind (run row23069Orientation.signs 23 0x21303210a3b8b3a8215380515021a96021303210a3b895b7b375a064b2738273a073875321535481327021303210))).map Grid.toRows)
private def box23069_5_gram0_run0 : Option (Grid 12) := box23069_5_gram0_run0Rows.map Grid.ofRows
private theorem box23069_5_gram0_run0_eq : (box23069_5_start.bind (run row23069Orientation.signs 23 0x21303210a3b8b3a8215380515021a96021303210a3b895b7b375a064b2738273a073875321535481327021303210)) = box23069_5_gram0_run0 := by decide +kernel

private theorem box23069_5_gram0_run : box23069_5_start.bind (run row23069Orientation.signs 23 0x21303210a3b8b3a8215380515021a96021303210a3b895b7b375a064b2738273a073875321535481327021303210) = box23069_5_gram0_run0 :=
  box23069_5_gram0_run0_eq

private def box23069_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_5_gram0_run0 0 0 8 9 (114378294691270) false).map Grid.toRows)
private def box23069_5_gram0_left : Option (Grid 12) := box23069_5_gram0_leftRows.map Grid.ofRows
private theorem box23069_5_gram0_left_eq : splitChild? row23069Orientation.signs box23069_5_gram0_run0 0 0 8 9 (114378294691270) false = box23069_5_gram0_left := by decide +kernel

private def box23069_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_5_gram0_run0 0 0 8 9 (114378294691270) true).map Grid.toRows)
private def box23069_5_gram0_right : Option (Grid 12) := box23069_5_gram0_rightRows.map Grid.ofRows
private theorem box23069_5_gram0_right_eq : splitChild? row23069Orientation.signs box23069_5_gram0_run0 0 0 8 9 (114378294691270) true = box23069_5_gram0_right := by decide +kernel

private def box23069_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_5_gram0_left.bind (run row23069Orientation.signs 22 0x21303210a2732153321065402130321021537032213032102153213032102153213032109183215321303210))).map Grid.toRows)
private def box23069_5_gram1_run0 : Option (Grid 12) := box23069_5_gram1_run0Rows.map Grid.ofRows
private theorem box23069_5_gram1_run0_eq : (box23069_5_gram0_left.bind (run row23069Orientation.signs 22 0x21303210a2732153321065402130321021537032213032102153213032102153213032109183215321303210)) = box23069_5_gram1_run0 := by decide +kernel

private theorem box23069_5_gram1_run : box23069_5_gram0_left.bind (run row23069Orientation.signs 22 0x21303210a2732153321065402130321021537032213032102153213032102153213032109183215321303210) = box23069_5_gram1_run0 :=
  box23069_5_gram1_run0_eq

private def box23069_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_5_gram1_run0 0 0 9 10 (97801231737622) false).map Grid.toRows)
private def box23069_5_gram1_left : Option (Grid 12) := box23069_5_gram1_leftRows.map Grid.ofRows
private theorem box23069_5_gram1_left_eq : splitChild? row23069Orientation.signs box23069_5_gram1_run0 0 0 9 10 (97801231737622) false = box23069_5_gram1_left := by decide +kernel

private def box23069_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_5_gram1_run0 0 0 9 10 (97801231737622) true).map Grid.toRows)
private def box23069_5_gram1_right : Option (Grid 12) := box23069_5_gram1_rightRows.map Grid.ofRows
private theorem box23069_5_gram1_right_eq : splitChild? row23069Orientation.signs box23069_5_gram1_run0 0 0 9 10 (97801231737622) true = box23069_5_gram1_right := by decide +kernel

private def box23069_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_5_gram1_left.bind (run row23069Orientation.signs 4 0x71327120709474a9))).map Grid.toRows)
private def box23069_5_gram2_run0 : Option (Grid 12) := box23069_5_gram2_run0Rows.map Grid.ofRows
private theorem box23069_5_gram2_run0_eq : (box23069_5_gram1_left.bind (run row23069Orientation.signs 4 0x71327120709474a9)) = box23069_5_gram2_run0 := by decide +kernel

private theorem box23069_5_gram2_run : box23069_5_gram1_left.bind (run row23069Orientation.signs 4 0x71327120709474a9) = box23069_5_gram2_run0 :=
  box23069_5_gram2_run0_eq

private def box23069_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_5_gram2_run0 0 0 8 9 (70976595321683) false).map Grid.toRows)
private def box23069_5_gram2_left : Option (Grid 12) := box23069_5_gram2_leftRows.map Grid.ofRows
private theorem box23069_5_gram2_left_eq : splitChild? row23069Orientation.signs box23069_5_gram2_run0 0 0 8 9 (70976595321683) false = box23069_5_gram2_left := by decide +kernel

private def box23069_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_5_gram2_run0 0 0 8 9 (70976595321683) true).map Grid.toRows)
private def box23069_5_gram2_right : Option (Grid 12) := box23069_5_gram2_rightRows.map Grid.ofRows
private theorem box23069_5_gram2_right_eq : splitChild? row23069Orientation.signs box23069_5_gram2_run0 0 0 8 9 (70976595321683) true = box23069_5_gram2_right := by decide +kernel

private def box23069_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_5_gram2_left.bind (run row23069Orientation.signs 12 0x827187518251873182317321823081947194809491849183))).map Grid.toRows)
private def box23069_5_gram3_run0 : Option (Grid 12) := box23069_5_gram3_run0Rows.map Grid.ofRows
private theorem box23069_5_gram3_run0_eq : (box23069_5_gram2_left.bind (run row23069Orientation.signs 12 0x827187518251873182317321823081947194809491849183)) = box23069_5_gram3_run0 := by decide +kernel

private theorem box23069_5_gram3_run : box23069_5_gram2_left.bind (run row23069Orientation.signs 12 0x827187518251873182317321823081947194809491849183) = box23069_5_gram3_run0 :=
  box23069_5_gram3_run0_eq

def box23069_5_gram3 : Tree 12 := .close 12 0x827187518251873182317321823081947194809491849183
private theorem box23069_5_gram3_checked : box23069_5_gram3.checkToFrom row23069Orientation.signs (fun _ => false) box23069_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box23069_5_gram3_run (by decide +kernel)

private theorem box23069_5_gram4_run : box23069_5_gram2_right.bind (run row23069Orientation.signs 0 0x0) = box23069_5_gram2_right :=
  run_from_zero row23069Orientation.signs 0 box23069_5_gram2_right

private def box23069_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_5_gram2_right 0 0 9 10 (60559319299768) false).map Grid.toRows)
private def box23069_5_gram4_left : Option (Grid 12) := box23069_5_gram4_leftRows.map Grid.ofRows
private theorem box23069_5_gram4_left_eq : splitChild? row23069Orientation.signs box23069_5_gram2_right 0 0 9 10 (60559319299768) false = box23069_5_gram4_left := by decide +kernel

private def box23069_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_5_gram2_right 0 0 9 10 (60559319299768) true).map Grid.toRows)
private def box23069_5_gram4_right : Option (Grid 12) := box23069_5_gram4_rightRows.map Grid.ofRows
private theorem box23069_5_gram4_right_eq : splitChild? row23069Orientation.signs box23069_5_gram2_right 0 0 9 10 (60559319299768) true = box23069_5_gram4_right := by decide +kernel

private def box23069_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_5_gram4_left.bind (run row23069Orientation.signs 1 0xa794))).map Grid.toRows)
private def box23069_5_gram5_run0 : Option (Grid 12) := box23069_5_gram5_run0Rows.map Grid.ofRows
private theorem box23069_5_gram5_run0_eq : (box23069_5_gram4_left.bind (run row23069Orientation.signs 1 0xa794)) = box23069_5_gram5_run0 := by decide +kernel

private theorem box23069_5_gram5_run : box23069_5_gram4_left.bind (run row23069Orientation.signs 1 0xa794) = box23069_5_gram5_run0 :=
  box23069_5_gram5_run0_eq

def box23069_5_gram5 : Tree 12 := .close 1 0xa794
private theorem box23069_5_gram5_checked : box23069_5_gram5.checkToFrom row23069Orientation.signs (fun _ => false) box23069_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box23069_5_gram5_run (by decide +kernel)

private def box23069_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_5_gram4_right.bind (run row23069Orientation.signs 3 0x7194b0a8a094))).map Grid.toRows)
private def box23069_5_gram6_run0 : Option (Grid 12) := box23069_5_gram6_run0Rows.map Grid.ofRows
private theorem box23069_5_gram6_run0_eq : (box23069_5_gram4_right.bind (run row23069Orientation.signs 3 0x7194b0a8a094)) = box23069_5_gram6_run0 := by decide +kernel

private theorem box23069_5_gram6_run : box23069_5_gram4_right.bind (run row23069Orientation.signs 3 0x7194b0a8a094) = box23069_5_gram6_run0 :=
  box23069_5_gram6_run0_eq

private def box23069_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_5_gram6_run0 0 0 8 9 (92677445006476) false).map Grid.toRows)
private def box23069_5_gram6_left : Option (Grid 12) := box23069_5_gram6_leftRows.map Grid.ofRows
private theorem box23069_5_gram6_left_eq : splitChild? row23069Orientation.signs box23069_5_gram6_run0 0 0 8 9 (92677445006476) false = box23069_5_gram6_left := by decide +kernel

private def box23069_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_5_gram6_run0 0 0 8 9 (92677445006476) true).map Grid.toRows)
private def box23069_5_gram6_right : Option (Grid 12) := box23069_5_gram6_rightRows.map Grid.ofRows
private theorem box23069_5_gram6_right_eq : splitChild? row23069Orientation.signs box23069_5_gram6_run0 0 0 8 9 (92677445006476) true = box23069_5_gram6_right := by decide +kernel

private def box23069_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_5_gram6_left.bind (run row23069Orientation.signs 7 0x7321213032102173719491849183))).map Grid.toRows)
private def box23069_5_gram7_run0 : Option (Grid 12) := box23069_5_gram7_run0Rows.map Grid.ofRows
private theorem box23069_5_gram7_run0_eq : (box23069_5_gram6_left.bind (run row23069Orientation.signs 7 0x7321213032102173719491849183)) = box23069_5_gram7_run0 := by decide +kernel

private theorem box23069_5_gram7_run : box23069_5_gram6_left.bind (run row23069Orientation.signs 7 0x7321213032102173719491849183) = box23069_5_gram7_run0 :=
  box23069_5_gram7_run0_eq

def box23069_5_gram7 : Tree 12 := .close 7 0x7321213032102173719491849183
private theorem box23069_5_gram7_checked : box23069_5_gram7.checkToFrom row23069Orientation.signs (fun _ => false) box23069_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box23069_5_gram7_run (by decide +kernel)

private theorem box23069_5_gram8_run : box23069_5_gram6_right.bind (run row23069Orientation.signs 0 0x0) = box23069_5_gram6_right :=
  run_from_zero row23069Orientation.signs 0 box23069_5_gram6_right

private def box23069_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_5_gram6_right 0 0 9 10 (79180275518695) false).map Grid.toRows)
private def box23069_5_gram8_left : Option (Grid 12) := box23069_5_gram8_leftRows.map Grid.ofRows
private theorem box23069_5_gram8_left_eq : splitChild? row23069Orientation.signs box23069_5_gram6_right 0 0 9 10 (79180275518695) false = box23069_5_gram8_left := by decide +kernel

private def box23069_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_5_gram6_right 0 0 9 10 (79180275518695) true).map Grid.toRows)
private def box23069_5_gram8_right : Option (Grid 12) := box23069_5_gram8_rightRows.map Grid.ofRows
private theorem box23069_5_gram8_right_eq : splitChild? row23069Orientation.signs box23069_5_gram6_right 0 0 9 10 (79180275518695) true = box23069_5_gram8_right := by decide +kernel

private def box23069_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_5_gram8_left.bind (run row23069Orientation.signs 8 0xb098b960b098b960b09874a9b0a9b9a8))).map Grid.toRows)
private def box23069_5_gram9_run0 : Option (Grid 12) := box23069_5_gram9_run0Rows.map Grid.ofRows
private theorem box23069_5_gram9_run0_eq : (box23069_5_gram8_left.bind (run row23069Orientation.signs 8 0xb098b960b098b960b09874a9b0a9b9a8)) = box23069_5_gram9_run0 := by decide +kernel

private theorem box23069_5_gram9_run : box23069_5_gram8_left.bind (run row23069Orientation.signs 8 0xb098b960b098b960b09874a9b0a9b9a8) = box23069_5_gram9_run0 :=
  box23069_5_gram9_run0_eq

private def box23069_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_5_gram9_run0 0 0 8 9 (103527869848873) false).map Grid.toRows)
private def box23069_5_gram9_left : Option (Grid 12) := box23069_5_gram9_leftRows.map Grid.ofRows
private theorem box23069_5_gram9_left_eq : splitChild? row23069Orientation.signs box23069_5_gram9_run0 0 0 8 9 (103527869848873) false = box23069_5_gram9_left := by decide +kernel

private def box23069_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_5_gram9_run0 0 0 8 9 (103527869848873) true).map Grid.toRows)
private def box23069_5_gram9_right : Option (Grid 12) := box23069_5_gram9_rightRows.map Grid.ofRows
private theorem box23069_5_gram9_right_eq : splitChild? row23069Orientation.signs box23069_5_gram9_run0 0 0 8 9 (103527869848873) true = box23069_5_gram9_right := by decide +kernel

private def box23069_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_5_gram9_left.bind (run row23069Orientation.signs 10 0x73212130321071949184217384a9719491849183))).map Grid.toRows)
private def box23069_5_gram10_run0 : Option (Grid 12) := box23069_5_gram10_run0Rows.map Grid.ofRows
private theorem box23069_5_gram10_run0_eq : (box23069_5_gram9_left.bind (run row23069Orientation.signs 10 0x73212130321071949184217384a9719491849183)) = box23069_5_gram10_run0 := by decide +kernel

private theorem box23069_5_gram10_run : box23069_5_gram9_left.bind (run row23069Orientation.signs 10 0x73212130321071949184217384a9719491849183) = box23069_5_gram10_run0 :=
  box23069_5_gram10_run0_eq

def box23069_5_gram10 : Tree 12 := .close 10 0x73212130321071949184217384a9719491849183
private theorem box23069_5_gram10_checked : box23069_5_gram10.checkToFrom row23069Orientation.signs (fun _ => false) box23069_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box23069_5_gram10_run (by decide +kernel)

private def box23069_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_5_gram9_right.bind (run row23069Orientation.signs 13 0x95b895b68593b953b398539895b6b960b9a86598b0989583b960))).map Grid.toRows)
private def box23069_5_gram11_run0 : Option (Grid 12) := box23069_5_gram11_run0Rows.map Grid.ofRows
private theorem box23069_5_gram11_run0_eq : (box23069_5_gram9_right.bind (run row23069Orientation.signs 13 0x95b895b68593b953b398539895b6b960b9a86598b0989583b960)) = box23069_5_gram11_run0 := by decide +kernel

private theorem box23069_5_gram11_run : box23069_5_gram9_right.bind (run row23069Orientation.signs 13 0x95b895b68593b953b398539895b6b960b9a86598b0989583b960) = box23069_5_gram11_run0 :=
  box23069_5_gram11_run0_eq

def box23069_5_gram11 : Tree 12 := .close 13 0x95b895b68593b953b398539895b6b960b9a86598b0989583b960
private theorem box23069_5_gram11_checked : box23069_5_gram11.checkToFrom row23069Orientation.signs (fun _ => false) box23069_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box23069_5_gram11_run (by decide +kernel)

def box23069_5_gram9 : Tree 12 := .split 8 0xb098b960b098b960b09874a9b0a9b9a8 8 9 (103527869848873) box23069_5_gram10 box23069_5_gram11
private theorem box23069_5_gram9_checked : box23069_5_gram9.checkToFrom row23069Orientation.signs (fun _ => false) box23069_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box23069_5_gram9_run box23069_5_gram9_left_eq box23069_5_gram9_right_eq box23069_5_gram10_checked box23069_5_gram11_checked

private def box23069_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_5_gram8_right.bind (run row23069Orientation.signs 32 0x91a7a194718487a191a7a194718487a191a7a194718487a191a7a19491a7a19491a7a19491a7a19491a7a19491a7a19491a7a19491a77184956287a974a9b9a892a792a6a194))).map Grid.toRows)
private def box23069_5_gram12_run0 : Option (Grid 12) := box23069_5_gram12_run0Rows.map Grid.ofRows
private theorem box23069_5_gram12_run0_eq : (box23069_5_gram8_right.bind (run row23069Orientation.signs 32 0x91a7a194718487a191a7a194718487a191a7a194718487a191a7a19491a7a19491a7a19491a7a19491a7a19491a7a19491a7a19491a77184956287a974a9b9a892a792a6a194)) = box23069_5_gram12_run0 := by decide +kernel

private def box23069_5_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_5_gram12_run0.bind (run row23069Orientation.signs 3 0x91a7a1947184))).map Grid.toRows)
private def box23069_5_gram12_run32 : Option (Grid 12) := box23069_5_gram12_run32Rows.map Grid.ofRows
private theorem box23069_5_gram12_run32_eq : (box23069_5_gram12_run0.bind (run row23069Orientation.signs 3 0x91a7a1947184)) = box23069_5_gram12_run32 := by decide +kernel

private theorem box23069_5_gram12_run : box23069_5_gram8_right.bind (run row23069Orientation.signs 35 0x91a7a194718487a191a7a194718487a191a7a194718487a191a7a19491a7a19491a7a19491a7a19491a7a19491a7a19491a7a19491a77184956287a974a9b9a892a792a6a194) = box23069_5_gram12_run32 :=
  run_from_eq row23069Orientation.signs 32 3 0x91a7a194718487a191a7a194718487a191a7a194718487a191a7a19491a7a19491a7a19491a7a19491a7a19491a7a19491a7a19491a77184956287a974a9b9a892a792a6a194 box23069_5_gram12_run0_eq (box23069_5_gram12_run32_eq)

private def box23069_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_5_gram12_run32 0 0 8 9 (103527869848873) false).map Grid.toRows)
private def box23069_5_gram12_left : Option (Grid 12) := box23069_5_gram12_leftRows.map Grid.ofRows
private theorem box23069_5_gram12_left_eq : splitChild? row23069Orientation.signs box23069_5_gram12_run32 0 0 8 9 (103527869848873) false = box23069_5_gram12_left := by decide +kernel

private def box23069_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_5_gram12_run32 0 0 8 9 (103527869848873) true).map Grid.toRows)
private def box23069_5_gram12_right : Option (Grid 12) := box23069_5_gram12_rightRows.map Grid.ofRows
private theorem box23069_5_gram12_right_eq : splitChild? row23069Orientation.signs box23069_5_gram12_run32 0 0 8 9 (103527869848873) true = box23069_5_gram12_right := by decide +kernel

private def box23069_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_5_gram12_left.bind (run row23069Orientation.signs 19 0x4321213043a9a3b84297b3754375928382537532327121303210b39821734385719491849183))).map Grid.toRows)
private def box23069_5_gram13_run0 : Option (Grid 12) := box23069_5_gram13_run0Rows.map Grid.ofRows
private theorem box23069_5_gram13_run0_eq : (box23069_5_gram12_left.bind (run row23069Orientation.signs 19 0x4321213043a9a3b84297b3754375928382537532327121303210b39821734385719491849183)) = box23069_5_gram13_run0 := by decide +kernel

private theorem box23069_5_gram13_run : box23069_5_gram12_left.bind (run row23069Orientation.signs 19 0x4321213043a9a3b84297b3754375928382537532327121303210b39821734385719491849183) = box23069_5_gram13_run0 :=
  box23069_5_gram13_run0_eq

def box23069_5_gram13 : Tree 12 := .close 19 0x4321213043a9a3b84297b3754375928382537532327121303210b39821734385719491849183
private theorem box23069_5_gram13_checked : box23069_5_gram13.checkToFrom row23069Orientation.signs (fun _ => false) box23069_5_gram12_left = true :=
  Tree.checkToFrom_close_eq box23069_5_gram13_run (by decide +kernel)

private def box23069_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_5_gram12_right.bind (run row23069Orientation.signs 32 0x84528432548142818241423143212130321085ba42a7a597a29782964385a5b3a2b3869392832173b2538253956263522130321082b9b39892b68296a3857194a5b386932173b2536352a3b8b9a8a5986598b39891a7a597a194719491849583))).map Grid.toRows)
private def box23069_5_gram14_run0 : Option (Grid 12) := box23069_5_gram14_run0Rows.map Grid.ofRows
private theorem box23069_5_gram14_run0_eq : (box23069_5_gram12_right.bind (run row23069Orientation.signs 32 0x84528432548142818241423143212130321085ba42a7a597a29782964385a5b3a2b3869392832173b2538253956263522130321082b9b39892b68296a3857194a5b386932173b2536352a3b8b9a8a5986598b39891a7a597a194719491849583)) = box23069_5_gram14_run0 := by decide +kernel

private def box23069_5_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_5_gram14_run0.bind (run row23069Orientation.signs 16 0x84528432548142818241423143212130321085ba42a7a597a29782964385a5b3))).map Grid.toRows)
private def box23069_5_gram14_run32 : Option (Grid 12) := box23069_5_gram14_run32Rows.map Grid.ofRows
private theorem box23069_5_gram14_run32_eq : (box23069_5_gram14_run0.bind (run row23069Orientation.signs 16 0x84528432548142818241423143212130321085ba42a7a597a29782964385a5b3)) = box23069_5_gram14_run32 := by decide +kernel

private theorem box23069_5_gram14_run : box23069_5_gram12_right.bind (run row23069Orientation.signs 48 0x84528432548142818241423143212130321085ba42a7a597a29782964385a5b3a2b3869392832173b2538253956263522130321082b9b39892b68296a3857194a5b386932173b2536352a3b8b9a8a5986598b39891a7a597a194719491849583) = box23069_5_gram14_run32 :=
  run_from_eq row23069Orientation.signs 32 16 0x84528432548142818241423143212130321085ba42a7a597a29782964385a5b3a2b3869392832173b2538253956263522130321082b9b39892b68296a3857194a5b386932173b2536352a3b8b9a8a5986598b39891a7a597a194719491849583 box23069_5_gram14_run0_eq (box23069_5_gram14_run32_eq)

def box23069_5_gram14 : Tree 12 := .close 48 0x84528432548142818241423143212130321085ba42a7a597a29782964385a5b3a2b3869392832173b2538253956263522130321082b9b39892b68296a3857194a5b386932173b2536352a3b8b9a8a5986598b39891a7a597a194719491849583
private theorem box23069_5_gram14_checked : box23069_5_gram14.checkToFrom row23069Orientation.signs (fun _ => false) box23069_5_gram12_right = true :=
  Tree.checkToFrom_close_eq box23069_5_gram14_run (by decide +kernel)

def box23069_5_gram12 : Tree 12 := .split 35 0x91a7a194718487a191a7a194718487a191a7a194718487a191a7a19491a7a19491a7a19491a7a19491a7a19491a7a19491a7a19491a77184956287a974a9b9a892a792a6a194 8 9 (103527869848873) box23069_5_gram13 box23069_5_gram14
private theorem box23069_5_gram12_checked : box23069_5_gram12.checkToFrom row23069Orientation.signs (fun _ => false) box23069_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box23069_5_gram12_run box23069_5_gram12_left_eq box23069_5_gram12_right_eq box23069_5_gram13_checked box23069_5_gram14_checked

def box23069_5_gram8 : Tree 12 := .split 0 0x0 9 10 (79180275518695) box23069_5_gram9 box23069_5_gram12
private theorem box23069_5_gram8_checked : box23069_5_gram8.checkToFrom row23069Orientation.signs (fun _ => false) box23069_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box23069_5_gram8_run box23069_5_gram8_left_eq box23069_5_gram8_right_eq box23069_5_gram9_checked box23069_5_gram12_checked

def box23069_5_gram6 : Tree 12 := .split 3 0x7194b0a8a094 8 9 (92677445006476) box23069_5_gram7 box23069_5_gram8
private theorem box23069_5_gram6_checked : box23069_5_gram6.checkToFrom row23069Orientation.signs (fun _ => false) box23069_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box23069_5_gram6_run box23069_5_gram6_left_eq box23069_5_gram6_right_eq box23069_5_gram7_checked box23069_5_gram8_checked

def box23069_5_gram4 : Tree 12 := .split 0 0x0 9 10 (60559319299768) box23069_5_gram5 box23069_5_gram6
private theorem box23069_5_gram4_checked : box23069_5_gram4.checkToFrom row23069Orientation.signs (fun _ => false) box23069_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box23069_5_gram4_run box23069_5_gram4_left_eq box23069_5_gram4_right_eq box23069_5_gram5_checked box23069_5_gram6_checked

def box23069_5_gram2 : Tree 12 := .split 4 0x71327120709474a9 8 9 (70976595321683) box23069_5_gram3 box23069_5_gram4
private theorem box23069_5_gram2_checked : box23069_5_gram2.checkToFrom row23069Orientation.signs (fun _ => false) box23069_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box23069_5_gram2_run box23069_5_gram2_left_eq box23069_5_gram2_right_eq box23069_5_gram3_checked box23069_5_gram4_checked

private def box23069_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_5_gram1_right.bind (run row23069Orientation.signs 17 0x95a795a4a9b3a5b3a3b8b3a8a59795a49562a532a541a32092a7a29792a6a194a094))).map Grid.toRows)
private def box23069_5_gram15_run0 : Option (Grid 12) := box23069_5_gram15_run0Rows.map Grid.ofRows
private theorem box23069_5_gram15_run0_eq : (box23069_5_gram1_right.bind (run row23069Orientation.signs 17 0x95a795a4a9b3a5b3a3b8b3a8a59795a49562a532a541a32092a7a29792a6a194a094)) = box23069_5_gram15_run0 := by decide +kernel

private theorem box23069_5_gram15_run : box23069_5_gram1_right.bind (run row23069Orientation.signs 17 0x95a795a4a9b3a5b3a3b8b3a8a59795a49562a532a541a32092a7a29792a6a194a094) = box23069_5_gram15_run0 :=
  box23069_5_gram15_run0_eq

def box23069_5_gram15 : Tree 12 := .close 17 0x95a795a4a9b3a5b3a3b8b3a8a59795a49562a532a541a32092a7a29792a6a194a094
private theorem box23069_5_gram15_checked : box23069_5_gram15.checkToFrom row23069Orientation.signs (fun _ => false) box23069_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box23069_5_gram15_run (by decide +kernel)

def box23069_5_gram1 : Tree 12 := .split 22 0x21303210a2732153321065402130321021537032213032102153213032102153213032109183215321303210 9 10 (97801231737622) box23069_5_gram2 box23069_5_gram15
private theorem box23069_5_gram1_checked : box23069_5_gram1.checkToFrom row23069Orientation.signs (fun _ => false) box23069_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box23069_5_gram1_run box23069_5_gram1_left_eq box23069_5_gram1_right_eq box23069_5_gram2_checked box23069_5_gram15_checked

private def box23069_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_5_gram0_right.bind (run row23069Orientation.signs 19 0x2130321021537132654021303210a27321532130321021303210718587949184215371203210))).map Grid.toRows)
private def box23069_5_gram16_run0 : Option (Grid 12) := box23069_5_gram16_run0Rows.map Grid.ofRows
private theorem box23069_5_gram16_run0_eq : (box23069_5_gram0_right.bind (run row23069Orientation.signs 19 0x2130321021537132654021303210a27321532130321021303210718587949184215371203210)) = box23069_5_gram16_run0 := by decide +kernel

private theorem box23069_5_gram16_run : box23069_5_gram0_right.bind (run row23069Orientation.signs 19 0x2130321021537132654021303210a27321532130321021303210718587949184215371203210) = box23069_5_gram16_run0 :=
  box23069_5_gram16_run0_eq

private def box23069_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_5_gram16_run0 0 0 9 10 (75735599534637) false).map Grid.toRows)
private def box23069_5_gram16_left : Option (Grid 12) := box23069_5_gram16_leftRows.map Grid.ofRows
private theorem box23069_5_gram16_left_eq : splitChild? row23069Orientation.signs box23069_5_gram16_run0 0 0 9 10 (75735599534637) false = box23069_5_gram16_left := by decide +kernel

private def box23069_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_5_gram16_run0 0 0 9 10 (75735599534637) true).map Grid.toRows)
private def box23069_5_gram16_right : Option (Grid 12) := box23069_5_gram16_rightRows.map Grid.ofRows
private theorem box23069_5_gram16_right_eq : splitChild? row23069Orientation.signs box23069_5_gram16_run0 0 0 9 10 (75735599534637) true = box23069_5_gram16_right := by decide +kernel

private def box23069_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_5_gram16_left.bind (run row23069Orientation.signs 11 0x74a9a97474a9a97474a9a97474a9a97474a9a97474a9))).map Grid.toRows)
private def box23069_5_gram17_run0 : Option (Grid 12) := box23069_5_gram17_run0Rows.map Grid.ofRows
private theorem box23069_5_gram17_run0_eq : (box23069_5_gram16_left.bind (run row23069Orientation.signs 11 0x74a9a97474a9a97474a9a97474a9a97474a9a97474a9)) = box23069_5_gram17_run0 := by decide +kernel

private theorem box23069_5_gram17_run : box23069_5_gram16_left.bind (run row23069Orientation.signs 11 0x74a9a97474a9a97474a9a97474a9a97474a9a97474a9) = box23069_5_gram17_run0 :=
  box23069_5_gram17_run0_eq

private def box23069_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_5_gram17_run0 0 0 8 9 (157779994060857) false).map Grid.toRows)
private def box23069_5_gram17_left : Option (Grid 12) := box23069_5_gram17_leftRows.map Grid.ofRows
private theorem box23069_5_gram17_left_eq : splitChild? row23069Orientation.signs box23069_5_gram17_run0 0 0 8 9 (157779994060857) false = box23069_5_gram17_left := by decide +kernel

private def box23069_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_5_gram17_run0 0 0 8 9 (157779994060857) true).map Grid.toRows)
private def box23069_5_gram17_right : Option (Grid 12) := box23069_5_gram17_rightRows.map Grid.ofRows
private theorem box23069_5_gram17_right_eq : splitChild? row23069Orientation.signs box23069_5_gram17_run0 0 0 8 9 (157779994060857) true = box23069_5_gram17_right := by decide +kernel

private def box23069_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_5_gram17_left.bind (run row23069Orientation.signs 32 0x217350212130321021732130321021732130321021732130321021732130321021732130321021732130321021732130321021732130321021737194915376a49583))).map Grid.toRows)
private def box23069_5_gram18_run0 : Option (Grid 12) := box23069_5_gram18_run0Rows.map Grid.ofRows
private theorem box23069_5_gram18_run0_eq : (box23069_5_gram17_left.bind (run row23069Orientation.signs 32 0x217350212130321021732130321021732130321021732130321021732130321021732130321021732130321021732130321021732130321021737194915376a49583)) = box23069_5_gram18_run0 := by decide +kernel

private def box23069_5_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_5_gram18_run0.bind (run row23069Orientation.signs 1 0x2173))).map Grid.toRows)
private def box23069_5_gram18_run32 : Option (Grid 12) := box23069_5_gram18_run32Rows.map Grid.ofRows
private theorem box23069_5_gram18_run32_eq : (box23069_5_gram18_run0.bind (run row23069Orientation.signs 1 0x2173)) = box23069_5_gram18_run32 := by decide +kernel

private theorem box23069_5_gram18_run : box23069_5_gram17_left.bind (run row23069Orientation.signs 33 0x217350212130321021732130321021732130321021732130321021732130321021732130321021732130321021732130321021732130321021737194915376a49583) = box23069_5_gram18_run32 :=
  run_from_eq row23069Orientation.signs 32 1 0x217350212130321021732130321021732130321021732130321021732130321021732130321021732130321021732130321021732130321021737194915376a49583 box23069_5_gram18_run0_eq (box23069_5_gram18_run32_eq)

private def box23069_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_5_gram18_run32 0 0 8 9 (136079144376063) false).map Grid.toRows)
private def box23069_5_gram18_left : Option (Grid 12) := box23069_5_gram18_leftRows.map Grid.ofRows
private theorem box23069_5_gram18_left_eq : splitChild? row23069Orientation.signs box23069_5_gram18_run32 0 0 8 9 (136079144376063) false = box23069_5_gram18_left := by decide +kernel

private def box23069_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_5_gram18_run32 0 0 8 9 (136079144376063) true).map Grid.toRows)
private def box23069_5_gram18_right : Option (Grid 12) := box23069_5_gram18_rightRows.map Grid.ofRows
private theorem box23069_5_gram18_right_eq : splitChild? row23069Orientation.signs box23069_5_gram18_run32 0 0 8 9 (136079144376063) true = box23069_5_gram18_right := by decide +kernel

private def box23069_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_5_gram18_left.bind (run row23069Orientation.signs 8 0x21732130321021733210217395103210))).map Grid.toRows)
private def box23069_5_gram19_run0 : Option (Grid 12) := box23069_5_gram19_run0Rows.map Grid.ofRows
private theorem box23069_5_gram19_run0_eq : (box23069_5_gram18_left.bind (run row23069Orientation.signs 8 0x21732130321021733210217395103210)) = box23069_5_gram19_run0 := by decide +kernel

private theorem box23069_5_gram19_run : box23069_5_gram18_left.bind (run row23069Orientation.signs 8 0x21732130321021733210217395103210) = box23069_5_gram19_run0 :=
  box23069_5_gram19_run0_eq

private def box23069_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_5_gram19_run0 0 0 9 10 (60010039621071) false).map Grid.toRows)
private def box23069_5_gram19_left : Option (Grid 12) := box23069_5_gram19_leftRows.map Grid.ofRows
private theorem box23069_5_gram19_left_eq : splitChild? row23069Orientation.signs box23069_5_gram19_run0 0 0 9 10 (60010039621071) false = box23069_5_gram19_left := by decide +kernel

private def box23069_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_5_gram19_run0 0 0 9 10 (60010039621071) true).map Grid.toRows)
private def box23069_5_gram19_right : Option (Grid 12) := box23069_5_gram19_rightRows.map Grid.ofRows
private theorem box23069_5_gram19_right_eq : splitChild? row23069Orientation.signs box23069_5_gram19_run0 0 0 9 10 (60010039621071) true = box23069_5_gram19_right := by decide +kernel

private def box23069_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_5_gram19_left.bind (run row23069Orientation.signs 1 0xa794))).map Grid.toRows)
private def box23069_5_gram20_run0 : Option (Grid 12) := box23069_5_gram20_run0Rows.map Grid.ofRows
private theorem box23069_5_gram20_run0_eq : (box23069_5_gram19_left.bind (run row23069Orientation.signs 1 0xa794)) = box23069_5_gram20_run0 := by decide +kernel

private theorem box23069_5_gram20_run : box23069_5_gram19_left.bind (run row23069Orientation.signs 1 0xa794) = box23069_5_gram20_run0 :=
  box23069_5_gram20_run0_eq

def box23069_5_gram20 : Tree 12 := .close 1 0xa794
private theorem box23069_5_gram20_checked : box23069_5_gram20.checkToFrom row23069Orientation.signs (fun _ => false) box23069_5_gram19_left = true :=
  Tree.checkToFrom_close_eq box23069_5_gram20_run (by decide +kernel)

private def box23069_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_5_gram19_right.bind (run row23069Orientation.signs 32 0x704270323241423140312130321043a9a3b8b39843a742878296b9839283217382533210a3b8b3988296b3759275709471848693827321738753756263522130321087a976a9b9a8659886932173635221303210))).map Grid.toRows)
private def box23069_5_gram21_run0 : Option (Grid 12) := box23069_5_gram21_run0Rows.map Grid.ofRows
private theorem box23069_5_gram21_run0_eq : (box23069_5_gram19_right.bind (run row23069Orientation.signs 32 0x704270323241423140312130321043a9a3b8b39843a742878296b9839283217382533210a3b8b3988296b3759275709471848693827321738753756263522130321087a976a9b9a8659886932173635221303210)) = box23069_5_gram21_run0 := by decide +kernel

private def box23069_5_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_5_gram21_run0.bind (run row23069Orientation.signs 10 0x704270323241423140312130321043a9a3b8b398))).map Grid.toRows)
private def box23069_5_gram21_run32 : Option (Grid 12) := box23069_5_gram21_run32Rows.map Grid.ofRows
private theorem box23069_5_gram21_run32_eq : (box23069_5_gram21_run0.bind (run row23069Orientation.signs 10 0x704270323241423140312130321043a9a3b8b398)) = box23069_5_gram21_run32 := by decide +kernel

private theorem box23069_5_gram21_run : box23069_5_gram19_right.bind (run row23069Orientation.signs 42 0x704270323241423140312130321043a9a3b8b39843a742878296b9839283217382533210a3b8b3988296b3759275709471848693827321738753756263522130321087a976a9b9a8659886932173635221303210) = box23069_5_gram21_run32 :=
  run_from_eq row23069Orientation.signs 32 10 0x704270323241423140312130321043a9a3b8b39843a742878296b9839283217382533210a3b8b3988296b3759275709471848693827321738753756263522130321087a976a9b9a8659886932173635221303210 box23069_5_gram21_run0_eq (box23069_5_gram21_run32_eq)

def box23069_5_gram21 : Tree 12 := .close 42 0x704270323241423140312130321043a9a3b8b39843a742878296b9839283217382533210a3b8b3988296b3759275709471848693827321738753756263522130321087a976a9b9a8659886932173635221303210
private theorem box23069_5_gram21_checked : box23069_5_gram21.checkToFrom row23069Orientation.signs (fun _ => false) box23069_5_gram19_right = true :=
  Tree.checkToFrom_close_eq box23069_5_gram21_run (by decide +kernel)

def box23069_5_gram19 : Tree 12 := .split 8 0x21732130321021733210217395103210 9 10 (60010039621071) box23069_5_gram20 box23069_5_gram21
private theorem box23069_5_gram19_checked : box23069_5_gram19.checkToFrom row23069Orientation.signs (fun _ => false) box23069_5_gram18_left = true :=
  Tree.checkToFrom_split_eq box23069_5_gram19_run box23069_5_gram19_left_eq box23069_5_gram19_right_eq box23069_5_gram20_checked box23069_5_gram21_checked

private def box23069_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_5_gram18_right.bind (run row23069Orientation.signs 15 0xa596a5b365a9a3b8a598b398a59795b6b9868693b9839583635265403210))).map Grid.toRows)
private def box23069_5_gram22_run0 : Option (Grid 12) := box23069_5_gram22_run0Rows.map Grid.ofRows
private theorem box23069_5_gram22_run0_eq : (box23069_5_gram18_right.bind (run row23069Orientation.signs 15 0xa596a5b365a9a3b8a598b398a59795b6b9868693b9839583635265403210)) = box23069_5_gram22_run0 := by decide +kernel

private theorem box23069_5_gram22_run : box23069_5_gram18_right.bind (run row23069Orientation.signs 15 0xa596a5b365a9a3b8a598b398a59795b6b9868693b9839583635265403210) = box23069_5_gram22_run0 :=
  box23069_5_gram22_run0_eq

def box23069_5_gram22 : Tree 12 := .close 15 0xa596a5b365a9a3b8a598b398a59795b6b9868693b9839583635265403210
private theorem box23069_5_gram22_checked : box23069_5_gram22.checkToFrom row23069Orientation.signs (fun _ => false) box23069_5_gram18_right = true :=
  Tree.checkToFrom_close_eq box23069_5_gram22_run (by decide +kernel)

def box23069_5_gram18 : Tree 12 := .split 33 0x217350212130321021732130321021732130321021732130321021732130321021732130321021732130321021732130321021732130321021737194915376a49583 8 9 (136079144376063) box23069_5_gram19 box23069_5_gram22
private theorem box23069_5_gram18_checked : box23069_5_gram18.checkToFrom row23069Orientation.signs (fun _ => false) box23069_5_gram17_left = true :=
  Tree.checkToFrom_split_eq box23069_5_gram18_run box23069_5_gram18_left_eq box23069_5_gram18_right_eq box23069_5_gram19_checked box23069_5_gram22_checked

private def box23069_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_5_gram17_right.bind (run row23069Orientation.signs 2 0x84978794))).map Grid.toRows)
private def box23069_5_gram23_run0 : Option (Grid 12) := box23069_5_gram23_run0Rows.map Grid.ofRows
private theorem box23069_5_gram23_run0_eq : (box23069_5_gram17_right.bind (run row23069Orientation.signs 2 0x84978794)) = box23069_5_gram23_run0 := by decide +kernel

private theorem box23069_5_gram23_run : box23069_5_gram17_right.bind (run row23069Orientation.signs 2 0x84978794) = box23069_5_gram23_run0 :=
  box23069_5_gram23_run0_eq

def box23069_5_gram23 : Tree 12 := .close 2 0x84978794
private theorem box23069_5_gram23_checked : box23069_5_gram23.checkToFrom row23069Orientation.signs (fun _ => false) box23069_5_gram17_right = true :=
  Tree.checkToFrom_close_eq box23069_5_gram23_run (by decide +kernel)

def box23069_5_gram17 : Tree 12 := .split 11 0x74a9a97474a9a97474a9a97474a9a97474a9a97474a9 8 9 (157779994060857) box23069_5_gram18 box23069_5_gram23
private theorem box23069_5_gram17_checked : box23069_5_gram17.checkToFrom row23069Orientation.signs (fun _ => false) box23069_5_gram16_left = true :=
  Tree.checkToFrom_split_eq box23069_5_gram17_run box23069_5_gram17_left_eq box23069_5_gram17_right_eq box23069_5_gram18_checked box23069_5_gram23_checked

private def box23069_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_5_gram16_right.bind (run row23069Orientation.signs 8 0x98bab9a8a59795839562a9b892a698a4))).map Grid.toRows)
private def box23069_5_gram24_run0 : Option (Grid 12) := box23069_5_gram24_run0Rows.map Grid.ofRows
private theorem box23069_5_gram24_run0_eq : (box23069_5_gram16_right.bind (run row23069Orientation.signs 8 0x98bab9a8a59795839562a9b892a698a4)) = box23069_5_gram24_run0 := by decide +kernel

private theorem box23069_5_gram24_run : box23069_5_gram16_right.bind (run row23069Orientation.signs 8 0x98bab9a8a59795839562a9b892a698a4) = box23069_5_gram24_run0 :=
  box23069_5_gram24_run0_eq

private def box23069_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_5_gram24_run0 0 0 8 9 (154545911283666) false).map Grid.toRows)
private def box23069_5_gram24_left : Option (Grid 12) := box23069_5_gram24_leftRows.map Grid.ofRows
private theorem box23069_5_gram24_left_eq : splitChild? row23069Orientation.signs box23069_5_gram24_run0 0 0 8 9 (154545911283666) false = box23069_5_gram24_left := by decide +kernel

private def box23069_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_5_gram24_run0 0 0 8 9 (154545911283666) true).map Grid.toRows)
private def box23069_5_gram24_right : Option (Grid 12) := box23069_5_gram24_rightRows.map Grid.ofRows
private theorem box23069_5_gram24_right_eq : splitChild? row23069Orientation.signs box23069_5_gram24_run0 0 0 8 9 (154545911283666) true = box23069_5_gram24_right := by decide +kernel

private def box23069_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_5_gram24_left.bind (run row23069Orientation.signs 18 0x95a8a59795a8a59795a8a59795a8a59795a8a59795a8a59795a8a59795a8a597b9a89583))).map Grid.toRows)
private def box23069_5_gram25_run0 : Option (Grid 12) := box23069_5_gram25_run0Rows.map Grid.ofRows
private theorem box23069_5_gram25_run0_eq : (box23069_5_gram24_left.bind (run row23069Orientation.signs 18 0x95a8a59795a8a59795a8a59795a8a59795a8a59795a8a59795a8a59795a8a597b9a89583)) = box23069_5_gram25_run0 := by decide +kernel

private theorem box23069_5_gram25_run : box23069_5_gram24_left.bind (run row23069Orientation.signs 18 0x95a8a59795a8a59795a8a59795a8a59795a8a59795a8a59795a8a59795a8a597b9a89583) = box23069_5_gram25_run0 :=
  box23069_5_gram25_run0_eq

private def box23069_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_5_gram25_run0 0 0 8 9 (134462102987468) false).map Grid.toRows)
private def box23069_5_gram25_left : Option (Grid 12) := box23069_5_gram25_leftRows.map Grid.ofRows
private theorem box23069_5_gram25_left_eq : splitChild? row23069Orientation.signs box23069_5_gram25_run0 0 0 8 9 (134462102987468) false = box23069_5_gram25_left := by decide +kernel

private def box23069_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_5_gram25_run0 0 0 8 9 (134462102987468) true).map Grid.toRows)
private def box23069_5_gram25_right : Option (Grid 12) := box23069_5_gram25_rightRows.map Grid.ofRows
private theorem box23069_5_gram25_right_eq : splitChild? row23069Orientation.signs box23069_5_gram25_run0 0 0 8 9 (134462102987468) true = box23069_5_gram25_right := by decide +kernel

private def box23069_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_5_gram25_left.bind (run row23069Orientation.signs 20 0x85ba85a9a59795a6a985a5b3958365b285bab398a597a385a5b3b253a3b8b9a895a8a598b398a597))).map Grid.toRows)
private def box23069_5_gram26_run0 : Option (Grid 12) := box23069_5_gram26_run0Rows.map Grid.ofRows
private theorem box23069_5_gram26_run0_eq : (box23069_5_gram25_left.bind (run row23069Orientation.signs 20 0x85ba85a9a59795a6a985a5b3958365b285bab398a597a385a5b3b253a3b8b9a895a8a598b398a597)) = box23069_5_gram26_run0 := by decide +kernel

private theorem box23069_5_gram26_run : box23069_5_gram25_left.bind (run row23069Orientation.signs 20 0x85ba85a9a59795a6a985a5b3958365b285bab398a597a385a5b3b253a3b8b9a895a8a598b398a597) = box23069_5_gram26_run0 :=
  box23069_5_gram26_run0_eq

def box23069_5_gram26 : Tree 12 := .close 20 0x85ba85a9a59795a6a985a5b3958365b285bab398a597a385a5b3b253a3b8b9a895a8a598b398a597
private theorem box23069_5_gram26_checked : box23069_5_gram26.checkToFrom row23069Orientation.signs (fun _ => false) box23069_5_gram25_left = true :=
  Tree.checkToFrom_close_eq box23069_5_gram26_run (by decide +kernel)

private def box23069_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_5_gram25_right.bind (run row23069Orientation.signs 1 0xa098))).map Grid.toRows)
private def box23069_5_gram27_run0 : Option (Grid 12) := box23069_5_gram27_run0Rows.map Grid.ofRows
private theorem box23069_5_gram27_run0_eq : (box23069_5_gram25_right.bind (run row23069Orientation.signs 1 0xa098)) = box23069_5_gram27_run0 := by decide +kernel

private theorem box23069_5_gram27_run : box23069_5_gram25_right.bind (run row23069Orientation.signs 1 0xa098) = box23069_5_gram27_run0 :=
  box23069_5_gram27_run0_eq

def box23069_5_gram27 : Tree 12 := .close 1 0xa098
private theorem box23069_5_gram27_checked : box23069_5_gram27.checkToFrom row23069Orientation.signs (fun _ => false) box23069_5_gram25_right = true :=
  Tree.checkToFrom_close_eq box23069_5_gram27_run (by decide +kernel)

def box23069_5_gram25 : Tree 12 := .split 18 0x95a8a59795a8a59795a8a59795a8a59795a8a59795a8a59795a8a59795a8a597b9a89583 8 9 (134462102987468) box23069_5_gram26 box23069_5_gram27
private theorem box23069_5_gram25_checked : box23069_5_gram25.checkToFrom row23069Orientation.signs (fun _ => false) box23069_5_gram24_left = true :=
  Tree.checkToFrom_split_eq box23069_5_gram25_run box23069_5_gram25_left_eq box23069_5_gram25_right_eq box23069_5_gram26_checked box23069_5_gram27_checked

private def box23069_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_5_gram24_right.bind (run row23069Orientation.signs 5 0xa98585949584a5939583))).map Grid.toRows)
private def box23069_5_gram28_run0 : Option (Grid 12) := box23069_5_gram28_run0Rows.map Grid.ofRows
private theorem box23069_5_gram28_run0_eq : (box23069_5_gram24_right.bind (run row23069Orientation.signs 5 0xa98585949584a5939583)) = box23069_5_gram28_run0 := by decide +kernel

private theorem box23069_5_gram28_run : box23069_5_gram24_right.bind (run row23069Orientation.signs 5 0xa98585949584a5939583) = box23069_5_gram28_run0 :=
  box23069_5_gram28_run0_eq

def box23069_5_gram28 : Tree 12 := .close 5 0xa98585949584a5939583
private theorem box23069_5_gram28_checked : box23069_5_gram28.checkToFrom row23069Orientation.signs (fun _ => false) box23069_5_gram24_right = true :=
  Tree.checkToFrom_close_eq box23069_5_gram28_run (by decide +kernel)

def box23069_5_gram24 : Tree 12 := .split 8 0x98bab9a8a59795839562a9b892a698a4 8 9 (154545911283666) box23069_5_gram25 box23069_5_gram28
private theorem box23069_5_gram24_checked : box23069_5_gram24.checkToFrom row23069Orientation.signs (fun _ => false) box23069_5_gram16_right = true :=
  Tree.checkToFrom_split_eq box23069_5_gram24_run box23069_5_gram24_left_eq box23069_5_gram24_right_eq box23069_5_gram25_checked box23069_5_gram28_checked

def box23069_5_gram16 : Tree 12 := .split 19 0x2130321021537132654021303210a27321532130321021303210718587949184215371203210 9 10 (75735599534637) box23069_5_gram17 box23069_5_gram24
private theorem box23069_5_gram16_checked : box23069_5_gram16.checkToFrom row23069Orientation.signs (fun _ => false) box23069_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box23069_5_gram16_run box23069_5_gram16_left_eq box23069_5_gram16_right_eq box23069_5_gram17_checked box23069_5_gram24_checked

def box23069_5_gram0 : Tree 12 := .split 23 0x21303210a3b8b3a8215380515021a96021303210a3b895b7b375a064b2738273a073875321535481327021303210 8 9 (114378294691270) box23069_5_gram1 box23069_5_gram16
private theorem box23069_5_gram0_checked : box23069_5_gram0.checkToFrom row23069Orientation.signs (fun _ => false) box23069_5_start = true :=
  Tree.checkToFrom_split_eq box23069_5_gram0_run box23069_5_gram0_left_eq box23069_5_gram0_right_eq box23069_5_gram1_checked box23069_5_gram16_checked

def box23069_5 : CoherenceTree 12 := .box box23069_5_gram0

theorem box23069_5_checked : box23069_5.withAngles row23069Pattern row23069Orientation.signs row23069Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23069Pattern) (s := row23069Orientation.signs) (cuts := row23069Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box23069_5_gram0)
    box23069_5_start_eq box23069_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
