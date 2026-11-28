module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box10.Bounds

/-! # Gram checks for row 19941 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_10_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram94_left.bind (run row19941Orientation.signs 2 0xb051b731))).map Grid.toRows)
private def box19941_10_gram95_run0 : Option (Grid 12) := box19941_10_gram95_run0Rows.map Grid.ofRows
private theorem box19941_10_gram95_run0_eq : (box19941_10_gram94_left.bind (run row19941Orientation.signs 2 0xb051b731)) = box19941_10_gram95_run0 := by decide +kernel

private theorem box19941_10_gram95_run : box19941_10_gram94_left.bind (run row19941Orientation.signs 2 0xb051b731) = box19941_10_gram95_run0 :=
  box19941_10_gram95_run0_eq

private def box19941_10_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram95_run0 0 0 4 11 (42338082536305) false).map Grid.toRows)
private def box19941_10_gram95_left : Option (Grid 12) := box19941_10_gram95_leftRows.map Grid.ofRows
private theorem box19941_10_gram95_left_eq : splitChild? row19941Orientation.signs box19941_10_gram95_run0 0 0 4 11 (42338082536305) false = box19941_10_gram95_left := by decide +kernel

private def box19941_10_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram95_run0 0 0 4 11 (42338082536305) true).map Grid.toRows)
private def box19941_10_gram95_right : Option (Grid 12) := box19941_10_gram95_rightRows.map Grid.ofRows
private theorem box19941_10_gram95_right_eq : splitChild? row19941Orientation.signs box19941_10_gram95_run0 0 0 4 11 (42338082536305) true = box19941_10_gram95_right := by decide +kernel

private theorem box19941_10_gram96_run : box19941_10_gram95_left.bind (run row19941Orientation.signs 0 0x0) = box19941_10_gram95_left :=
  run_from_zero row19941Orientation.signs 0 box19941_10_gram95_left

private def box19941_10_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram95_left 0 0 3 11 (-125830220430233) false).map Grid.toRows)
private def box19941_10_gram96_left : Option (Grid 12) := box19941_10_gram96_leftRows.map Grid.ofRows
private theorem box19941_10_gram96_left_eq : splitChild? row19941Orientation.signs box19941_10_gram95_left 0 0 3 11 (-125830220430233) false = box19941_10_gram96_left := by decide +kernel

private def box19941_10_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram95_left 0 0 3 11 (-125830220430233) true).map Grid.toRows)
private def box19941_10_gram96_right : Option (Grid 12) := box19941_10_gram96_rightRows.map Grid.ofRows
private theorem box19941_10_gram96_right_eq : splitChild? row19941Orientation.signs box19941_10_gram95_left 0 0 3 11 (-125830220430233) true = box19941_10_gram96_right := by decide +kernel

private def box19941_10_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram96_left.bind (run row19941Orientation.signs 13 0x65326320605250b184b071838173b073708193b887b381b3b731))).map Grid.toRows)
private def box19941_10_gram97_run0 : Option (Grid 12) := box19941_10_gram97_run0Rows.map Grid.ofRows
private theorem box19941_10_gram97_run0_eq : (box19941_10_gram96_left.bind (run row19941Orientation.signs 13 0x65326320605250b184b071838173b073708193b887b381b3b731)) = box19941_10_gram97_run0 := by decide +kernel

private theorem box19941_10_gram97_run : box19941_10_gram96_left.bind (run row19941Orientation.signs 13 0x65326320605250b184b071838173b073708193b887b381b3b731) = box19941_10_gram97_run0 :=
  box19941_10_gram97_run0_eq

private def box19941_10_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram97_run0 0 0 1 11 (77369874984234) false).map Grid.toRows)
private def box19941_10_gram97_left : Option (Grid 12) := box19941_10_gram97_leftRows.map Grid.ofRows
private theorem box19941_10_gram97_left_eq : splitChild? row19941Orientation.signs box19941_10_gram97_run0 0 0 1 11 (77369874984234) false = box19941_10_gram97_left := by decide +kernel

private def box19941_10_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram97_run0 0 0 1 11 (77369874984234) true).map Grid.toRows)
private def box19941_10_gram97_right : Option (Grid 12) := box19941_10_gram97_rightRows.map Grid.ofRows
private theorem box19941_10_gram97_right_eq : splitChild? row19941Orientation.signs box19941_10_gram97_run0 0 0 1 11 (77369874984234) true = box19941_10_gram97_right := by decide +kernel

private def box19941_10_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram97_left.bind (run row19941Orientation.signs 32 0x80949062923184b093b8b9409062b0519231903160b49184506284b0b6a760b4a671b05164b0b65450626120b6a760b4a67164b06120b6a760b4b6546532a67163206120b6a760b460526532a67164b0b68063206120b6a760b48694a67184b064b06120a1b460b4b073b652605254b150b140b1b671b251b051b731))).map Grid.toRows)
private def box19941_10_gram98_run0 : Option (Grid 12) := box19941_10_gram98_run0Rows.map Grid.ofRows
private theorem box19941_10_gram98_run0_eq : (box19941_10_gram97_left.bind (run row19941Orientation.signs 32 0x80949062923184b093b8b9409062b0519231903160b49184506284b0b6a760b4a671b05164b0b65450626120b6a760b4a67164b06120b6a760b4b6546532a67163206120b6a760b460526532a67164b0b68063206120b6a760b48694a67184b064b06120a1b460b4b073b652605254b150b140b1b671b251b051b731)) = box19941_10_gram98_run0 := by decide +kernel

private def box19941_10_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram98_run0.bind (run row19941Orientation.signs 30 0x80949062923184b093b8b9409062b0519231903160b49184506284b0b6a760b4a671b05164b0b65450626120b6a760b4a67164b06120b6a760b4b654))).map Grid.toRows)
private def box19941_10_gram98_run32 : Option (Grid 12) := box19941_10_gram98_run32Rows.map Grid.ofRows
private theorem box19941_10_gram98_run32_eq : (box19941_10_gram98_run0.bind (run row19941Orientation.signs 30 0x80949062923184b093b8b9409062b0519231903160b49184506284b0b6a760b4a671b05164b0b65450626120b6a760b4a67164b06120b6a760b4b654)) = box19941_10_gram98_run32 := by decide +kernel

private theorem box19941_10_gram98_run : box19941_10_gram97_left.bind (run row19941Orientation.signs 62 0x80949062923184b093b8b9409062b0519231903160b49184506284b0b6a760b4a671b05164b0b65450626120b6a760b4a67164b06120b6a760b4b6546532a67163206120b6a760b460526532a67164b0b68063206120b6a760b48694a67184b064b06120a1b460b4b073b652605254b150b140b1b671b251b051b731) = box19941_10_gram98_run32 :=
  run_from_eq row19941Orientation.signs 32 30 0x80949062923184b093b8b9409062b0519231903160b49184506284b0b6a760b4a671b05164b0b65450626120b6a760b4a67164b06120b6a760b4b6546532a67163206120b6a760b460526532a67164b0b68063206120b6a760b48694a67184b064b06120a1b460b4b073b652605254b150b140b1b671b251b051b731 box19941_10_gram98_run0_eq (box19941_10_gram98_run32_eq)

def box19941_10_gram98 : Tree 12 := .close 62 0x80949062923184b093b8b9409062b0519231903160b49184506284b0b6a760b4a671b05164b0b65450626120b6a760b4a67164b06120b6a760b4b6546532a67163206120b6a760b460526532a67164b0b68063206120b6a760b48694a67184b064b06120a1b460b4b073b652605254b150b140b1b671b251b051b731
private theorem box19941_10_gram98_checked : box19941_10_gram98.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram97_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram98_run (by decide +kernel)

private def box19941_10_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram97_right.bind (run row19941Orientation.signs 25 0x8094906292b184b0b9809076b26591848073605250b140b19781b971b671903184b0918487b381b380b370b3b073b731b031))).map Grid.toRows)
private def box19941_10_gram99_run0 : Option (Grid 12) := box19941_10_gram99_run0Rows.map Grid.ofRows
private theorem box19941_10_gram99_run0_eq : (box19941_10_gram97_right.bind (run row19941Orientation.signs 25 0x8094906292b184b0b9809076b26591848073605250b140b19781b971b671903184b0918487b381b380b370b3b073b731b031)) = box19941_10_gram99_run0 := by decide +kernel

private theorem box19941_10_gram99_run : box19941_10_gram97_right.bind (run row19941Orientation.signs 25 0x8094906292b184b0b9809076b26591848073605250b140b19781b971b671903184b0918487b381b380b370b3b073b731b031) = box19941_10_gram99_run0 :=
  box19941_10_gram99_run0_eq

def box19941_10_gram99 : Tree 12 := .close 25 0x8094906292b184b0b9809076b26591848073605250b140b19781b971b671903184b0918487b381b380b370b3b073b731b031
private theorem box19941_10_gram99_checked : box19941_10_gram99.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram97_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram99_run (by decide +kernel)

def box19941_10_gram97 : Tree 12 := .split 13 0x65326320605250b184b071838173b073708193b887b381b3b731 1 11 (77369874984234) box19941_10_gram98 box19941_10_gram99
private theorem box19941_10_gram97_checked : box19941_10_gram97.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram96_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram97_run box19941_10_gram97_left_eq box19941_10_gram97_right_eq box19941_10_gram98_checked box19941_10_gram99_checked

private def box19941_10_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram96_right.bind (run row19941Orientation.signs 9 0xb073605250b170818173b073708187b381b3))).map Grid.toRows)
private def box19941_10_gram100_run0 : Option (Grid 12) := box19941_10_gram100_run0Rows.map Grid.ofRows
private theorem box19941_10_gram100_run0_eq : (box19941_10_gram96_right.bind (run row19941Orientation.signs 9 0xb073605250b170818173b073708187b381b3)) = box19941_10_gram100_run0 := by decide +kernel

private theorem box19941_10_gram100_run : box19941_10_gram96_right.bind (run row19941Orientation.signs 9 0xb073605250b170818173b073708187b381b3) = box19941_10_gram100_run0 :=
  box19941_10_gram100_run0_eq

private def box19941_10_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram100_run0 0 0 1 11 (77369874984234) false).map Grid.toRows)
private def box19941_10_gram100_left : Option (Grid 12) := box19941_10_gram100_leftRows.map Grid.ofRows
private theorem box19941_10_gram100_left_eq : splitChild? row19941Orientation.signs box19941_10_gram100_run0 0 0 1 11 (77369874984234) false = box19941_10_gram100_left := by decide +kernel

private def box19941_10_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram100_run0 0 0 1 11 (77369874984234) true).map Grid.toRows)
private def box19941_10_gram100_right : Option (Grid 12) := box19941_10_gram100_rightRows.map Grid.ofRows
private theorem box19941_10_gram100_right_eq : splitChild? row19941Orientation.signs box19941_10_gram100_run0 0 0 1 11 (77369874984234) true = box19941_10_gram100_right := by decide +kernel

private def box19941_10_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram100_left.bind (run row19941Orientation.signs 32 0x9064906260526532923164b063b0b6402130321060b4938491849084b654215360526532904184b064b081b0b6806320531043108694918480b3605250b140b1b6714351b03184b064b0b730b073b6526052653254b170b150b140b1b671b251b051b7316320))).map Grid.toRows)
private def box19941_10_gram101_run0 : Option (Grid 12) := box19941_10_gram101_run0Rows.map Grid.ofRows
private theorem box19941_10_gram101_run0_eq : (box19941_10_gram100_left.bind (run row19941Orientation.signs 32 0x9064906260526532923164b063b0b6402130321060b4938491849084b654215360526532904184b064b081b0b6806320531043108694918480b3605250b140b1b6714351b03184b064b0b730b073b6526052653254b170b150b140b1b671b251b051b7316320)) = box19941_10_gram101_run0 := by decide +kernel

private def box19941_10_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram101_run0.bind (run row19941Orientation.signs 19 0x9064906260526532923164b063b0b6402130321060b4938491849084b6542153605265329041))).map Grid.toRows)
private def box19941_10_gram101_run32 : Option (Grid 12) := box19941_10_gram101_run32Rows.map Grid.ofRows
private theorem box19941_10_gram101_run32_eq : (box19941_10_gram101_run0.bind (run row19941Orientation.signs 19 0x9064906260526532923164b063b0b6402130321060b4938491849084b6542153605265329041)) = box19941_10_gram101_run32 := by decide +kernel

private theorem box19941_10_gram101_run : box19941_10_gram100_left.bind (run row19941Orientation.signs 51 0x9064906260526532923164b063b0b6402130321060b4938491849084b654215360526532904184b064b081b0b6806320531043108694918480b3605250b140b1b6714351b03184b064b0b730b073b6526052653254b170b150b140b1b671b251b051b7316320) = box19941_10_gram101_run32 :=
  run_from_eq row19941Orientation.signs 32 19 0x9064906260526532923164b063b0b6402130321060b4938491849084b654215360526532904184b064b081b0b6806320531043108694918480b3605250b140b1b6714351b03184b064b0b730b073b6526052653254b170b150b140b1b671b251b051b7316320 box19941_10_gram101_run0_eq (box19941_10_gram101_run32_eq)

def box19941_10_gram101 : Tree 12 := .close 51 0x9064906260526532923164b063b0b6402130321060b4938491849084b654215360526532904184b064b081b0b6806320531043108694918480b3605250b140b1b6714351b03184b064b0b730b073b6526052653254b170b150b140b1b671b251b051b7316320
private theorem box19941_10_gram101_checked : box19941_10_gram101.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram100_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram101_run (by decide +kernel)

private def box19941_10_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram100_right.bind (run row19941Orientation.signs 32 0x809480b3b0639062605240525042653242b163b0b6a7429621b5b2659265906560b49564b654b6a36052a632653264b063b0b630b6a760b4b6546052a632653295719541403184b064b0b680632043bab6a786949184a653a253a341403184b064b043bab6a76052653250b1b671a671435163206120a2b5a5b4a1b480b3b0736052653254b170b150b1b251b051b7316320))).map Grid.toRows)
private def box19941_10_gram102_run0 : Option (Grid 12) := box19941_10_gram102_run0Rows.map Grid.ofRows
private theorem box19941_10_gram102_run0_eq : (box19941_10_gram100_right.bind (run row19941Orientation.signs 32 0x809480b3b0639062605240525042653242b163b0b6a7429621b5b2659265906560b49564b654b6a36052a632653264b063b0b630b6a760b4b6546052a632653295719541403184b064b0b680632043bab6a786949184a653a253a341403184b064b043bab6a76052653250b1b671a671435163206120a2b5a5b4a1b480b3b0736052653254b170b150b1b251b051b7316320)) = box19941_10_gram102_run0 := by decide +kernel

private def box19941_10_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram102_run0.bind (run row19941Orientation.signs 32 0x809480b3b0639062605240525042653242b163b0b6a7429621b5b2659265906560b49564b654b6a36052a632653264b063b0b630b6a760b4b6546052a632653295719541403184b064b0b680632043bab6a7))).map Grid.toRows)
private def box19941_10_gram102_run32 : Option (Grid 12) := box19941_10_gram102_run32Rows.map Grid.ofRows
private theorem box19941_10_gram102_run32_eq : (box19941_10_gram102_run0.bind (run row19941Orientation.signs 32 0x809480b3b0639062605240525042653242b163b0b6a7429621b5b2659265906560b49564b654b6a36052a632653264b063b0b630b6a760b4b6546052a632653295719541403184b064b0b680632043bab6a7)) = box19941_10_gram102_run32 := by decide +kernel

private def box19941_10_gram102_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram102_run32.bind (run row19941Orientation.signs 9 0x809480b3b0639062605240525042653242b1))).map Grid.toRows)
private def box19941_10_gram102_run64 : Option (Grid 12) := box19941_10_gram102_run64Rows.map Grid.ofRows
private theorem box19941_10_gram102_run64_eq : (box19941_10_gram102_run32.bind (run row19941Orientation.signs 9 0x809480b3b0639062605240525042653242b1)) = box19941_10_gram102_run64 := by decide +kernel

private theorem box19941_10_gram102_run : box19941_10_gram100_right.bind (run row19941Orientation.signs 73 0x809480b3b0639062605240525042653242b163b0b6a7429621b5b2659265906560b49564b654b6a36052a632653264b063b0b630b6a760b4b6546052a632653295719541403184b064b0b680632043bab6a786949184a653a253a341403184b064b043bab6a76052653250b1b671a671435163206120a2b5a5b4a1b480b3b0736052653254b170b150b1b251b051b7316320) = box19941_10_gram102_run64 :=
  run_from_eq row19941Orientation.signs 32 41 0x809480b3b0639062605240525042653242b163b0b6a7429621b5b2659265906560b49564b654b6a36052a632653264b063b0b630b6a760b4b6546052a632653295719541403184b064b0b680632043bab6a786949184a653a253a341403184b064b043bab6a76052653250b1b671a671435163206120a2b5a5b4a1b480b3b0736052653254b170b150b1b251b051b7316320 box19941_10_gram102_run0_eq (run_from_eq row19941Orientation.signs 32 9 0x809480b3b0639062605240525042653242b163b0b6a7429621b5b2659265906560b49564b654b6a36052a632653264b063b0b630b6a760b4b6546052a632653295719541403184b064b0b680632043bab6a7 box19941_10_gram102_run32_eq (box19941_10_gram102_run64_eq))

def box19941_10_gram102 : Tree 12 := .close 73 0x809480b3b0639062605240525042653242b163b0b6a7429621b5b2659265906560b49564b654b6a36052a632653264b063b0b630b6a760b4b6546052a632653295719541403184b064b0b680632043bab6a786949184a653a253a341403184b064b043bab6a76052653250b1b671a671435163206120a2b5a5b4a1b480b3b0736052653254b170b150b1b251b051b7316320
private theorem box19941_10_gram102_checked : box19941_10_gram102.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram100_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram102_run (by decide +kernel)

def box19941_10_gram100 : Tree 12 := .split 9 0xb073605250b170818173b073708187b381b3 1 11 (77369874984234) box19941_10_gram101 box19941_10_gram102
private theorem box19941_10_gram100_checked : box19941_10_gram100.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram96_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram100_run box19941_10_gram100_left_eq box19941_10_gram100_right_eq box19941_10_gram101_checked box19941_10_gram102_checked

def box19941_10_gram96 : Tree 12 := .split 0 0x0 3 11 (-125830220430233) box19941_10_gram97 box19941_10_gram100
private theorem box19941_10_gram96_checked : box19941_10_gram96.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram95_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram96_run box19941_10_gram96_left_eq box19941_10_gram96_right_eq box19941_10_gram97_checked box19941_10_gram100_checked

private def box19941_10_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram95_right.bind (run row19941Orientation.signs 6 0xa05175ba74baa5b4a1b454b1))).map Grid.toRows)
private def box19941_10_gram103_run0 : Option (Grid 12) := box19941_10_gram103_run0Rows.map Grid.ofRows
private theorem box19941_10_gram103_run0_eq : (box19941_10_gram95_right.bind (run row19941Orientation.signs 6 0xa05175ba74baa5b4a1b454b1)) = box19941_10_gram103_run0 := by decide +kernel

private theorem box19941_10_gram103_run : box19941_10_gram95_right.bind (run row19941Orientation.signs 6 0xa05175ba74baa5b4a1b454b1) = box19941_10_gram103_run0 :=
  box19941_10_gram103_run0_eq

private def box19941_10_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram103_run0 0 0 3 11 (-125830220430233) false).map Grid.toRows)
private def box19941_10_gram103_left : Option (Grid 12) := box19941_10_gram103_leftRows.map Grid.ofRows
private theorem box19941_10_gram103_left_eq : splitChild? row19941Orientation.signs box19941_10_gram103_run0 0 0 3 11 (-125830220430233) false = box19941_10_gram103_left := by decide +kernel

private def box19941_10_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram103_run0 0 0 3 11 (-125830220430233) true).map Grid.toRows)
private def box19941_10_gram103_right : Option (Grid 12) := box19941_10_gram103_rightRows.map Grid.ofRows
private theorem box19941_10_gram103_right_eq : splitChild? row19941Orientation.signs box19941_10_gram103_run0 0 0 3 11 (-125830220430233) true = box19941_10_gram103_right := by decide +kernel

private def box19941_10_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram103_left.bind (run row19941Orientation.signs 32 0xb6a761b460b4a67464b1b671b6a7a67464b16120b6a761b460b4a67464b1b6716120b6a761b460b4a67464b1b671b6a7a67464b1612061b460b4b67164b0b6a7a65361536152653263206052653250b140b1b0737081657174ba71baa3b787b381b3b731))).map Grid.toRows)
private def box19941_10_gram104_run0 : Option (Grid 12) := box19941_10_gram104_run0Rows.map Grid.ofRows
private theorem box19941_10_gram104_run0_eq : (box19941_10_gram103_left.bind (run row19941Orientation.signs 32 0xb6a761b460b4a67464b1b671b6a7a67464b16120b6a761b460b4a67464b1b6716120b6a761b460b4a67464b1b671b6a7a67464b1612061b460b4b67164b0b6a7a65361536152653263206052653250b140b1b0737081657174ba71baa3b787b381b3b731)) = box19941_10_gram104_run0 := by decide +kernel

private def box19941_10_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram104_run0.bind (run row19941Orientation.signs 18 0xb6a761b460b4a67464b1b671b6a7a67464b16120b6a761b460b4a67464b1b6716120b6a7))).map Grid.toRows)
private def box19941_10_gram104_run32 : Option (Grid 12) := box19941_10_gram104_run32Rows.map Grid.ofRows
private theorem box19941_10_gram104_run32_eq : (box19941_10_gram104_run0.bind (run row19941Orientation.signs 18 0xb6a761b460b4a67464b1b671b6a7a67464b16120b6a761b460b4a67464b1b6716120b6a7)) = box19941_10_gram104_run32 := by decide +kernel

private theorem box19941_10_gram104_run : box19941_10_gram103_left.bind (run row19941Orientation.signs 50 0xb6a761b460b4a67464b1b671b6a7a67464b16120b6a761b460b4a67464b1b6716120b6a761b460b4a67464b1b671b6a7a67464b1612061b460b4b67164b0b6a7a65361536152653263206052653250b140b1b0737081657174ba71baa3b787b381b3b731) = box19941_10_gram104_run32 :=
  run_from_eq row19941Orientation.signs 32 18 0xb6a761b460b4a67464b1b671b6a7a67464b16120b6a761b460b4a67464b1b6716120b6a761b460b4a67464b1b671b6a7a67464b1612061b460b4b67164b0b6a7a65361536152653263206052653250b140b1b0737081657174ba71baa3b787b381b3b731 box19941_10_gram104_run0_eq (box19941_10_gram104_run32_eq)

private def box19941_10_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram104_run32 0 0 4 11 (54015346685615) false).map Grid.toRows)
private def box19941_10_gram104_left : Option (Grid 12) := box19941_10_gram104_leftRows.map Grid.ofRows
private theorem box19941_10_gram104_left_eq : splitChild? row19941Orientation.signs box19941_10_gram104_run32 0 0 4 11 (54015346685615) false = box19941_10_gram104_left := by decide +kernel

private def box19941_10_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram104_run32 0 0 4 11 (54015346685615) true).map Grid.toRows)
private def box19941_10_gram104_right : Option (Grid 12) := box19941_10_gram104_rightRows.map Grid.ofRows
private theorem box19941_10_gram104_right_eq : splitChild? row19941Orientation.signs box19941_10_gram104_run32 0 0 4 11 (54015346685615) true = box19941_10_gram104_right := by decide +kernel

private def box19941_10_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram104_left.bind (run row19941Orientation.signs 32 0x637561b460b46532b680b6a763758694a653653264b16120b6a7637561b460b4a6536532b68063758694653264b16120b6a7637561b460b4a6536532b68063758694653264b16120b6a7637561b4a65365326375653263756532a341637060b4b67143517031612071baa5b475b4a1b460b454b184b0))).map Grid.toRows)
private def box19941_10_gram105_run0 : Option (Grid 12) := box19941_10_gram105_run0Rows.map Grid.ofRows
private theorem box19941_10_gram105_run0_eq : (box19941_10_gram104_left.bind (run row19941Orientation.signs 32 0x637561b460b46532b680b6a763758694a653653264b16120b6a7637561b460b4a6536532b68063758694653264b16120b6a7637561b460b4a6536532b68063758694653264b16120b6a7637561b4a65365326375653263756532a341637060b4b67143517031612071baa5b475b4a1b460b454b184b0)) = box19941_10_gram105_run0 := by decide +kernel

private def box19941_10_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram105_run0.bind (run row19941Orientation.signs 27 0x637561b460b46532b680b6a763758694a653653264b16120b6a7637561b460b4a6536532b68063758694653264b16120b6a7637561b4))).map Grid.toRows)
private def box19941_10_gram105_run32 : Option (Grid 12) := box19941_10_gram105_run32Rows.map Grid.ofRows
private theorem box19941_10_gram105_run32_eq : (box19941_10_gram105_run0.bind (run row19941Orientation.signs 27 0x637561b460b46532b680b6a763758694a653653264b16120b6a7637561b460b4a6536532b68063758694653264b16120b6a7637561b4)) = box19941_10_gram105_run32 := by decide +kernel

private theorem box19941_10_gram105_run : box19941_10_gram104_left.bind (run row19941Orientation.signs 59 0x637561b460b46532b680b6a763758694a653653264b16120b6a7637561b460b4a6536532b68063758694653264b16120b6a7637561b460b4a6536532b68063758694653264b16120b6a7637561b4a65365326375653263756532a341637060b4b67143517031612071baa5b475b4a1b460b454b184b0) = box19941_10_gram105_run32 :=
  run_from_eq row19941Orientation.signs 32 27 0x637561b460b46532b680b6a763758694a653653264b16120b6a7637561b460b4a6536532b68063758694653264b16120b6a7637561b460b4a6536532b68063758694653264b16120b6a7637561b4a65365326375653263756532a341637060b4b67143517031612071baa5b475b4a1b460b454b184b0 box19941_10_gram105_run0_eq (box19941_10_gram105_run32_eq)

private def box19941_10_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram105_run32 0 0 1 11 (77369874984234) false).map Grid.toRows)
private def box19941_10_gram105_left : Option (Grid 12) := box19941_10_gram105_leftRows.map Grid.ofRows
private theorem box19941_10_gram105_left_eq : splitChild? row19941Orientation.signs box19941_10_gram105_run32 0 0 1 11 (77369874984234) false = box19941_10_gram105_left := by decide +kernel

private def box19941_10_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram105_run32 0 0 1 11 (77369874984234) true).map Grid.toRows)
private def box19941_10_gram105_right : Option (Grid 12) := box19941_10_gram105_rightRows.map Grid.ofRows
private theorem box19941_10_gram105_right_eq : splitChild? row19941Orientation.signs box19941_10_gram105_run32 0 0 1 11 (77369874984234) true = box19941_10_gram105_right := by decide +kernel

private def box19941_10_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram105_left.bind (run row19941Orientation.signs 24 0x8094906240b1927197616130637561b460b491849764b654b0736052653275b174b164b154b150b140b1b051b7316120))).map Grid.toRows)
private def box19941_10_gram106_run0 : Option (Grid 12) := box19941_10_gram106_run0Rows.map Grid.ofRows
private theorem box19941_10_gram106_run0_eq : (box19941_10_gram105_left.bind (run row19941Orientation.signs 24 0x8094906240b1927197616130637561b460b491849764b654b0736052653275b174b164b154b150b140b1b051b7316120)) = box19941_10_gram106_run0 := by decide +kernel

private theorem box19941_10_gram106_run : box19941_10_gram105_left.bind (run row19941Orientation.signs 24 0x8094906240b1927197616130637561b460b491849764b654b0736052653275b174b164b154b150b140b1b051b7316120) = box19941_10_gram106_run0 :=
  box19941_10_gram106_run0_eq

def box19941_10_gram106 : Tree 12 := .close 24 0x8094906240b1927197616130637561b460b491849764b654b0736052653275b174b164b154b150b140b1b051b7316120
private theorem box19941_10_gram106_checked : box19941_10_gram106.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram105_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram106_run (by decide +kernel)

private def box19941_10_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram105_right.bind (run row19941Orientation.signs 24 0x6052653265b150b163b061b0b6a761b460b4b654a654b0736052653264b154b163b150b140b1b671b341b731b03143b0))).map Grid.toRows)
private def box19941_10_gram107_run0 : Option (Grid 12) := box19941_10_gram107_run0Rows.map Grid.ofRows
private theorem box19941_10_gram107_run0_eq : (box19941_10_gram105_right.bind (run row19941Orientation.signs 24 0x6052653265b150b163b061b0b6a761b460b4b654a654b0736052653264b154b163b150b140b1b671b341b731b03143b0)) = box19941_10_gram107_run0 := by decide +kernel

private theorem box19941_10_gram107_run : box19941_10_gram105_right.bind (run row19941Orientation.signs 24 0x6052653265b150b163b061b0b6a761b460b4b654a654b0736052653264b154b163b150b140b1b671b341b731b03143b0) = box19941_10_gram107_run0 :=
  box19941_10_gram107_run0_eq

def box19941_10_gram107 : Tree 12 := .close 24 0x6052653265b150b163b061b0b6a761b460b4b654a654b0736052653264b154b163b150b140b1b671b341b731b03143b0
private theorem box19941_10_gram107_checked : box19941_10_gram107.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram105_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram107_run (by decide +kernel)

def box19941_10_gram105 : Tree 12 := .split 59 0x637561b460b46532b680b6a763758694a653653264b16120b6a7637561b460b4a6536532b68063758694653264b16120b6a7637561b460b4a6536532b68063758694653264b16120b6a7637561b4a65365326375653263756532a341637060b4b67143517031612071baa5b475b4a1b460b454b184b0 1 11 (77369874984234) box19941_10_gram106 box19941_10_gram107
private theorem box19941_10_gram105_checked : box19941_10_gram105.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram104_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram105_run box19941_10_gram105_left_eq box19941_10_gram105_right_eq box19941_10_gram106_checked box19941_10_gram107_checked

private def box19941_10_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram104_right.bind (run row19941Orientation.signs 32 0xa6306310a3b761a760a7a176a076a675a5b475b461b4a0b4b0545062615260526532a6b174b164b154b150b140b1b671b74170316370617074ba71bab6a7b1a761b460b4a674b07364b1b7a1b671b7417031612074ba71bab6a7a1b461b460b4a67474b164b140b1b6716120))).map Grid.toRows)
private def box19941_10_gram108_run0 : Option (Grid 12) := box19941_10_gram108_run0Rows.map Grid.ofRows
private theorem box19941_10_gram108_run0_eq : (box19941_10_gram104_right.bind (run row19941Orientation.signs 32 0xa6306310a3b761a760a7a176a076a675a5b475b461b4a0b4b0545062615260526532a6b174b164b154b150b140b1b671b74170316370617074ba71bab6a7b1a761b460b4a674b07364b1b7a1b671b7417031612074ba71bab6a7a1b461b460b4a67474b164b140b1b6716120)) = box19941_10_gram108_run0 := by decide +kernel

private def box19941_10_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram108_run0.bind (run row19941Orientation.signs 22 0xa6306310a3b761a760a7a176a076a675a5b475b461b4a0b4b0545062615260526532a6b174b164b154b150b1))).map Grid.toRows)
private def box19941_10_gram108_run32 : Option (Grid 12) := box19941_10_gram108_run32Rows.map Grid.ofRows
private theorem box19941_10_gram108_run32_eq : (box19941_10_gram108_run0.bind (run row19941Orientation.signs 22 0xa6306310a3b761a760a7a176a076a675a5b475b461b4a0b4b0545062615260526532a6b174b164b154b150b1)) = box19941_10_gram108_run32 := by decide +kernel

private theorem box19941_10_gram108_run : box19941_10_gram104_right.bind (run row19941Orientation.signs 54 0xa6306310a3b761a760a7a176a076a675a5b475b461b4a0b4b0545062615260526532a6b174b164b154b150b140b1b671b74170316370617074ba71bab6a7b1a761b460b4a674b07364b1b7a1b671b7417031612074ba71bab6a7a1b461b460b4a67474b164b140b1b6716120) = box19941_10_gram108_run32 :=
  run_from_eq row19941Orientation.signs 32 22 0xa6306310a3b761a760a7a176a076a675a5b475b461b4a0b4b0545062615260526532a6b174b164b154b150b140b1b671b74170316370617074ba71bab6a7b1a761b460b4a674b07364b1b7a1b671b7417031612074ba71bab6a7a1b461b460b4a67474b164b140b1b6716120 box19941_10_gram108_run0_eq (box19941_10_gram108_run32_eq)

def box19941_10_gram108 : Tree 12 := .close 54 0xa6306310a3b761a760a7a176a076a675a5b475b461b4a0b4b0545062615260526532a6b174b164b154b150b140b1b671b74170316370617074ba71bab6a7b1a761b460b4a674b07364b1b7a1b671b7417031612074ba71bab6a7a1b461b460b4a67474b164b140b1b6716120
private theorem box19941_10_gram108_checked : box19941_10_gram108.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram104_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram108_run (by decide +kernel)

def box19941_10_gram104 : Tree 12 := .split 50 0xb6a761b460b4a67464b1b671b6a7a67464b16120b6a761b460b4a67464b1b6716120b6a761b460b4a67464b1b671b6a7a67464b1612061b460b4b67164b0b6a7a65361536152653263206052653250b140b1b0737081657174ba71baa3b787b381b3b731 4 11 (54015346685615) box19941_10_gram105 box19941_10_gram108
private theorem box19941_10_gram104_checked : box19941_10_gram104.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram103_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram104_run box19941_10_gram104_left_eq box19941_10_gram104_right_eq box19941_10_gram105_checked box19941_10_gram108_checked

private def box19941_10_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram103_right.bind (run row19941Orientation.signs 5 0x6120605250b1b07370b4))).map Grid.toRows)
private def box19941_10_gram109_run0 : Option (Grid 12) := box19941_10_gram109_run0Rows.map Grid.ofRows
private theorem box19941_10_gram109_run0_eq : (box19941_10_gram103_right.bind (run row19941Orientation.signs 5 0x6120605250b1b07370b4)) = box19941_10_gram109_run0 := by decide +kernel

private theorem box19941_10_gram109_run : box19941_10_gram103_right.bind (run row19941Orientation.signs 5 0x6120605250b1b07370b4) = box19941_10_gram109_run0 :=
  box19941_10_gram109_run0_eq

private def box19941_10_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram109_run0 0 0 4 11 (54015346685615) false).map Grid.toRows)
private def box19941_10_gram109_left : Option (Grid 12) := box19941_10_gram109_leftRows.map Grid.ofRows
private theorem box19941_10_gram109_left_eq : splitChild? row19941Orientation.signs box19941_10_gram109_run0 0 0 4 11 (54015346685615) false = box19941_10_gram109_left := by decide +kernel

private def box19941_10_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram109_run0 0 0 4 11 (54015346685615) true).map Grid.toRows)
private def box19941_10_gram109_right : Option (Grid 12) := box19941_10_gram109_rightRows.map Grid.ofRows
private theorem box19941_10_gram109_right_eq : splitChild? row19941Orientation.signs box19941_10_gram109_run0 0 0 4 11 (54015346685615) true = box19941_10_gram109_right := by decide +kernel

private def box19941_10_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram109_left.bind (run row19941Orientation.signs 32 0x71bab6a7b754b073a653615260526532b671632074ba71ba50b4b75461526052653240b1632074ba50b4b073b7546052653240b1632074ba50b4b754b07340b1703174ba71bab0736153a3b4b754435175ba43baa5b4a1b470b454b1))).map Grid.toRows)
private def box19941_10_gram110_run0 : Option (Grid 12) := box19941_10_gram110_run0Rows.map Grid.ofRows
private theorem box19941_10_gram110_run0_eq : (box19941_10_gram109_left.bind (run row19941Orientation.signs 32 0x71bab6a7b754b073a653615260526532b671632074ba71ba50b4b75461526052653240b1632074ba50b4b073b7546052653240b1632074ba50b4b754b07340b1703174ba71bab0736153a3b4b754435175ba43baa5b4a1b470b454b1)) = box19941_10_gram110_run0 := by decide +kernel

private def box19941_10_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram110_run0.bind (run row19941Orientation.signs 14 0x71bab6a7b754b073a653615260526532b671632074ba71ba50b4b754))).map Grid.toRows)
private def box19941_10_gram110_run32 : Option (Grid 12) := box19941_10_gram110_run32Rows.map Grid.ofRows
private theorem box19941_10_gram110_run32_eq : (box19941_10_gram110_run0.bind (run row19941Orientation.signs 14 0x71bab6a7b754b073a653615260526532b671632074ba71ba50b4b754)) = box19941_10_gram110_run32 := by decide +kernel

private theorem box19941_10_gram110_run : box19941_10_gram109_left.bind (run row19941Orientation.signs 46 0x71bab6a7b754b073a653615260526532b671632074ba71ba50b4b75461526052653240b1632074ba50b4b073b7546052653240b1632074ba50b4b754b07340b1703174ba71bab0736153a3b4b754435175ba43baa5b4a1b470b454b1) = box19941_10_gram110_run32 :=
  run_from_eq row19941Orientation.signs 32 14 0x71bab6a7b754b073a653615260526532b671632074ba71ba50b4b75461526052653240b1632074ba50b4b073b7546052653240b1632074ba50b4b754b07340b1703174ba71bab0736153a3b4b754435175ba43baa5b4a1b470b454b1 box19941_10_gram110_run0_eq (box19941_10_gram110_run32_eq)

private def box19941_10_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram110_run32 0 0 1 11 (77369874984234) false).map Grid.toRows)
private def box19941_10_gram110_left : Option (Grid 12) := box19941_10_gram110_leftRows.map Grid.ofRows
private theorem box19941_10_gram110_left_eq : splitChild? row19941Orientation.signs box19941_10_gram110_run32 0 0 1 11 (77369874984234) false = box19941_10_gram110_left := by decide +kernel

private def box19941_10_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram110_run32 0 0 1 11 (77369874984234) true).map Grid.toRows)
private def box19941_10_gram110_right : Option (Grid 12) := box19941_10_gram110_rightRows.map Grid.ofRows
private theorem box19941_10_gram110_right_eq : splitChild? row19941Orientation.signs box19941_10_gram110_run32 0 0 1 11 (77369874984234) true = box19941_10_gram110_right := by decide +kernel

private def box19941_10_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram110_left.bind (run row19941Orientation.signs 32 0x806486b380b3b063b65360526532b6a184b064b063b061b0b6a0b680a63063205310a1b461b4a0b460b4869480b36052653250b140b1b671b051b03184b064b06320))).map Grid.toRows)
private def box19941_10_gram111_run0 : Option (Grid 12) := box19941_10_gram111_run0Rows.map Grid.ofRows
private theorem box19941_10_gram111_run0_eq : (box19941_10_gram110_left.bind (run row19941Orientation.signs 32 0x806486b380b3b063b65360526532b6a184b064b063b061b0b6a0b680a63063205310a1b461b4a0b460b4869480b36052653250b140b1b671b051b03184b064b06320)) = box19941_10_gram111_run0 := by decide +kernel

private def box19941_10_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram111_run0.bind (run row19941Orientation.signs 1 0x8064))).map Grid.toRows)
private def box19941_10_gram111_run32 : Option (Grid 12) := box19941_10_gram111_run32Rows.map Grid.ofRows
private theorem box19941_10_gram111_run32_eq : (box19941_10_gram111_run0.bind (run row19941Orientation.signs 1 0x8064)) = box19941_10_gram111_run32 := by decide +kernel

private theorem box19941_10_gram111_run : box19941_10_gram110_left.bind (run row19941Orientation.signs 33 0x806486b380b3b063b65360526532b6a184b064b063b061b0b6a0b680a63063205310a1b461b4a0b460b4869480b36052653250b140b1b671b051b03184b064b06320) = box19941_10_gram111_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x806486b380b3b063b65360526532b6a184b064b063b061b0b6a0b680a63063205310a1b461b4a0b460b4869480b36052653250b140b1b671b051b03184b064b06320 box19941_10_gram111_run0_eq (box19941_10_gram111_run32_eq)

def box19941_10_gram111 : Tree 12 := .close 33 0x806486b380b3b063b65360526532b6a184b064b063b061b0b6a0b680a63063205310a1b461b4a0b460b4869480b36052653250b140b1b671b051b03184b064b06320
private theorem box19941_10_gram111_checked : box19941_10_gram111.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram110_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram111_run (by decide +kernel)

private def box19941_10_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram110_right.bind (run row19941Orientation.signs 32 0x10b550b4b064b654b054506260526532b6a164b063b061b0b630b6a761b460b4b654a6536052653250b140b164b0b680b6a76375a1b48694b073a653a5b175b154b1b671b051b73184b064b0))).map Grid.toRows)
private def box19941_10_gram112_run0 : Option (Grid 12) := box19941_10_gram112_run0Rows.map Grid.ofRows
private theorem box19941_10_gram112_run0_eq : (box19941_10_gram110_right.bind (run row19941Orientation.signs 32 0x10b550b4b064b654b054506260526532b6a164b063b061b0b630b6a761b460b4b654a6536052653250b140b164b0b680b6a76375a1b48694b073a653a5b175b154b1b671b051b73184b064b0)) = box19941_10_gram112_run0 := by decide +kernel

private def box19941_10_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram112_run0.bind (run row19941Orientation.signs 6 0x10b550b4b064b654b0545062))).map Grid.toRows)
private def box19941_10_gram112_run32 : Option (Grid 12) := box19941_10_gram112_run32Rows.map Grid.ofRows
private theorem box19941_10_gram112_run32_eq : (box19941_10_gram112_run0.bind (run row19941Orientation.signs 6 0x10b550b4b064b654b0545062)) = box19941_10_gram112_run32 := by decide +kernel

private theorem box19941_10_gram112_run : box19941_10_gram110_right.bind (run row19941Orientation.signs 38 0x10b550b4b064b654b054506260526532b6a164b063b061b0b630b6a761b460b4b654a6536052653250b140b164b0b680b6a76375a1b48694b073a653a5b175b154b1b671b051b73184b064b0) = box19941_10_gram112_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x10b550b4b064b654b054506260526532b6a164b063b061b0b630b6a761b460b4b654a6536052653250b140b164b0b680b6a76375a1b48694b073a653a5b175b154b1b671b051b73184b064b0 box19941_10_gram112_run0_eq (box19941_10_gram112_run32_eq)

def box19941_10_gram112 : Tree 12 := .close 38 0x10b550b4b064b654b054506260526532b6a164b063b061b0b630b6a761b460b4b654a6536052653250b140b164b0b680b6a76375a1b48694b073a653a5b175b154b1b671b051b73184b064b0
private theorem box19941_10_gram112_checked : box19941_10_gram112.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram110_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram112_run (by decide +kernel)

def box19941_10_gram110 : Tree 12 := .split 46 0x71bab6a7b754b073a653615260526532b671632074ba71ba50b4b75461526052653240b1632074ba50b4b073b7546052653240b1632074ba50b4b754b07340b1703174ba71bab0736153a3b4b754435175ba43baa5b4a1b470b454b1 1 11 (77369874984234) box19941_10_gram111 box19941_10_gram112
private theorem box19941_10_gram110_checked : box19941_10_gram110.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram109_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram110_run box19941_10_gram110_left_eq box19941_10_gram110_right_eq box19941_10_gram111_checked box19941_10_gram112_checked

private def box19941_10_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram109_right.bind (run row19941Orientation.signs 32 0xb6a1b671a671b74174ba61a7a675a5b4a1b461b4a6536152653275b154b1b7a1b671b741637074bab6a7b1a7a37575b460b4b073a65361526052653264b150b140b1b671b741637074bab6a76175a3b4b754b073a6714351703175ba74ba71baa5b4a1b474b154b1))).map Grid.toRows)
private def box19941_10_gram113_run0 : Option (Grid 12) := box19941_10_gram113_run0Rows.map Grid.ofRows
private theorem box19941_10_gram113_run0_eq : (box19941_10_gram109_right.bind (run row19941Orientation.signs 32 0xb6a1b671a671b74174ba61a7a675a5b4a1b461b4a6536152653275b154b1b7a1b671b741637074bab6a7b1a7a37575b460b4b073a65361526052653264b150b140b1b671b741637074bab6a76175a3b4b754b073a6714351703175ba74ba71baa5b4a1b474b154b1)) = box19941_10_gram113_run0 := by decide +kernel

private def box19941_10_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram113_run0.bind (run row19941Orientation.signs 20 0xb6a1b671a671b74174ba61a7a675a5b4a1b461b4a6536152653275b154b1b7a1b671b741637074ba))).map Grid.toRows)
private def box19941_10_gram113_run32 : Option (Grid 12) := box19941_10_gram113_run32Rows.map Grid.ofRows
private theorem box19941_10_gram113_run32_eq : (box19941_10_gram113_run0.bind (run row19941Orientation.signs 20 0xb6a1b671a671b74174ba61a7a675a5b4a1b461b4a6536152653275b154b1b7a1b671b741637074ba)) = box19941_10_gram113_run32 := by decide +kernel

private theorem box19941_10_gram113_run : box19941_10_gram109_right.bind (run row19941Orientation.signs 52 0xb6a1b671a671b74174ba61a7a675a5b4a1b461b4a6536152653275b154b1b7a1b671b741637074bab6a7b1a7a37575b460b4b073a65361526052653264b150b140b1b671b741637074bab6a76175a3b4b754b073a6714351703175ba74ba71baa5b4a1b474b154b1) = box19941_10_gram113_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0xb6a1b671a671b74174ba61a7a675a5b4a1b461b4a6536152653275b154b1b7a1b671b741637074bab6a7b1a7a37575b460b4b073a65361526052653264b150b140b1b671b741637074bab6a76175a3b4b754b073a6714351703175ba74ba71baa5b4a1b474b154b1 box19941_10_gram113_run0_eq (box19941_10_gram113_run32_eq)

def box19941_10_gram113 : Tree 12 := .close 52 0xb6a1b671a671b74174ba61a7a675a5b4a1b461b4a6536152653275b154b1b7a1b671b741637074bab6a7b1a7a37575b460b4b073a65361526052653264b150b140b1b671b741637074bab6a76175a3b4b754b073a6714351703175ba74ba71baa5b4a1b474b154b1
private theorem box19941_10_gram113_checked : box19941_10_gram113.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram109_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram113_run (by decide +kernel)

def box19941_10_gram109 : Tree 12 := .split 5 0x6120605250b1b07370b4 4 11 (54015346685615) box19941_10_gram110 box19941_10_gram113
private theorem box19941_10_gram109_checked : box19941_10_gram109.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram103_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram109_run box19941_10_gram109_left_eq box19941_10_gram109_right_eq box19941_10_gram110_checked box19941_10_gram113_checked

def box19941_10_gram103 : Tree 12 := .split 6 0xa05175ba74baa5b4a1b454b1 3 11 (-125830220430233) box19941_10_gram104 box19941_10_gram109
private theorem box19941_10_gram103_checked : box19941_10_gram103.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram95_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram103_run box19941_10_gram103_left_eq box19941_10_gram103_right_eq box19941_10_gram104_checked box19941_10_gram109_checked

def box19941_10_gram95 : Tree 12 := .split 2 0xb051b731 4 11 (42338082536305) box19941_10_gram96 box19941_10_gram103
theorem box19941_10_gram95_checked : box19941_10_gram95.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram94_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram95_run box19941_10_gram95_left_eq box19941_10_gram95_right_eq box19941_10_gram96_checked box19941_10_gram103_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
