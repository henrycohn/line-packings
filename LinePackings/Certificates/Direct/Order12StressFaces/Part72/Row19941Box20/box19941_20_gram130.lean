module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.Bounds

/-! # Gram checks for row 19941 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_20_gram130_run : box19941_20_gram129_left.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram129_left :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram129_left

private def box19941_20_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram129_left 0 0 3 11 (-133325875820583) false).map Grid.toRows)
private def box19941_20_gram130_left : Option (Grid 12) := box19941_20_gram130_leftRows.map Grid.ofRows
private theorem box19941_20_gram130_left_eq : splitChild? row19941Orientation.signs box19941_20_gram129_left 0 0 3 11 (-133325875820583) false = box19941_20_gram130_left := by decide +kernel

private def box19941_20_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram129_left 0 0 3 11 (-133325875820583) true).map Grid.toRows)
private def box19941_20_gram130_right : Option (Grid 12) := box19941_20_gram130_rightRows.map Grid.ofRows
private theorem box19941_20_gram130_right_eq : splitChild? row19941Orientation.signs box19941_20_gram129_left 0 0 3 11 (-133325875820583) true = box19941_20_gram130_right := by decide +kernel

private def box19941_20_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram130_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_20_gram131_run0 : Option (Grid 12) := box19941_20_gram131_run0Rows.map Grid.ofRows
private theorem box19941_20_gram131_run0_eq : (box19941_20_gram130_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_20_gram131_run0 := by decide +kernel

private theorem box19941_20_gram131_run : box19941_20_gram130_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_20_gram131_run0 :=
  box19941_20_gram131_run0_eq

def box19941_20_gram131 : Tree 12 := .close 1 0xb031
private theorem box19941_20_gram131_checked : box19941_20_gram131.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram130_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram131_run (by decide +kernel)

private def box19941_20_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram130_right.bind (run row19941Orientation.signs 5 0x8173b073708187b381b3))).map Grid.toRows)
private def box19941_20_gram132_run0 : Option (Grid 12) := box19941_20_gram132_run0Rows.map Grid.ofRows
private theorem box19941_20_gram132_run0_eq : (box19941_20_gram130_right.bind (run row19941Orientation.signs 5 0x8173b073708187b381b3)) = box19941_20_gram132_run0 := by decide +kernel

private theorem box19941_20_gram132_run : box19941_20_gram130_right.bind (run row19941Orientation.signs 5 0x8173b073708187b381b3) = box19941_20_gram132_run0 :=
  box19941_20_gram132_run0_eq

private def box19941_20_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram132_run0 0 0 1 11 (81674856769580) false).map Grid.toRows)
private def box19941_20_gram132_left : Option (Grid 12) := box19941_20_gram132_leftRows.map Grid.ofRows
private theorem box19941_20_gram132_left_eq : splitChild? row19941Orientation.signs box19941_20_gram132_run0 0 0 1 11 (81674856769580) false = box19941_20_gram132_left := by decide +kernel

private def box19941_20_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram132_run0 0 0 1 11 (81674856769580) true).map Grid.toRows)
private def box19941_20_gram132_right : Option (Grid 12) := box19941_20_gram132_rightRows.map Grid.ofRows
private theorem box19941_20_gram132_right_eq : splitChild? row19941Orientation.signs box19941_20_gram132_run0 0 0 1 11 (81674856769580) true = box19941_20_gram132_right := by decide +kernel

private def box19941_20_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram132_left.bind (run row19941Orientation.signs 23 0x6052653250b14031632043bab0736052653270b1b671435163206120b073b652605254b170b150b1b251b051b731))).map Grid.toRows)
private def box19941_20_gram133_run0 : Option (Grid 12) := box19941_20_gram133_run0Rows.map Grid.ofRows
private theorem box19941_20_gram133_run0_eq : (box19941_20_gram132_left.bind (run row19941Orientation.signs 23 0x6052653250b14031632043bab0736052653270b1b671435163206120b073b652605254b170b150b1b251b051b731)) = box19941_20_gram133_run0 := by decide +kernel

private theorem box19941_20_gram133_run : box19941_20_gram132_left.bind (run row19941Orientation.signs 23 0x6052653250b14031632043bab0736052653270b1b671435163206120b073b652605254b170b150b1b251b051b731) = box19941_20_gram133_run0 :=
  box19941_20_gram133_run0_eq

private def box19941_20_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram133_run0 0 0 4 11 (35859546445316) false).map Grid.toRows)
private def box19941_20_gram133_left : Option (Grid 12) := box19941_20_gram133_leftRows.map Grid.ofRows
private theorem box19941_20_gram133_left_eq : splitChild? row19941Orientation.signs box19941_20_gram133_run0 0 0 4 11 (35859546445316) false = box19941_20_gram133_left := by decide +kernel

private def box19941_20_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram133_run0 0 0 4 11 (35859546445316) true).map Grid.toRows)
private def box19941_20_gram133_right : Option (Grid 12) := box19941_20_gram133_rightRows.map Grid.ofRows
private theorem box19941_20_gram133_right_eq : splitChild? row19941Orientation.signs box19941_20_gram133_run0 0 0 4 11 (35859546445316) true = box19941_20_gram133_right := by decide +kernel

private def box19941_20_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram133_left.bind (run row19941Orientation.signs 32 0x908480a3906292b140b1b251b051a05184b08490b980b9402130b26560b491849084b054a0b380a390625062b051a05184b0b680b6a7928660b48694b05482a3a25350626532a671903184b064b0b680632061203210b6a760b486949384918480a3b0732153a0436052b671a67153415041403184b064b021306120321043bab6a770b460b4a8b3b7a374a380a3b0732153a043605270b1b671a671a34153415041403164b021306120321043bab6a760b4a8b3b7a32153b671a6714351a051a34153414031612043baa2b5a5b4a3b4a1b460b454b143b164b0))).map Grid.toRows)
private def box19941_20_gram134_run0 : Option (Grid 12) := box19941_20_gram134_run0Rows.map Grid.ofRows
private theorem box19941_20_gram134_run0_eq : (box19941_20_gram133_left.bind (run row19941Orientation.signs 32 0x908480a3906292b140b1b251b051a05184b08490b980b9402130b26560b491849084b054a0b380a390625062b051a05184b0b680b6a7928660b48694b05482a3a25350626532a671903184b064b0b680632061203210b6a760b486949384918480a3b0732153a0436052b671a67153415041403184b064b021306120321043bab6a770b460b4a8b3b7a374a380a3b0732153a043605270b1b671a671a34153415041403164b021306120321043bab6a760b4a8b3b7a32153b671a6714351a051a34153414031612043baa2b5a5b4a3b4a1b460b454b143b164b0)) = box19941_20_gram134_run0 := by decide +kernel

private def box19941_20_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram134_run0.bind (run row19941Orientation.signs 32 0x908480a3906292b140b1b251b051a05184b08490b980b9402130b26560b491849084b054a0b380a390625062b051a05184b0b680b6a7928660b48694b05482a3a25350626532a671903184b064b0b680632061203210b6a760b486949384918480a3b0732153a0436052b671a67153415041403184b064b021306120321043bab6a770b460b4a8b3b7a374a380a3b0732153a043605270b1b671))).map Grid.toRows)
private def box19941_20_gram134_run32 : Option (Grid 12) := box19941_20_gram134_run32Rows.map Grid.ofRows
private theorem box19941_20_gram134_run32_eq : (box19941_20_gram134_run0.bind (run row19941Orientation.signs 32 0x908480a3906292b140b1b251b051a05184b08490b980b9402130b26560b491849084b054a0b380a390625062b051a05184b0b680b6a7928660b48694b05482a3a25350626532a671903184b064b0b680632061203210b6a760b486949384918480a3b0732153a0436052b671a67153415041403184b064b021306120321043bab6a770b460b4a8b3b7a374a380a3b0732153a043605270b1b671)) = box19941_20_gram134_run32 := by decide +kernel

private def box19941_20_gram134_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram134_run32.bind (run row19941Orientation.signs 32 0x908480a3906292b140b1b251b051a05184b08490b980b9402130b26560b491849084b054a0b380a390625062b051a05184b0b680b6a7928660b48694b05482a3a25350626532a671903184b064b0b680632061203210b6a760b4))).map Grid.toRows)
private def box19941_20_gram134_run64 : Option (Grid 12) := box19941_20_gram134_run64Rows.map Grid.ofRows
private theorem box19941_20_gram134_run64_eq : (box19941_20_gram134_run32.bind (run row19941Orientation.signs 32 0x908480a3906292b140b1b251b051a05184b08490b980b9402130b26560b491849084b054a0b380a390625062b051a05184b0b680b6a7928660b48694b05482a3a25350626532a671903184b064b0b680632061203210b6a760b4)) = box19941_20_gram134_run64 := by decide +kernel

private def box19941_20_gram134_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram134_run64.bind (run row19941Orientation.signs 13 0x908480a3906292b140b1b251b051a05184b08490b980b9402130))).map Grid.toRows)
private def box19941_20_gram134_run96 : Option (Grid 12) := box19941_20_gram134_run96Rows.map Grid.ofRows
private theorem box19941_20_gram134_run96_eq : (box19941_20_gram134_run64.bind (run row19941Orientation.signs 13 0x908480a3906292b140b1b251b051a05184b08490b980b9402130)) = box19941_20_gram134_run96 := by decide +kernel

private theorem box19941_20_gram134_run : box19941_20_gram133_left.bind (run row19941Orientation.signs 109 0x908480a3906292b140b1b251b051a05184b08490b980b9402130b26560b491849084b054a0b380a390625062b051a05184b0b680b6a7928660b48694b05482a3a25350626532a671903184b064b0b680632061203210b6a760b486949384918480a3b0732153a0436052b671a67153415041403184b064b021306120321043bab6a770b460b4a8b3b7a374a380a3b0732153a043605270b1b671a671a34153415041403164b021306120321043bab6a760b4a8b3b7a32153b671a6714351a051a34153414031612043baa2b5a5b4a3b4a1b460b454b143b164b0) = box19941_20_gram134_run96 :=
  run_from_eq row19941Orientation.signs 32 77 0x908480a3906292b140b1b251b051a05184b08490b980b9402130b26560b491849084b054a0b380a390625062b051a05184b0b680b6a7928660b48694b05482a3a25350626532a671903184b064b0b680632061203210b6a760b486949384918480a3b0732153a0436052b671a67153415041403184b064b021306120321043bab6a770b460b4a8b3b7a374a380a3b0732153a043605270b1b671a671a34153415041403164b021306120321043bab6a760b4a8b3b7a32153b671a6714351a051a34153414031612043baa2b5a5b4a3b4a1b460b454b143b164b0 box19941_20_gram134_run0_eq (run_from_eq row19941Orientation.signs 32 45 0x908480a3906292b140b1b251b051a05184b08490b980b9402130b26560b491849084b054a0b380a390625062b051a05184b0b680b6a7928660b48694b05482a3a25350626532a671903184b064b0b680632061203210b6a760b486949384918480a3b0732153a0436052b671a67153415041403184b064b021306120321043bab6a770b460b4a8b3b7a374a380a3b0732153a043605270b1b671 box19941_20_gram134_run32_eq (run_from_eq row19941Orientation.signs 32 13 0x908480a3906292b140b1b251b051a05184b08490b980b9402130b26560b491849084b054a0b380a390625062b051a05184b0b680b6a7928660b48694b05482a3a25350626532a671903184b064b0b680632061203210b6a760b4 box19941_20_gram134_run64_eq (box19941_20_gram134_run96_eq)))

def box19941_20_gram134 : Tree 12 := .close 109 0x908480a3906292b140b1b251b051a05184b08490b980b9402130b26560b491849084b054a0b380a390625062b051a05184b0b680b6a7928660b48694b05482a3a25350626532a671903184b064b0b680632061203210b6a760b486949384918480a3b0732153a0436052b671a67153415041403184b064b021306120321043bab6a770b460b4a8b3b7a374a380a3b0732153a043605270b1b671a671a34153415041403164b021306120321043bab6a760b4a8b3b7a32153b671a6714351a051a34153414031612043baa2b5a5b4a3b4a1b460b454b143b164b0
private theorem box19941_20_gram134_checked : box19941_20_gram134.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram133_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram134_run (by decide +kernel)

private def box19941_20_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram133_right.bind (run row19941Orientation.signs 14 0xb6a7a653b6714351a0519541a3416120a5b4a1b4918454b140b184b0))).map Grid.toRows)
private def box19941_20_gram135_run0 : Option (Grid 12) := box19941_20_gram135_run0Rows.map Grid.ofRows
private theorem box19941_20_gram135_run0_eq : (box19941_20_gram133_right.bind (run row19941Orientation.signs 14 0xb6a7a653b6714351a0519541a3416120a5b4a1b4918454b140b184b0)) = box19941_20_gram135_run0 := by decide +kernel

private theorem box19941_20_gram135_run : box19941_20_gram133_right.bind (run row19941Orientation.signs 14 0xb6a7a653b6714351a0519541a3416120a5b4a1b4918454b140b184b0) = box19941_20_gram135_run0 :=
  box19941_20_gram135_run0_eq

private def box19941_20_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram135_run0 0 0 3 11 (-124681107666681) false).map Grid.toRows)
private def box19941_20_gram135_left : Option (Grid 12) := box19941_20_gram135_leftRows.map Grid.ofRows
private theorem box19941_20_gram135_left_eq : splitChild? row19941Orientation.signs box19941_20_gram135_run0 0 0 3 11 (-124681107666681) false = box19941_20_gram135_left := by decide +kernel

private def box19941_20_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram135_run0 0 0 3 11 (-124681107666681) true).map Grid.toRows)
private def box19941_20_gram135_right : Option (Grid 12) := box19941_20_gram135_rightRows.map Grid.ofRows
private theorem box19941_20_gram135_right_eq : splitChild? row19941Orientation.signs box19941_20_gram135_run0 0 0 3 11 (-124681107666681) true = box19941_20_gram135_right := by decide +kernel

private def box19941_20_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram135_left.bind (run row19941Orientation.signs 32 0x809480a3906292719761726184b0618061b4a0b460b48694918480a39781b671a0519031403184b064b0612043bab6a7a0b460b4a8b380a371838173605250b1b671a3414031a630612043ba93b8a0b460b49184a8b387b381b3b07343b170b1b671b731b031))).map Grid.toRows)
private def box19941_20_gram136_run0 : Option (Grid 12) := box19941_20_gram136_run0Rows.map Grid.ofRows
private theorem box19941_20_gram136_run0_eq : (box19941_20_gram135_left.bind (run row19941Orientation.signs 32 0x809480a3906292719761726184b0618061b4a0b460b48694918480a39781b671a0519031403184b064b0612043bab6a7a0b460b4a8b380a371838173605250b1b671a3414031a630612043ba93b8a0b460b49184a8b387b381b3b07343b170b1b671b731b031)) = box19941_20_gram136_run0 := by decide +kernel

private def box19941_20_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram136_run0.bind (run row19941Orientation.signs 19 0x809480a3906292719761726184b0618061b4a0b460b48694918480a39781b671a05190314031))).map Grid.toRows)
private def box19941_20_gram136_run32 : Option (Grid 12) := box19941_20_gram136_run32Rows.map Grid.ofRows
private theorem box19941_20_gram136_run32_eq : (box19941_20_gram136_run0.bind (run row19941Orientation.signs 19 0x809480a3906292719761726184b0618061b4a0b460b48694918480a39781b671a05190314031)) = box19941_20_gram136_run32 := by decide +kernel

private theorem box19941_20_gram136_run : box19941_20_gram135_left.bind (run row19941Orientation.signs 51 0x809480a3906292719761726184b0618061b4a0b460b48694918480a39781b671a0519031403184b064b0612043bab6a7a0b460b4a8b380a371838173605250b1b671a3414031a630612043ba93b8a0b460b49184a8b387b381b3b07343b170b1b671b731b031) = box19941_20_gram136_run32 :=
  run_from_eq row19941Orientation.signs 32 19 0x809480a3906292719761726184b0618061b4a0b460b48694918480a39781b671a0519031403184b064b0612043bab6a7a0b460b4a8b380a371838173605250b1b671a3414031a630612043ba93b8a0b460b49184a8b387b381b3b07343b170b1b671b731b031 box19941_20_gram136_run0_eq (box19941_20_gram136_run32_eq)

def box19941_20_gram136 : Tree 12 := .close 51 0x809480a3906292719761726184b0618061b4a0b460b48694918480a39781b671a0519031403184b064b0612043bab6a7a0b460b4a8b380a371838173605250b1b671a3414031a630612043ba93b8a0b460b49184a8b387b381b3b07343b170b1b671b731b031
private theorem box19941_20_gram136_checked : box19941_20_gram136.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram135_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram136_run (by decide +kernel)

private def box19941_20_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram135_right.bind (run row19941Orientation.signs 32 0x809480b3b0639062b051403184b063b043b0926560b49564b6a3954350626532b051a34164b063b0b630a630b6a760b4b654a0b380b35062b05164b0b680b730a630652060b4b0545062957164b0b68060b4869464b0b680b6a7869484b064b0b680a6306320b6a78694918480a3605250b19781a05184b064b0a6306320a0b460b480a371838173b073605250b1b671403164b0612043ba60b4a8b387b381b3a0b370b3b073))).map Grid.toRows)
private def box19941_20_gram137_run0 : Option (Grid 12) := box19941_20_gram137_run0Rows.map Grid.ofRows
private theorem box19941_20_gram137_run0_eq : (box19941_20_gram135_right.bind (run row19941Orientation.signs 32 0x809480b3b0639062b051403184b063b043b0926560b49564b6a3954350626532b051a34164b063b0b630a630b6a760b4b654a0b380b35062b05164b0b680b730a630652060b4b0545062957164b0b68060b4869464b0b680b6a7869484b064b0b680a6306320b6a78694918480a3605250b19781a05184b064b0a6306320a0b460b480a371838173b073605250b1b671403164b0612043ba60b4a8b387b381b3a0b370b3b073)) = box19941_20_gram137_run0 := by decide +kernel

private def box19941_20_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram137_run0.bind (run row19941Orientation.signs 32 0x809480b3b0639062b051403184b063b043b0926560b49564b6a3954350626532b051a34164b063b0b630a630b6a760b4b654a0b380b35062b05164b0b680b730a630652060b4b0545062957164b0b68060b4869464b0b680b6a7869484b064b0b680a6306320))).map Grid.toRows)
private def box19941_20_gram137_run32 : Option (Grid 12) := box19941_20_gram137_run32Rows.map Grid.ofRows
private theorem box19941_20_gram137_run32_eq : (box19941_20_gram137_run0.bind (run row19941Orientation.signs 32 0x809480b3b0639062b051403184b063b043b0926560b49564b6a3954350626532b051a34164b063b0b630a630b6a760b4b654a0b380b35062b05164b0b680b730a630652060b4b0545062957164b0b68060b4869464b0b680b6a7869484b064b0b680a6306320)) = box19941_20_gram137_run32 := by decide +kernel

private def box19941_20_gram137_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram137_run32.bind (run row19941Orientation.signs 19 0x809480b3b0639062b051403184b063b043b0926560b49564b6a3954350626532b051a34164b0))).map Grid.toRows)
private def box19941_20_gram137_run64 : Option (Grid 12) := box19941_20_gram137_run64Rows.map Grid.ofRows
private theorem box19941_20_gram137_run64_eq : (box19941_20_gram137_run32.bind (run row19941Orientation.signs 19 0x809480b3b0639062b051403184b063b043b0926560b49564b6a3954350626532b051a34164b0)) = box19941_20_gram137_run64 := by decide +kernel

private theorem box19941_20_gram137_run : box19941_20_gram135_right.bind (run row19941Orientation.signs 83 0x809480b3b0639062b051403184b063b043b0926560b49564b6a3954350626532b051a34164b063b0b630a630b6a760b4b654a0b380b35062b05164b0b680b730a630652060b4b0545062957164b0b68060b4869464b0b680b6a7869484b064b0b680a6306320b6a78694918480a3605250b19781a05184b064b0a6306320a0b460b480a371838173b073605250b1b671403164b0612043ba60b4a8b387b381b3a0b370b3b073) = box19941_20_gram137_run64 :=
  run_from_eq row19941Orientation.signs 32 51 0x809480b3b0639062b051403184b063b043b0926560b49564b6a3954350626532b051a34164b063b0b630a630b6a760b4b654a0b380b35062b05164b0b680b730a630652060b4b0545062957164b0b68060b4869464b0b680b6a7869484b064b0b680a6306320b6a78694918480a3605250b19781a05184b064b0a6306320a0b460b480a371838173b073605250b1b671403164b0612043ba60b4a8b387b381b3a0b370b3b073 box19941_20_gram137_run0_eq (run_from_eq row19941Orientation.signs 32 19 0x809480b3b0639062b051403184b063b043b0926560b49564b6a3954350626532b051a34164b063b0b630a630b6a760b4b654a0b380b35062b05164b0b680b730a630652060b4b0545062957164b0b68060b4869464b0b680b6a7869484b064b0b680a6306320 box19941_20_gram137_run32_eq (box19941_20_gram137_run64_eq))

def box19941_20_gram137 : Tree 12 := .close 83 0x809480b3b0639062b051403184b063b043b0926560b49564b6a3954350626532b051a34164b063b0b630a630b6a760b4b654a0b380b35062b05164b0b680b730a630652060b4b0545062957164b0b68060b4869464b0b680b6a7869484b064b0b680a6306320b6a78694918480a3605250b19781a05184b064b0a6306320a0b460b480a371838173b073605250b1b671403164b0612043ba60b4a8b387b381b3a0b370b3b073
private theorem box19941_20_gram137_checked : box19941_20_gram137.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram135_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram137_run (by decide +kernel)

def box19941_20_gram135 : Tree 12 := .split 14 0xb6a7a653b6714351a0519541a3416120a5b4a1b4918454b140b184b0 3 11 (-124681107666681) box19941_20_gram136 box19941_20_gram137
private theorem box19941_20_gram135_checked : box19941_20_gram135.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram133_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram135_run box19941_20_gram135_left_eq box19941_20_gram135_right_eq box19941_20_gram136_checked box19941_20_gram137_checked

def box19941_20_gram133 : Tree 12 := .split 23 0x6052653250b14031632043bab0736052653270b1b671435163206120b073b652605254b170b150b1b251b051b731 4 11 (35859546445316) box19941_20_gram134 box19941_20_gram135
private theorem box19941_20_gram133_checked : box19941_20_gram133.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram132_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram133_run box19941_20_gram133_left_eq box19941_20_gram133_right_eq box19941_20_gram134_checked box19941_20_gram135_checked

private def box19941_20_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram132_right.bind (run row19941Orientation.signs 32 0x86949184b65480a35062653263b1b051a05184b064b0618060b48694b654b6a780a35062653263b1b051a05184b064b06180a63060b48694b654a0b35062653263b1b05164b0618060b48694b6545062653263b164b06180b6a760b4869464b0a630b6a760b48173b67184b064b0a6306120b6a760b480a364b0a6306320b6a7a0b36052a632a0b150b1b671a671a05140316320612043baa8b3a1b387a37183b073a253a24360526532a5b150b17081a34142316320a5b4a1b4a1b381b3b073605254b143b150b1b051b731))).map Grid.toRows)
private def box19941_20_gram138_run0 : Option (Grid 12) := box19941_20_gram138_run0Rows.map Grid.ofRows
private theorem box19941_20_gram138_run0_eq : (box19941_20_gram132_right.bind (run row19941Orientation.signs 32 0x86949184b65480a35062653263b1b051a05184b064b0618060b48694b654b6a780a35062653263b1b051a05184b064b06180a63060b48694b654a0b35062653263b1b05164b0618060b48694b6545062653263b164b06180b6a760b4869464b0a630b6a760b48173b67184b064b0a6306120b6a760b480a364b0a6306320b6a7a0b36052a632a0b150b1b671a671a05140316320612043baa8b3a1b387a37183b073a253a24360526532a5b150b17081a34142316320a5b4a1b4a1b381b3b073605254b143b150b1b051b731)) = box19941_20_gram138_run0 := by decide +kernel

private def box19941_20_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram138_run0.bind (run row19941Orientation.signs 32 0x86949184b65480a35062653263b1b051a05184b064b0618060b48694b654b6a780a35062653263b1b051a05184b064b06180a63060b48694b654a0b35062653263b1b05164b0618060b48694b6545062653263b164b06180b6a760b4869464b0a630b6a760b48173b67184b064b0a6306120b6a760b480a364b0a6306320b6a7a0b36052a632a0b150b1b671))).map Grid.toRows)
private def box19941_20_gram138_run32 : Option (Grid 12) := box19941_20_gram138_run32Rows.map Grid.ofRows
private theorem box19941_20_gram138_run32_eq : (box19941_20_gram138_run0.bind (run row19941Orientation.signs 32 0x86949184b65480a35062653263b1b051a05184b064b0618060b48694b654b6a780a35062653263b1b051a05184b064b06180a63060b48694b654a0b35062653263b1b05164b0618060b48694b6545062653263b164b06180b6a760b4869464b0a630b6a760b48173b67184b064b0a6306120b6a760b480a364b0a6306320b6a7a0b36052a632a0b150b1b671)) = box19941_20_gram138_run32 := by decide +kernel

private def box19941_20_gram138_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram138_run32.bind (run row19941Orientation.signs 32 0x86949184b65480a35062653263b1b051a05184b064b0618060b48694b654b6a780a35062653263b1b051a05184b064b06180a63060b48694b654a0b35062653263b1b05164b0618060b48694))).map Grid.toRows)
private def box19941_20_gram138_run64 : Option (Grid 12) := box19941_20_gram138_run64Rows.map Grid.ofRows
private theorem box19941_20_gram138_run64_eq : (box19941_20_gram138_run32.bind (run row19941Orientation.signs 32 0x86949184b65480a35062653263b1b051a05184b064b0618060b48694b654b6a780a35062653263b1b051a05184b064b06180a63060b48694b654a0b35062653263b1b05164b0618060b48694)) = box19941_20_gram138_run64 := by decide +kernel

private def box19941_20_gram138_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram138_run64.bind (run row19941Orientation.signs 6 0x86949184b65480a350626532))).map Grid.toRows)
private def box19941_20_gram138_run96 : Option (Grid 12) := box19941_20_gram138_run96Rows.map Grid.ofRows
private theorem box19941_20_gram138_run96_eq : (box19941_20_gram138_run64.bind (run row19941Orientation.signs 6 0x86949184b65480a350626532)) = box19941_20_gram138_run96 := by decide +kernel

private theorem box19941_20_gram138_run : box19941_20_gram132_right.bind (run row19941Orientation.signs 102 0x86949184b65480a35062653263b1b051a05184b064b0618060b48694b654b6a780a35062653263b1b051a05184b064b06180a63060b48694b654a0b35062653263b1b05164b0618060b48694b6545062653263b164b06180b6a760b4869464b0a630b6a760b48173b67184b064b0a6306120b6a760b480a364b0a6306320b6a7a0b36052a632a0b150b1b671a671a05140316320612043baa8b3a1b387a37183b073a253a24360526532a5b150b17081a34142316320a5b4a1b4a1b381b3b073605254b143b150b1b051b731) = box19941_20_gram138_run96 :=
  run_from_eq row19941Orientation.signs 32 70 0x86949184b65480a35062653263b1b051a05184b064b0618060b48694b654b6a780a35062653263b1b051a05184b064b06180a63060b48694b654a0b35062653263b1b05164b0618060b48694b6545062653263b164b06180b6a760b4869464b0a630b6a760b48173b67184b064b0a6306120b6a760b480a364b0a6306320b6a7a0b36052a632a0b150b1b671a671a05140316320612043baa8b3a1b387a37183b073a253a24360526532a5b150b17081a34142316320a5b4a1b4a1b381b3b073605254b143b150b1b051b731 box19941_20_gram138_run0_eq (run_from_eq row19941Orientation.signs 32 38 0x86949184b65480a35062653263b1b051a05184b064b0618060b48694b654b6a780a35062653263b1b051a05184b064b06180a63060b48694b654a0b35062653263b1b05164b0618060b48694b6545062653263b164b06180b6a760b4869464b0a630b6a760b48173b67184b064b0a6306120b6a760b480a364b0a6306320b6a7a0b36052a632a0b150b1b671 box19941_20_gram138_run32_eq (run_from_eq row19941Orientation.signs 32 6 0x86949184b65480a35062653263b1b051a05184b064b0618060b48694b654b6a780a35062653263b1b051a05184b064b06180a63060b48694b654a0b35062653263b1b05164b0618060b48694 box19941_20_gram138_run64_eq (box19941_20_gram138_run96_eq)))

private def box19941_20_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram138_run96 0 0 4 11 (35859546445316) false).map Grid.toRows)
private def box19941_20_gram138_left : Option (Grid 12) := box19941_20_gram138_leftRows.map Grid.ofRows
private theorem box19941_20_gram138_left_eq : splitChild? row19941Orientation.signs box19941_20_gram138_run96 0 0 4 11 (35859546445316) false = box19941_20_gram138_left := by decide +kernel

private def box19941_20_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram138_run96 0 0 4 11 (35859546445316) true).map Grid.toRows)
private def box19941_20_gram138_right : Option (Grid 12) := box19941_20_gram138_rightRows.map Grid.ofRows
private theorem box19941_20_gram138_right_eq : splitChild? row19941Orientation.signs box19941_20_gram138_run96 0 0 4 11 (35859546445316) true = box19941_20_gram138_right := by decide +kernel

private def box19941_20_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram138_left.bind (run row19941Orientation.signs 30 0x907474a370a3a063906260526532927197617261a34190415041403163b0618074ba43baa1b461b460b486949184b65454b143b19781b05184b064b0))).map Grid.toRows)
private def box19941_20_gram139_run0 : Option (Grid 12) := box19941_20_gram139_run0Rows.map Grid.ofRows
private theorem box19941_20_gram139_run0_eq : (box19941_20_gram138_left.bind (run row19941Orientation.signs 30 0x907474a370a3a063906260526532927197617261a34190415041403163b0618074ba43baa1b461b460b486949184b65454b143b19781b05184b064b0)) = box19941_20_gram139_run0 := by decide +kernel

private theorem box19941_20_gram139_run : box19941_20_gram138_left.bind (run row19941Orientation.signs 30 0x907474a370a3a063906260526532927197617261a34190415041403163b0618074ba43baa1b461b460b486949184b65454b143b19781b05184b064b0) = box19941_20_gram139_run0 :=
  box19941_20_gram139_run0_eq

def box19941_20_gram139 : Tree 12 := .close 30 0x907474a370a3a063906260526532927197617261a34190415041403163b0618074ba43baa1b461b460b486949184b65454b143b19781b05184b064b0
private theorem box19941_20_gram139_checked : box19941_20_gram139.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram138_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram139_run (by decide +kernel)

private def box19941_20_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram138_right.bind (run row19941Orientation.signs 32 0x809480a3a0639062605250b1927197617261a051a3419041403184b063b0618043baa5b4a1b461b460b486949184b654a8b381b380a3b073653254b163b19781b051a051b34184b064b06180))).map Grid.toRows)
private def box19941_20_gram140_run0 : Option (Grid 12) := box19941_20_gram140_run0Rows.map Grid.ofRows
private theorem box19941_20_gram140_run0_eq : (box19941_20_gram138_right.bind (run row19941Orientation.signs 32 0x809480a3a0639062605250b1927197617261a051a3419041403184b063b0618043baa5b4a1b461b460b486949184b654a8b381b380a3b073653254b163b19781b051a051b34184b064b06180)) = box19941_20_gram140_run0 := by decide +kernel

private def box19941_20_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram140_run0.bind (run row19941Orientation.signs 6 0x809480a3a0639062605250b1))).map Grid.toRows)
private def box19941_20_gram140_run32 : Option (Grid 12) := box19941_20_gram140_run32Rows.map Grid.ofRows
private theorem box19941_20_gram140_run32_eq : (box19941_20_gram140_run0.bind (run row19941Orientation.signs 6 0x809480a3a0639062605250b1)) = box19941_20_gram140_run32 := by decide +kernel

private theorem box19941_20_gram140_run : box19941_20_gram138_right.bind (run row19941Orientation.signs 38 0x809480a3a0639062605250b1927197617261a051a3419041403184b063b0618043baa5b4a1b461b460b486949184b654a8b381b380a3b073653254b163b19781b051a051b34184b064b06180) = box19941_20_gram140_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x809480a3a0639062605250b1927197617261a051a3419041403184b063b0618043baa5b4a1b461b460b486949184b654a8b381b380a3b073653254b163b19781b051a051b34184b064b06180 box19941_20_gram140_run0_eq (box19941_20_gram140_run32_eq)

def box19941_20_gram140 : Tree 12 := .close 38 0x809480a3a0639062605250b1927197617261a051a3419041403184b063b0618043baa5b4a1b461b460b486949184b654a8b381b380a3b073653254b163b19781b051a051b34184b064b06180
private theorem box19941_20_gram140_checked : box19941_20_gram140.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram138_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram140_run (by decide +kernel)

def box19941_20_gram138 : Tree 12 := .split 102 0x86949184b65480a35062653263b1b051a05184b064b0618060b48694b654b6a780a35062653263b1b051a05184b064b06180a63060b48694b654a0b35062653263b1b05164b0618060b48694b6545062653263b164b06180b6a760b4869464b0a630b6a760b48173b67184b064b0a6306120b6a760b480a364b0a6306320b6a7a0b36052a632a0b150b1b671a671a05140316320612043baa8b3a1b387a37183b073a253a24360526532a5b150b17081a34142316320a5b4a1b4a1b381b3b073605254b143b150b1b051b731 4 11 (35859546445316) box19941_20_gram139 box19941_20_gram140
private theorem box19941_20_gram138_checked : box19941_20_gram138.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram132_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram138_run box19941_20_gram138_left_eq box19941_20_gram138_right_eq box19941_20_gram139_checked box19941_20_gram140_checked

def box19941_20_gram132 : Tree 12 := .split 5 0x8173b073708187b381b3 1 11 (81674856769580) box19941_20_gram133 box19941_20_gram138
private theorem box19941_20_gram132_checked : box19941_20_gram132.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram130_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram132_run box19941_20_gram132_left_eq box19941_20_gram132_right_eq box19941_20_gram133_checked box19941_20_gram138_checked

def box19941_20_gram130 : Tree 12 := .split 0 0x0 3 11 (-133325875820583) box19941_20_gram131 box19941_20_gram132
theorem box19941_20_gram130_checked : box19941_20_gram130.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram129_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram130_run box19941_20_gram130_left_eq box19941_20_gram130_right_eq box19941_20_gram131_checked box19941_20_gram132_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
