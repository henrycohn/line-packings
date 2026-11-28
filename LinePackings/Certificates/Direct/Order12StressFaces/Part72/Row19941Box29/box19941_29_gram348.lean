module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.Bounds

/-! # Gram checks for row 19941 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_29_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram336_right.bind (run row19941Orientation.signs 9 0x65716120605250b16571b073708187b381b3))).map Grid.toRows)
private def box19941_29_gram348_run0 : Option (Grid 12) := box19941_29_gram348_run0Rows.map Grid.ofRows
private theorem box19941_29_gram348_run0_eq : (box19941_29_gram336_right.bind (run row19941Orientation.signs 9 0x65716120605250b16571b073708187b381b3)) = box19941_29_gram348_run0 := by decide +kernel

private theorem box19941_29_gram348_run : box19941_29_gram336_right.bind (run row19941Orientation.signs 9 0x65716120605250b16571b073708187b381b3) = box19941_29_gram348_run0 :=
  box19941_29_gram348_run0_eq

private def box19941_29_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram348_run0 0 0 4 11 (63077555366089) false).map Grid.toRows)
private def box19941_29_gram348_left : Option (Grid 12) := box19941_29_gram348_leftRows.map Grid.ofRows
private theorem box19941_29_gram348_left_eq : splitChild? row19941Orientation.signs box19941_29_gram348_run0 0 0 4 11 (63077555366089) false = box19941_29_gram348_left := by decide +kernel

private def box19941_29_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram348_run0 0 0 4 11 (63077555366089) true).map Grid.toRows)
private def box19941_29_gram348_right : Option (Grid 12) := box19941_29_gram348_rightRows.map Grid.ofRows
private theorem box19941_29_gram348_right_eq : splitChild? row19941Orientation.signs box19941_29_gram348_run0 0 0 4 11 (63077555366089) true = box19941_29_gram348_right := by decide +kernel

private def box19941_29_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram348_left.bind (run row19941Orientation.signs 28 0xb6a770b421536152a6326532b730a6307430213063203210b0a3a253215360526532a3415041403163204351a051534143baa5b4a1b454b1))).map Grid.toRows)
private def box19941_29_gram349_run0 : Option (Grid 12) := box19941_29_gram349_run0Rows.map Grid.ofRows
private theorem box19941_29_gram349_run0_eq : (box19941_29_gram348_left.bind (run row19941Orientation.signs 28 0xb6a770b421536152a6326532b730a6307430213063203210b0a3a253215360526532a3415041403163204351a051534143baa5b4a1b454b1)) = box19941_29_gram349_run0 := by decide +kernel

private theorem box19941_29_gram349_run : box19941_29_gram348_left.bind (run row19941Orientation.signs 28 0xb6a770b421536152a6326532b730a6307430213063203210b0a3a253215360526532a3415041403163204351a051534143baa5b4a1b454b1) = box19941_29_gram349_run0 :=
  box19941_29_gram349_run0_eq

private def box19941_29_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram349_run0 0 0 1 11 (91202914284630) false).map Grid.toRows)
private def box19941_29_gram349_left : Option (Grid 12) := box19941_29_gram349_leftRows.map Grid.ofRows
private theorem box19941_29_gram349_left_eq : splitChild? row19941Orientation.signs box19941_29_gram349_run0 0 0 1 11 (91202914284630) false = box19941_29_gram349_left := by decide +kernel

private def box19941_29_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram349_run0 0 0 1 11 (91202914284630) true).map Grid.toRows)
private def box19941_29_gram349_right : Option (Grid 12) := box19941_29_gram349_rightRows.map Grid.ofRows
private theorem box19941_29_gram349_right_eq : splitChild? row19941Orientation.signs box19941_29_gram349_run0 0 0 1 11 (91202914284630) true = box19941_29_gram349_right := by decide +kernel

private def box19941_29_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram349_left.bind (run row19941Orientation.signs 32 0xb6a161b0b6a0b640b630a630632061b4a0b460b461536052653250b140b1b671b03164b0b730632061203210a1b470b32153b0436052603243b150b1b671b05121303210))).map Grid.toRows)
private def box19941_29_gram350_run0 : Option (Grid 12) := box19941_29_gram350_run0Rows.map Grid.ofRows
private theorem box19941_29_gram350_run0_eq : (box19941_29_gram349_left.bind (run row19941Orientation.signs 32 0xb6a161b0b6a0b640b630a630632061b4a0b460b461536052653250b140b1b671b03164b0b730632061203210a1b470b32153b0436052603243b150b1b671b05121303210)) = box19941_29_gram350_run0 := by decide +kernel

private def box19941_29_gram350_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram350_run0.bind (run row19941Orientation.signs 2 0xb6a161b0))).map Grid.toRows)
private def box19941_29_gram350_run32 : Option (Grid 12) := box19941_29_gram350_run32Rows.map Grid.ofRows
private theorem box19941_29_gram350_run32_eq : (box19941_29_gram350_run0.bind (run row19941Orientation.signs 2 0xb6a161b0)) = box19941_29_gram350_run32 := by decide +kernel

private theorem box19941_29_gram350_run : box19941_29_gram349_left.bind (run row19941Orientation.signs 34 0xb6a161b0b6a0b640b630a630632061b4a0b460b461536052653250b140b1b671b03164b0b730632061203210a1b470b32153b0436052603243b150b1b671b05121303210) = box19941_29_gram350_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0xb6a161b0b6a0b640b630a630632061b4a0b460b461536052653250b140b1b671b03164b0b730632061203210a1b470b32153b0436052603243b150b1b671b05121303210 box19941_29_gram350_run0_eq (box19941_29_gram350_run32_eq)

def box19941_29_gram350 : Tree 12 := .close 34 0xb6a161b0b6a0b640b630a630632061b4a0b460b461536052653250b140b1b671b03164b0b730632061203210a1b470b32153b0436052603243b150b1b671b05121303210
private theorem box19941_29_gram350_checked : box19941_29_gram350.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram349_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram350_run (by decide +kernel)

private def box19941_29_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram349_right.bind (run row19941Orientation.signs 32 0x653265a163a1a651a351534163206120321054ba61baa1b521b560b4a5b3b653b253615353626052b63265325031213063203210b6a721b5b253536260525341504164b0a63021306320321021b5a1b460b4a0b3b25354b1b671b251b051b73121303210))).map Grid.toRows)
private def box19941_29_gram351_run0 : Option (Grid 12) := box19941_29_gram351_run0Rows.map Grid.ofRows
private theorem box19941_29_gram351_run0_eq : (box19941_29_gram349_right.bind (run row19941Orientation.signs 32 0x653265a163a1a651a351534163206120321054ba61baa1b521b560b4a5b3b653b253615353626052b63265325031213063203210b6a721b5b253536260525341504164b0a63021306320321021b5a1b460b4a0b3b25354b1b671b251b051b73121303210)) = box19941_29_gram351_run0 := by decide +kernel

private def box19941_29_gram351_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram351_run0.bind (run row19941Orientation.signs 18 0x653265a163a1a651a351534163206120321054ba61baa1b521b560b4a5b3b653b2536153))).map Grid.toRows)
private def box19941_29_gram351_run32 : Option (Grid 12) := box19941_29_gram351_run32Rows.map Grid.ofRows
private theorem box19941_29_gram351_run32_eq : (box19941_29_gram351_run0.bind (run row19941Orientation.signs 18 0x653265a163a1a651a351534163206120321054ba61baa1b521b560b4a5b3b653b2536153)) = box19941_29_gram351_run32 := by decide +kernel

private theorem box19941_29_gram351_run : box19941_29_gram349_right.bind (run row19941Orientation.signs 50 0x653265a163a1a651a351534163206120321054ba61baa1b521b560b4a5b3b653b253615353626052b63265325031213063203210b6a721b5b253536260525341504164b0a63021306320321021b5a1b460b4a0b3b25354b1b671b251b051b73121303210) = box19941_29_gram351_run32 :=
  run_from_eq row19941Orientation.signs 32 18 0x653265a163a1a651a351534163206120321054ba61baa1b521b560b4a5b3b653b253615353626052b63265325031213063203210b6a721b5b253536260525341504164b0a63021306320321021b5a1b460b4a0b3b25354b1b671b251b051b73121303210 box19941_29_gram351_run0_eq (box19941_29_gram351_run32_eq)

def box19941_29_gram351 : Tree 12 := .close 50 0x653265a163a1a651a351534163206120321054ba61baa1b521b560b4a5b3b653b253615353626052b63265325031213063203210b6a721b5b253536260525341504164b0a63021306320321021b5a1b460b4a0b3b25354b1b671b251b051b73121303210
private theorem box19941_29_gram351_checked : box19941_29_gram351.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram349_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram351_run (by decide +kernel)

def box19941_29_gram349 : Tree 12 := .split 28 0xb6a770b421536152a6326532b730a6307430213063203210b0a3a253215360526532a3415041403163204351a051534143baa5b4a1b454b1 1 11 (91202914284630) box19941_29_gram350 box19941_29_gram351
private theorem box19941_29_gram349_checked : box19941_29_gram349.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram348_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram349_run box19941_29_gram349_left_eq box19941_29_gram349_right_eq box19941_29_gram350_checked box19941_29_gram351_checked

private def box19941_29_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram348_right.bind (run row19941Orientation.signs 9 0x213032102153321021536052534143ba54b1))).map Grid.toRows)
private def box19941_29_gram352_run0 : Option (Grid 12) := box19941_29_gram352_run0Rows.map Grid.ofRows
private theorem box19941_29_gram352_run0_eq : (box19941_29_gram348_right.bind (run row19941Orientation.signs 9 0x213032102153321021536052534143ba54b1)) = box19941_29_gram352_run0 := by decide +kernel

private theorem box19941_29_gram352_run : box19941_29_gram348_right.bind (run row19941Orientation.signs 9 0x213032102153321021536052534143ba54b1) = box19941_29_gram352_run0 :=
  box19941_29_gram352_run0_eq

private def box19941_29_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram352_run0 0 0 1 11 (91202914284630) false).map Grid.toRows)
private def box19941_29_gram352_left : Option (Grid 12) := box19941_29_gram352_leftRows.map Grid.ofRows
private theorem box19941_29_gram352_left_eq : splitChild? row19941Orientation.signs box19941_29_gram352_run0 0 0 1 11 (91202914284630) false = box19941_29_gram352_left := by decide +kernel

private def box19941_29_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram352_run0 0 0 1 11 (91202914284630) true).map Grid.toRows)
private def box19941_29_gram352_right : Option (Grid 12) := box19941_29_gram352_rightRows.map Grid.ofRows
private theorem box19941_29_gram352_right_eq : splitChild? row19941Orientation.signs box19941_29_gram352_run0 0 0 1 11 (91202914284630) true = box19941_29_gram352_right := by decide +kernel

private def box19941_29_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram352_left.bind (run row19941Orientation.signs 8 0xa3414351703171baa5b4a1b454b1b051))).map Grid.toRows)
private def box19941_29_gram353_run0 : Option (Grid 12) := box19941_29_gram353_run0Rows.map Grid.ofRows
private theorem box19941_29_gram353_run0_eq : (box19941_29_gram352_left.bind (run row19941Orientation.signs 8 0xa3414351703171baa5b4a1b454b1b051)) = box19941_29_gram353_run0 := by decide +kernel

private theorem box19941_29_gram353_run : box19941_29_gram352_left.bind (run row19941Orientation.signs 8 0xa3414351703171baa5b4a1b454b1b051) = box19941_29_gram353_run0 :=
  box19941_29_gram353_run0_eq

private def box19941_29_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram353_run0 0 0 3 11 (-102453057852049) false).map Grid.toRows)
private def box19941_29_gram353_left : Option (Grid 12) := box19941_29_gram353_leftRows.map Grid.ofRows
private theorem box19941_29_gram353_left_eq : splitChild? row19941Orientation.signs box19941_29_gram353_run0 0 0 3 11 (-102453057852049) false = box19941_29_gram353_left := by decide +kernel

private def box19941_29_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram353_run0 0 0 3 11 (-102453057852049) true).map Grid.toRows)
private def box19941_29_gram353_right : Option (Grid 12) := box19941_29_gram353_rightRows.map Grid.ofRows
private theorem box19941_29_gram353_right_eq : splitChild? row19941Orientation.signs box19941_29_gram353_run0 0 0 3 11 (-102453057852049) true = box19941_29_gram353_right := by decide +kernel

private def box19941_29_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram353_left.bind (run row19941Orientation.signs 30 0x60b42153b6716120321060b42153b671213061203210b6a72153a630213063203210a05121536052653250b140b1534143bab073a3b1b73163203210))).map Grid.toRows)
private def box19941_29_gram354_run0 : Option (Grid 12) := box19941_29_gram354_run0Rows.map Grid.ofRows
private theorem box19941_29_gram354_run0_eq : (box19941_29_gram353_left.bind (run row19941Orientation.signs 30 0x60b42153b6716120321060b42153b671213061203210b6a72153a630213063203210a05121536052653250b140b1534143bab073a3b1b73163203210)) = box19941_29_gram354_run0 := by decide +kernel

private theorem box19941_29_gram354_run : box19941_29_gram353_left.bind (run row19941Orientation.signs 30 0x60b42153b6716120321060b42153b671213061203210b6a72153a630213063203210a05121536052653250b140b1534143bab073a3b1b73163203210) = box19941_29_gram354_run0 :=
  box19941_29_gram354_run0_eq

private def box19941_29_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram354_run0 0 0 4 11 (68702627149797) false).map Grid.toRows)
private def box19941_29_gram354_left : Option (Grid 12) := box19941_29_gram354_leftRows.map Grid.ofRows
private theorem box19941_29_gram354_left_eq : splitChild? row19941Orientation.signs box19941_29_gram354_run0 0 0 4 11 (68702627149797) false = box19941_29_gram354_left := by decide +kernel

private def box19941_29_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram354_run0 0 0 4 11 (68702627149797) true).map Grid.toRows)
private def box19941_29_gram354_right : Option (Grid 12) := box19941_29_gram354_rightRows.map Grid.ofRows
private theorem box19941_29_gram354_right_eq : splitChild? row19941Orientation.signs box19941_29_gram354_run0 0 0 4 11 (68702627149797) true = box19941_29_gram354_right := by decide +kernel

private def box19941_29_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram354_left.bind (run row19941Orientation.signs 32 0xb064b6a36052653250b140b1b671b03164b063b061b0b6806370b730b6a760b4869484b380b3b043a3b143b1b67143517031403164b0a630612043ba71bab6a7a1b460b454b140b1b671a6302130632061203210))).map Grid.toRows)
private def box19941_29_gram355_run0 : Option (Grid 12) := box19941_29_gram355_run0Rows.map Grid.ofRows
private theorem box19941_29_gram355_run0_eq : (box19941_29_gram354_left.bind (run row19941Orientation.signs 32 0xb064b6a36052653250b140b1b671b03164b063b061b0b6806370b730b6a760b4869484b380b3b043a3b143b1b67143517031403164b0a630612043ba71bab6a7a1b460b454b140b1b671a6302130632061203210)) = box19941_29_gram355_run0 := by decide +kernel

private def box19941_29_gram355_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram355_run0.bind (run row19941Orientation.signs 10 0xb064b6a36052653250b140b1b671b03164b063b0))).map Grid.toRows)
private def box19941_29_gram355_run32 : Option (Grid 12) := box19941_29_gram355_run32Rows.map Grid.ofRows
private theorem box19941_29_gram355_run32_eq : (box19941_29_gram355_run0.bind (run row19941Orientation.signs 10 0xb064b6a36052653250b140b1b671b03164b063b0)) = box19941_29_gram355_run32 := by decide +kernel

private theorem box19941_29_gram355_run : box19941_29_gram354_left.bind (run row19941Orientation.signs 42 0xb064b6a36052653250b140b1b671b03164b063b061b0b6806370b730b6a760b4869484b380b3b043a3b143b1b67143517031403164b0a630612043ba71bab6a7a1b460b454b140b1b671a6302130632061203210) = box19941_29_gram355_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0xb064b6a36052653250b140b1b671b03164b063b061b0b6806370b730b6a760b4869484b380b3b043a3b143b1b67143517031403164b0a630612043ba71bab6a7a1b460b454b140b1b671a6302130632061203210 box19941_29_gram355_run0_eq (box19941_29_gram355_run32_eq)

def box19941_29_gram355 : Tree 12 := .close 42 0xb064b6a36052653250b140b1b671b03164b063b061b0b6806370b730b6a760b4869484b380b3b043a3b143b1b67143517031403164b0a630612043ba71bab6a7a1b460b454b140b1b671a6302130632061203210
private theorem box19941_29_gram355_checked : box19941_29_gram355.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram354_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram355_run (by decide +kernel)

private def box19941_29_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram354_right.bind (run row19941Orientation.signs 15 0x536253b15341321021b5b25343b1b251534143ba2153a3b1534143baa1b4))).map Grid.toRows)
private def box19941_29_gram356_run0 : Option (Grid 12) := box19941_29_gram356_run0Rows.map Grid.ofRows
private theorem box19941_29_gram356_run0_eq : (box19941_29_gram354_right.bind (run row19941Orientation.signs 15 0x536253b15341321021b5b25343b1b251534143ba2153a3b1534143baa1b4)) = box19941_29_gram356_run0 := by decide +kernel

private theorem box19941_29_gram356_run : box19941_29_gram354_right.bind (run row19941Orientation.signs 15 0x536253b15341321021b5b25343b1b251534143ba2153a3b1534143baa1b4) = box19941_29_gram356_run0 :=
  box19941_29_gram356_run0_eq

def box19941_29_gram356 : Tree 12 := .close 15 0x536253b15341321021b5b25343b1b251534143ba2153a3b1534143baa1b4
private theorem box19941_29_gram356_checked : box19941_29_gram356.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram354_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram356_run (by decide +kernel)

def box19941_29_gram354 : Tree 12 := .split 30 0x60b42153b6716120321060b42153b671213061203210b6a72153a630213063203210a05121536052653250b140b1534143bab073a3b1b73163203210 4 11 (68702627149797) box19941_29_gram355 box19941_29_gram356
private theorem box19941_29_gram354_checked : box19941_29_gram354.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram353_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram354_run box19941_29_gram354_left_eq box19941_29_gram354_right_eq box19941_29_gram355_checked box19941_29_gram356_checked

private def box19941_29_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram353_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_29_gram357_run0 : Option (Grid 12) := box19941_29_gram357_run0Rows.map Grid.ofRows
private theorem box19941_29_gram357_run0_eq : (box19941_29_gram353_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_29_gram357_run0 := by decide +kernel

private theorem box19941_29_gram357_run : box19941_29_gram353_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_29_gram357_run0 :=
  box19941_29_gram357_run0_eq

def box19941_29_gram357 : Tree 12 := .close 1 0xb031
private theorem box19941_29_gram357_checked : box19941_29_gram357.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram353_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram357_run (by decide +kernel)

def box19941_29_gram353 : Tree 12 := .split 8 0xa3414351703171baa5b4a1b454b1b051 3 11 (-102453057852049) box19941_29_gram354 box19941_29_gram357
private theorem box19941_29_gram353_checked : box19941_29_gram353.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram352_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram353_run box19941_29_gram353_left_eq box19941_29_gram353_right_eq box19941_29_gram354_checked box19941_29_gram357_checked

private def box19941_29_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram352_right.bind (run row19941Orientation.signs 32 0xa36263b063203210b6a7a2b3a653b25321535362b6326532b671b251b0515031213063206120321021b5b253a25353622130321021b5b253b25121303210215321303210a3b42153435153416052653254b150b1b73163203210))).map Grid.toRows)
private def box19941_29_gram358_run0 : Option (Grid 12) := box19941_29_gram358_run0Rows.map Grid.ofRows
private theorem box19941_29_gram358_run0_eq : (box19941_29_gram352_right.bind (run row19941Orientation.signs 32 0xa36263b063203210b6a7a2b3a653b25321535362b6326532b671b251b0515031213063206120321021b5b253a25353622130321021b5b253b25121303210215321303210a3b42153435153416052653254b150b1b73163203210)) = box19941_29_gram358_run0 := by decide +kernel

private def box19941_29_gram358_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram358_run0.bind (run row19941Orientation.signs 13 0xa36263b063203210b6a7a2b3a653b25321535362b6326532b671))).map Grid.toRows)
private def box19941_29_gram358_run32 : Option (Grid 12) := box19941_29_gram358_run32Rows.map Grid.ofRows
private theorem box19941_29_gram358_run32_eq : (box19941_29_gram358_run0.bind (run row19941Orientation.signs 13 0xa36263b063203210b6a7a2b3a653b25321535362b6326532b671)) = box19941_29_gram358_run32 := by decide +kernel

private theorem box19941_29_gram358_run : box19941_29_gram352_right.bind (run row19941Orientation.signs 45 0xa36263b063203210b6a7a2b3a653b25321535362b6326532b671b251b0515031213063206120321021b5b253a25353622130321021b5b253b25121303210215321303210a3b42153435153416052653254b150b1b73163203210) = box19941_29_gram358_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0xa36263b063203210b6a7a2b3a653b25321535362b6326532b671b251b0515031213063206120321021b5b253a25353622130321021b5b253b25121303210215321303210a3b42153435153416052653254b150b1b73163203210 box19941_29_gram358_run0_eq (box19941_29_gram358_run32_eq)

def box19941_29_gram358 : Tree 12 := .close 45 0xa36263b063203210b6a7a2b3a653b25321535362b6326532b671b251b0515031213063206120321021b5b253a25353622130321021b5b253b25121303210215321303210a3b42153435153416052653254b150b1b73163203210
private theorem box19941_29_gram358_checked : box19941_29_gram358.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram352_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram358_run (by decide +kernel)

def box19941_29_gram352 : Tree 12 := .split 9 0x213032102153321021536052534143ba54b1 1 11 (91202914284630) box19941_29_gram353 box19941_29_gram358
private theorem box19941_29_gram352_checked : box19941_29_gram352.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram348_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram352_run box19941_29_gram352_left_eq box19941_29_gram352_right_eq box19941_29_gram353_checked box19941_29_gram358_checked

def box19941_29_gram348 : Tree 12 := .split 9 0x65716120605250b16571b073708187b381b3 4 11 (63077555366089) box19941_29_gram349 box19941_29_gram352
theorem box19941_29_gram348_checked : box19941_29_gram348.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram336_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram348_run box19941_29_gram348_left_eq box19941_29_gram348_right_eq box19941_29_gram349_checked box19941_29_gram352_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
