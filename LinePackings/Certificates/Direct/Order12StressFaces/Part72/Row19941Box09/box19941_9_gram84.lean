module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box09.Bounds

/-! # Gram checks for row 19941 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_9_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram83_left.bind (run row19941Orientation.signs 1 0xb341))).map Grid.toRows)
private def box19941_9_gram84_run0 : Option (Grid 12) := box19941_9_gram84_run0Rows.map Grid.ofRows
private theorem box19941_9_gram84_run0_eq : (box19941_9_gram83_left.bind (run row19941Orientation.signs 1 0xb341)) = box19941_9_gram84_run0 := by decide +kernel

private theorem box19941_9_gram84_run : box19941_9_gram83_left.bind (run row19941Orientation.signs 1 0xb341) = box19941_9_gram84_run0 :=
  box19941_9_gram84_run0_eq

private def box19941_9_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram84_run0 0 0 3 11 (-139431908244440) false).map Grid.toRows)
private def box19941_9_gram84_left : Option (Grid 12) := box19941_9_gram84_leftRows.map Grid.ofRows
private theorem box19941_9_gram84_left_eq : splitChild? row19941Orientation.signs box19941_9_gram84_run0 0 0 3 11 (-139431908244440) false = box19941_9_gram84_left := by decide +kernel

private def box19941_9_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram84_run0 0 0 3 11 (-139431908244440) true).map Grid.toRows)
private def box19941_9_gram84_right : Option (Grid 12) := box19941_9_gram84_rightRows.map Grid.ofRows
private theorem box19941_9_gram84_right_eq : splitChild? row19941Orientation.signs box19941_9_gram84_run0 0 0 3 11 (-139431908244440) true = box19941_9_gram84_right := by decide +kernel

private def box19941_9_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram84_left.bind (run row19941Orientation.signs 32 0x80948073906260526532603292b1b981b251873190314031502184b0b980213032109076b265918487b381b370b3b0738073215353b143b19781b971b671b341b7318731b031703184b0b1839183718390838173b07380737081b7318731b03193b887b381b3))).map Grid.toRows)
private def box19941_9_gram85_run0 : Option (Grid 12) := box19941_9_gram85_run0Rows.map Grid.ofRows
private theorem box19941_9_gram85_run0_eq : (box19941_9_gram84_left.bind (run row19941Orientation.signs 32 0x80948073906260526532603292b1b981b251873190314031502184b0b980213032109076b265918487b381b370b3b0738073215353b143b19781b971b671b341b7318731b031703184b0b1839183718390838173b07380737081b7318731b03193b887b381b3)) = box19941_9_gram85_run0 := by decide +kernel

private def box19941_9_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram85_run0.bind (run row19941Orientation.signs 19 0x80948073906260526532603292b1b981b251873190314031502184b0b980213032109076b265))).map Grid.toRows)
private def box19941_9_gram85_run32 : Option (Grid 12) := box19941_9_gram85_run32Rows.map Grid.ofRows
private theorem box19941_9_gram85_run32_eq : (box19941_9_gram85_run0.bind (run row19941Orientation.signs 19 0x80948073906260526532603292b1b981b251873190314031502184b0b980213032109076b265)) = box19941_9_gram85_run32 := by decide +kernel

private theorem box19941_9_gram85_run : box19941_9_gram84_left.bind (run row19941Orientation.signs 51 0x80948073906260526532603292b1b981b251873190314031502184b0b980213032109076b265918487b381b370b3b0738073215353b143b19781b971b671b341b7318731b031703184b0b1839183718390838173b07380737081b7318731b03193b887b381b3) = box19941_9_gram85_run32 :=
  run_from_eq row19941Orientation.signs 32 19 0x80948073906260526532603292b1b981b251873190314031502184b0b980213032109076b265918487b381b370b3b0738073215353b143b19781b971b671b341b7318731b031703184b0b1839183718390838173b07380737081b7318731b03193b887b381b3 box19941_9_gram85_run0_eq (box19941_9_gram85_run32_eq)

def box19941_9_gram85 : Tree 12 := .close 51 0x80948073906260526532603292b1b981b251873190314031502184b0b980213032109076b265918487b381b370b3b0738073215353b143b19781b971b671b341b7318731b031703184b0b1839183718390838173b07380737081b7318731b03193b887b381b3
private theorem box19941_9_gram85_checked : box19941_9_gram85.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram84_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram85_run (by decide +kernel)

private theorem box19941_9_gram86_run : box19941_9_gram84_right.bind (run row19941Orientation.signs 0 0x0) = box19941_9_gram84_right :=
  run_from_zero row19941Orientation.signs 0 box19941_9_gram84_right

private def box19941_9_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram84_right 0 0 1 11 (88640651402743) false).map Grid.toRows)
private def box19941_9_gram86_left : Option (Grid 12) := box19941_9_gram86_leftRows.map Grid.ofRows
private theorem box19941_9_gram86_left_eq : splitChild? row19941Orientation.signs box19941_9_gram84_right 0 0 1 11 (88640651402743) false = box19941_9_gram86_left := by decide +kernel

private def box19941_9_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram84_right 0 0 1 11 (88640651402743) true).map Grid.toRows)
private def box19941_9_gram86_right : Option (Grid 12) := box19941_9_gram86_rightRows.map Grid.ofRows
private theorem box19941_9_gram86_right_eq : splitChild? row19941Orientation.signs box19941_9_gram84_right 0 0 1 11 (88640651402743) true = box19941_9_gram86_right := by decide +kernel

private def box19941_9_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram86_left.bind (run row19941Orientation.signs 2 0xb051b731))).map Grid.toRows)
private def box19941_9_gram87_run0 : Option (Grid 12) := box19941_9_gram87_run0Rows.map Grid.ofRows
private theorem box19941_9_gram87_run0_eq : (box19941_9_gram86_left.bind (run row19941Orientation.signs 2 0xb051b731)) = box19941_9_gram87_run0 := by decide +kernel

private theorem box19941_9_gram87_run : box19941_9_gram86_left.bind (run row19941Orientation.signs 2 0xb051b731) = box19941_9_gram87_run0 :=
  box19941_9_gram87_run0_eq

private def box19941_9_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram87_run0 0 0 4 11 (41842886894570) false).map Grid.toRows)
private def box19941_9_gram87_left : Option (Grid 12) := box19941_9_gram87_leftRows.map Grid.ofRows
private theorem box19941_9_gram87_left_eq : splitChild? row19941Orientation.signs box19941_9_gram87_run0 0 0 4 11 (41842886894570) false = box19941_9_gram87_left := by decide +kernel

private def box19941_9_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram87_run0 0 0 4 11 (41842886894570) true).map Grid.toRows)
private def box19941_9_gram87_right : Option (Grid 12) := box19941_9_gram87_rightRows.map Grid.ofRows
private theorem box19941_9_gram87_right_eq : splitChild? row19941Orientation.signs box19941_9_gram87_run0 0 0 4 11 (41842886894570) true = box19941_9_gram87_right := by decide +kernel

private def box19941_9_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram87_left.bind (run row19941Orientation.signs 2 0x435154b1))).map Grid.toRows)
private def box19941_9_gram88_run0 : Option (Grid 12) := box19941_9_gram88_run0Rows.map Grid.ofRows
private theorem box19941_9_gram88_run0_eq : (box19941_9_gram87_left.bind (run row19941Orientation.signs 2 0x435154b1)) = box19941_9_gram88_run0 := by decide +kernel

private theorem box19941_9_gram88_run : box19941_9_gram87_left.bind (run row19941Orientation.signs 2 0x435154b1) = box19941_9_gram88_run0 :=
  box19941_9_gram88_run0_eq

private def box19941_9_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram88_run0 0 0 3 11 (-125735720950636) false).map Grid.toRows)
private def box19941_9_gram88_left : Option (Grid 12) := box19941_9_gram88_leftRows.map Grid.ofRows
private theorem box19941_9_gram88_left_eq : splitChild? row19941Orientation.signs box19941_9_gram88_run0 0 0 3 11 (-125735720950636) false = box19941_9_gram88_left := by decide +kernel

private def box19941_9_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram88_run0 0 0 3 11 (-125735720950636) true).map Grid.toRows)
private def box19941_9_gram88_right : Option (Grid 12) := box19941_9_gram88_rightRows.map Grid.ofRows
private theorem box19941_9_gram88_right_eq : splitChild? row19941Orientation.signs box19941_9_gram88_run0 0 0 3 11 (-125735720950636) true = box19941_9_gram88_right := by decide +kernel

private def box19941_9_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram88_left.bind (run row19941Orientation.signs 15 0x6152653263206052653250b1657171838173b073708193b887b381b3b731))).map Grid.toRows)
private def box19941_9_gram89_run0 : Option (Grid 12) := box19941_9_gram89_run0Rows.map Grid.ofRows
private theorem box19941_9_gram89_run0_eq : (box19941_9_gram88_left.bind (run row19941Orientation.signs 15 0x6152653263206052653250b1657171838173b073708193b887b381b3b731)) = box19941_9_gram89_run0 := by decide +kernel

private theorem box19941_9_gram89_run : box19941_9_gram88_left.bind (run row19941Orientation.signs 15 0x6152653263206052653250b1657171838173b073708193b887b381b3b731) = box19941_9_gram89_run0 :=
  box19941_9_gram89_run0_eq

private def box19941_9_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram89_run0 0 0 1 11 (76941210275700) false).map Grid.toRows)
private def box19941_9_gram89_left : Option (Grid 12) := box19941_9_gram89_leftRows.map Grid.ofRows
private theorem box19941_9_gram89_left_eq : splitChild? row19941Orientation.signs box19941_9_gram89_run0 0 0 1 11 (76941210275700) false = box19941_9_gram89_left := by decide +kernel

private def box19941_9_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram89_run0 0 0 1 11 (76941210275700) true).map Grid.toRows)
private def box19941_9_gram89_right : Option (Grid 12) := box19941_9_gram89_rightRows.map Grid.ofRows
private theorem box19941_9_gram89_right_eq : splitChild? row19941Orientation.signs box19941_9_gram89_run0 0 0 1 11 (76941210275700) true = box19941_9_gram89_right := by decide +kernel

private def box19941_9_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram89_left.bind (run row19941Orientation.signs 32 0xb9329231b980b940321093b8b98621b5b265b65480b3906260526532923164b063b0b940b630b6a760b4918490626052a6b16351b0519231903184b064b061b0b6806520b6a761b460b4869491845062a6b1b05184b064b0b6806120b6a761b460b486945062a6b1b05164b0b6806120b6a761b460b486945062a67164b0b6806120b6a760b48694a67164b06120b6a760b4b654a67164b06120b6a760b4b654a67184b064b0b6806120b6a760b486946052653250b140b1b671a67184b064b063206120a1b460b4b073b652605254b150b140b1b671b251b051b731))).map Grid.toRows)
private def box19941_9_gram90_run0 : Option (Grid 12) := box19941_9_gram90_run0Rows.map Grid.ofRows
private theorem box19941_9_gram90_run0_eq : (box19941_9_gram89_left.bind (run row19941Orientation.signs 32 0xb9329231b980b940321093b8b98621b5b265b65480b3906260526532923164b063b0b940b630b6a760b4918490626052a6b16351b0519231903184b064b061b0b6806520b6a761b460b4869491845062a6b1b05184b064b0b6806120b6a761b460b486945062a6b1b05164b0b6806120b6a761b460b486945062a67164b0b6806120b6a760b48694a67164b06120b6a760b4b654a67164b06120b6a760b4b654a67184b064b0b6806120b6a760b486946052653250b140b1b671a67184b064b063206120a1b460b4b073b652605254b150b140b1b671b251b051b731)) = box19941_9_gram90_run0 := by decide +kernel

private def box19941_9_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram90_run0.bind (run row19941Orientation.signs 32 0xb9329231b980b940321093b8b98621b5b265b65480b3906260526532923164b063b0b940b630b6a760b4918490626052a6b16351b0519231903184b064b061b0b6806520b6a761b460b4869491845062a6b1b05184b064b0b6806120b6a761b460b486945062a6b1b05164b0b6806120b6a761b460b486945062a67164b0b6806120b6a760b48694a67164b06120b6a760b4b654a67164b06120b6a7))).map Grid.toRows)
private def box19941_9_gram90_run32 : Option (Grid 12) := box19941_9_gram90_run32Rows.map Grid.ofRows
private theorem box19941_9_gram90_run32_eq : (box19941_9_gram90_run0.bind (run row19941Orientation.signs 32 0xb9329231b980b940321093b8b98621b5b265b65480b3906260526532923164b063b0b940b630b6a760b4918490626052a6b16351b0519231903184b064b061b0b6806520b6a761b460b4869491845062a6b1b05184b064b0b6806120b6a761b460b486945062a6b1b05164b0b6806120b6a761b460b486945062a67164b0b6806120b6a760b48694a67164b06120b6a760b4b654a67164b06120b6a7)) = box19941_9_gram90_run32 := by decide +kernel

private def box19941_9_gram90_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram90_run32.bind (run row19941Orientation.signs 32 0xb9329231b980b940321093b8b98621b5b265b65480b3906260526532923164b063b0b940b630b6a760b4918490626052a6b16351b0519231903184b064b061b0b6806520b6a761b460b4869491845062a6b1b05184b064b0b6806120))).map Grid.toRows)
private def box19941_9_gram90_run64 : Option (Grid 12) := box19941_9_gram90_run64Rows.map Grid.ofRows
private theorem box19941_9_gram90_run64_eq : (box19941_9_gram90_run32.bind (run row19941Orientation.signs 32 0xb9329231b980b940321093b8b98621b5b265b65480b3906260526532923164b063b0b940b630b6a760b4918490626052a6b16351b0519231903184b064b061b0b6806520b6a761b460b4869491845062a6b1b05184b064b0b6806120)) = box19941_9_gram90_run64 := by decide +kernel

private def box19941_9_gram90_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram90_run64.bind (run row19941Orientation.signs 14 0xb9329231b980b940321093b8b98621b5b265b65480b3906260526532))).map Grid.toRows)
private def box19941_9_gram90_run96 : Option (Grid 12) := box19941_9_gram90_run96Rows.map Grid.ofRows
private theorem box19941_9_gram90_run96_eq : (box19941_9_gram90_run64.bind (run row19941Orientation.signs 14 0xb9329231b980b940321093b8b98621b5b265b65480b3906260526532)) = box19941_9_gram90_run96 := by decide +kernel

private theorem box19941_9_gram90_run : box19941_9_gram89_left.bind (run row19941Orientation.signs 110 0xb9329231b980b940321093b8b98621b5b265b65480b3906260526532923164b063b0b940b630b6a760b4918490626052a6b16351b0519231903184b064b061b0b6806520b6a761b460b4869491845062a6b1b05184b064b0b6806120b6a761b460b486945062a6b1b05164b0b6806120b6a761b460b486945062a67164b0b6806120b6a760b48694a67164b06120b6a760b4b654a67164b06120b6a760b4b654a67184b064b0b6806120b6a760b486946052653250b140b1b671a67184b064b063206120a1b460b4b073b652605254b150b140b1b671b251b051b731) = box19941_9_gram90_run96 :=
  run_from_eq row19941Orientation.signs 32 78 0xb9329231b980b940321093b8b98621b5b265b65480b3906260526532923164b063b0b940b630b6a760b4918490626052a6b16351b0519231903184b064b061b0b6806520b6a761b460b4869491845062a6b1b05184b064b0b6806120b6a761b460b486945062a6b1b05164b0b6806120b6a761b460b486945062a67164b0b6806120b6a760b48694a67164b06120b6a760b4b654a67164b06120b6a760b4b654a67184b064b0b6806120b6a760b486946052653250b140b1b671a67184b064b063206120a1b460b4b073b652605254b150b140b1b671b251b051b731 box19941_9_gram90_run0_eq (run_from_eq row19941Orientation.signs 32 46 0xb9329231b980b940321093b8b98621b5b265b65480b3906260526532923164b063b0b940b630b6a760b4918490626052a6b16351b0519231903184b064b061b0b6806520b6a761b460b4869491845062a6b1b05184b064b0b6806120b6a761b460b486945062a6b1b05164b0b6806120b6a761b460b486945062a67164b0b6806120b6a760b48694a67164b06120b6a760b4b654a67164b06120b6a7 box19941_9_gram90_run32_eq (run_from_eq row19941Orientation.signs 32 14 0xb9329231b980b940321093b8b98621b5b265b65480b3906260526532923164b063b0b940b630b6a760b4918490626052a6b16351b0519231903184b064b061b0b6806520b6a761b460b4869491845062a6b1b05184b064b0b6806120 box19941_9_gram90_run64_eq (box19941_9_gram90_run96_eq)))

def box19941_9_gram90 : Tree 12 := .close 110 0xb9329231b980b940321093b8b98621b5b265b65480b3906260526532923164b063b0b940b630b6a760b4918490626052a6b16351b0519231903184b064b061b0b6806520b6a761b460b4869491845062a6b1b05184b064b0b6806120b6a761b460b486945062a6b1b05164b0b6806120b6a761b460b486945062a67164b0b6806120b6a760b48694a67164b06120b6a760b4b654a67164b06120b6a760b4b654a67184b064b0b6806120b6a760b486946052653250b140b1b671a67184b064b063206120a1b460b4b073b652605254b150b140b1b671b251b051b731
private theorem box19941_9_gram90_checked : box19941_9_gram90.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram89_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram90_run (by decide +kernel)

private def box19941_9_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram89_right.bind (run row19941Orientation.signs 23 0x8496869486b084b064b0b6a78073a6536532a5b1a3416320a1b487b3a1b370b3b073605243b150b1b671b731b031))).map Grid.toRows)
private def box19941_9_gram91_run0 : Option (Grid 12) := box19941_9_gram91_run0Rows.map Grid.ofRows
private theorem box19941_9_gram91_run0_eq : (box19941_9_gram89_right.bind (run row19941Orientation.signs 23 0x8496869486b084b064b0b6a78073a6536532a5b1a3416320a1b487b3a1b370b3b073605243b150b1b671b731b031)) = box19941_9_gram91_run0 := by decide +kernel

private theorem box19941_9_gram91_run : box19941_9_gram89_right.bind (run row19941Orientation.signs 23 0x8496869486b084b064b0b6a78073a6536532a5b1a3416320a1b487b3a1b370b3b073605243b150b1b671b731b031) = box19941_9_gram91_run0 :=
  box19941_9_gram91_run0_eq

def box19941_9_gram91 : Tree 12 := .close 23 0x8496869486b084b064b0b6a78073a6536532a5b1a3416320a1b487b3a1b370b3b073605243b150b1b671b731b031
private theorem box19941_9_gram91_checked : box19941_9_gram91.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram89_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram91_run (by decide +kernel)

def box19941_9_gram89 : Tree 12 := .split 15 0x6152653263206052653250b1657171838173b073708193b887b381b3b731 1 11 (76941210275700) box19941_9_gram90 box19941_9_gram91
private theorem box19941_9_gram89_checked : box19941_9_gram89.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram88_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram89_run box19941_9_gram89_left_eq box19941_9_gram89_right_eq box19941_9_gram90_checked box19941_9_gram91_checked

private def box19941_9_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram88_right.bind (run row19941Orientation.signs 13 0x6052b07370b150b1b07370b1b07370818173403143ba87b381b3))).map Grid.toRows)
private def box19941_9_gram92_run0 : Option (Grid 12) := box19941_9_gram92_run0Rows.map Grid.ofRows
private theorem box19941_9_gram92_run0_eq : (box19941_9_gram88_right.bind (run row19941Orientation.signs 13 0x6052b07370b150b1b07370b1b07370818173403143ba87b381b3)) = box19941_9_gram92_run0 := by decide +kernel

private theorem box19941_9_gram92_run : box19941_9_gram88_right.bind (run row19941Orientation.signs 13 0x6052b07370b150b1b07370b1b07370818173403143ba87b381b3) = box19941_9_gram92_run0 :=
  box19941_9_gram92_run0_eq

private def box19941_9_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram92_run0 0 0 1 11 (76941210275700) false).map Grid.toRows)
private def box19941_9_gram92_left : Option (Grid 12) := box19941_9_gram92_leftRows.map Grid.ofRows
private theorem box19941_9_gram92_left_eq : splitChild? row19941Orientation.signs box19941_9_gram92_run0 0 0 1 11 (76941210275700) false = box19941_9_gram92_left := by decide +kernel

private def box19941_9_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram92_run0 0 0 1 11 (76941210275700) true).map Grid.toRows)
private def box19941_9_gram92_right : Option (Grid 12) := box19941_9_gram92_rightRows.map Grid.ofRows
private theorem box19941_9_gram92_right_eq : splitChild? row19941Orientation.signs box19941_9_gram92_run0 0 0 1 11 (76941210275700) true = box19941_9_gram92_right := by decide +kernel

private def box19941_9_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram92_left.bind (run row19941Orientation.signs 32 0x9064906290819231903164b0b6a760b493849184b65481b360526532b671a67184b064b043b081b0b73061306320a1b460b480b3b6526052653254b170b150b140b1b671b251b051b731b0316320))).map Grid.toRows)
private def box19941_9_gram93_run0 : Option (Grid 12) := box19941_9_gram93_run0Rows.map Grid.ofRows
private theorem box19941_9_gram93_run0_eq : (box19941_9_gram92_left.bind (run row19941Orientation.signs 32 0x9064906290819231903164b0b6a760b493849184b65481b360526532b671a67184b064b043b081b0b73061306320a1b460b480b3b6526052653254b170b150b140b1b671b251b051b731b0316320)) = box19941_9_gram93_run0 := by decide +kernel

private def box19941_9_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram93_run0.bind (run row19941Orientation.signs 7 0x9064906290819231903164b0b6a7))).map Grid.toRows)
private def box19941_9_gram93_run32 : Option (Grid 12) := box19941_9_gram93_run32Rows.map Grid.ofRows
private theorem box19941_9_gram93_run32_eq : (box19941_9_gram93_run0.bind (run row19941Orientation.signs 7 0x9064906290819231903164b0b6a7)) = box19941_9_gram93_run32 := by decide +kernel

private theorem box19941_9_gram93_run : box19941_9_gram92_left.bind (run row19941Orientation.signs 39 0x9064906290819231903164b0b6a760b493849184b65481b360526532b671a67184b064b043b081b0b73061306320a1b460b480b3b6526052653254b170b150b140b1b671b251b051b731b0316320) = box19941_9_gram93_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x9064906290819231903164b0b6a760b493849184b65481b360526532b671a67184b064b043b081b0b73061306320a1b460b480b3b6526052653254b170b150b140b1b671b251b051b731b0316320 box19941_9_gram93_run0_eq (box19941_9_gram93_run32_eq)

def box19941_9_gram93 : Tree 12 := .close 39 0x9064906290819231903164b0b6a760b493849184b65481b360526532b671a67184b064b043b081b0b73061306320a1b460b480b3b6526052653254b170b150b140b1b671b251b051b731b0316320
private theorem box19941_9_gram93_checked : box19941_9_gram93.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram92_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram93_run (by decide +kernel)

private def box19941_9_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram92_right.bind (run row19941Orientation.signs 32 0x809490629265906560b49564653284b064b063b0b630b6a760b4b6548073a653653295719541a34164b0b6806320b6a78694918487b3a6536052653250b1b6714351a34184b064b0b73063206120a5b4a1b480b370b3b073b6526052653254b170b150b1b671b251b051b7316320))).map Grid.toRows)
private def box19941_9_gram94_run0 : Option (Grid 12) := box19941_9_gram94_run0Rows.map Grid.ofRows
private theorem box19941_9_gram94_run0_eq : (box19941_9_gram92_right.bind (run row19941Orientation.signs 32 0x809490629265906560b49564653284b064b063b0b630b6a760b4b6548073a653653295719541a34164b0b6806320b6a78694918487b3a6536052653250b1b6714351a34184b064b0b73063206120a5b4a1b480b370b3b073b6526052653254b170b150b1b671b251b051b7316320)) = box19941_9_gram94_run0 := by decide +kernel

private def box19941_9_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram94_run0.bind (run row19941Orientation.signs 23 0x809490629265906560b49564653284b064b063b0b630b6a760b4b6548073a653653295719541a34164b0b6806320))).map Grid.toRows)
private def box19941_9_gram94_run32 : Option (Grid 12) := box19941_9_gram94_run32Rows.map Grid.ofRows
private theorem box19941_9_gram94_run32_eq : (box19941_9_gram94_run0.bind (run row19941Orientation.signs 23 0x809490629265906560b49564653284b064b063b0b630b6a760b4b6548073a653653295719541a34164b0b6806320)) = box19941_9_gram94_run32 := by decide +kernel

private theorem box19941_9_gram94_run : box19941_9_gram92_right.bind (run row19941Orientation.signs 55 0x809490629265906560b49564653284b064b063b0b630b6a760b4b6548073a653653295719541a34164b0b6806320b6a78694918487b3a6536052653250b1b6714351a34184b064b0b73063206120a5b4a1b480b370b3b073b6526052653254b170b150b1b671b251b051b7316320) = box19941_9_gram94_run32 :=
  run_from_eq row19941Orientation.signs 32 23 0x809490629265906560b49564653284b064b063b0b630b6a760b4b6548073a653653295719541a34164b0b6806320b6a78694918487b3a6536052653250b1b6714351a34184b064b0b73063206120a5b4a1b480b370b3b073b6526052653254b170b150b1b671b251b051b7316320 box19941_9_gram94_run0_eq (box19941_9_gram94_run32_eq)

def box19941_9_gram94 : Tree 12 := .close 55 0x809490629265906560b49564653284b064b063b0b630b6a760b4b6548073a653653295719541a34164b0b6806320b6a78694918487b3a6536052653250b1b6714351a34184b064b0b73063206120a5b4a1b480b370b3b073b6526052653254b170b150b1b671b251b051b7316320
private theorem box19941_9_gram94_checked : box19941_9_gram94.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram92_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram94_run (by decide +kernel)

def box19941_9_gram92 : Tree 12 := .split 13 0x6052b07370b150b1b07370b1b07370818173403143ba87b381b3 1 11 (76941210275700) box19941_9_gram93 box19941_9_gram94
private theorem box19941_9_gram92_checked : box19941_9_gram92.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram88_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram92_run box19941_9_gram92_left_eq box19941_9_gram92_right_eq box19941_9_gram93_checked box19941_9_gram94_checked

def box19941_9_gram88 : Tree 12 := .split 2 0x435154b1 3 11 (-125735720950636) box19941_9_gram89 box19941_9_gram92
private theorem box19941_9_gram88_checked : box19941_9_gram88.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram87_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram88_run box19941_9_gram88_left_eq box19941_9_gram88_right_eq box19941_9_gram89_checked box19941_9_gram92_checked

private def box19941_9_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram87_right.bind (run row19941Orientation.signs 6 0xa25175ba74baa5b4a1b454b1))).map Grid.toRows)
private def box19941_9_gram95_run0 : Option (Grid 12) := box19941_9_gram95_run0Rows.map Grid.ofRows
private theorem box19941_9_gram95_run0_eq : (box19941_9_gram87_right.bind (run row19941Orientation.signs 6 0xa25175ba74baa5b4a1b454b1)) = box19941_9_gram95_run0 := by decide +kernel

private theorem box19941_9_gram95_run : box19941_9_gram87_right.bind (run row19941Orientation.signs 6 0xa25175ba74baa5b4a1b454b1) = box19941_9_gram95_run0 :=
  box19941_9_gram95_run0_eq

private def box19941_9_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram95_run0 0 0 3 11 (-125735720950636) false).map Grid.toRows)
private def box19941_9_gram95_left : Option (Grid 12) := box19941_9_gram95_leftRows.map Grid.ofRows
private theorem box19941_9_gram95_left_eq : splitChild? row19941Orientation.signs box19941_9_gram95_run0 0 0 3 11 (-125735720950636) false = box19941_9_gram95_left := by decide +kernel

private def box19941_9_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram95_run0 0 0 3 11 (-125735720950636) true).map Grid.toRows)
private def box19941_9_gram95_right : Option (Grid 12) := box19941_9_gram95_rightRows.map Grid.ofRows
private theorem box19941_9_gram95_right_eq : splitChild? row19941Orientation.signs box19941_9_gram95_run0 0 0 3 11 (-125735720950636) true = box19941_9_gram95_right := by decide +kernel

private def box19941_9_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram95_left.bind (run row19941Orientation.signs 21 0xb6a7a65361526532b67163206052653250b140b18173b0737081657174ba71ba93b8a3b787b381b3b731))).map Grid.toRows)
private def box19941_9_gram96_run0 : Option (Grid 12) := box19941_9_gram96_run0Rows.map Grid.ofRows
private theorem box19941_9_gram96_run0_eq : (box19941_9_gram95_left.bind (run row19941Orientation.signs 21 0xb6a7a65361526532b67163206052653250b140b18173b0737081657174ba71ba93b8a3b787b381b3b731)) = box19941_9_gram96_run0 := by decide +kernel

private theorem box19941_9_gram96_run : box19941_9_gram95_left.bind (run row19941Orientation.signs 21 0xb6a7a65361526532b67163206052653250b140b18173b0737081657174ba71ba93b8a3b787b381b3b731) = box19941_9_gram96_run0 :=
  box19941_9_gram96_run0_eq

private def box19941_9_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram96_run0 0 0 4 11 (53542328021613) false).map Grid.toRows)
private def box19941_9_gram96_left : Option (Grid 12) := box19941_9_gram96_leftRows.map Grid.ofRows
private theorem box19941_9_gram96_left_eq : splitChild? row19941Orientation.signs box19941_9_gram96_run0 0 0 4 11 (53542328021613) false = box19941_9_gram96_left := by decide +kernel

private def box19941_9_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram96_run0 0 0 4 11 (53542328021613) true).map Grid.toRows)
private def box19941_9_gram96_right : Option (Grid 12) := box19941_9_gram96_rightRows.map Grid.ofRows
private theorem box19941_9_gram96_right_eq : splitChild? row19941Orientation.signs box19941_9_gram96_run0 0 0 4 11 (53542328021613) true = box19941_9_gram96_right := by decide +kernel

private def box19941_9_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram96_left.bind (run row19941Orientation.signs 32 0x8094906292a0a940a076a675a0b460b49084a964b65480b370b3a263a653a25390626532b051a05175319231903184b064b063b0b6305310b6a760b49184b654b05450626532a6b184b0637060b4b654b05450626532b680b6a7637560b48694a653653264b1b6806120b6a7637561b460b48694a653653264b1b6806120b6a7637561b460b48694a653653264b1a34163706120b6a761b460b4a6536052653264b1b6714351a3417031612071bab6a76375a5b475b4a1b461b460b450b4a67454b143b1b67184b064b0))).map Grid.toRows)
private def box19941_9_gram97_run0 : Option (Grid 12) := box19941_9_gram97_run0Rows.map Grid.ofRows
private theorem box19941_9_gram97_run0_eq : (box19941_9_gram96_left.bind (run row19941Orientation.signs 32 0x8094906292a0a940a076a675a0b460b49084a964b65480b370b3a263a653a25390626532b051a05175319231903184b064b063b0b6305310b6a760b49184b654b05450626532a6b184b0637060b4b654b05450626532b680b6a7637560b48694a653653264b1b6806120b6a7637561b460b48694a653653264b1b6806120b6a7637561b460b48694a653653264b1a34163706120b6a761b460b4a6536052653264b1b6714351a3417031612071bab6a76375a5b475b4a1b461b460b450b4a67454b143b1b67184b064b0)) = box19941_9_gram97_run0 := by decide +kernel

private def box19941_9_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram97_run0.bind (run row19941Orientation.signs 32 0x8094906292a0a940a076a675a0b460b49084a964b65480b370b3a263a653a25390626532b051a05175319231903184b064b063b0b6305310b6a760b49184b654b05450626532a6b184b0637060b4b654b05450626532b680b6a7637560b48694a653653264b1b6806120b6a7637561b460b48694a653653264b1b6806120b6a7637561b460b48694a653))).map Grid.toRows)
private def box19941_9_gram97_run32 : Option (Grid 12) := box19941_9_gram97_run32Rows.map Grid.ofRows
private theorem box19941_9_gram97_run32_eq : (box19941_9_gram97_run0.bind (run row19941Orientation.signs 32 0x8094906292a0a940a076a675a0b460b49084a964b65480b370b3a263a653a25390626532b051a05175319231903184b064b063b0b6305310b6a760b49184b654b05450626532a6b184b0637060b4b654b05450626532b680b6a7637560b48694a653653264b1b6806120b6a7637561b460b48694a653653264b1b6806120b6a7637561b460b48694a653)) = box19941_9_gram97_run32 := by decide +kernel

private def box19941_9_gram97_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram97_run32.bind (run row19941Orientation.signs 32 0x8094906292a0a940a076a675a0b460b49084a964b65480b370b3a263a653a25390626532b051a05175319231903184b064b063b0b6305310b6a760b49184b654b05450626532a6b184b0))).map Grid.toRows)
private def box19941_9_gram97_run64 : Option (Grid 12) := box19941_9_gram97_run64Rows.map Grid.ofRows
private theorem box19941_9_gram97_run64_eq : (box19941_9_gram97_run32.bind (run row19941Orientation.signs 32 0x8094906292a0a940a076a675a0b460b49084a964b65480b370b3a263a653a25390626532b051a05175319231903184b064b063b0b6305310b6a760b49184b654b05450626532a6b184b0)) = box19941_9_gram97_run64 := by decide +kernel

private def box19941_9_gram97_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram97_run64.bind (run row19941Orientation.signs 5 0x8094906292a0a940a076))).map Grid.toRows)
private def box19941_9_gram97_run96 : Option (Grid 12) := box19941_9_gram97_run96Rows.map Grid.ofRows
private theorem box19941_9_gram97_run96_eq : (box19941_9_gram97_run64.bind (run row19941Orientation.signs 5 0x8094906292a0a940a076)) = box19941_9_gram97_run96 := by decide +kernel

private theorem box19941_9_gram97_run : box19941_9_gram96_left.bind (run row19941Orientation.signs 101 0x8094906292a0a940a076a675a0b460b49084a964b65480b370b3a263a653a25390626532b051a05175319231903184b064b063b0b6305310b6a760b49184b654b05450626532a6b184b0637060b4b654b05450626532b680b6a7637560b48694a653653264b1b6806120b6a7637561b460b48694a653653264b1b6806120b6a7637561b460b48694a653653264b1a34163706120b6a761b460b4a6536052653264b1b6714351a3417031612071bab6a76375a5b475b4a1b461b460b450b4a67454b143b1b67184b064b0) = box19941_9_gram97_run96 :=
  run_from_eq row19941Orientation.signs 32 69 0x8094906292a0a940a076a675a0b460b49084a964b65480b370b3a263a653a25390626532b051a05175319231903184b064b063b0b6305310b6a760b49184b654b05450626532a6b184b0637060b4b654b05450626532b680b6a7637560b48694a653653264b1b6806120b6a7637561b460b48694a653653264b1b6806120b6a7637561b460b48694a653653264b1a34163706120b6a761b460b4a6536052653264b1b6714351a3417031612071bab6a76375a5b475b4a1b461b460b450b4a67454b143b1b67184b064b0 box19941_9_gram97_run0_eq (run_from_eq row19941Orientation.signs 32 37 0x8094906292a0a940a076a675a0b460b49084a964b65480b370b3a263a653a25390626532b051a05175319231903184b064b063b0b6305310b6a760b49184b654b05450626532a6b184b0637060b4b654b05450626532b680b6a7637560b48694a653653264b1b6806120b6a7637561b460b48694a653653264b1b6806120b6a7637561b460b48694a653 box19941_9_gram97_run32_eq (run_from_eq row19941Orientation.signs 32 5 0x8094906292a0a940a076a675a0b460b49084a964b65480b370b3a263a653a25390626532b051a05175319231903184b064b063b0b6305310b6a760b49184b654b05450626532a6b184b0 box19941_9_gram97_run64_eq (box19941_9_gram97_run96_eq)))

def box19941_9_gram97 : Tree 12 := .close 101 0x8094906292a0a940a076a675a0b460b49084a964b65480b370b3a263a653a25390626532b051a05175319231903184b064b063b0b6305310b6a760b49184b654b05450626532a6b184b0637060b4b654b05450626532b680b6a7637560b48694a653653264b1b6806120b6a7637561b460b48694a653653264b1b6806120b6a7637561b460b48694a653653264b1a34163706120b6a761b460b4a6536052653264b1b6714351a3417031612071bab6a76375a5b475b4a1b461b460b450b4a67454b143b1b67184b064b0
private theorem box19941_9_gram97_checked : box19941_9_gram97.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram96_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram97_run (by decide +kernel)

private def box19941_9_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram96_right.bind (run row19941Orientation.signs 6 0xba71b74174ba71bab7a1a1b4))).map Grid.toRows)
private def box19941_9_gram98_run0 : Option (Grid 12) := box19941_9_gram98_run0Rows.map Grid.ofRows
private theorem box19941_9_gram98_run0_eq : (box19941_9_gram96_right.bind (run row19941Orientation.signs 6 0xba71b74174ba71bab7a1a1b4)) = box19941_9_gram98_run0 := by decide +kernel

private theorem box19941_9_gram98_run : box19941_9_gram96_right.bind (run row19941Orientation.signs 6 0xba71b74174ba71bab7a1a1b4) = box19941_9_gram98_run0 :=
  box19941_9_gram98_run0_eq

def box19941_9_gram98 : Tree 12 := .close 6 0xba71b74174ba71bab7a1a1b4
private theorem box19941_9_gram98_checked : box19941_9_gram98.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram96_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram98_run (by decide +kernel)

def box19941_9_gram96 : Tree 12 := .split 21 0xb6a7a65361526532b67163206052653250b140b18173b0737081657174ba71ba93b8a3b787b381b3b731 4 11 (53542328021613) box19941_9_gram97 box19941_9_gram98
private theorem box19941_9_gram96_checked : box19941_9_gram96.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram95_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram96_run box19941_9_gram96_left_eq box19941_9_gram96_right_eq box19941_9_gram97_checked box19941_9_gram98_checked

private def box19941_9_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram95_right.bind (run row19941Orientation.signs 2 0xb07370b4))).map Grid.toRows)
private def box19941_9_gram99_run0 : Option (Grid 12) := box19941_9_gram99_run0Rows.map Grid.ofRows
private theorem box19941_9_gram99_run0_eq : (box19941_9_gram95_right.bind (run row19941Orientation.signs 2 0xb07370b4)) = box19941_9_gram99_run0 := by decide +kernel

private theorem box19941_9_gram99_run : box19941_9_gram95_right.bind (run row19941Orientation.signs 2 0xb07370b4) = box19941_9_gram99_run0 :=
  box19941_9_gram99_run0_eq

private def box19941_9_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram99_run0 0 0 4 11 (53542328021613) false).map Grid.toRows)
private def box19941_9_gram99_left : Option (Grid 12) := box19941_9_gram99_leftRows.map Grid.ofRows
private theorem box19941_9_gram99_left_eq : splitChild? row19941Orientation.signs box19941_9_gram99_run0 0 0 4 11 (53542328021613) false = box19941_9_gram99_left := by decide +kernel

private def box19941_9_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram99_run0 0 0 4 11 (53542328021613) true).map Grid.toRows)
private def box19941_9_gram99_right : Option (Grid 12) := box19941_9_gram99_rightRows.map Grid.ofRows
private theorem box19941_9_gram99_right_eq : splitChild? row19941Orientation.signs box19941_9_gram99_run0 0 0 4 11 (53542328021613) true = box19941_9_gram99_right := by decide +kernel

private def box19941_9_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram99_left.bind (run row19941Orientation.signs 32 0x74ba71bab6a76375b073a65361526052653240b1b6716120637560b450b4b754b0736052653274ba71bab6a7637550b4b754653240b1b671612074ba71ba6375b754a6536532637565326375653263756532632074ba60526532632050b4b073605240b1a341b730b0734351703175ba71baa5b4a1b470b450b4b75454b1))).map Grid.toRows)
private def box19941_9_gram100_run0 : Option (Grid 12) := box19941_9_gram100_run0Rows.map Grid.ofRows
private theorem box19941_9_gram100_run0_eq : (box19941_9_gram99_left.bind (run row19941Orientation.signs 32 0x74ba71bab6a76375b073a65361526052653240b1b6716120637560b450b4b754b0736052653274ba71bab6a7637550b4b754653240b1b671612074ba71ba6375b754a6536532637565326375653263756532632074ba60526532632050b4b073605240b1a341b730b0734351703175ba71baa5b4a1b470b450b4b75454b1)) = box19941_9_gram100_run0 := by decide +kernel

private def box19941_9_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram100_run0.bind (run row19941Orientation.signs 31 0x74ba71bab6a76375b073a65361526052653240b1b6716120637560b450b4b754b0736052653274ba71bab6a7637550b4b754653240b1b671612074ba71ba))).map Grid.toRows)
private def box19941_9_gram100_run32 : Option (Grid 12) := box19941_9_gram100_run32Rows.map Grid.ofRows
private theorem box19941_9_gram100_run32_eq : (box19941_9_gram100_run0.bind (run row19941Orientation.signs 31 0x74ba71bab6a76375b073a65361526052653240b1b6716120637560b450b4b754b0736052653274ba71bab6a7637550b4b754653240b1b671612074ba71ba)) = box19941_9_gram100_run32 := by decide +kernel

private theorem box19941_9_gram100_run : box19941_9_gram99_left.bind (run row19941Orientation.signs 63 0x74ba71bab6a76375b073a65361526052653240b1b6716120637560b450b4b754b0736052653274ba71bab6a7637550b4b754653240b1b671612074ba71ba6375b754a6536532637565326375653263756532632074ba60526532632050b4b073605240b1a341b730b0734351703175ba71baa5b4a1b470b450b4b75454b1) = box19941_9_gram100_run32 :=
  run_from_eq row19941Orientation.signs 32 31 0x74ba71bab6a76375b073a65361526052653240b1b6716120637560b450b4b754b0736052653274ba71bab6a7637550b4b754653240b1b671612074ba71ba6375b754a6536532637565326375653263756532632074ba60526532632050b4b073605240b1a341b730b0734351703175ba71baa5b4a1b470b450b4b75454b1 box19941_9_gram100_run0_eq (box19941_9_gram100_run32_eq)

private def box19941_9_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram100_run32 0 0 1 11 (76941210275700) false).map Grid.toRows)
private def box19941_9_gram100_left : Option (Grid 12) := box19941_9_gram100_leftRows.map Grid.ofRows
private theorem box19941_9_gram100_left_eq : splitChild? row19941Orientation.signs box19941_9_gram100_run32 0 0 1 11 (76941210275700) false = box19941_9_gram100_left := by decide +kernel

private def box19941_9_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram100_run32 0 0 1 11 (76941210275700) true).map Grid.toRows)
private def box19941_9_gram100_right : Option (Grid 12) := box19941_9_gram100_rightRows.map Grid.ofRows
private theorem box19941_9_gram100_right_eq : splitChild? row19941Orientation.signs box19941_9_gram100_run32 0 0 1 11 (76941210275700) true = box19941_9_gram100_right := by decide +kernel

private def box19941_9_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram100_left.bind (run row19941Orientation.signs 12 0x6540652060b46052653264b154b150b140b1b671b051b031))).map Grid.toRows)
private def box19941_9_gram101_run0 : Option (Grid 12) := box19941_9_gram101_run0Rows.map Grid.ofRows
private theorem box19941_9_gram101_run0_eq : (box19941_9_gram100_left.bind (run row19941Orientation.signs 12 0x6540652060b46052653264b154b150b140b1b671b051b031)) = box19941_9_gram101_run0 := by decide +kernel

private theorem box19941_9_gram101_run : box19941_9_gram100_left.bind (run row19941Orientation.signs 12 0x6540652060b46052653264b154b150b140b1b671b051b031) = box19941_9_gram101_run0 :=
  box19941_9_gram101_run0_eq

def box19941_9_gram101 : Tree 12 := .close 12 0x6540652060b46052653264b154b150b140b1b671b051b031
private theorem box19941_9_gram101_checked : box19941_9_gram101.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram100_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram101_run (by decide +kernel)

private def box19941_9_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram100_right.bind (run row19941Orientation.signs 32 0x10baa0b6b0a6a076a6b4a0b460b4b064b654a6546052653250b140b1a05164b063b0b680b6a7637560b48694b754a65480b3b073a65360526532a5b175b174b154b150b140b1b671b051b73184b064b0))).map Grid.toRows)
private def box19941_9_gram102_run0 : Option (Grid 12) := box19941_9_gram102_run0Rows.map Grid.ofRows
private theorem box19941_9_gram102_run0_eq : (box19941_9_gram100_right.bind (run row19941Orientation.signs 32 0x10baa0b6b0a6a076a6b4a0b460b4b064b654a6546052653250b140b1a05164b063b0b680b6a7637560b48694b754a65480b3b073a65360526532a5b175b174b154b150b140b1b671b051b73184b064b0)) = box19941_9_gram102_run0 := by decide +kernel

private def box19941_9_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram102_run0.bind (run row19941Orientation.signs 8 0x10baa0b6b0a6a076a6b4a0b460b4b064))).map Grid.toRows)
private def box19941_9_gram102_run32 : Option (Grid 12) := box19941_9_gram102_run32Rows.map Grid.ofRows
private theorem box19941_9_gram102_run32_eq : (box19941_9_gram102_run0.bind (run row19941Orientation.signs 8 0x10baa0b6b0a6a076a6b4a0b460b4b064)) = box19941_9_gram102_run32 := by decide +kernel

private theorem box19941_9_gram102_run : box19941_9_gram100_right.bind (run row19941Orientation.signs 40 0x10baa0b6b0a6a076a6b4a0b460b4b064b654a6546052653250b140b1a05164b063b0b680b6a7637560b48694b754a65480b3b073a65360526532a5b175b174b154b150b140b1b671b051b73184b064b0) = box19941_9_gram102_run32 :=
  run_from_eq row19941Orientation.signs 32 8 0x10baa0b6b0a6a076a6b4a0b460b4b064b654a6546052653250b140b1a05164b063b0b680b6a7637560b48694b754a65480b3b073a65360526532a5b175b174b154b150b140b1b671b051b73184b064b0 box19941_9_gram102_run0_eq (box19941_9_gram102_run32_eq)

def box19941_9_gram102 : Tree 12 := .close 40 0x10baa0b6b0a6a076a6b4a0b460b4b064b654a6546052653250b140b1a05164b063b0b680b6a7637560b48694b754a65480b3b073a65360526532a5b175b174b154b150b140b1b671b051b73184b064b0
private theorem box19941_9_gram102_checked : box19941_9_gram102.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram100_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram102_run (by decide +kernel)

def box19941_9_gram100 : Tree 12 := .split 63 0x74ba71bab6a76375b073a65361526052653240b1b6716120637560b450b4b754b0736052653274ba71bab6a7637550b4b754653240b1b671612074ba71ba6375b754a6536532637565326375653263756532632074ba60526532632050b4b073605240b1a341b730b0734351703175ba71baa5b4a1b470b450b4b75454b1 1 11 (76941210275700) box19941_9_gram101 box19941_9_gram102
private theorem box19941_9_gram100_checked : box19941_9_gram100.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram99_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram100_run box19941_9_gram100_left_eq box19941_9_gram100_right_eq box19941_9_gram101_checked box19941_9_gram102_checked

private def box19941_9_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram99_right.bind (run row19941Orientation.signs 12 0xba71b1a7b7a1b74174bab75475ba74ba71baa5b4a1b454b1))).map Grid.toRows)
private def box19941_9_gram103_run0 : Option (Grid 12) := box19941_9_gram103_run0Rows.map Grid.ofRows
private theorem box19941_9_gram103_run0_eq : (box19941_9_gram99_right.bind (run row19941Orientation.signs 12 0xba71b1a7b7a1b74174bab75475ba74ba71baa5b4a1b454b1)) = box19941_9_gram103_run0 := by decide +kernel

private theorem box19941_9_gram103_run : box19941_9_gram99_right.bind (run row19941Orientation.signs 12 0xba71b1a7b7a1b74174bab75475ba74ba71baa5b4a1b454b1) = box19941_9_gram103_run0 :=
  box19941_9_gram103_run0_eq

def box19941_9_gram103 : Tree 12 := .close 12 0xba71b1a7b7a1b74174bab75475ba74ba71baa5b4a1b454b1
private theorem box19941_9_gram103_checked : box19941_9_gram103.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram99_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram103_run (by decide +kernel)

def box19941_9_gram99 : Tree 12 := .split 2 0xb07370b4 4 11 (53542328021613) box19941_9_gram100 box19941_9_gram103
private theorem box19941_9_gram99_checked : box19941_9_gram99.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram95_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram99_run box19941_9_gram99_left_eq box19941_9_gram99_right_eq box19941_9_gram100_checked box19941_9_gram103_checked

def box19941_9_gram95 : Tree 12 := .split 6 0xa25175ba74baa5b4a1b454b1 3 11 (-125735720950636) box19941_9_gram96 box19941_9_gram99
private theorem box19941_9_gram95_checked : box19941_9_gram95.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram87_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram95_run box19941_9_gram95_left_eq box19941_9_gram95_right_eq box19941_9_gram96_checked box19941_9_gram99_checked

def box19941_9_gram87 : Tree 12 := .split 2 0xb051b731 4 11 (41842886894570) box19941_9_gram88 box19941_9_gram95
private theorem box19941_9_gram87_checked : box19941_9_gram87.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram86_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram87_run box19941_9_gram87_left_eq box19941_9_gram87_right_eq box19941_9_gram88_checked box19941_9_gram95_checked

private def box19941_9_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram86_right.bind (run row19941Orientation.signs 13 0x65326320605265326320605250b1b073708187b381b3b051b731))).map Grid.toRows)
private def box19941_9_gram104_run0 : Option (Grid 12) := box19941_9_gram104_run0Rows.map Grid.ofRows
private theorem box19941_9_gram104_run0_eq : (box19941_9_gram86_right.bind (run row19941Orientation.signs 13 0x65326320605265326320605250b1b073708187b381b3b051b731)) = box19941_9_gram104_run0 := by decide +kernel

private theorem box19941_9_gram104_run : box19941_9_gram86_right.bind (run row19941Orientation.signs 13 0x65326320605265326320605250b1b073708187b381b3b051b731) = box19941_9_gram104_run0 :=
  box19941_9_gram104_run0_eq

private def box19941_9_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram104_run0 0 0 4 11 (41842886894570) false).map Grid.toRows)
private def box19941_9_gram104_left : Option (Grid 12) := box19941_9_gram104_leftRows.map Grid.ofRows
private theorem box19941_9_gram104_left_eq : splitChild? row19941Orientation.signs box19941_9_gram104_run0 0 0 4 11 (41842886894570) false = box19941_9_gram104_left := by decide +kernel

private def box19941_9_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram104_run0 0 0 4 11 (41842886894570) true).map Grid.toRows)
private def box19941_9_gram104_right : Option (Grid 12) := box19941_9_gram104_rightRows.map Grid.ofRows
private theorem box19941_9_gram104_right_eq : splitChild? row19941Orientation.signs box19941_9_gram104_run0 0 0 4 11 (41842886894570) true = box19941_9_gram104_right := by decide +kernel

private def box19941_9_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram104_left.bind (run row19941Orientation.signs 10 0xb671632061206052a341a5b4a1b450b454b143b1))).map Grid.toRows)
private def box19941_9_gram105_run0 : Option (Grid 12) := box19941_9_gram105_run0Rows.map Grid.ofRows
private theorem box19941_9_gram105_run0_eq : (box19941_9_gram104_left.bind (run row19941Orientation.signs 10 0xb671632061206052a341a5b4a1b450b454b143b1)) = box19941_9_gram105_run0 := by decide +kernel

private theorem box19941_9_gram105_run : box19941_9_gram104_left.bind (run row19941Orientation.signs 10 0xb671632061206052a341a5b4a1b450b454b143b1) = box19941_9_gram105_run0 :=
  box19941_9_gram105_run0_eq

private def box19941_9_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram105_run0 0 0 3 11 (-125735720950636) false).map Grid.toRows)
private def box19941_9_gram105_left : Option (Grid 12) := box19941_9_gram105_leftRows.map Grid.ofRows
private theorem box19941_9_gram105_left_eq : splitChild? row19941Orientation.signs box19941_9_gram105_run0 0 0 3 11 (-125735720950636) false = box19941_9_gram105_left := by decide +kernel

private def box19941_9_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram105_run0 0 0 3 11 (-125735720950636) true).map Grid.toRows)
private def box19941_9_gram105_right : Option (Grid 12) := box19941_9_gram105_rightRows.map Grid.ofRows
private theorem box19941_9_gram105_right_eq : splitChild? row19941Orientation.signs box19941_9_gram105_run0 0 0 3 11 (-125735720950636) true = box19941_9_gram105_right := by decide +kernel

private def box19941_9_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram105_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_9_gram106_run0 : Option (Grid 12) := box19941_9_gram106_run0Rows.map Grid.ofRows
private theorem box19941_9_gram106_run0_eq : (box19941_9_gram105_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_9_gram106_run0 := by decide +kernel

private theorem box19941_9_gram106_run : box19941_9_gram105_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_9_gram106_run0 :=
  box19941_9_gram106_run0_eq

def box19941_9_gram106 : Tree 12 := .close 1 0xb031
private theorem box19941_9_gram106_checked : box19941_9_gram106.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram105_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram106_run (by decide +kernel)

private def box19941_9_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram105_right.bind (run row19941Orientation.signs 32 0x8094906292719761618061b460b486949184b65480a3817360526532978184b064b06320b6a7a0b450b49184a0b3718381738073a6536052a051403184b043ba50b4a8b387b3a5b381b370b3b073))).map Grid.toRows)
private def box19941_9_gram107_run0 : Option (Grid 12) := box19941_9_gram107_run0Rows.map Grid.ofRows
private theorem box19941_9_gram107_run0_eq : (box19941_9_gram105_right.bind (run row19941Orientation.signs 32 0x8094906292719761618061b460b486949184b65480a3817360526532978184b064b06320b6a7a0b450b49184a0b3718381738073a6536052a051403184b043ba50b4a8b387b3a5b381b370b3b073)) = box19941_9_gram107_run0 := by decide +kernel

private def box19941_9_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram107_run0.bind (run row19941Orientation.signs 7 0x8094906292719761618061b460b4))).map Grid.toRows)
private def box19941_9_gram107_run32 : Option (Grid 12) := box19941_9_gram107_run32Rows.map Grid.ofRows
private theorem box19941_9_gram107_run32_eq : (box19941_9_gram107_run0.bind (run row19941Orientation.signs 7 0x8094906292719761618061b460b4)) = box19941_9_gram107_run32 := by decide +kernel

private theorem box19941_9_gram107_run : box19941_9_gram105_right.bind (run row19941Orientation.signs 39 0x8094906292719761618061b460b486949184b65480a3817360526532978184b064b06320b6a7a0b450b49184a0b3718381738073a6536052a051403184b043ba50b4a8b387b3a5b381b370b3b073) = box19941_9_gram107_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x8094906292719761618061b460b486949184b65480a3817360526532978184b064b06320b6a7a0b450b49184a0b3718381738073a6536052a051403184b043ba50b4a8b387b3a5b381b370b3b073 box19941_9_gram107_run0_eq (box19941_9_gram107_run32_eq)

def box19941_9_gram107 : Tree 12 := .close 39 0x8094906292719761618061b460b486949184b65480a3817360526532978184b064b06320b6a7a0b450b49184a0b3718381738073a6536052a051403184b043ba50b4a8b387b3a5b381b370b3b073
private theorem box19941_9_gram107_checked : box19941_9_gram107.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram105_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram107_run (by decide +kernel)

def box19941_9_gram105 : Tree 12 := .split 10 0xb671632061206052a341a5b4a1b450b454b143b1 3 11 (-125735720950636) box19941_9_gram106 box19941_9_gram107
private theorem box19941_9_gram105_checked : box19941_9_gram105.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram104_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram105_run box19941_9_gram105_left_eq box19941_9_gram105_right_eq box19941_9_gram106_checked box19941_9_gram107_checked

private def box19941_9_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram104_right.bind (run row19941Orientation.signs 32 0x40988094807390629271976184b097a6a67561b460b49184a964b65470b364b17261b05184b061b5a65350626532873163b061b460b4b6546532b67164b0b6a76375a653725361526532637575b4a97471838173605250b1a34174baa5b4a1b487b381b3b07354b143b1b341))).map Grid.toRows)
private def box19941_9_gram108_run0 : Option (Grid 12) := box19941_9_gram108_run0Rows.map Grid.ofRows
private theorem box19941_9_gram108_run0_eq : (box19941_9_gram104_right.bind (run row19941Orientation.signs 32 0x40988094807390629271976184b097a6a67561b460b49184a964b65470b364b17261b05184b061b5a65350626532873163b061b460b4b6546532b67164b0b6a76375a653725361526532637575b4a97471838173605250b1a34174baa5b4a1b487b381b3b07354b143b1b341)) = box19941_9_gram108_run0 := by decide +kernel

private def box19941_9_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram108_run0.bind (run row19941Orientation.signs 22 0x40988094807390629271976184b097a6a67561b460b49184a964b65470b364b17261b05184b061b5a6535062))).map Grid.toRows)
private def box19941_9_gram108_run32 : Option (Grid 12) := box19941_9_gram108_run32Rows.map Grid.ofRows
private theorem box19941_9_gram108_run32_eq : (box19941_9_gram108_run0.bind (run row19941Orientation.signs 22 0x40988094807390629271976184b097a6a67561b460b49184a964b65470b364b17261b05184b061b5a6535062)) = box19941_9_gram108_run32 := by decide +kernel

private theorem box19941_9_gram108_run : box19941_9_gram104_right.bind (run row19941Orientation.signs 54 0x40988094807390629271976184b097a6a67561b460b49184a964b65470b364b17261b05184b061b5a65350626532873163b061b460b4b6546532b67164b0b6a76375a653725361526532637575b4a97471838173605250b1a34174baa5b4a1b487b381b3b07354b143b1b341) = box19941_9_gram108_run32 :=
  run_from_eq row19941Orientation.signs 32 22 0x40988094807390629271976184b097a6a67561b460b49184a964b65470b364b17261b05184b061b5a65350626532873163b061b460b4b6546532b67164b0b6a76375a653725361526532637575b4a97471838173605250b1a34174baa5b4a1b487b381b3b07354b143b1b341 box19941_9_gram108_run0_eq (box19941_9_gram108_run32_eq)

def box19941_9_gram108 : Tree 12 := .close 54 0x40988094807390629271976184b097a6a67561b460b49184a964b65470b364b17261b05184b061b5a65350626532873163b061b460b4b6546532b67164b0b6a76375a653725361526532637575b4a97471838173605250b1a34174baa5b4a1b487b381b3b07354b143b1b341
private theorem box19941_9_gram108_checked : box19941_9_gram108.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram104_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram108_run (by decide +kernel)

def box19941_9_gram104 : Tree 12 := .split 13 0x65326320605265326320605250b1b073708187b381b3b051b731 4 11 (41842886894570) box19941_9_gram105 box19941_9_gram108
private theorem box19941_9_gram104_checked : box19941_9_gram104.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram86_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram104_run box19941_9_gram104_left_eq box19941_9_gram104_right_eq box19941_9_gram105_checked box19941_9_gram108_checked

def box19941_9_gram86 : Tree 12 := .split 0 0x0 1 11 (88640651402743) box19941_9_gram87 box19941_9_gram104
private theorem box19941_9_gram86_checked : box19941_9_gram86.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram84_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram86_run box19941_9_gram86_left_eq box19941_9_gram86_right_eq box19941_9_gram87_checked box19941_9_gram104_checked

def box19941_9_gram84 : Tree 12 := .split 1 0xb341 3 11 (-139431908244440) box19941_9_gram85 box19941_9_gram86
theorem box19941_9_gram84_checked : box19941_9_gram84.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram83_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram84_run box19941_9_gram84_left_eq box19941_9_gram84_right_eq box19941_9_gram85_checked box19941_9_gram86_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
