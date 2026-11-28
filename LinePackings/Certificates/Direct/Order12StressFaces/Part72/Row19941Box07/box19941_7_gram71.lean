module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box07.Bounds

/-! # Gram checks for row 19941 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_7_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram3_right.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_7_gram71_run0 : Option (Grid 12) := box19941_7_gram71_run0Rows.map Grid.ofRows
private theorem box19941_7_gram71_run0_eq : (box19941_7_gram3_right.bind (run row19941Orientation.signs 1 0xb731)) = box19941_7_gram71_run0 := by decide +kernel

private theorem box19941_7_gram71_run : box19941_7_gram3_right.bind (run row19941Orientation.signs 1 0xb731) = box19941_7_gram71_run0 :=
  box19941_7_gram71_run0_eq

private def box19941_7_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram71_run0 0 0 4 11 (64341176766531) false).map Grid.toRows)
private def box19941_7_gram71_left : Option (Grid 12) := box19941_7_gram71_leftRows.map Grid.ofRows
private theorem box19941_7_gram71_left_eq : splitChild? row19941Orientation.signs box19941_7_gram71_run0 0 0 4 11 (64341176766531) false = box19941_7_gram71_left := by decide +kernel

private def box19941_7_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram71_run0 0 0 4 11 (64341176766531) true).map Grid.toRows)
private def box19941_7_gram71_right : Option (Grid 12) := box19941_7_gram71_rightRows.map Grid.ofRows
private theorem box19941_7_gram71_right_eq : splitChild? row19941Orientation.signs box19941_7_gram71_run0 0 0 4 11 (64341176766531) true = box19941_7_gram71_right := by decide +kernel

private def box19941_7_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram71_left.bind (run row19941Orientation.signs 1 0xb341))).map Grid.toRows)
private def box19941_7_gram72_run0 : Option (Grid 12) := box19941_7_gram72_run0Rows.map Grid.ofRows
private theorem box19941_7_gram72_run0_eq : (box19941_7_gram71_left.bind (run row19941Orientation.signs 1 0xb341)) = box19941_7_gram72_run0 := by decide +kernel

private theorem box19941_7_gram72_run : box19941_7_gram71_left.bind (run row19941Orientation.signs 1 0xb341) = box19941_7_gram72_run0 :=
  box19941_7_gram72_run0_eq

private def box19941_7_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram72_run0 0 0 3 11 (-139775994232169) false).map Grid.toRows)
private def box19941_7_gram72_left : Option (Grid 12) := box19941_7_gram72_leftRows.map Grid.ofRows
private theorem box19941_7_gram72_left_eq : splitChild? row19941Orientation.signs box19941_7_gram72_run0 0 0 3 11 (-139775994232169) false = box19941_7_gram72_left := by decide +kernel

private def box19941_7_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram72_run0 0 0 3 11 (-139775994232169) true).map Grid.toRows)
private def box19941_7_gram72_right : Option (Grid 12) := box19941_7_gram72_rightRows.map Grid.ofRows
private theorem box19941_7_gram72_right_eq : splitChild? row19941Orientation.signs box19941_7_gram72_run0 0 0 3 11 (-139775994232169) true = box19941_7_gram72_right := by decide +kernel

private def box19941_7_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram72_left.bind (run row19941Orientation.signs 32 0x843143b0b4908490b9804310409890626052603292b150b1403184b0b98021303210b265918481b3b1838173b0738073b2532153906260526532603253b143b150b19081b971b6714371b341b73187319231b0319031703184b021303210918487b381b3b18371838173b07380732153b341873184b02130321087b381b3b0738073215353b14371b341b7318731b0317031b18371838173708193b887b381b3))).map Grid.toRows)
private def box19941_7_gram73_run0 : Option (Grid 12) := box19941_7_gram73_run0Rows.map Grid.ofRows
private theorem box19941_7_gram73_run0_eq : (box19941_7_gram72_left.bind (run row19941Orientation.signs 32 0x843143b0b4908490b9804310409890626052603292b150b1403184b0b98021303210b265918481b3b1838173b0738073b2532153906260526532603253b143b150b19081b971b6714371b341b73187319231b0319031703184b021303210918487b381b3b18371838173b07380732153b341873184b02130321087b381b3b0738073215353b14371b341b7318731b0317031b18371838173708193b887b381b3)) = box19941_7_gram73_run0 := by decide +kernel

private def box19941_7_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram73_run0.bind (run row19941Orientation.signs 32 0x843143b0b4908490b9804310409890626052603292b150b1403184b0b98021303210b265918481b3b1838173b0738073b2532153906260526532603253b143b150b19081b971b6714371b341b73187319231b0319031703184b0213032109184))).map Grid.toRows)
private def box19941_7_gram73_run32 : Option (Grid 12) := box19941_7_gram73_run32Rows.map Grid.ofRows
private theorem box19941_7_gram73_run32_eq : (box19941_7_gram73_run0.bind (run row19941Orientation.signs 32 0x843143b0b4908490b9804310409890626052603292b150b1403184b0b98021303210b265918481b3b1838173b0738073b2532153906260526532603253b143b150b19081b971b6714371b341b73187319231b0319031703184b0213032109184)) = box19941_7_gram73_run32 := by decide +kernel

private def box19941_7_gram73_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram73_run32.bind (run row19941Orientation.signs 16 0x843143b0b4908490b9804310409890626052603292b150b1403184b0b9802130))).map Grid.toRows)
private def box19941_7_gram73_run64 : Option (Grid 12) := box19941_7_gram73_run64Rows.map Grid.ofRows
private theorem box19941_7_gram73_run64_eq : (box19941_7_gram73_run32.bind (run row19941Orientation.signs 16 0x843143b0b4908490b9804310409890626052603292b150b1403184b0b9802130)) = box19941_7_gram73_run64 := by decide +kernel

private theorem box19941_7_gram73_run : box19941_7_gram72_left.bind (run row19941Orientation.signs 80 0x843143b0b4908490b9804310409890626052603292b150b1403184b0b98021303210b265918481b3b1838173b0738073b2532153906260526532603253b143b150b19081b971b6714371b341b73187319231b0319031703184b021303210918487b381b3b18371838173b07380732153b341873184b02130321087b381b3b0738073215353b14371b341b7318731b0317031b18371838173708193b887b381b3) = box19941_7_gram73_run64 :=
  run_from_eq row19941Orientation.signs 32 48 0x843143b0b4908490b9804310409890626052603292b150b1403184b0b98021303210b265918481b3b1838173b0738073b2532153906260526532603253b143b150b19081b971b6714371b341b73187319231b0319031703184b021303210918487b381b3b18371838173b07380732153b341873184b02130321087b381b3b0738073215353b14371b341b7318731b0317031b18371838173708193b887b381b3 box19941_7_gram73_run0_eq (run_from_eq row19941Orientation.signs 32 16 0x843143b0b4908490b9804310409890626052603292b150b1403184b0b98021303210b265918481b3b1838173b0738073b2532153906260526532603253b143b150b19081b971b6714371b341b73187319231b0319031703184b0213032109184 box19941_7_gram73_run32_eq (box19941_7_gram73_run64_eq))

def box19941_7_gram73 : Tree 12 := .close 80 0x843143b0b4908490b9804310409890626052603292b150b1403184b0b98021303210b265918481b3b1838173b0738073b2532153906260526532603253b143b150b19081b971b6714371b341b73187319231b0319031703184b021303210918487b381b3b18371838173b07380732153b341873184b02130321087b381b3b0738073215353b14371b341b7318731b0317031b18371838173708193b887b381b3
private theorem box19941_7_gram73_checked : box19941_7_gram73.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram72_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram73_run (by decide +kernel)

private theorem box19941_7_gram74_run : box19941_7_gram72_right.bind (run row19941Orientation.signs 0 0x0) = box19941_7_gram72_right :=
  run_from_zero row19941Orientation.signs 0 box19941_7_gram72_right

private def box19941_7_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram72_right 0 0 1 11 (87828585099816) false).map Grid.toRows)
private def box19941_7_gram74_left : Option (Grid 12) := box19941_7_gram74_leftRows.map Grid.ofRows
private theorem box19941_7_gram74_left_eq : splitChild? row19941Orientation.signs box19941_7_gram72_right 0 0 1 11 (87828585099816) false = box19941_7_gram74_left := by decide +kernel

private def box19941_7_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram72_right 0 0 1 11 (87828585099816) true).map Grid.toRows)
private def box19941_7_gram74_right : Option (Grid 12) := box19941_7_gram74_rightRows.map Grid.ofRows
private theorem box19941_7_gram74_right_eq : splitChild? row19941Orientation.signs box19941_7_gram72_right 0 0 1 11 (87828585099816) true = box19941_7_gram74_right := by decide +kernel

private def box19941_7_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram74_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_7_gram75_run0 : Option (Grid 12) := box19941_7_gram75_run0Rows.map Grid.ofRows
private theorem box19941_7_gram75_run0_eq : (box19941_7_gram74_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_7_gram75_run0 := by decide +kernel

private theorem box19941_7_gram75_run : box19941_7_gram74_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_7_gram75_run0 :=
  box19941_7_gram75_run0_eq

private def box19941_7_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram75_run0 0 0 4 11 (40853768433245) false).map Grid.toRows)
private def box19941_7_gram75_left : Option (Grid 12) := box19941_7_gram75_leftRows.map Grid.ofRows
private theorem box19941_7_gram75_left_eq : splitChild? row19941Orientation.signs box19941_7_gram75_run0 0 0 4 11 (40853768433245) false = box19941_7_gram75_left := by decide +kernel

private def box19941_7_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram75_run0 0 0 4 11 (40853768433245) true).map Grid.toRows)
private def box19941_7_gram75_right : Option (Grid 12) := box19941_7_gram75_rightRows.map Grid.ofRows
private theorem box19941_7_gram75_right_eq : splitChild? row19941Orientation.signs box19941_7_gram75_run0 0 0 4 11 (40853768433245) true = box19941_7_gram75_right := by decide +kernel

private theorem box19941_7_gram76_run : box19941_7_gram75_left.bind (run row19941Orientation.signs 0 0x0) = box19941_7_gram75_left :=
  run_from_zero row19941Orientation.signs 0 box19941_7_gram75_left

private def box19941_7_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram75_left 0 0 3 11 (-125545993832636) false).map Grid.toRows)
private def box19941_7_gram76_left : Option (Grid 12) := box19941_7_gram76_leftRows.map Grid.ofRows
private theorem box19941_7_gram76_left_eq : splitChild? row19941Orientation.signs box19941_7_gram75_left 0 0 3 11 (-125545993832636) false = box19941_7_gram76_left := by decide +kernel

private def box19941_7_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram75_left 0 0 3 11 (-125545993832636) true).map Grid.toRows)
private def box19941_7_gram76_right : Option (Grid 12) := box19941_7_gram76_rightRows.map Grid.ofRows
private theorem box19941_7_gram76_right_eq : splitChild? row19941Orientation.signs box19941_7_gram75_left 0 0 3 11 (-125545993832636) true = box19941_7_gram76_right := by decide +kernel

private def box19941_7_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram76_left.bind (run row19941Orientation.signs 9 0x6532657171838173b073708193b887b381b3))).map Grid.toRows)
private def box19941_7_gram77_run0 : Option (Grid 12) := box19941_7_gram77_run0Rows.map Grid.ofRows
private theorem box19941_7_gram77_run0_eq : (box19941_7_gram76_left.bind (run row19941Orientation.signs 9 0x6532657171838173b073708193b887b381b3)) = box19941_7_gram77_run0 := by decide +kernel

private theorem box19941_7_gram77_run : box19941_7_gram76_left.bind (run row19941Orientation.signs 9 0x6532657171838173b073708193b887b381b3) = box19941_7_gram77_run0 :=
  box19941_7_gram77_run0_eq

private def box19941_7_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram77_run0 0 0 1 11 (76084880933173) false).map Grid.toRows)
private def box19941_7_gram77_left : Option (Grid 12) := box19941_7_gram77_leftRows.map Grid.ofRows
private theorem box19941_7_gram77_left_eq : splitChild? row19941Orientation.signs box19941_7_gram77_run0 0 0 1 11 (76084880933173) false = box19941_7_gram77_left := by decide +kernel

private def box19941_7_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram77_run0 0 0 1 11 (76084880933173) true).map Grid.toRows)
private def box19941_7_gram77_right : Option (Grid 12) := box19941_7_gram77_rightRows.map Grid.ofRows
private theorem box19941_7_gram77_right_eq : splitChild? row19941Orientation.signs box19941_7_gram77_run0 0 0 1 11 (76084880933173) true = box19941_7_gram77_right := by decide +kernel

private def box19941_7_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram77_left.bind (run row19941Orientation.signs 25 0x80949062923193b8b94090629231903160b491846052653250b184b064b06320b073b652605250b140b1b671b251b051b731))).map Grid.toRows)
private def box19941_7_gram78_run0 : Option (Grid 12) := box19941_7_gram78_run0Rows.map Grid.ofRows
private theorem box19941_7_gram78_run0_eq : (box19941_7_gram77_left.bind (run row19941Orientation.signs 25 0x80949062923193b8b94090629231903160b491846052653250b184b064b06320b073b652605250b140b1b671b251b051b731)) = box19941_7_gram78_run0 := by decide +kernel

private theorem box19941_7_gram78_run : box19941_7_gram77_left.bind (run row19941Orientation.signs 25 0x80949062923193b8b94090629231903160b491846052653250b184b064b06320b073b652605250b140b1b671b251b051b731) = box19941_7_gram78_run0 :=
  box19941_7_gram78_run0_eq

def box19941_7_gram78 : Tree 12 := .close 25 0x80949062923193b8b94090629231903160b491846052653250b184b064b06320b073b652605250b140b1b671b251b051b731
private theorem box19941_7_gram78_checked : box19941_7_gram78.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram77_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram78_run (by decide +kernel)

private def box19941_7_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram77_right.bind (run row19941Orientation.signs 29 0x64988496869486b084b064b0b6a7b6548073a6536052653250b140b1b671a34140316320a5b4a1b487b370b3b073605254b143b150b1b731b031))).map Grid.toRows)
private def box19941_7_gram79_run0 : Option (Grid 12) := box19941_7_gram79_run0Rows.map Grid.ofRows
private theorem box19941_7_gram79_run0_eq : (box19941_7_gram77_right.bind (run row19941Orientation.signs 29 0x64988496869486b084b064b0b6a7b6548073a6536052653250b140b1b671a34140316320a5b4a1b487b370b3b073605254b143b150b1b731b031)) = box19941_7_gram79_run0 := by decide +kernel

private theorem box19941_7_gram79_run : box19941_7_gram77_right.bind (run row19941Orientation.signs 29 0x64988496869486b084b064b0b6a7b6548073a6536052653250b140b1b671a34140316320a5b4a1b487b370b3b073605254b143b150b1b731b031) = box19941_7_gram79_run0 :=
  box19941_7_gram79_run0_eq

def box19941_7_gram79 : Tree 12 := .close 29 0x64988496869486b084b064b0b6a7b6548073a6536052653250b140b1b671a34140316320a5b4a1b487b370b3b073605254b143b150b1b731b031
private theorem box19941_7_gram79_checked : box19941_7_gram79.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram77_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram79_run (by decide +kernel)

def box19941_7_gram77 : Tree 12 := .split 9 0x6532657171838173b073708193b887b381b3 1 11 (76084880933173) box19941_7_gram78 box19941_7_gram79
private theorem box19941_7_gram77_checked : box19941_7_gram77.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram76_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram77_run box19941_7_gram77_left_eq box19941_7_gram77_right_eq box19941_7_gram78_checked box19941_7_gram79_checked

private def box19941_7_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram76_right.bind (run row19941Orientation.signs 8 0x65326320605250b1b073708187b381b3))).map Grid.toRows)
private def box19941_7_gram80_run0 : Option (Grid 12) := box19941_7_gram80_run0Rows.map Grid.ofRows
private theorem box19941_7_gram80_run0_eq : (box19941_7_gram76_right.bind (run row19941Orientation.signs 8 0x65326320605250b1b073708187b381b3)) = box19941_7_gram80_run0 := by decide +kernel

private theorem box19941_7_gram80_run : box19941_7_gram76_right.bind (run row19941Orientation.signs 8 0x65326320605250b1b073708187b381b3) = box19941_7_gram80_run0 :=
  box19941_7_gram80_run0_eq

private def box19941_7_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram80_run0 0 0 1 11 (76084880933173) false).map Grid.toRows)
private def box19941_7_gram80_left : Option (Grid 12) := box19941_7_gram80_leftRows.map Grid.ofRows
private theorem box19941_7_gram80_left_eq : splitChild? row19941Orientation.signs box19941_7_gram80_run0 0 0 1 11 (76084880933173) false = box19941_7_gram80_left := by decide +kernel

private def box19941_7_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram80_run0 0 0 1 11 (76084880933173) true).map Grid.toRows)
private def box19941_7_gram80_right : Option (Grid 12) := box19941_7_gram80_rightRows.map Grid.ofRows
private theorem box19941_7_gram80_right_eq : splitChild? row19941Orientation.signs box19941_7_gram80_run0 0 0 1 11 (76084880933173) true = box19941_7_gram80_right := by decide +kernel

private def box19941_7_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram80_left.bind (run row19941Orientation.signs 23 0x54606540652060b46052653250b140b1b671b03164b0b7306320b073b652605254b170b150b140b1b671b251b051))).map Grid.toRows)
private def box19941_7_gram81_run0 : Option (Grid 12) := box19941_7_gram81_run0Rows.map Grid.ofRows
private theorem box19941_7_gram81_run0_eq : (box19941_7_gram80_left.bind (run row19941Orientation.signs 23 0x54606540652060b46052653250b140b1b671b03164b0b7306320b073b652605254b170b150b140b1b671b251b051)) = box19941_7_gram81_run0 := by decide +kernel

private theorem box19941_7_gram81_run : box19941_7_gram80_left.bind (run row19941Orientation.signs 23 0x54606540652060b46052653250b140b1b671b03164b0b7306320b073b652605254b170b150b140b1b671b251b051) = box19941_7_gram81_run0 :=
  box19941_7_gram81_run0_eq

def box19941_7_gram81 : Tree 12 := .close 23 0x54606540652060b46052653250b140b1b671b03164b0b7306320b073b652605254b170b150b140b1b671b251b051
private theorem box19941_7_gram81_checked : box19941_7_gram81.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram80_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram81_run (by decide +kernel)

private def box19941_7_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram80_right.bind (run row19941Orientation.signs 32 0xb421429642b521b5b26592659564b2a3a263b6536532954164b063b0b630b6a760b49184b654a632653264b0b6806320b6a7869480b3b073a653a253605250b140b1b671a34184b064b0b730b07361526052653270b150b17081b671435163206120a2b5a5b4a1b481b3b073b652605254b150b1b251b051b731))).map Grid.toRows)
private def box19941_7_gram82_run0 : Option (Grid 12) := box19941_7_gram82_run0Rows.map Grid.ofRows
private theorem box19941_7_gram82_run0_eq : (box19941_7_gram80_right.bind (run row19941Orientation.signs 32 0xb421429642b521b5b26592659564b2a3a263b6536532954164b063b0b630b6a760b49184b654a632653264b0b6806320b6a7869480b3b073a653a253605250b140b1b671a34184b064b0b730b07361526052653270b150b17081b671435163206120a2b5a5b4a1b481b3b073b652605254b150b1b251b051b731)) = box19941_7_gram82_run0 := by decide +kernel

private def box19941_7_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram82_run0.bind (run row19941Orientation.signs 29 0xb421429642b521b5b26592659564b2a3a263b6536532954164b063b0b630b6a760b49184b654a632653264b0b6806320b6a7869480b3b073a653))).map Grid.toRows)
private def box19941_7_gram82_run32 : Option (Grid 12) := box19941_7_gram82_run32Rows.map Grid.ofRows
private theorem box19941_7_gram82_run32_eq : (box19941_7_gram82_run0.bind (run row19941Orientation.signs 29 0xb421429642b521b5b26592659564b2a3a263b6536532954164b063b0b630b6a760b49184b654a632653264b0b6806320b6a7869480b3b073a653)) = box19941_7_gram82_run32 := by decide +kernel

private theorem box19941_7_gram82_run : box19941_7_gram80_right.bind (run row19941Orientation.signs 61 0xb421429642b521b5b26592659564b2a3a263b6536532954164b063b0b630b6a760b49184b654a632653264b0b6806320b6a7869480b3b073a653a253605250b140b1b671a34184b064b0b730b07361526052653270b150b17081b671435163206120a2b5a5b4a1b481b3b073b652605254b150b1b251b051b731) = box19941_7_gram82_run32 :=
  run_from_eq row19941Orientation.signs 32 29 0xb421429642b521b5b26592659564b2a3a263b6536532954164b063b0b630b6a760b49184b654a632653264b0b6806320b6a7869480b3b073a653a253605250b140b1b671a34184b064b0b730b07361526052653270b150b17081b671435163206120a2b5a5b4a1b481b3b073b652605254b150b1b251b051b731 box19941_7_gram82_run0_eq (box19941_7_gram82_run32_eq)

def box19941_7_gram82 : Tree 12 := .close 61 0xb421429642b521b5b26592659564b2a3a263b6536532954164b063b0b630b6a760b49184b654a632653264b0b6806320b6a7869480b3b073a653a253605250b140b1b671a34184b064b0b730b07361526052653270b150b17081b671435163206120a2b5a5b4a1b481b3b073b652605254b150b1b251b051b731
private theorem box19941_7_gram82_checked : box19941_7_gram82.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram80_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram82_run (by decide +kernel)

def box19941_7_gram80 : Tree 12 := .split 8 0x65326320605250b1b073708187b381b3 1 11 (76084880933173) box19941_7_gram81 box19941_7_gram82
private theorem box19941_7_gram80_checked : box19941_7_gram80.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram76_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram80_run box19941_7_gram80_left_eq box19941_7_gram80_right_eq box19941_7_gram81_checked box19941_7_gram82_checked

def box19941_7_gram76 : Tree 12 := .split 0 0x0 3 11 (-125545993832636) box19941_7_gram77 box19941_7_gram80
private theorem box19941_7_gram76_checked : box19941_7_gram76.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram75_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram76_run box19941_7_gram76_left_eq box19941_7_gram76_right_eq box19941_7_gram77_checked box19941_7_gram80_checked

private def box19941_7_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram75_right.bind (run row19941Orientation.signs 26 0x75ba74ba70b4b754b07374ba70b4b754b07375ba74ba70b4b75474bab754a34174bab7544351a05175ba74baa5b4a1b474b154b1))).map Grid.toRows)
private def box19941_7_gram83_run0 : Option (Grid 12) := box19941_7_gram83_run0Rows.map Grid.ofRows
private theorem box19941_7_gram83_run0_eq : (box19941_7_gram75_right.bind (run row19941Orientation.signs 26 0x75ba74ba70b4b754b07374ba70b4b754b07375ba74ba70b4b75474bab754a34174bab7544351a05175ba74baa5b4a1b474b154b1)) = box19941_7_gram83_run0 := by decide +kernel

private theorem box19941_7_gram83_run : box19941_7_gram75_right.bind (run row19941Orientation.signs 26 0x75ba74ba70b4b754b07374ba70b4b754b07375ba74ba70b4b75474bab754a34174bab7544351a05175ba74baa5b4a1b474b154b1) = box19941_7_gram83_run0 :=
  box19941_7_gram83_run0_eq

private def box19941_7_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram83_run0 0 0 3 11 (-125545993832636) false).map Grid.toRows)
private def box19941_7_gram83_left : Option (Grid 12) := box19941_7_gram83_leftRows.map Grid.ofRows
private theorem box19941_7_gram83_left_eq : splitChild? row19941Orientation.signs box19941_7_gram83_run0 0 0 3 11 (-125545993832636) false = box19941_7_gram83_left := by decide +kernel

private def box19941_7_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram83_run0 0 0 3 11 (-125545993832636) true).map Grid.toRows)
private def box19941_7_gram83_right : Option (Grid 12) := box19941_7_gram83_rightRows.map Grid.ofRows
private theorem box19941_7_gram83_right_eq : splitChild? row19941Orientation.signs box19941_7_gram83_run0 0 0 3 11 (-125545993832636) true = box19941_7_gram83_right := by decide +kernel

private def box19941_7_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram83_left.bind (run row19941Orientation.signs 28 0xb6a7a67464b1612061b460b464b1b6716120b6a7a653653263206052653250b140b16320b073605250b1703174ba71baa3b770b4b073b731))).map Grid.toRows)
private def box19941_7_gram84_run0 : Option (Grid 12) := box19941_7_gram84_run0Rows.map Grid.ofRows
private theorem box19941_7_gram84_run0_eq : (box19941_7_gram83_left.bind (run row19941Orientation.signs 28 0xb6a7a67464b1612061b460b464b1b6716120b6a7a653653263206052653250b140b16320b073605250b1703174ba71baa3b770b4b073b731)) = box19941_7_gram84_run0 := by decide +kernel

private theorem box19941_7_gram84_run : box19941_7_gram83_left.bind (run row19941Orientation.signs 28 0xb6a7a67464b1612061b460b464b1b6716120b6a7a653653263206052653250b140b16320b073605250b1703174ba71baa3b770b4b073b731) = box19941_7_gram84_run0 :=
  box19941_7_gram84_run0_eq

private def box19941_7_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram84_run0 0 0 4 11 (52597472599888) false).map Grid.toRows)
private def box19941_7_gram84_left : Option (Grid 12) := box19941_7_gram84_leftRows.map Grid.ofRows
private theorem box19941_7_gram84_left_eq : splitChild? row19941Orientation.signs box19941_7_gram84_run0 0 0 4 11 (52597472599888) false = box19941_7_gram84_left := by decide +kernel

private def box19941_7_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram84_run0 0 0 4 11 (52597472599888) true).map Grid.toRows)
private def box19941_7_gram84_right : Option (Grid 12) := box19941_7_gram84_rightRows.map Grid.ofRows
private theorem box19941_7_gram84_right_eq : splitChild? row19941Orientation.signs box19941_7_gram84_run0 0 0 4 11 (52597472599888) true = box19941_7_gram84_right := by decide +kernel

private def box19941_7_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram84_left.bind (run row19941Orientation.signs 32 0x654054ba649840b68496a5768694b654a654b054756250626532726186b084b064b063b0531061b460b4b654b0545062653264b063b06370b6a760b4b654a653653264b1b68063706120b6a761b460b48694a6536052653275b164b1a3417031b680612071ba6375a5b475b4a1b461b460b450b4869454b143b1b67184b064b0))).map Grid.toRows)
private def box19941_7_gram85_run0 : Option (Grid 12) := box19941_7_gram85_run0Rows.map Grid.ofRows
private theorem box19941_7_gram85_run0_eq : (box19941_7_gram84_left.bind (run row19941Orientation.signs 32 0x654054ba649840b68496a5768694b654a654b054756250626532726186b084b064b063b0531061b460b4b654b0545062653264b063b06370b6a760b4b654a653653264b1b68063706120b6a761b460b48694a6536052653275b164b1a3417031b680612071ba6375a5b475b4a1b461b460b450b4869454b143b1b67184b064b0)) = box19941_7_gram85_run0 := by decide +kernel

private def box19941_7_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram85_run0.bind (run row19941Orientation.signs 32 0x654054ba649840b68496a5768694b654a654b054756250626532726186b084b064b063b0531061b460b4b654b0545062653264b063b06370b6a760b4b654a653))).map Grid.toRows)
private def box19941_7_gram85_run32 : Option (Grid 12) := box19941_7_gram85_run32Rows.map Grid.ofRows
private theorem box19941_7_gram85_run32_eq : (box19941_7_gram85_run0.bind (run row19941Orientation.signs 32 0x654054ba649840b68496a5768694b654a654b054756250626532726186b084b064b063b0531061b460b4b654b0545062653264b063b06370b6a760b4b654a653)) = box19941_7_gram85_run32 := by decide +kernel

private theorem box19941_7_gram85_run : box19941_7_gram84_left.bind (run row19941Orientation.signs 64 0x654054ba649840b68496a5768694b654a654b054756250626532726186b084b064b063b0531061b460b4b654b0545062653264b063b06370b6a760b4b654a653653264b1b68063706120b6a761b460b48694a6536052653275b164b1a3417031b680612071ba6375a5b475b4a1b461b460b450b4869454b143b1b67184b064b0) = box19941_7_gram85_run32 :=
  run_from_eq row19941Orientation.signs 32 32 0x654054ba649840b68496a5768694b654a654b054756250626532726186b084b064b063b0531061b460b4b654b0545062653264b063b06370b6a760b4b654a653653264b1b68063706120b6a761b460b48694a6536052653275b164b1a3417031b680612071ba6375a5b475b4a1b461b460b450b4869454b143b1b67184b064b0 box19941_7_gram85_run0_eq (box19941_7_gram85_run32_eq)

def box19941_7_gram85 : Tree 12 := .close 64 0x654054ba649840b68496a5768694b654a654b054756250626532726186b084b064b063b0531061b460b4b654b0545062653264b063b06370b6a760b4b654a653653264b1b68063706120b6a761b460b48694a6536052653275b164b1a3417031b680612071ba6375a5b475b4a1b461b460b450b4869454b143b1b67184b064b0
private theorem box19941_7_gram85_checked : box19941_7_gram85.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram84_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram85_run (by decide +kernel)

private def box19941_7_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram84_right.bind (run row19941Orientation.signs 7 0xba71b74174ba71baa1b4b74174ba))).map Grid.toRows)
private def box19941_7_gram86_run0 : Option (Grid 12) := box19941_7_gram86_run0Rows.map Grid.ofRows
private theorem box19941_7_gram86_run0_eq : (box19941_7_gram84_right.bind (run row19941Orientation.signs 7 0xba71b74174ba71baa1b4b74174ba)) = box19941_7_gram86_run0 := by decide +kernel

private theorem box19941_7_gram86_run : box19941_7_gram84_right.bind (run row19941Orientation.signs 7 0xba71b74174ba71baa1b4b74174ba) = box19941_7_gram86_run0 :=
  box19941_7_gram86_run0_eq

def box19941_7_gram86 : Tree 12 := .close 7 0xba71b74174ba71baa1b4b74174ba
private theorem box19941_7_gram86_checked : box19941_7_gram86.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram84_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram86_run (by decide +kernel)

def box19941_7_gram84 : Tree 12 := .split 28 0xb6a7a67464b1612061b460b464b1b6716120b6a7a653653263206052653250b140b16320b073605250b1703174ba71baa3b770b4b073b731 4 11 (52597472599888) box19941_7_gram85 box19941_7_gram86
private theorem box19941_7_gram84_checked : box19941_7_gram84.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram83_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram84_run box19941_7_gram84_left_eq box19941_7_gram84_right_eq box19941_7_gram85_checked box19941_7_gram86_checked

private def box19941_7_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram83_right.bind (run row19941Orientation.signs 32 0xb6a76532b671632074bab073a65361526052653250b140b1b730632071bab0736052653250b1b7306320b073b73070b171bab754b073605270b175ba74ba71ba50b4b754b073))).map Grid.toRows)
private def box19941_7_gram87_run0 : Option (Grid 12) := box19941_7_gram87_run0Rows.map Grid.ofRows
private theorem box19941_7_gram87_run0_eq : (box19941_7_gram83_right.bind (run row19941Orientation.signs 32 0xb6a76532b671632074bab073a65361526052653250b140b1b730632071bab0736052653250b1b7306320b073b73070b171bab754b073605270b175ba74ba71ba50b4b754b073)) = box19941_7_gram87_run0 := by decide +kernel

private def box19941_7_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram87_run0.bind (run row19941Orientation.signs 3 0xb6a76532b671))).map Grid.toRows)
private def box19941_7_gram87_run32 : Option (Grid 12) := box19941_7_gram87_run32Rows.map Grid.ofRows
private theorem box19941_7_gram87_run32_eq : (box19941_7_gram87_run0.bind (run row19941Orientation.signs 3 0xb6a76532b671)) = box19941_7_gram87_run32 := by decide +kernel

private theorem box19941_7_gram87_run : box19941_7_gram83_right.bind (run row19941Orientation.signs 35 0xb6a76532b671632074bab073a65361526052653250b140b1b730632071bab0736052653250b1b7306320b073b73070b171bab754b073605270b175ba74ba71ba50b4b754b073) = box19941_7_gram87_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0xb6a76532b671632074bab073a65361526052653250b140b1b730632071bab0736052653250b1b7306320b073b73070b171bab754b073605270b175ba74ba71ba50b4b754b073 box19941_7_gram87_run0_eq (box19941_7_gram87_run32_eq)

private def box19941_7_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram87_run32 0 0 4 11 (52597472599888) false).map Grid.toRows)
private def box19941_7_gram87_left : Option (Grid 12) := box19941_7_gram87_leftRows.map Grid.ofRows
private theorem box19941_7_gram87_left_eq : splitChild? row19941Orientation.signs box19941_7_gram87_run32 0 0 4 11 (52597472599888) false = box19941_7_gram87_left := by decide +kernel

private def box19941_7_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram87_run32 0 0 4 11 (52597472599888) true).map Grid.toRows)
private def box19941_7_gram87_right : Option (Grid 12) := box19941_7_gram87_rightRows.map Grid.ofRows
private theorem box19941_7_gram87_right_eq : splitChild? row19941Orientation.signs box19941_7_gram87_run32 0 0 4 11 (52597472599888) true = box19941_7_gram87_right := by decide +kernel

private def box19941_7_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram87_left.bind (run row19941Orientation.signs 32 0xb6a3b65365325361a3b063b061b0b6a0a360b6305310a076a67561b4a0b460b450b4b654a654b054b07350626052653240b1703164b063b060b450b4b754b654b0736052653240b164b0b68074ba71bab6a7637560b450b48694b754b073a6536532b671a341703164b0612074ba71bab6a7637560b4b754a6536052b6714351a341612075ba71baa5b4a1b460b450b454b184b0))).map Grid.toRows)
private def box19941_7_gram88_run0 : Option (Grid 12) := box19941_7_gram88_run0Rows.map Grid.ofRows
private theorem box19941_7_gram88_run0_eq : (box19941_7_gram87_left.bind (run row19941Orientation.signs 32 0xb6a3b65365325361a3b063b061b0b6a0a360b6305310a076a67561b4a0b460b450b4b654a654b054b07350626052653240b1703164b063b060b450b4b754b654b0736052653240b164b0b68074ba71bab6a7637560b450b48694b754b073a6536532b671a341703164b0612074ba71bab6a7637560b4b754a6536052b6714351a341612075ba71baa5b4a1b460b450b454b184b0)) = box19941_7_gram88_run0 := by decide +kernel

private def box19941_7_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram88_run0.bind (run row19941Orientation.signs 32 0xb6a3b65365325361a3b063b061b0b6a0a360b6305310a076a67561b4a0b460b450b4b654a654b054b07350626052653240b1703164b063b060b450b4b754b654b0736052653240b164b0b68074ba71bab6a76375))).map Grid.toRows)
private def box19941_7_gram88_run32 : Option (Grid 12) := box19941_7_gram88_run32Rows.map Grid.ofRows
private theorem box19941_7_gram88_run32_eq : (box19941_7_gram88_run0.bind (run row19941Orientation.signs 32 0xb6a3b65365325361a3b063b061b0b6a0a360b6305310a076a67561b4a0b460b450b4b654a654b054b07350626052653240b1703164b063b060b450b4b754b654b0736052653240b164b0b68074ba71bab6a76375)) = box19941_7_gram88_run32 := by decide +kernel

private def box19941_7_gram88_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram88_run32.bind (run row19941Orientation.signs 10 0xb6a3b65365325361a3b063b061b0b6a0a360b630))).map Grid.toRows)
private def box19941_7_gram88_run64 : Option (Grid 12) := box19941_7_gram88_run64Rows.map Grid.ofRows
private theorem box19941_7_gram88_run64_eq : (box19941_7_gram88_run32.bind (run row19941Orientation.signs 10 0xb6a3b65365325361a3b063b061b0b6a0a360b630)) = box19941_7_gram88_run64 := by decide +kernel

private theorem box19941_7_gram88_run : box19941_7_gram87_left.bind (run row19941Orientation.signs 74 0xb6a3b65365325361a3b063b061b0b6a0a360b6305310a076a67561b4a0b460b450b4b654a654b054b07350626052653240b1703164b063b060b450b4b754b654b0736052653240b164b0b68074ba71bab6a7637560b450b48694b754b073a6536532b671a341703164b0612074ba71bab6a7637560b4b754a6536052b6714351a341612075ba71baa5b4a1b460b450b454b184b0) = box19941_7_gram88_run64 :=
  run_from_eq row19941Orientation.signs 32 42 0xb6a3b65365325361a3b063b061b0b6a0a360b6305310a076a67561b4a0b460b450b4b654a654b054b07350626052653240b1703164b063b060b450b4b754b654b0736052653240b164b0b68074ba71bab6a7637560b450b48694b754b073a6536532b671a341703164b0612074ba71bab6a7637560b4b754a6536052b6714351a341612075ba71baa5b4a1b460b450b454b184b0 box19941_7_gram88_run0_eq (run_from_eq row19941Orientation.signs 32 10 0xb6a3b65365325361a3b063b061b0b6a0a360b6305310a076a67561b4a0b460b450b4b654a654b054b07350626052653240b1703164b063b060b450b4b754b654b0736052653240b164b0b68074ba71bab6a76375 box19941_7_gram88_run32_eq (box19941_7_gram88_run64_eq))

def box19941_7_gram88 : Tree 12 := .close 74 0xb6a3b65365325361a3b063b061b0b6a0a360b6305310a076a67561b4a0b460b450b4b654a654b054b07350626052653240b1703164b063b060b450b4b754b654b0736052653240b164b0b68074ba71bab6a7637560b450b48694b754b073a6536532b671a341703164b0612074ba71bab6a7637560b4b754a6536052b6714351a341612075ba71baa5b4a1b460b450b454b184b0
private theorem box19941_7_gram88_checked : box19941_7_gram88.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram87_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram88_run (by decide +kernel)

private def box19941_7_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram87_right.bind (run row19941Orientation.signs 6 0xba71b7a1b74174ba71baa1b4))).map Grid.toRows)
private def box19941_7_gram89_run0 : Option (Grid 12) := box19941_7_gram89_run0Rows.map Grid.ofRows
private theorem box19941_7_gram89_run0_eq : (box19941_7_gram87_right.bind (run row19941Orientation.signs 6 0xba71b7a1b74174ba71baa1b4)) = box19941_7_gram89_run0 := by decide +kernel

private theorem box19941_7_gram89_run : box19941_7_gram87_right.bind (run row19941Orientation.signs 6 0xba71b7a1b74174ba71baa1b4) = box19941_7_gram89_run0 :=
  box19941_7_gram89_run0_eq

def box19941_7_gram89 : Tree 12 := .close 6 0xba71b7a1b74174ba71baa1b4
private theorem box19941_7_gram89_checked : box19941_7_gram89.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram87_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram89_run (by decide +kernel)

def box19941_7_gram87 : Tree 12 := .split 35 0xb6a76532b671632074bab073a65361526052653250b140b1b730632071bab0736052653250b1b7306320b073b73070b171bab754b073605270b175ba74ba71ba50b4b754b073 4 11 (52597472599888) box19941_7_gram88 box19941_7_gram89
private theorem box19941_7_gram87_checked : box19941_7_gram87.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram83_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram87_run box19941_7_gram87_left_eq box19941_7_gram87_right_eq box19941_7_gram88_checked box19941_7_gram89_checked

def box19941_7_gram83 : Tree 12 := .split 26 0x75ba74ba70b4b754b07374ba70b4b754b07375ba74ba70b4b75474bab754a34174bab7544351a05175ba74baa5b4a1b474b154b1 3 11 (-125545993832636) box19941_7_gram84 box19941_7_gram87
private theorem box19941_7_gram83_checked : box19941_7_gram83.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram75_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram83_run box19941_7_gram83_left_eq box19941_7_gram83_right_eq box19941_7_gram84_checked box19941_7_gram87_checked

def box19941_7_gram75 : Tree 12 := .split 1 0xb051 4 11 (40853768433245) box19941_7_gram76 box19941_7_gram83
private theorem box19941_7_gram75_checked : box19941_7_gram75.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram74_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram75_run box19941_7_gram75_left_eq box19941_7_gram75_right_eq box19941_7_gram76_checked box19941_7_gram83_checked

private def box19941_7_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram74_right.bind (run row19941Orientation.signs 12 0x65326320605250b1b0737081754187b381b354b1b051b731))).map Grid.toRows)
private def box19941_7_gram90_run0 : Option (Grid 12) := box19941_7_gram90_run0Rows.map Grid.ofRows
private theorem box19941_7_gram90_run0_eq : (box19941_7_gram74_right.bind (run row19941Orientation.signs 12 0x65326320605250b1b0737081754187b381b354b1b051b731)) = box19941_7_gram90_run0 := by decide +kernel

private theorem box19941_7_gram90_run : box19941_7_gram74_right.bind (run row19941Orientation.signs 12 0x65326320605250b1b0737081754187b381b354b1b051b731) = box19941_7_gram90_run0 :=
  box19941_7_gram90_run0_eq

private def box19941_7_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram90_run0 0 0 4 11 (40853768433245) false).map Grid.toRows)
private def box19941_7_gram90_left : Option (Grid 12) := box19941_7_gram90_leftRows.map Grid.ofRows
private theorem box19941_7_gram90_left_eq : splitChild? row19941Orientation.signs box19941_7_gram90_run0 0 0 4 11 (40853768433245) false = box19941_7_gram90_left := by decide +kernel

private def box19941_7_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram90_run0 0 0 4 11 (40853768433245) true).map Grid.toRows)
private def box19941_7_gram90_right : Option (Grid 12) := box19941_7_gram90_rightRows.map Grid.ofRows
private theorem box19941_7_gram90_right_eq : splitChild? row19941Orientation.signs box19941_7_gram90_run0 0 0 4 11 (40853768433245) true = box19941_7_gram90_right := by decide +kernel

private def box19941_7_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram90_left.bind (run row19941Orientation.signs 16 0xb671612060b464b0b6a7a6536532b67163206052a341a5b4a1b450b454b143b1))).map Grid.toRows)
private def box19941_7_gram91_run0 : Option (Grid 12) := box19941_7_gram91_run0Rows.map Grid.ofRows
private theorem box19941_7_gram91_run0_eq : (box19941_7_gram90_left.bind (run row19941Orientation.signs 16 0xb671612060b464b0b6a7a6536532b67163206052a341a5b4a1b450b454b143b1)) = box19941_7_gram91_run0 := by decide +kernel

private theorem box19941_7_gram91_run : box19941_7_gram90_left.bind (run row19941Orientation.signs 16 0xb671612060b464b0b6a7a6536532b67163206052a341a5b4a1b450b454b143b1) = box19941_7_gram91_run0 :=
  box19941_7_gram91_run0_eq

private def box19941_7_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram91_run0 0 0 3 11 (-125545993832636) false).map Grid.toRows)
private def box19941_7_gram91_left : Option (Grid 12) := box19941_7_gram91_leftRows.map Grid.ofRows
private theorem box19941_7_gram91_left_eq : splitChild? row19941Orientation.signs box19941_7_gram91_run0 0 0 3 11 (-125545993832636) false = box19941_7_gram91_left := by decide +kernel

private def box19941_7_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram91_run0 0 0 3 11 (-125545993832636) true).map Grid.toRows)
private def box19941_7_gram91_right : Option (Grid 12) := box19941_7_gram91_rightRows.map Grid.ofRows
private theorem box19941_7_gram91_right_eq : splitChild? row19941Orientation.signs box19941_7_gram91_run0 0 0 3 11 (-125545993832636) true = box19941_7_gram91_right := by decide +kernel

private def box19941_7_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram91_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_7_gram92_run0 : Option (Grid 12) := box19941_7_gram92_run0Rows.map Grid.ofRows
private theorem box19941_7_gram92_run0_eq : (box19941_7_gram91_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_7_gram92_run0 := by decide +kernel

private theorem box19941_7_gram92_run : box19941_7_gram91_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_7_gram92_run0 :=
  box19941_7_gram92_run0_eq

def box19941_7_gram92 : Tree 12 := .close 1 0xb031
private theorem box19941_7_gram92_checked : box19941_7_gram92.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram91_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram92_run (by decide +kernel)

private def box19941_7_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram91_right.bind (run row19941Orientation.signs 27 0x809490629231903193b860b49184b964605284b064b0b6a750b4b65481738073a6536052403164b043ba50b487b3a5b381b370b3b073))).map Grid.toRows)
private def box19941_7_gram93_run0 : Option (Grid 12) := box19941_7_gram93_run0Rows.map Grid.ofRows
private theorem box19941_7_gram93_run0_eq : (box19941_7_gram91_right.bind (run row19941Orientation.signs 27 0x809490629231903193b860b49184b964605284b064b0b6a750b4b65481738073a6536052403164b043ba50b487b3a5b381b370b3b073)) = box19941_7_gram93_run0 := by decide +kernel

private theorem box19941_7_gram93_run : box19941_7_gram91_right.bind (run row19941Orientation.signs 27 0x809490629231903193b860b49184b964605284b064b0b6a750b4b65481738073a6536052403164b043ba50b487b3a5b381b370b3b073) = box19941_7_gram93_run0 :=
  box19941_7_gram93_run0_eq

def box19941_7_gram93 : Tree 12 := .close 27 0x809490629231903193b860b49184b964605284b064b0b6a750b4b65481738073a6536052403164b043ba50b487b3a5b381b370b3b073
private theorem box19941_7_gram93_checked : box19941_7_gram93.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram91_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram93_run (by decide +kernel)

def box19941_7_gram91 : Tree 12 := .split 16 0xb671612060b464b0b6a7a6536532b67163206052a341a5b4a1b450b454b143b1 3 11 (-125545993832636) box19941_7_gram92 box19941_7_gram93
private theorem box19941_7_gram91_checked : box19941_7_gram91.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram90_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram91_run box19941_7_gram91_left_eq box19941_7_gram91_right_eq box19941_7_gram92_checked box19941_7_gram93_checked

private def box19941_7_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram90_right.bind (run row19941Orientation.signs 32 0x8094906292719761726184b061b460b497a49184a964b654653264b1b651b05184b063b054b661b561b4b654b0545062653264b161b5637561b460b4b654653264b1b6a76375a653615265326375725361536532a341637575b4817374baa5b4a1b4b07354b143b1b341))).map Grid.toRows)
private def box19941_7_gram94_run0 : Option (Grid 12) := box19941_7_gram94_run0Rows.map Grid.ofRows
private theorem box19941_7_gram94_run0_eq : (box19941_7_gram90_right.bind (run row19941Orientation.signs 32 0x8094906292719761726184b061b460b497a49184a964b654653264b1b651b05184b063b054b661b561b4b654b0545062653264b161b5637561b460b4b654653264b1b6a76375a653615265326375725361536532a341637575b4817374baa5b4a1b4b07354b143b1b341)) = box19941_7_gram94_run0 := by decide +kernel

private def box19941_7_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram94_run0.bind (run row19941Orientation.signs 21 0x8094906292719761726184b061b460b497a49184a964b654653264b1b651b05184b063b054b661b561b4))).map Grid.toRows)
private def box19941_7_gram94_run32 : Option (Grid 12) := box19941_7_gram94_run32Rows.map Grid.ofRows
private theorem box19941_7_gram94_run32_eq : (box19941_7_gram94_run0.bind (run row19941Orientation.signs 21 0x8094906292719761726184b061b460b497a49184a964b654653264b1b651b05184b063b054b661b561b4)) = box19941_7_gram94_run32 := by decide +kernel

private theorem box19941_7_gram94_run : box19941_7_gram90_right.bind (run row19941Orientation.signs 53 0x8094906292719761726184b061b460b497a49184a964b654653264b1b651b05184b063b054b661b561b4b654b0545062653264b161b5637561b460b4b654653264b1b6a76375a653615265326375725361536532a341637575b4817374baa5b4a1b4b07354b143b1b341) = box19941_7_gram94_run32 :=
  run_from_eq row19941Orientation.signs 32 21 0x8094906292719761726184b061b460b497a49184a964b654653264b1b651b05184b063b054b661b561b4b654b0545062653264b161b5637561b460b4b654653264b1b6a76375a653615265326375725361536532a341637575b4817374baa5b4a1b4b07354b143b1b341 box19941_7_gram94_run0_eq (box19941_7_gram94_run32_eq)

def box19941_7_gram94 : Tree 12 := .close 53 0x8094906292719761726184b061b460b497a49184a964b654653264b1b651b05184b063b054b661b561b4b654b0545062653264b161b5637561b460b4b654653264b1b6a76375a653615265326375725361536532a341637575b4817374baa5b4a1b4b07354b143b1b341
private theorem box19941_7_gram94_checked : box19941_7_gram94.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram90_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram94_run (by decide +kernel)

def box19941_7_gram90 : Tree 12 := .split 12 0x65326320605250b1b0737081754187b381b354b1b051b731 4 11 (40853768433245) box19941_7_gram91 box19941_7_gram94
private theorem box19941_7_gram90_checked : box19941_7_gram90.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram74_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram90_run box19941_7_gram90_left_eq box19941_7_gram90_right_eq box19941_7_gram91_checked box19941_7_gram94_checked

def box19941_7_gram74 : Tree 12 := .split 0 0x0 1 11 (87828585099816) box19941_7_gram75 box19941_7_gram90
private theorem box19941_7_gram74_checked : box19941_7_gram74.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram72_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram74_run box19941_7_gram74_left_eq box19941_7_gram74_right_eq box19941_7_gram75_checked box19941_7_gram90_checked

def box19941_7_gram72 : Tree 12 := .split 1 0xb341 3 11 (-139775994232169) box19941_7_gram73 box19941_7_gram74
private theorem box19941_7_gram72_checked : box19941_7_gram72.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram71_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram72_run box19941_7_gram72_left_eq box19941_7_gram72_right_eq box19941_7_gram73_checked box19941_7_gram74_checked

private theorem box19941_7_gram95_run : box19941_7_gram71_right.bind (run row19941Orientation.signs 0 0x0) = box19941_7_gram71_right :=
  run_from_zero row19941Orientation.signs 0 box19941_7_gram71_right

private def box19941_7_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram71_right 0 0 3 11 (-147546534310579) false).map Grid.toRows)
private def box19941_7_gram95_left : Option (Grid 12) := box19941_7_gram95_leftRows.map Grid.ofRows
private theorem box19941_7_gram95_left_eq : splitChild? row19941Orientation.signs box19941_7_gram71_right 0 0 3 11 (-147546534310579) false = box19941_7_gram95_left := by decide +kernel

private def box19941_7_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram71_right 0 0 3 11 (-147546534310579) true).map Grid.toRows)
private def box19941_7_gram95_right : Option (Grid 12) := box19941_7_gram95_rightRows.map Grid.ofRows
private theorem box19941_7_gram95_right_eq : splitChild? row19941Orientation.signs box19941_7_gram71_right 0 0 3 11 (-147546534310579) true = box19941_7_gram95_right := by decide +kernel

private def box19941_7_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram95_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_7_gram96_run0 : Option (Grid 12) := box19941_7_gram96_run0Rows.map Grid.ofRows
private theorem box19941_7_gram96_run0_eq : (box19941_7_gram95_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_7_gram96_run0 := by decide +kernel

private theorem box19941_7_gram96_run : box19941_7_gram95_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_7_gram96_run0 :=
  box19941_7_gram96_run0_eq

def box19941_7_gram96 : Tree 12 := .close 1 0xb031
private theorem box19941_7_gram96_checked : box19941_7_gram96.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram95_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram96_run (by decide +kernel)

private def box19941_7_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram95_right.bind (run row19941Orientation.signs 11 0x74bab74174bab74174bab74174bab74174bab74174ba))).map Grid.toRows)
private def box19941_7_gram97_run0 : Option (Grid 12) := box19941_7_gram97_run0Rows.map Grid.ofRows
private theorem box19941_7_gram97_run0_eq : (box19941_7_gram95_right.bind (run row19941Orientation.signs 11 0x74bab74174bab74174bab74174bab74174bab74174ba)) = box19941_7_gram97_run0 := by decide +kernel

private theorem box19941_7_gram97_run : box19941_7_gram95_right.bind (run row19941Orientation.signs 11 0x74bab74174bab74174bab74174bab74174bab74174ba) = box19941_7_gram97_run0 :=
  box19941_7_gram97_run0_eq

private def box19941_7_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram97_run0 0 0 1 11 (87828585099816) false).map Grid.toRows)
private def box19941_7_gram97_left : Option (Grid 12) := box19941_7_gram97_leftRows.map Grid.ofRows
private theorem box19941_7_gram97_left_eq : splitChild? row19941Orientation.signs box19941_7_gram97_run0 0 0 1 11 (87828585099816) false = box19941_7_gram97_left := by decide +kernel

private def box19941_7_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram97_run0 0 0 1 11 (87828585099816) true).map Grid.toRows)
private def box19941_7_gram97_right : Option (Grid 12) := box19941_7_gram97_rightRows.map Grid.ofRows
private theorem box19941_7_gram97_right_eq : splitChild? row19941Orientation.signs box19941_7_gram97_run0 0 0 1 11 (87828585099816) true = box19941_7_gram97_right := by decide +kernel

private def box19941_7_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram97_left.bind (run row19941Orientation.signs 4 0xb7a474b1b471b741))).map Grid.toRows)
private def box19941_7_gram98_run0 : Option (Grid 12) := box19941_7_gram98_run0Rows.map Grid.ofRows
private theorem box19941_7_gram98_run0_eq : (box19941_7_gram97_left.bind (run row19941Orientation.signs 4 0xb7a474b1b471b741)) = box19941_7_gram98_run0 := by decide +kernel

private theorem box19941_7_gram98_run : box19941_7_gram97_left.bind (run row19941Orientation.signs 4 0xb7a474b1b471b741) = box19941_7_gram98_run0 :=
  box19941_7_gram98_run0_eq

def box19941_7_gram98 : Tree 12 := .close 4 0xb7a474b1b471b741
private theorem box19941_7_gram98_checked : box19941_7_gram98.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram97_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram98_run (by decide +kernel)

private def box19941_7_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram97_right.bind (run row19941Orientation.signs 32 0x74bab6a7a674b073605250b1b4714351b741b34174bab07354b1b4714351b741b34174ba54b1b4714351b74164b074bab6a7a674605264b154b150b1b471b74174bab6a7a674b07364b1b471b741b34174bab6a7b6714351b74174ba70b4a67454b1b051b741))).map Grid.toRows)
private def box19941_7_gram99_run0 : Option (Grid 12) := box19941_7_gram99_run0Rows.map Grid.ofRows
private theorem box19941_7_gram99_run0_eq : (box19941_7_gram97_right.bind (run row19941Orientation.signs 32 0x74bab6a7a674b073605250b1b4714351b741b34174bab07354b1b4714351b741b34174ba54b1b4714351b74164b074bab6a7a674605264b154b150b1b471b74174bab6a7a674b07364b1b471b741b34174bab6a7b6714351b74174ba70b4a67454b1b051b741)) = box19941_7_gram99_run0 := by decide +kernel

private def box19941_7_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram99_run0.bind (run row19941Orientation.signs 19 0x74bab6a7a674b073605250b1b4714351b741b34174bab07354b1b4714351b741b34174ba54b1))).map Grid.toRows)
private def box19941_7_gram99_run32 : Option (Grid 12) := box19941_7_gram99_run32Rows.map Grid.ofRows
private theorem box19941_7_gram99_run32_eq : (box19941_7_gram99_run0.bind (run row19941Orientation.signs 19 0x74bab6a7a674b073605250b1b4714351b741b34174bab07354b1b4714351b741b34174ba54b1)) = box19941_7_gram99_run32 := by decide +kernel

private theorem box19941_7_gram99_run : box19941_7_gram97_right.bind (run row19941Orientation.signs 51 0x74bab6a7a674b073605250b1b4714351b741b34174bab07354b1b4714351b741b34174ba54b1b4714351b74164b074bab6a7a674605264b154b150b1b471b74174bab6a7a674b07364b1b471b741b34174bab6a7b6714351b74174ba70b4a67454b1b051b741) = box19941_7_gram99_run32 :=
  run_from_eq row19941Orientation.signs 32 19 0x74bab6a7a674b073605250b1b4714351b741b34174bab07354b1b4714351b741b34174ba54b1b4714351b74164b074bab6a7a674605264b154b150b1b471b74174bab6a7a674b07364b1b471b741b34174bab6a7b6714351b74174ba70b4a67454b1b051b741 box19941_7_gram99_run0_eq (box19941_7_gram99_run32_eq)

private def box19941_7_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram99_run32 0 0 4 11 (87204092031974) false).map Grid.toRows)
private def box19941_7_gram99_left : Option (Grid 12) := box19941_7_gram99_leftRows.map Grid.ofRows
private theorem box19941_7_gram99_left_eq : splitChild? row19941Orientation.signs box19941_7_gram99_run32 0 0 4 11 (87204092031974) false = box19941_7_gram99_left := by decide +kernel

private def box19941_7_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram99_run32 0 0 4 11 (87204092031974) true).map Grid.toRows)
private def box19941_7_gram99_right : Option (Grid 12) := box19941_7_gram99_rightRows.map Grid.ofRows
private theorem box19941_7_gram99_right_eq : splitChild? row19941Orientation.signs box19941_7_gram99_run32 0 0 4 11 (87204092031974) true = box19941_7_gram99_right := by decide +kernel

private def box19941_7_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram99_left.bind (run row19941Orientation.signs 32 0xb064b054b063b653536250626052653264b150b1b671b741b341403143b0612074ba71bab6a765a763754375a5b475b4a1b461b460b4b674b0736052653254b150b1b741b34164b06320))).map Grid.toRows)
private def box19941_7_gram100_run0 : Option (Grid 12) := box19941_7_gram100_run0Rows.map Grid.ofRows
private theorem box19941_7_gram100_run0_eq : (box19941_7_gram99_left.bind (run row19941Orientation.signs 32 0xb064b054b063b653536250626052653264b150b1b671b741b341403143b0612074ba71bab6a765a763754375a5b475b4a1b461b460b4b674b0736052653254b150b1b741b34164b06320)) = box19941_7_gram100_run0 := by decide +kernel

private def box19941_7_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram100_run0.bind (run row19941Orientation.signs 5 0xb064b054b063b6535362))).map Grid.toRows)
private def box19941_7_gram100_run32 : Option (Grid 12) := box19941_7_gram100_run32Rows.map Grid.ofRows
private theorem box19941_7_gram100_run32_eq : (box19941_7_gram100_run0.bind (run row19941Orientation.signs 5 0xb064b054b063b6535362)) = box19941_7_gram100_run32 := by decide +kernel

private theorem box19941_7_gram100_run : box19941_7_gram99_left.bind (run row19941Orientation.signs 37 0xb064b054b063b653536250626052653264b150b1b671b741b341403143b0612074ba71bab6a765a763754375a5b475b4a1b461b460b4b674b0736052653254b150b1b741b34164b06320) = box19941_7_gram100_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0xb064b054b063b653536250626052653264b150b1b671b741b341403143b0612074ba71bab6a765a763754375a5b475b4a1b461b460b4b674b0736052653254b150b1b741b34164b06320 box19941_7_gram100_run0_eq (box19941_7_gram100_run32_eq)

def box19941_7_gram100 : Tree 12 := .close 37 0xb064b054b063b653536250626052653264b150b1b671b741b341403143b0612074ba71bab6a765a763754375a5b475b4a1b461b460b4b674b0736052653254b150b1b741b34164b06320
private theorem box19941_7_gram100_checked : box19941_7_gram100.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram99_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram100_run (by decide +kernel)

private def box19941_7_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram99_right.bind (run row19941Orientation.signs 14 0x61a7a675a5b475b4a1b471b461b4b7a4b674653274b154b1b7416320))).map Grid.toRows)
private def box19941_7_gram101_run0 : Option (Grid 12) := box19941_7_gram101_run0Rows.map Grid.ofRows
private theorem box19941_7_gram101_run0_eq : (box19941_7_gram99_right.bind (run row19941Orientation.signs 14 0x61a7a675a5b475b4a1b471b461b4b7a4b674653274b154b1b7416320)) = box19941_7_gram101_run0 := by decide +kernel

private theorem box19941_7_gram101_run : box19941_7_gram99_right.bind (run row19941Orientation.signs 14 0x61a7a675a5b475b4a1b471b461b4b7a4b674653274b154b1b7416320) = box19941_7_gram101_run0 :=
  box19941_7_gram101_run0_eq

def box19941_7_gram101 : Tree 12 := .close 14 0x61a7a675a5b475b4a1b471b461b4b7a4b674653274b154b1b7416320
private theorem box19941_7_gram101_checked : box19941_7_gram101.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram99_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram101_run (by decide +kernel)

def box19941_7_gram99 : Tree 12 := .split 51 0x74bab6a7a674b073605250b1b4714351b741b34174bab07354b1b4714351b741b34174ba54b1b4714351b74164b074bab6a7a674605264b154b150b1b471b74174bab6a7a674b07364b1b471b741b34174bab6a7b6714351b74174ba70b4a67454b1b051b741 4 11 (87204092031974) box19941_7_gram100 box19941_7_gram101
private theorem box19941_7_gram99_checked : box19941_7_gram99.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram97_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram99_run box19941_7_gram99_left_eq box19941_7_gram99_right_eq box19941_7_gram100_checked box19941_7_gram101_checked

def box19941_7_gram97 : Tree 12 := .split 11 0x74bab74174bab74174bab74174bab74174bab74174ba 1 11 (87828585099816) box19941_7_gram98 box19941_7_gram99
private theorem box19941_7_gram97_checked : box19941_7_gram97.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram95_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram97_run box19941_7_gram97_left_eq box19941_7_gram97_right_eq box19941_7_gram98_checked box19941_7_gram99_checked

def box19941_7_gram95 : Tree 12 := .split 0 0x0 3 11 (-147546534310579) box19941_7_gram96 box19941_7_gram97
private theorem box19941_7_gram95_checked : box19941_7_gram95.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram71_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram95_run box19941_7_gram95_left_eq box19941_7_gram95_right_eq box19941_7_gram96_checked box19941_7_gram97_checked

def box19941_7_gram71 : Tree 12 := .split 1 0xb731 4 11 (64341176766531) box19941_7_gram72 box19941_7_gram95
theorem box19941_7_gram71_checked : box19941_7_gram71.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram71_run box19941_7_gram71_left_eq box19941_7_gram71_right_eq box19941_7_gram72_checked box19941_7_gram95_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
