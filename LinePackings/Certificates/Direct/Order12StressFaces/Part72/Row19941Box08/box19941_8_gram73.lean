module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box08.Bounds

/-! # Gram checks for row 19941 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_8_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram3_right.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_8_gram73_run0 : Option (Grid 12) := box19941_8_gram73_run0Rows.map Grid.ofRows
private theorem box19941_8_gram73_run0_eq : (box19941_8_gram3_right.bind (run row19941Orientation.signs 1 0xb731)) = box19941_8_gram73_run0 := by decide +kernel

private theorem box19941_8_gram73_run : box19941_8_gram3_right.bind (run row19941Orientation.signs 1 0xb731) = box19941_8_gram73_run0 :=
  box19941_8_gram73_run0_eq

private def box19941_8_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram73_run0 0 0 4 11 (64791291125860) false).map Grid.toRows)
private def box19941_8_gram73_left : Option (Grid 12) := box19941_8_gram73_leftRows.map Grid.ofRows
private theorem box19941_8_gram73_left_eq : splitChild? row19941Orientation.signs box19941_8_gram73_run0 0 0 4 11 (64791291125860) false = box19941_8_gram73_left := by decide +kernel

private def box19941_8_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram73_run0 0 0 4 11 (64791291125860) true).map Grid.toRows)
private def box19941_8_gram73_right : Option (Grid 12) := box19941_8_gram73_rightRows.map Grid.ofRows
private theorem box19941_8_gram73_right_eq : splitChild? row19941Orientation.signs box19941_8_gram73_run0 0 0 4 11 (64791291125860) true = box19941_8_gram73_right := by decide +kernel

private def box19941_8_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram73_left.bind (run row19941Orientation.signs 1 0xb341))).map Grid.toRows)
private def box19941_8_gram74_run0 : Option (Grid 12) := box19941_8_gram74_run0Rows.map Grid.ofRows
private theorem box19941_8_gram74_run0_eq : (box19941_8_gram73_left.bind (run row19941Orientation.signs 1 0xb341)) = box19941_8_gram74_run0 := by decide +kernel

private theorem box19941_8_gram74_run : box19941_8_gram73_left.bind (run row19941Orientation.signs 1 0xb341) = box19941_8_gram74_run0 :=
  box19941_8_gram74_run0_eq

private def box19941_8_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram74_run0 0 0 3 11 (-139604314997292) false).map Grid.toRows)
private def box19941_8_gram74_left : Option (Grid 12) := box19941_8_gram74_leftRows.map Grid.ofRows
private theorem box19941_8_gram74_left_eq : splitChild? row19941Orientation.signs box19941_8_gram74_run0 0 0 3 11 (-139604314997292) false = box19941_8_gram74_left := by decide +kernel

private def box19941_8_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram74_run0 0 0 3 11 (-139604314997292) true).map Grid.toRows)
private def box19941_8_gram74_right : Option (Grid 12) := box19941_8_gram74_rightRows.map Grid.ofRows
private theorem box19941_8_gram74_right_eq : splitChild? row19941Orientation.signs box19941_8_gram74_run0 0 0 3 11 (-139604314997292) true = box19941_8_gram74_right := by decide +kernel

private def box19941_8_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram74_left.bind (run row19941Orientation.signs 32 0x908480739062605292b150b14081b251873184b08490b980b2656094918487b381b3b18371838173b0738073906260526532603250b19081b34187319231b0319031703164b0213063203210918487b381b3b18371838173b0738073b3418731403184b02130321087b381b3b0738073215353b143b1b6714371b341b7318731b0317031b18371838173b652708193b887b381b3b253))).map Grid.toRows)
private def box19941_8_gram75_run0 : Option (Grid 12) := box19941_8_gram75_run0Rows.map Grid.ofRows
private theorem box19941_8_gram75_run0_eq : (box19941_8_gram74_left.bind (run row19941Orientation.signs 32 0x908480739062605292b150b14081b251873184b08490b980b2656094918487b381b3b18371838173b0738073906260526532603250b19081b34187319231b0319031703164b0213063203210918487b381b3b18371838173b0738073b3418731403184b02130321087b381b3b0738073215353b143b1b6714371b341b7318731b0317031b18371838173b652708193b887b381b3b253)) = box19941_8_gram75_run0 := by decide +kernel

private def box19941_8_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram75_run0.bind (run row19941Orientation.signs 32 0x908480739062605292b150b14081b251873184b08490b980b2656094918487b381b3b18371838173b0738073906260526532603250b19081b34187319231b0319031703164b0213063203210918487b381b3b1837183))).map Grid.toRows)
private def box19941_8_gram75_run32 : Option (Grid 12) := box19941_8_gram75_run32Rows.map Grid.ofRows
private theorem box19941_8_gram75_run32_eq : (box19941_8_gram75_run0.bind (run row19941Orientation.signs 32 0x908480739062605292b150b14081b251873184b08490b980b2656094918487b381b3b18371838173b0738073906260526532603250b19081b34187319231b0319031703164b0213063203210918487b381b3b1837183)) = box19941_8_gram75_run32 := by decide +kernel

private def box19941_8_gram75_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram75_run32.bind (run row19941Orientation.signs 11 0x908480739062605292b150b14081b251873184b08490))).map Grid.toRows)
private def box19941_8_gram75_run64 : Option (Grid 12) := box19941_8_gram75_run64Rows.map Grid.ofRows
private theorem box19941_8_gram75_run64_eq : (box19941_8_gram75_run32.bind (run row19941Orientation.signs 11 0x908480739062605292b150b14081b251873184b08490)) = box19941_8_gram75_run64 := by decide +kernel

private theorem box19941_8_gram75_run : box19941_8_gram74_left.bind (run row19941Orientation.signs 75 0x908480739062605292b150b14081b251873184b08490b980b2656094918487b381b3b18371838173b0738073906260526532603250b19081b34187319231b0319031703164b0213063203210918487b381b3b18371838173b0738073b3418731403184b02130321087b381b3b0738073215353b143b1b6714371b341b7318731b0317031b18371838173b652708193b887b381b3b253) = box19941_8_gram75_run64 :=
  run_from_eq row19941Orientation.signs 32 43 0x908480739062605292b150b14081b251873184b08490b980b2656094918487b381b3b18371838173b0738073906260526532603250b19081b34187319231b0319031703164b0213063203210918487b381b3b18371838173b0738073b3418731403184b02130321087b381b3b0738073215353b143b1b6714371b341b7318731b0317031b18371838173b652708193b887b381b3b253 box19941_8_gram75_run0_eq (run_from_eq row19941Orientation.signs 32 11 0x908480739062605292b150b14081b251873184b08490b980b2656094918487b381b3b18371838173b0738073906260526532603250b19081b34187319231b0319031703164b0213063203210918487b381b3b1837183 box19941_8_gram75_run32_eq (box19941_8_gram75_run64_eq))

def box19941_8_gram75 : Tree 12 := .close 75 0x908480739062605292b150b14081b251873184b08490b980b2656094918487b381b3b18371838173b0738073906260526532603250b19081b34187319231b0319031703164b0213063203210918487b381b3b18371838173b0738073b3418731403184b02130321087b381b3b0738073215353b143b1b6714371b341b7318731b0317031b18371838173b652708193b887b381b3b253
private theorem box19941_8_gram75_checked : box19941_8_gram75.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram74_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram75_run (by decide +kernel)

private theorem box19941_8_gram76_run : box19941_8_gram74_right.bind (run row19941Orientation.signs 0 0x0) = box19941_8_gram74_right :=
  run_from_zero row19941Orientation.signs 0 box19941_8_gram74_right

private def box19941_8_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram74_right 0 0 1 11 (88234466724835) false).map Grid.toRows)
private def box19941_8_gram76_left : Option (Grid 12) := box19941_8_gram76_leftRows.map Grid.ofRows
private theorem box19941_8_gram76_left_eq : splitChild? row19941Orientation.signs box19941_8_gram74_right 0 0 1 11 (88234466724835) false = box19941_8_gram76_left := by decide +kernel

private def box19941_8_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram74_right 0 0 1 11 (88234466724835) true).map Grid.toRows)
private def box19941_8_gram76_right : Option (Grid 12) := box19941_8_gram76_rightRows.map Grid.ofRows
private theorem box19941_8_gram76_right_eq : splitChild? row19941Orientation.signs box19941_8_gram74_right 0 0 1 11 (88234466724835) true = box19941_8_gram76_right := by decide +kernel

private def box19941_8_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram76_left.bind (run row19941Orientation.signs 2 0xb051b731))).map Grid.toRows)
private def box19941_8_gram77_run0 : Option (Grid 12) := box19941_8_gram77_run0Rows.map Grid.ofRows
private theorem box19941_8_gram77_run0_eq : (box19941_8_gram76_left.bind (run row19941Orientation.signs 2 0xb051b731)) = box19941_8_gram77_run0 := by decide +kernel

private theorem box19941_8_gram77_run : box19941_8_gram76_left.bind (run row19941Orientation.signs 2 0xb051b731) = box19941_8_gram77_run0 :=
  box19941_8_gram77_run0_eq

private def box19941_8_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram77_run0 0 0 4 11 (41348115526885) false).map Grid.toRows)
private def box19941_8_gram77_left : Option (Grid 12) := box19941_8_gram77_leftRows.map Grid.ofRows
private theorem box19941_8_gram77_left_eq : splitChild? row19941Orientation.signs box19941_8_gram77_run0 0 0 4 11 (41348115526885) false = box19941_8_gram77_left := by decide +kernel

private def box19941_8_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram77_run0 0 0 4 11 (41348115526885) true).map Grid.toRows)
private def box19941_8_gram77_right : Option (Grid 12) := box19941_8_gram77_rightRows.map Grid.ofRows
private theorem box19941_8_gram77_right_eq : splitChild? row19941Orientation.signs box19941_8_gram77_run0 0 0 4 11 (41348115526885) true = box19941_8_gram77_right := by decide +kernel

private def box19941_8_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram77_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_8_gram78_run0 : Option (Grid 12) := box19941_8_gram78_run0Rows.map Grid.ofRows
private theorem box19941_8_gram78_run0_eq : (box19941_8_gram77_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_8_gram78_run0 := by decide +kernel

private theorem box19941_8_gram78_run : box19941_8_gram77_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_8_gram78_run0 :=
  box19941_8_gram78_run0_eq

private def box19941_8_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram78_run0 0 0 3 11 (-125640978660552) false).map Grid.toRows)
private def box19941_8_gram78_left : Option (Grid 12) := box19941_8_gram78_leftRows.map Grid.ofRows
private theorem box19941_8_gram78_left_eq : splitChild? row19941Orientation.signs box19941_8_gram78_run0 0 0 3 11 (-125640978660552) false = box19941_8_gram78_left := by decide +kernel

private def box19941_8_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram78_run0 0 0 3 11 (-125640978660552) true).map Grid.toRows)
private def box19941_8_gram78_right : Option (Grid 12) := box19941_8_gram78_rightRows.map Grid.ofRows
private theorem box19941_8_gram78_right_eq : splitChild? row19941Orientation.signs box19941_8_gram78_run0 0 0 3 11 (-125640978660552) true = box19941_8_gram78_right := by decide +kernel

private def box19941_8_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram78_left.bind (run row19941Orientation.signs 15 0xa67161206052653250b1657184b071838173b073708193b887b381b3b731))).map Grid.toRows)
private def box19941_8_gram79_run0 : Option (Grid 12) := box19941_8_gram79_run0Rows.map Grid.ofRows
private theorem box19941_8_gram79_run0_eq : (box19941_8_gram78_left.bind (run row19941Orientation.signs 15 0xa67161206052653250b1657184b071838173b073708193b887b381b3b731)) = box19941_8_gram79_run0 := by decide +kernel

private theorem box19941_8_gram79_run : box19941_8_gram78_left.bind (run row19941Orientation.signs 15 0xa67161206052653250b1657184b071838173b073708193b887b381b3b731) = box19941_8_gram79_run0 :=
  box19941_8_gram79_run0_eq

private def box19941_8_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram79_run0 0 0 1 11 (76512878925347) false).map Grid.toRows)
private def box19941_8_gram79_left : Option (Grid 12) := box19941_8_gram79_leftRows.map Grid.ofRows
private theorem box19941_8_gram79_left_eq : splitChild? row19941Orientation.signs box19941_8_gram79_run0 0 0 1 11 (76512878925347) false = box19941_8_gram79_left := by decide +kernel

private def box19941_8_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram79_run0 0 0 1 11 (76512878925347) true).map Grid.toRows)
private def box19941_8_gram79_right : Option (Grid 12) := box19941_8_gram79_rightRows.map Grid.ofRows
private theorem box19941_8_gram79_right_eq : splitChild? row19941Orientation.signs box19941_8_gram79_run0 0 0 1 11 (76512878925347) true = box19941_8_gram79_right := by decide +kernel

private def box19941_8_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram79_left.bind (run row19941Orientation.signs 29 0x813080949062923193b860b4b940b6a790629231903160b4918440b1b671a67184b064b0612060b4b073b652605250b140b1b671b251b051b731))).map Grid.toRows)
private def box19941_8_gram80_run0 : Option (Grid 12) := box19941_8_gram80_run0Rows.map Grid.ofRows
private theorem box19941_8_gram80_run0_eq : (box19941_8_gram79_left.bind (run row19941Orientation.signs 29 0x813080949062923193b860b4b940b6a790629231903160b4918440b1b671a67184b064b0612060b4b073b652605250b140b1b671b251b051b731)) = box19941_8_gram80_run0 := by decide +kernel

private theorem box19941_8_gram80_run : box19941_8_gram79_left.bind (run row19941Orientation.signs 29 0x813080949062923193b860b4b940b6a790629231903160b4918440b1b671a67184b064b0612060b4b073b652605250b140b1b671b251b051b731) = box19941_8_gram80_run0 :=
  box19941_8_gram80_run0_eq

def box19941_8_gram80 : Tree 12 := .close 29 0x813080949062923193b860b4b940b6a790629231903160b4918440b1b671a67184b064b0612060b4b073b652605250b140b1b671b251b051b731
private theorem box19941_8_gram80_checked : box19941_8_gram80.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram79_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram80_run (by decide +kernel)

private def box19941_8_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram79_right.bind (run row19941Orientation.signs 32 0x40988496869480949062605292719231903186b084b064b0b680b6a760b48694918471838073a6537253653275b150b140b19781b671a341403184b064b06320b6a7a5b475b4918487b381b380b370b3b0737453605254b143b150b1b731b031))).map Grid.toRows)
private def box19941_8_gram81_run0 : Option (Grid 12) := box19941_8_gram81_run0Rows.map Grid.ofRows
private theorem box19941_8_gram81_run0_eq : (box19941_8_gram79_right.bind (run row19941Orientation.signs 32 0x40988496869480949062605292719231903186b084b064b0b680b6a760b48694918471838073a6537253653275b150b140b19781b671a341403184b064b06320b6a7a5b475b4918487b381b380b370b3b0737453605254b143b150b1b731b031)) = box19941_8_gram81_run0 := by decide +kernel

private def box19941_8_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram81_run0.bind (run row19941Orientation.signs 16 0x40988496869480949062605292719231903186b084b064b0b680b6a760b48694))).map Grid.toRows)
private def box19941_8_gram81_run32 : Option (Grid 12) := box19941_8_gram81_run32Rows.map Grid.ofRows
private theorem box19941_8_gram81_run32_eq : (box19941_8_gram81_run0.bind (run row19941Orientation.signs 16 0x40988496869480949062605292719231903186b084b064b0b680b6a760b48694)) = box19941_8_gram81_run32 := by decide +kernel

private theorem box19941_8_gram81_run : box19941_8_gram79_right.bind (run row19941Orientation.signs 48 0x40988496869480949062605292719231903186b084b064b0b680b6a760b48694918471838073a6537253653275b150b140b19781b671a341403184b064b06320b6a7a5b475b4918487b381b380b370b3b0737453605254b143b150b1b731b031) = box19941_8_gram81_run32 :=
  run_from_eq row19941Orientation.signs 32 16 0x40988496869480949062605292719231903186b084b064b0b680b6a760b48694918471838073a6537253653275b150b140b19781b671a341403184b064b06320b6a7a5b475b4918487b381b380b370b3b0737453605254b143b150b1b731b031 box19941_8_gram81_run0_eq (box19941_8_gram81_run32_eq)

def box19941_8_gram81 : Tree 12 := .close 48 0x40988496869480949062605292719231903186b084b064b0b680b6a760b48694918471838073a6537253653275b150b140b19781b671a341403184b064b06320b6a7a5b475b4918487b381b380b370b3b0737453605254b143b150b1b731b031
private theorem box19941_8_gram81_checked : box19941_8_gram81.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram79_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram81_run (by decide +kernel)

def box19941_8_gram79 : Tree 12 := .split 15 0xa67161206052653250b1657184b071838173b073708193b887b381b3b731 1 11 (76512878925347) box19941_8_gram80 box19941_8_gram81
private theorem box19941_8_gram79_checked : box19941_8_gram79.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram78_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram79_run box19941_8_gram79_left_eq box19941_8_gram79_right_eq box19941_8_gram80_checked box19941_8_gram81_checked

private def box19941_8_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram78_right.bind (run row19941Orientation.signs 9 0x65326320605250b16571b073708187b381b3))).map Grid.toRows)
private def box19941_8_gram82_run0 : Option (Grid 12) := box19941_8_gram82_run0Rows.map Grid.ofRows
private theorem box19941_8_gram82_run0_eq : (box19941_8_gram78_right.bind (run row19941Orientation.signs 9 0x65326320605250b16571b073708187b381b3)) = box19941_8_gram82_run0 := by decide +kernel

private theorem box19941_8_gram82_run : box19941_8_gram78_right.bind (run row19941Orientation.signs 9 0x65326320605250b16571b073708187b381b3) = box19941_8_gram82_run0 :=
  box19941_8_gram82_run0_eq

private def box19941_8_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram82_run0 0 0 1 11 (76512878925347) false).map Grid.toRows)
private def box19941_8_gram82_left : Option (Grid 12) := box19941_8_gram82_leftRows.map Grid.ofRows
private theorem box19941_8_gram82_left_eq : splitChild? row19941Orientation.signs box19941_8_gram82_run0 0 0 1 11 (76512878925347) false = box19941_8_gram82_left := by decide +kernel

private def box19941_8_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram82_run0 0 0 1 11 (76512878925347) true).map Grid.toRows)
private def box19941_8_gram82_right : Option (Grid 12) := box19941_8_gram82_rightRows.map Grid.ofRows
private theorem box19941_8_gram82_right_eq : splitChild? row19941Orientation.signs box19941_8_gram82_run0 0 0 1 11 (76512878925347) true = box19941_8_gram82_right := by decide +kernel

private def box19941_8_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram82_left.bind (run row19941Orientation.signs 24 0x65406520605264b0652060b46052653250b140b1b671b03164b0b7306320b073b652605254b170b150b1b671b251b051))).map Grid.toRows)
private def box19941_8_gram83_run0 : Option (Grid 12) := box19941_8_gram83_run0Rows.map Grid.ofRows
private theorem box19941_8_gram83_run0_eq : (box19941_8_gram82_left.bind (run row19941Orientation.signs 24 0x65406520605264b0652060b46052653250b140b1b671b03164b0b7306320b073b652605254b170b150b1b671b251b051)) = box19941_8_gram83_run0 := by decide +kernel

private theorem box19941_8_gram83_run : box19941_8_gram82_left.bind (run row19941Orientation.signs 24 0x65406520605264b0652060b46052653250b140b1b671b03164b0b7306320b073b652605254b170b150b1b671b251b051) = box19941_8_gram83_run0 :=
  box19941_8_gram83_run0_eq

def box19941_8_gram83 : Tree 12 := .close 24 0x65406520605264b0652060b46052653250b140b1b671b03164b0b7306320b073b652605254b170b150b1b671b251b051
private theorem box19941_8_gram83_checked : box19941_8_gram83.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram82_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram83_run (by decide +kernel)

private def box19941_8_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram82_right.bind (run row19941Orientation.signs 32 0x504254b140b1b421b240429642b521b5b26592659564b654b2a3a2636532954164b063b0b630b6a760b49184b6546052a632653264b0b6806320b6a78694a653a253605250b140b1b671a34184b064b0b730b6a780b3b0736152653270b1a671435163206120a2b5a5b4a1b4b073605254b150b1b671b251b051b731))).map Grid.toRows)
private def box19941_8_gram84_run0 : Option (Grid 12) := box19941_8_gram84_run0Rows.map Grid.ofRows
private theorem box19941_8_gram84_run0_eq : (box19941_8_gram82_right.bind (run row19941Orientation.signs 32 0x504254b140b1b421b240429642b521b5b26592659564b654b2a3a2636532954164b063b0b630b6a760b49184b6546052a632653264b0b6806320b6a78694a653a253605250b140b1b671a34184b064b0b730b6a780b3b0736152653270b1a671435163206120a2b5a5b4a1b4b073605254b150b1b671b251b051b731)) = box19941_8_gram84_run0 := by decide +kernel

private def box19941_8_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram84_run0.bind (run row19941Orientation.signs 30 0x504254b140b1b421b240429642b521b5b26592659564b654b2a3a2636532954164b063b0b630b6a760b49184b6546052a632653264b0b6806320b6a7))).map Grid.toRows)
private def box19941_8_gram84_run32 : Option (Grid 12) := box19941_8_gram84_run32Rows.map Grid.ofRows
private theorem box19941_8_gram84_run32_eq : (box19941_8_gram84_run0.bind (run row19941Orientation.signs 30 0x504254b140b1b421b240429642b521b5b26592659564b654b2a3a2636532954164b063b0b630b6a760b49184b6546052a632653264b0b6806320b6a7)) = box19941_8_gram84_run32 := by decide +kernel

private theorem box19941_8_gram84_run : box19941_8_gram82_right.bind (run row19941Orientation.signs 62 0x504254b140b1b421b240429642b521b5b26592659564b654b2a3a2636532954164b063b0b630b6a760b49184b6546052a632653264b0b6806320b6a78694a653a253605250b140b1b671a34184b064b0b730b6a780b3b0736152653270b1a671435163206120a2b5a5b4a1b4b073605254b150b1b671b251b051b731) = box19941_8_gram84_run32 :=
  run_from_eq row19941Orientation.signs 32 30 0x504254b140b1b421b240429642b521b5b26592659564b654b2a3a2636532954164b063b0b630b6a760b49184b6546052a632653264b0b6806320b6a78694a653a253605250b140b1b671a34184b064b0b730b6a780b3b0736152653270b1a671435163206120a2b5a5b4a1b4b073605254b150b1b671b251b051b731 box19941_8_gram84_run0_eq (box19941_8_gram84_run32_eq)

def box19941_8_gram84 : Tree 12 := .close 62 0x504254b140b1b421b240429642b521b5b26592659564b654b2a3a2636532954164b063b0b630b6a760b49184b6546052a632653264b0b6806320b6a78694a653a253605250b140b1b671a34184b064b0b730b6a780b3b0736152653270b1a671435163206120a2b5a5b4a1b4b073605254b150b1b671b251b051b731
private theorem box19941_8_gram84_checked : box19941_8_gram84.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram82_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram84_run (by decide +kernel)

def box19941_8_gram82 : Tree 12 := .split 9 0x65326320605250b16571b073708187b381b3 1 11 (76512878925347) box19941_8_gram83 box19941_8_gram84
private theorem box19941_8_gram82_checked : box19941_8_gram82.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram78_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram82_run box19941_8_gram82_left_eq box19941_8_gram82_right_eq box19941_8_gram83_checked box19941_8_gram84_checked

def box19941_8_gram78 : Tree 12 := .split 1 0xa1b4 3 11 (-125640978660552) box19941_8_gram79 box19941_8_gram82
private theorem box19941_8_gram78_checked : box19941_8_gram78.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram77_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram78_run box19941_8_gram78_left_eq box19941_8_gram78_right_eq box19941_8_gram79_checked box19941_8_gram82_checked

private def box19941_8_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram77_right.bind (run row19941Orientation.signs 9 0xa34170b46571435174ba71baa5b4a1b454b1))).map Grid.toRows)
private def box19941_8_gram85_run0 : Option (Grid 12) := box19941_8_gram85_run0Rows.map Grid.ofRows
private theorem box19941_8_gram85_run0_eq : (box19941_8_gram77_right.bind (run row19941Orientation.signs 9 0xa34170b46571435174ba71baa5b4a1b454b1)) = box19941_8_gram85_run0 := by decide +kernel

private theorem box19941_8_gram85_run : box19941_8_gram77_right.bind (run row19941Orientation.signs 9 0xa34170b46571435174ba71baa5b4a1b454b1) = box19941_8_gram85_run0 :=
  box19941_8_gram85_run0_eq

private def box19941_8_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram85_run0 0 0 3 11 (-125640978660552) false).map Grid.toRows)
private def box19941_8_gram85_left : Option (Grid 12) := box19941_8_gram85_leftRows.map Grid.ofRows
private theorem box19941_8_gram85_left_eq : splitChild? row19941Orientation.signs box19941_8_gram85_run0 0 0 3 11 (-125640978660552) false = box19941_8_gram85_left := by decide +kernel

private def box19941_8_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram85_run0 0 0 3 11 (-125640978660552) true).map Grid.toRows)
private def box19941_8_gram85_right : Option (Grid 12) := box19941_8_gram85_rightRows.map Grid.ofRows
private theorem box19941_8_gram85_right_eq : splitChild? row19941Orientation.signs box19941_8_gram85_run0 0 0 3 11 (-125640978660552) true = box19941_8_gram85_right := by decide +kernel

private def box19941_8_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram85_left.bind (run row19941Orientation.signs 32 0xb6a761b4a67464b1b6a7a67464b16120b6a761b460b4a67464b1b671612061b460b464b1b671b6a7a6536152653284b043b063206052653250b140b18173b073703174ba71baa3b770b487b381b3b073b731))).map Grid.toRows)
private def box19941_8_gram86_run0 : Option (Grid 12) := box19941_8_gram86_run0Rows.map Grid.ofRows
private theorem box19941_8_gram86_run0_eq : (box19941_8_gram85_left.bind (run row19941Orientation.signs 32 0xb6a761b4a67464b1b6a7a67464b16120b6a761b460b4a67464b1b671612061b460b464b1b671b6a7a6536152653284b043b063206052653250b140b18173b073703174ba71baa3b770b487b381b3b073b731)) = box19941_8_gram86_run0 := by decide +kernel

private def box19941_8_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram86_run0.bind (run row19941Orientation.signs 9 0xb6a761b4a67464b1b6a7a67464b16120b6a7))).map Grid.toRows)
private def box19941_8_gram86_run32 : Option (Grid 12) := box19941_8_gram86_run32Rows.map Grid.ofRows
private theorem box19941_8_gram86_run32_eq : (box19941_8_gram86_run0.bind (run row19941Orientation.signs 9 0xb6a761b4a67464b1b6a7a67464b16120b6a7)) = box19941_8_gram86_run32 := by decide +kernel

private theorem box19941_8_gram86_run : box19941_8_gram85_left.bind (run row19941Orientation.signs 41 0xb6a761b4a67464b1b6a7a67464b16120b6a761b460b4a67464b1b671612061b460b464b1b671b6a7a6536152653284b043b063206052653250b140b18173b073703174ba71baa3b770b487b381b3b073b731) = box19941_8_gram86_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0xb6a761b4a67464b1b6a7a67464b16120b6a761b460b4a67464b1b671612061b460b464b1b671b6a7a6536152653284b043b063206052653250b140b18173b073703174ba71baa3b770b487b381b3b073b731 box19941_8_gram86_run0_eq (box19941_8_gram86_run32_eq)

private def box19941_8_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram86_run32 0 0 1 11 (76512878925347) false).map Grid.toRows)
private def box19941_8_gram86_left : Option (Grid 12) := box19941_8_gram86_leftRows.map Grid.ofRows
private theorem box19941_8_gram86_left_eq : splitChild? row19941Orientation.signs box19941_8_gram86_run32 0 0 1 11 (76512878925347) false = box19941_8_gram86_left := by decide +kernel

private def box19941_8_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram86_run32 0 0 1 11 (76512878925347) true).map Grid.toRows)
private def box19941_8_gram86_right : Option (Grid 12) := box19941_8_gram86_rightRows.map Grid.ofRows
private theorem box19941_8_gram86_right_eq : splitChild? row19941Orientation.signs box19941_8_gram86_run32 0 0 1 11 (76512878925347) true = box19941_8_gram86_right := by decide +kernel

private def box19941_8_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram86_left.bind (run row19941Orientation.signs 23 0x80949062927197617261612061b460b49184976484b064b0b680b6a78694a674605274b164b150b140b1b051b731))).map Grid.toRows)
private def box19941_8_gram87_run0 : Option (Grid 12) := box19941_8_gram87_run0Rows.map Grid.ofRows
private theorem box19941_8_gram87_run0_eq : (box19941_8_gram86_left.bind (run row19941Orientation.signs 23 0x80949062927197617261612061b460b49184976484b064b0b680b6a78694a674605274b164b150b140b1b051b731)) = box19941_8_gram87_run0 := by decide +kernel

private theorem box19941_8_gram87_run : box19941_8_gram86_left.bind (run row19941Orientation.signs 23 0x80949062927197617261612061b460b49184976484b064b0b680b6a78694a674605274b164b150b140b1b051b731) = box19941_8_gram87_run0 :=
  box19941_8_gram87_run0_eq

def box19941_8_gram87 : Tree 12 := .close 23 0x80949062927197617261612061b460b49184976484b064b0b680b6a78694a674605274b164b150b140b1b051b731
private theorem box19941_8_gram87_checked : box19941_8_gram87.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram86_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram87_run (by decide +kernel)

private def box19941_8_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram86_right.bind (run row19941Orientation.signs 32 0x6198819661b561b4869491749764b65486b381b36532b34184b064b063b043b0637074bab6a760b4918470b3b0736052a6b174b164b150b140b1b671b341b731b031))).map Grid.toRows)
private def box19941_8_gram88_run0 : Option (Grid 12) := box19941_8_gram88_run0Rows.map Grid.ofRows
private theorem box19941_8_gram88_run0_eq : (box19941_8_gram86_right.bind (run row19941Orientation.signs 32 0x6198819661b561b4869491749764b65486b381b36532b34184b064b063b043b0637074bab6a760b4918470b3b0736052a6b174b164b150b140b1b671b341b731b031)) = box19941_8_gram88_run0 := by decide +kernel

private def box19941_8_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram88_run0.bind (run row19941Orientation.signs 1 0x6198))).map Grid.toRows)
private def box19941_8_gram88_run32 : Option (Grid 12) := box19941_8_gram88_run32Rows.map Grid.ofRows
private theorem box19941_8_gram88_run32_eq : (box19941_8_gram88_run0.bind (run row19941Orientation.signs 1 0x6198)) = box19941_8_gram88_run32 := by decide +kernel

private theorem box19941_8_gram88_run : box19941_8_gram86_right.bind (run row19941Orientation.signs 33 0x6198819661b561b4869491749764b65486b381b36532b34184b064b063b043b0637074bab6a760b4918470b3b0736052a6b174b164b150b140b1b671b341b731b031) = box19941_8_gram88_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x6198819661b561b4869491749764b65486b381b36532b34184b064b063b043b0637074bab6a760b4918470b3b0736052a6b174b164b150b140b1b671b341b731b031 box19941_8_gram88_run0_eq (box19941_8_gram88_run32_eq)

def box19941_8_gram88 : Tree 12 := .close 33 0x6198819661b561b4869491749764b65486b381b36532b34184b064b063b043b0637074bab6a760b4918470b3b0736052a6b174b164b150b140b1b671b341b731b031
private theorem box19941_8_gram88_checked : box19941_8_gram88.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram86_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram88_run (by decide +kernel)

def box19941_8_gram86 : Tree 12 := .split 41 0xb6a761b4a67464b1b6a7a67464b16120b6a761b460b4a67464b1b671612061b460b464b1b671b6a7a6536152653284b043b063206052653250b140b18173b073703174ba71baa3b770b487b381b3b073b731 1 11 (76512878925347) box19941_8_gram87 box19941_8_gram88
private theorem box19941_8_gram86_checked : box19941_8_gram86.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram85_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram86_run box19941_8_gram86_left_eq box19941_8_gram86_right_eq box19941_8_gram87_checked box19941_8_gram88_checked

private def box19941_8_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram85_right.bind (run row19941Orientation.signs 32 0x74bab6a775b4b073a653615361526052653250b140b1b730632074bab0736052653250b17031b73071bab07370b1b730b07370b1b07370b1b07370b1b07370b170b4b073))).map Grid.toRows)
private def box19941_8_gram89_run0 : Option (Grid 12) := box19941_8_gram89_run0Rows.map Grid.ofRows
private theorem box19941_8_gram89_run0_eq : (box19941_8_gram85_right.bind (run row19941Orientation.signs 32 0x74bab6a775b4b073a653615361526052653250b140b1b730632074bab0736052653250b17031b73071bab07370b1b730b07370b1b07370b1b07370b1b07370b170b4b073)) = box19941_8_gram89_run0 := by decide +kernel

private def box19941_8_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram89_run0.bind (run row19941Orientation.signs 2 0x74bab6a7))).map Grid.toRows)
private def box19941_8_gram89_run32 : Option (Grid 12) := box19941_8_gram89_run32Rows.map Grid.ofRows
private theorem box19941_8_gram89_run32_eq : (box19941_8_gram89_run0.bind (run row19941Orientation.signs 2 0x74bab6a7)) = box19941_8_gram89_run32 := by decide +kernel

private theorem box19941_8_gram89_run : box19941_8_gram85_right.bind (run row19941Orientation.signs 34 0x74bab6a775b4b073a653615361526052653250b140b1b730632074bab0736052653250b17031b73071bab07370b1b730b07370b1b07370b1b07370b1b07370b170b4b073) = box19941_8_gram89_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x74bab6a775b4b073a653615361526052653250b140b1b730632074bab0736052653250b17031b73071bab07370b1b730b07370b1b07370b1b07370b1b07370b170b4b073 box19941_8_gram89_run0_eq (box19941_8_gram89_run32_eq)

private def box19941_8_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram89_run32 0 0 1 11 (76512878925347) false).map Grid.toRows)
private def box19941_8_gram89_left : Option (Grid 12) := box19941_8_gram89_leftRows.map Grid.ofRows
private theorem box19941_8_gram89_left_eq : splitChild? row19941Orientation.signs box19941_8_gram89_run32 0 0 1 11 (76512878925347) false = box19941_8_gram89_left := by decide +kernel

private def box19941_8_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram89_run32 0 0 1 11 (76512878925347) true).map Grid.toRows)
private def box19941_8_gram89_right : Option (Grid 12) := box19941_8_gram89_rightRows.map Grid.ofRows
private theorem box19941_8_gram89_right_eq : splitChild? row19941Orientation.signs box19941_8_gram89_run32 0 0 1 11 (76512878925347) true = box19941_8_gram89_right := by decide +kernel

private def box19941_8_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram89_left.bind (run row19941Orientation.signs 28 0x60b4b6a4b654a65360526532635164b061b0b680b6a760b48694b75480b3a6536052653274b164b154b150b140b1b671b051b03184b06320))).map Grid.toRows)
private def box19941_8_gram90_run0 : Option (Grid 12) := box19941_8_gram90_run0Rows.map Grid.ofRows
private theorem box19941_8_gram90_run0_eq : (box19941_8_gram89_left.bind (run row19941Orientation.signs 28 0x60b4b6a4b654a65360526532635164b061b0b680b6a760b48694b75480b3a6536052653274b164b154b150b140b1b671b051b03184b06320)) = box19941_8_gram90_run0 := by decide +kernel

private theorem box19941_8_gram90_run : box19941_8_gram89_left.bind (run row19941Orientation.signs 28 0x60b4b6a4b654a65360526532635164b061b0b680b6a760b48694b75480b3a6536052653274b164b154b150b140b1b671b051b03184b06320) = box19941_8_gram90_run0 :=
  box19941_8_gram90_run0_eq

def box19941_8_gram90 : Tree 12 := .close 28 0x60b4b6a4b654a65360526532635164b061b0b680b6a760b48694b75480b3a6536052653274b164b154b150b140b1b671b051b03184b06320
private theorem box19941_8_gram90_checked : box19941_8_gram90.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram89_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram90_run (by decide +kernel)

private def box19941_8_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram89_right.bind (run row19941Orientation.signs 32 0xb064b654b054506260526532b6a164b063b061b0b630b6a761b460b4b65460526532a6b150b140b1635164b061b0b680b6a7869480b3b073a65360526532a5b1a3b150b184b064b0b7306320b6a7a1b4b073a6536052a5b154b1a3b150b140b1b671b051b731))).map Grid.toRows)
private def box19941_8_gram91_run0 : Option (Grid 12) := box19941_8_gram91_run0Rows.map Grid.ofRows
private theorem box19941_8_gram91_run0_eq : (box19941_8_gram89_right.bind (run row19941Orientation.signs 32 0xb064b654b054506260526532b6a164b063b061b0b630b6a761b460b4b65460526532a6b150b140b1635164b061b0b680b6a7869480b3b073a65360526532a5b1a3b150b184b064b0b7306320b6a7a1b4b073a6536052a5b154b1a3b150b140b1b671b051b731)) = box19941_8_gram91_run0 := by decide +kernel

private def box19941_8_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram91_run0.bind (run row19941Orientation.signs 19 0xb064b654b054506260526532b6a164b063b061b0b630b6a761b460b4b65460526532a6b150b1))).map Grid.toRows)
private def box19941_8_gram91_run32 : Option (Grid 12) := box19941_8_gram91_run32Rows.map Grid.ofRows
private theorem box19941_8_gram91_run32_eq : (box19941_8_gram91_run0.bind (run row19941Orientation.signs 19 0xb064b654b054506260526532b6a164b063b061b0b630b6a761b460b4b65460526532a6b150b1)) = box19941_8_gram91_run32 := by decide +kernel

private theorem box19941_8_gram91_run : box19941_8_gram89_right.bind (run row19941Orientation.signs 51 0xb064b654b054506260526532b6a164b063b061b0b630b6a761b460b4b65460526532a6b150b140b1635164b061b0b680b6a7869480b3b073a65360526532a5b1a3b150b184b064b0b7306320b6a7a1b4b073a6536052a5b154b1a3b150b140b1b671b051b731) = box19941_8_gram91_run32 :=
  run_from_eq row19941Orientation.signs 32 19 0xb064b654b054506260526532b6a164b063b061b0b630b6a761b460b4b65460526532a6b150b140b1635164b061b0b680b6a7869480b3b073a65360526532a5b1a3b150b184b064b0b7306320b6a7a1b4b073a6536052a5b154b1a3b150b140b1b671b051b731 box19941_8_gram91_run0_eq (box19941_8_gram91_run32_eq)

def box19941_8_gram91 : Tree 12 := .close 51 0xb064b654b054506260526532b6a164b063b061b0b630b6a761b460b4b65460526532a6b150b140b1635164b061b0b680b6a7869480b3b073a65360526532a5b1a3b150b184b064b0b7306320b6a7a1b4b073a6536052a5b154b1a3b150b140b1b671b051b731
private theorem box19941_8_gram91_checked : box19941_8_gram91.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram89_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram91_run (by decide +kernel)

def box19941_8_gram89 : Tree 12 := .split 34 0x74bab6a775b4b073a653615361526052653250b140b1b730632074bab0736052653250b17031b73071bab07370b1b730b07370b1b07370b1b07370b1b07370b170b4b073 1 11 (76512878925347) box19941_8_gram90 box19941_8_gram91
private theorem box19941_8_gram89_checked : box19941_8_gram89.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram85_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram89_run box19941_8_gram89_left_eq box19941_8_gram89_right_eq box19941_8_gram90_checked box19941_8_gram91_checked

def box19941_8_gram85 : Tree 12 := .split 9 0xa34170b46571435174ba71baa5b4a1b454b1 3 11 (-125640978660552) box19941_8_gram86 box19941_8_gram89
private theorem box19941_8_gram85_checked : box19941_8_gram85.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram77_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram85_run box19941_8_gram85_left_eq box19941_8_gram85_right_eq box19941_8_gram86_checked box19941_8_gram89_checked

def box19941_8_gram77 : Tree 12 := .split 2 0xb051b731 4 11 (41348115526885) box19941_8_gram78 box19941_8_gram85
private theorem box19941_8_gram77_checked : box19941_8_gram77.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram76_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram77_run box19941_8_gram77_left_eq box19941_8_gram77_right_eq box19941_8_gram78_checked box19941_8_gram85_checked

private def box19941_8_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram76_right.bind (run row19941Orientation.signs 11 0x653263206052652050b1b073708187b381b3b051b731))).map Grid.toRows)
private def box19941_8_gram92_run0 : Option (Grid 12) := box19941_8_gram92_run0Rows.map Grid.ofRows
private theorem box19941_8_gram92_run0_eq : (box19941_8_gram76_right.bind (run row19941Orientation.signs 11 0x653263206052652050b1b073708187b381b3b051b731)) = box19941_8_gram92_run0 := by decide +kernel

private theorem box19941_8_gram92_run : box19941_8_gram76_right.bind (run row19941Orientation.signs 11 0x653263206052652050b1b073708187b381b3b051b731) = box19941_8_gram92_run0 :=
  box19941_8_gram92_run0_eq

private def box19941_8_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram92_run0 0 0 4 11 (41348115526885) false).map Grid.toRows)
private def box19941_8_gram92_left : Option (Grid 12) := box19941_8_gram92_leftRows.map Grid.ofRows
private theorem box19941_8_gram92_left_eq : splitChild? row19941Orientation.signs box19941_8_gram92_run0 0 0 4 11 (41348115526885) false = box19941_8_gram92_left := by decide +kernel

private def box19941_8_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram92_run0 0 0 4 11 (41348115526885) true).map Grid.toRows)
private def box19941_8_gram92_right : Option (Grid 12) := box19941_8_gram92_rightRows.map Grid.ofRows
private theorem box19941_8_gram92_right_eq : splitChild? row19941Orientation.signs box19941_8_gram92_run0 0 0 4 11 (41348115526885) true = box19941_8_gram92_right := by decide +kernel

private def box19941_8_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram92_left.bind (run row19941Orientation.signs 13 0xb6716120b6a7a653653263206052a341a5b4a1b450b454b143b1))).map Grid.toRows)
private def box19941_8_gram93_run0 : Option (Grid 12) := box19941_8_gram93_run0Rows.map Grid.ofRows
private theorem box19941_8_gram93_run0_eq : (box19941_8_gram92_left.bind (run row19941Orientation.signs 13 0xb6716120b6a7a653653263206052a341a5b4a1b450b454b143b1)) = box19941_8_gram93_run0 := by decide +kernel

private theorem box19941_8_gram93_run : box19941_8_gram92_left.bind (run row19941Orientation.signs 13 0xb6716120b6a7a653653263206052a341a5b4a1b450b454b143b1) = box19941_8_gram93_run0 :=
  box19941_8_gram93_run0_eq

private def box19941_8_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram93_run0 0 0 3 11 (-125640978660552) false).map Grid.toRows)
private def box19941_8_gram93_left : Option (Grid 12) := box19941_8_gram93_leftRows.map Grid.ofRows
private theorem box19941_8_gram93_left_eq : splitChild? row19941Orientation.signs box19941_8_gram93_run0 0 0 3 11 (-125640978660552) false = box19941_8_gram93_left := by decide +kernel

private def box19941_8_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram93_run0 0 0 3 11 (-125640978660552) true).map Grid.toRows)
private def box19941_8_gram93_right : Option (Grid 12) := box19941_8_gram93_rightRows.map Grid.ofRows
private theorem box19941_8_gram93_right_eq : splitChild? row19941Orientation.signs box19941_8_gram93_run0 0 0 3 11 (-125640978660552) true = box19941_8_gram93_right := by decide +kernel

private def box19941_8_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram93_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_8_gram94_run0 : Option (Grid 12) := box19941_8_gram94_run0Rows.map Grid.ofRows
private theorem box19941_8_gram94_run0_eq : (box19941_8_gram93_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_8_gram94_run0 := by decide +kernel

private theorem box19941_8_gram94_run : box19941_8_gram93_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_8_gram94_run0 :=
  box19941_8_gram94_run0_eq

def box19941_8_gram94 : Tree 12 := .close 1 0xb031
private theorem box19941_8_gram94_checked : box19941_8_gram94.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram93_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram94_run (by decide +kernel)

private def box19941_8_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram93_right.bind (run row19941Orientation.signs 32 0x432121b03210429621b592659564b054b2a3a263a65350626532954164b063b0b630b6a760b49184b6546052653263b184b064b0a6306120b6a760b450b4a0b3a6536052a051403164b043ba50b4a5b3b073))).map Grid.toRows)
private def box19941_8_gram95_run0 : Option (Grid 12) := box19941_8_gram95_run0Rows.map Grid.ofRows
private theorem box19941_8_gram95_run0_eq : (box19941_8_gram93_right.bind (run row19941Orientation.signs 32 0x432121b03210429621b592659564b054b2a3a263a65350626532954164b063b0b630b6a760b49184b6546052653263b184b064b0a6306120b6a760b450b4a0b3a6536052a051403164b043ba50b4a5b3b073)) = box19941_8_gram95_run0 := by decide +kernel

private def box19941_8_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram95_run0.bind (run row19941Orientation.signs 9 0x432121b03210429621b592659564b054b2a3))).map Grid.toRows)
private def box19941_8_gram95_run32 : Option (Grid 12) := box19941_8_gram95_run32Rows.map Grid.ofRows
private theorem box19941_8_gram95_run32_eq : (box19941_8_gram95_run0.bind (run row19941Orientation.signs 9 0x432121b03210429621b592659564b054b2a3)) = box19941_8_gram95_run32 := by decide +kernel

private theorem box19941_8_gram95_run : box19941_8_gram93_right.bind (run row19941Orientation.signs 41 0x432121b03210429621b592659564b054b2a3a263a65350626532954164b063b0b630b6a760b49184b6546052653263b184b064b0a6306120b6a760b450b4a0b3a6536052a051403164b043ba50b4a5b3b073) = box19941_8_gram95_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0x432121b03210429621b592659564b054b2a3a263a65350626532954164b063b0b630b6a760b49184b6546052653263b184b064b0a6306120b6a760b450b4a0b3a6536052a051403164b043ba50b4a5b3b073 box19941_8_gram95_run0_eq (box19941_8_gram95_run32_eq)

def box19941_8_gram95 : Tree 12 := .close 41 0x432121b03210429621b592659564b054b2a3a263a65350626532954164b063b0b630b6a760b49184b6546052653263b184b064b0a6306120b6a760b450b4a0b3a6536052a051403164b043ba50b4a5b3b073
private theorem box19941_8_gram95_checked : box19941_8_gram95.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram93_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram95_run (by decide +kernel)

def box19941_8_gram93 : Tree 12 := .split 13 0xb6716120b6a7a653653263206052a341a5b4a1b450b454b143b1 3 11 (-125640978660552) box19941_8_gram94 box19941_8_gram95
private theorem box19941_8_gram93_checked : box19941_8_gram93.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram92_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram93_run box19941_8_gram93_left_eq box19941_8_gram93_right_eq box19941_8_gram94_checked box19941_8_gram95_checked

private def box19941_8_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram92_right.bind (run row19941Orientation.signs 32 0x8094906292719761726184b097a661b5a67561b460b49184a964b6546532a6b164b1b05184b063b061b4b054506261b560b4b654653264b1b6a7637561b4a65361526532b67164b0b6a763756532637575b4a9748173a653605250b1a34174baa5b4a1b4b07354b143b1b341))).map Grid.toRows)
private def box19941_8_gram96_run0 : Option (Grid 12) := box19941_8_gram96_run0Rows.map Grid.ofRows
private theorem box19941_8_gram96_run0_eq : (box19941_8_gram92_right.bind (run row19941Orientation.signs 32 0x8094906292719761726184b097a661b5a67561b460b49184a964b6546532a6b164b1b05184b063b061b4b054506261b560b4b654653264b1b6a7637561b4a65361526532b67164b0b6a763756532637575b4a9748173a653605250b1a34174baa5b4a1b4b07354b143b1b341)) = box19941_8_gram96_run0 := by decide +kernel

private def box19941_8_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram96_run0.bind (run row19941Orientation.signs 22 0x8094906292719761726184b097a661b5a67561b460b49184a964b6546532a6b164b1b05184b063b061b4b054))).map Grid.toRows)
private def box19941_8_gram96_run32 : Option (Grid 12) := box19941_8_gram96_run32Rows.map Grid.ofRows
private theorem box19941_8_gram96_run32_eq : (box19941_8_gram96_run0.bind (run row19941Orientation.signs 22 0x8094906292719761726184b097a661b5a67561b460b49184a964b6546532a6b164b1b05184b063b061b4b054)) = box19941_8_gram96_run32 := by decide +kernel

private theorem box19941_8_gram96_run : box19941_8_gram92_right.bind (run row19941Orientation.signs 54 0x8094906292719761726184b097a661b5a67561b460b49184a964b6546532a6b164b1b05184b063b061b4b054506261b560b4b654653264b1b6a7637561b4a65361526532b67164b0b6a763756532637575b4a9748173a653605250b1a34174baa5b4a1b4b07354b143b1b341) = box19941_8_gram96_run32 :=
  run_from_eq row19941Orientation.signs 32 22 0x8094906292719761726184b097a661b5a67561b460b49184a964b6546532a6b164b1b05184b063b061b4b054506261b560b4b654653264b1b6a7637561b4a65361526532b67164b0b6a763756532637575b4a9748173a653605250b1a34174baa5b4a1b4b07354b143b1b341 box19941_8_gram96_run0_eq (box19941_8_gram96_run32_eq)

def box19941_8_gram96 : Tree 12 := .close 54 0x8094906292719761726184b097a661b5a67561b460b49184a964b6546532a6b164b1b05184b063b061b4b054506261b560b4b654653264b1b6a7637561b4a65361526532b67164b0b6a763756532637575b4a9748173a653605250b1a34174baa5b4a1b4b07354b143b1b341
private theorem box19941_8_gram96_checked : box19941_8_gram96.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram92_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram96_run (by decide +kernel)

def box19941_8_gram92 : Tree 12 := .split 11 0x653263206052652050b1b073708187b381b3b051b731 4 11 (41348115526885) box19941_8_gram93 box19941_8_gram96
private theorem box19941_8_gram92_checked : box19941_8_gram92.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram76_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram92_run box19941_8_gram92_left_eq box19941_8_gram92_right_eq box19941_8_gram93_checked box19941_8_gram96_checked

def box19941_8_gram76 : Tree 12 := .split 0 0x0 1 11 (88234466724835) box19941_8_gram77 box19941_8_gram92
private theorem box19941_8_gram76_checked : box19941_8_gram76.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram74_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram76_run box19941_8_gram76_left_eq box19941_8_gram76_right_eq box19941_8_gram77_checked box19941_8_gram92_checked

def box19941_8_gram74 : Tree 12 := .split 1 0xb341 3 11 (-139604314997292) box19941_8_gram75 box19941_8_gram76
private theorem box19941_8_gram74_checked : box19941_8_gram74.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram73_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram74_run box19941_8_gram74_left_eq box19941_8_gram74_right_eq box19941_8_gram75_checked box19941_8_gram76_checked

private def box19941_8_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram73_right.bind (run row19941Orientation.signs 1 0x74ba))).map Grid.toRows)
private def box19941_8_gram97_run0 : Option (Grid 12) := box19941_8_gram97_run0Rows.map Grid.ofRows
private theorem box19941_8_gram97_run0_eq : (box19941_8_gram73_right.bind (run row19941Orientation.signs 1 0x74ba)) = box19941_8_gram97_run0 := by decide +kernel

private theorem box19941_8_gram97_run : box19941_8_gram73_right.bind (run row19941Orientation.signs 1 0x74ba) = box19941_8_gram97_run0 :=
  box19941_8_gram97_run0_eq

private def box19941_8_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram97_run0 0 0 3 11 (-148978078722294) false).map Grid.toRows)
private def box19941_8_gram97_left : Option (Grid 12) := box19941_8_gram97_leftRows.map Grid.ofRows
private theorem box19941_8_gram97_left_eq : splitChild? row19941Orientation.signs box19941_8_gram97_run0 0 0 3 11 (-148978078722294) false = box19941_8_gram97_left := by decide +kernel

private def box19941_8_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram97_run0 0 0 3 11 (-148978078722294) true).map Grid.toRows)
private def box19941_8_gram97_right : Option (Grid 12) := box19941_8_gram97_rightRows.map Grid.ofRows
private theorem box19941_8_gram97_right_eq : splitChild? row19941Orientation.signs box19941_8_gram97_run0 0 0 3 11 (-148978078722294) true = box19941_8_gram97_right := by decide +kernel

private def box19941_8_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram97_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_8_gram98_run0 : Option (Grid 12) := box19941_8_gram98_run0Rows.map Grid.ofRows
private theorem box19941_8_gram98_run0_eq : (box19941_8_gram97_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_8_gram98_run0 := by decide +kernel

private theorem box19941_8_gram98_run : box19941_8_gram97_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_8_gram98_run0 :=
  box19941_8_gram98_run0_eq

def box19941_8_gram98 : Tree 12 := .close 1 0xb031
private theorem box19941_8_gram98_checked : box19941_8_gram98.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram97_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram98_run (by decide +kernel)

private def box19941_8_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram97_right.bind (run row19941Orientation.signs 14 0x74bab74174bab74174bab74174bab74174bab74174bab74174bab741))).map Grid.toRows)
private def box19941_8_gram99_run0 : Option (Grid 12) := box19941_8_gram99_run0Rows.map Grid.ofRows
private theorem box19941_8_gram99_run0_eq : (box19941_8_gram97_right.bind (run row19941Orientation.signs 14 0x74bab74174bab74174bab74174bab74174bab74174bab74174bab741)) = box19941_8_gram99_run0 := by decide +kernel

private theorem box19941_8_gram99_run : box19941_8_gram97_right.bind (run row19941Orientation.signs 14 0x74bab74174bab74174bab74174bab74174bab74174bab74174bab741) = box19941_8_gram99_run0 :=
  box19941_8_gram99_run0_eq

private def box19941_8_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram99_run0 0 0 1 11 (88234466724835) false).map Grid.toRows)
private def box19941_8_gram99_left : Option (Grid 12) := box19941_8_gram99_leftRows.map Grid.ofRows
private theorem box19941_8_gram99_left_eq : splitChild? row19941Orientation.signs box19941_8_gram99_run0 0 0 1 11 (88234466724835) false = box19941_8_gram99_left := by decide +kernel

private def box19941_8_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram99_run0 0 0 1 11 (88234466724835) true).map Grid.toRows)
private def box19941_8_gram99_right : Option (Grid 12) := box19941_8_gram99_rightRows.map Grid.ofRows
private theorem box19941_8_gram99_right_eq : splitChild? row19941Orientation.signs box19941_8_gram99_run0 0 0 1 11 (88234466724835) true = box19941_8_gram99_right := by decide +kernel

private def box19941_8_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram99_left.bind (run row19941Orientation.signs 4 0xb7a474b1b471b741))).map Grid.toRows)
private def box19941_8_gram100_run0 : Option (Grid 12) := box19941_8_gram100_run0Rows.map Grid.ofRows
private theorem box19941_8_gram100_run0_eq : (box19941_8_gram99_left.bind (run row19941Orientation.signs 4 0xb7a474b1b471b741)) = box19941_8_gram100_run0 := by decide +kernel

private theorem box19941_8_gram100_run : box19941_8_gram99_left.bind (run row19941Orientation.signs 4 0xb7a474b1b471b741) = box19941_8_gram100_run0 :=
  box19941_8_gram100_run0_eq

def box19941_8_gram100 : Tree 12 := .close 4 0xb7a474b1b471b741
private theorem box19941_8_gram100_checked : box19941_8_gram100.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram99_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram100_run (by decide +kernel)

private def box19941_8_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram99_right.bind (run row19941Orientation.signs 15 0xb6a774ba91a4a974a674b07343b1b6716571b74174baa1b470b4b051b741))).map Grid.toRows)
private def box19941_8_gram101_run0 : Option (Grid 12) := box19941_8_gram101_run0Rows.map Grid.ofRows
private theorem box19941_8_gram101_run0_eq : (box19941_8_gram99_right.bind (run row19941Orientation.signs 15 0xb6a774ba91a4a974a674b07343b1b6716571b74174baa1b470b4b051b741)) = box19941_8_gram101_run0 := by decide +kernel

private theorem box19941_8_gram101_run : box19941_8_gram99_right.bind (run row19941Orientation.signs 15 0xb6a774ba91a4a974a674b07343b1b6716571b74174baa1b470b4b051b741) = box19941_8_gram101_run0 :=
  box19941_8_gram101_run0_eq

private def box19941_8_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram101_run0 0 0 4 11 (88234466724835) false).map Grid.toRows)
private def box19941_8_gram101_left : Option (Grid 12) := box19941_8_gram101_leftRows.map Grid.ofRows
private theorem box19941_8_gram101_left_eq : splitChild? row19941Orientation.signs box19941_8_gram101_run0 0 0 4 11 (88234466724835) false = box19941_8_gram101_left := by decide +kernel

private def box19941_8_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram101_run0 0 0 4 11 (88234466724835) true).map Grid.toRows)
private def box19941_8_gram101_right : Option (Grid 12) := box19941_8_gram101_rightRows.map Grid.ofRows
private theorem box19941_8_gram101_right_eq : splitChild? row19941Orientation.signs box19941_8_gram101_run0 0 0 4 11 (88234466724835) true = box19941_8_gram101_right := by decide +kernel

private def box19941_8_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram101_left.bind (run row19941Orientation.signs 32 0x907490626052927197619041403143b0612074ba65a7437575b461b460b4b674a6749174b073605250b1b741b341403164b043b074ba71bab6a7437597b4a5b475b4a1b4a674b07354b1b671b741b34164b0))).map Grid.toRows)
private def box19941_8_gram102_run0 : Option (Grid 12) := box19941_8_gram102_run0Rows.map Grid.ofRows
private theorem box19941_8_gram102_run0_eq : (box19941_8_gram101_left.bind (run row19941Orientation.signs 32 0x907490626052927197619041403143b0612074ba65a7437575b461b460b4b674a6749174b073605250b1b741b341403164b043b074ba71bab6a7437597b4a5b475b4a1b4a674b07354b1b671b741b34164b0)) = box19941_8_gram102_run0 := by decide +kernel

private def box19941_8_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram102_run0.bind (run row19941Orientation.signs 9 0x907490626052927197619041403143b06120))).map Grid.toRows)
private def box19941_8_gram102_run32 : Option (Grid 12) := box19941_8_gram102_run32Rows.map Grid.ofRows
private theorem box19941_8_gram102_run32_eq : (box19941_8_gram102_run0.bind (run row19941Orientation.signs 9 0x907490626052927197619041403143b06120)) = box19941_8_gram102_run32 := by decide +kernel

private theorem box19941_8_gram102_run : box19941_8_gram101_left.bind (run row19941Orientation.signs 41 0x907490626052927197619041403143b0612074ba65a7437575b461b460b4b674a6749174b073605250b1b741b341403164b043b074ba71bab6a7437597b4a5b475b4a1b4a674b07354b1b671b741b34164b0) = box19941_8_gram102_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0x907490626052927197619041403143b0612074ba65a7437575b461b460b4b674a6749174b073605250b1b741b341403164b043b074ba71bab6a7437597b4a5b475b4a1b4a674b07354b1b671b741b34164b0 box19941_8_gram102_run0_eq (box19941_8_gram102_run32_eq)

def box19941_8_gram102 : Tree 12 := .close 41 0x907490626052927197619041403143b0612074ba65a7437575b461b460b4b674a6749174b073605250b1b741b341403164b043b074ba71bab6a7437597b4a5b475b4a1b4a674b07354b1b671b741b34164b0
private theorem box19941_8_gram102_checked : box19941_8_gram102.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram101_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram102_run (by decide +kernel)

private def box19941_8_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram101_right.bind (run row19941Orientation.signs 7 0x71baa1b7a1b471b4b7a474b1b741))).map Grid.toRows)
private def box19941_8_gram103_run0 : Option (Grid 12) := box19941_8_gram103_run0Rows.map Grid.ofRows
private theorem box19941_8_gram103_run0_eq : (box19941_8_gram101_right.bind (run row19941Orientation.signs 7 0x71baa1b7a1b471b4b7a474b1b741)) = box19941_8_gram103_run0 := by decide +kernel

private theorem box19941_8_gram103_run : box19941_8_gram101_right.bind (run row19941Orientation.signs 7 0x71baa1b7a1b471b4b7a474b1b741) = box19941_8_gram103_run0 :=
  box19941_8_gram103_run0_eq

def box19941_8_gram103 : Tree 12 := .close 7 0x71baa1b7a1b471b4b7a474b1b741
private theorem box19941_8_gram103_checked : box19941_8_gram103.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram101_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram103_run (by decide +kernel)

def box19941_8_gram101 : Tree 12 := .split 15 0xb6a774ba91a4a974a674b07343b1b6716571b74174baa1b470b4b051b741 4 11 (88234466724835) box19941_8_gram102 box19941_8_gram103
private theorem box19941_8_gram101_checked : box19941_8_gram101.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram99_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram101_run box19941_8_gram101_left_eq box19941_8_gram101_right_eq box19941_8_gram102_checked box19941_8_gram103_checked

def box19941_8_gram99 : Tree 12 := .split 14 0x74bab74174bab74174bab74174bab74174bab74174bab74174bab741 1 11 (88234466724835) box19941_8_gram100 box19941_8_gram101
private theorem box19941_8_gram99_checked : box19941_8_gram99.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram97_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram99_run box19941_8_gram99_left_eq box19941_8_gram99_right_eq box19941_8_gram100_checked box19941_8_gram101_checked

def box19941_8_gram97 : Tree 12 := .split 1 0x74ba 3 11 (-148978078722294) box19941_8_gram98 box19941_8_gram99
private theorem box19941_8_gram97_checked : box19941_8_gram97.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram73_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram97_run box19941_8_gram97_left_eq box19941_8_gram97_right_eq box19941_8_gram98_checked box19941_8_gram99_checked

def box19941_8_gram73 : Tree 12 := .split 1 0xb731 4 11 (64791291125860) box19941_8_gram74 box19941_8_gram97
theorem box19941_8_gram73_checked : box19941_8_gram73.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram73_run box19941_8_gram73_left_eq box19941_8_gram73_right_eq box19941_8_gram74_checked box19941_8_gram97_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
