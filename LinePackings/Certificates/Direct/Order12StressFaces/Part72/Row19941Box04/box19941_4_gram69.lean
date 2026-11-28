module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box04.Bounds

/-! # Gram checks for row 19941 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_4_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram3_right.bind (run row19941Orientation.signs 2 0xb051b731))).map Grid.toRows)
private def box19941_4_gram69_run0 : Option (Grid 12) := box19941_4_gram69_run0Rows.map Grid.ofRows
private theorem box19941_4_gram69_run0_eq : (box19941_4_gram3_right.bind (run row19941Orientation.signs 2 0xb051b731)) = box19941_4_gram69_run0 := by decide +kernel

private theorem box19941_4_gram69_run : box19941_4_gram3_right.bind (run row19941Orientation.signs 2 0xb051b731) = box19941_4_gram69_run0 :=
  box19941_4_gram69_run0_eq

private def box19941_4_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram69_run0 0 0 4 11 (62993015669375) false).map Grid.toRows)
private def box19941_4_gram69_left : Option (Grid 12) := box19941_4_gram69_leftRows.map Grid.ofRows
private theorem box19941_4_gram69_left_eq : splitChild? row19941Orientation.signs box19941_4_gram69_run0 0 0 4 11 (62993015669375) false = box19941_4_gram69_left := by decide +kernel

private def box19941_4_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram69_run0 0 0 4 11 (62993015669375) true).map Grid.toRows)
private def box19941_4_gram69_right : Option (Grid 12) := box19941_4_gram69_rightRows.map Grid.ofRows
private theorem box19941_4_gram69_right_eq : splitChild? row19941Orientation.signs box19941_4_gram69_run0 0 0 4 11 (62993015669375) true = box19941_4_gram69_right := by decide +kernel

private def box19941_4_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram69_left.bind (run row19941Orientation.signs 1 0xb341))).map Grid.toRows)
private def box19941_4_gram70_run0 : Option (Grid 12) := box19941_4_gram70_run0Rows.map Grid.ofRows
private theorem box19941_4_gram70_run0_eq : (box19941_4_gram69_left.bind (run row19941Orientation.signs 1 0xb341)) = box19941_4_gram70_run0 := by decide +kernel

private theorem box19941_4_gram70_run : box19941_4_gram69_left.bind (run row19941Orientation.signs 1 0xb341) = box19941_4_gram70_run0 :=
  box19941_4_gram70_run0_eq

private def box19941_4_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram70_run0 0 0 3 11 (-140286672284106) false).map Grid.toRows)
private def box19941_4_gram70_left : Option (Grid 12) := box19941_4_gram70_leftRows.map Grid.ofRows
private theorem box19941_4_gram70_left_eq : splitChild? row19941Orientation.signs box19941_4_gram70_run0 0 0 3 11 (-140286672284106) false = box19941_4_gram70_left := by decide +kernel

private def box19941_4_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram70_run0 0 0 3 11 (-140286672284106) true).map Grid.toRows)
private def box19941_4_gram70_right : Option (Grid 12) := box19941_4_gram70_rightRows.map Grid.ofRows
private theorem box19941_4_gram70_right_eq : splitChild? row19941Orientation.signs box19941_4_gram70_run0 0 0 3 11 (-140286672284106) true = box19941_4_gram70_right := by decide +kernel

private def box19941_4_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram70_left.bind (run row19941Orientation.signs 32 0x87b381b3b1838173b073b253605250b1b341b0318031403187b381b34371b341b731b1837183817387b381b34371b341b18371838173b07343b1437187b381b37183b34187b381b3b1838173b34187b381b34371b341b1837183817393b887b381b3b341b731b1838173708187b381b3))).map Grid.toRows)
private def box19941_4_gram71_run0 : Option (Grid 12) := box19941_4_gram71_run0Rows.map Grid.ofRows
private theorem box19941_4_gram71_run0_eq : (box19941_4_gram70_left.bind (run row19941Orientation.signs 32 0x87b381b3b1838173b073b253605250b1b341b0318031403187b381b34371b341b731b1837183817387b381b34371b341b18371838173b07343b1437187b381b37183b34187b381b3b1838173b34187b381b34371b341b1837183817393b887b381b3b341b731b1838173708187b381b3)) = box19941_4_gram71_run0 := by decide +kernel

private def box19941_4_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram71_run0.bind (run row19941Orientation.signs 24 0x87b381b3b1838173b073b253605250b1b341b0318031403187b381b34371b341b731b1837183817387b381b34371b341))).map Grid.toRows)
private def box19941_4_gram71_run32 : Option (Grid 12) := box19941_4_gram71_run32Rows.map Grid.ofRows
private theorem box19941_4_gram71_run32_eq : (box19941_4_gram71_run0.bind (run row19941Orientation.signs 24 0x87b381b3b1838173b073b253605250b1b341b0318031403187b381b34371b341b731b1837183817387b381b34371b341)) = box19941_4_gram71_run32 := by decide +kernel

private theorem box19941_4_gram71_run : box19941_4_gram70_left.bind (run row19941Orientation.signs 56 0x87b381b3b1838173b073b253605250b1b341b0318031403187b381b34371b341b731b1837183817387b381b34371b341b18371838173b07343b1437187b381b37183b34187b381b3b1838173b34187b381b34371b341b1837183817393b887b381b3b341b731b1838173708187b381b3) = box19941_4_gram71_run32 :=
  run_from_eq row19941Orientation.signs 32 24 0x87b381b3b1838173b073b253605250b1b341b0318031403187b381b34371b341b731b1837183817387b381b34371b341b18371838173b07343b1437187b381b37183b34187b381b3b1838173b34187b381b34371b341b1837183817393b887b381b3b341b731b1838173708187b381b3 box19941_4_gram71_run0_eq (box19941_4_gram71_run32_eq)

private def box19941_4_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram71_run32 0 0 4 11 (39373272796630) false).map Grid.toRows)
private def box19941_4_gram71_left : Option (Grid 12) := box19941_4_gram71_leftRows.map Grid.ofRows
private theorem box19941_4_gram71_left_eq : splitChild? row19941Orientation.signs box19941_4_gram71_run32 0 0 4 11 (39373272796630) false = box19941_4_gram71_left := by decide +kernel

private def box19941_4_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram71_run32 0 0 4 11 (39373272796630) true).map Grid.toRows)
private def box19941_4_gram71_right : Option (Grid 12) := box19941_4_gram71_rightRows.map Grid.ofRows
private theorem box19941_4_gram71_right_eq : splitChild? row19941Orientation.signs box19941_4_gram71_run32 0 0 4 11 (39373272796630) true = box19941_4_gram71_right := by decide +kernel

private def box19941_4_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram71_left.bind (run row19941Orientation.signs 23 0x9130931093b891b490b4b073906292b1b980b940b265906260529081b971b671b3419231903150b4918454b184b0))).map Grid.toRows)
private def box19941_4_gram72_run0 : Option (Grid 12) := box19941_4_gram72_run0Rows.map Grid.ofRows
private theorem box19941_4_gram72_run0_eq : (box19941_4_gram71_left.bind (run row19941Orientation.signs 23 0x9130931093b891b490b4b073906292b1b980b940b265906260529081b971b671b3419231903150b4918454b184b0)) = box19941_4_gram72_run0 := by decide +kernel

private theorem box19941_4_gram72_run : box19941_4_gram71_left.bind (run row19941Orientation.signs 23 0x9130931093b891b490b4b073906292b1b980b940b265906260529081b971b671b3419231903150b4918454b184b0) = box19941_4_gram72_run0 :=
  box19941_4_gram72_run0_eq

def box19941_4_gram72 : Tree 12 := .close 23 0x9130931093b891b490b4b073906292b1b980b940b265906260529081b971b671b3419231903150b4918454b184b0
private theorem box19941_4_gram72_checked : box19941_4_gram72.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram71_left = true :=
  Tree.checkToFrom_close_eq box19941_4_gram72_run (by decide +kernel)

private def box19941_4_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram71_right.bind (run row19941Orientation.signs 32 0x8741849074ba907670b46094908487b3718381739062605250b197818471b341b7318731923190318031403184b064b043b074ba918487b381b3b18371838173b073b652605243b150b1b671b341b731b031403184b043b06120))).map Grid.toRows)
private def box19941_4_gram73_run0 : Option (Grid 12) := box19941_4_gram73_run0Rows.map Grid.ofRows
private theorem box19941_4_gram73_run0_eq : (box19941_4_gram71_right.bind (run row19941Orientation.signs 32 0x8741849074ba907670b46094908487b3718381739062605250b197818471b341b7318731923190318031403184b064b043b074ba918487b381b3b18371838173b073b652605243b150b1b671b341b731b031403184b043b06120)) = box19941_4_gram73_run0 := by decide +kernel

private def box19941_4_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram73_run0.bind (run row19941Orientation.signs 13 0x8741849074ba907670b46094908487b3718381739062605250b1))).map Grid.toRows)
private def box19941_4_gram73_run32 : Option (Grid 12) := box19941_4_gram73_run32Rows.map Grid.ofRows
private theorem box19941_4_gram73_run32_eq : (box19941_4_gram73_run0.bind (run row19941Orientation.signs 13 0x8741849074ba907670b46094908487b3718381739062605250b1)) = box19941_4_gram73_run32 := by decide +kernel

private theorem box19941_4_gram73_run : box19941_4_gram71_right.bind (run row19941Orientation.signs 45 0x8741849074ba907670b46094908487b3718381739062605250b197818471b341b7318731923190318031403184b064b043b074ba918487b381b3b18371838173b073b652605243b150b1b671b341b731b031403184b043b06120) = box19941_4_gram73_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0x8741849074ba907670b46094908487b3718381739062605250b197818471b341b7318731923190318031403184b064b043b074ba918487b381b3b18371838173b073b652605243b150b1b671b341b731b031403184b043b06120 box19941_4_gram73_run0_eq (box19941_4_gram73_run32_eq)

def box19941_4_gram73 : Tree 12 := .close 45 0x8741849074ba907670b46094908487b3718381739062605250b197818471b341b7318731923190318031403184b064b043b074ba918487b381b3b18371838173b073b652605243b150b1b671b341b731b031403184b043b06120
private theorem box19941_4_gram73_checked : box19941_4_gram73.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram71_right = true :=
  Tree.checkToFrom_close_eq box19941_4_gram73_run (by decide +kernel)

def box19941_4_gram71 : Tree 12 := .split 56 0x87b381b3b1838173b073b253605250b1b341b0318031403187b381b34371b341b731b1837183817387b381b34371b341b18371838173b07343b1437187b381b37183b34187b381b3b1838173b34187b381b34371b341b1837183817393b887b381b3b341b731b1838173708187b381b3 4 11 (39373272796630) box19941_4_gram72 box19941_4_gram73
private theorem box19941_4_gram71_checked : box19941_4_gram71.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram70_left = true :=
  Tree.checkToFrom_split_eq box19941_4_gram71_run box19941_4_gram71_left_eq box19941_4_gram71_right_eq box19941_4_gram72_checked box19941_4_gram73_checked

private def box19941_4_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram70_right.bind (run row19941Orientation.signs 2 0x817387b3))).map Grid.toRows)
private def box19941_4_gram74_run0 : Option (Grid 12) := box19941_4_gram74_run0Rows.map Grid.ofRows
private theorem box19941_4_gram74_run0_eq : (box19941_4_gram70_right.bind (run row19941Orientation.signs 2 0x817387b3)) = box19941_4_gram74_run0 := by decide +kernel

private theorem box19941_4_gram74_run : box19941_4_gram70_right.bind (run row19941Orientation.signs 2 0x817387b3) = box19941_4_gram74_run0 :=
  box19941_4_gram74_run0_eq

private def box19941_4_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram74_run0 0 0 1 11 (86612758542120) false).map Grid.toRows)
private def box19941_4_gram74_left : Option (Grid 12) := box19941_4_gram74_leftRows.map Grid.ofRows
private theorem box19941_4_gram74_left_eq : splitChild? row19941Orientation.signs box19941_4_gram74_run0 0 0 1 11 (86612758542120) false = box19941_4_gram74_left := by decide +kernel

private def box19941_4_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram74_run0 0 0 1 11 (86612758542120) true).map Grid.toRows)
private def box19941_4_gram74_right : Option (Grid 12) := box19941_4_gram74_rightRows.map Grid.ofRows
private theorem box19941_4_gram74_right_eq : splitChild? row19941Orientation.signs box19941_4_gram74_run0 0 0 1 11 (86612758542120) true = box19941_4_gram74_right := by decide +kernel

private def box19941_4_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram74_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_4_gram75_run0 : Option (Grid 12) := box19941_4_gram75_run0Rows.map Grid.ofRows
private theorem box19941_4_gram75_run0_eq : (box19941_4_gram74_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_4_gram75_run0 := by decide +kernel

private theorem box19941_4_gram75_run : box19941_4_gram74_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_4_gram75_run0 :=
  box19941_4_gram75_run0_eq

private def box19941_4_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram75_run0 0 0 4 11 (39373272796630) false).map Grid.toRows)
private def box19941_4_gram75_left : Option (Grid 12) := box19941_4_gram75_leftRows.map Grid.ofRows
private theorem box19941_4_gram75_left_eq : splitChild? row19941Orientation.signs box19941_4_gram75_run0 0 0 4 11 (39373272796630) false = box19941_4_gram75_left := by decide +kernel

private def box19941_4_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram75_run0 0 0 4 11 (39373272796630) true).map Grid.toRows)
private def box19941_4_gram75_right : Option (Grid 12) := box19941_4_gram75_rightRows.map Grid.ofRows
private theorem box19941_4_gram75_right_eq : splitChild? row19941Orientation.signs box19941_4_gram75_run0 0 0 4 11 (39373272796630) true = box19941_4_gram75_right := by decide +kernel

private def box19941_4_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram75_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_4_gram76_run0 : Option (Grid 12) := box19941_4_gram76_run0Rows.map Grid.ofRows
private theorem box19941_4_gram76_run0_eq : (box19941_4_gram75_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_4_gram76_run0 := by decide +kernel

private theorem box19941_4_gram76_run : box19941_4_gram75_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_4_gram76_run0 :=
  box19941_4_gram76_run0_eq

private def box19941_4_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram76_run0 0 0 3 11 (-125259586849486) false).map Grid.toRows)
private def box19941_4_gram76_left : Option (Grid 12) := box19941_4_gram76_leftRows.map Grid.ofRows
private theorem box19941_4_gram76_left_eq : splitChild? row19941Orientation.signs box19941_4_gram76_run0 0 0 3 11 (-125259586849486) false = box19941_4_gram76_left := by decide +kernel

private def box19941_4_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram76_run0 0 0 3 11 (-125259586849486) true).map Grid.toRows)
private def box19941_4_gram76_right : Option (Grid 12) := box19941_4_gram76_rightRows.map Grid.ofRows
private theorem box19941_4_gram76_right_eq : splitChild? row19941Orientation.signs box19941_4_gram76_run0 0 0 3 11 (-125259586849486) true = box19941_4_gram76_right := by decide +kernel

private def box19941_4_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram76_left.bind (run row19941Orientation.signs 15 0xa671615265326320b073605250b1708171838173b073708193b887b381b3))).map Grid.toRows)
private def box19941_4_gram77_run0 : Option (Grid 12) := box19941_4_gram77_run0Rows.map Grid.ofRows
private theorem box19941_4_gram77_run0_eq : (box19941_4_gram76_left.bind (run row19941Orientation.signs 15 0xa671615265326320b073605250b1708171838173b073708193b887b381b3)) = box19941_4_gram77_run0 := by decide +kernel

private theorem box19941_4_gram77_run : box19941_4_gram76_left.bind (run row19941Orientation.signs 15 0xa671615265326320b073605250b1708171838173b073708193b887b381b3) = box19941_4_gram77_run0 :=
  box19941_4_gram77_run0_eq

private def box19941_4_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram77_run0 0 0 1 11 (74802887105747) false).map Grid.toRows)
private def box19941_4_gram77_left : Option (Grid 12) := box19941_4_gram77_leftRows.map Grid.ofRows
private theorem box19941_4_gram77_left_eq : splitChild? row19941Orientation.signs box19941_4_gram77_run0 0 0 1 11 (74802887105747) false = box19941_4_gram77_left := by decide +kernel

private def box19941_4_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram77_run0 0 0 1 11 (74802887105747) true).map Grid.toRows)
private def box19941_4_gram77_right : Option (Grid 12) := box19941_4_gram77_rightRows.map Grid.ofRows
private theorem box19941_4_gram77_right_eq : splitChild? row19941Orientation.signs box19941_4_gram77_run0 0 0 1 11 (74802887105747) true = box19941_4_gram77_right := by decide +kernel

private def box19941_4_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram77_left.bind (run row19941Orientation.signs 32 0x9062923193b890b860b464b0b680b940b6a7906260526532a671923190316320612060b48694918440b1b67184b064b06120b073b652605250b140b1b671b251b051b731))).map Grid.toRows)
private def box19941_4_gram78_run0 : Option (Grid 12) := box19941_4_gram78_run0Rows.map Grid.ofRows
private theorem box19941_4_gram78_run0_eq : (box19941_4_gram77_left.bind (run row19941Orientation.signs 32 0x9062923193b890b860b464b0b680b940b6a7906260526532a671923190316320612060b48694918440b1b67184b064b06120b073b652605250b140b1b671b251b051b731)) = box19941_4_gram78_run0 := by decide +kernel

private def box19941_4_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram78_run0.bind (run row19941Orientation.signs 2 0x90629231))).map Grid.toRows)
private def box19941_4_gram78_run32 : Option (Grid 12) := box19941_4_gram78_run32Rows.map Grid.ofRows
private theorem box19941_4_gram78_run32_eq : (box19941_4_gram78_run0.bind (run row19941Orientation.signs 2 0x90629231)) = box19941_4_gram78_run32 := by decide +kernel

private theorem box19941_4_gram78_run : box19941_4_gram77_left.bind (run row19941Orientation.signs 34 0x9062923193b890b860b464b0b680b940b6a7906260526532a671923190316320612060b48694918440b1b67184b064b06120b073b652605250b140b1b671b251b051b731) = box19941_4_gram78_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x9062923193b890b860b464b0b680b940b6a7906260526532a671923190316320612060b48694918440b1b67184b064b06120b073b652605250b140b1b671b251b051b731 box19941_4_gram78_run0_eq (box19941_4_gram78_run32_eq)

def box19941_4_gram78 : Tree 12 := .close 34 0x9062923193b890b860b464b0b680b940b6a7906260526532a671923190316320612060b48694918440b1b67184b064b06120b073b652605250b140b1b671b251b051b731
private theorem box19941_4_gram78_checked : box19941_4_gram78.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram77_left = true :=
  Tree.checkToFrom_close_eq box19941_4_gram78_run (by decide +kernel)

private def box19941_4_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram77_right.bind (run row19941Orientation.signs 32 0x409884968694809490629231903186b084b064b0b6a760b491848073a653653240b1a34184b064b06320b6a7a5b487b381b370b3b073605254b143b150b1b671b051b731))).map Grid.toRows)
private def box19941_4_gram79_run0 : Option (Grid 12) := box19941_4_gram79_run0Rows.map Grid.ofRows
private theorem box19941_4_gram79_run0_eq : (box19941_4_gram77_right.bind (run row19941Orientation.signs 32 0x409884968694809490629231903186b084b064b0b6a760b491848073a653653240b1a34184b064b06320b6a7a5b487b381b370b3b073605254b143b150b1b671b051b731)) = box19941_4_gram79_run0 := by decide +kernel

private def box19941_4_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram79_run0.bind (run row19941Orientation.signs 2 0x40988496))).map Grid.toRows)
private def box19941_4_gram79_run32 : Option (Grid 12) := box19941_4_gram79_run32Rows.map Grid.ofRows
private theorem box19941_4_gram79_run32_eq : (box19941_4_gram79_run0.bind (run row19941Orientation.signs 2 0x40988496)) = box19941_4_gram79_run32 := by decide +kernel

private theorem box19941_4_gram79_run : box19941_4_gram77_right.bind (run row19941Orientation.signs 34 0x409884968694809490629231903186b084b064b0b6a760b491848073a653653240b1a34184b064b06320b6a7a5b487b381b370b3b073605254b143b150b1b671b051b731) = box19941_4_gram79_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x409884968694809490629231903186b084b064b0b6a760b491848073a653653240b1a34184b064b06320b6a7a5b487b381b370b3b073605254b143b150b1b671b051b731 box19941_4_gram79_run0_eq (box19941_4_gram79_run32_eq)

def box19941_4_gram79 : Tree 12 := .close 34 0x409884968694809490629231903186b084b064b0b6a760b491848073a653653240b1a34184b064b06320b6a7a5b487b381b370b3b073605254b143b150b1b671b051b731
private theorem box19941_4_gram79_checked : box19941_4_gram79.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram77_right = true :=
  Tree.checkToFrom_close_eq box19941_4_gram79_run (by decide +kernel)

def box19941_4_gram77 : Tree 12 := .split 15 0xa671615265326320b073605250b1708171838173b073708193b887b381b3 1 11 (74802887105747) box19941_4_gram78 box19941_4_gram79
private theorem box19941_4_gram77_checked : box19941_4_gram77.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram76_left = true :=
  Tree.checkToFrom_split_eq box19941_4_gram77_run box19941_4_gram77_left_eq box19941_4_gram77_right_eq box19941_4_gram78_checked box19941_4_gram79_checked

private def box19941_4_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram76_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3))).map Grid.toRows)
private def box19941_4_gram80_run0 : Option (Grid 12) := box19941_4_gram80_run0Rows.map Grid.ofRows
private theorem box19941_4_gram80_run0_eq : (box19941_4_gram76_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3)) = box19941_4_gram80_run0 := by decide +kernel

private theorem box19941_4_gram80_run : box19941_4_gram76_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3) = box19941_4_gram80_run0 :=
  box19941_4_gram80_run0_eq

private def box19941_4_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram80_run0 0 0 1 11 (74802887105747) false).map Grid.toRows)
private def box19941_4_gram80_left : Option (Grid 12) := box19941_4_gram80_leftRows.map Grid.ofRows
private theorem box19941_4_gram80_left_eq : splitChild? row19941Orientation.signs box19941_4_gram80_run0 0 0 1 11 (74802887105747) false = box19941_4_gram80_left := by decide +kernel

private def box19941_4_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram80_run0 0 0 1 11 (74802887105747) true).map Grid.toRows)
private def box19941_4_gram80_right : Option (Grid 12) := box19941_4_gram80_rightRows.map Grid.ofRows
private theorem box19941_4_gram80_right_eq : splitChild? row19941Orientation.signs box19941_4_gram80_run0 0 0 1 11 (74802887105747) true = box19941_4_gram80_right := by decide +kernel

private def box19941_4_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram80_left.bind (run row19941Orientation.signs 8 0x51b3b15353b1b310531050b1b051b031))).map Grid.toRows)
private def box19941_4_gram81_run0 : Option (Grid 12) := box19941_4_gram81_run0Rows.map Grid.ofRows
private theorem box19941_4_gram81_run0_eq : (box19941_4_gram80_left.bind (run row19941Orientation.signs 8 0x51b3b15353b1b310531050b1b051b031)) = box19941_4_gram81_run0 := by decide +kernel

private theorem box19941_4_gram81_run : box19941_4_gram80_left.bind (run row19941Orientation.signs 8 0x51b3b15353b1b310531050b1b051b031) = box19941_4_gram81_run0 :=
  box19941_4_gram81_run0_eq

def box19941_4_gram81 : Tree 12 := .close 8 0x51b3b15353b1b310531050b1b051b031
private theorem box19941_4_gram81_checked : box19941_4_gram81.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram80_left = true :=
  Tree.checkToFrom_close_eq box19941_4_gram81_run (by decide +kernel)

private def box19941_4_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram80_right.bind (run row19941Orientation.signs 32 0x429642b592659564b2a3a2639562a6326532954164b063b0b6306320b65460546052653250b140b1b671a34164b0b730632061203210b6a721b59184b754a2b3b073a6537453b253a2536052653270b150b170814351a34184b043b021306320321075baa2b521b5a5b4a1b481b3b073b253605254b150b1b251b051b731))).map Grid.toRows)
private def box19941_4_gram82_run0 : Option (Grid 12) := box19941_4_gram82_run0Rows.map Grid.ofRows
private theorem box19941_4_gram82_run0_eq : (box19941_4_gram80_right.bind (run row19941Orientation.signs 32 0x429642b592659564b2a3a2639562a6326532954164b063b0b6306320b65460546052653250b140b1b671a34164b0b730632061203210b6a721b59184b754a2b3b073a6537453b253a2536052653270b150b170814351a34184b043b021306320321075baa2b521b5a5b4a1b481b3b073b253605254b150b1b251b051b731)) = box19941_4_gram82_run0 := by decide +kernel

private def box19941_4_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram82_run0.bind (run row19941Orientation.signs 31 0x429642b592659564b2a3a2639562a6326532954164b063b0b6306320b65460546052653250b140b1b671a34164b0b730632061203210b6a721b59184b754))).map Grid.toRows)
private def box19941_4_gram82_run32 : Option (Grid 12) := box19941_4_gram82_run32Rows.map Grid.ofRows
private theorem box19941_4_gram82_run32_eq : (box19941_4_gram82_run0.bind (run row19941Orientation.signs 31 0x429642b592659564b2a3a2639562a6326532954164b063b0b6306320b65460546052653250b140b1b671a34164b0b730632061203210b6a721b59184b754)) = box19941_4_gram82_run32 := by decide +kernel

private theorem box19941_4_gram82_run : box19941_4_gram80_right.bind (run row19941Orientation.signs 63 0x429642b592659564b2a3a2639562a6326532954164b063b0b6306320b65460546052653250b140b1b671a34164b0b730632061203210b6a721b59184b754a2b3b073a6537453b253a2536052653270b150b170814351a34184b043b021306320321075baa2b521b5a5b4a1b481b3b073b253605254b150b1b251b051b731) = box19941_4_gram82_run32 :=
  run_from_eq row19941Orientation.signs 32 31 0x429642b592659564b2a3a2639562a6326532954164b063b0b6306320b65460546052653250b140b1b671a34164b0b730632061203210b6a721b59184b754a2b3b073a6537453b253a2536052653270b150b170814351a34184b043b021306320321075baa2b521b5a5b4a1b481b3b073b253605254b150b1b251b051b731 box19941_4_gram82_run0_eq (box19941_4_gram82_run32_eq)

def box19941_4_gram82 : Tree 12 := .close 63 0x429642b592659564b2a3a2639562a6326532954164b063b0b6306320b65460546052653250b140b1b671a34164b0b730632061203210b6a721b59184b754a2b3b073a6537453b253a2536052653270b150b170814351a34184b043b021306320321075baa2b521b5a5b4a1b481b3b073b253605254b150b1b251b051b731
private theorem box19941_4_gram82_checked : box19941_4_gram82.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram80_right = true :=
  Tree.checkToFrom_close_eq box19941_4_gram82_run (by decide +kernel)

def box19941_4_gram80 : Tree 12 := .split 4 0xb073708187b381b3 1 11 (74802887105747) box19941_4_gram81 box19941_4_gram82
private theorem box19941_4_gram80_checked : box19941_4_gram80.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram76_right = true :=
  Tree.checkToFrom_split_eq box19941_4_gram80_run box19941_4_gram80_left_eq box19941_4_gram80_right_eq box19941_4_gram81_checked box19941_4_gram82_checked

def box19941_4_gram76 : Tree 12 := .split 1 0xa1b4 3 11 (-125259586849486) box19941_4_gram77 box19941_4_gram80
private theorem box19941_4_gram76_checked : box19941_4_gram76.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram75_left = true :=
  Tree.checkToFrom_split_eq box19941_4_gram76_run box19941_4_gram76_left_eq box19941_4_gram76_right_eq box19941_4_gram77_checked box19941_4_gram80_checked

private def box19941_4_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram75_right.bind (run row19941Orientation.signs 32 0xb073605250b1b75474ba75b4b754b07374ba75b4b754703174ba71ba75b4b75474ba75b4b75474bab75474ba70b4b754b073a34175ba74ba70b4b7544351a05175ba74baa5b4a1b474b154b1))).map Grid.toRows)
private def box19941_4_gram83_run0 : Option (Grid 12) := box19941_4_gram83_run0Rows.map Grid.ofRows
private theorem box19941_4_gram83_run0_eq : (box19941_4_gram75_right.bind (run row19941Orientation.signs 32 0xb073605250b1b75474ba75b4b754b07374ba75b4b754703174ba71ba75b4b75474ba75b4b75474bab75474ba70b4b754b073a34175ba74ba70b4b7544351a05175ba74baa5b4a1b474b154b1)) = box19941_4_gram83_run0 := by decide +kernel

private def box19941_4_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram83_run0.bind (run row19941Orientation.signs 6 0xb073605250b1b75474ba75b4))).map Grid.toRows)
private def box19941_4_gram83_run32 : Option (Grid 12) := box19941_4_gram83_run32Rows.map Grid.ofRows
private theorem box19941_4_gram83_run32_eq : (box19941_4_gram83_run0.bind (run row19941Orientation.signs 6 0xb073605250b1b75474ba75b4)) = box19941_4_gram83_run32 := by decide +kernel

private theorem box19941_4_gram83_run : box19941_4_gram75_right.bind (run row19941Orientation.signs 38 0xb073605250b1b75474ba75b4b754b07374ba75b4b754703174ba71ba75b4b75474ba75b4b75474bab75474ba70b4b754b073a34175ba74ba70b4b7544351a05175ba74baa5b4a1b474b154b1) = box19941_4_gram83_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0xb073605250b1b75474ba75b4b754b07374ba75b4b754703174ba71ba75b4b75474ba75b4b75474bab75474ba70b4b754b073a34175ba74ba70b4b7544351a05175ba74baa5b4a1b474b154b1 box19941_4_gram83_run0_eq (box19941_4_gram83_run32_eq)

private def box19941_4_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram83_run32 0 0 3 11 (-125259586849486) false).map Grid.toRows)
private def box19941_4_gram83_left : Option (Grid 12) := box19941_4_gram83_leftRows.map Grid.ofRows
private theorem box19941_4_gram83_left_eq : splitChild? row19941Orientation.signs box19941_4_gram83_run32 0 0 3 11 (-125259586849486) false = box19941_4_gram83_left := by decide +kernel

private def box19941_4_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram83_run32 0 0 3 11 (-125259586849486) true).map Grid.toRows)
private def box19941_4_gram83_right : Option (Grid 12) := box19941_4_gram83_rightRows.map Grid.ofRows
private theorem box19941_4_gram83_right_eq : splitChild? row19941Orientation.signs box19941_4_gram83_run32 0 0 3 11 (-125259586849486) true = box19941_4_gram83_right := by decide +kernel

private def box19941_4_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram83_left.bind (run row19941Orientation.signs 32 0x80949062927197619184976484b064b0b68061b48694b05184b064b0b6806120b6a786945062a6b164b17261b05161b460b45062b6806120b6a760b48694a6b164b1b6806120b6a761b460b4869464b0b680a680b6a760b4869464b1b671a6806120b6a761b460b48694a653653264b1b6716120b6a7637561b460b4a65361536532b671a8b084b064b063206120b6a7a08775b4a0b460b48173a6536052653264b150b140b1b671a8b0632074ba71baa3b7b6a7a087a0b4a8b387b381b3b073a65361526052653250b1b7316320))).map Grid.toRows)
private def box19941_4_gram84_run0 : Option (Grid 12) := box19941_4_gram84_run0Rows.map Grid.ofRows
private theorem box19941_4_gram84_run0_eq : (box19941_4_gram83_left.bind (run row19941Orientation.signs 32 0x80949062927197619184976484b064b0b68061b48694b05184b064b0b6806120b6a786945062a6b164b17261b05161b460b45062b6806120b6a760b48694a6b164b1b6806120b6a761b460b4869464b0b680a680b6a760b4869464b1b671a6806120b6a761b460b48694a653653264b1b6716120b6a7637561b460b4a65361536532b671a8b084b064b063206120b6a7a08775b4a0b460b48173a6536052653264b150b140b1b671a8b0632074ba71baa3b7b6a7a087a0b4a8b387b381b3b073a65361526052653250b1b7316320)) = box19941_4_gram84_run0 := by decide +kernel

private def box19941_4_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram84_run0.bind (run row19941Orientation.signs 32 0x80949062927197619184976484b064b0b68061b48694b05184b064b0b6806120b6a786945062a6b164b17261b05161b460b45062b6806120b6a760b48694a6b164b1b6806120b6a761b460b4869464b0b680a680b6a760b4869464b1b671a6806120b6a761b460b48694a653653264b1b6716120b6a7637561b460b4a65361536532b671a8b084b064b063206120))).map Grid.toRows)
private def box19941_4_gram84_run32 : Option (Grid 12) := box19941_4_gram84_run32Rows.map Grid.ofRows
private theorem box19941_4_gram84_run32_eq : (box19941_4_gram84_run0.bind (run row19941Orientation.signs 32 0x80949062927197619184976484b064b0b68061b48694b05184b064b0b6806120b6a786945062a6b164b17261b05161b460b45062b6806120b6a760b48694a6b164b1b6806120b6a761b460b4869464b0b680a680b6a760b4869464b1b671a6806120b6a761b460b48694a653653264b1b6716120b6a7637561b460b4a65361536532b671a8b084b064b063206120)) = box19941_4_gram84_run32 := by decide +kernel

private def box19941_4_gram84_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram84_run32.bind (run row19941Orientation.signs 32 0x80949062927197619184976484b064b0b68061b48694b05184b064b0b6806120b6a786945062a6b164b17261b05161b460b45062b6806120b6a760b48694a6b164b1b6806120b6a761b460b48694))).map Grid.toRows)
private def box19941_4_gram84_run64 : Option (Grid 12) := box19941_4_gram84_run64Rows.map Grid.ofRows
private theorem box19941_4_gram84_run64_eq : (box19941_4_gram84_run32.bind (run row19941Orientation.signs 32 0x80949062927197619184976484b064b0b68061b48694b05184b064b0b6806120b6a786945062a6b164b17261b05161b460b45062b6806120b6a760b48694a6b164b1b6806120b6a761b460b48694)) = box19941_4_gram84_run64 := by decide +kernel

private def box19941_4_gram84_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram84_run64.bind (run row19941Orientation.signs 7 0x80949062927197619184976484b0))).map Grid.toRows)
private def box19941_4_gram84_run96 : Option (Grid 12) := box19941_4_gram84_run96Rows.map Grid.ofRows
private theorem box19941_4_gram84_run96_eq : (box19941_4_gram84_run64.bind (run row19941Orientation.signs 7 0x80949062927197619184976484b0)) = box19941_4_gram84_run96 := by decide +kernel

private theorem box19941_4_gram84_run : box19941_4_gram83_left.bind (run row19941Orientation.signs 103 0x80949062927197619184976484b064b0b68061b48694b05184b064b0b6806120b6a786945062a6b164b17261b05161b460b45062b6806120b6a760b48694a6b164b1b6806120b6a761b460b4869464b0b680a680b6a760b4869464b1b671a6806120b6a761b460b48694a653653264b1b6716120b6a7637561b460b4a65361536532b671a8b084b064b063206120b6a7a08775b4a0b460b48173a6536052653264b150b140b1b671a8b0632074ba71baa3b7b6a7a087a0b4a8b387b381b3b073a65361526052653250b1b7316320) = box19941_4_gram84_run96 :=
  run_from_eq row19941Orientation.signs 32 71 0x80949062927197619184976484b064b0b68061b48694b05184b064b0b6806120b6a786945062a6b164b17261b05161b460b45062b6806120b6a760b48694a6b164b1b6806120b6a761b460b4869464b0b680a680b6a760b4869464b1b671a6806120b6a761b460b48694a653653264b1b6716120b6a7637561b460b4a65361536532b671a8b084b064b063206120b6a7a08775b4a0b460b48173a6536052653264b150b140b1b671a8b0632074ba71baa3b7b6a7a087a0b4a8b387b381b3b073a65361526052653250b1b7316320 box19941_4_gram84_run0_eq (run_from_eq row19941Orientation.signs 32 39 0x80949062927197619184976484b064b0b68061b48694b05184b064b0b6806120b6a786945062a6b164b17261b05161b460b45062b6806120b6a760b48694a6b164b1b6806120b6a761b460b4869464b0b680a680b6a760b4869464b1b671a6806120b6a761b460b48694a653653264b1b6716120b6a7637561b460b4a65361536532b671a8b084b064b063206120 box19941_4_gram84_run32_eq (run_from_eq row19941Orientation.signs 32 7 0x80949062927197619184976484b064b0b68061b48694b05184b064b0b6806120b6a786945062a6b164b17261b05161b460b45062b6806120b6a760b48694a6b164b1b6806120b6a761b460b48694 box19941_4_gram84_run64_eq (box19941_4_gram84_run96_eq)))

def box19941_4_gram84 : Tree 12 := .close 103 0x80949062927197619184976484b064b0b68061b48694b05184b064b0b6806120b6a786945062a6b164b17261b05161b460b45062b6806120b6a760b48694a6b164b1b6806120b6a761b460b4869464b0b680a680b6a760b4869464b1b671a6806120b6a761b460b48694a653653264b1b6716120b6a7637561b460b4a65361536532b671a8b084b064b063206120b6a7a08775b4a0b460b48173a6536052653264b150b140b1b671a8b0632074ba71baa3b7b6a7a087a0b4a8b387b381b3b073a65361526052653250b1b7316320
private theorem box19941_4_gram84_checked : box19941_4_gram84.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram83_left = true :=
  Tree.checkToFrom_close_eq box19941_4_gram84_run (by decide +kernel)

private def box19941_4_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram83_right.bind (run row19941Orientation.signs 32 0x631061ba60b4b6536152653263b0b630b6a7b0545062a6b1b68061b460b4869464b0b6808694b67184b064b0b730632071bab6a7b073a65361526052653250b140b1b671b7306320612071bab073605250b1b730b073))).map Grid.toRows)
private def box19941_4_gram85_run0 : Option (Grid 12) := box19941_4_gram85_run0Rows.map Grid.ofRows
private theorem box19941_4_gram85_run0_eq : (box19941_4_gram83_right.bind (run row19941Orientation.signs 32 0x631061ba60b4b6536152653263b0b630b6a7b0545062a6b1b68061b460b4869464b0b6808694b67184b064b0b730632071bab6a7b073a65361526052653250b140b1b671b7306320612071bab073605250b1b730b073)) = box19941_4_gram85_run0 := by decide +kernel

private def box19941_4_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram85_run0.bind (run row19941Orientation.signs 11 0x631061ba60b4b6536152653263b0b630b6a7b0545062))).map Grid.toRows)
private def box19941_4_gram85_run32 : Option (Grid 12) := box19941_4_gram85_run32Rows.map Grid.ofRows
private theorem box19941_4_gram85_run32_eq : (box19941_4_gram85_run0.bind (run row19941Orientation.signs 11 0x631061ba60b4b6536152653263b0b630b6a7b0545062)) = box19941_4_gram85_run32 := by decide +kernel

private theorem box19941_4_gram85_run : box19941_4_gram83_right.bind (run row19941Orientation.signs 43 0x631061ba60b4b6536152653263b0b630b6a7b0545062a6b1b68061b460b4869464b0b6808694b67184b064b0b730632071bab6a7b073a65361526052653250b140b1b671b7306320612071bab073605250b1b730b073) = box19941_4_gram85_run32 :=
  run_from_eq row19941Orientation.signs 32 11 0x631061ba60b4b6536152653263b0b630b6a7b0545062a6b1b68061b460b4869464b0b6808694b67184b064b0b730632071bab6a7b073a65361526052653250b140b1b671b7306320612071bab073605250b1b730b073 box19941_4_gram85_run0_eq (box19941_4_gram85_run32_eq)

def box19941_4_gram85 : Tree 12 := .close 43 0x631061ba60b4b6536152653263b0b630b6a7b0545062a6b1b68061b460b4869464b0b6808694b67184b064b0b730632071bab6a7b073a65361526052653250b140b1b671b7306320612071bab073605250b1b730b073
private theorem box19941_4_gram85_checked : box19941_4_gram85.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram83_right = true :=
  Tree.checkToFrom_close_eq box19941_4_gram85_run (by decide +kernel)

def box19941_4_gram83 : Tree 12 := .split 38 0xb073605250b1b75474ba75b4b754b07374ba75b4b754703174ba71ba75b4b75474ba75b4b75474bab75474ba70b4b754b073a34175ba74ba70b4b7544351a05175ba74baa5b4a1b474b154b1 3 11 (-125259586849486) box19941_4_gram84 box19941_4_gram85
private theorem box19941_4_gram83_checked : box19941_4_gram83.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram75_right = true :=
  Tree.checkToFrom_split_eq box19941_4_gram83_run box19941_4_gram83_left_eq box19941_4_gram83_right_eq box19941_4_gram84_checked box19941_4_gram85_checked

def box19941_4_gram75 : Tree 12 := .split 1 0xb051 4 11 (39373272796630) box19941_4_gram76 box19941_4_gram83
private theorem box19941_4_gram75_checked : box19941_4_gram75.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram74_left = true :=
  Tree.checkToFrom_split_eq box19941_4_gram75_run box19941_4_gram75_left_eq box19941_4_gram75_right_eq box19941_4_gram76_checked box19941_4_gram83_checked

private def box19941_4_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram74_right.bind (run row19941Orientation.signs 10 0x65326320605250b1b073708181b3b251b051b731))).map Grid.toRows)
private def box19941_4_gram86_run0 : Option (Grid 12) := box19941_4_gram86_run0Rows.map Grid.ofRows
private theorem box19941_4_gram86_run0_eq : (box19941_4_gram74_right.bind (run row19941Orientation.signs 10 0x65326320605250b1b073708181b3b251b051b731)) = box19941_4_gram86_run0 := by decide +kernel

private theorem box19941_4_gram86_run : box19941_4_gram74_right.bind (run row19941Orientation.signs 10 0x65326320605250b1b073708181b3b251b051b731) = box19941_4_gram86_run0 :=
  box19941_4_gram86_run0_eq

private def box19941_4_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram86_run0 0 0 4 11 (39373272796630) false).map Grid.toRows)
private def box19941_4_gram86_left : Option (Grid 12) := box19941_4_gram86_leftRows.map Grid.ofRows
private theorem box19941_4_gram86_left_eq : splitChild? row19941Orientation.signs box19941_4_gram86_run0 0 0 4 11 (39373272796630) false = box19941_4_gram86_left := by decide +kernel

private def box19941_4_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram86_run0 0 0 4 11 (39373272796630) true).map Grid.toRows)
private def box19941_4_gram86_right : Option (Grid 12) := box19941_4_gram86_rightRows.map Grid.ofRows
private theorem box19941_4_gram86_right_eq : splitChild? row19941Orientation.signs box19941_4_gram86_run0 0 0 4 11 (39373272796630) true = box19941_4_gram86_right := by decide +kernel

private def box19941_4_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram86_left.bind (run row19941Orientation.signs 32 0x50626052b05160b450b4b654b073506270b460b4b05164b0b0735062b6a770b460b4b654a6326532b6806320869464b0b680b6a786946052a632b67184b064b06120b6a760b450b4b073a6537453a25365327081b671a34163206120b6a775b487a3a653745360524351a341a2b5a5b475b4a1b450b4745354b143b1))).map Grid.toRows)
private def box19941_4_gram87_run0 : Option (Grid 12) := box19941_4_gram87_run0Rows.map Grid.ofRows
private theorem box19941_4_gram87_run0_eq : (box19941_4_gram86_left.bind (run row19941Orientation.signs 32 0x50626052b05160b450b4b654b073506270b460b4b05164b0b0735062b6a770b460b4b654a6326532b6806320869464b0b680b6a786946052a632b67184b064b06120b6a760b450b4b073a6537453a25365327081b671a34163206120b6a775b487a3a653745360524351a341a2b5a5b475b4a1b450b4745354b143b1)) = box19941_4_gram87_run0 := by decide +kernel

private def box19941_4_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram87_run0.bind (run row19941Orientation.signs 30 0x50626052b05160b450b4b654b073506270b460b4b05164b0b0735062b6a770b460b4b654a6326532b6806320869464b0b680b6a786946052a632b671))).map Grid.toRows)
private def box19941_4_gram87_run32 : Option (Grid 12) := box19941_4_gram87_run32Rows.map Grid.ofRows
private theorem box19941_4_gram87_run32_eq : (box19941_4_gram87_run0.bind (run row19941Orientation.signs 30 0x50626052b05160b450b4b654b073506270b460b4b05164b0b0735062b6a770b460b4b654a6326532b6806320869464b0b680b6a786946052a632b671)) = box19941_4_gram87_run32 := by decide +kernel

private theorem box19941_4_gram87_run : box19941_4_gram86_left.bind (run row19941Orientation.signs 62 0x50626052b05160b450b4b654b073506270b460b4b05164b0b0735062b6a770b460b4b654a6326532b6806320869464b0b680b6a786946052a632b67184b064b06120b6a760b450b4b073a6537453a25365327081b671a34163206120b6a775b487a3a653745360524351a341a2b5a5b475b4a1b450b4745354b143b1) = box19941_4_gram87_run32 :=
  run_from_eq row19941Orientation.signs 32 30 0x50626052b05160b450b4b654b073506270b460b4b05164b0b0735062b6a770b460b4b654a6326532b6806320869464b0b680b6a786946052a632b67184b064b06120b6a760b450b4b073a6537453a25365327081b671a34163206120b6a775b487a3a653745360524351a341a2b5a5b475b4a1b450b4745354b143b1 box19941_4_gram87_run0_eq (box19941_4_gram87_run32_eq)

private def box19941_4_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram87_run32 0 0 3 11 (-125259586849486) false).map Grid.toRows)
private def box19941_4_gram87_left : Option (Grid 12) := box19941_4_gram87_leftRows.map Grid.ofRows
private theorem box19941_4_gram87_left_eq : splitChild? row19941Orientation.signs box19941_4_gram87_run32 0 0 3 11 (-125259586849486) false = box19941_4_gram87_left := by decide +kernel

private def box19941_4_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram87_run32 0 0 3 11 (-125259586849486) true).map Grid.toRows)
private def box19941_4_gram87_right : Option (Grid 12) := box19941_4_gram87_rightRows.map Grid.ofRows
private theorem box19941_4_gram87_right_eq : splitChild? row19941Orientation.signs box19941_4_gram87_run32 0 0 3 11 (-125259586849486) true = box19941_4_gram87_right := by decide +kernel

private def box19941_4_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram87_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_4_gram88_run0 : Option (Grid 12) := box19941_4_gram88_run0Rows.map Grid.ofRows
private theorem box19941_4_gram88_run0_eq : (box19941_4_gram87_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_4_gram88_run0 := by decide +kernel

private theorem box19941_4_gram88_run : box19941_4_gram87_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_4_gram88_run0 :=
  box19941_4_gram88_run0_eq

def box19941_4_gram88 : Tree 12 := .close 1 0xb031
private theorem box19941_4_gram88_checked : box19941_4_gram88.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram87_left = true :=
  Tree.checkToFrom_close_eq box19941_4_gram88_run (by decide +kernel)

private def box19941_4_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram87_right.bind (run row19941Orientation.signs 24 0xb421429642b521b5b26592659564b654b2a3a263a6326532954164b063b063709184b65481b370b3b073b05184b064b0))).map Grid.toRows)
private def box19941_4_gram89_run0 : Option (Grid 12) := box19941_4_gram89_run0Rows.map Grid.ofRows
private theorem box19941_4_gram89_run0_eq : (box19941_4_gram87_right.bind (run row19941Orientation.signs 24 0xb421429642b521b5b26592659564b654b2a3a263a6326532954164b063b063709184b65481b370b3b073b05184b064b0)) = box19941_4_gram89_run0 := by decide +kernel

private theorem box19941_4_gram89_run : box19941_4_gram87_right.bind (run row19941Orientation.signs 24 0xb421429642b521b5b26592659564b654b2a3a263a6326532954164b063b063709184b65481b370b3b073b05184b064b0) = box19941_4_gram89_run0 :=
  box19941_4_gram89_run0_eq

def box19941_4_gram89 : Tree 12 := .close 24 0xb421429642b521b5b26592659564b654b2a3a263a6326532954164b063b063709184b65481b370b3b073b05184b064b0
private theorem box19941_4_gram89_checked : box19941_4_gram89.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram87_right = true :=
  Tree.checkToFrom_close_eq box19941_4_gram89_run (by decide +kernel)

def box19941_4_gram87 : Tree 12 := .split 62 0x50626052b05160b450b4b654b073506270b460b4b05164b0b0735062b6a770b460b4b654a6326532b6806320869464b0b680b6a786946052a632b67184b064b06120b6a760b450b4b073a6537453a25365327081b671a34163206120b6a775b487a3a653745360524351a341a2b5a5b475b4a1b450b4745354b143b1 3 11 (-125259586849486) box19941_4_gram88 box19941_4_gram89
private theorem box19941_4_gram87_checked : box19941_4_gram87.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram86_left = true :=
  Tree.checkToFrom_split_eq box19941_4_gram87_run box19941_4_gram87_left_eq box19941_4_gram87_right_eq box19941_4_gram88_checked box19941_4_gram89_checked

private def box19941_4_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram86_right.bind (run row19941Orientation.signs 32 0x8094906292719761726197a661b5a67561b460b4a9646532a6b164b1b65175baa57661b563756532637561b49184653284b064b0b6a76375a6536532a341637575b4435174baa5b4a1b454b1))).map Grid.toRows)
private def box19941_4_gram90_run0 : Option (Grid 12) := box19941_4_gram90_run0Rows.map Grid.ofRows
private theorem box19941_4_gram90_run0_eq : (box19941_4_gram86_right.bind (run row19941Orientation.signs 32 0x8094906292719761726197a661b5a67561b460b4a9646532a6b164b1b65175baa57661b563756532637561b49184653284b064b0b6a76375a6536532a341637575b4435174baa5b4a1b454b1)) = box19941_4_gram90_run0 := by decide +kernel

private def box19941_4_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram90_run0.bind (run row19941Orientation.signs 6 0x8094906292719761726197a6))).map Grid.toRows)
private def box19941_4_gram90_run32 : Option (Grid 12) := box19941_4_gram90_run32Rows.map Grid.ofRows
private theorem box19941_4_gram90_run32_eq : (box19941_4_gram90_run0.bind (run row19941Orientation.signs 6 0x8094906292719761726197a6)) = box19941_4_gram90_run32 := by decide +kernel

private theorem box19941_4_gram90_run : box19941_4_gram86_right.bind (run row19941Orientation.signs 38 0x8094906292719761726197a661b5a67561b460b4a9646532a6b164b1b65175baa57661b563756532637561b49184653284b064b0b6a76375a6536532a341637575b4435174baa5b4a1b454b1) = box19941_4_gram90_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x8094906292719761726197a661b5a67561b460b4a9646532a6b164b1b65175baa57661b563756532637561b49184653284b064b0b6a76375a6536532a341637575b4435174baa5b4a1b454b1 box19941_4_gram90_run0_eq (box19941_4_gram90_run32_eq)

def box19941_4_gram90 : Tree 12 := .close 38 0x8094906292719761726197a661b5a67561b460b4a9646532a6b164b1b65175baa57661b563756532637561b49184653284b064b0b6a76375a6536532a341637575b4435174baa5b4a1b454b1
private theorem box19941_4_gram90_checked : box19941_4_gram90.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram86_right = true :=
  Tree.checkToFrom_close_eq box19941_4_gram90_run (by decide +kernel)

def box19941_4_gram86 : Tree 12 := .split 10 0x65326320605250b1b073708181b3b251b051b731 4 11 (39373272796630) box19941_4_gram87 box19941_4_gram90
private theorem box19941_4_gram86_checked : box19941_4_gram86.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram74_right = true :=
  Tree.checkToFrom_split_eq box19941_4_gram86_run box19941_4_gram86_left_eq box19941_4_gram86_right_eq box19941_4_gram87_checked box19941_4_gram90_checked

def box19941_4_gram74 : Tree 12 := .split 2 0x817387b3 1 11 (86612758542120) box19941_4_gram75 box19941_4_gram86
private theorem box19941_4_gram74_checked : box19941_4_gram74.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram70_right = true :=
  Tree.checkToFrom_split_eq box19941_4_gram74_run box19941_4_gram74_left_eq box19941_4_gram74_right_eq box19941_4_gram75_checked box19941_4_gram86_checked

def box19941_4_gram70 : Tree 12 := .split 1 0xb341 3 11 (-140286672284106) box19941_4_gram71 box19941_4_gram74
private theorem box19941_4_gram70_checked : box19941_4_gram70.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram69_left = true :=
  Tree.checkToFrom_split_eq box19941_4_gram70_run box19941_4_gram70_left_eq box19941_4_gram70_right_eq box19941_4_gram71_checked box19941_4_gram74_checked

private def box19941_4_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram69_right.bind (run row19941Orientation.signs 32 0x54ba42962196a57664b5a675a5b475b461b4b6749174a6536152653264b154b1b671b471547192719761b741423174baa3b7b6a763754375a5b475b471b461b4b674b17491746152653254b1b4715471b74164b074bab6a7637597b475b471b491a4a974a674b174b073653254b1b4715471b051b741b34164b074bab6a76375437575b4a1b471b4a674b174b07454b1b4715471b051b74164b074bab6a775b471b470b4a674b174b07464b154b1b671b4715471b051b74174bab6a775b471b470b4a674b17464b1b4715471b74174bab6a775b4a674b4715471b74174ba75b4b74174bab74174bab74174bab74174ba54b1))).map Grid.toRows)
private def box19941_4_gram91_run0 : Option (Grid 12) := box19941_4_gram91_run0Rows.map Grid.ofRows
private theorem box19941_4_gram91_run0_eq : (box19941_4_gram69_right.bind (run row19941Orientation.signs 32 0x54ba42962196a57664b5a675a5b475b461b4b6749174a6536152653264b154b1b671b471547192719761b741423174baa3b7b6a763754375a5b475b471b461b4b674b17491746152653254b1b4715471b74164b074bab6a7637597b475b471b491a4a974a674b174b073653254b1b4715471b051b741b34164b074bab6a76375437575b4a1b471b4a674b174b07454b1b4715471b051b74164b074bab6a775b471b470b4a674b174b07464b154b1b671b4715471b051b74174bab6a775b471b470b4a674b17464b1b4715471b74174bab6a775b4a674b4715471b74174ba75b4b74174bab74174bab74174bab74174ba54b1)) = box19941_4_gram91_run0 := by decide +kernel

private def box19941_4_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram91_run0.bind (run row19941Orientation.signs 32 0x54ba42962196a57664b5a675a5b475b461b4b6749174a6536152653264b154b1b671b471547192719761b741423174baa3b7b6a763754375a5b475b471b461b4b674b17491746152653254b1b4715471b74164b074bab6a7637597b475b471b491a4a974a674b174b073653254b1b4715471b051b741b34164b074bab6a76375437575b4a1b471b4a674b174b07454b1b4715471b051b74164b074bab6a775b471b470b4a674b174b07464b154b1b671b471))).map Grid.toRows)
private def box19941_4_gram91_run32 : Option (Grid 12) := box19941_4_gram91_run32Rows.map Grid.ofRows
private theorem box19941_4_gram91_run32_eq : (box19941_4_gram91_run0.bind (run row19941Orientation.signs 32 0x54ba42962196a57664b5a675a5b475b461b4b6749174a6536152653264b154b1b671b471547192719761b741423174baa3b7b6a763754375a5b475b471b461b4b674b17491746152653254b1b4715471b74164b074bab6a7637597b475b471b491a4a974a674b174b073653254b1b4715471b051b741b34164b074bab6a76375437575b4a1b471b4a674b174b07454b1b4715471b051b74164b074bab6a775b471b470b4a674b174b07464b154b1b671b471)) = box19941_4_gram91_run32 := by decide +kernel

private def box19941_4_gram91_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram91_run32.bind (run row19941Orientation.signs 32 0x54ba42962196a57664b5a675a5b475b461b4b6749174a6536152653264b154b1b671b471547192719761b741423174baa3b7b6a763754375a5b475b471b461b4b674b17491746152653254b1b4715471b74164b074bab6a7637597b475b471b491a4a974a674b174b073653254b1b4715471))).map Grid.toRows)
private def box19941_4_gram91_run64 : Option (Grid 12) := box19941_4_gram91_run64Rows.map Grid.ofRows
private theorem box19941_4_gram91_run64_eq : (box19941_4_gram91_run32.bind (run row19941Orientation.signs 32 0x54ba42962196a57664b5a675a5b475b461b4b6749174a6536152653264b154b1b671b471547192719761b741423174baa3b7b6a763754375a5b475b471b461b4b674b17491746152653254b1b4715471b74164b074bab6a7637597b475b471b491a4a974a674b174b073653254b1b4715471)) = box19941_4_gram91_run64 := by decide +kernel

private def box19941_4_gram91_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram91_run64.bind (run row19941Orientation.signs 25 0x54ba42962196a57664b5a675a5b475b461b4b6749174a6536152653264b154b1b671b471547192719761b741423174baa3b7))).map Grid.toRows)
private def box19941_4_gram91_run96 : Option (Grid 12) := box19941_4_gram91_run96Rows.map Grid.ofRows
private theorem box19941_4_gram91_run96_eq : (box19941_4_gram91_run64.bind (run row19941Orientation.signs 25 0x54ba42962196a57664b5a675a5b475b461b4b6749174a6536152653264b154b1b671b471547192719761b741423174baa3b7)) = box19941_4_gram91_run96 := by decide +kernel

private theorem box19941_4_gram91_run : box19941_4_gram69_right.bind (run row19941Orientation.signs 121 0x54ba42962196a57664b5a675a5b475b461b4b6749174a6536152653264b154b1b671b471547192719761b741423174baa3b7b6a763754375a5b475b471b461b4b674b17491746152653254b1b4715471b74164b074bab6a7637597b475b471b491a4a974a674b174b073653254b1b4715471b051b741b34164b074bab6a76375437575b4a1b471b4a674b174b07454b1b4715471b051b74164b074bab6a775b471b470b4a674b174b07464b154b1b671b4715471b051b74174bab6a775b471b470b4a674b17464b1b4715471b74174bab6a775b4a674b4715471b74174ba75b4b74174bab74174bab74174bab74174ba54b1) = box19941_4_gram91_run96 :=
  run_from_eq row19941Orientation.signs 32 89 0x54ba42962196a57664b5a675a5b475b461b4b6749174a6536152653264b154b1b671b471547192719761b741423174baa3b7b6a763754375a5b475b471b461b4b674b17491746152653254b1b4715471b74164b074bab6a7637597b475b471b491a4a974a674b174b073653254b1b4715471b051b741b34164b074bab6a76375437575b4a1b471b4a674b174b07454b1b4715471b051b74164b074bab6a775b471b470b4a674b174b07464b154b1b671b4715471b051b74174bab6a775b471b470b4a674b17464b1b4715471b74174bab6a775b4a674b4715471b74174ba75b4b74174bab74174bab74174bab74174ba54b1 box19941_4_gram91_run0_eq (run_from_eq row19941Orientation.signs 32 57 0x54ba42962196a57664b5a675a5b475b461b4b6749174a6536152653264b154b1b671b471547192719761b741423174baa3b7b6a763754375a5b475b471b461b4b674b17491746152653254b1b4715471b74164b074bab6a7637597b475b471b491a4a974a674b174b073653254b1b4715471b051b741b34164b074bab6a76375437575b4a1b471b4a674b174b07454b1b4715471b051b74164b074bab6a775b471b470b4a674b174b07464b154b1b671b471 box19941_4_gram91_run32_eq (run_from_eq row19941Orientation.signs 32 25 0x54ba42962196a57664b5a675a5b475b461b4b6749174a6536152653264b154b1b671b471547192719761b741423174baa3b7b6a763754375a5b475b471b461b4b674b17491746152653254b1b4715471b74164b074bab6a7637597b475b471b491a4a974a674b174b073653254b1b4715471 box19941_4_gram91_run64_eq (box19941_4_gram91_run96_eq)))

private def box19941_4_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram91_run96 0 0 3 11 (-132681440003978) false).map Grid.toRows)
private def box19941_4_gram91_left : Option (Grid 12) := box19941_4_gram91_leftRows.map Grid.ofRows
private theorem box19941_4_gram91_left_eq : splitChild? row19941Orientation.signs box19941_4_gram91_run96 0 0 3 11 (-132681440003978) false = box19941_4_gram91_left := by decide +kernel

private def box19941_4_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram91_run96 0 0 3 11 (-132681440003978) true).map Grid.toRows)
private def box19941_4_gram91_right : Option (Grid 12) := box19941_4_gram91_rightRows.map Grid.ofRows
private theorem box19941_4_gram91_right_eq : splitChild? row19941Orientation.signs box19941_4_gram91_run96 0 0 3 11 (-132681440003978) true = box19941_4_gram91_right := by decide +kernel

private def box19941_4_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram91_left.bind (run row19941Orientation.signs 3 0x542121303210))).map Grid.toRows)
private def box19941_4_gram92_run0 : Option (Grid 12) := box19941_4_gram92_run0Rows.map Grid.ofRows
private theorem box19941_4_gram92_run0_eq : (box19941_4_gram91_left.bind (run row19941Orientation.signs 3 0x542121303210)) = box19941_4_gram92_run0 := by decide +kernel

private theorem box19941_4_gram92_run : box19941_4_gram91_left.bind (run row19941Orientation.signs 3 0x542121303210) = box19941_4_gram92_run0 :=
  box19941_4_gram92_run0_eq

def box19941_4_gram92 : Tree 12 := .close 3 0x542121303210
private theorem box19941_4_gram92_checked : box19941_4_gram92.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram91_left = true :=
  Tree.checkToFrom_close_eq box19941_4_gram92_run (by decide +kernel)

private def box19941_4_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram91_right.bind (run row19941Orientation.signs 3 0x542121303210))).map Grid.toRows)
private def box19941_4_gram93_run0 : Option (Grid 12) := box19941_4_gram93_run0Rows.map Grid.ofRows
private theorem box19941_4_gram93_run0_eq : (box19941_4_gram91_right.bind (run row19941Orientation.signs 3 0x542121303210)) = box19941_4_gram93_run0 := by decide +kernel

private theorem box19941_4_gram93_run : box19941_4_gram91_right.bind (run row19941Orientation.signs 3 0x542121303210) = box19941_4_gram93_run0 :=
  box19941_4_gram93_run0_eq

def box19941_4_gram93 : Tree 12 := .close 3 0x542121303210
private theorem box19941_4_gram93_checked : box19941_4_gram93.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram91_right = true :=
  Tree.checkToFrom_close_eq box19941_4_gram93_run (by decide +kernel)

def box19941_4_gram91 : Tree 12 := .split 121 0x54ba42962196a57664b5a675a5b475b461b4b6749174a6536152653264b154b1b671b471547192719761b741423174baa3b7b6a763754375a5b475b471b461b4b674b17491746152653254b1b4715471b74164b074bab6a7637597b475b471b491a4a974a674b174b073653254b1b4715471b051b741b34164b074bab6a76375437575b4a1b471b4a674b174b07454b1b4715471b051b74164b074bab6a775b471b470b4a674b174b07464b154b1b671b4715471b051b74174bab6a775b471b470b4a674b17464b1b4715471b74174bab6a775b4a674b4715471b74174ba75b4b74174bab74174bab74174bab74174ba54b1 3 11 (-132681440003978) box19941_4_gram92 box19941_4_gram93
private theorem box19941_4_gram91_checked : box19941_4_gram91.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram69_right = true :=
  Tree.checkToFrom_split_eq box19941_4_gram91_run box19941_4_gram91_left_eq box19941_4_gram91_right_eq box19941_4_gram92_checked box19941_4_gram93_checked

def box19941_4_gram69 : Tree 12 := .split 2 0xb051b731 4 11 (62993015669375) box19941_4_gram70 box19941_4_gram91
theorem box19941_4_gram69_checked : box19941_4_gram69.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box19941_4_gram69_run box19941_4_gram69_left_eq box19941_4_gram69_right_eq box19941_4_gram70_checked box19941_4_gram91_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
