module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box14.Bounds

/-! # Gram checks for row 19941 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram11_left.bind (run row19941Orientation.signs 3 0xb652b052b251))).map Grid.toRows)
private def box19941_14_gram12_run0 : Option (Grid 12) := box19941_14_gram12_run0Rows.map Grid.ofRows
private theorem box19941_14_gram12_run0_eq : (box19941_14_gram11_left.bind (run row19941Orientation.signs 3 0xb652b052b251)) = box19941_14_gram12_run0 := by decide +kernel

private theorem box19941_14_gram12_run : box19941_14_gram11_left.bind (run row19941Orientation.signs 3 0xb652b052b251) = box19941_14_gram12_run0 :=
  box19941_14_gram12_run0_eq

private def box19941_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram12_run0 0 0 3 11 (-137029133327611) false).map Grid.toRows)
private def box19941_14_gram12_left : Option (Grid 12) := box19941_14_gram12_leftRows.map Grid.ofRows
private theorem box19941_14_gram12_left_eq : splitChild? row19941Orientation.signs box19941_14_gram12_run0 0 0 3 11 (-137029133327611) false = box19941_14_gram12_left := by decide +kernel

private def box19941_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram12_run0 0 0 3 11 (-137029133327611) true).map Grid.toRows)
private def box19941_14_gram12_right : Option (Grid 12) := box19941_14_gram12_rightRows.map Grid.ofRows
private theorem box19941_14_gram12_right_eq : splitChild? row19941Orientation.signs box19941_14_gram12_run0 0 0 3 11 (-137029133327611) true = box19941_14_gram12_right := by decide +kernel

private def box19941_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram12_left.bind (run row19941Orientation.signs 6 0x708393b887b3b671b731b031))).map Grid.toRows)
private def box19941_14_gram13_run0 : Option (Grid 12) := box19941_14_gram13_run0Rows.map Grid.ofRows
private theorem box19941_14_gram13_run0_eq : (box19941_14_gram12_left.bind (run row19941Orientation.signs 6 0x708393b887b3b671b731b031)) = box19941_14_gram13_run0 := by decide +kernel

private theorem box19941_14_gram13_run : box19941_14_gram12_left.bind (run row19941Orientation.signs 6 0x708393b887b3b671b731b031) = box19941_14_gram13_run0 :=
  box19941_14_gram13_run0_eq

private def box19941_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram13_run0 0 0 4 11 (44323107843746) false).map Grid.toRows)
private def box19941_14_gram13_left : Option (Grid 12) := box19941_14_gram13_leftRows.map Grid.ofRows
private theorem box19941_14_gram13_left_eq : splitChild? row19941Orientation.signs box19941_14_gram13_run0 0 0 4 11 (44323107843746) false = box19941_14_gram13_left := by decide +kernel

private def box19941_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram13_run0 0 0 4 11 (44323107843746) true).map Grid.toRows)
private def box19941_14_gram13_right : Option (Grid 12) := box19941_14_gram13_rightRows.map Grid.ofRows
private theorem box19941_14_gram13_right_eq : splitChild? row19941Orientation.signs box19941_14_gram13_run0 0 0 4 11 (44323107843746) true = box19941_14_gram13_right := by decide +kernel

private theorem box19941_14_gram14_run : box19941_14_gram13_left.bind (run row19941Orientation.signs 0 0x0) = box19941_14_gram13_left :=
  run_from_zero row19941Orientation.signs 0 box19941_14_gram13_left

private def box19941_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram13_left 0 0 1 11 (32734854658263) false).map Grid.toRows)
private def box19941_14_gram14_left : Option (Grid 12) := box19941_14_gram14_leftRows.map Grid.ofRows
private theorem box19941_14_gram14_left_eq : splitChild? row19941Orientation.signs box19941_14_gram13_left 0 0 1 11 (32734854658263) false = box19941_14_gram14_left := by decide +kernel

private def box19941_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram13_left 0 0 1 11 (32734854658263) true).map Grid.toRows)
private def box19941_14_gram14_right : Option (Grid 12) := box19941_14_gram14_rightRows.map Grid.ofRows
private theorem box19941_14_gram14_right_eq : splitChild? row19941Orientation.signs box19941_14_gram13_left 0 0 1 11 (32734854658263) true = box19941_14_gram14_right := by decide +kernel

private def box19941_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram14_left.bind (run row19941Orientation.signs 11 0x81b0431040b1b031b652b05254b142b1b251b941b731))).map Grid.toRows)
private def box19941_14_gram15_run0 : Option (Grid 12) := box19941_14_gram15_run0Rows.map Grid.ofRows
private theorem box19941_14_gram15_run0_eq : (box19941_14_gram14_left.bind (run row19941Orientation.signs 11 0x81b0431040b1b031b652b05254b142b1b251b941b731)) = box19941_14_gram15_run0 := by decide +kernel

private theorem box19941_14_gram15_run : box19941_14_gram14_left.bind (run row19941Orientation.signs 11 0x81b0431040b1b031b652b05254b142b1b251b941b731) = box19941_14_gram15_run0 :=
  box19941_14_gram15_run0_eq

private def box19941_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram15_run0 0 0 3 11 (-148617386513094) false).map Grid.toRows)
private def box19941_14_gram15_left : Option (Grid 12) := box19941_14_gram15_leftRows.map Grid.ofRows
private theorem box19941_14_gram15_left_eq : splitChild? row19941Orientation.signs box19941_14_gram15_run0 0 0 3 11 (-148617386513094) false = box19941_14_gram15_left := by decide +kernel

private def box19941_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram15_run0 0 0 3 11 (-148617386513094) true).map Grid.toRows)
private def box19941_14_gram15_right : Option (Grid 12) := box19941_14_gram15_rightRows.map Grid.ofRows
private theorem box19941_14_gram15_right_eq : splitChild? row19941Orientation.signs box19941_14_gram15_run0 0 0 3 11 (-148617386513094) true = box19941_14_gram15_right := by decide +kernel

private def box19941_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram15_left.bind (run row19941Orientation.signs 32 0x809490626052653263b160b19041502184b02130321061b491842153924342b1b671803184b064b061b02130321093b881b34253215353b143b140b1b671b731b031))).map Grid.toRows)
private def box19941_14_gram16_run0 : Option (Grid 12) := box19941_14_gram16_run0Rows.map Grid.ofRows
private theorem box19941_14_gram16_run0_eq : (box19941_14_gram15_left.bind (run row19941Orientation.signs 32 0x809490626052653263b160b19041502184b02130321061b491842153924342b1b671803184b064b061b02130321093b881b34253215353b143b140b1b671b731b031)) = box19941_14_gram16_run0 := by decide +kernel

private def box19941_14_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram16_run0.bind (run row19941Orientation.signs 1 0x8094))).map Grid.toRows)
private def box19941_14_gram16_run32 : Option (Grid 12) := box19941_14_gram16_run32Rows.map Grid.ofRows
private theorem box19941_14_gram16_run32_eq : (box19941_14_gram16_run0.bind (run row19941Orientation.signs 1 0x8094)) = box19941_14_gram16_run32 := by decide +kernel

private theorem box19941_14_gram16_run : box19941_14_gram15_left.bind (run row19941Orientation.signs 33 0x809490626052653263b160b19041502184b02130321061b491842153924342b1b671803184b064b061b02130321093b881b34253215353b143b140b1b671b731b031) = box19941_14_gram16_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x809490626052653263b160b19041502184b02130321061b491842153924342b1b671803184b064b061b02130321093b881b34253215353b143b140b1b671b731b031 box19941_14_gram16_run0_eq (box19941_14_gram16_run32_eq)

def box19941_14_gram16 : Tree 12 := .close 33 0x809490626052653263b160b19041502184b02130321061b491842153924342b1b671803184b064b061b02130321093b881b34253215353b143b140b1b671b731b031
private theorem box19941_14_gram16_checked : box19941_14_gram16.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram16_run (by decide +kernel)

private def box19941_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram15_right.bind (run row19941Orientation.signs 19 0x81308094906260b1903184b061b492439143b671803164b061b093b881b34253b94343b1b031))).map Grid.toRows)
private def box19941_14_gram17_run0 : Option (Grid 12) := box19941_14_gram17_run0Rows.map Grid.ofRows
private theorem box19941_14_gram17_run0_eq : (box19941_14_gram15_right.bind (run row19941Orientation.signs 19 0x81308094906260b1903184b061b492439143b671803164b061b093b881b34253b94343b1b031)) = box19941_14_gram17_run0 := by decide +kernel

private theorem box19941_14_gram17_run : box19941_14_gram15_right.bind (run row19941Orientation.signs 19 0x81308094906260b1903184b061b492439143b671803164b061b093b881b34253b94343b1b031) = box19941_14_gram17_run0 :=
  box19941_14_gram17_run0_eq

def box19941_14_gram17 : Tree 12 := .close 19 0x81308094906260b1903184b061b492439143b671803164b061b093b881b34253b94343b1b031
private theorem box19941_14_gram17_checked : box19941_14_gram17.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram17_run (by decide +kernel)

def box19941_14_gram15 : Tree 12 := .split 11 0x81b0431040b1b031b652b05254b142b1b251b941b731 3 11 (-148617386513094) box19941_14_gram16 box19941_14_gram17
private theorem box19941_14_gram15_checked : box19941_14_gram15.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram15_run box19941_14_gram15_left_eq box19941_14_gram15_right_eq box19941_14_gram16_checked box19941_14_gram17_checked

private def box19941_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram14_right.bind (run row19941Orientation.signs 5 0xb07370b1b07354b1b731))).map Grid.toRows)
private def box19941_14_gram18_run0 : Option (Grid 12) := box19941_14_gram18_run0Rows.map Grid.ofRows
private theorem box19941_14_gram18_run0_eq : (box19941_14_gram14_right.bind (run row19941Orientation.signs 5 0xb07370b1b07354b1b731)) = box19941_14_gram18_run0 := by decide +kernel

private theorem box19941_14_gram18_run : box19941_14_gram14_right.bind (run row19941Orientation.signs 5 0xb07370b1b07354b1b731) = box19941_14_gram18_run0 :=
  box19941_14_gram18_run0_eq

private def box19941_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram18_run0 0 0 3 11 (-148617386513094) false).map Grid.toRows)
private def box19941_14_gram18_left : Option (Grid 12) := box19941_14_gram18_leftRows.map Grid.ofRows
private theorem box19941_14_gram18_left_eq : splitChild? row19941Orientation.signs box19941_14_gram18_run0 0 0 3 11 (-148617386513094) false = box19941_14_gram18_left := by decide +kernel

private def box19941_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram18_run0 0 0 3 11 (-148617386513094) true).map Grid.toRows)
private def box19941_14_gram18_right : Option (Grid 12) := box19941_14_gram18_rightRows.map Grid.ofRows
private theorem box19941_14_gram18_right_eq : splitChild? row19941Orientation.signs box19941_14_gram18_run0 0 0 3 11 (-148617386513094) true = box19941_14_gram18_right := by decide +kernel

private def box19941_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram18_left.bind (run row19941Orientation.signs 32 0xb98393414390b940913093b890b890629231b9402130321093b860b49084b9642153906264b192319031b680321093b861b460b48694b964b65261526052653264b163b1b2515021b680b9402130321061b4869421539062b65261526052653264b163b160b1b251923190315021b6802130321093b861b486942153b65261526052653264b163b1b671b2515021b9402130321061b42153b6526152653264b163b1b671b251903121306120321061b460b491842153b6526052b671b251502184b0213061204310321060b4718381732153605264b140b1b6715031502121306120321060b487b381b3b073215353b143b170b1b671b731b031))).map Grid.toRows)
private def box19941_14_gram19_run0 : Option (Grid 12) := box19941_14_gram19_run0Rows.map Grid.ofRows
private theorem box19941_14_gram19_run0_eq : (box19941_14_gram18_left.bind (run row19941Orientation.signs 32 0xb98393414390b940913093b890b890629231b9402130321093b860b49084b9642153906264b192319031b680321093b861b460b48694b964b65261526052653264b163b1b2515021b680b9402130321061b4869421539062b65261526052653264b163b160b1b251923190315021b6802130321093b861b486942153b65261526052653264b163b1b671b2515021b9402130321061b42153b6526152653264b163b1b671b251903121306120321061b460b491842153b6526052b671b251502184b0213061204310321060b4718381732153605264b140b1b6715031502121306120321060b487b381b3b073215353b143b170b1b671b731b031)) = box19941_14_gram19_run0 := by decide +kernel

private def box19941_14_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram19_run0.bind (run row19941Orientation.signs 32 0xb98393414390b940913093b890b890629231b9402130321093b860b49084b9642153906264b192319031b680321093b861b460b48694b964b65261526052653264b163b1b2515021b680b9402130321061b4869421539062b65261526052653264b163b160b1b251923190315021b6802130321093b861b486942153b65261526052653264b163b1b671b2515021b9402130321061b42153b6526152653264b163b1b671b251903121306120321061b460b491842153b6526052))).map Grid.toRows)
private def box19941_14_gram19_run32 : Option (Grid 12) := box19941_14_gram19_run32Rows.map Grid.ofRows
private theorem box19941_14_gram19_run32_eq : (box19941_14_gram19_run0.bind (run row19941Orientation.signs 32 0xb98393414390b940913093b890b890629231b9402130321093b860b49084b9642153906264b192319031b680321093b861b460b48694b964b65261526052653264b163b1b2515021b680b9402130321061b4869421539062b65261526052653264b163b160b1b251923190315021b6802130321093b861b486942153b65261526052653264b163b1b671b2515021b9402130321061b42153b6526152653264b163b1b671b251903121306120321061b460b491842153b6526052)) = box19941_14_gram19_run32 := by decide +kernel

private def box19941_14_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram19_run32.bind (run row19941Orientation.signs 32 0xb98393414390b940913093b890b890629231b9402130321093b860b49084b9642153906264b192319031b680321093b861b460b48694b964b65261526052653264b163b1b2515021b680b9402130321061b4869421539062b65261526052653264b163b160b1b251923190315021b6802130321093b861b48694))).map Grid.toRows)
private def box19941_14_gram19_run64 : Option (Grid 12) := box19941_14_gram19_run64Rows.map Grid.ofRows
private theorem box19941_14_gram19_run64_eq : (box19941_14_gram19_run32.bind (run row19941Orientation.signs 32 0xb98393414390b940913093b890b890629231b9402130321093b860b49084b9642153906264b192319031b680321093b861b460b48694b964b65261526052653264b163b1b2515021b680b9402130321061b4869421539062b65261526052653264b163b160b1b251923190315021b6802130321093b861b48694)) = box19941_14_gram19_run64 := by decide +kernel

private def box19941_14_gram19_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram19_run64.bind (run row19941Orientation.signs 29 0xb98393414390b940913093b890b890629231b9402130321093b860b49084b9642153906264b192319031b680321093b861b460b48694b964b652))).map Grid.toRows)
private def box19941_14_gram19_run96 : Option (Grid 12) := box19941_14_gram19_run96Rows.map Grid.ofRows
private theorem box19941_14_gram19_run96_eq : (box19941_14_gram19_run64.bind (run row19941Orientation.signs 29 0xb98393414390b940913093b890b890629231b9402130321093b860b49084b9642153906264b192319031b680321093b861b460b48694b964b652)) = box19941_14_gram19_run96 := by decide +kernel

private theorem box19941_14_gram19_run : box19941_14_gram18_left.bind (run row19941Orientation.signs 125 0xb98393414390b940913093b890b890629231b9402130321093b860b49084b9642153906264b192319031b680321093b861b460b48694b964b65261526052653264b163b1b2515021b680b9402130321061b4869421539062b65261526052653264b163b160b1b251923190315021b6802130321093b861b486942153b65261526052653264b163b1b671b2515021b9402130321061b42153b6526152653264b163b1b671b251903121306120321061b460b491842153b6526052b671b251502184b0213061204310321060b4718381732153605264b140b1b6715031502121306120321060b487b381b3b073215353b143b170b1b671b731b031) = box19941_14_gram19_run96 :=
  run_from_eq row19941Orientation.signs 32 93 0xb98393414390b940913093b890b890629231b9402130321093b860b49084b9642153906264b192319031b680321093b861b460b48694b964b65261526052653264b163b1b2515021b680b9402130321061b4869421539062b65261526052653264b163b160b1b251923190315021b6802130321093b861b486942153b65261526052653264b163b1b671b2515021b9402130321061b42153b6526152653264b163b1b671b251903121306120321061b460b491842153b6526052b671b251502184b0213061204310321060b4718381732153605264b140b1b6715031502121306120321060b487b381b3b073215353b143b170b1b671b731b031 box19941_14_gram19_run0_eq (run_from_eq row19941Orientation.signs 32 61 0xb98393414390b940913093b890b890629231b9402130321093b860b49084b9642153906264b192319031b680321093b861b460b48694b964b65261526052653264b163b1b2515021b680b9402130321061b4869421539062b65261526052653264b163b160b1b251923190315021b6802130321093b861b486942153b65261526052653264b163b1b671b2515021b9402130321061b42153b6526152653264b163b1b671b251903121306120321061b460b491842153b6526052 box19941_14_gram19_run32_eq (run_from_eq row19941Orientation.signs 32 29 0xb98393414390b940913093b890b890629231b9402130321093b860b49084b9642153906264b192319031b680321093b861b460b48694b964b65261526052653264b163b1b2515021b680b9402130321061b4869421539062b65261526052653264b163b160b1b251923190315021b6802130321093b861b48694 box19941_14_gram19_run64_eq (box19941_14_gram19_run96_eq)))

def box19941_14_gram19 : Tree 12 := .close 125 0xb98393414390b940913093b890b890629231b9402130321093b860b49084b9642153906264b192319031b680321093b861b460b48694b964b65261526052653264b163b1b2515021b680b9402130321061b4869421539062b65261526052653264b163b160b1b251923190315021b6802130321093b861b486942153b65261526052653264b163b1b671b2515021b9402130321061b42153b6526152653264b163b1b671b251903121306120321061b460b491842153b6526052b671b251502184b0213061204310321060b4718381732153605264b140b1b6715031502121306120321060b487b381b3b073215353b143b170b1b671b731b031
private theorem box19941_14_gram19_checked : box19941_14_gram19.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram19_run (by decide +kernel)

private def box19941_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram18_right.bind (run row19941Orientation.signs 29 0x10b550b4b0645062b6526052653264b160b16351b25161b0b68061b48694803164b081b36052653250b1b67184b081b061b0652050b440b1b031))).map Grid.toRows)
private def box19941_14_gram20_run0 : Option (Grid 12) := box19941_14_gram20_run0Rows.map Grid.ofRows
private theorem box19941_14_gram20_run0_eq : (box19941_14_gram18_right.bind (run row19941Orientation.signs 29 0x10b550b4b0645062b6526052653264b160b16351b25161b0b68061b48694803164b081b36052653250b1b67184b081b061b0652050b440b1b031)) = box19941_14_gram20_run0 := by decide +kernel

private theorem box19941_14_gram20_run : box19941_14_gram18_right.bind (run row19941Orientation.signs 29 0x10b550b4b0645062b6526052653264b160b16351b25161b0b68061b48694803164b081b36052653250b1b67184b081b061b0652050b440b1b031) = box19941_14_gram20_run0 :=
  box19941_14_gram20_run0_eq

def box19941_14_gram20 : Tree 12 := .close 29 0x10b550b4b0645062b6526052653264b160b16351b25161b0b68061b48694803164b081b36052653250b1b67184b081b061b0652050b440b1b031
private theorem box19941_14_gram20_checked : box19941_14_gram20.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram18_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram20_run (by decide +kernel)

def box19941_14_gram18 : Tree 12 := .split 5 0xb07370b1b07354b1b731 3 11 (-148617386513094) box19941_14_gram19 box19941_14_gram20
private theorem box19941_14_gram18_checked : box19941_14_gram18.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram14_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram18_run box19941_14_gram18_left_eq box19941_14_gram18_right_eq box19941_14_gram19_checked box19941_14_gram20_checked

def box19941_14_gram14 : Tree 12 := .split 0 0x0 1 11 (32734854658263) box19941_14_gram15 box19941_14_gram18
private theorem box19941_14_gram14_checked : box19941_14_gram14.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram13_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram14_run box19941_14_gram14_left_eq box19941_14_gram14_right_eq box19941_14_gram15_checked box19941_14_gram18_checked

private def box19941_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram13_right.bind (run row19941Orientation.signs 32 0x6375653263756532657161b08173b67161b075ba87b3b07370b1b7a1b7a474b1b7a474b1b7a474b1b7a474b1b7a474b1b7a474b1b7a474baa5b4a1b474b154b1))).map Grid.toRows)
private def box19941_14_gram21_run0 : Option (Grid 12) := box19941_14_gram21_run0Rows.map Grid.ofRows
private theorem box19941_14_gram21_run0_eq : (box19941_14_gram13_right.bind (run row19941Orientation.signs 32 0x6375653263756532657161b08173b67161b075ba87b3b07370b1b7a1b7a474b1b7a474b1b7a474b1b7a474b1b7a474b1b7a474b1b7a474baa5b4a1b474b154b1)) = box19941_14_gram21_run0 := by decide +kernel

private theorem box19941_14_gram21_run : box19941_14_gram13_right.bind (run row19941Orientation.signs 32 0x6375653263756532657161b08173b67161b075ba87b3b07370b1b7a1b7a474b1b7a474b1b7a474b1b7a474b1b7a474b1b7a474b1b7a474baa5b4a1b474b154b1) = box19941_14_gram21_run0 :=
  box19941_14_gram21_run0_eq

private def box19941_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram21_run0 0 0 1 11 (32734854658263) false).map Grid.toRows)
private def box19941_14_gram21_left : Option (Grid 12) := box19941_14_gram21_leftRows.map Grid.ofRows
private theorem box19941_14_gram21_left_eq : splitChild? row19941Orientation.signs box19941_14_gram21_run0 0 0 1 11 (32734854658263) false = box19941_14_gram21_left := by decide +kernel

private def box19941_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram21_run0 0 0 1 11 (32734854658263) true).map Grid.toRows)
private def box19941_14_gram21_right : Option (Grid 12) := box19941_14_gram21_rightRows.map Grid.ofRows
private theorem box19941_14_gram21_right_eq : splitChild? row19941Orientation.signs box19941_14_gram21_run0 0 0 1 11 (32734854658263) true = box19941_14_gram21_right := by decide +kernel

private def box19941_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram21_left.bind (run row19941Orientation.signs 32 0xb64164988496867561b486946152653285b164b1b67184b0649884968675637586948173b07361536152653264b170b1b67184b075ba637587b3b073615361526532b7a175ba71ba6375a1b4653285b140b1b731b031))).map Grid.toRows)
private def box19941_14_gram22_run0 : Option (Grid 12) := box19941_14_gram22_run0Rows.map Grid.ofRows
private theorem box19941_14_gram22_run0_eq : (box19941_14_gram21_left.bind (run row19941Orientation.signs 32 0xb64164988496867561b486946152653285b164b1b67184b0649884968675637586948173b07361536152653264b170b1b67184b075ba637587b3b073615361526532b7a175ba71ba6375a1b4653285b140b1b731b031)) = box19941_14_gram22_run0 := by decide +kernel

private def box19941_14_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram22_run0.bind (run row19941Orientation.signs 11 0xb64164988496867561b486946152653285b164b1b671))).map Grid.toRows)
private def box19941_14_gram22_run32 : Option (Grid 12) := box19941_14_gram22_run32Rows.map Grid.ofRows
private theorem box19941_14_gram22_run32_eq : (box19941_14_gram22_run0.bind (run row19941Orientation.signs 11 0xb64164988496867561b486946152653285b164b1b671)) = box19941_14_gram22_run32 := by decide +kernel

private theorem box19941_14_gram22_run : box19941_14_gram21_left.bind (run row19941Orientation.signs 43 0xb64164988496867561b486946152653285b164b1b67184b0649884968675637586948173b07361536152653264b170b1b67184b075ba637587b3b073615361526532b7a175ba71ba6375a1b4653285b140b1b731b031) = box19941_14_gram22_run32 :=
  run_from_eq row19941Orientation.signs 32 11 0xb64164988496867561b486946152653285b164b1b67184b0649884968675637586948173b07361536152653264b170b1b67184b075ba637587b3b073615361526532b7a175ba71ba6375a1b4653285b140b1b731b031 box19941_14_gram22_run0_eq (box19941_14_gram22_run32_eq)

def box19941_14_gram22 : Tree 12 := .close 43 0xb64164988496867561b486946152653285b164b1b67184b0649884968675637586948173b07361536152653264b170b1b67184b075ba637587b3b073615361526532b7a175ba71ba6375a1b4653285b140b1b731b031
private theorem box19941_14_gram22_checked : box19941_14_gram22.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram21_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram22_run (by decide +kernel)

private def box19941_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram21_right.bind (run row19941Orientation.signs 26 0x6498849686756475869487b3653285b174b1b7a184b064b075ba74ba71ba6375a1b481b36532a5b154b140b1b7a1b671b731b031))).map Grid.toRows)
private def box19941_14_gram23_run0 : Option (Grid 12) := box19941_14_gram23_run0Rows.map Grid.ofRows
private theorem box19941_14_gram23_run0_eq : (box19941_14_gram21_right.bind (run row19941Orientation.signs 26 0x6498849686756475869487b3653285b174b1b7a184b064b075ba74ba71ba6375a1b481b36532a5b154b140b1b7a1b671b731b031)) = box19941_14_gram23_run0 := by decide +kernel

private theorem box19941_14_gram23_run : box19941_14_gram21_right.bind (run row19941Orientation.signs 26 0x6498849686756475869487b3653285b174b1b7a184b064b075ba74ba71ba6375a1b481b36532a5b154b140b1b7a1b671b731b031) = box19941_14_gram23_run0 :=
  box19941_14_gram23_run0_eq

def box19941_14_gram23 : Tree 12 := .close 26 0x6498849686756475869487b3653285b174b1b7a184b064b075ba74ba71ba6375a1b481b36532a5b154b140b1b7a1b671b731b031
private theorem box19941_14_gram23_checked : box19941_14_gram23.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram21_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram23_run (by decide +kernel)

def box19941_14_gram21 : Tree 12 := .split 32 0x6375653263756532657161b08173b67161b075ba87b3b07370b1b7a1b7a474b1b7a474b1b7a474b1b7a474b1b7a474b1b7a474b1b7a474baa5b4a1b474b154b1 1 11 (32734854658263) box19941_14_gram22 box19941_14_gram23
private theorem box19941_14_gram21_checked : box19941_14_gram21.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram21_run box19941_14_gram21_left_eq box19941_14_gram21_right_eq box19941_14_gram22_checked box19941_14_gram23_checked

def box19941_14_gram13 : Tree 12 := .split 6 0x708393b887b3b671b731b031 4 11 (44323107843746) box19941_14_gram14 box19941_14_gram21
private theorem box19941_14_gram13_checked : box19941_14_gram13.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram12_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram13_run box19941_14_gram13_left_eq box19941_14_gram13_right_eq box19941_14_gram14_checked box19941_14_gram21_checked

private def box19941_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram12_right.bind (run row19941Orientation.signs 3 0x817387b3b031))).map Grid.toRows)
private def box19941_14_gram24_run0 : Option (Grid 12) := box19941_14_gram24_run0Rows.map Grid.ofRows
private theorem box19941_14_gram24_run0_eq : (box19941_14_gram12_right.bind (run row19941Orientation.signs 3 0x817387b3b031)) = box19941_14_gram24_run0 := by decide +kernel

private theorem box19941_14_gram24_run : box19941_14_gram12_right.bind (run row19941Orientation.signs 3 0x817387b3b031) = box19941_14_gram24_run0 :=
  box19941_14_gram24_run0_eq

private def box19941_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram24_run0 0 0 4 11 (44323107843746) false).map Grid.toRows)
private def box19941_14_gram24_left : Option (Grid 12) := box19941_14_gram24_leftRows.map Grid.ofRows
private theorem box19941_14_gram24_left_eq : splitChild? row19941Orientation.signs box19941_14_gram24_run0 0 0 4 11 (44323107843746) false = box19941_14_gram24_left := by decide +kernel

private def box19941_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram24_run0 0 0 4 11 (44323107843746) true).map Grid.toRows)
private def box19941_14_gram24_right : Option (Grid 12) := box19941_14_gram24_rightRows.map Grid.ofRows
private theorem box19941_14_gram24_right_eq : splitChild? row19941Orientation.signs box19941_14_gram24_run0 0 0 4 11 (44323107843746) true = box19941_14_gram24_right := by decide +kernel

private def box19941_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram24_left.bind (run row19941Orientation.signs 2 0x437174b1))).map Grid.toRows)
private def box19941_14_gram25_run0 : Option (Grid 12) := box19941_14_gram25_run0Rows.map Grid.ofRows
private theorem box19941_14_gram25_run0_eq : (box19941_14_gram24_left.bind (run row19941Orientation.signs 2 0x437174b1)) = box19941_14_gram25_run0 := by decide +kernel

private theorem box19941_14_gram25_run : box19941_14_gram24_left.bind (run row19941Orientation.signs 2 0x437174b1) = box19941_14_gram25_run0 :=
  box19941_14_gram25_run0_eq

private def box19941_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram25_run0 0 0 1 11 (32734854658263) false).map Grid.toRows)
private def box19941_14_gram25_left : Option (Grid 12) := box19941_14_gram25_leftRows.map Grid.ofRows
private theorem box19941_14_gram25_left_eq : splitChild? row19941Orientation.signs box19941_14_gram25_run0 0 0 1 11 (32734854658263) false = box19941_14_gram25_left := by decide +kernel

private def box19941_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram25_run0 0 0 1 11 (32734854658263) true).map Grid.toRows)
private def box19941_14_gram25_right : Option (Grid 12) := box19941_14_gram25_rightRows.map Grid.ofRows
private theorem box19941_14_gram25_right_eq : splitChild? row19941Orientation.signs box19941_14_gram25_run0 0 0 1 11 (32734854658263) true = box19941_14_gram25_right := by decide +kernel

private def box19941_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram25_left.bind (run row19941Orientation.signs 5 0xb052b21054b1b03181b0))).map Grid.toRows)
private def box19941_14_gram26_run0 : Option (Grid 12) := box19941_14_gram26_run0Rows.map Grid.ofRows
private theorem box19941_14_gram26_run0_eq : (box19941_14_gram25_left.bind (run row19941Orientation.signs 5 0xb052b21054b1b03181b0)) = box19941_14_gram26_run0 := by decide +kernel

private theorem box19941_14_gram26_run : box19941_14_gram25_left.bind (run row19941Orientation.signs 5 0xb052b21054b1b03181b0) = box19941_14_gram26_run0 :=
  box19941_14_gram26_run0_eq

private def box19941_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram26_run0 0 0 3 11 (-125440880142128) false).map Grid.toRows)
private def box19941_14_gram26_left : Option (Grid 12) := box19941_14_gram26_leftRows.map Grid.ofRows
private theorem box19941_14_gram26_left_eq : splitChild? row19941Orientation.signs box19941_14_gram26_run0 0 0 3 11 (-125440880142128) false = box19941_14_gram26_left := by decide +kernel

private def box19941_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram26_run0 0 0 3 11 (-125440880142128) true).map Grid.toRows)
private def box19941_14_gram26_right : Option (Grid 12) := box19941_14_gram26_rightRows.map Grid.ofRows
private theorem box19941_14_gram26_right_eq : splitChild? row19941Orientation.signs box19941_14_gram26_run0 0 0 3 11 (-125440880142128) true = box19941_14_gram26_right := by decide +kernel

private def box19941_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram26_left.bind (run row19941Orientation.signs 24 0x906260526094925390439062903164b093b8b943954392439143956293b84253b94393b850b443b140b1b671b731b031))).map Grid.toRows)
private def box19941_14_gram27_run0 : Option (Grid 12) := box19941_14_gram27_run0Rows.map Grid.ofRows
private theorem box19941_14_gram27_run0_eq : (box19941_14_gram26_left.bind (run row19941Orientation.signs 24 0x906260526094925390439062903164b093b8b943954392439143956293b84253b94393b850b443b140b1b671b731b031)) = box19941_14_gram27_run0 := by decide +kernel

private theorem box19941_14_gram27_run : box19941_14_gram26_left.bind (run row19941Orientation.signs 24 0x906260526094925390439062903164b093b8b943954392439143956293b84253b94393b850b443b140b1b671b731b031) = box19941_14_gram27_run0 :=
  box19941_14_gram27_run0_eq

def box19941_14_gram27 : Tree 12 := .close 24 0x906260526094925390439062903164b093b8b943954392439143956293b84253b94393b850b443b140b1b671b731b031
private theorem box19941_14_gram27_checked : box19941_14_gram27.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram27_run (by decide +kernel)

private def box19941_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram26_right.bind (run row19941Orientation.signs 32 0x80949083906260526532603240b1502121b06320321093b82153b9439243b0526052653242b153418031502121b06520b21093b884b381b34253b943605243b150b1b031))).map Grid.toRows)
private def box19941_14_gram28_run0 : Option (Grid 12) := box19941_14_gram28_run0Rows.map Grid.ofRows
private theorem box19941_14_gram28_run0_eq : (box19941_14_gram26_right.bind (run row19941Orientation.signs 32 0x80949083906260526532603240b1502121b06320321093b82153b9439243b0526052653242b153418031502121b06520b21093b884b381b34253b943605243b150b1b031)) = box19941_14_gram28_run0 := by decide +kernel

private def box19941_14_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram28_run0.bind (run row19941Orientation.signs 2 0x80949083))).map Grid.toRows)
private def box19941_14_gram28_run32 : Option (Grid 12) := box19941_14_gram28_run32Rows.map Grid.ofRows
private theorem box19941_14_gram28_run32_eq : (box19941_14_gram28_run0.bind (run row19941Orientation.signs 2 0x80949083)) = box19941_14_gram28_run32 := by decide +kernel

private theorem box19941_14_gram28_run : box19941_14_gram26_right.bind (run row19941Orientation.signs 34 0x80949083906260526532603240b1502121b06320321093b82153b9439243b0526052653242b153418031502121b06520b21093b884b381b34253b943605243b150b1b031) = box19941_14_gram28_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x80949083906260526532603240b1502121b06320321093b82153b9439243b0526052653242b153418031502121b06520b21093b884b381b34253b943605243b150b1b031 box19941_14_gram28_run0_eq (box19941_14_gram28_run32_eq)

def box19941_14_gram28 : Tree 12 := .close 34 0x80949083906260526532603240b1502121b06320321093b82153b9439243b0526052653242b153418031502121b06520b21093b884b381b34253b943605243b150b1b031
private theorem box19941_14_gram28_checked : box19941_14_gram28.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram26_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram28_run (by decide +kernel)

def box19941_14_gram26 : Tree 12 := .split 5 0xb052b21054b1b03181b0 3 11 (-125440880142128) box19941_14_gram27 box19941_14_gram28
private theorem box19941_14_gram26_checked : box19941_14_gram26.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram25_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram26_run box19941_14_gram26_left_eq box19941_14_gram26_right_eq box19941_14_gram27_checked box19941_14_gram28_checked

private def box19941_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram25_right.bind (run row19941Orientation.signs 32 0x86b0b680b64060b8869464536052653263b1b67161b0b64032102153b6526052653250b1b6714351534184b061b06520b21050b454b143b140b1b671b051b731b031))).map Grid.toRows)
private def box19941_14_gram29_run0 : Option (Grid 12) := box19941_14_gram29_run0Rows.map Grid.ofRows
private theorem box19941_14_gram29_run0_eq : (box19941_14_gram25_right.bind (run row19941Orientation.signs 32 0x86b0b680b64060b8869464536052653263b1b67161b0b64032102153b6526052653250b1b6714351534184b061b06520b21050b454b143b140b1b671b051b731b031)) = box19941_14_gram29_run0 := by decide +kernel

private def box19941_14_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram29_run0.bind (run row19941Orientation.signs 1 0x86b0))).map Grid.toRows)
private def box19941_14_gram29_run32 : Option (Grid 12) := box19941_14_gram29_run32Rows.map Grid.ofRows
private theorem box19941_14_gram29_run32_eq : (box19941_14_gram29_run0.bind (run row19941Orientation.signs 1 0x86b0)) = box19941_14_gram29_run32 := by decide +kernel

private theorem box19941_14_gram29_run : box19941_14_gram25_right.bind (run row19941Orientation.signs 33 0x86b0b680b64060b8869464536052653263b1b67161b0b64032102153b6526052653250b1b6714351534184b061b06520b21050b454b143b140b1b671b051b731b031) = box19941_14_gram29_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x86b0b680b64060b8869464536052653263b1b67161b0b64032102153b6526052653250b1b6714351534184b061b06520b21050b454b143b140b1b671b051b731b031 box19941_14_gram29_run0_eq (box19941_14_gram29_run32_eq)

def box19941_14_gram29 : Tree 12 := .close 33 0x86b0b680b64060b8869464536052653263b1b67161b0b64032102153b6526052653250b1b6714351534184b061b06520b21050b454b143b140b1b671b051b731b031
private theorem box19941_14_gram29_checked : box19941_14_gram29.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram29_run (by decide +kernel)

def box19941_14_gram25 : Tree 12 := .split 2 0x437174b1 1 11 (32734854658263) box19941_14_gram26 box19941_14_gram29
private theorem box19941_14_gram25_checked : box19941_14_gram25.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram24_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram25_run box19941_14_gram25_left_eq box19941_14_gram25_right_eq box19941_14_gram26_checked box19941_14_gram29_checked

private def box19941_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram24_right.bind (run row19941Orientation.signs 2 0x437174b1))).map Grid.toRows)
private def box19941_14_gram30_run0 : Option (Grid 12) := box19941_14_gram30_run0Rows.map Grid.ofRows
private theorem box19941_14_gram30_run0_eq : (box19941_14_gram24_right.bind (run row19941Orientation.signs 2 0x437174b1)) = box19941_14_gram30_run0 := by decide +kernel

private theorem box19941_14_gram30_run : box19941_14_gram24_right.bind (run row19941Orientation.signs 2 0x437174b1) = box19941_14_gram30_run0 :=
  box19941_14_gram30_run0_eq

private def box19941_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram30_run0 0 0 1 11 (32734854658263) false).map Grid.toRows)
private def box19941_14_gram30_left : Option (Grid 12) := box19941_14_gram30_leftRows.map Grid.ofRows
private theorem box19941_14_gram30_left_eq : splitChild? row19941Orientation.signs box19941_14_gram30_run0 0 0 1 11 (32734854658263) false = box19941_14_gram30_left := by decide +kernel

private def box19941_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram30_run0 0 0 1 11 (32734854658263) true).map Grid.toRows)
private def box19941_14_gram30_right : Option (Grid 12) := box19941_14_gram30_rightRows.map Grid.ofRows
private theorem box19941_14_gram30_right_eq : splitChild? row19941Orientation.signs box19941_14_gram30_run0 0 0 1 11 (32734854658263) true = box19941_14_gram30_right := by decide +kernel

private def box19941_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram30_left.bind (run row19941Orientation.signs 8 0xb052b210a1b4b052a5b1b251b03181b0))).map Grid.toRows)
private def box19941_14_gram31_run0 : Option (Grid 12) := box19941_14_gram31_run0Rows.map Grid.ofRows
private theorem box19941_14_gram31_run0_eq : (box19941_14_gram30_left.bind (run row19941Orientation.signs 8 0xb052b210a1b4b052a5b1b251b03181b0)) = box19941_14_gram31_run0 := by decide +kernel

private theorem box19941_14_gram31_run : box19941_14_gram30_left.bind (run row19941Orientation.signs 8 0xb052b210a1b4b052a5b1b251b03181b0) = box19941_14_gram31_run0 :=
  box19941_14_gram31_run0_eq

private def box19941_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram31_run0 0 0 3 11 (-125440880142128) false).map Grid.toRows)
private def box19941_14_gram31_left : Option (Grid 12) := box19941_14_gram31_leftRows.map Grid.ofRows
private theorem box19941_14_gram31_left_eq : splitChild? row19941Orientation.signs box19941_14_gram31_run0 0 0 3 11 (-125440880142128) false = box19941_14_gram31_left := by decide +kernel

private def box19941_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram31_run0 0 0 3 11 (-125440880142128) true).map Grid.toRows)
private def box19941_14_gram31_right : Option (Grid 12) := box19941_14_gram31_rightRows.map Grid.ofRows
private theorem box19941_14_gram31_right_eq : splitChild? row19941Orientation.signs box19941_14_gram31_run0 0 0 3 11 (-125440880142128) true = box19941_14_gram31_right := by decide +kernel

private def box19941_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram31_left.bind (run row19941Orientation.signs 32 0x63756153615265326375653263756532637565326375653275ba637587b36532b7a1637571b36532637575ba653263b1b7a161b0b7a4b65285b174b142b1b671657161b0b21074ba93b881b3b7a3a3b1b671b731b031))).map Grid.toRows)
private def box19941_14_gram32_run0 : Option (Grid 12) := box19941_14_gram32_run0Rows.map Grid.ofRows
private theorem box19941_14_gram32_run0_eq : (box19941_14_gram31_left.bind (run row19941Orientation.signs 32 0x63756153615265326375653263756532637565326375653275ba637587b36532b7a1637571b36532637575ba653263b1b7a161b0b7a4b65285b174b142b1b671657161b0b21074ba93b881b3b7a3a3b1b671b731b031)) = box19941_14_gram32_run0 := by decide +kernel

private def box19941_14_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram32_run0.bind (run row19941Orientation.signs 11 0x63756153615265326375653263756532637565326375))).map Grid.toRows)
private def box19941_14_gram32_run32 : Option (Grid 12) := box19941_14_gram32_run32Rows.map Grid.ofRows
private theorem box19941_14_gram32_run32_eq : (box19941_14_gram32_run0.bind (run row19941Orientation.signs 11 0x63756153615265326375653263756532637565326375)) = box19941_14_gram32_run32 := by decide +kernel

private theorem box19941_14_gram32_run : box19941_14_gram31_left.bind (run row19941Orientation.signs 43 0x63756153615265326375653263756532637565326375653275ba637587b36532b7a1637571b36532637575ba653263b1b7a161b0b7a4b65285b174b142b1b671657161b0b21074ba93b881b3b7a3a3b1b671b731b031) = box19941_14_gram32_run32 :=
  run_from_eq row19941Orientation.signs 32 11 0x63756153615265326375653263756532637565326375653275ba637587b36532b7a1637571b36532637575ba653263b1b7a161b0b7a4b65285b174b142b1b671657161b0b21074ba93b881b3b7a3a3b1b671b731b031 box19941_14_gram32_run0_eq (box19941_14_gram32_run32_eq)

private def box19941_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram32_run32 0 0 4 11 (55911361029229) false).map Grid.toRows)
private def box19941_14_gram32_left : Option (Grid 12) := box19941_14_gram32_leftRows.map Grid.ofRows
private theorem box19941_14_gram32_left_eq : splitChild? row19941Orientation.signs box19941_14_gram32_run32 0 0 4 11 (55911361029229) false = box19941_14_gram32_left := by decide +kernel

private def box19941_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram32_run32 0 0 4 11 (55911361029229) true).map Grid.toRows)
private def box19941_14_gram32_right : Option (Grid 12) := box19941_14_gram32_rightRows.map Grid.ofRows
private theorem box19941_14_gram32_right_eq : splitChild? row19941Orientation.signs box19941_14_gram32_run32 0 0 4 11 (55911361029229) true = box19941_14_gram32_right := by decide +kernel

private def box19941_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram32_left.bind (run row19941Orientation.signs 32 0x4098907697859765976487b39543604395626052653274b164b163b170b1b7a19031b640324093b864988675a1b491b450b48694918484b342536153b9436152653264b154b143b142b140b1b671))).map Grid.toRows)
private def box19941_14_gram33_run0 : Option (Grid 12) := box19941_14_gram33_run0Rows.map Grid.ofRows
private theorem box19941_14_gram33_run0_eq : (box19941_14_gram32_left.bind (run row19941Orientation.signs 32 0x4098907697859765976487b39543604395626052653274b164b163b170b1b7a19031b640324093b864988675a1b491b450b48694918484b342536153b9436152653264b154b143b142b140b1b671)) = box19941_14_gram33_run0 := by decide +kernel

private def box19941_14_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram33_run0.bind (run row19941Orientation.signs 7 0x4098907697859765976487b39543))).map Grid.toRows)
private def box19941_14_gram33_run32 : Option (Grid 12) := box19941_14_gram33_run32Rows.map Grid.ofRows
private theorem box19941_14_gram33_run32_eq : (box19941_14_gram33_run0.bind (run row19941Orientation.signs 7 0x4098907697859765976487b39543)) = box19941_14_gram33_run32 := by decide +kernel

private theorem box19941_14_gram33_run : box19941_14_gram32_left.bind (run row19941Orientation.signs 39 0x4098907697859765976487b39543604395626052653274b164b163b170b1b7a19031b640324093b864988675a1b491b450b48694918484b342536153b9436152653264b154b143b142b140b1b671) = box19941_14_gram33_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x4098907697859765976487b39543604395626052653274b164b163b170b1b7a19031b640324093b864988675a1b491b450b48694918484b342536153b9436152653264b154b143b142b140b1b671 box19941_14_gram33_run0_eq (box19941_14_gram33_run32_eq)

def box19941_14_gram33 : Tree 12 := .close 39 0x4098907697859765976487b39543604395626052653274b164b163b170b1b7a19031b640324093b864988675a1b491b450b48694918484b342536153b9436152653264b154b143b142b140b1b671
private theorem box19941_14_gram33_checked : box19941_14_gram33.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram32_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram33_run (by decide +kernel)

private def box19941_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram32_right.bind (run row19941Orientation.signs 32 0x43606340649884968675869487b360436052653264b1b7a1b6718541324075ba71ba649886756375a1b450b4b7a4869484b342536152653274b164b154b143b140b1b671))).map Grid.toRows)
private def box19941_14_gram34_run0 : Option (Grid 12) := box19941_14_gram34_run0Rows.map Grid.ofRows
private theorem box19941_14_gram34_run0_eq : (box19941_14_gram32_right.bind (run row19941Orientation.signs 32 0x43606340649884968675869487b360436052653264b1b7a1b6718541324075ba71ba649886756375a1b450b4b7a4869484b342536152653274b164b154b143b140b1b671)) = box19941_14_gram34_run0 := by decide +kernel

private def box19941_14_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram34_run0.bind (run row19941Orientation.signs 2 0x43606340))).map Grid.toRows)
private def box19941_14_gram34_run32 : Option (Grid 12) := box19941_14_gram34_run32Rows.map Grid.ofRows
private theorem box19941_14_gram34_run32_eq : (box19941_14_gram34_run0.bind (run row19941Orientation.signs 2 0x43606340)) = box19941_14_gram34_run32 := by decide +kernel

private theorem box19941_14_gram34_run : box19941_14_gram32_right.bind (run row19941Orientation.signs 34 0x43606340649884968675869487b360436052653264b1b7a1b6718541324075ba71ba649886756375a1b450b4b7a4869484b342536152653274b164b154b143b140b1b671) = box19941_14_gram34_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x43606340649884968675869487b360436052653264b1b7a1b6718541324075ba71ba649886756375a1b450b4b7a4869484b342536152653274b164b154b143b140b1b671 box19941_14_gram34_run0_eq (box19941_14_gram34_run32_eq)

def box19941_14_gram34 : Tree 12 := .close 34 0x43606340649884968675869487b360436052653264b1b7a1b6718541324075ba71ba649886756375a1b450b4b7a4869484b342536152653274b164b154b143b140b1b671
private theorem box19941_14_gram34_checked : box19941_14_gram34.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram32_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram34_run (by decide +kernel)

def box19941_14_gram32 : Tree 12 := .split 43 0x63756153615265326375653263756532637565326375653275ba637587b36532b7a1637571b36532637575ba653263b1b7a161b0b7a4b65285b174b142b1b671657161b0b21074ba93b881b3b7a3a3b1b671b731b031 4 11 (55911361029229) box19941_14_gram33 box19941_14_gram34
private theorem box19941_14_gram32_checked : box19941_14_gram32.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram31_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram32_run box19941_14_gram32_left_eq box19941_14_gram32_right_eq box19941_14_gram33_checked box19941_14_gram34_checked

private def box19941_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram31_right.bind (run row19941Orientation.signs 22 0x52b3b253536232102153536221b0321021535362b052653221b063203210b253b05221b06520b21050b1b031))).map Grid.toRows)
private def box19941_14_gram35_run0 : Option (Grid 12) := box19941_14_gram35_run0Rows.map Grid.ofRows
private theorem box19941_14_gram35_run0_eq : (box19941_14_gram31_right.bind (run row19941Orientation.signs 22 0x52b3b253536232102153536221b0321021535362b052653221b063203210b253b05221b06520b21050b1b031)) = box19941_14_gram35_run0 := by decide +kernel

private theorem box19941_14_gram35_run : box19941_14_gram31_right.bind (run row19941Orientation.signs 22 0x52b3b253536232102153536221b0321021535362b052653221b063203210b253b05221b06520b21050b1b031) = box19941_14_gram35_run0 :=
  box19941_14_gram35_run0_eq

def box19941_14_gram35 : Tree 12 := .close 22 0x52b3b253536232102153536221b0321021535362b052653221b063203210b253b05221b06520b21050b1b031
private theorem box19941_14_gram35_checked : box19941_14_gram35.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram31_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram35_run (by decide +kernel)

def box19941_14_gram31 : Tree 12 := .split 8 0xb052b210a1b4b052a5b1b251b03181b0 3 11 (-125440880142128) box19941_14_gram32 box19941_14_gram35
private theorem box19941_14_gram31_checked : box19941_14_gram31.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram30_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram31_run box19941_14_gram31_left_eq box19941_14_gram31_right_eq box19941_14_gram32_checked box19941_14_gram35_checked

private def box19941_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram30_right.bind (run row19941Orientation.signs 32 0x6498849686946453653263b186b061b0b6406052653263b1b67161b0b6405310b6526052653243b150b184b064b043b06520b21050b454b140b1b671b051b731b031))).map Grid.toRows)
private def box19941_14_gram36_run0 : Option (Grid 12) := box19941_14_gram36_run0Rows.map Grid.ofRows
private theorem box19941_14_gram36_run0_eq : (box19941_14_gram30_right.bind (run row19941Orientation.signs 32 0x6498849686946453653263b186b061b0b6406052653263b1b67161b0b6405310b6526052653243b150b184b064b043b06520b21050b454b140b1b671b051b731b031)) = box19941_14_gram36_run0 := by decide +kernel

private def box19941_14_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram36_run0.bind (run row19941Orientation.signs 1 0x6498))).map Grid.toRows)
private def box19941_14_gram36_run32 : Option (Grid 12) := box19941_14_gram36_run32Rows.map Grid.ofRows
private theorem box19941_14_gram36_run32_eq : (box19941_14_gram36_run0.bind (run row19941Orientation.signs 1 0x6498)) = box19941_14_gram36_run32 := by decide +kernel

private theorem box19941_14_gram36_run : box19941_14_gram30_right.bind (run row19941Orientation.signs 33 0x6498849686946453653263b186b061b0b6406052653263b1b67161b0b6405310b6526052653243b150b184b064b043b06520b21050b454b140b1b671b051b731b031) = box19941_14_gram36_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x6498849686946453653263b186b061b0b6406052653263b1b67161b0b6405310b6526052653243b150b184b064b043b06520b21050b454b140b1b671b051b731b031 box19941_14_gram36_run0_eq (box19941_14_gram36_run32_eq)

def box19941_14_gram36 : Tree 12 := .close 33 0x6498849686946453653263b186b061b0b6406052653263b1b67161b0b6405310b6526052653243b150b184b064b043b06520b21050b454b140b1b671b051b731b031
private theorem box19941_14_gram36_checked : box19941_14_gram36.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram30_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram36_run (by decide +kernel)

def box19941_14_gram30 : Tree 12 := .split 2 0x437174b1 1 11 (32734854658263) box19941_14_gram31 box19941_14_gram36
private theorem box19941_14_gram30_checked : box19941_14_gram30.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram30_run box19941_14_gram30_left_eq box19941_14_gram30_right_eq box19941_14_gram31_checked box19941_14_gram36_checked

def box19941_14_gram24 : Tree 12 := .split 3 0x817387b3b031 4 11 (44323107843746) box19941_14_gram25 box19941_14_gram30
private theorem box19941_14_gram24_checked : box19941_14_gram24.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram24_run box19941_14_gram24_left_eq box19941_14_gram24_right_eq box19941_14_gram25_checked box19941_14_gram30_checked

def box19941_14_gram12 : Tree 12 := .split 3 0xb652b052b251 3 11 (-137029133327611) box19941_14_gram13 box19941_14_gram24
theorem box19941_14_gram12_checked : box19941_14_gram12.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram11_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram12_run box19941_14_gram12_left_eq box19941_14_gram12_right_eq box19941_14_gram13_checked box19941_14_gram24_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
