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
private theorem box19941_10_gram76_run : box19941_10_gram18_right.bind (run row19941Orientation.signs 0 0x0) = box19941_10_gram18_right :=
  run_from_zero row19941Orientation.signs 0 box19941_10_gram18_right

private def box19941_10_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram18_right 0 0 1 11 (42338082536305) false).map Grid.toRows)
private def box19941_10_gram76_left : Option (Grid 12) := box19941_10_gram76_leftRows.map Grid.ofRows
private theorem box19941_10_gram76_left_eq : splitChild? row19941Orientation.signs box19941_10_gram18_right 0 0 1 11 (42338082536305) false = box19941_10_gram76_left := by decide +kernel

private def box19941_10_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram18_right 0 0 1 11 (42338082536305) true).map Grid.toRows)
private def box19941_10_gram76_right : Option (Grid 12) := box19941_10_gram76_rightRows.map Grid.ofRows
private theorem box19941_10_gram76_right_eq : splitChild? row19941Orientation.signs box19941_10_gram18_right 0 0 1 11 (42338082536305) true = box19941_10_gram76_right := by decide +kernel

private def box19941_10_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram76_left.bind (run row19941Orientation.signs 3 0xa1b4b251b731))).map Grid.toRows)
private def box19941_10_gram77_run0 : Option (Grid 12) := box19941_10_gram77_run0Rows.map Grid.ofRows
private theorem box19941_10_gram77_run0_eq : (box19941_10_gram76_left.bind (run row19941Orientation.signs 3 0xa1b4b251b731)) = box19941_10_gram77_run0 := by decide +kernel

private theorem box19941_10_gram77_run : box19941_10_gram76_left.bind (run row19941Orientation.signs 3 0xa1b4b251b731) = box19941_10_gram77_run0 :=
  box19941_10_gram77_run0_eq

private def box19941_10_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram77_run0 0 0 3 11 (-135756195730785) false).map Grid.toRows)
private def box19941_10_gram77_left : Option (Grid 12) := box19941_10_gram77_leftRows.map Grid.ofRows
private theorem box19941_10_gram77_left_eq : splitChild? row19941Orientation.signs box19941_10_gram77_run0 0 0 3 11 (-135756195730785) false = box19941_10_gram77_left := by decide +kernel

private def box19941_10_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram77_run0 0 0 3 11 (-135756195730785) true).map Grid.toRows)
private def box19941_10_gram77_right : Option (Grid 12) := box19941_10_gram77_rightRows.map Grid.ofRows
private theorem box19941_10_gram77_right_eq : splitChild? row19941Orientation.signs box19941_10_gram77_run0 0 0 3 11 (-135756195730785) true = box19941_10_gram77_right := by decide +kernel

private def box19941_10_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram77_left.bind (run row19941Orientation.signs 6 0xa7b1b7a1b74174ba74b1b731))).map Grid.toRows)
private def box19941_10_gram78_run0 : Option (Grid 12) := box19941_10_gram78_run0Rows.map Grid.ofRows
private theorem box19941_10_gram78_run0_eq : (box19941_10_gram77_left.bind (run row19941Orientation.signs 6 0xa7b1b7a1b74174ba74b1b731)) = box19941_10_gram78_run0 := by decide +kernel

private theorem box19941_10_gram78_run : box19941_10_gram77_left.bind (run row19941Orientation.signs 6 0xa7b1b7a1b74174ba74b1b731) = box19941_10_gram78_run0 :=
  box19941_10_gram78_run0_eq

def box19941_10_gram78 : Tree 12 := .close 6 0xa7b1b7a1b74174ba74b1b731
private theorem box19941_10_gram78_checked : box19941_10_gram78.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram77_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram78_run (by decide +kernel)

private theorem box19941_10_gram79_run : box19941_10_gram77_right.bind (run row19941Orientation.signs 0 0x0) = box19941_10_gram77_right :=
  run_from_zero row19941Orientation.signs 0 box19941_10_gram77_right

private def box19941_10_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram77_right 0 0 4 11 (89047139133544) false).map Grid.toRows)
private def box19941_10_gram79_left : Option (Grid 12) := box19941_10_gram79_leftRows.map Grid.ofRows
private theorem box19941_10_gram79_left_eq : splitChild? row19941Orientation.signs box19941_10_gram77_right 0 0 4 11 (89047139133544) false = box19941_10_gram79_left := by decide +kernel

private def box19941_10_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram77_right 0 0 4 11 (89047139133544) true).map Grid.toRows)
private def box19941_10_gram79_right : Option (Grid 12) := box19941_10_gram79_rightRows.map Grid.ofRows
private theorem box19941_10_gram79_right_eq : splitChild? row19941Orientation.signs box19941_10_gram77_right 0 0 4 11 (89047139133544) true = box19941_10_gram79_right := by decide +kernel

private def box19941_10_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram79_left.bind (run row19941Orientation.signs 13 0x85b7b0526532b7a1657175ba43b787b371b3a5b174b1b7a1a1b4))).map Grid.toRows)
private def box19941_10_gram80_run0 : Option (Grid 12) := box19941_10_gram80_run0Rows.map Grid.ofRows
private theorem box19941_10_gram80_run0_eq : (box19941_10_gram79_left.bind (run row19941Orientation.signs 13 0x85b7b0526532b7a1657175ba43b787b371b3a5b174b1b7a1a1b4)) = box19941_10_gram80_run0 := by decide +kernel

private theorem box19941_10_gram80_run : box19941_10_gram79_left.bind (run row19941Orientation.signs 13 0x85b7b0526532b7a1657175ba43b787b371b3a5b174b1b7a1a1b4) = box19941_10_gram80_run0 :=
  box19941_10_gram80_run0_eq

private def box19941_10_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram80_run0 0 0 3 11 (-124078931581475) false).map Grid.toRows)
private def box19941_10_gram80_left : Option (Grid 12) := box19941_10_gram80_leftRows.map Grid.ofRows
private theorem box19941_10_gram80_left_eq : splitChild? row19941Orientation.signs box19941_10_gram80_run0 0 0 3 11 (-124078931581475) false = box19941_10_gram80_left := by decide +kernel

private def box19941_10_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram80_run0 0 0 3 11 (-124078931581475) true).map Grid.toRows)
private def box19941_10_gram80_right : Option (Grid 12) := box19941_10_gram80_rightRows.map Grid.ofRows
private theorem box19941_10_gram80_right_eq : splitChild? row19941Orientation.signs box19941_10_gram80_run0 0 0 3 11 (-124078931581475) true = box19941_10_gram80_right := by decide +kernel

private def box19941_10_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram80_left.bind (run row19941Orientation.signs 32 0x643242b121b043606340b24032406498849642768675869487b384b3b1736043b05260526532643274b143b172b142b140b1b7a15071b73121b0b21075ba74ba649885b7427686756375a1b4869487b384b371b3b173b0736453b0526532a5b174b154b143b172b1b7a1b7317031b21075ba74ba649885b784b754b7a1b786756375a1b487b384b371b3b173b073b0526532a5b174b143b1b7a1b7316375a1b471b3b1736532b7a17031b21075ba74ba85b7a1b7a5876375a1b487b371b3b173b7a175baa8b7a1b7a1b471b3b173b07370b1b731b031))).map Grid.toRows)
private def box19941_10_gram81_run0 : Option (Grid 12) := box19941_10_gram81_run0Rows.map Grid.ofRows
private theorem box19941_10_gram81_run0_eq : (box19941_10_gram80_left.bind (run row19941Orientation.signs 32 0x643242b121b043606340b24032406498849642768675869487b384b3b1736043b05260526532643274b143b172b142b140b1b7a15071b73121b0b21075ba74ba649885b7427686756375a1b4869487b384b371b3b173b0736453b0526532a5b174b154b143b172b1b7a1b7317031b21075ba74ba649885b784b754b7a1b786756375a1b487b384b371b3b173b073b0526532a5b174b143b1b7a1b7316375a1b471b3b1736532b7a17031b21075ba74ba85b7a1b7a5876375a1b487b371b3b173b7a175baa8b7a1b7a1b471b3b173b07370b1b731b031)) = box19941_10_gram81_run0 := by decide +kernel

private def box19941_10_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram81_run0.bind (run row19941Orientation.signs 32 0x643242b121b043606340b24032406498849642768675869487b384b3b1736043b05260526532643274b143b172b142b140b1b7a15071b73121b0b21075ba74ba649885b7427686756375a1b4869487b384b371b3b173b0736453b0526532a5b174b154b143b172b1b7a1b7317031b21075ba74ba649885b784b754b7a1b786756375a1b487b384b371b3b173b073b0526532a5b174b1))).map Grid.toRows)
private def box19941_10_gram81_run32 : Option (Grid 12) := box19941_10_gram81_run32Rows.map Grid.ofRows
private theorem box19941_10_gram81_run32_eq : (box19941_10_gram81_run0.bind (run row19941Orientation.signs 32 0x643242b121b043606340b24032406498849642768675869487b384b3b1736043b05260526532643274b143b172b142b140b1b7a15071b73121b0b21075ba74ba649885b7427686756375a1b4869487b384b371b3b173b0736453b0526532a5b174b154b143b172b1b7a1b7317031b21075ba74ba649885b784b754b7a1b786756375a1b487b384b371b3b173b073b0526532a5b174b1)) = box19941_10_gram81_run32 := by decide +kernel

private def box19941_10_gram81_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram81_run32.bind (run row19941Orientation.signs 32 0x643242b121b043606340b24032406498849642768675869487b384b3b1736043b05260526532643274b143b172b142b140b1b7a15071b73121b0b21075ba74ba649885b7427686756375a1b4869487b384b371b3b173))).map Grid.toRows)
private def box19941_10_gram81_run64 : Option (Grid 12) := box19941_10_gram81_run64Rows.map Grid.ofRows
private theorem box19941_10_gram81_run64_eq : (box19941_10_gram81_run32.bind (run row19941Orientation.signs 32 0x643242b121b043606340b24032406498849642768675869487b384b3b1736043b05260526532643274b143b172b142b140b1b7a15071b73121b0b21075ba74ba649885b7427686756375a1b4869487b384b371b3b173)) = box19941_10_gram81_run64 := by decide +kernel

private def box19941_10_gram81_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram81_run64.bind (run row19941Orientation.signs 11 0x643242b121b043606340b24032406498849642768675))).map Grid.toRows)
private def box19941_10_gram81_run96 : Option (Grid 12) := box19941_10_gram81_run96Rows.map Grid.ofRows
private theorem box19941_10_gram81_run96_eq : (box19941_10_gram81_run64.bind (run row19941Orientation.signs 11 0x643242b121b043606340b24032406498849642768675)) = box19941_10_gram81_run96 := by decide +kernel

private theorem box19941_10_gram81_run : box19941_10_gram80_left.bind (run row19941Orientation.signs 107 0x643242b121b043606340b24032406498849642768675869487b384b3b1736043b05260526532643274b143b172b142b140b1b7a15071b73121b0b21075ba74ba649885b7427686756375a1b4869487b384b371b3b173b0736453b0526532a5b174b154b143b172b1b7a1b7317031b21075ba74ba649885b784b754b7a1b786756375a1b487b384b371b3b173b073b0526532a5b174b143b1b7a1b7316375a1b471b3b1736532b7a17031b21075ba74ba85b7a1b7a5876375a1b487b371b3b173b7a175baa8b7a1b7a1b471b3b173b07370b1b731b031) = box19941_10_gram81_run96 :=
  run_from_eq row19941Orientation.signs 32 75 0x643242b121b043606340b24032406498849642768675869487b384b3b1736043b05260526532643274b143b172b142b140b1b7a15071b73121b0b21075ba74ba649885b7427686756375a1b4869487b384b371b3b173b0736453b0526532a5b174b154b143b172b1b7a1b7317031b21075ba74ba649885b784b754b7a1b786756375a1b487b384b371b3b173b073b0526532a5b174b143b1b7a1b7316375a1b471b3b1736532b7a17031b21075ba74ba85b7a1b7a5876375a1b487b371b3b173b7a175baa8b7a1b7a1b471b3b173b07370b1b731b031 box19941_10_gram81_run0_eq (run_from_eq row19941Orientation.signs 32 43 0x643242b121b043606340b24032406498849642768675869487b384b3b1736043b05260526532643274b143b172b142b140b1b7a15071b73121b0b21075ba74ba649885b7427686756375a1b4869487b384b371b3b173b0736453b0526532a5b174b154b143b172b1b7a1b7317031b21075ba74ba649885b784b754b7a1b786756375a1b487b384b371b3b173b073b0526532a5b174b1 box19941_10_gram81_run32_eq (run_from_eq row19941Orientation.signs 32 11 0x643242b121b043606340b24032406498849642768675869487b384b3b1736043b05260526532643274b143b172b142b140b1b7a15071b73121b0b21075ba74ba649885b7427686756375a1b4869487b384b371b3b173 box19941_10_gram81_run64_eq (box19941_10_gram81_run96_eq)))

def box19941_10_gram81 : Tree 12 := .close 107 0x643242b121b043606340b24032406498849642768675869487b384b3b1736043b05260526532643274b143b172b142b140b1b7a15071b73121b0b21075ba74ba649885b7427686756375a1b4869487b384b371b3b173b0736453b0526532a5b174b154b143b172b1b7a1b7317031b21075ba74ba649885b784b754b7a1b786756375a1b487b384b371b3b173b073b0526532a5b174b143b1b7a1b7316375a1b471b3b1736532b7a17031b21075ba74ba85b7a1b7a5876375a1b487b371b3b173b7a175baa8b7a1b7a1b471b3b173b07370b1b731b031
private theorem box19941_10_gram81_checked : box19941_10_gram81.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram80_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram81_run (by decide +kernel)

private def box19941_10_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram80_right.bind (run row19941Orientation.signs 32 0xb652b05260526032b67161b03210b073b253215350b26032b7a1b67161b021b0321071b3b073b0526052b7a1b67121b050b2b65271b3b073b253b05270b1b7a1b21071b3b031))).map Grid.toRows)
private def box19941_10_gram82_run0 : Option (Grid 12) := box19941_10_gram82_run0Rows.map Grid.ofRows
private theorem box19941_10_gram82_run0_eq : (box19941_10_gram80_right.bind (run row19941Orientation.signs 32 0xb652b05260526032b67161b03210b073b253215350b26032b7a1b67161b021b0321071b3b073b0526052b7a1b67121b050b2b65271b3b073b253b05270b1b7a1b21071b3b031)) = box19941_10_gram82_run0 := by decide +kernel

private def box19941_10_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram82_run0.bind (run row19941Orientation.signs 3 0xb652b0526052))).map Grid.toRows)
private def box19941_10_gram82_run32 : Option (Grid 12) := box19941_10_gram82_run32Rows.map Grid.ofRows
private theorem box19941_10_gram82_run32_eq : (box19941_10_gram82_run0.bind (run row19941Orientation.signs 3 0xb652b0526052)) = box19941_10_gram82_run32 := by decide +kernel

private theorem box19941_10_gram82_run : box19941_10_gram80_right.bind (run row19941Orientation.signs 35 0xb652b05260526032b67161b03210b073b253215350b26032b7a1b67161b021b0321071b3b073b0526052b7a1b67121b050b2b65271b3b073b253b05270b1b7a1b21071b3b031) = box19941_10_gram82_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0xb652b05260526032b67161b03210b073b253215350b26032b7a1b67161b021b0321071b3b073b0526052b7a1b67121b050b2b65271b3b073b253b05270b1b7a1b21071b3b031 box19941_10_gram82_run0_eq (box19941_10_gram82_run32_eq)

private def box19941_10_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram82_run32 0 0 1 11 (30660818386995) false).map Grid.toRows)
private def box19941_10_gram82_left : Option (Grid 12) := box19941_10_gram82_leftRows.map Grid.ofRows
private theorem box19941_10_gram82_left_eq : splitChild? row19941Orientation.signs box19941_10_gram82_run32 0 0 1 11 (30660818386995) false = box19941_10_gram82_left := by decide +kernel

private def box19941_10_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram82_run32 0 0 1 11 (30660818386995) true).map Grid.toRows)
private def box19941_10_gram82_right : Option (Grid 12) := box19941_10_gram82_rightRows.map Grid.ofRows
private theorem box19941_10_gram82_right_eq : splitChild? row19941Orientation.signs box19941_10_gram82_run32 0 0 1 11 (30660818386995) true = box19941_10_gram82_right := by decide +kernel

private def box19941_10_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram82_left.bind (run row19941Orientation.signs 32 0x6430632032106498849660858675869487b385b32153536260527532653263b172b1b7a132515321502121b06430a1b484b371b3b25321536152653263b153b143b140b1b731b03161b021b0))).map Grid.toRows)
private def box19941_10_gram83_run0 : Option (Grid 12) := box19941_10_gram83_run0Rows.map Grid.ofRows
private theorem box19941_10_gram83_run0_eq : (box19941_10_gram82_left.bind (run row19941Orientation.signs 32 0x6430632032106498849660858675869487b385b32153536260527532653263b172b1b7a132515321502121b06430a1b484b371b3b25321536152653263b153b143b140b1b731b03161b021b0)) = box19941_10_gram83_run0 := by decide +kernel

private def box19941_10_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram83_run0.bind (run row19941Orientation.signs 6 0x643063203210649884966085))).map Grid.toRows)
private def box19941_10_gram83_run32 : Option (Grid 12) := box19941_10_gram83_run32Rows.map Grid.ofRows
private theorem box19941_10_gram83_run32_eq : (box19941_10_gram83_run0.bind (run row19941Orientation.signs 6 0x643063203210649884966085)) = box19941_10_gram83_run32 := by decide +kernel

private theorem box19941_10_gram83_run : box19941_10_gram82_left.bind (run row19941Orientation.signs 38 0x6430632032106498849660858675869487b385b32153536260527532653263b172b1b7a132515321502121b06430a1b484b371b3b25321536152653263b153b143b140b1b731b03161b021b0) = box19941_10_gram83_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x6430632032106498849660858675869487b385b32153536260527532653263b172b1b7a132515321502121b06430a1b484b371b3b25321536152653263b153b143b140b1b731b03161b021b0 box19941_10_gram83_run0_eq (box19941_10_gram83_run32_eq)

def box19941_10_gram83 : Tree 12 := .close 38 0x6430632032106498849660858675869487b385b32153536260527532653263b172b1b7a132515321502121b06430a1b484b371b3b25321536152653263b153b143b140b1b731b03161b021b0
private theorem box19941_10_gram83_checked : box19941_10_gram83.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram82_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram83_run (by decide +kernel)

private def box19941_10_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram82_right.bind (run row19941Orientation.signs 4 0x105353b150b1b051))).map Grid.toRows)
private def box19941_10_gram84_run0 : Option (Grid 12) := box19941_10_gram84_run0Rows.map Grid.ofRows
private theorem box19941_10_gram84_run0_eq : (box19941_10_gram82_right.bind (run row19941Orientation.signs 4 0x105353b150b1b051)) = box19941_10_gram84_run0 := by decide +kernel

private theorem box19941_10_gram84_run : box19941_10_gram82_right.bind (run row19941Orientation.signs 4 0x105353b150b1b051) = box19941_10_gram84_run0 :=
  box19941_10_gram84_run0_eq

def box19941_10_gram84 : Tree 12 := .close 4 0x105353b150b1b051
private theorem box19941_10_gram84_checked : box19941_10_gram84.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram82_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram84_run (by decide +kernel)

def box19941_10_gram82 : Tree 12 := .split 35 0xb652b05260526032b67161b03210b073b253215350b26032b7a1b67161b021b0321071b3b073b0526052b7a1b67121b050b2b65271b3b073b253b05270b1b7a1b21071b3b031 1 11 (30660818386995) box19941_10_gram83 box19941_10_gram84
private theorem box19941_10_gram82_checked : box19941_10_gram82.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram80_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram82_run box19941_10_gram82_left_eq box19941_10_gram82_right_eq box19941_10_gram83_checked box19941_10_gram84_checked

def box19941_10_gram80 : Tree 12 := .split 13 0x85b7b0526532b7a1657175ba43b787b371b3a5b174b1b7a1a1b4 3 11 (-124078931581475) box19941_10_gram81 box19941_10_gram82
private theorem box19941_10_gram80_checked : box19941_10_gram80.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram79_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram80_run box19941_10_gram80_left_eq box19941_10_gram80_right_eq box19941_10_gram81_checked box19941_10_gram82_checked

private def box19941_10_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram79_right.bind (run row19941Orientation.signs 32 0x6375b0526532b2106375b073b052653270b1b2106375b073b052653270b1b2106375b073b052653270b1b2106375b073b052653270b1b2106375b0526532b21085b7637575b487b371b3b073653274b170b1b7a1a57154b7637575b471b3b073b052653270b1b7a181b7637587b371b36532637575b4653274b1b7a1657154b743b771b3b0737532a5b172b1b7a174baa1b4))).map Grid.toRows)
private def box19941_10_gram85_run0 : Option (Grid 12) := box19941_10_gram85_run0Rows.map Grid.ofRows
private theorem box19941_10_gram85_run0_eq : (box19941_10_gram79_right.bind (run row19941Orientation.signs 32 0x6375b0526532b2106375b073b052653270b1b2106375b073b052653270b1b2106375b073b052653270b1b2106375b073b052653270b1b2106375b0526532b21085b7637575b487b371b3b073653274b170b1b7a1a57154b7637575b471b3b073b052653270b1b7a181b7637587b371b36532637575b4653274b1b7a1657154b743b771b3b0737532a5b172b1b7a174baa1b4)) = box19941_10_gram85_run0 := by decide +kernel

private def box19941_10_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram85_run0.bind (run row19941Orientation.signs 32 0x6375b0526532b2106375b073b052653270b1b2106375b073b052653270b1b2106375b073b052653270b1b2106375b073b052653270b1b2106375b0526532b21085b7637575b487b371b3b073653274b170b1))).map Grid.toRows)
private def box19941_10_gram85_run32 : Option (Grid 12) := box19941_10_gram85_run32Rows.map Grid.ofRows
private theorem box19941_10_gram85_run32_eq : (box19941_10_gram85_run0.bind (run row19941Orientation.signs 32 0x6375b0526532b2106375b073b052653270b1b2106375b073b052653270b1b2106375b073b052653270b1b2106375b073b052653270b1b2106375b0526532b21085b7637575b487b371b3b073653274b170b1)) = box19941_10_gram85_run32 := by decide +kernel

private def box19941_10_gram85_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram85_run32.bind (run row19941Orientation.signs 9 0x6375b0526532b2106375b073b052653270b1))).map Grid.toRows)
private def box19941_10_gram85_run64 : Option (Grid 12) := box19941_10_gram85_run64Rows.map Grid.ofRows
private theorem box19941_10_gram85_run64_eq : (box19941_10_gram85_run32.bind (run row19941Orientation.signs 9 0x6375b0526532b2106375b073b052653270b1)) = box19941_10_gram85_run64 := by decide +kernel

private theorem box19941_10_gram85_run : box19941_10_gram79_right.bind (run row19941Orientation.signs 73 0x6375b0526532b2106375b073b052653270b1b2106375b073b052653270b1b2106375b073b052653270b1b2106375b073b052653270b1b2106375b0526532b21085b7637575b487b371b3b073653274b170b1b7a1a57154b7637575b471b3b073b052653270b1b7a181b7637587b371b36532637575b4653274b1b7a1657154b743b771b3b0737532a5b172b1b7a174baa1b4) = box19941_10_gram85_run64 :=
  run_from_eq row19941Orientation.signs 32 41 0x6375b0526532b2106375b073b052653270b1b2106375b073b052653270b1b2106375b073b052653270b1b2106375b073b052653270b1b2106375b0526532b21085b7637575b487b371b3b073653274b170b1b7a1a57154b7637575b471b3b073b052653270b1b7a181b7637587b371b36532637575b4653274b1b7a1657154b743b771b3b0737532a5b172b1b7a174baa1b4 box19941_10_gram85_run0_eq (run_from_eq row19941Orientation.signs 32 9 0x6375b0526532b2106375b073b052653270b1b2106375b073b052653270b1b2106375b073b052653270b1b2106375b073b052653270b1b2106375b0526532b21085b7637575b487b371b3b073653274b170b1 box19941_10_gram85_run32_eq (box19941_10_gram85_run64_eq))

private def box19941_10_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram85_run64 0 0 3 11 (-124078931581475) false).map Grid.toRows)
private def box19941_10_gram85_left : Option (Grid 12) := box19941_10_gram85_leftRows.map Grid.ofRows
private theorem box19941_10_gram85_left_eq : splitChild? row19941Orientation.signs box19941_10_gram85_run64 0 0 3 11 (-124078931581475) false = box19941_10_gram85_left := by decide +kernel

private def box19941_10_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram85_run64 0 0 3 11 (-124078931581475) true).map Grid.toRows)
private def box19941_10_gram85_right : Option (Grid 12) := box19941_10_gram85_rightRows.map Grid.ofRows
private theorem box19941_10_gram85_right_eq : splitChild? row19941Orientation.signs box19941_10_gram85_run64 0 0 3 11 (-124078931581475) true = box19941_10_gram85_right := by decide +kernel

private def box19941_10_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram85_left.bind (run row19941Orientation.signs 6 0x754175ba74ba54b774b3b731))).map Grid.toRows)
private def box19941_10_gram86_run0 : Option (Grid 12) := box19941_10_gram86_run0Rows.map Grid.ofRows
private theorem box19941_10_gram86_run0_eq : (box19941_10_gram85_left.bind (run row19941Orientation.signs 6 0x754175ba74ba54b774b3b731)) = box19941_10_gram86_run0 := by decide +kernel

private theorem box19941_10_gram86_run : box19941_10_gram85_left.bind (run row19941Orientation.signs 6 0x754175ba74ba54b774b3b731) = box19941_10_gram86_run0 :=
  box19941_10_gram86_run0_eq

def box19941_10_gram86 : Tree 12 := .close 6 0x754175ba74ba54b774b3b731
private theorem box19941_10_gram86_checked : box19941_10_gram86.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram85_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram86_run (by decide +kernel)

private def box19941_10_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram85_right.bind (run row19941Orientation.signs 32 0x61988196918681768675876575b48694619454638653536261526532b7a121b0634032406430649885b791a68496427686756375617575b491a48694a96487b371b3b073725360436152b0526052653274b172b170b140b1b7a1a671502142b021b064303210649885b786756375617575b4869487b371b3b0736453b2536152b0526052653274b170b140b1b7a1502121b0b210649885b78675637575b4869487b384b354b381b371b3b0736453653243b170b1))).map Grid.toRows)
private def box19941_10_gram87_run0 : Option (Grid 12) := box19941_10_gram87_run0Rows.map Grid.ofRows
private theorem box19941_10_gram87_run0_eq : (box19941_10_gram85_right.bind (run row19941Orientation.signs 32 0x61988196918681768675876575b48694619454638653536261526532b7a121b0634032406430649885b791a68496427686756375617575b491a48694a96487b371b3b073725360436152b0526052653274b172b170b140b1b7a1a671502142b021b064303210649885b786756375617575b4869487b371b3b0736453b2536152b0526052653274b170b140b1b7a1502121b0b210649885b78675637575b4869487b384b354b381b371b3b0736453653243b170b1)) = box19941_10_gram87_run0 := by decide +kernel

private def box19941_10_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram87_run0.bind (run row19941Orientation.signs 32 0x61988196918681768675876575b48694619454638653536261526532b7a121b0634032406430649885b791a68496427686756375617575b491a48694a96487b371b3b073725360436152b0526052653274b172b170b140b1b7a1a671502142b021b064303210649885b786756375617575b48694))).map Grid.toRows)
private def box19941_10_gram87_run32 : Option (Grid 12) := box19941_10_gram87_run32Rows.map Grid.ofRows
private theorem box19941_10_gram87_run32_eq : (box19941_10_gram87_run0.bind (run row19941Orientation.signs 32 0x61988196918681768675876575b48694619454638653536261526532b7a121b0634032406430649885b791a68496427686756375617575b491a48694a96487b371b3b073725360436152b0526052653274b172b170b140b1b7a1a671502142b021b064303210649885b786756375617575b48694)) = box19941_10_gram87_run32 := by decide +kernel

private def box19941_10_gram87_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram87_run32.bind (run row19941Orientation.signs 26 0x61988196918681768675876575b48694619454638653536261526532b7a121b0634032406430649885b791a68496427686756375))).map Grid.toRows)
private def box19941_10_gram87_run64 : Option (Grid 12) := box19941_10_gram87_run64Rows.map Grid.ofRows
private theorem box19941_10_gram87_run64_eq : (box19941_10_gram87_run32.bind (run row19941Orientation.signs 26 0x61988196918681768675876575b48694619454638653536261526532b7a121b0634032406430649885b791a68496427686756375)) = box19941_10_gram87_run64 := by decide +kernel

private theorem box19941_10_gram87_run : box19941_10_gram85_right.bind (run row19941Orientation.signs 90 0x61988196918681768675876575b48694619454638653536261526532b7a121b0634032406430649885b791a68496427686756375617575b491a48694a96487b371b3b073725360436152b0526052653274b172b170b140b1b7a1a671502142b021b064303210649885b786756375617575b4869487b371b3b0736453b2536152b0526052653274b170b140b1b7a1502121b0b210649885b78675637575b4869487b384b354b381b371b3b0736453653243b170b1) = box19941_10_gram87_run64 :=
  run_from_eq row19941Orientation.signs 32 58 0x61988196918681768675876575b48694619454638653536261526532b7a121b0634032406430649885b791a68496427686756375617575b491a48694a96487b371b3b073725360436152b0526052653274b172b170b140b1b7a1a671502142b021b064303210649885b786756375617575b4869487b371b3b0736453b2536152b0526052653274b170b140b1b7a1502121b0b210649885b78675637575b4869487b384b354b381b371b3b0736453653243b170b1 box19941_10_gram87_run0_eq (run_from_eq row19941Orientation.signs 32 26 0x61988196918681768675876575b48694619454638653536261526532b7a121b0634032406430649885b791a68496427686756375617575b491a48694a96487b371b3b073725360436152b0526052653274b172b170b140b1b7a1a671502142b021b064303210649885b786756375617575b48694 box19941_10_gram87_run32_eq (box19941_10_gram87_run64_eq))

def box19941_10_gram87 : Tree 12 := .close 90 0x61988196918681768675876575b48694619454638653536261526532b7a121b0634032406430649885b791a68496427686756375617575b491a48694a96487b371b3b073725360436152b0526052653274b172b170b140b1b7a1a671502142b021b064303210649885b786756375617575b4869487b371b3b0736453b2536152b0526052653274b170b140b1b7a1502121b0b210649885b78675637575b4869487b384b354b381b371b3b0736453653243b170b1
private theorem box19941_10_gram87_checked : box19941_10_gram87.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram85_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram87_run (by decide +kernel)

def box19941_10_gram85 : Tree 12 := .split 73 0x6375b0526532b2106375b073b052653270b1b2106375b073b052653270b1b2106375b073b052653270b1b2106375b073b052653270b1b2106375b0526532b21085b7637575b487b371b3b073653274b170b1b7a1a57154b7637575b471b3b073b052653270b1b7a181b7637587b371b36532637575b4653274b1b7a1657154b743b771b3b0737532a5b172b1b7a174baa1b4 3 11 (-124078931581475) box19941_10_gram86 box19941_10_gram87
private theorem box19941_10_gram85_checked : box19941_10_gram85.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram79_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram85_run box19941_10_gram85_left_eq box19941_10_gram85_right_eq box19941_10_gram86_checked box19941_10_gram87_checked

def box19941_10_gram79 : Tree 12 := .split 0 0x0 4 11 (89047139133544) box19941_10_gram80 box19941_10_gram85
private theorem box19941_10_gram79_checked : box19941_10_gram79.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram77_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram79_run box19941_10_gram79_left_eq box19941_10_gram79_right_eq box19941_10_gram80_checked box19941_10_gram85_checked

def box19941_10_gram77 : Tree 12 := .split 3 0xa1b4b251b731 3 11 (-135756195730785) box19941_10_gram78 box19941_10_gram79
private theorem box19941_10_gram77_checked : box19941_10_gram77.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram76_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram77_run box19941_10_gram77_left_eq box19941_10_gram77_right_eq box19941_10_gram78_checked box19941_10_gram79_checked

private def box19941_10_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram76_right.bind (run row19941Orientation.signs 32 0x74ba71b575b1b7a1b74174baa1b771b4b7a1b75174baa1b775b471b474b1b7a1b75174ba54b7a1b775b471b4b7a1b75174baa1b775b471b474b1b7a1b751a1b775b471b474b1b7a175bab7a474b1b7a474b1b7a474b1b7a474b1b7a4a5b174baa1b474b154b1b731))).map Grid.toRows)
private def box19941_10_gram88_run0 : Option (Grid 12) := box19941_10_gram88_run0Rows.map Grid.ofRows
private theorem box19941_10_gram88_run0_eq : (box19941_10_gram76_right.bind (run row19941Orientation.signs 32 0x74ba71b575b1b7a1b74174baa1b771b4b7a1b75174baa1b775b471b474b1b7a1b75174ba54b7a1b775b471b4b7a1b75174baa1b775b471b474b1b7a1b751a1b775b471b474b1b7a175bab7a474b1b7a474b1b7a474b1b7a474b1b7a4a5b174baa1b474b154b1b731)) = box19941_10_gram88_run0 := by decide +kernel

private def box19941_10_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram88_run0.bind (run row19941Orientation.signs 20 0x74ba71b575b1b7a1b74174baa1b771b4b7a1b75174baa1b775b471b474b1b7a1b75174ba54b7a1b7))).map Grid.toRows)
private def box19941_10_gram88_run32 : Option (Grid 12) := box19941_10_gram88_run32Rows.map Grid.ofRows
private theorem box19941_10_gram88_run32_eq : (box19941_10_gram88_run0.bind (run row19941Orientation.signs 20 0x74ba71b575b1b7a1b74174baa1b771b4b7a1b75174baa1b775b471b474b1b7a1b75174ba54b7a1b7)) = box19941_10_gram88_run32 := by decide +kernel

private theorem box19941_10_gram88_run : box19941_10_gram76_right.bind (run row19941Orientation.signs 52 0x74ba71b575b1b7a1b74174baa1b771b4b7a1b75174baa1b775b471b474b1b7a1b75174ba54b7a1b775b471b4b7a1b75174baa1b775b471b474b1b7a1b751a1b775b471b474b1b7a175bab7a474b1b7a474b1b7a474b1b7a474b1b7a4a5b174baa1b474b154b1b731) = box19941_10_gram88_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0x74ba71b575b1b7a1b74174baa1b771b4b7a1b75174baa1b775b471b474b1b7a1b75174ba54b7a1b775b471b4b7a1b75174baa1b775b471b474b1b7a1b751a1b775b471b474b1b7a175bab7a474b1b7a474b1b7a474b1b7a474b1b7a4a5b174baa1b474b154b1b731 box19941_10_gram88_run0_eq (box19941_10_gram88_run32_eq)

private def box19941_10_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram88_run32 0 0 3 11 (-135756195730785) false).map Grid.toRows)
private def box19941_10_gram88_left : Option (Grid 12) := box19941_10_gram88_leftRows.map Grid.ofRows
private theorem box19941_10_gram88_left_eq : splitChild? row19941Orientation.signs box19941_10_gram88_run32 0 0 3 11 (-135756195730785) false = box19941_10_gram88_left := by decide +kernel

private def box19941_10_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram88_run32 0 0 3 11 (-135756195730785) true).map Grid.toRows)
private def box19941_10_gram88_right : Option (Grid 12) := box19941_10_gram88_rightRows.map Grid.ofRows
private theorem box19941_10_gram88_right_eq : splitChild? row19941Orientation.signs box19941_10_gram88_run32 0 0 3 11 (-135756195730785) true = box19941_10_gram88_right := by decide +kernel

private def box19941_10_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram88_left.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_10_gram89_run0 : Option (Grid 12) := box19941_10_gram89_run0Rows.map Grid.ofRows
private theorem box19941_10_gram89_run0_eq : (box19941_10_gram88_left.bind (run row19941Orientation.signs 1 0xb731)) = box19941_10_gram89_run0 := by decide +kernel

private theorem box19941_10_gram89_run : box19941_10_gram88_left.bind (run row19941Orientation.signs 1 0xb731) = box19941_10_gram89_run0 :=
  box19941_10_gram89_run0_eq

def box19941_10_gram89 : Tree 12 := .close 1 0xb731
private theorem box19941_10_gram89_checked : box19941_10_gram89.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram88_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram89_run (by decide +kernel)

private def box19941_10_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram88_right.bind (run row19941Orientation.signs 1 0xb471))).map Grid.toRows)
private def box19941_10_gram90_run0 : Option (Grid 12) := box19941_10_gram90_run0Rows.map Grid.ofRows
private theorem box19941_10_gram90_run0_eq : (box19941_10_gram88_right.bind (run row19941Orientation.signs 1 0xb471)) = box19941_10_gram90_run0 := by decide +kernel

private theorem box19941_10_gram90_run : box19941_10_gram88_right.bind (run row19941Orientation.signs 1 0xb471) = box19941_10_gram90_run0 :=
  box19941_10_gram90_run0_eq

def box19941_10_gram90 : Tree 12 := .close 1 0xb471
private theorem box19941_10_gram90_checked : box19941_10_gram90.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram88_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram90_run (by decide +kernel)

def box19941_10_gram88 : Tree 12 := .split 52 0x74ba71b575b1b7a1b74174baa1b771b4b7a1b75174baa1b775b471b474b1b7a1b75174ba54b7a1b775b471b4b7a1b75174baa1b775b471b474b1b7a1b751a1b775b471b474b1b7a175bab7a474b1b7a474b1b7a474b1b7a474b1b7a4a5b174baa1b474b154b1b731 3 11 (-135756195730785) box19941_10_gram89 box19941_10_gram90
private theorem box19941_10_gram88_checked : box19941_10_gram88.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram76_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram88_run box19941_10_gram88_left_eq box19941_10_gram88_right_eq box19941_10_gram89_checked box19941_10_gram90_checked

def box19941_10_gram76 : Tree 12 := .split 0 0x0 1 11 (42338082536305) box19941_10_gram77 box19941_10_gram88
theorem box19941_10_gram76_checked : box19941_10_gram76.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram18_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram76_run box19941_10_gram76_left_eq box19941_10_gram76_right_eq box19941_10_gram77_checked box19941_10_gram88_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
