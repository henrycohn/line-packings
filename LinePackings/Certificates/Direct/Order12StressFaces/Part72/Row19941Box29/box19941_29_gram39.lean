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
private def box19941_29_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram38_left.bind (run row19941Orientation.signs 3 0x817393b887b3))).map Grid.toRows)
private def box19941_29_gram39_run0 : Option (Grid 12) := box19941_29_gram39_run0Rows.map Grid.ofRows
private theorem box19941_29_gram39_run0_eq : (box19941_29_gram38_left.bind (run row19941Orientation.signs 3 0x817393b887b3)) = box19941_29_gram39_run0 := by decide +kernel

private theorem box19941_29_gram39_run : box19941_29_gram38_left.bind (run row19941Orientation.signs 3 0x817393b887b3) = box19941_29_gram39_run0 :=
  box19941_29_gram39_run0_eq

private def box19941_29_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram39_run0 0 0 1 11 (40577268231256) false).map Grid.toRows)
private def box19941_29_gram39_left : Option (Grid 12) := box19941_29_gram39_leftRows.map Grid.ofRows
private theorem box19941_29_gram39_left_eq : splitChild? row19941Orientation.signs box19941_29_gram39_run0 0 0 1 11 (40577268231256) false = box19941_29_gram39_left := by decide +kernel

private def box19941_29_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram39_run0 0 0 1 11 (40577268231256) true).map Grid.toRows)
private def box19941_29_gram39_right : Option (Grid 12) := box19941_29_gram39_rightRows.map Grid.ofRows
private theorem box19941_29_gram39_right_eq : splitChild? row19941Orientation.signs box19941_29_gram39_run0 0 0 1 11 (40577268231256) true = box19941_29_gram39_right := by decide +kernel

private def box19941_29_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram39_left.bind (run row19941Orientation.signs 6 0x803143b081b3b652b731b031))).map Grid.toRows)
private def box19941_29_gram40_run0 : Option (Grid 12) := box19941_29_gram40_run0Rows.map Grid.ofRows
private theorem box19941_29_gram40_run0_eq : (box19941_29_gram39_left.bind (run row19941Orientation.signs 6 0x803143b081b3b652b731b031)) = box19941_29_gram40_run0 := by decide +kernel

private theorem box19941_29_gram40_run : box19941_29_gram39_left.bind (run row19941Orientation.signs 6 0x803143b081b3b652b731b031) = box19941_29_gram40_run0 :=
  box19941_29_gram40_run0_eq

private def box19941_29_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram40_run0 0 0 4 11 (63077555366089) false).map Grid.toRows)
private def box19941_29_gram40_left : Option (Grid 12) := box19941_29_gram40_leftRows.map Grid.ofRows
private theorem box19941_29_gram40_left_eq : splitChild? row19941Orientation.signs box19941_29_gram40_run0 0 0 4 11 (63077555366089) false = box19941_29_gram40_left := by decide +kernel

private def box19941_29_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram40_run0 0 0 4 11 (63077555366089) true).map Grid.toRows)
private def box19941_29_gram40_right : Option (Grid 12) := box19941_29_gram40_rightRows.map Grid.ofRows
private theorem box19941_29_gram40_right_eq : splitChild? row19941Orientation.signs box19941_29_gram40_run0 0 0 4 11 (63077555366089) true = box19941_29_gram40_right := by decide +kernel

private def box19941_29_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram40_left.bind (run row19941Orientation.signs 12 0x42b1b6712130324042b1b25184b0a1b4425354b143b140b1))).map Grid.toRows)
private def box19941_29_gram41_run0 : Option (Grid 12) := box19941_29_gram41_run0Rows.map Grid.ofRows
private theorem box19941_29_gram41_run0_eq : (box19941_29_gram40_left.bind (run row19941Orientation.signs 12 0x42b1b6712130324042b1b25184b0a1b4425354b143b140b1)) = box19941_29_gram41_run0 := by decide +kernel

private theorem box19941_29_gram41_run : box19941_29_gram40_left.bind (run row19941Orientation.signs 12 0x42b1b6712130324042b1b25184b0a1b4425354b143b140b1) = box19941_29_gram41_run0 :=
  box19941_29_gram41_run0_eq

private def box19941_29_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram41_run0 0 0 3 11 (-136203488554299) false).map Grid.toRows)
private def box19941_29_gram41_left : Option (Grid 12) := box19941_29_gram41_leftRows.map Grid.ofRows
private theorem box19941_29_gram41_left_eq : splitChild? row19941Orientation.signs box19941_29_gram41_run0 0 0 3 11 (-136203488554299) false = box19941_29_gram41_left := by decide +kernel

private def box19941_29_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram41_run0 0 0 3 11 (-136203488554299) true).map Grid.toRows)
private def box19941_29_gram41_right : Option (Grid 12) := box19941_29_gram41_rightRows.map Grid.ofRows
private theorem box19941_29_gram41_right_eq : splitChild? row19941Orientation.signs box19941_29_gram41_run0 0 0 3 11 (-136203488554299) true = box19941_29_gram41_right := by decide +kernel

private def box19941_29_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram41_left.bind (run row19941Orientation.signs 32 0x90439062605265b1502143909340213093b860942153924390439062b94093b8609492439062605242b1b2515021b9403240213093b86094908442532153b94392439062605242b160b1b671b2519031502184b061b03240213061b493849184425321539243b652605242b160b1b671b25180315031502184b064b061b0324071ba938484b381b3b7a3425361532153a3b153b143b140b1b671b731b03161b0))).map Grid.toRows)
private def box19941_29_gram42_run0 : Option (Grid 12) := box19941_29_gram42_run0Rows.map Grid.ofRows
private theorem box19941_29_gram42_run0_eq : (box19941_29_gram41_left.bind (run row19941Orientation.signs 32 0x90439062605265b1502143909340213093b860942153924390439062b94093b8609492439062605242b1b2515021b9403240213093b86094908442532153b94392439062605242b160b1b671b2519031502184b061b03240213061b493849184425321539243b652605242b160b1b671b25180315031502184b064b061b0324071ba938484b381b3b7a3425361532153a3b153b143b140b1b671b731b03161b0)) = box19941_29_gram42_run0 := by decide +kernel

private def box19941_29_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram42_run0.bind (run row19941Orientation.signs 32 0x90439062605265b1502143909340213093b860942153924390439062b94093b8609492439062605242b1b2515021b9403240213093b86094908442532153b94392439062605242b160b1b671b2519031502184b061b03240213061b493849184))).map Grid.toRows)
private def box19941_29_gram42_run32 : Option (Grid 12) := box19941_29_gram42_run32Rows.map Grid.ofRows
private theorem box19941_29_gram42_run32_eq : (box19941_29_gram42_run0.bind (run row19941Orientation.signs 32 0x90439062605265b1502143909340213093b860942153924390439062b94093b8609492439062605242b1b2515021b9403240213093b86094908442532153b94392439062605242b160b1b671b2519031502184b061b03240213061b493849184)) = box19941_29_gram42_run32 := by decide +kernel

private def box19941_29_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram42_run32.bind (run row19941Orientation.signs 16 0x90439062605265b1502143909340213093b860942153924390439062b94093b8))).map Grid.toRows)
private def box19941_29_gram42_run64 : Option (Grid 12) := box19941_29_gram42_run64Rows.map Grid.ofRows
private theorem box19941_29_gram42_run64_eq : (box19941_29_gram42_run32.bind (run row19941Orientation.signs 16 0x90439062605265b1502143909340213093b860942153924390439062b94093b8)) = box19941_29_gram42_run64 := by decide +kernel

private theorem box19941_29_gram42_run : box19941_29_gram41_left.bind (run row19941Orientation.signs 80 0x90439062605265b1502143909340213093b860942153924390439062b94093b8609492439062605242b1b2515021b9403240213093b86094908442532153b94392439062605242b160b1b671b2519031502184b061b03240213061b493849184425321539243b652605242b160b1b671b25180315031502184b064b061b0324071ba938484b381b3b7a3425361532153a3b153b143b140b1b671b731b03161b0) = box19941_29_gram42_run64 :=
  run_from_eq row19941Orientation.signs 32 48 0x90439062605265b1502143909340213093b860942153924390439062b94093b8609492439062605242b1b2515021b9403240213093b86094908442532153b94392439062605242b160b1b671b2519031502184b061b03240213061b493849184425321539243b652605242b160b1b671b25180315031502184b064b061b0324071ba938484b381b3b7a3425361532153a3b153b143b140b1b671b731b03161b0 box19941_29_gram42_run0_eq (run_from_eq row19941Orientation.signs 32 16 0x90439062605265b1502143909340213093b860942153924390439062b94093b8609492439062605242b1b2515021b9403240213093b86094908442532153b94392439062605242b160b1b671b2519031502184b061b03240213061b493849184 box19941_29_gram42_run32_eq (box19941_29_gram42_run64_eq))

def box19941_29_gram42 : Tree 12 := .close 80 0x90439062605265b1502143909340213093b860942153924390439062b94093b8609492439062605242b1b2515021b9403240213093b86094908442532153b94392439062605242b160b1b671b2519031502184b061b03240213061b493849184425321539243b652605242b160b1b671b25180315031502184b064b061b0324071ba938484b381b3b7a3425361532153a3b153b143b140b1b671b731b03161b0
private theorem box19941_29_gram42_checked : box19941_29_gram42.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram41_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram42_run (by decide +kernel)

private def box19941_29_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram41_right.bind (run row19941Orientation.signs 32 0x439093b89062b940609492439043906293b860944253b943924390439062603293b8b94392436052903164b0324050b49384918484b381b343b1b671b03161b0))).map Grid.toRows)
private def box19941_29_gram43_run0 : Option (Grid 12) := box19941_29_gram43_run0Rows.map Grid.ofRows
private theorem box19941_29_gram43_run0_eq : (box19941_29_gram41_right.bind (run row19941Orientation.signs 32 0x439093b89062b940609492439043906293b860944253b943924390439062603293b8b94392436052903164b0324050b49384918484b381b343b1b671b03161b0)) = box19941_29_gram43_run0 := by decide +kernel

private theorem box19941_29_gram43_run : box19941_29_gram41_right.bind (run row19941Orientation.signs 32 0x439093b89062b940609492439043906293b860944253b943924390439062603293b8b94392436052903164b0324050b49384918484b381b343b1b671b03161b0) = box19941_29_gram43_run0 :=
  box19941_29_gram43_run0_eq

def box19941_29_gram43 : Tree 12 := .close 32 0x439093b89062b940609492439043906293b860944253b943924390439062603293b8b94392436052903164b0324050b49384918484b381b343b1b671b03161b0
private theorem box19941_29_gram43_checked : box19941_29_gram43.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram41_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram43_run (by decide +kernel)

def box19941_29_gram41 : Tree 12 := .split 12 0x42b1b6712130324042b1b25184b0a1b4425354b143b140b1 3 11 (-136203488554299) box19941_29_gram42 box19941_29_gram43
private theorem box19941_29_gram41_checked : box19941_29_gram41.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram40_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram41_run box19941_29_gram41_left_eq box19941_29_gram41_right_eq box19941_29_gram42_checked box19941_29_gram43_checked

private def box19941_29_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram40_right.bind (run row19941Orientation.signs 32 0x6375617542532153b65261526052653242b160b1b671b2515021324021306375b6526152653242b1324021306375653242b1b251b94184b0324021306375617591844253653242b18541803184b0324021306375817342532153653242b1b25180313240213075ba6375653240b1b7a1637587b371b38173b0734253653274b132406375653263b142b140b1b7a1b671b25161b075ba617575b495a4a97487b375b371b3b0734253a5b174b170b1b7a1b67174ba71baa1b491b454b143b1))).map Grid.toRows)
private def box19941_29_gram44_run0 : Option (Grid 12) := box19941_29_gram44_run0Rows.map Grid.ofRows
private theorem box19941_29_gram44_run0_eq : (box19941_29_gram40_right.bind (run row19941Orientation.signs 32 0x6375617542532153b65261526052653242b160b1b671b2515021324021306375b6526152653242b1324021306375653242b1b251b94184b0324021306375617591844253653242b18541803184b0324021306375817342532153653242b1b25180313240213075ba6375653240b1b7a1637587b371b38173b0734253653274b132406375653263b142b140b1b7a1b671b25161b075ba617575b495a4a97487b375b371b3b0734253a5b174b170b1b7a1b67174ba71baa1b491b454b143b1)) = box19941_29_gram44_run0 := by decide +kernel

private def box19941_29_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram44_run0.bind (run row19941Orientation.signs 32 0x6375617542532153b65261526052653242b160b1b671b2515021324021306375b6526152653242b1324021306375653242b1b251b94184b0324021306375617591844253653242b18541803184b0324021306375817342532153653242b1b25180313240213075ba6375653240b1b7a1637587b371b38173b07342536532))).map Grid.toRows)
private def box19941_29_gram44_run32 : Option (Grid 12) := box19941_29_gram44_run32Rows.map Grid.ofRows
private theorem box19941_29_gram44_run32_eq : (box19941_29_gram44_run0.bind (run row19941Orientation.signs 32 0x6375617542532153b65261526052653242b160b1b671b2515021324021306375b6526152653242b1324021306375653242b1b251b94184b0324021306375617591844253653242b18541803184b0324021306375817342532153653242b1b25180313240213075ba6375653240b1b7a1637587b371b38173b07342536532)) = box19941_29_gram44_run32 := by decide +kernel

private def box19941_29_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram44_run32.bind (run row19941Orientation.signs 31 0x6375617542532153b65261526052653242b160b1b671b2515021324021306375b6526152653242b1324021306375653242b1b251b94184b0324021306375))).map Grid.toRows)
private def box19941_29_gram44_run64 : Option (Grid 12) := box19941_29_gram44_run64Rows.map Grid.ofRows
private theorem box19941_29_gram44_run64_eq : (box19941_29_gram44_run32.bind (run row19941Orientation.signs 31 0x6375617542532153b65261526052653242b160b1b671b2515021324021306375b6526152653242b1324021306375653242b1b251b94184b0324021306375)) = box19941_29_gram44_run64 := by decide +kernel

private theorem box19941_29_gram44_run : box19941_29_gram40_right.bind (run row19941Orientation.signs 95 0x6375617542532153b65261526052653242b160b1b671b2515021324021306375b6526152653242b1324021306375653242b1b251b94184b0324021306375617591844253653242b18541803184b0324021306375817342532153653242b1b25180313240213075ba6375653240b1b7a1637587b371b38173b0734253653274b132406375653263b142b140b1b7a1b671b25161b075ba617575b495a4a97487b375b371b3b0734253a5b174b170b1b7a1b67174ba71baa1b491b454b143b1) = box19941_29_gram44_run64 :=
  run_from_eq row19941Orientation.signs 32 63 0x6375617542532153b65261526052653242b160b1b671b2515021324021306375b6526152653242b1324021306375653242b1b251b94184b0324021306375617591844253653242b18541803184b0324021306375817342532153653242b1b25180313240213075ba6375653240b1b7a1637587b371b38173b0734253653274b132406375653263b142b140b1b7a1b671b25161b075ba617575b495a4a97487b375b371b3b0734253a5b174b170b1b7a1b67174ba71baa1b491b454b143b1 box19941_29_gram44_run0_eq (run_from_eq row19941Orientation.signs 32 31 0x6375617542532153b65261526052653242b160b1b671b2515021324021306375b6526152653242b1324021306375653242b1b251b94184b0324021306375617591844253653242b18541803184b0324021306375817342532153653242b1b25180313240213075ba6375653240b1b7a1637587b371b38173b07342536532 box19941_29_gram44_run32_eq (box19941_29_gram44_run64_eq))

private def box19941_29_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram44_run64 0 0 3 11 (-136203488554299) false).map Grid.toRows)
private def box19941_29_gram44_left : Option (Grid 12) := box19941_29_gram44_leftRows.map Grid.ofRows
private theorem box19941_29_gram44_left_eq : splitChild? row19941Orientation.signs box19941_29_gram44_run64 0 0 3 11 (-136203488554299) false = box19941_29_gram44_left := by decide +kernel

private def box19941_29_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram44_run64 0 0 3 11 (-136203488554299) true).map Grid.toRows)
private def box19941_29_gram44_right : Option (Grid 12) := box19941_29_gram44_rightRows.map Grid.ofRows
private theorem box19941_29_gram44_right_eq : splitChild? row19941Orientation.signs box19941_29_gram44_run64 0 0 3 11 (-136203488554299) true = box19941_29_gram44_right := by decide +kernel

private def box19941_29_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram44_left.bind (run row19941Orientation.signs 25 0x807686946074605284715071703184b064b075ba74ba71ba64988675869487b384b381b3b07360b140b1b671b731b03164b0))).map Grid.toRows)
private def box19941_29_gram45_run0 : Option (Grid 12) := box19941_29_gram45_run0Rows.map Grid.ofRows
private theorem box19941_29_gram45_run0_eq : (box19941_29_gram44_left.bind (run row19941Orientation.signs 25 0x807686946074605284715071703184b064b075ba74ba71ba64988675869487b384b381b3b07360b140b1b671b731b03164b0)) = box19941_29_gram45_run0 := by decide +kernel

private theorem box19941_29_gram45_run : box19941_29_gram44_left.bind (run row19941Orientation.signs 25 0x807686946074605284715071703184b064b075ba74ba71ba64988675869487b384b381b3b07360b140b1b671b731b03164b0) = box19941_29_gram45_run0 :=
  box19941_29_gram45_run0_eq

def box19941_29_gram45 : Tree 12 := .close 25 0x807686946074605284715071703184b064b075ba74ba71ba64988675869487b384b381b3b07360b140b1b671b731b03164b0
private theorem box19941_29_gram45_checked : box19941_29_gram45.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram44_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram45_run (by decide +kernel)

private def box19941_29_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram44_right.bind (run row19941Orientation.signs 32 0x8096908690768675976586946094908487b36052653263b140b1b7a1753164b061b08490b680b640324075ba649890768675976550b4869487b371b3b0734253954353626052653242b160b140b1b7a19781b671854190318031703184b064b0b2403240649886756375617550b491a4869493849184a97497b387b384b381b371b3b0734253b65261526052653243b142b160b1b671b251502164b032402130))).map Grid.toRows)
private def box19941_29_gram46_run0 : Option (Grid 12) := box19941_29_gram46_run0Rows.map Grid.ofRows
private theorem box19941_29_gram46_run0_eq : (box19941_29_gram44_right.bind (run row19941Orientation.signs 32 0x8096908690768675976586946094908487b36052653263b140b1b7a1753164b061b08490b680b640324075ba649890768675976550b4869487b371b3b0734253954353626052653242b160b140b1b7a19781b671854190318031703184b064b0b2403240649886756375617550b491a4869493849184a97497b387b384b381b371b3b0734253b65261526052653243b142b160b1b671b251502164b032402130)) = box19941_29_gram46_run0 := by decide +kernel

private def box19941_29_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram46_run0.bind (run row19941Orientation.signs 32 0x8096908690768675976586946094908487b36052653263b140b1b7a1753164b061b08490b680b640324075ba649890768675976550b4869487b371b3b0734253954353626052653242b160b140b1b7a19781b671854190318031703184b064b0))).map Grid.toRows)
private def box19941_29_gram46_run32 : Option (Grid 12) := box19941_29_gram46_run32Rows.map Grid.ofRows
private theorem box19941_29_gram46_run32_eq : (box19941_29_gram46_run0.bind (run row19941Orientation.signs 32 0x8096908690768675976586946094908487b36052653263b140b1b7a1753164b061b08490b680b640324075ba649890768675976550b4869487b371b3b0734253954353626052653242b160b140b1b7a19781b671854190318031703184b064b0)) = box19941_29_gram46_run32 := by decide +kernel

private def box19941_29_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram46_run32.bind (run row19941Orientation.signs 16 0x8096908690768675976586946094908487b36052653263b140b1b7a1753164b0))).map Grid.toRows)
private def box19941_29_gram46_run64 : Option (Grid 12) := box19941_29_gram46_run64Rows.map Grid.ofRows
private theorem box19941_29_gram46_run64_eq : (box19941_29_gram46_run32.bind (run row19941Orientation.signs 16 0x8096908690768675976586946094908487b36052653263b140b1b7a1753164b0)) = box19941_29_gram46_run64 := by decide +kernel

private theorem box19941_29_gram46_run : box19941_29_gram44_right.bind (run row19941Orientation.signs 80 0x8096908690768675976586946094908487b36052653263b140b1b7a1753164b061b08490b680b640324075ba649890768675976550b4869487b371b3b0734253954353626052653242b160b140b1b7a19781b671854190318031703184b064b0b2403240649886756375617550b491a4869493849184a97497b387b384b381b371b3b0734253b65261526052653243b142b160b1b671b251502164b032402130) = box19941_29_gram46_run64 :=
  run_from_eq row19941Orientation.signs 32 48 0x8096908690768675976586946094908487b36052653263b140b1b7a1753164b061b08490b680b640324075ba649890768675976550b4869487b371b3b0734253954353626052653242b160b140b1b7a19781b671854190318031703184b064b0b2403240649886756375617550b491a4869493849184a97497b387b384b381b371b3b0734253b65261526052653243b142b160b1b671b251502164b032402130 box19941_29_gram46_run0_eq (run_from_eq row19941Orientation.signs 32 16 0x8096908690768675976586946094908487b36052653263b140b1b7a1753164b061b08490b680b640324075ba649890768675976550b4869487b371b3b0734253954353626052653242b160b140b1b7a19781b671854190318031703184b064b0 box19941_29_gram46_run32_eq (box19941_29_gram46_run64_eq))

def box19941_29_gram46 : Tree 12 := .close 80 0x8096908690768675976586946094908487b36052653263b140b1b7a1753164b061b08490b680b640324075ba649890768675976550b4869487b371b3b0734253954353626052653242b160b140b1b7a19781b671854190318031703184b064b0b2403240649886756375617550b491a4869493849184a97497b387b384b381b371b3b0734253b65261526052653243b142b160b1b671b251502164b032402130
private theorem box19941_29_gram46_checked : box19941_29_gram46.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram44_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram46_run (by decide +kernel)

def box19941_29_gram44 : Tree 12 := .split 95 0x6375617542532153b65261526052653242b160b1b671b2515021324021306375b6526152653242b1324021306375653242b1b251b94184b0324021306375617591844253653242b18541803184b0324021306375817342532153653242b1b25180313240213075ba6375653240b1b7a1637587b371b38173b0734253653274b132406375653263b142b140b1b7a1b671b25161b075ba617575b495a4a97487b375b371b3b0734253a5b174b170b1b7a1b67174ba71baa1b491b454b143b1 3 11 (-136203488554299) box19941_29_gram45 box19941_29_gram46
private theorem box19941_29_gram44_checked : box19941_29_gram44.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram40_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram44_run box19941_29_gram44_left_eq box19941_29_gram44_right_eq box19941_29_gram45_checked box19941_29_gram46_checked

def box19941_29_gram40 : Tree 12 := .split 6 0x803143b081b3b652b731b031 4 11 (63077555366089) box19941_29_gram41 box19941_29_gram44
private theorem box19941_29_gram40_checked : box19941_29_gram40.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram39_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram40_run box19941_29_gram40_left_eq box19941_29_gram40_right_eq box19941_29_gram41_checked box19941_29_gram44_checked

private def box19941_29_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram39_right.bind (run row19941Orientation.signs 11 0x657161b040b1b03163b8b0737081b67181b3b652b731))).map Grid.toRows)
private def box19941_29_gram47_run0 : Option (Grid 12) := box19941_29_gram47_run0Rows.map Grid.ofRows
private theorem box19941_29_gram47_run0_eq : (box19941_29_gram39_right.bind (run row19941Orientation.signs 11 0x657161b040b1b03163b8b0737081b67181b3b652b731)) = box19941_29_gram47_run0 := by decide +kernel

private theorem box19941_29_gram47_run : box19941_29_gram39_right.bind (run row19941Orientation.signs 11 0x657161b040b1b03163b8b0737081b67181b3b652b731) = box19941_29_gram47_run0 :=
  box19941_29_gram47_run0_eq

private def box19941_29_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram47_run0 0 0 4 11 (63077555366089) false).map Grid.toRows)
private def box19941_29_gram47_left : Option (Grid 12) := box19941_29_gram47_leftRows.map Grid.ofRows
private theorem box19941_29_gram47_left_eq : splitChild? row19941Orientation.signs box19941_29_gram47_run0 0 0 4 11 (63077555366089) false = box19941_29_gram47_left := by decide +kernel

private def box19941_29_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram47_run0 0 0 4 11 (63077555366089) true).map Grid.toRows)
private def box19941_29_gram47_right : Option (Grid 12) := box19941_29_gram47_rightRows.map Grid.ofRows
private theorem box19941_29_gram47_right_eq : splitChild? row19941Orientation.signs box19941_29_gram47_run0 0 0 4 11 (63077555366089) true = box19941_29_gram47_right := by decide +kernel

private def box19941_29_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram47_left.bind (run row19941Orientation.signs 32 0x9243b652321042b5b26561b421536532b6716351b25164b061b0213032102153b671904161b02130321091842153605250b1534184b071baa1b450b4653254b143b140b143b0))).map Grid.toRows)
private def box19941_29_gram48_run0 : Option (Grid 12) := box19941_29_gram48_run0Rows.map Grid.ofRows
private theorem box19941_29_gram48_run0_eq : (box19941_29_gram47_left.bind (run row19941Orientation.signs 32 0x9243b652321042b5b26561b421536532b6716351b25164b061b0213032102153b671904161b02130321091842153605250b1534184b071baa1b450b4653254b143b140b143b0)) = box19941_29_gram48_run0 := by decide +kernel

private def box19941_29_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram48_run0.bind (run row19941Orientation.signs 3 0x9243b6523210))).map Grid.toRows)
private def box19941_29_gram48_run32 : Option (Grid 12) := box19941_29_gram48_run32Rows.map Grid.ofRows
private theorem box19941_29_gram48_run32_eq : (box19941_29_gram48_run0.bind (run row19941Orientation.signs 3 0x9243b6523210)) = box19941_29_gram48_run32 := by decide +kernel

private theorem box19941_29_gram48_run : box19941_29_gram47_left.bind (run row19941Orientation.signs 35 0x9243b652321042b5b26561b421536532b6716351b25164b061b0213032102153b671904161b02130321091842153605250b1534184b071baa1b450b4653254b143b140b143b0) = box19941_29_gram48_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x9243b652321042b5b26561b421536532b6716351b25164b061b0213032102153b671904161b02130321091842153605250b1534184b071baa1b450b4653254b143b140b143b0 box19941_29_gram48_run0_eq (box19941_29_gram48_run32_eq)

private def box19941_29_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram48_run32 0 0 1 11 (46202340014964) false).map Grid.toRows)
private def box19941_29_gram48_left : Option (Grid 12) := box19941_29_gram48_leftRows.map Grid.ofRows
private theorem box19941_29_gram48_left_eq : splitChild? row19941Orientation.signs box19941_29_gram48_run32 0 0 1 11 (46202340014964) false = box19941_29_gram48_left := by decide +kernel

private def box19941_29_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram48_run32 0 0 1 11 (46202340014964) true).map Grid.toRows)
private def box19941_29_gram48_right : Option (Grid 12) := box19941_29_gram48_rightRows.map Grid.ofRows
private theorem box19941_29_gram48_right_eq : splitChild? row19941Orientation.signs box19941_29_gram48_run32 0 0 1 11 (46202340014964) true = box19941_29_gram48_right := by decide +kernel

private def box19941_29_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram48_left.bind (run row19941Orientation.signs 27 0x409890b6b98660b4869486b364b163b1b67184b061b0b64071baa1b49062b6526052653260b150b140b1b6716351b251b731b03161b0))).map Grid.toRows)
private def box19941_29_gram49_run0 : Option (Grid 12) := box19941_29_gram49_run0Rows.map Grid.ofRows
private theorem box19941_29_gram49_run0_eq : (box19941_29_gram48_left.bind (run row19941Orientation.signs 27 0x409890b6b98660b4869486b364b163b1b67184b061b0b64071baa1b49062b6526052653260b150b140b1b6716351b251b731b03161b0)) = box19941_29_gram49_run0 := by decide +kernel

private theorem box19941_29_gram49_run : box19941_29_gram48_left.bind (run row19941Orientation.signs 27 0x409890b6b98660b4869486b364b163b1b67184b061b0b64071baa1b49062b6526052653260b150b140b1b6716351b251b731b03161b0) = box19941_29_gram49_run0 :=
  box19941_29_gram49_run0_eq

def box19941_29_gram49 : Tree 12 := .close 27 0x409890b6b98660b4869486b364b163b1b67184b061b0b64071baa1b49062b6526052653260b150b140b1b6716351b251b731b03161b0
private theorem box19941_29_gram49_checked : box19941_29_gram49.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram48_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram49_run (by decide +kernel)

private def box19941_29_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram48_right.bind (run row19941Orientation.signs 32 0x908686948094609486b3b683904390626052653263b160b19031803184b064b061b0b680b64093b861b48694918481b3924380436052653264b1b671635184b081b061b0b940324071ba42b5b26561b49062b6526052653254b163b143b160b150b140b1b671b251b731b03161b02130))).map Grid.toRows)
private def box19941_29_gram50_run0 : Option (Grid 12) := box19941_29_gram50_run0Rows.map Grid.ofRows
private theorem box19941_29_gram50_run0_eq : (box19941_29_gram48_right.bind (run row19941Orientation.signs 32 0x908686948094609486b3b683904390626052653263b160b19031803184b064b061b0b680b64093b861b48694918481b3924380436052653264b1b671635184b081b061b0b940324071ba42b5b26561b49062b6526052653254b163b143b160b150b140b1b671b251b731b03161b02130)) = box19941_29_gram50_run0 := by decide +kernel

private def box19941_29_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram50_run0.bind (run row19941Orientation.signs 24 0x908686948094609486b3b683904390626052653263b160b19031803184b064b061b0b680b64093b861b48694918481b3))).map Grid.toRows)
private def box19941_29_gram50_run32 : Option (Grid 12) := box19941_29_gram50_run32Rows.map Grid.ofRows
private theorem box19941_29_gram50_run32_eq : (box19941_29_gram50_run0.bind (run row19941Orientation.signs 24 0x908686948094609486b3b683904390626052653263b160b19031803184b064b061b0b680b64093b861b48694918481b3)) = box19941_29_gram50_run32 := by decide +kernel

private theorem box19941_29_gram50_run : box19941_29_gram48_right.bind (run row19941Orientation.signs 56 0x908686948094609486b3b683904390626052653263b160b19031803184b064b061b0b680b64093b861b48694918481b3924380436052653264b1b671635184b081b061b0b940324071ba42b5b26561b49062b6526052653254b163b143b160b150b140b1b671b251b731b03161b02130) = box19941_29_gram50_run32 :=
  run_from_eq row19941Orientation.signs 32 24 0x908686948094609486b3b683904390626052653263b160b19031803184b064b061b0b680b64093b861b48694918481b3924380436052653264b1b671635184b081b061b0b940324071ba42b5b26561b49062b6526052653254b163b143b160b150b140b1b671b251b731b03161b02130 box19941_29_gram50_run0_eq (box19941_29_gram50_run32_eq)

def box19941_29_gram50 : Tree 12 := .close 56 0x908686948094609486b3b683904390626052653263b160b19031803184b064b061b0b680b64093b861b48694918481b3924380436052653264b1b671635184b081b061b0b940324071ba42b5b26561b49062b6526052653254b163b143b160b150b140b1b671b251b731b03161b02130
private theorem box19941_29_gram50_checked : box19941_29_gram50.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram48_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram50_run (by decide +kernel)

def box19941_29_gram48 : Tree 12 := .split 35 0x9243b652321042b5b26561b421536532b6716351b25164b061b0213032102153b671904161b02130321091842153605250b1534184b071baa1b450b4653254b143b140b143b0 1 11 (46202340014964) box19941_29_gram49 box19941_29_gram50
private theorem box19941_29_gram48_checked : box19941_29_gram48.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram47_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram48_run box19941_29_gram48_left_eq box19941_29_gram48_right_eq box19941_29_gram49_checked box19941_29_gram50_checked

private def box19941_29_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram47_right.bind (run row19941Orientation.signs 13 0xa47174baa17474b1b7a1b731b7a4743174ba71baa1b443b143b0))).map Grid.toRows)
private def box19941_29_gram51_run0 : Option (Grid 12) := box19941_29_gram51_run0Rows.map Grid.ofRows
private theorem box19941_29_gram51_run0_eq : (box19941_29_gram47_right.bind (run row19941Orientation.signs 13 0xa47174baa17474b1b7a1b731b7a4743174ba71baa1b443b143b0)) = box19941_29_gram51_run0 := by decide +kernel

private theorem box19941_29_gram51_run : box19941_29_gram47_right.bind (run row19941Orientation.signs 13 0xa47174baa17474b1b7a1b731b7a4743174ba71baa1b443b143b0) = box19941_29_gram51_run0 :=
  box19941_29_gram51_run0_eq

def box19941_29_gram51 : Tree 12 := .close 13 0xa47174baa17474b1b7a1b731b7a4743174ba71baa1b443b143b0
private theorem box19941_29_gram51_checked : box19941_29_gram51.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram47_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram51_run (by decide +kernel)

def box19941_29_gram47 : Tree 12 := .split 11 0x657161b040b1b03163b8b0737081b67181b3b652b731 4 11 (63077555366089) box19941_29_gram48 box19941_29_gram51
private theorem box19941_29_gram47_checked : box19941_29_gram47.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram39_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram47_run box19941_29_gram47_left_eq box19941_29_gram47_right_eq box19941_29_gram48_checked box19941_29_gram51_checked

def box19941_29_gram39 : Tree 12 := .split 3 0x817393b887b3 1 11 (40577268231256) box19941_29_gram40 box19941_29_gram47
theorem box19941_29_gram39_checked : box19941_29_gram39.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram38_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram39_run box19941_29_gram39_left_eq box19941_29_gram39_right_eq box19941_29_gram40_checked box19941_29_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
