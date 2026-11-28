module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.Bounds

/-! # Gram checks for row 19941 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_31_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram42_right.bind (run row19941Orientation.signs 6 0x4351a1b4b65254b1b051b731))).map Grid.toRows)
private def box19941_31_gram58_run0 : Option (Grid 12) := box19941_31_gram58_run0Rows.map Grid.ofRows
private theorem box19941_31_gram58_run0_eq : (box19941_31_gram42_right.bind (run row19941Orientation.signs 6 0x4351a1b4b65254b1b051b731)) = box19941_31_gram58_run0 := by decide +kernel

private theorem box19941_31_gram58_run : box19941_31_gram42_right.bind (run row19941Orientation.signs 6 0x4351a1b4b65254b1b051b731) = box19941_31_gram58_run0 :=
  box19941_31_gram58_run0_eq

private def box19941_31_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram58_run0 0 0 3 11 (-131267027983806) false).map Grid.toRows)
private def box19941_31_gram58_left : Option (Grid 12) := box19941_31_gram58_leftRows.map Grid.ofRows
private theorem box19941_31_gram58_left_eq : splitChild? row19941Orientation.signs box19941_31_gram58_run0 0 0 3 11 (-131267027983806) false = box19941_31_gram58_left := by decide +kernel

private def box19941_31_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram58_run0 0 0 3 11 (-131267027983806) true).map Grid.toRows)
private def box19941_31_gram58_right : Option (Grid 12) := box19941_31_gram58_rightRows.map Grid.ofRows
private theorem box19941_31_gram58_right_eq : splitChild? row19941Orientation.signs box19941_31_gram58_run0 0 0 3 11 (-131267027983806) true = box19941_31_gram58_right := by decide +kernel

private def box19941_31_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram58_left.bind (run row19941Orientation.signs 13 0xb031b07370b1b07365b2708171ba93b887b381b3b671b731b031))).map Grid.toRows)
private def box19941_31_gram59_run0 : Option (Grid 12) := box19941_31_gram59_run0Rows.map Grid.ofRows
private theorem box19941_31_gram59_run0_eq : (box19941_31_gram58_left.bind (run row19941Orientation.signs 13 0xb031b07370b1b07365b2708171ba93b887b381b3b671b731b031)) = box19941_31_gram59_run0 := by decide +kernel

private theorem box19941_31_gram59_run : box19941_31_gram58_left.bind (run row19941Orientation.signs 13 0xb031b07370b1b07365b2708171ba93b887b381b3b671b731b031) = box19941_31_gram59_run0 :=
  box19941_31_gram59_run0_eq

private def box19941_31_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram59_run0 0 0 4 11 (64039745413261) false).map Grid.toRows)
private def box19941_31_gram59_left : Option (Grid 12) := box19941_31_gram59_leftRows.map Grid.ofRows
private theorem box19941_31_gram59_left_eq : splitChild? row19941Orientation.signs box19941_31_gram59_run0 0 0 4 11 (64039745413261) false = box19941_31_gram59_left := by decide +kernel

private def box19941_31_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram59_run0 0 0 4 11 (64039745413261) true).map Grid.toRows)
private def box19941_31_gram59_right : Option (Grid 12) := box19941_31_gram59_rightRows.map Grid.ofRows
private theorem box19941_31_gram59_right_eq : splitChild? row19941Orientation.signs box19941_31_gram59_run0 0 0 4 11 (64039745413261) true = box19941_31_gram59_right := by decide +kernel

private def box19941_31_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram59_left.bind (run row19941Orientation.signs 9 0x61b0605271baa1b450b454b140b1b67161b0))).map Grid.toRows)
private def box19941_31_gram60_run0 : Option (Grid 12) := box19941_31_gram60_run0Rows.map Grid.ofRows
private theorem box19941_31_gram60_run0_eq : (box19941_31_gram59_left.bind (run row19941Orientation.signs 9 0x61b0605271baa1b450b454b140b1b67161b0)) = box19941_31_gram60_run0 := by decide +kernel

private theorem box19941_31_gram60_run : box19941_31_gram59_left.bind (run row19941Orientation.signs 9 0x61b0605271baa1b450b454b140b1b67161b0) = box19941_31_gram60_run0 :=
  box19941_31_gram60_run0_eq

private def box19941_31_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram60_run0 0 0 1 11 (47232924770625) false).map Grid.toRows)
private def box19941_31_gram60_left : Option (Grid 12) := box19941_31_gram60_leftRows.map Grid.ofRows
private theorem box19941_31_gram60_left_eq : splitChild? row19941Orientation.signs box19941_31_gram60_run0 0 0 1 11 (47232924770625) false = box19941_31_gram60_left := by decide +kernel

private def box19941_31_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram60_run0 0 0 1 11 (47232924770625) true).map Grid.toRows)
private def box19941_31_gram60_right : Option (Grid 12) := box19941_31_gram60_rightRows.map Grid.ofRows
private theorem box19941_31_gram60_right_eq : splitChild? row19941Orientation.signs box19941_31_gram60_run0 0 0 1 11 (47232924770625) true = box19941_31_gram60_right := by decide +kernel

private def box19941_31_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram60_left.bind (run row19941Orientation.signs 29 0x64988496869486b363b1b67184b064b061b0b64060b460526532b671635164b061b0b6526052653263b153b150b140b1b671b251b731b03161b0))).map Grid.toRows)
private def box19941_31_gram61_run0 : Option (Grid 12) := box19941_31_gram61_run0Rows.map Grid.ofRows
private theorem box19941_31_gram61_run0_eq : (box19941_31_gram60_left.bind (run row19941Orientation.signs 29 0x64988496869486b363b1b67184b064b061b0b64060b460526532b671635164b061b0b6526052653263b153b150b140b1b671b251b731b03161b0)) = box19941_31_gram61_run0 := by decide +kernel

private theorem box19941_31_gram61_run : box19941_31_gram60_left.bind (run row19941Orientation.signs 29 0x64988496869486b363b1b67184b064b061b0b64060b460526532b671635164b061b0b6526052653263b153b150b140b1b671b251b731b03161b0) = box19941_31_gram61_run0 :=
  box19941_31_gram61_run0_eq

def box19941_31_gram61 : Tree 12 := .close 29 0x64988496869486b363b1b67184b064b061b0b64060b460526532b671635164b061b0b6526052653263b153b150b140b1b671b251b731b03161b0
private theorem box19941_31_gram61_checked : box19941_31_gram61.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram60_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram61_run (by decide +kernel)

private def box19941_31_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram60_right.bind (run row19941Orientation.signs 32 0x4390934093b89084906260b1b67161b08490b94061b492439062b65264b160b1b671b251904161b02130321042b521b5b26561b491849243b6526052653243b1b6716351b25184b064b081b061b021304310321071ba42b5b26581b321536052653254b163b153b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_31_gram62_run0 : Option (Grid 12) := box19941_31_gram62_run0Rows.map Grid.ofRows
private theorem box19941_31_gram62_run0_eq : (box19941_31_gram60_right.bind (run row19941Orientation.signs 32 0x4390934093b89084906260b1b67161b08490b94061b492439062b65264b160b1b671b251904161b02130321042b521b5b26561b491849243b6526052653243b1b6716351b25184b064b081b061b021304310321071ba42b5b26581b321536052653254b163b153b150b140b1b671b251b731b031)) = box19941_31_gram62_run0 := by decide +kernel

private def box19941_31_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram62_run0.bind (run row19941Orientation.signs 26 0x4390934093b89084906260b1b67161b08490b94061b492439062b65264b160b1b671b251904161b02130321042b521b5b26561b4))).map Grid.toRows)
private def box19941_31_gram62_run32 : Option (Grid 12) := box19941_31_gram62_run32Rows.map Grid.ofRows
private theorem box19941_31_gram62_run32_eq : (box19941_31_gram62_run0.bind (run row19941Orientation.signs 26 0x4390934093b89084906260b1b67161b08490b94061b492439062b65264b160b1b671b251904161b02130321042b521b5b26561b4)) = box19941_31_gram62_run32 := by decide +kernel

private theorem box19941_31_gram62_run : box19941_31_gram60_right.bind (run row19941Orientation.signs 58 0x4390934093b89084906260b1b67161b08490b94061b492439062b65264b160b1b671b251904161b02130321042b521b5b26561b491849243b6526052653243b1b6716351b25184b064b081b061b021304310321071ba42b5b26581b321536052653254b163b153b150b140b1b671b251b731b031) = box19941_31_gram62_run32 :=
  run_from_eq row19941Orientation.signs 32 26 0x4390934093b89084906260b1b67161b08490b94061b492439062b65264b160b1b671b251904161b02130321042b521b5b26561b491849243b6526052653243b1b6716351b25184b064b081b061b021304310321071ba42b5b26581b321536052653254b163b153b150b140b1b671b251b731b031 box19941_31_gram62_run0_eq (box19941_31_gram62_run32_eq)

def box19941_31_gram62 : Tree 12 := .close 58 0x4390934093b89084906260b1b67161b08490b94061b492439062b65264b160b1b671b251904161b02130321042b521b5b26561b491849243b6526052653243b1b6716351b25184b064b081b061b021304310321071ba42b5b26581b321536052653254b163b153b150b140b1b671b251b731b031
private theorem box19941_31_gram62_checked : box19941_31_gram62.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram60_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram62_run (by decide +kernel)

def box19941_31_gram60 : Tree 12 := .split 9 0x61b0605271baa1b450b454b140b1b67161b0 1 11 (47232924770625) box19941_31_gram61 box19941_31_gram62
private theorem box19941_31_gram60_checked : box19941_31_gram60.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram59_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram60_run box19941_31_gram60_left_eq box19941_31_gram60_right_eq box19941_31_gram61_checked box19941_31_gram62_checked

private def box19941_31_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram59_right.bind (run row19941Orientation.signs 2 0x71baa1b4))).map Grid.toRows)
private def box19941_31_gram63_run0 : Option (Grid 12) := box19941_31_gram63_run0Rows.map Grid.ofRows
private theorem box19941_31_gram63_run0_eq : (box19941_31_gram59_right.bind (run row19941Orientation.signs 2 0x71baa1b4)) = box19941_31_gram63_run0 := by decide +kernel

private theorem box19941_31_gram63_run : box19941_31_gram59_right.bind (run row19941Orientation.signs 2 0x71baa1b4) = box19941_31_gram63_run0 :=
  box19941_31_gram63_run0_eq

private def box19941_31_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram63_run0 0 0 1 11 (47232924770625) false).map Grid.toRows)
private def box19941_31_gram63_left : Option (Grid 12) := box19941_31_gram63_leftRows.map Grid.ofRows
private theorem box19941_31_gram63_left_eq : splitChild? row19941Orientation.signs box19941_31_gram63_run0 0 0 1 11 (47232924770625) false = box19941_31_gram63_left := by decide +kernel

private def box19941_31_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram63_run0 0 0 1 11 (47232924770625) true).map Grid.toRows)
private def box19941_31_gram63_right : Option (Grid 12) := box19941_31_gram63_rightRows.map Grid.ofRows
private theorem box19941_31_gram63_right_eq : splitChild? row19941Orientation.signs box19941_31_gram63_run0 0 0 1 11 (47232924770625) true = box19941_31_gram63_right := by decide +kernel

private def box19941_31_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram63_left.bind (run row19941Orientation.signs 7 0xb74174ba71baa1b474b1b7a1b731))).map Grid.toRows)
private def box19941_31_gram64_run0 : Option (Grid 12) := box19941_31_gram64_run0Rows.map Grid.ofRows
private theorem box19941_31_gram64_run0_eq : (box19941_31_gram63_left.bind (run row19941Orientation.signs 7 0xb74174ba71baa1b474b1b7a1b731)) = box19941_31_gram64_run0 := by decide +kernel

private theorem box19941_31_gram64_run : box19941_31_gram63_left.bind (run row19941Orientation.signs 7 0xb74174ba71baa1b474b1b7a1b731) = box19941_31_gram64_run0 :=
  box19941_31_gram64_run0_eq

def box19941_31_gram64 : Tree 12 := .close 7 0xb74174ba71baa1b474b1b7a1b731
private theorem box19941_31_gram64_checked : box19941_31_gram64.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram63_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram64_run (by decide +kernel)

private def box19941_31_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram63_right.bind (run row19941Orientation.signs 8 0xb7a1b741b73174ba71bab1a774b1b731))).map Grid.toRows)
private def box19941_31_gram65_run0 : Option (Grid 12) := box19941_31_gram65_run0Rows.map Grid.ofRows
private theorem box19941_31_gram65_run0_eq : (box19941_31_gram63_right.bind (run row19941Orientation.signs 8 0xb7a1b741b73174ba71bab1a774b1b731)) = box19941_31_gram65_run0 := by decide +kernel

private theorem box19941_31_gram65_run : box19941_31_gram63_right.bind (run row19941Orientation.signs 8 0xb7a1b741b73174ba71bab1a774b1b731) = box19941_31_gram65_run0 :=
  box19941_31_gram65_run0_eq

def box19941_31_gram65 : Tree 12 := .close 8 0xb7a1b741b73174ba71bab1a774b1b731
private theorem box19941_31_gram65_checked : box19941_31_gram65.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram63_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram65_run (by decide +kernel)

def box19941_31_gram63 : Tree 12 := .split 2 0x71baa1b4 1 11 (47232924770625) box19941_31_gram64 box19941_31_gram65
private theorem box19941_31_gram63_checked : box19941_31_gram63.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram59_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram63_run box19941_31_gram63_left_eq box19941_31_gram63_right_eq box19941_31_gram64_checked box19941_31_gram65_checked

def box19941_31_gram59 : Tree 12 := .split 13 0xb031b07370b1b07365b2708171ba93b887b381b3b671b731b031 4 11 (64039745413261) box19941_31_gram60 box19941_31_gram63
private theorem box19941_31_gram59_checked : box19941_31_gram59.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram58_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram59_run box19941_31_gram59_left_eq box19941_31_gram59_right_eq box19941_31_gram60_checked box19941_31_gram63_checked

private def box19941_31_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram58_right.bind (run row19941Orientation.signs 32 0x615321536052653260b1b671635161b021303210615321536052653260b1b671635161b02130321061532153b6526052653260b1b6716351b25161b0213032106153215360526532b671635161b0213032106052653250b1b6716351503161b021536052653253416531803161b081b3605243b1b671657143b081b050b440b1b031))).map Grid.toRows)
private def box19941_31_gram66_run0 : Option (Grid 12) := box19941_31_gram66_run0Rows.map Grid.ofRows
private theorem box19941_31_gram66_run0_eq : (box19941_31_gram58_right.bind (run row19941Orientation.signs 32 0x615321536052653260b1b671635161b021303210615321536052653260b1b671635161b02130321061532153b6526052653260b1b6716351b25161b0213032106153215360526532b671635161b0213032106052653250b1b6716351503161b021536052653253416531803161b081b3605243b1b671657143b081b050b440b1b031)) = box19941_31_gram66_run0 := by decide +kernel

private def box19941_31_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram66_run0.bind (run row19941Orientation.signs 32 0x615321536052653260b1b671635161b021303210615321536052653260b1b671635161b02130321061532153b6526052653260b1b6716351b25161b0213032106153))).map Grid.toRows)
private def box19941_31_gram66_run32 : Option (Grid 12) := box19941_31_gram66_run32Rows.map Grid.ofRows
private theorem box19941_31_gram66_run32_eq : (box19941_31_gram66_run0.bind (run row19941Orientation.signs 32 0x615321536052653260b1b671635161b021303210615321536052653260b1b671635161b02130321061532153b6526052653260b1b6716351b25161b0213032106153)) = box19941_31_gram66_run32 := by decide +kernel

private def box19941_31_gram66_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram66_run32.bind (run row19941Orientation.signs 1 0x6153))).map Grid.toRows)
private def box19941_31_gram66_run64 : Option (Grid 12) := box19941_31_gram66_run64Rows.map Grid.ofRows
private theorem box19941_31_gram66_run64_eq : (box19941_31_gram66_run32.bind (run row19941Orientation.signs 1 0x6153)) = box19941_31_gram66_run64 := by decide +kernel

private theorem box19941_31_gram66_run : box19941_31_gram58_right.bind (run row19941Orientation.signs 65 0x615321536052653260b1b671635161b021303210615321536052653260b1b671635161b02130321061532153b6526052653260b1b6716351b25161b0213032106153215360526532b671635161b0213032106052653250b1b6716351503161b021536052653253416531803161b081b3605243b1b671657143b081b050b440b1b031) = box19941_31_gram66_run64 :=
  run_from_eq row19941Orientation.signs 32 33 0x615321536052653260b1b671635161b021303210615321536052653260b1b671635161b02130321061532153b6526052653260b1b6716351b25161b0213032106153215360526532b671635161b0213032106052653250b1b6716351503161b021536052653253416531803161b081b3605243b1b671657143b081b050b440b1b031 box19941_31_gram66_run0_eq (run_from_eq row19941Orientation.signs 32 1 0x615321536052653260b1b671635161b021303210615321536052653260b1b671635161b02130321061532153b6526052653260b1b6716351b25161b0213032106153 box19941_31_gram66_run32_eq (box19941_31_gram66_run64_eq))

private def box19941_31_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram66_run64 0 0 4 11 (64039745413261) false).map Grid.toRows)
private def box19941_31_gram66_left : Option (Grid 12) := box19941_31_gram66_leftRows.map Grid.ofRows
private theorem box19941_31_gram66_left_eq : splitChild? row19941Orientation.signs box19941_31_gram66_run64 0 0 4 11 (64039745413261) false = box19941_31_gram66_left := by decide +kernel

private def box19941_31_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram66_run64 0 0 4 11 (64039745413261) true).map Grid.toRows)
private def box19941_31_gram66_right : Option (Grid 12) := box19941_31_gram66_rightRows.map Grid.ofRows
private theorem box19941_31_gram66_right_eq : splitChild? row19941Orientation.signs box19941_31_gram66_run64 0 0 4 11 (64039745413261) true = box19941_31_gram66_right := by decide +kernel

private def box19941_31_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram66_left.bind (run row19941Orientation.signs 32 0x5410409880949083906250626052653260b150b140b1b6516351b05161b0b6803240429661b48694924350626052653264b160b1b651635161b0b680321093b842b5b26561b48694425321536052653264b160b1b651635161b0b680b9402130321061b4869421539062b6526052653264b160b16351b25161b0b6802130321061b4869421539243b6526052653260b16351b251904164b061b0b6802130321086949384918484b3425361532153b6526052653260b163514351b251534184b064b061b0b6802130321042b5869484b32153b6526052653254b143b160b140b1b6716351b25184b064b061b021303210))).map Grid.toRows)
private def box19941_31_gram67_run0 : Option (Grid 12) := box19941_31_gram67_run0Rows.map Grid.ofRows
private theorem box19941_31_gram67_run0_eq : (box19941_31_gram66_left.bind (run row19941Orientation.signs 32 0x5410409880949083906250626052653260b150b140b1b6516351b05161b0b6803240429661b48694924350626052653264b160b1b651635161b0b680321093b842b5b26561b48694425321536052653264b160b1b651635161b0b680b9402130321061b4869421539062b6526052653264b160b16351b25161b0b6802130321061b4869421539243b6526052653260b16351b251904164b061b0b6802130321086949384918484b3425361532153b6526052653260b163514351b251534184b064b061b0b6802130321042b5869484b32153b6526052653254b143b160b140b1b6716351b25184b064b061b021303210)) = box19941_31_gram67_run0 := by decide +kernel

private def box19941_31_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram67_run0.bind (run row19941Orientation.signs 32 0x5410409880949083906250626052653260b150b140b1b6516351b05161b0b6803240429661b48694924350626052653264b160b1b651635161b0b680321093b842b5b26561b48694425321536052653264b160b1b651635161b0b680b9402130321061b4869421539062b6526052653264b160b16351b25161b0b6802130321061b4869421539243b6526052653260b16351b251904164b061b0b6802130321086949384918484b3425361532153b652))).map Grid.toRows)
private def box19941_31_gram67_run32 : Option (Grid 12) := box19941_31_gram67_run32Rows.map Grid.ofRows
private theorem box19941_31_gram67_run32_eq : (box19941_31_gram67_run0.bind (run row19941Orientation.signs 32 0x5410409880949083906250626052653260b150b140b1b6516351b05161b0b6803240429661b48694924350626052653264b160b1b651635161b0b680321093b842b5b26561b48694425321536052653264b160b1b651635161b0b680b9402130321061b4869421539062b6526052653264b160b16351b25161b0b6802130321061b4869421539243b6526052653260b16351b251904164b061b0b6802130321086949384918484b3425361532153b652)) = box19941_31_gram67_run32 := by decide +kernel

private def box19941_31_gram67_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram67_run32.bind (run row19941Orientation.signs 32 0x5410409880949083906250626052653260b150b140b1b6516351b05161b0b6803240429661b48694924350626052653264b160b1b651635161b0b680321093b842b5b26561b48694425321536052653264b160b1b651635161b0b680b9402130321061b4869421539062b65260526532))).map Grid.toRows)
private def box19941_31_gram67_run64 : Option (Grid 12) := box19941_31_gram67_run64Rows.map Grid.ofRows
private theorem box19941_31_gram67_run64_eq : (box19941_31_gram67_run32.bind (run row19941Orientation.signs 32 0x5410409880949083906250626052653260b150b140b1b6516351b05161b0b6803240429661b48694924350626052653264b160b1b651635161b0b680321093b842b5b26561b48694425321536052653264b160b1b651635161b0b680b9402130321061b4869421539062b65260526532)) = box19941_31_gram67_run64 := by decide +kernel

private def box19941_31_gram67_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram67_run64.bind (run row19941Orientation.signs 24 0x5410409880949083906250626052653260b150b140b1b6516351b05161b0b6803240429661b486949243506260526532))).map Grid.toRows)
private def box19941_31_gram67_run96 : Option (Grid 12) := box19941_31_gram67_run96Rows.map Grid.ofRows
private theorem box19941_31_gram67_run96_eq : (box19941_31_gram67_run64.bind (run row19941Orientation.signs 24 0x5410409880949083906250626052653260b150b140b1b6516351b05161b0b6803240429661b486949243506260526532)) = box19941_31_gram67_run96 := by decide +kernel

private theorem box19941_31_gram67_run : box19941_31_gram66_left.bind (run row19941Orientation.signs 120 0x5410409880949083906250626052653260b150b140b1b6516351b05161b0b6803240429661b48694924350626052653264b160b1b651635161b0b680321093b842b5b26561b48694425321536052653264b160b1b651635161b0b680b9402130321061b4869421539062b6526052653264b160b16351b25161b0b6802130321061b4869421539243b6526052653260b16351b251904164b061b0b6802130321086949384918484b3425361532153b6526052653260b163514351b251534184b064b061b0b6802130321042b5869484b32153b6526052653254b143b160b140b1b6716351b25184b064b061b021303210) = box19941_31_gram67_run96 :=
  run_from_eq row19941Orientation.signs 32 88 0x5410409880949083906250626052653260b150b140b1b6516351b05161b0b6803240429661b48694924350626052653264b160b1b651635161b0b680321093b842b5b26561b48694425321536052653264b160b1b651635161b0b680b9402130321061b4869421539062b6526052653264b160b16351b25161b0b6802130321061b4869421539243b6526052653260b16351b251904164b061b0b6802130321086949384918484b3425361532153b6526052653260b163514351b251534184b064b061b0b6802130321042b5869484b32153b6526052653254b143b160b140b1b6716351b25184b064b061b021303210 box19941_31_gram67_run0_eq (run_from_eq row19941Orientation.signs 32 56 0x5410409880949083906250626052653260b150b140b1b6516351b05161b0b6803240429661b48694924350626052653264b160b1b651635161b0b680321093b842b5b26561b48694425321536052653264b160b1b651635161b0b680b9402130321061b4869421539062b6526052653264b160b16351b25161b0b6802130321061b4869421539243b6526052653260b16351b251904164b061b0b6802130321086949384918484b3425361532153b652 box19941_31_gram67_run32_eq (run_from_eq row19941Orientation.signs 32 24 0x5410409880949083906250626052653260b150b140b1b6516351b05161b0b6803240429661b48694924350626052653264b160b1b651635161b0b680321093b842b5b26561b48694425321536052653264b160b1b651635161b0b680b9402130321061b4869421539062b65260526532 box19941_31_gram67_run64_eq (box19941_31_gram67_run96_eq)))

def box19941_31_gram67 : Tree 12 := .close 120 0x5410409880949083906250626052653260b150b140b1b6516351b05161b0b6803240429661b48694924350626052653264b160b1b651635161b0b680321093b842b5b26561b48694425321536052653264b160b1b651635161b0b680b9402130321061b4869421539062b6526052653264b160b16351b25161b0b6802130321061b4869421539243b6526052653260b16351b251904164b061b0b6802130321086949384918484b3425361532153b6526052653260b163514351b251534184b064b061b0b6802130321042b5869484b32153b6526052653254b143b160b140b1b6716351b25184b064b061b021303210
private theorem box19941_31_gram67_checked : box19941_31_gram67.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram66_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram67_run (by decide +kernel)

private def box19941_31_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram66_right.bind (run row19941Orientation.signs 27 0x21303210615321536052653260b1b671635161b0213032106153215360b1b671534161b071baa1b46052653243b160b1b671635161b0))).map Grid.toRows)
private def box19941_31_gram68_run0 : Option (Grid 12) := box19941_31_gram68_run0Rows.map Grid.ofRows
private theorem box19941_31_gram68_run0_eq : (box19941_31_gram66_right.bind (run row19941Orientation.signs 27 0x21303210615321536052653260b1b671635161b0213032106153215360b1b671534161b071baa1b46052653243b160b1b671635161b0)) = box19941_31_gram68_run0 := by decide +kernel

private theorem box19941_31_gram68_run : box19941_31_gram66_right.bind (run row19941Orientation.signs 27 0x21303210615321536052653260b1b671635161b0213032106153215360b1b671534161b071baa1b46052653243b160b1b671635161b0) = box19941_31_gram68_run0 :=
  box19941_31_gram68_run0_eq

private def box19941_31_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram68_run0 0 0 1 11 (47232924770625) false).map Grid.toRows)
private def box19941_31_gram68_left : Option (Grid 12) := box19941_31_gram68_leftRows.map Grid.ofRows
private theorem box19941_31_gram68_left_eq : splitChild? row19941Orientation.signs box19941_31_gram68_run0 0 0 1 11 (47232924770625) false = box19941_31_gram68_left := by decide +kernel

private def box19941_31_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram68_run0 0 0 1 11 (47232924770625) true).map Grid.toRows)
private def box19941_31_gram68_right : Option (Grid 12) := box19941_31_gram68_rightRows.map Grid.ofRows
private theorem box19941_31_gram68_right_eq : splitChild? row19941Orientation.signs box19941_31_gram68_run0 0 0 1 11 (47232924770625) true = box19941_31_gram68_right := by decide +kernel

private def box19941_31_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram68_left.bind (run row19941Orientation.signs 31 0xb386869486b384b364b163b14351b63184b061b0b680b640869484b361536052653264b154b143b160b150b140b1b671b6516351b051b731b03161b03210))).map Grid.toRows)
private def box19941_31_gram69_run0 : Option (Grid 12) := box19941_31_gram69_run0Rows.map Grid.ofRows
private theorem box19941_31_gram69_run0_eq : (box19941_31_gram68_left.bind (run row19941Orientation.signs 31 0xb386869486b384b364b163b14351b63184b061b0b680b640869484b361536052653264b154b143b160b150b140b1b671b6516351b051b731b03161b03210)) = box19941_31_gram69_run0 := by decide +kernel

private theorem box19941_31_gram69_run : box19941_31_gram68_left.bind (run row19941Orientation.signs 31 0xb386869486b384b364b163b14351b63184b061b0b680b640869484b361536052653264b154b143b160b150b140b1b671b6516351b051b731b03161b03210) = box19941_31_gram69_run0 :=
  box19941_31_gram69_run0_eq

def box19941_31_gram69 : Tree 12 := .close 31 0xb386869486b384b364b163b14351b63184b061b0b680b640869484b361536052653264b154b143b160b150b140b1b671b6516351b051b731b03161b03210
private theorem box19941_31_gram69_checked : box19941_31_gram69.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram68_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram69_run (by decide +kernel)

private def box19941_31_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram68_right.bind (run row19941Orientation.signs 18 0x63b0b6806350b6406340869484b36053605264b153b143b150b140b1b671b051b731b031))).map Grid.toRows)
private def box19941_31_gram70_run0 : Option (Grid 12) := box19941_31_gram70_run0Rows.map Grid.ofRows
private theorem box19941_31_gram70_run0_eq : (box19941_31_gram68_right.bind (run row19941Orientation.signs 18 0x63b0b6806350b6406340869484b36053605264b153b143b150b140b1b671b051b731b031)) = box19941_31_gram70_run0 := by decide +kernel

private theorem box19941_31_gram70_run : box19941_31_gram68_right.bind (run row19941Orientation.signs 18 0x63b0b6806350b6406340869484b36053605264b153b143b150b140b1b671b051b731b031) = box19941_31_gram70_run0 :=
  box19941_31_gram70_run0_eq

def box19941_31_gram70 : Tree 12 := .close 18 0x63b0b6806350b6406340869484b36053605264b153b143b150b140b1b671b051b731b031
private theorem box19941_31_gram70_checked : box19941_31_gram70.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram68_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram70_run (by decide +kernel)

def box19941_31_gram68 : Tree 12 := .split 27 0x21303210615321536052653260b1b671635161b0213032106153215360b1b671534161b071baa1b46052653243b160b1b671635161b0 1 11 (47232924770625) box19941_31_gram69 box19941_31_gram70
private theorem box19941_31_gram68_checked : box19941_31_gram68.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram66_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram68_run box19941_31_gram68_left_eq box19941_31_gram68_right_eq box19941_31_gram69_checked box19941_31_gram70_checked

def box19941_31_gram66 : Tree 12 := .split 65 0x615321536052653260b1b671635161b021303210615321536052653260b1b671635161b02130321061532153b6526052653260b1b6716351b25161b0213032106153215360526532b671635161b0213032106052653250b1b6716351503161b021536052653253416531803161b081b3605243b1b671657143b081b050b440b1b031 4 11 (64039745413261) box19941_31_gram67 box19941_31_gram68
private theorem box19941_31_gram66_checked : box19941_31_gram66.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram58_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram66_run box19941_31_gram66_left_eq box19941_31_gram66_right_eq box19941_31_gram67_checked box19941_31_gram68_checked

def box19941_31_gram58 : Tree 12 := .split 6 0x4351a1b4b65254b1b051b731 3 11 (-131267027983806) box19941_31_gram59 box19941_31_gram66
theorem box19941_31_gram58_checked : box19941_31_gram58.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram42_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram58_run box19941_31_gram58_left_eq box19941_31_gram58_right_eq box19941_31_gram59_checked box19941_31_gram66_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
