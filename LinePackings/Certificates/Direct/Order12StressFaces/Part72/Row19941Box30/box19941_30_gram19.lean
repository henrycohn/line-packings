module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

/-! # Gram checks for row 19941 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_30_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram18_left.bind (run row19941Orientation.signs 2 0x42b554b1))).map Grid.toRows)
private def box19941_30_gram19_run0 : Option (Grid 12) := box19941_30_gram19_run0Rows.map Grid.ofRows
private theorem box19941_30_gram19_run0_eq : (box19941_30_gram18_left.bind (run row19941Orientation.signs 2 0x42b554b1)) = box19941_30_gram19_run0 := by decide +kernel

private theorem box19941_30_gram19_run : box19941_30_gram18_left.bind (run row19941Orientation.signs 2 0x42b554b1) = box19941_30_gram19_run0 :=
  box19941_30_gram19_run0_eq

private def box19941_30_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram19_run0 0 0 3 11 (-130922616308686) false).map Grid.toRows)
private def box19941_30_gram19_left : Option (Grid 12) := box19941_30_gram19_leftRows.map Grid.ofRows
private theorem box19941_30_gram19_left_eq : splitChild? row19941Orientation.signs box19941_30_gram19_run0 0 0 3 11 (-130922616308686) false = box19941_30_gram19_left := by decide +kernel

private def box19941_30_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram19_run0 0 0 3 11 (-130922616308686) true).map Grid.toRows)
private def box19941_30_gram19_right : Option (Grid 12) := box19941_30_gram19_rightRows.map Grid.ofRows
private theorem box19941_30_gram19_right_eq : splitChild? row19941Orientation.signs box19941_30_gram19_run0 0 0 3 11 (-130922616308686) true = box19941_30_gram19_right := by decide +kernel

private def box19941_30_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram19_left.bind (run row19941Orientation.signs 3 0x817393b887b3))).map Grid.toRows)
private def box19941_30_gram20_run0 : Option (Grid 12) := box19941_30_gram20_run0Rows.map Grid.ofRows
private theorem box19941_30_gram20_run0_eq : (box19941_30_gram19_left.bind (run row19941Orientation.signs 3 0x817393b887b3)) = box19941_30_gram20_run0 := by decide +kernel

private theorem box19941_30_gram20_run : box19941_30_gram19_left.bind (run row19941Orientation.signs 3 0x817393b887b3) = box19941_30_gram20_run0 :=
  box19941_30_gram20_run0_eq

private def box19941_30_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram20_run0 0 0 1 11 (41103732437500) false).map Grid.toRows)
private def box19941_30_gram20_left : Option (Grid 12) := box19941_30_gram20_leftRows.map Grid.ofRows
private theorem box19941_30_gram20_left_eq : splitChild? row19941Orientation.signs box19941_30_gram20_run0 0 0 1 11 (41103732437500) false = box19941_30_gram20_left := by decide +kernel

private def box19941_30_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram20_run0 0 0 1 11 (41103732437500) true).map Grid.toRows)
private def box19941_30_gram20_right : Option (Grid 12) := box19941_30_gram20_rightRows.map Grid.ofRows
private theorem box19941_30_gram20_right_eq : splitChild? row19941Orientation.signs box19941_30_gram20_run0 0 0 1 11 (41103732437500) true = box19941_30_gram20_right := by decide +kernel

private def box19941_30_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram20_left.bind (run row19941Orientation.signs 6 0x803143b081b340b1b731b031))).map Grid.toRows)
private def box19941_30_gram21_run0 : Option (Grid 12) := box19941_30_gram21_run0Rows.map Grid.ofRows
private theorem box19941_30_gram21_run0_eq : (box19941_30_gram20_left.bind (run row19941Orientation.signs 6 0x803143b081b340b1b731b031)) = box19941_30_gram21_run0 := by decide +kernel

private theorem box19941_30_gram21_run : box19941_30_gram20_left.bind (run row19941Orientation.signs 6 0x803143b081b340b1b731b031) = box19941_30_gram21_run0 :=
  box19941_30_gram21_run0_eq

private def box19941_30_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram21_run0 0 0 4 11 (41103732437500) false).map Grid.toRows)
private def box19941_30_gram21_left : Option (Grid 12) := box19941_30_gram21_leftRows.map Grid.ofRows
private theorem box19941_30_gram21_left_eq : splitChild? row19941Orientation.signs box19941_30_gram21_run0 0 0 4 11 (41103732437500) false = box19941_30_gram21_left := by decide +kernel

private def box19941_30_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram21_run0 0 0 4 11 (41103732437500) true).map Grid.toRows)
private def box19941_30_gram21_right : Option (Grid 12) := box19941_30_gram21_rightRows.map Grid.ofRows
private theorem box19941_30_gram21_right_eq : splitChild? row19941Orientation.signs box19941_30_gram21_run0 0 0 4 11 (41103732437500) true = box19941_30_gram21_right := by decide +kernel

private def box19941_30_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram21_left.bind (run row19941Orientation.signs 32 0x409880949062609492439043906242b160b1b671903161b02130321093b861b44253b9439243b6526052653263b142b1b671b25164b061b02130321093b860b442532153b943b67161b02130321093b82153b943b6526052b671b251534150b49384918484b054baa5b484b354b143b140b1))).map Grid.toRows)
private def box19941_30_gram22_run0 : Option (Grid 12) := box19941_30_gram22_run0Rows.map Grid.ofRows
private theorem box19941_30_gram22_run0_eq : (box19941_30_gram21_left.bind (run row19941Orientation.signs 32 0x409880949062609492439043906242b160b1b671903161b02130321093b861b44253b9439243b6526052653263b142b1b671b25164b061b02130321093b860b442532153b943b67161b02130321093b82153b943b6526052b671b251534150b49384918484b054baa5b484b354b143b140b1)) = box19941_30_gram22_run0 := by decide +kernel

private def box19941_30_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram22_run0.bind (run row19941Orientation.signs 25 0x409880949062609492439043906242b160b1b671903161b02130321093b861b44253b9439243b6526052653263b142b1b671))).map Grid.toRows)
private def box19941_30_gram22_run32 : Option (Grid 12) := box19941_30_gram22_run32Rows.map Grid.ofRows
private theorem box19941_30_gram22_run32_eq : (box19941_30_gram22_run0.bind (run row19941Orientation.signs 25 0x409880949062609492439043906242b160b1b671903161b02130321093b861b44253b9439243b6526052653263b142b1b671)) = box19941_30_gram22_run32 := by decide +kernel

private theorem box19941_30_gram22_run : box19941_30_gram21_left.bind (run row19941Orientation.signs 57 0x409880949062609492439043906242b160b1b671903161b02130321093b861b44253b9439243b6526052653263b142b1b671b25164b061b02130321093b860b442532153b943b67161b02130321093b82153b943b6526052b671b251534150b49384918484b054baa5b484b354b143b140b1) = box19941_30_gram22_run32 :=
  run_from_eq row19941Orientation.signs 32 25 0x409880949062609492439043906242b160b1b671903161b02130321093b861b44253b9439243b6526052653263b142b1b671b25164b061b02130321093b860b442532153b943b67161b02130321093b82153b943b6526052b671b251534150b49384918484b054baa5b484b354b143b140b1 box19941_30_gram22_run0_eq (box19941_30_gram22_run32_eq)

def box19941_30_gram22 : Tree 12 := .close 57 0x409880949062609492439043906242b160b1b671903161b02130321093b861b44253b9439243b6526052653263b142b1b671b25164b061b02130321093b860b442532153b943b67161b02130321093b82153b943b6526052b671b251534150b49384918484b054baa5b484b354b143b140b1
private theorem box19941_30_gram22_checked : box19941_30_gram22.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram21_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram22_run (by decide +kernel)

private def box19941_30_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram21_right.bind (run row19941Orientation.signs 3 0x425354b184b0))).map Grid.toRows)
private def box19941_30_gram23_run0 : Option (Grid 12) := box19941_30_gram23_run0Rows.map Grid.ofRows
private theorem box19941_30_gram23_run0_eq : (box19941_30_gram21_right.bind (run row19941Orientation.signs 3 0x425354b184b0)) = box19941_30_gram23_run0 := by decide +kernel

private theorem box19941_30_gram23_run : box19941_30_gram21_right.bind (run row19941Orientation.signs 3 0x425354b184b0) = box19941_30_gram23_run0 :=
  box19941_30_gram23_run0_eq

private def box19941_30_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram23_run0 0 0 1 11 (35490052195551) false).map Grid.toRows)
private def box19941_30_gram23_left : Option (Grid 12) := box19941_30_gram23_leftRows.map Grid.ofRows
private theorem box19941_30_gram23_left_eq : splitChild? row19941Orientation.signs box19941_30_gram23_run0 0 0 1 11 (35490052195551) false = box19941_30_gram23_left := by decide +kernel

private def box19941_30_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram23_run0 0 0 1 11 (35490052195551) true).map Grid.toRows)
private def box19941_30_gram23_right : Option (Grid 12) := box19941_30_gram23_rightRows.map Grid.ofRows
private theorem box19941_30_gram23_right_eq : splitChild? row19941Orientation.signs box19941_30_gram23_run0 0 0 1 11 (35490052195551) true = box19941_30_gram23_right := by decide +kernel

private def box19941_30_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram23_left.bind (run row19941Orientation.signs 32 0x813080949062605260b1b671903150212130321093b861532153b943924353626152653263b142b161b032402130321021b59384918484b34253b65254b153b143b142b140b1b671b251b031))).map Grid.toRows)
private def box19941_30_gram24_run0 : Option (Grid 12) := box19941_30_gram24_run0Rows.map Grid.ofRows
private theorem box19941_30_gram24_run0_eq : (box19941_30_gram23_left.bind (run row19941Orientation.signs 32 0x813080949062605260b1b671903150212130321093b861532153b943924353626152653263b142b161b032402130321021b59384918484b34253b65254b153b143b142b140b1b671b251b031)) = box19941_30_gram24_run0 := by decide +kernel

private def box19941_30_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram24_run0.bind (run row19941Orientation.signs 6 0x813080949062605260b1b671))).map Grid.toRows)
private def box19941_30_gram24_run32 : Option (Grid 12) := box19941_30_gram24_run32Rows.map Grid.ofRows
private theorem box19941_30_gram24_run32_eq : (box19941_30_gram24_run0.bind (run row19941Orientation.signs 6 0x813080949062605260b1b671)) = box19941_30_gram24_run32 := by decide +kernel

private theorem box19941_30_gram24_run : box19941_30_gram23_left.bind (run row19941Orientation.signs 38 0x813080949062605260b1b671903150212130321093b861532153b943924353626152653263b142b161b032402130321021b59384918484b34253b65254b153b143b142b140b1b671b251b031) = box19941_30_gram24_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x813080949062605260b1b671903150212130321093b861532153b943924353626152653263b142b161b032402130321021b59384918484b34253b65254b153b143b142b140b1b671b251b031 box19941_30_gram24_run0_eq (box19941_30_gram24_run32_eq)

def box19941_30_gram24 : Tree 12 := .close 38 0x813080949062605260b1b671903150212130321093b861532153b943924353626152653263b142b161b032402130321021b59384918484b34253b65254b153b143b142b140b1b671b251b031
private theorem box19941_30_gram24_checked : box19941_30_gram24.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram23_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram24_run (by decide +kernel)

private def box19941_30_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram23_right.bind (run row19941Orientation.signs 32 0x809490626052653263b184b061b060949084924390626052653263b160b150b1b6719041803184b064b061b0324042b550b49384918484b381b3425361539243b65254b153b143b142b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_30_gram25_run0 : Option (Grid 12) := box19941_30_gram25_run0Rows.map Grid.ofRows
private theorem box19941_30_gram25_run0_eq : (box19941_30_gram23_right.bind (run row19941Orientation.signs 32 0x809490626052653263b184b061b060949084924390626052653263b160b150b1b6719041803184b064b061b0324042b550b49384918484b381b3425361539243b65254b153b143b142b140b1b671b251b731b031)) = box19941_30_gram25_run0 := by decide +kernel

private def box19941_30_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram25_run0.bind (run row19941Orientation.signs 10 0x809490626052653263b184b061b0609490849243))).map Grid.toRows)
private def box19941_30_gram25_run32 : Option (Grid 12) := box19941_30_gram25_run32Rows.map Grid.ofRows
private theorem box19941_30_gram25_run32_eq : (box19941_30_gram25_run0.bind (run row19941Orientation.signs 10 0x809490626052653263b184b061b0609490849243)) = box19941_30_gram25_run32 := by decide +kernel

private theorem box19941_30_gram25_run : box19941_30_gram23_right.bind (run row19941Orientation.signs 42 0x809490626052653263b184b061b060949084924390626052653263b160b150b1b6719041803184b064b061b0324042b550b49384918484b381b3425361539243b65254b153b143b142b140b1b671b251b731b031) = box19941_30_gram25_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0x809490626052653263b184b061b060949084924390626052653263b160b150b1b6719041803184b064b061b0324042b550b49384918484b381b3425361539243b65254b153b143b142b140b1b671b251b731b031 box19941_30_gram25_run0_eq (box19941_30_gram25_run32_eq)

def box19941_30_gram25 : Tree 12 := .close 42 0x809490626052653263b184b061b060949084924390626052653263b160b150b1b6719041803184b064b061b0324042b550b49384918484b381b3425361539243b65254b153b143b142b140b1b671b251b731b031
private theorem box19941_30_gram25_checked : box19941_30_gram25.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram23_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram25_run (by decide +kernel)

def box19941_30_gram23 : Tree 12 := .split 3 0x425354b184b0 1 11 (35490052195551) box19941_30_gram24 box19941_30_gram25
private theorem box19941_30_gram23_checked : box19941_30_gram23.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram21_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram23_run box19941_30_gram23_left_eq box19941_30_gram23_right_eq box19941_30_gram24_checked box19941_30_gram25_checked

def box19941_30_gram21 : Tree 12 := .split 6 0x803143b081b340b1b731b031 4 11 (41103732437500) box19941_30_gram22 box19941_30_gram23
private theorem box19941_30_gram21_checked : box19941_30_gram21.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram20_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram21_run box19941_30_gram21_left_eq box19941_30_gram21_right_eq box19941_30_gram22_checked box19941_30_gram23_checked

private def box19941_30_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram20_right.bind (run row19941Orientation.signs 12 0x657161b0431063b840b1b671b031b073708181b3b652b731))).map Grid.toRows)
private def box19941_30_gram26_run0 : Option (Grid 12) := box19941_30_gram26_run0Rows.map Grid.ofRows
private theorem box19941_30_gram26_run0_eq : (box19941_30_gram20_right.bind (run row19941Orientation.signs 12 0x657161b0431063b840b1b671b031b073708181b3b652b731)) = box19941_30_gram26_run0 := by decide +kernel

private theorem box19941_30_gram26_run : box19941_30_gram20_right.bind (run row19941Orientation.signs 12 0x657161b0431063b840b1b671b031b073708181b3b652b731) = box19941_30_gram26_run0 :=
  box19941_30_gram26_run0_eq

private def box19941_30_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram26_run0 0 0 4 11 (41103732437500) false).map Grid.toRows)
private def box19941_30_gram26_left : Option (Grid 12) := box19941_30_gram26_leftRows.map Grid.ofRows
private theorem box19941_30_gram26_left_eq : splitChild? row19941Orientation.signs box19941_30_gram26_run0 0 0 4 11 (41103732437500) false = box19941_30_gram26_left := by decide +kernel

private def box19941_30_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram26_run0 0 0 4 11 (41103732437500) true).map Grid.toRows)
private def box19941_30_gram26_right : Option (Grid 12) := box19941_30_gram26_rightRows.map Grid.ofRows
private theorem box19941_30_gram26_right_eq : splitChild? row19941Orientation.signs box19941_30_gram26_run0 0 0 4 11 (41103732437500) true = box19941_30_gram26_right := by decide +kernel

private def box19941_30_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram26_left.bind (run row19941Orientation.signs 17 0x64b061b02153b652b67161b060526532b251534184b074ba50b454b143b140b1b671))).map Grid.toRows)
private def box19941_30_gram27_run0 : Option (Grid 12) := box19941_30_gram27_run0Rows.map Grid.ofRows
private theorem box19941_30_gram27_run0_eq : (box19941_30_gram26_left.bind (run row19941Orientation.signs 17 0x64b061b02153b652b67161b060526532b251534184b074ba50b454b143b140b1b671)) = box19941_30_gram27_run0 := by decide +kernel

private theorem box19941_30_gram27_run : box19941_30_gram26_left.bind (run row19941Orientation.signs 17 0x64b061b02153b652b67161b060526532b251534184b074ba50b454b143b140b1b671) = box19941_30_gram27_run0 :=
  box19941_30_gram27_run0_eq

private def box19941_30_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram27_run0 0 0 1 11 (46717412679449) false).map Grid.toRows)
private def box19941_30_gram27_left : Option (Grid 12) := box19941_30_gram27_leftRows.map Grid.ofRows
private theorem box19941_30_gram27_left_eq : splitChild? row19941Orientation.signs box19941_30_gram27_run0 0 0 1 11 (46717412679449) false = box19941_30_gram27_left := by decide +kernel

private def box19941_30_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram27_run0 0 0 1 11 (46717412679449) true).map Grid.toRows)
private def box19941_30_gram27_right : Option (Grid 12) := box19941_30_gram27_rightRows.map Grid.ofRows
private theorem box19941_30_gram27_right_eq : splitChild? row19941Orientation.signs box19941_30_gram27_run0 0 0 1 11 (46717412679449) true = box19941_30_gram27_right := by decide +kernel

private def box19941_30_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram27_left.bind (run row19941Orientation.signs 27 0xb386869486b363b1b67184b064b061b0b680b64060b4869484b3b6526052653263b153b143b150b140b1b671b251b03161b021303210))).map Grid.toRows)
private def box19941_30_gram28_run0 : Option (Grid 12) := box19941_30_gram28_run0Rows.map Grid.ofRows
private theorem box19941_30_gram28_run0_eq : (box19941_30_gram27_left.bind (run row19941Orientation.signs 27 0xb386869486b363b1b67184b064b061b0b680b64060b4869484b3b6526052653263b153b143b150b140b1b671b251b03161b021303210)) = box19941_30_gram28_run0 := by decide +kernel

private theorem box19941_30_gram28_run : box19941_30_gram27_left.bind (run row19941Orientation.signs 27 0xb386869486b363b1b67184b064b061b0b680b64060b4869484b3b6526052653263b153b143b150b140b1b671b251b03161b021303210) = box19941_30_gram28_run0 :=
  box19941_30_gram28_run0_eq

def box19941_30_gram28 : Tree 12 := .close 27 0xb386869486b363b1b67184b064b061b0b680b64060b4869484b3b6526052653263b153b143b150b140b1b671b251b03161b021303210
private theorem box19941_30_gram28_checked : box19941_30_gram28.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram27_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram28_run (by decide +kernel)

private def box19941_30_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram27_right.bind (run row19941Orientation.signs 32 0x904393629062605265326350321093b821b5b26560b4b05492435062b680b940321093b8907642b5b26560b486949084b96497642153b65260526532b6716351b2515341904184b064b061b074302130918484b321536052653254b163b153b143b170b150b140b1b671b731b0313210))).map Grid.toRows)
private def box19941_30_gram29_run0 : Option (Grid 12) := box19941_30_gram29_run0Rows.map Grid.ofRows
private theorem box19941_30_gram29_run0_eq : (box19941_30_gram27_right.bind (run row19941Orientation.signs 32 0x904393629062605265326350321093b821b5b26560b4b05492435062b680b940321093b8907642b5b26560b486949084b96497642153b65260526532b6716351b2515341904184b064b061b074302130918484b321536052653254b163b153b143b170b150b140b1b671b731b0313210)) = box19941_30_gram29_run0 := by decide +kernel

private def box19941_30_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram29_run0.bind (run row19941Orientation.signs 24 0x904393629062605265326350321093b821b5b26560b4b05492435062b680b940321093b8907642b5b26560b486949084))).map Grid.toRows)
private def box19941_30_gram29_run32 : Option (Grid 12) := box19941_30_gram29_run32Rows.map Grid.ofRows
private theorem box19941_30_gram29_run32_eq : (box19941_30_gram29_run0.bind (run row19941Orientation.signs 24 0x904393629062605265326350321093b821b5b26560b4b05492435062b680b940321093b8907642b5b26560b486949084)) = box19941_30_gram29_run32 := by decide +kernel

private theorem box19941_30_gram29_run : box19941_30_gram27_right.bind (run row19941Orientation.signs 56 0x904393629062605265326350321093b821b5b26560b4b05492435062b680b940321093b8907642b5b26560b486949084b96497642153b65260526532b6716351b2515341904184b064b061b074302130918484b321536052653254b163b153b143b170b150b140b1b671b731b0313210) = box19941_30_gram29_run32 :=
  run_from_eq row19941Orientation.signs 32 24 0x904393629062605265326350321093b821b5b26560b4b05492435062b680b940321093b8907642b5b26560b486949084b96497642153b65260526532b6716351b2515341904184b064b061b074302130918484b321536052653254b163b153b143b170b150b140b1b671b731b0313210 box19941_30_gram29_run0_eq (box19941_30_gram29_run32_eq)

def box19941_30_gram29 : Tree 12 := .close 56 0x904393629062605265326350321093b821b5b26560b4b05492435062b680b940321093b8907642b5b26560b486949084b96497642153b65260526532b6716351b2515341904184b064b061b074302130918484b321536052653254b163b153b143b170b150b140b1b671b731b0313210
private theorem box19941_30_gram29_checked : box19941_30_gram29.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram27_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram29_run (by decide +kernel)

def box19941_30_gram27 : Tree 12 := .split 17 0x64b061b02153b652b67161b060526532b251534184b074ba50b454b143b140b1b671 1 11 (46717412679449) box19941_30_gram28 box19941_30_gram29
private theorem box19941_30_gram27_checked : box19941_30_gram27.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram26_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram27_run box19941_30_gram27_left_eq box19941_30_gram27_right_eq box19941_30_gram28_checked box19941_30_gram29_checked

private def box19941_30_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram26_right.bind (run row19941Orientation.signs 16 0x215364b061b0213032102153b6526052b251534150b4653254b143b1b67184b0))).map Grid.toRows)
private def box19941_30_gram30_run0 : Option (Grid 12) := box19941_30_gram30_run0Rows.map Grid.ofRows
private theorem box19941_30_gram30_run0_eq : (box19941_30_gram26_right.bind (run row19941Orientation.signs 16 0x215364b061b0213032102153b6526052b251534150b4653254b143b1b67184b0)) = box19941_30_gram30_run0 := by decide +kernel

private theorem box19941_30_gram30_run : box19941_30_gram26_right.bind (run row19941Orientation.signs 16 0x215364b061b0213032102153b6526052b251534150b4653254b143b1b67184b0) = box19941_30_gram30_run0 :=
  box19941_30_gram30_run0_eq

private def box19941_30_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram30_run0 0 0 1 11 (46717412679449) false).map Grid.toRows)
private def box19941_30_gram30_left : Option (Grid 12) := box19941_30_gram30_leftRows.map Grid.ofRows
private theorem box19941_30_gram30_left_eq : splitChild? row19941Orientation.signs box19941_30_gram30_run0 0 0 1 11 (46717412679449) false = box19941_30_gram30_left := by decide +kernel

private def box19941_30_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram30_run0 0 0 1 11 (46717412679449) true).map Grid.toRows)
private def box19941_30_gram30_right : Option (Grid 12) := box19941_30_gram30_rightRows.map Grid.ofRows
private theorem box19941_30_gram30_right_eq : splitChild? row19941Orientation.signs box19941_30_gram30_run0 0 0 1 11 (46717412679449) true = box19941_30_gram30_right := by decide +kernel

private def box19941_30_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram30_left.bind (run row19941Orientation.signs 25 0x64988496869486b363b1b67164b061b0b64060b484b3b6526052653263b153b143b150b140b1b671b251b03161b021303210))).map Grid.toRows)
private def box19941_30_gram31_run0 : Option (Grid 12) := box19941_30_gram31_run0Rows.map Grid.ofRows
private theorem box19941_30_gram31_run0_eq : (box19941_30_gram30_left.bind (run row19941Orientation.signs 25 0x64988496869486b363b1b67164b061b0b64060b484b3b6526052653263b153b143b150b140b1b671b251b03161b021303210)) = box19941_30_gram31_run0 := by decide +kernel

private theorem box19941_30_gram31_run : box19941_30_gram30_left.bind (run row19941Orientation.signs 25 0x64988496869486b363b1b67164b061b0b64060b484b3b6526052653263b153b143b150b140b1b671b251b03161b021303210) = box19941_30_gram31_run0 :=
  box19941_30_gram31_run0_eq

def box19941_30_gram31 : Tree 12 := .close 25 0x64988496869486b363b1b67164b061b0b64060b484b3b6526052653263b153b143b150b140b1b671b251b03161b021303210
private theorem box19941_30_gram31_checked : box19941_30_gram31.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram30_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram31_run (by decide +kernel)

private def box19941_30_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram30_right.bind (run row19941Orientation.signs 32 0x90849064804390626052653264b160b140b1b051923161b08490b680635093402130321093b821b5b26561b48694b96490625062b6526052653264b160b16351b25161b0b6802130321061b486949184908421539243b65260526532b6716351b2515341904184b064b081b061b02130321042b5b265918484b381b321536052653254b163b153b143b150b140b1b671b251b731b03121303210))).map Grid.toRows)
private def box19941_30_gram32_run0 : Option (Grid 12) := box19941_30_gram32_run0Rows.map Grid.ofRows
private theorem box19941_30_gram32_run0_eq : (box19941_30_gram30_right.bind (run row19941Orientation.signs 32 0x90849064804390626052653264b160b140b1b051923161b08490b680635093402130321093b821b5b26561b48694b96490625062b6526052653264b160b16351b25161b0b6802130321061b486949184908421539243b65260526532b6716351b2515341904184b064b081b061b02130321042b5b265918484b381b321536052653254b163b153b143b150b140b1b671b251b731b03121303210)) = box19941_30_gram32_run0 := by decide +kernel

private def box19941_30_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram32_run0.bind (run row19941Orientation.signs 32 0x90849064804390626052653264b160b140b1b051923161b08490b680635093402130321093b821b5b26561b48694b96490625062b6526052653264b160b16351b25161b0b6802130321061b486949184908421539243b6526052))).map Grid.toRows)
private def box19941_30_gram32_run32 : Option (Grid 12) := box19941_30_gram32_run32Rows.map Grid.ofRows
private theorem box19941_30_gram32_run32_eq : (box19941_30_gram32_run0.bind (run row19941Orientation.signs 32 0x90849064804390626052653264b160b140b1b051923161b08490b680635093402130321093b821b5b26561b48694b96490625062b6526052653264b160b16351b25161b0b6802130321061b486949184908421539243b6526052)) = box19941_30_gram32_run32 := by decide +kernel

private def box19941_30_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram32_run32.bind (run row19941Orientation.signs 13 0x90849064804390626052653264b160b140b1b051923161b08490))).map Grid.toRows)
private def box19941_30_gram32_run64 : Option (Grid 12) := box19941_30_gram32_run64Rows.map Grid.ofRows
private theorem box19941_30_gram32_run64_eq : (box19941_30_gram32_run32.bind (run row19941Orientation.signs 13 0x90849064804390626052653264b160b140b1b051923161b08490)) = box19941_30_gram32_run64 := by decide +kernel

private theorem box19941_30_gram32_run : box19941_30_gram30_right.bind (run row19941Orientation.signs 77 0x90849064804390626052653264b160b140b1b051923161b08490b680635093402130321093b821b5b26561b48694b96490625062b6526052653264b160b16351b25161b0b6802130321061b486949184908421539243b65260526532b6716351b2515341904184b064b081b061b02130321042b5b265918484b381b321536052653254b163b153b143b150b140b1b671b251b731b03121303210) = box19941_30_gram32_run64 :=
  run_from_eq row19941Orientation.signs 32 45 0x90849064804390626052653264b160b140b1b051923161b08490b680635093402130321093b821b5b26561b48694b96490625062b6526052653264b160b16351b25161b0b6802130321061b486949184908421539243b65260526532b6716351b2515341904184b064b081b061b02130321042b5b265918484b381b321536052653254b163b153b143b150b140b1b671b251b731b03121303210 box19941_30_gram32_run0_eq (run_from_eq row19941Orientation.signs 32 13 0x90849064804390626052653264b160b140b1b051923161b08490b680635093402130321093b821b5b26561b48694b96490625062b6526052653264b160b16351b25161b0b6802130321061b486949184908421539243b6526052 box19941_30_gram32_run32_eq (box19941_30_gram32_run64_eq))

def box19941_30_gram32 : Tree 12 := .close 77 0x90849064804390626052653264b160b140b1b051923161b08490b680635093402130321093b821b5b26561b48694b96490625062b6526052653264b160b16351b25161b0b6802130321061b486949184908421539243b65260526532b6716351b2515341904184b064b081b061b02130321042b5b265918484b381b321536052653254b163b153b143b150b140b1b671b251b731b03121303210
private theorem box19941_30_gram32_checked : box19941_30_gram32.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram30_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram32_run (by decide +kernel)

def box19941_30_gram30 : Tree 12 := .split 16 0x215364b061b0213032102153b6526052b251534150b4653254b143b1b67184b0 1 11 (46717412679449) box19941_30_gram31 box19941_30_gram32
private theorem box19941_30_gram30_checked : box19941_30_gram30.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram26_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram30_run box19941_30_gram30_left_eq box19941_30_gram30_right_eq box19941_30_gram31_checked box19941_30_gram32_checked

def box19941_30_gram26 : Tree 12 := .split 12 0x657161b0431063b840b1b671b031b073708181b3b652b731 4 11 (41103732437500) box19941_30_gram27 box19941_30_gram30
private theorem box19941_30_gram26_checked : box19941_30_gram26.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram20_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram26_run box19941_30_gram26_left_eq box19941_30_gram26_right_eq box19941_30_gram27_checked box19941_30_gram30_checked

def box19941_30_gram20 : Tree 12 := .split 3 0x817393b887b3 1 11 (41103732437500) box19941_30_gram21 box19941_30_gram26
private theorem box19941_30_gram20_checked : box19941_30_gram20.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram19_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram20_run box19941_30_gram20_left_eq box19941_30_gram20_right_eq box19941_30_gram21_checked box19941_30_gram26_checked

private def box19941_30_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram19_right.bind (run row19941Orientation.signs 2 0x43bab031))).map Grid.toRows)
private def box19941_30_gram33_run0 : Option (Grid 12) := box19941_30_gram33_run0Rows.map Grid.ofRows
private theorem box19941_30_gram33_run0_eq : (box19941_30_gram19_right.bind (run row19941Orientation.signs 2 0x43bab031)) = box19941_30_gram33_run0 := by decide +kernel

private theorem box19941_30_gram33_run : box19941_30_gram19_right.bind (run row19941Orientation.signs 2 0x43bab031) = box19941_30_gram33_run0 :=
  box19941_30_gram33_run0_eq

private def box19941_30_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram33_run0 0 0 1 11 (41103732437500) false).map Grid.toRows)
private def box19941_30_gram33_left : Option (Grid 12) := box19941_30_gram33_leftRows.map Grid.ofRows
private theorem box19941_30_gram33_left_eq : splitChild? row19941Orientation.signs box19941_30_gram33_run0 0 0 1 11 (41103732437500) false = box19941_30_gram33_left := by decide +kernel

private def box19941_30_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram33_run0 0 0 1 11 (41103732437500) true).map Grid.toRows)
private def box19941_30_gram33_right : Option (Grid 12) := box19941_30_gram33_rightRows.map Grid.ofRows
private theorem box19941_30_gram33_right_eq : splitChild? row19941Orientation.signs box19941_30_gram33_run0 0 0 1 11 (41103732437500) true = box19941_30_gram33_right := by decide +kernel

private def box19941_30_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram33_left.bind (run row19941Orientation.signs 10 0x6571803161b081b3b65240b1b671b731b03181b0))).map Grid.toRows)
private def box19941_30_gram34_run0 : Option (Grid 12) := box19941_30_gram34_run0Rows.map Grid.ofRows
private theorem box19941_30_gram34_run0_eq : (box19941_30_gram33_left.bind (run row19941Orientation.signs 10 0x6571803161b081b3b65240b1b671b731b03181b0)) = box19941_30_gram34_run0 := by decide +kernel

private theorem box19941_30_gram34_run : box19941_30_gram33_left.bind (run row19941Orientation.signs 10 0x6571803161b081b3b65240b1b671b731b03181b0) = box19941_30_gram34_run0 :=
  box19941_30_gram34_run0_eq

private def box19941_30_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram34_run0 0 0 4 11 (41103732437500) false).map Grid.toRows)
private def box19941_30_gram34_left : Option (Grid 12) := box19941_30_gram34_leftRows.map Grid.ofRows
private theorem box19941_30_gram34_left_eq : splitChild? row19941Orientation.signs box19941_30_gram34_run0 0 0 4 11 (41103732437500) false = box19941_30_gram34_left := by decide +kernel

private def box19941_30_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram34_run0 0 0 4 11 (41103732437500) true).map Grid.toRows)
private def box19941_30_gram34_right : Option (Grid 12) := box19941_30_gram34_rightRows.map Grid.ofRows
private theorem box19941_30_gram34_right_eq : splitChild? row19941Orientation.signs box19941_30_gram34_run0 0 0 4 11 (41103732437500) true = box19941_30_gram34_right := by decide +kernel

private def box19941_30_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram34_left.bind (run row19941Orientation.signs 28 0x809490626094924390439062605265326032903150316320321093b82153b9439243534164b054ba9384918484b3425354b143b142b140b1))).map Grid.toRows)
private def box19941_30_gram35_run0 : Option (Grid 12) := box19941_30_gram35_run0Rows.map Grid.ofRows
private theorem box19941_30_gram35_run0_eq : (box19941_30_gram34_left.bind (run row19941Orientation.signs 28 0x809490626094924390439062605265326032903150316320321093b82153b9439243534164b054ba9384918484b3425354b143b142b140b1)) = box19941_30_gram35_run0 := by decide +kernel

private theorem box19941_30_gram35_run : box19941_30_gram34_left.bind (run row19941Orientation.signs 28 0x809490626094924390439062605265326032903150316320321093b82153b9439243534164b054ba9384918484b3425354b143b142b140b1) = box19941_30_gram35_run0 :=
  box19941_30_gram35_run0_eq

def box19941_30_gram35 : Tree 12 := .close 28 0x809490626094924390439062605265326032903150316320321093b82153b9439243534164b054ba9384918484b3425354b143b142b140b1
private theorem box19941_30_gram35_checked : box19941_30_gram35.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram34_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram35_run (by decide +kernel)

private def box19941_30_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram34_right.bind (run row19941Orientation.signs 32 0x908484b3409380439062849043909260934093b860949043906264b0b94093b86094b943924390439062603264b0324093b890834253b9439243b67161b0324093b84253b943b65242b1b671b25193b8b9436052534150b4938484b354b143b1))).map Grid.toRows)
private def box19941_30_gram36_run0 : Option (Grid 12) := box19941_30_gram36_run0Rows.map Grid.ofRows
private theorem box19941_30_gram36_run0_eq : (box19941_30_gram34_right.bind (run row19941Orientation.signs 32 0x908484b3409380439062849043909260934093b860949043906264b0b94093b86094b943924390439062603264b0324093b890834253b9439243b67161b0324093b84253b943b65242b1b671b25193b8b9436052534150b4938484b354b143b1)) = box19941_30_gram36_run0 := by decide +kernel

private def box19941_30_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram36_run0.bind (run row19941Orientation.signs 16 0x908484b3409380439062849043909260934093b860949043906264b0b94093b8))).map Grid.toRows)
private def box19941_30_gram36_run32 : Option (Grid 12) := box19941_30_gram36_run32Rows.map Grid.ofRows
private theorem box19941_30_gram36_run32_eq : (box19941_30_gram36_run0.bind (run row19941Orientation.signs 16 0x908484b3409380439062849043909260934093b860949043906264b0b94093b8)) = box19941_30_gram36_run32 := by decide +kernel

private theorem box19941_30_gram36_run : box19941_30_gram34_right.bind (run row19941Orientation.signs 48 0x908484b3409380439062849043909260934093b860949043906264b0b94093b86094b943924390439062603264b0324093b890834253b9439243b67161b0324093b84253b943b65242b1b671b25193b8b9436052534150b4938484b354b143b1) = box19941_30_gram36_run32 :=
  run_from_eq row19941Orientation.signs 32 16 0x908484b3409380439062849043909260934093b860949043906264b0b94093b86094b943924390439062603264b0324093b890834253b9439243b67161b0324093b84253b943b65242b1b671b25193b8b9436052534150b4938484b354b143b1 box19941_30_gram36_run0_eq (box19941_30_gram36_run32_eq)

def box19941_30_gram36 : Tree 12 := .close 48 0x908484b3409380439062849043909260934093b860949043906264b0b94093b86094b943924390439062603264b0324093b890834253b9439243b67161b0324093b84253b943b65242b1b671b25193b8b9436052534150b4938484b354b143b1
private theorem box19941_30_gram36_checked : box19941_30_gram36.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram34_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram36_run (by decide +kernel)

def box19941_30_gram34 : Tree 12 := .split 10 0x6571803161b081b3b65240b1b671b731b03181b0 4 11 (41103732437500) box19941_30_gram35 box19941_30_gram36
private theorem box19941_30_gram34_checked : box19941_30_gram34.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram33_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram34_run box19941_30_gram34_left_eq box19941_30_gram34_right_eq box19941_30_gram35_checked box19941_30_gram36_checked

private def box19941_30_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram33_right.bind (run row19941Orientation.signs 32 0x6350634050626052653264b160b150b140b1b05161b0b680635061b4869450626052653264b160b1b651635161b0b68061b486946052653264b160b1b651635161b0b68061b460b48694b652605265326351b25164b061b0b6802130321086942153b6526052653260b1b6716351b25164b061b0213032106153215360526532b671635184b061b021303210605265326351803161b081b32153605250b1b67165714351534181b061b050b4b65254b143b140b1b671b051b731b031))).map Grid.toRows)
private def box19941_30_gram37_run0 : Option (Grid 12) := box19941_30_gram37_run0Rows.map Grid.ofRows
private theorem box19941_30_gram37_run0_eq : (box19941_30_gram33_right.bind (run row19941Orientation.signs 32 0x6350634050626052653264b160b150b140b1b05161b0b680635061b4869450626052653264b160b1b651635161b0b68061b486946052653264b160b1b651635161b0b68061b460b48694b652605265326351b25164b061b0b6802130321086942153b6526052653260b1b6716351b25164b061b0213032106153215360526532b671635184b061b021303210605265326351803161b081b32153605250b1b67165714351534181b061b050b4b65254b143b140b1b671b051b731b031)) = box19941_30_gram37_run0 := by decide +kernel

private def box19941_30_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram37_run0.bind (run row19941Orientation.signs 32 0x6350634050626052653264b160b150b140b1b05161b0b680635061b4869450626052653264b160b1b651635161b0b68061b486946052653264b160b1b651635161b0b68061b460b48694b652605265326351b25164b061b0b6802130321086942153b6526052653260b1b6716351b25164b061b02130321061532153))).map Grid.toRows)
private def box19941_30_gram37_run32 : Option (Grid 12) := box19941_30_gram37_run32Rows.map Grid.ofRows
private theorem box19941_30_gram37_run32_eq : (box19941_30_gram37_run0.bind (run row19941Orientation.signs 32 0x6350634050626052653264b160b150b140b1b05161b0b680635061b4869450626052653264b160b1b651635161b0b68061b486946052653264b160b1b651635161b0b68061b460b48694b652605265326351b25164b061b0b6802130321086942153b6526052653260b1b6716351b25164b061b02130321061532153)) = box19941_30_gram37_run32 := by decide +kernel

private def box19941_30_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram37_run32.bind (run row19941Orientation.signs 30 0x6350634050626052653264b160b150b140b1b05161b0b680635061b4869450626052653264b160b1b651635161b0b68061b486946052653264b160b1))).map Grid.toRows)
private def box19941_30_gram37_run64 : Option (Grid 12) := box19941_30_gram37_run64Rows.map Grid.ofRows
private theorem box19941_30_gram37_run64_eq : (box19941_30_gram37_run32.bind (run row19941Orientation.signs 30 0x6350634050626052653264b160b150b140b1b05161b0b680635061b4869450626052653264b160b1b651635161b0b68061b486946052653264b160b1)) = box19941_30_gram37_run64 := by decide +kernel

private theorem box19941_30_gram37_run : box19941_30_gram33_right.bind (run row19941Orientation.signs 94 0x6350634050626052653264b160b150b140b1b05161b0b680635061b4869450626052653264b160b1b651635161b0b68061b486946052653264b160b1b651635161b0b68061b460b48694b652605265326351b25164b061b0b6802130321086942153b6526052653260b1b6716351b25164b061b0213032106153215360526532b671635184b061b021303210605265326351803161b081b32153605250b1b67165714351534181b061b050b4b65254b143b140b1b671b051b731b031) = box19941_30_gram37_run64 :=
  run_from_eq row19941Orientation.signs 32 62 0x6350634050626052653264b160b150b140b1b05161b0b680635061b4869450626052653264b160b1b651635161b0b68061b486946052653264b160b1b651635161b0b68061b460b48694b652605265326351b25164b061b0b6802130321086942153b6526052653260b1b6716351b25164b061b0213032106153215360526532b671635184b061b021303210605265326351803161b081b32153605250b1b67165714351534181b061b050b4b65254b143b140b1b671b051b731b031 box19941_30_gram37_run0_eq (run_from_eq row19941Orientation.signs 32 30 0x6350634050626052653264b160b150b140b1b05161b0b680635061b4869450626052653264b160b1b651635161b0b68061b486946052653264b160b1b651635161b0b68061b460b48694b652605265326351b25164b061b0b6802130321086942153b6526052653260b1b6716351b25164b061b02130321061532153 box19941_30_gram37_run32_eq (box19941_30_gram37_run64_eq))

def box19941_30_gram37 : Tree 12 := .close 94 0x6350634050626052653264b160b150b140b1b05161b0b680635061b4869450626052653264b160b1b651635161b0b68061b486946052653264b160b1b651635161b0b68061b460b48694b652605265326351b25164b061b0b6802130321086942153b6526052653260b1b6716351b25164b061b0213032106153215360526532b671635184b061b021303210605265326351803161b081b32153605250b1b67165714351534181b061b050b4b65254b143b140b1b671b051b731b031
private theorem box19941_30_gram37_checked : box19941_30_gram37.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram33_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram37_run (by decide +kernel)

def box19941_30_gram33 : Tree 12 := .split 2 0x43bab031 1 11 (41103732437500) box19941_30_gram34 box19941_30_gram37
private theorem box19941_30_gram33_checked : box19941_30_gram33.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram19_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram33_run box19941_30_gram33_left_eq box19941_30_gram33_right_eq box19941_30_gram34_checked box19941_30_gram37_checked

def box19941_30_gram19 : Tree 12 := .split 2 0x42b554b1 3 11 (-130922616308686) box19941_30_gram20 box19941_30_gram33
theorem box19941_30_gram19_checked : box19941_30_gram19.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram18_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram19_run box19941_30_gram19_left_eq box19941_30_gram19_right_eq box19941_30_gram20_checked box19941_30_gram33_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
