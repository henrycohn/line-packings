module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box12.Bounds

/-! # Gram checks for row 19921 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19921_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram3_right.bind (run row19921Orientation.signs 10 0xb25361522130321064a865b2725172b521b5b253))).map Grid.toRows)
private def box19921_12_gram25_run0 : Option (Grid 12) := box19921_12_gram25_run0Rows.map Grid.ofRows
private theorem box19921_12_gram25_run0_eq : (box19921_12_gram3_right.bind (run row19921Orientation.signs 10 0xb25361522130321064a865b2725172b521b5b253)) = box19921_12_gram25_run0 := by decide +kernel

private theorem box19921_12_gram25_run : box19921_12_gram3_right.bind (run row19921Orientation.signs 10 0xb25361522130321064a865b2725172b521b5b253) = box19921_12_gram25_run0 :=
  box19921_12_gram25_run0_eq

private def box19921_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram25_run0 0 0 1 11 (92997719735621) false).map Grid.toRows)
private def box19921_12_gram25_left : Option (Grid 12) := box19921_12_gram25_leftRows.map Grid.ofRows
private theorem box19921_12_gram25_left_eq : splitChild? row19921Orientation.signs box19921_12_gram25_run0 0 0 1 11 (92997719735621) false = box19921_12_gram25_left := by decide +kernel

private def box19921_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram25_run0 0 0 1 11 (92997719735621) true).map Grid.toRows)
private def box19921_12_gram25_right : Option (Grid 12) := box19921_12_gram25_rightRows.map Grid.ofRows
private theorem box19921_12_gram25_right_eq : splitChild? row19921Orientation.signs box19921_12_gram25_run0 0 0 1 11 (92997719735621) true = box19921_12_gram25_right := by decide +kernel

private def box19921_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram25_left.bind (run row19921Orientation.signs 2 0xb2313210))).map Grid.toRows)
private def box19921_12_gram26_run0 : Option (Grid 12) := box19921_12_gram26_run0Rows.map Grid.ofRows
private theorem box19921_12_gram26_run0_eq : (box19921_12_gram25_left.bind (run row19921Orientation.signs 2 0xb2313210)) = box19921_12_gram26_run0 := by decide +kernel

private theorem box19921_12_gram26_run : box19921_12_gram25_left.bind (run row19921Orientation.signs 2 0xb2313210) = box19921_12_gram26_run0 :=
  box19921_12_gram26_run0_eq

def box19921_12_gram26 : Tree 12 := .close 2 0xb2313210
private theorem box19921_12_gram26_checked : box19921_12_gram26.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram25_left = true :=
  Tree.checkToFrom_close_eq box19921_12_gram26_run (by decide +kernel)

private def box19921_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram25_right.bind (run row19921Orientation.signs 2 0xa1b7b051))).map Grid.toRows)
private def box19921_12_gram27_run0 : Option (Grid 12) := box19921_12_gram27_run0Rows.map Grid.ofRows
private theorem box19921_12_gram27_run0_eq : (box19921_12_gram25_right.bind (run row19921Orientation.signs 2 0xa1b7b051)) = box19921_12_gram27_run0 := by decide +kernel

private theorem box19921_12_gram27_run : box19921_12_gram25_right.bind (run row19921Orientation.signs 2 0xa1b7b051) = box19921_12_gram27_run0 :=
  box19921_12_gram27_run0_eq

private def box19921_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram27_run0 0 0 3 11 (-72790051431308) false).map Grid.toRows)
private def box19921_12_gram27_left : Option (Grid 12) := box19921_12_gram27_leftRows.map Grid.ofRows
private theorem box19921_12_gram27_left_eq : splitChild? row19921Orientation.signs box19921_12_gram27_run0 0 0 3 11 (-72790051431308) false = box19921_12_gram27_left := by decide +kernel

private def box19921_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram27_run0 0 0 3 11 (-72790051431308) true).map Grid.toRows)
private def box19921_12_gram27_right : Option (Grid 12) := box19921_12_gram27_rightRows.map Grid.ofRows
private theorem box19921_12_gram27_right_eq : splitChild? row19921Orientation.signs box19921_12_gram27_run0 0 0 3 11 (-72790051431308) true = box19921_12_gram27_right := by decide +kernel

private def box19921_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram27_left.bind (run row19921Orientation.signs 11 0x3210b0732130321070b8a3b7a1b521b587b3a5b3b253))).map Grid.toRows)
private def box19921_12_gram28_run0 : Option (Grid 12) := box19921_12_gram28_run0Rows.map Grid.ofRows
private theorem box19921_12_gram28_run0_eq : (box19921_12_gram27_left.bind (run row19921Orientation.signs 11 0x3210b0732130321070b8a3b7a1b521b587b3a5b3b253)) = box19921_12_gram28_run0 := by decide +kernel

private theorem box19921_12_gram28_run : box19921_12_gram27_left.bind (run row19921Orientation.signs 11 0x3210b0732130321070b8a3b7a1b521b587b3a5b3b253) = box19921_12_gram28_run0 :=
  box19921_12_gram28_run0_eq

private def box19921_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram28_run0 0 0 1 11 (104065979444148) false).map Grid.toRows)
private def box19921_12_gram28_left : Option (Grid 12) := box19921_12_gram28_leftRows.map Grid.ofRows
private theorem box19921_12_gram28_left_eq : splitChild? row19921Orientation.signs box19921_12_gram28_run0 0 0 1 11 (104065979444148) false = box19921_12_gram28_left := by decide +kernel

private def box19921_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram28_run0 0 0 1 11 (104065979444148) true).map Grid.toRows)
private def box19921_12_gram28_right : Option (Grid 12) := box19921_12_gram28_rightRows.map Grid.ofRows
private theorem box19921_12_gram28_right_eq : splitChild? row19921Orientation.signs box19921_12_gram28_run0 0 0 1 11 (104065979444148) true = box19921_12_gram28_right := by decide +kernel

private def box19921_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram28_left.bind (run row19921Orientation.signs 2 0x30b1b031))).map Grid.toRows)
private def box19921_12_gram29_run0 : Option (Grid 12) := box19921_12_gram29_run0Rows.map Grid.ofRows
private theorem box19921_12_gram29_run0_eq : (box19921_12_gram28_left.bind (run row19921Orientation.signs 2 0x30b1b031)) = box19921_12_gram29_run0 := by decide +kernel

private theorem box19921_12_gram29_run : box19921_12_gram28_left.bind (run row19921Orientation.signs 2 0x30b1b031) = box19921_12_gram29_run0 :=
  box19921_12_gram29_run0_eq

def box19921_12_gram29 : Tree 12 := .close 2 0x30b1b031
private theorem box19921_12_gram29_checked : box19921_12_gram29.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram28_left = true :=
  Tree.checkToFrom_close_eq box19921_12_gram29_run (by decide +kernel)

private def box19921_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram28_right.bind (run row19921Orientation.signs 8 0x64b161a464b1b480a1b761a461b2b051))).map Grid.toRows)
private def box19921_12_gram30_run0 : Option (Grid 12) := box19921_12_gram30_run0Rows.map Grid.ofRows
private theorem box19921_12_gram30_run0_eq : (box19921_12_gram28_right.bind (run row19921Orientation.signs 8 0x64b161a464b1b480a1b761a461b2b051)) = box19921_12_gram30_run0 := by decide +kernel

private theorem box19921_12_gram30_run : box19921_12_gram28_right.bind (run row19921Orientation.signs 8 0x64b161a464b1b480a1b761a461b2b051) = box19921_12_gram30_run0 :=
  box19921_12_gram30_run0_eq

private def box19921_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram30_run0 0 0 3 11 (-79872492107758) false).map Grid.toRows)
private def box19921_12_gram30_left : Option (Grid 12) := box19921_12_gram30_leftRows.map Grid.ofRows
private theorem box19921_12_gram30_left_eq : splitChild? row19921Orientation.signs box19921_12_gram30_run0 0 0 3 11 (-79872492107758) false = box19921_12_gram30_left := by decide +kernel

private def box19921_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram30_run0 0 0 3 11 (-79872492107758) true).map Grid.toRows)
private def box19921_12_gram30_right : Option (Grid 12) := box19921_12_gram30_rightRows.map Grid.ofRows
private theorem box19921_12_gram30_right_eq : splitChild? row19921Orientation.signs box19921_12_gram30_run0 0 0 3 11 (-79872492107758) true = box19921_12_gram30_right := by decide +kernel

private def box19921_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram30_left.bind (run row19921Orientation.signs 4 0x2130a3b7a1b5a5b3))).map Grid.toRows)
private def box19921_12_gram31_run0 : Option (Grid 12) := box19921_12_gram31_run0Rows.map Grid.ofRows
private theorem box19921_12_gram31_run0_eq : (box19921_12_gram30_left.bind (run row19921Orientation.signs 4 0x2130a3b7a1b5a5b3)) = box19921_12_gram31_run0 := by decide +kernel

private theorem box19921_12_gram31_run : box19921_12_gram30_left.bind (run row19921Orientation.signs 4 0x2130a3b7a1b5a5b3) = box19921_12_gram31_run0 :=
  box19921_12_gram31_run0_eq

private def box19921_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram31_run0 0 0 1 11 (109600109298412) false).map Grid.toRows)
private def box19921_12_gram31_left : Option (Grid 12) := box19921_12_gram31_leftRows.map Grid.ofRows
private theorem box19921_12_gram31_left_eq : splitChild? row19921Orientation.signs box19921_12_gram31_run0 0 0 1 11 (109600109298412) false = box19921_12_gram31_left := by decide +kernel

private def box19921_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram31_run0 0 0 1 11 (109600109298412) true).map Grid.toRows)
private def box19921_12_gram31_right : Option (Grid 12) := box19921_12_gram31_rightRows.map Grid.ofRows
private theorem box19921_12_gram31_right_eq : splitChild? row19921Orientation.signs box19921_12_gram31_run0 0 0 1 11 (109600109298412) true = box19921_12_gram31_right := by decide +kernel

private def box19921_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram31_left.bind (run row19921Orientation.signs 15 0x72414231723071302130321042a6a2b372b370b3b253a253215353b1b031))).map Grid.toRows)
private def box19921_12_gram32_run0 : Option (Grid 12) := box19921_12_gram32_run0Rows.map Grid.ofRows
private theorem box19921_12_gram32_run0_eq : (box19921_12_gram31_left.bind (run row19921Orientation.signs 15 0x72414231723071302130321042a6a2b372b370b3b253a253215353b1b031)) = box19921_12_gram32_run0 := by decide +kernel

private theorem box19921_12_gram32_run : box19921_12_gram31_left.bind (run row19921Orientation.signs 15 0x72414231723071302130321042a6a2b372b370b3b253a253215353b1b031) = box19921_12_gram32_run0 :=
  box19921_12_gram32_run0_eq

def box19921_12_gram32 : Tree 12 := .close 15 0x72414231723071302130321042a6a2b372b370b3b253a253215353b1b031
private theorem box19921_12_gram32_checked : box19921_12_gram32.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram31_left = true :=
  Tree.checkToFrom_close_eq box19921_12_gram32_run (by decide +kernel)

private def box19921_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram31_right.bind (run row19921Orientation.signs 2 0x61b264b1))).map Grid.toRows)
private def box19921_12_gram33_run0 : Option (Grid 12) := box19921_12_gram33_run0Rows.map Grid.ofRows
private theorem box19921_12_gram33_run0_eq : (box19921_12_gram31_right.bind (run row19921Orientation.signs 2 0x61b264b1)) = box19921_12_gram33_run0 := by decide +kernel

private theorem box19921_12_gram33_run : box19921_12_gram31_right.bind (run row19921Orientation.signs 2 0x61b264b1) = box19921_12_gram33_run0 :=
  box19921_12_gram33_run0_eq

private def box19921_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram33_run0 0 0 3 11 (-83413712445983) false).map Grid.toRows)
private def box19921_12_gram33_left : Option (Grid 12) := box19921_12_gram33_leftRows.map Grid.ofRows
private theorem box19921_12_gram33_left_eq : splitChild? row19921Orientation.signs box19921_12_gram33_run0 0 0 3 11 (-83413712445983) false = box19921_12_gram33_left := by decide +kernel

private def box19921_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram33_run0 0 0 3 11 (-83413712445983) true).map Grid.toRows)
private def box19921_12_gram33_right : Option (Grid 12) := box19921_12_gram33_rightRows.map Grid.ofRows
private theorem box19921_12_gram33_right_eq : splitChild? row19921Orientation.signs box19921_12_gram33_run0 0 0 3 11 (-83413712445983) true = box19921_12_gram33_right := by decide +kernel

private def box19921_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram33_left.bind (run row19921Orientation.signs 32 0x7432724132414231432174ba43ba42a672b3a26363b2b4a1b261b42121306320321042a621b561a4a2b3a1b3b253a25361b2605265b160b150b1b26121303210a3b7a1b521b561a4a5b3a1b3b073b25353b1))).map Grid.toRows)
private def box19921_12_gram34_run0 : Option (Grid 12) := box19921_12_gram34_run0Rows.map Grid.ofRows
private theorem box19921_12_gram34_run0_eq : (box19921_12_gram33_left.bind (run row19921Orientation.signs 32 0x7432724132414231432174ba43ba42a672b3a26363b2b4a1b261b42121306320321042a621b561a4a2b3a1b3b253a25361b2605265b160b150b1b26121303210a3b7a1b521b561a4a5b3a1b3b073b25353b1)) = box19921_12_gram34_run0 := by decide +kernel

private def box19921_12_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram34_run0.bind (run row19921Orientation.signs 9 0x7432724132414231432174ba43ba42a672b3))).map Grid.toRows)
private def box19921_12_gram34_run32 : Option (Grid 12) := box19921_12_gram34_run32Rows.map Grid.ofRows
private theorem box19921_12_gram34_run32_eq : (box19921_12_gram34_run0.bind (run row19921Orientation.signs 9 0x7432724132414231432174ba43ba42a672b3)) = box19921_12_gram34_run32 := by decide +kernel

private theorem box19921_12_gram34_run : box19921_12_gram33_left.bind (run row19921Orientation.signs 41 0x7432724132414231432174ba43ba42a672b3a26363b2b4a1b261b42121306320321042a621b561a4a2b3a1b3b253a25361b2605265b160b150b1b26121303210a3b7a1b521b561a4a5b3a1b3b073b25353b1) = box19921_12_gram34_run32 :=
  run_from_eq row19921Orientation.signs 32 9 0x7432724132414231432174ba43ba42a672b3a26363b2b4a1b261b42121306320321042a621b561a4a2b3a1b3b253a25361b2605265b160b150b1b26121303210a3b7a1b521b561a4a5b3a1b3b073b25353b1 box19921_12_gram34_run0_eq (box19921_12_gram34_run32_eq)

def box19921_12_gram34 : Tree 12 := .close 41 0x7432724132414231432174ba43ba42a672b3a26363b2b4a1b261b42121306320321042a621b561a4a2b3a1b3b253a25361b2605265b160b150b1b26121303210a3b7a1b521b561a4a5b3a1b3b073b25353b1
private theorem box19921_12_gram34_checked : box19921_12_gram34.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram33_left = true :=
  Tree.checkToFrom_close_eq box19921_12_gram34_run (by decide +kernel)

private def box19921_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram33_right.bind (run row19921Orientation.signs 14 0x72414231723071302130321042a621b543a5a2b370b3b25353b1b031))).map Grid.toRows)
private def box19921_12_gram35_run0 : Option (Grid 12) := box19921_12_gram35_run0Rows.map Grid.ofRows
private theorem box19921_12_gram35_run0_eq : (box19921_12_gram33_right.bind (run row19921Orientation.signs 14 0x72414231723071302130321042a621b543a5a2b370b3b25353b1b031)) = box19921_12_gram35_run0 := by decide +kernel

private theorem box19921_12_gram35_run : box19921_12_gram33_right.bind (run row19921Orientation.signs 14 0x72414231723071302130321042a621b543a5a2b370b3b25353b1b031) = box19921_12_gram35_run0 :=
  box19921_12_gram35_run0_eq

def box19921_12_gram35 : Tree 12 := .close 14 0x72414231723071302130321042a621b543a5a2b370b3b25353b1b031
private theorem box19921_12_gram35_checked : box19921_12_gram35.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram33_right = true :=
  Tree.checkToFrom_close_eq box19921_12_gram35_run (by decide +kernel)

def box19921_12_gram33 : Tree 12 := .split 2 0x61b264b1 3 11 (-83413712445983) box19921_12_gram34 box19921_12_gram35
private theorem box19921_12_gram33_checked : box19921_12_gram33.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram31_right = true :=
  Tree.checkToFrom_split_eq box19921_12_gram33_run box19921_12_gram33_left_eq box19921_12_gram33_right_eq box19921_12_gram34_checked box19921_12_gram35_checked

def box19921_12_gram31 : Tree 12 := .split 4 0x2130a3b7a1b5a5b3 1 11 (109600109298412) box19921_12_gram32 box19921_12_gram33
private theorem box19921_12_gram31_checked : box19921_12_gram31.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram30_left = true :=
  Tree.checkToFrom_split_eq box19921_12_gram31_run box19921_12_gram31_left_eq box19921_12_gram31_right_eq box19921_12_gram32_checked box19921_12_gram33_checked

private def box19921_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram30_right.bind (run row19921Orientation.signs 20 0xb43232b1b471b2517431b231432143b0b48071302130321042a621b5a2b380b370b3b25353b1b031))).map Grid.toRows)
private def box19921_12_gram36_run0 : Option (Grid 12) := box19921_12_gram36_run0Rows.map Grid.ofRows
private theorem box19921_12_gram36_run0_eq : (box19921_12_gram30_right.bind (run row19921Orientation.signs 20 0xb43232b1b471b2517431b231432143b0b48071302130321042a621b5a2b380b370b3b25353b1b031)) = box19921_12_gram36_run0 := by decide +kernel

private theorem box19921_12_gram36_run : box19921_12_gram30_right.bind (run row19921Orientation.signs 20 0xb43232b1b471b2517431b231432143b0b48071302130321042a621b5a2b380b370b3b25353b1b031) = box19921_12_gram36_run0 :=
  box19921_12_gram36_run0_eq

def box19921_12_gram36 : Tree 12 := .close 20 0xb43232b1b471b2517431b231432143b0b48071302130321042a621b5a2b380b370b3b25353b1b031
private theorem box19921_12_gram36_checked : box19921_12_gram36.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram30_right = true :=
  Tree.checkToFrom_close_eq box19921_12_gram36_run (by decide +kernel)

def box19921_12_gram30 : Tree 12 := .split 8 0x64b161a464b1b480a1b761a461b2b051 3 11 (-79872492107758) box19921_12_gram31 box19921_12_gram36
private theorem box19921_12_gram30_checked : box19921_12_gram30.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram28_right = true :=
  Tree.checkToFrom_split_eq box19921_12_gram30_run box19921_12_gram30_left_eq box19921_12_gram30_right_eq box19921_12_gram31_checked box19921_12_gram36_checked

def box19921_12_gram28 : Tree 12 := .split 11 0x3210b0732130321070b8a3b7a1b521b587b3a5b3b253 1 11 (104065979444148) box19921_12_gram29 box19921_12_gram30
private theorem box19921_12_gram28_checked : box19921_12_gram28.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram27_left = true :=
  Tree.checkToFrom_split_eq box19921_12_gram28_run box19921_12_gram28_left_eq box19921_12_gram28_right_eq box19921_12_gram29_checked box19921_12_gram30_checked

private def box19921_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram27_right.bind (run row19921Orientation.signs 3 0xb310b083b031))).map Grid.toRows)
private def box19921_12_gram37_run0 : Option (Grid 12) := box19921_12_gram37_run0Rows.map Grid.ofRows
private theorem box19921_12_gram37_run0_eq : (box19921_12_gram27_right.bind (run row19921Orientation.signs 3 0xb310b083b031)) = box19921_12_gram37_run0 := by decide +kernel

private theorem box19921_12_gram37_run : box19921_12_gram27_right.bind (run row19921Orientation.signs 3 0xb310b083b031) = box19921_12_gram37_run0 :=
  box19921_12_gram37_run0_eq

def box19921_12_gram37 : Tree 12 := .close 3 0xb310b083b031
private theorem box19921_12_gram37_checked : box19921_12_gram37.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram27_right = true :=
  Tree.checkToFrom_close_eq box19921_12_gram37_run (by decide +kernel)

def box19921_12_gram27 : Tree 12 := .split 2 0xa1b7b051 3 11 (-72790051431308) box19921_12_gram28 box19921_12_gram37
private theorem box19921_12_gram27_checked : box19921_12_gram27.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram25_right = true :=
  Tree.checkToFrom_split_eq box19921_12_gram27_run box19921_12_gram27_left_eq box19921_12_gram27_right_eq box19921_12_gram28_checked box19921_12_gram37_checked

def box19921_12_gram25 : Tree 12 := .split 10 0xb25361522130321064a865b2725172b521b5b253 1 11 (92997719735621) box19921_12_gram26 box19921_12_gram27
theorem box19921_12_gram25_checked : box19921_12_gram25.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box19921_12_gram25_run box19921_12_gram25_left_eq box19921_12_gram25_right_eq box19921_12_gram26_checked box19921_12_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
