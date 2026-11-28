module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.Bounds

/-! # Gram checks for row 19941 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_28_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram97_left.bind (run row19941Orientation.signs 3 0xa1b4b051b731))).map Grid.toRows)
private def box19941_28_gram98_run0 : Option (Grid 12) := box19941_28_gram98_run0Rows.map Grid.ofRows
private theorem box19941_28_gram98_run0_eq : (box19941_28_gram97_left.bind (run row19941Orientation.signs 3 0xa1b4b051b731)) = box19941_28_gram98_run0 := by decide +kernel

private theorem box19941_28_gram98_run : box19941_28_gram97_left.bind (run row19941Orientation.signs 3 0xa1b4b051b731) = box19941_28_gram98_run0 :=
  box19941_28_gram98_run0_eq

private def box19941_28_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram98_run0 0 0 3 11 (-130234429369521) false).map Grid.toRows)
private def box19941_28_gram98_left : Option (Grid 12) := box19941_28_gram98_leftRows.map Grid.ofRows
private theorem box19941_28_gram98_left_eq : splitChild? row19941Orientation.signs box19941_28_gram98_run0 0 0 3 11 (-130234429369521) false = box19941_28_gram98_left := by decide +kernel

private def box19941_28_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram98_run0 0 0 3 11 (-130234429369521) true).map Grid.toRows)
private def box19941_28_gram98_right : Option (Grid 12) := box19941_28_gram98_rightRows.map Grid.ofRows
private theorem box19941_28_gram98_right_eq : splitChild? row19941Orientation.signs box19941_28_gram98_run0 0 0 3 11 (-130234429369521) true = box19941_28_gram98_right := by decide +kernel

private def box19941_28_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram98_left.bind (run row19941Orientation.signs 7 0xb0737081657171ba87b381b3b731))).map Grid.toRows)
private def box19941_28_gram99_run0 : Option (Grid 12) := box19941_28_gram99_run0Rows.map Grid.ofRows
private theorem box19941_28_gram99_run0_eq : (box19941_28_gram98_left.bind (run row19941Orientation.signs 7 0xb0737081657171ba87b381b3b731)) = box19941_28_gram99_run0 := by decide +kernel

private theorem box19941_28_gram99_run : box19941_28_gram98_left.bind (run row19941Orientation.signs 7 0xb0737081657171ba87b381b3b731) = box19941_28_gram99_run0 :=
  box19941_28_gram99_run0_eq

private def box19941_28_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram99_run0 0 0 4 11 (62597051295646) false).map Grid.toRows)
private def box19941_28_gram99_left : Option (Grid 12) := box19941_28_gram99_leftRows.map Grid.ofRows
private theorem box19941_28_gram99_left_eq : splitChild? row19941Orientation.signs box19941_28_gram99_run0 0 0 4 11 (62597051295646) false = box19941_28_gram99_left := by decide +kernel

private def box19941_28_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram99_run0 0 0 4 11 (62597051295646) true).map Grid.toRows)
private def box19941_28_gram99_right : Option (Grid 12) := box19941_28_gram99_rightRows.map Grid.ofRows
private theorem box19941_28_gram99_right_eq : splitChild? row19941Orientation.signs box19941_28_gram99_run0 0 0 4 11 (62597051295646) true = box19941_28_gram99_right := by decide +kernel

private def box19941_28_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram99_left.bind (run row19941Orientation.signs 4 0x653263b8b6717031))).map Grid.toRows)
private def box19941_28_gram100_run0 : Option (Grid 12) := box19941_28_gram100_run0Rows.map Grid.ofRows
private theorem box19941_28_gram100_run0_eq : (box19941_28_gram99_left.bind (run row19941Orientation.signs 4 0x653263b8b6717031)) = box19941_28_gram100_run0 := by decide +kernel

private theorem box19941_28_gram100_run : box19941_28_gram99_left.bind (run row19941Orientation.signs 4 0x653263b8b6717031) = box19941_28_gram100_run0 :=
  box19941_28_gram100_run0_eq

private def box19941_28_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram100_run0 0 0 1 11 (56960603122823) false).map Grid.toRows)
private def box19941_28_gram100_left : Option (Grid 12) := box19941_28_gram100_leftRows.map Grid.ofRows
private theorem box19941_28_gram100_left_eq : splitChild? row19941Orientation.signs box19941_28_gram100_run0 0 0 1 11 (56960603122823) false = box19941_28_gram100_left := by decide +kernel

private def box19941_28_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram100_run0 0 0 1 11 (56960603122823) true).map Grid.toRows)
private def box19941_28_gram100_right : Option (Grid 12) := box19941_28_gram100_rightRows.map Grid.ofRows
private theorem box19941_28_gram100_right_eq : splitChild? row19941Orientation.signs box19941_28_gram100_run0 0 0 1 11 (56960603122823) true = box19941_28_gram100_right := by decide +kernel

private def box19941_28_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram100_left.bind (run row19941Orientation.signs 18 0x61b061b46532b67184b064b061b0632071baa1b4b652605250b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_28_gram101_run0 : Option (Grid 12) := box19941_28_gram101_run0Rows.map Grid.ofRows
private theorem box19941_28_gram101_run0_eq : (box19941_28_gram100_left.bind (run row19941Orientation.signs 18 0x61b061b46532b67184b064b061b0632071baa1b4b652605250b140b1b671b251b731b031)) = box19941_28_gram101_run0 := by decide +kernel

private theorem box19941_28_gram101_run : box19941_28_gram100_left.bind (run row19941Orientation.signs 18 0x61b061b46532b67184b064b061b0632071baa1b4b652605250b140b1b671b251b731b031) = box19941_28_gram101_run0 :=
  box19941_28_gram101_run0_eq

private def box19941_28_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram101_run0 0 0 3 11 (-135870877542344) false).map Grid.toRows)
private def box19941_28_gram101_left : Option (Grid 12) := box19941_28_gram101_leftRows.map Grid.ofRows
private theorem box19941_28_gram101_left_eq : splitChild? row19941Orientation.signs box19941_28_gram101_run0 0 0 3 11 (-135870877542344) false = box19941_28_gram101_left := by decide +kernel

private def box19941_28_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram101_run0 0 0 3 11 (-135870877542344) true).map Grid.toRows)
private def box19941_28_gram101_right : Option (Grid 12) := box19941_28_gram101_rightRows.map Grid.ofRows
private theorem box19941_28_gram101_right_eq : splitChild? row19941Orientation.signs box19941_28_gram101_run0 0 0 3 11 (-135870877542344) true = box19941_28_gram101_right := by decide +kernel

private def box19941_28_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram101_left.bind (run row19941Orientation.signs 32 0xb861b64081306498849661b460b48694809486b39062b6526152653264b192b160b1b671b961b25184b063b061b06370b94021303210b26561b460b4918481738073215353629062b6526052653264b163b150b140b1b671b2519041b031703184b021306120321071ba60b4918487b381b380b3b073215353b140b1b671b731b031))).map Grid.toRows)
private def box19941_28_gram102_run0 : Option (Grid 12) := box19941_28_gram102_run0Rows.map Grid.ofRows
private theorem box19941_28_gram102_run0_eq : (box19941_28_gram101_left.bind (run row19941Orientation.signs 32 0xb861b64081306498849661b460b48694809486b39062b6526152653264b192b160b1b671b961b25184b063b061b06370b94021303210b26561b460b4918481738073215353629062b6526052653264b163b150b140b1b671b2519041b031703184b021306120321071ba60b4918487b381b380b3b073215353b140b1b671b731b031)) = box19941_28_gram102_run0 := by decide +kernel

private def box19941_28_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram102_run0.bind (run row19941Orientation.signs 32 0xb861b64081306498849661b460b48694809486b39062b6526152653264b192b160b1b671b961b25184b063b061b06370b94021303210b26561b460b4918481738073))).map Grid.toRows)
private def box19941_28_gram102_run32 : Option (Grid 12) := box19941_28_gram102_run32Rows.map Grid.ofRows
private theorem box19941_28_gram102_run32_eq : (box19941_28_gram102_run0.bind (run row19941Orientation.signs 32 0xb861b64081306498849661b460b48694809486b39062b6526152653264b192b160b1b671b961b25184b063b061b06370b94021303210b26561b460b4918481738073)) = box19941_28_gram102_run32 := by decide +kernel

private def box19941_28_gram102_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram102_run32.bind (run row19941Orientation.signs 1 0xb861))).map Grid.toRows)
private def box19941_28_gram102_run64 : Option (Grid 12) := box19941_28_gram102_run64Rows.map Grid.ofRows
private theorem box19941_28_gram102_run64_eq : (box19941_28_gram102_run32.bind (run row19941Orientation.signs 1 0xb861)) = box19941_28_gram102_run64 := by decide +kernel

private theorem box19941_28_gram102_run : box19941_28_gram101_left.bind (run row19941Orientation.signs 65 0xb861b64081306498849661b460b48694809486b39062b6526152653264b192b160b1b671b961b25184b063b061b06370b94021303210b26561b460b4918481738073215353629062b6526052653264b163b150b140b1b671b2519041b031703184b021306120321071ba60b4918487b381b380b3b073215353b140b1b671b731b031) = box19941_28_gram102_run64 :=
  run_from_eq row19941Orientation.signs 32 33 0xb861b64081306498849661b460b48694809486b39062b6526152653264b192b160b1b671b961b25184b063b061b06370b94021303210b26561b460b4918481738073215353629062b6526052653264b163b150b140b1b671b2519041b031703184b021306120321071ba60b4918487b381b380b3b073215353b140b1b671b731b031 box19941_28_gram102_run0_eq (run_from_eq row19941Orientation.signs 32 1 0xb861b64081306498849661b460b48694809486b39062b6526152653264b192b160b1b671b961b25184b063b061b06370b94021303210b26561b460b4918481738073 box19941_28_gram102_run32_eq (box19941_28_gram102_run64_eq))

def box19941_28_gram102 : Tree 12 := .close 65 0xb861b64081306498849661b460b48694809486b39062b6526152653264b192b160b1b671b961b25184b063b061b06370b94021303210b26561b460b4918481738073215353629062b6526052653264b163b150b140b1b671b2519041b031703184b021306120321071ba60b4918487b381b380b3b073215353b140b1b671b731b031
private theorem box19941_28_gram102_checked : box19941_28_gram102.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram101_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram102_run (by decide +kernel)

private def box19941_28_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram101_right.bind (run row19941Orientation.signs 21 0x6530631061b460b450626052653264b153b160b1b671635161b0531071ba605260b150b140b1b731b031))).map Grid.toRows)
private def box19941_28_gram103_run0 : Option (Grid 12) := box19941_28_gram103_run0Rows.map Grid.ofRows
private theorem box19941_28_gram103_run0_eq : (box19941_28_gram101_right.bind (run row19941Orientation.signs 21 0x6530631061b460b450626052653264b153b160b1b671635161b0531071ba605260b150b140b1b731b031)) = box19941_28_gram103_run0 := by decide +kernel

private theorem box19941_28_gram103_run : box19941_28_gram101_right.bind (run row19941Orientation.signs 21 0x6530631061b460b450626052653264b153b160b1b671635161b0531071ba605260b150b140b1b731b031) = box19941_28_gram103_run0 :=
  box19941_28_gram103_run0_eq

def box19941_28_gram103 : Tree 12 := .close 21 0x6530631061b460b450626052653264b153b160b1b671635161b0531071ba605260b150b140b1b731b031
private theorem box19941_28_gram103_checked : box19941_28_gram103.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram101_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram103_run (by decide +kernel)

def box19941_28_gram101 : Tree 12 := .split 18 0x61b061b46532b67184b064b061b0632071baa1b4b652605250b140b1b671b251b731b031 3 11 (-135870877542344) box19941_28_gram102 box19941_28_gram103
private theorem box19941_28_gram101_checked : box19941_28_gram101.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram100_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram101_run box19941_28_gram101_left_eq box19941_28_gram101_right_eq box19941_28_gram102_checked box19941_28_gram103_checked

private def box19941_28_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram100_right.bind (run row19941Orientation.signs 32 0x60b42153b67121306120321060b42153b67121306120321060b42153b67121306120321060b42153b652605250b140b170312130321071baa1b4b073215354b153b1b671b251b731b031))).map Grid.toRows)
private def box19941_28_gram104_run0 : Option (Grid 12) := box19941_28_gram104_run0Rows.map Grid.ofRows
private theorem box19941_28_gram104_run0_eq : (box19941_28_gram100_right.bind (run row19941Orientation.signs 32 0x60b42153b67121306120321060b42153b67121306120321060b42153b67121306120321060b42153b652605250b140b170312130321071baa1b4b073215354b153b1b671b251b731b031)) = box19941_28_gram104_run0 := by decide +kernel

private def box19941_28_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram104_run0.bind (run row19941Orientation.signs 5 0x60b42153b67121306120))).map Grid.toRows)
private def box19941_28_gram104_run32 : Option (Grid 12) := box19941_28_gram104_run32Rows.map Grid.ofRows
private theorem box19941_28_gram104_run32_eq : (box19941_28_gram104_run0.bind (run row19941Orientation.signs 5 0x60b42153b67121306120)) = box19941_28_gram104_run32 := by decide +kernel

private theorem box19941_28_gram104_run : box19941_28_gram100_right.bind (run row19941Orientation.signs 37 0x60b42153b67121306120321060b42153b67121306120321060b42153b67121306120321060b42153b652605250b140b170312130321071baa1b4b073215354b153b1b671b251b731b031) = box19941_28_gram104_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0x60b42153b67121306120321060b42153b67121306120321060b42153b67121306120321060b42153b652605250b140b170312130321071baa1b4b073215354b153b1b671b251b731b031 box19941_28_gram104_run0_eq (box19941_28_gram104_run32_eq)

private def box19941_28_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram104_run32 0 0 3 11 (-135870877542344) false).map Grid.toRows)
private def box19941_28_gram104_left : Option (Grid 12) := box19941_28_gram104_leftRows.map Grid.ofRows
private theorem box19941_28_gram104_left_eq : splitChild? row19941Orientation.signs box19941_28_gram104_run32 0 0 3 11 (-135870877542344) false = box19941_28_gram104_left := by decide +kernel

private def box19941_28_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram104_run32 0 0 3 11 (-135870877542344) true).map Grid.toRows)
private def box19941_28_gram104_right : Option (Grid 12) := box19941_28_gram104_rightRows.map Grid.ofRows
private theorem box19941_28_gram104_right_eq : splitChild? row19941Orientation.signs box19941_28_gram104_run32 0 0 3 11 (-135870877542344) true = box19941_28_gram104_right := by decide +kernel

private def box19941_28_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram104_left.bind (run row19941Orientation.signs 30 0x10535362536150212130321061b421535362b65261526532b25164b063b063702130321060b4b0732153b65253b140b1b671b251b731b03121303210))).map Grid.toRows)
private def box19941_28_gram105_run0 : Option (Grid 12) := box19941_28_gram105_run0Rows.map Grid.ofRows
private theorem box19941_28_gram105_run0_eq : (box19941_28_gram104_left.bind (run row19941Orientation.signs 30 0x10535362536150212130321061b421535362b65261526532b25164b063b063702130321060b4b0732153b65253b140b1b671b251b731b03121303210)) = box19941_28_gram105_run0 := by decide +kernel

private theorem box19941_28_gram105_run : box19941_28_gram104_left.bind (run row19941Orientation.signs 30 0x10535362536150212130321061b421535362b65261526532b25164b063b063702130321060b4b0732153b65253b140b1b671b251b731b03121303210) = box19941_28_gram105_run0 :=
  box19941_28_gram105_run0_eq

def box19941_28_gram105 : Tree 12 := .close 30 0x10535362536150212130321061b421535362b65261526532b25164b063b063702130321060b4b0732153b65253b140b1b671b251b731b03121303210
private theorem box19941_28_gram105_checked : box19941_28_gram105.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram104_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram105_run (by decide +kernel)

private def box19941_28_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram104_right.bind (run row19941Orientation.signs 27 0x5062654060b4b05450626052653264b1b67163b061b06370321060b42153b6526052653250b140b1b671b251b0316370213061203210))).map Grid.toRows)
private def box19941_28_gram106_run0 : Option (Grid 12) := box19941_28_gram106_run0Rows.map Grid.ofRows
private theorem box19941_28_gram106_run0_eq : (box19941_28_gram104_right.bind (run row19941Orientation.signs 27 0x5062654060b4b05450626052653264b1b67163b061b06370321060b42153b6526052653250b140b1b671b251b0316370213061203210)) = box19941_28_gram106_run0 := by decide +kernel

private theorem box19941_28_gram106_run : box19941_28_gram104_right.bind (run row19941Orientation.signs 27 0x5062654060b4b05450626052653264b1b67163b061b06370321060b42153b6526052653250b140b1b671b251b0316370213061203210) = box19941_28_gram106_run0 :=
  box19941_28_gram106_run0_eq

def box19941_28_gram106 : Tree 12 := .close 27 0x5062654060b4b05450626052653264b1b67163b061b06370321060b42153b6526052653250b140b1b671b251b0316370213061203210
private theorem box19941_28_gram106_checked : box19941_28_gram106.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram104_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram106_run (by decide +kernel)

def box19941_28_gram104 : Tree 12 := .split 37 0x60b42153b67121306120321060b42153b67121306120321060b42153b67121306120321060b42153b652605250b140b170312130321071baa1b4b073215354b153b1b671b251b731b031 3 11 (-135870877542344) box19941_28_gram105 box19941_28_gram106
private theorem box19941_28_gram104_checked : box19941_28_gram104.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram100_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram104_run box19941_28_gram104_left_eq box19941_28_gram104_right_eq box19941_28_gram105_checked box19941_28_gram106_checked

def box19941_28_gram100 : Tree 12 := .split 4 0x653263b8b6717031 1 11 (56960603122823) box19941_28_gram101 box19941_28_gram104
private theorem box19941_28_gram100_checked : box19941_28_gram100.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram99_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram100_run box19941_28_gram100_left_eq box19941_28_gram100_right_eq box19941_28_gram101_checked box19941_28_gram104_checked

private def box19941_28_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram99_right.bind (run row19941Orientation.signs 7 0xb1a7b7a1b74174ba71baa1b474b1))).map Grid.toRows)
private def box19941_28_gram107_run0 : Option (Grid 12) := box19941_28_gram107_run0Rows.map Grid.ofRows
private theorem box19941_28_gram107_run0_eq : (box19941_28_gram99_right.bind (run row19941Orientation.signs 7 0xb1a7b7a1b74174ba71baa1b474b1)) = box19941_28_gram107_run0 := by decide +kernel

private theorem box19941_28_gram107_run : box19941_28_gram99_right.bind (run row19941Orientation.signs 7 0xb1a7b7a1b74174ba71baa1b474b1) = box19941_28_gram107_run0 :=
  box19941_28_gram107_run0_eq

def box19941_28_gram107 : Tree 12 := .close 7 0xb1a7b7a1b74174ba71baa1b474b1
private theorem box19941_28_gram107_checked : box19941_28_gram107.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram99_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram107_run (by decide +kernel)

def box19941_28_gram99 : Tree 12 := .split 7 0xb0737081657171ba87b381b3b731 4 11 (62597051295646) box19941_28_gram100 box19941_28_gram107
private theorem box19941_28_gram99_checked : box19941_28_gram99.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram98_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram99_run box19941_28_gram99_left_eq box19941_28_gram99_right_eq box19941_28_gram100_checked box19941_28_gram107_checked

private def box19941_28_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram98_right.bind (run row19941Orientation.signs 32 0x42b561b486942153b652b25164b0b6802130321086942153b6526052653260b16351b25164b061b0b68021303210869464b061532153b652605265326032b6716351b25184b061b021303210b65260526532b671b2518031213063206120321081b321536052653243b081b0652063205310605250b140b1b031b073708187b381b3))).map Grid.toRows)
private def box19941_28_gram108_run0 : Option (Grid 12) := box19941_28_gram108_run0Rows.map Grid.ofRows
private theorem box19941_28_gram108_run0_eq : (box19941_28_gram98_right.bind (run row19941Orientation.signs 32 0x42b561b486942153b652b25164b0b6802130321086942153b6526052653260b16351b25164b061b0b68021303210869464b061532153b652605265326032b6716351b25184b061b021303210b65260526532b671b2518031213063206120321081b321536052653243b081b0652063205310605250b140b1b031b073708187b381b3)) = box19941_28_gram108_run0 := by decide +kernel

private def box19941_28_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram108_run0.bind (run row19941Orientation.signs 32 0x42b561b486942153b652b25164b0b6802130321086942153b6526052653260b16351b25164b061b0b68021303210869464b061532153b652605265326032b6716351))).map Grid.toRows)
private def box19941_28_gram108_run32 : Option (Grid 12) := box19941_28_gram108_run32Rows.map Grid.ofRows
private theorem box19941_28_gram108_run32_eq : (box19941_28_gram108_run0.bind (run row19941Orientation.signs 32 0x42b561b486942153b652b25164b0b6802130321086942153b6526052653260b16351b25164b061b0b68021303210869464b061532153b652605265326032b6716351)) = box19941_28_gram108_run32 := by decide +kernel

private def box19941_28_gram108_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram108_run32.bind (run row19941Orientation.signs 1 0x42b5))).map Grid.toRows)
private def box19941_28_gram108_run64 : Option (Grid 12) := box19941_28_gram108_run64Rows.map Grid.ofRows
private theorem box19941_28_gram108_run64_eq : (box19941_28_gram108_run32.bind (run row19941Orientation.signs 1 0x42b5)) = box19941_28_gram108_run64 := by decide +kernel

private theorem box19941_28_gram108_run : box19941_28_gram98_right.bind (run row19941Orientation.signs 65 0x42b561b486942153b652b25164b0b6802130321086942153b6526052653260b16351b25164b061b0b68021303210869464b061532153b652605265326032b6716351b25184b061b021303210b65260526532b671b2518031213063206120321081b321536052653243b081b0652063205310605250b140b1b031b073708187b381b3) = box19941_28_gram108_run64 :=
  run_from_eq row19941Orientation.signs 32 33 0x42b561b486942153b652b25164b0b6802130321086942153b6526052653260b16351b25164b061b0b68021303210869464b061532153b652605265326032b6716351b25184b061b021303210b65260526532b671b2518031213063206120321081b321536052653243b081b0652063205310605250b140b1b031b073708187b381b3 box19941_28_gram108_run0_eq (run_from_eq row19941Orientation.signs 32 1 0x42b561b486942153b652b25164b0b6802130321086942153b6526052653260b16351b25164b061b0b68021303210869464b061532153b652605265326032b6716351 box19941_28_gram108_run32_eq (box19941_28_gram108_run64_eq))

private def box19941_28_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram108_run64 0 0 4 11 (62597051295646) false).map Grid.toRows)
private def box19941_28_gram108_left : Option (Grid 12) := box19941_28_gram108_leftRows.map Grid.ofRows
private theorem box19941_28_gram108_left_eq : splitChild? row19941Orientation.signs box19941_28_gram108_run64 0 0 4 11 (62597051295646) false = box19941_28_gram108_left := by decide +kernel

private def box19941_28_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram108_run64 0 0 4 11 (62597051295646) true).map Grid.toRows)
private def box19941_28_gram108_right : Option (Grid 12) := box19941_28_gram108_rightRows.map Grid.ofRows
private theorem box19941_28_gram108_right_eq : splitChild? row19941Orientation.signs box19941_28_gram108_run64 0 0 4 11 (62597051295646) true = box19941_28_gram108_right := by decide +kernel

private def box19941_28_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram108_left.bind (run row19941Orientation.signs 19 0x81308094906260b161b4924343519041b68042b5b265869493849184425354b143b140b184b0))).map Grid.toRows)
private def box19941_28_gram109_run0 : Option (Grid 12) := box19941_28_gram109_run0Rows.map Grid.ofRows
private theorem box19941_28_gram109_run0_eq : (box19941_28_gram108_left.bind (run row19941Orientation.signs 19 0x81308094906260b161b4924343519041b68042b5b265869493849184425354b143b140b184b0)) = box19941_28_gram109_run0 := by decide +kernel

private theorem box19941_28_gram109_run : box19941_28_gram108_left.bind (run row19941Orientation.signs 19 0x81308094906260b161b4924343519041b68042b5b265869493849184425354b143b140b184b0) = box19941_28_gram109_run0 :=
  box19941_28_gram109_run0_eq

def box19941_28_gram109 : Tree 12 := .close 19 0x81308094906260b161b4924343519041b68042b5b265869493849184425354b143b140b184b0
private theorem box19941_28_gram109_checked : box19941_28_gram109.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram108_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram109_run (by decide +kernel)

private def box19941_28_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram108_right.bind (run row19941Orientation.signs 32 0x8496869486b064b0b680b64060b486946052653264b1b6a1a671635161b0b68071baa1b461b48694b6526052653260b16351b25184b064b061b0b68021303210))).map Grid.toRows)
private def box19941_28_gram110_run0 : Option (Grid 12) := box19941_28_gram110_run0Rows.map Grid.ofRows
private theorem box19941_28_gram110_run0_eq : (box19941_28_gram108_right.bind (run row19941Orientation.signs 32 0x8496869486b064b0b680b64060b486946052653264b1b6a1a671635161b0b68071baa1b461b48694b6526052653260b16351b25184b064b061b0b68021303210)) = box19941_28_gram110_run0 := by decide +kernel

private theorem box19941_28_gram110_run : box19941_28_gram108_right.bind (run row19941Orientation.signs 32 0x8496869486b064b0b680b64060b486946052653264b1b6a1a671635161b0b68071baa1b461b48694b6526052653260b16351b25184b064b061b0b68021303210) = box19941_28_gram110_run0 :=
  box19941_28_gram110_run0_eq

def box19941_28_gram110 : Tree 12 := .close 32 0x8496869486b064b0b680b64060b486946052653264b1b6a1a671635161b0b68071baa1b461b48694b6526052653260b16351b25184b064b061b0b68021303210
private theorem box19941_28_gram110_checked : box19941_28_gram110.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram108_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram110_run (by decide +kernel)

def box19941_28_gram108 : Tree 12 := .split 65 0x42b561b486942153b652b25164b0b6802130321086942153b6526052653260b16351b25164b061b0b68021303210869464b061532153b652605265326032b6716351b25184b061b021303210b65260526532b671b2518031213063206120321081b321536052653243b081b0652063205310605250b140b1b031b073708187b381b3 4 11 (62597051295646) box19941_28_gram109 box19941_28_gram110
private theorem box19941_28_gram108_checked : box19941_28_gram108.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram98_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram108_run box19941_28_gram108_left_eq box19941_28_gram108_right_eq box19941_28_gram109_checked box19941_28_gram110_checked

def box19941_28_gram98 : Tree 12 := .split 3 0xa1b4b051b731 3 11 (-130234429369521) box19941_28_gram99 box19941_28_gram108
theorem box19941_28_gram98_checked : box19941_28_gram98.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram97_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram98_run box19941_28_gram98_left_eq box19941_28_gram98_right_eq box19941_28_gram99_checked box19941_28_gram108_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
