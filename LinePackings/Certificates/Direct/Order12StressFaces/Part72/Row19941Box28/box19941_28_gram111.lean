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
private def box19941_28_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram97_right.bind (run row19941Orientation.signs 9 0x70816571a05174baa1b487b381b3b731b031))).map Grid.toRows)
private def box19941_28_gram111_run0 : Option (Grid 12) := box19941_28_gram111_run0Rows.map Grid.ofRows
private theorem box19941_28_gram111_run0_eq : (box19941_28_gram97_right.bind (run row19941Orientation.signs 9 0x70816571a05174baa1b487b381b3b731b031)) = box19941_28_gram111_run0 := by decide +kernel

private theorem box19941_28_gram111_run : box19941_28_gram97_right.bind (run row19941Orientation.signs 9 0x70816571a05174baa1b487b381b3b731b031) = box19941_28_gram111_run0 :=
  box19941_28_gram111_run0_eq

private def box19941_28_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram111_run0 0 0 3 11 (-130234429369521) false).map Grid.toRows)
private def box19941_28_gram111_left : Option (Grid 12) := box19941_28_gram111_leftRows.map Grid.ofRows
private theorem box19941_28_gram111_left_eq : splitChild? row19941Orientation.signs box19941_28_gram111_run0 0 0 3 11 (-130234429369521) false = box19941_28_gram111_left := by decide +kernel

private def box19941_28_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram111_run0 0 0 3 11 (-130234429369521) true).map Grid.toRows)
private def box19941_28_gram111_right : Option (Grid 12) := box19941_28_gram111_rightRows.map Grid.ofRows
private theorem box19941_28_gram111_right_eq : splitChild? row19941Orientation.signs box19941_28_gram111_run0 0 0 3 11 (-130234429369521) true = box19941_28_gram111_right := by decide +kernel

private def box19941_28_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram111_left.bind (run row19941Orientation.signs 21 0x2153b6526052653250b1b9748173b073b251703174ba71ba63b870b487b381b3b07353b1b671b731b031))).map Grid.toRows)
private def box19941_28_gram112_run0 : Option (Grid 12) := box19941_28_gram112_run0Rows.map Grid.ofRows
private theorem box19941_28_gram112_run0_eq : (box19941_28_gram111_left.bind (run row19941Orientation.signs 21 0x2153b6526052653250b1b9748173b073b251703174ba71ba63b870b487b381b3b07353b1b671b731b031)) = box19941_28_gram112_run0 := by decide +kernel

private theorem box19941_28_gram112_run : box19941_28_gram111_left.bind (run row19941Orientation.signs 21 0x2153b6526052653250b1b9748173b073b251703174ba71ba63b870b487b381b3b07353b1b671b731b031) = box19941_28_gram112_run0 :=
  box19941_28_gram112_run0_eq

private def box19941_28_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram112_run0 0 0 4 11 (62597051295646) false).map Grid.toRows)
private def box19941_28_gram112_left : Option (Grid 12) := box19941_28_gram112_leftRows.map Grid.ofRows
private theorem box19941_28_gram112_left_eq : splitChild? row19941Orientation.signs box19941_28_gram112_run0 0 0 4 11 (62597051295646) false = box19941_28_gram112_left := by decide +kernel

private def box19941_28_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram112_run0 0 0 4 11 (62597051295646) true).map Grid.toRows)
private def box19941_28_gram112_right : Option (Grid 12) := box19941_28_gram112_rightRows.map Grid.ofRows
private theorem box19941_28_gram112_right_eq : splitChild? row19941Orientation.signs box19941_28_gram112_run0 0 0 4 11 (62597051295646) true = box19941_28_gram112_right := by decide +kernel

private def box19941_28_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram112_left.bind (run row19941Orientation.signs 32 0xb094b084906292318490b98093b891b4906292b1b980b940906292b1b980b26560b49084906292b1b67190416120b26560b49184653263b1b67184b06120b6a760b4a674807364b1b671b251703121306120321071baa1b461b460b4215364b140b121303210))).map Grid.toRows)
private def box19941_28_gram113_run0 : Option (Grid 12) := box19941_28_gram113_run0Rows.map Grid.ofRows
private theorem box19941_28_gram113_run0_eq : (box19941_28_gram112_left.bind (run row19941Orientation.signs 32 0xb094b084906292318490b98093b891b4906292b1b980b940906292b1b980b26560b49084906292b1b67190416120b26560b49184653263b1b67184b06120b6a760b4a674807364b1b671b251703121306120321071baa1b461b460b4215364b140b121303210)) = box19941_28_gram113_run0 := by decide +kernel

private def box19941_28_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram113_run0.bind (run row19941Orientation.signs 19 0xb094b084906292318490b98093b891b4906292b1b980b940906292b1b980b26560b490849062))).map Grid.toRows)
private def box19941_28_gram113_run32 : Option (Grid 12) := box19941_28_gram113_run32Rows.map Grid.ofRows
private theorem box19941_28_gram113_run32_eq : (box19941_28_gram113_run0.bind (run row19941Orientation.signs 19 0xb094b084906292318490b98093b891b4906292b1b980b940906292b1b980b26560b490849062)) = box19941_28_gram113_run32 := by decide +kernel

private theorem box19941_28_gram113_run : box19941_28_gram112_left.bind (run row19941Orientation.signs 51 0xb094b084906292318490b98093b891b4906292b1b980b940906292b1b980b26560b49084906292b1b67190416120b26560b49184653263b1b67184b06120b6a760b4a674807364b1b671b251703121306120321071baa1b461b460b4215364b140b121303210) = box19941_28_gram113_run32 :=
  run_from_eq row19941Orientation.signs 32 19 0xb094b084906292318490b98093b891b4906292b1b980b940906292b1b980b26560b49084906292b1b67190416120b26560b49184653263b1b67184b06120b6a760b4a674807364b1b671b251703121306120321071baa1b461b460b4215364b140b121303210 box19941_28_gram113_run0_eq (box19941_28_gram113_run32_eq)

def box19941_28_gram113 : Tree 12 := .close 51 0xb094b084906292318490b98093b891b4906292b1b980b940906292b1b980b26560b49084906292b1b67190416120b26560b49184653263b1b67184b06120b6a760b4a674807364b1b671b251703121306120321071baa1b461b460b4215364b140b121303210
private theorem box19941_28_gram113_checked : box19941_28_gram113.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram112_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram113_run (by decide +kernel)

private def box19941_28_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram112_right.bind (run row19941Orientation.signs 32 0x809480739062926184b061b460b49274917487b380736152653264b192b1b671b251b7414231637072407230213061207210321074bab6a742b521b5b26597b460b49184b974a67487b374b164b1b7a1b6714371b251b741703184b021306120321074ba71baa1b461b460b4215374b164b154b143b140b1b671213061203210))).map Grid.toRows)
private def box19941_28_gram114_run0 : Option (Grid 12) := box19941_28_gram114_run0Rows.map Grid.ofRows
private theorem box19941_28_gram114_run0_eq : (box19941_28_gram112_right.bind (run row19941Orientation.signs 32 0x809480739062926184b061b460b49274917487b380736152653264b192b1b671b251b7414231637072407230213061207210321074bab6a742b521b5b26597b460b49184b974a67487b374b164b1b7a1b6714371b251b741703184b021306120321074ba71baa1b461b460b4215374b164b154b143b140b1b671213061203210)) = box19941_28_gram114_run0 := by decide +kernel

private def box19941_28_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram114_run0.bind (run row19941Orientation.signs 32 0x809480739062926184b061b460b49274917487b380736152653264b192b1b671b251b7414231637072407230213061207210321074bab6a742b521b5b26597b4))).map Grid.toRows)
private def box19941_28_gram114_run32 : Option (Grid 12) := box19941_28_gram114_run32Rows.map Grid.ofRows
private theorem box19941_28_gram114_run32_eq : (box19941_28_gram114_run0.bind (run row19941Orientation.signs 32 0x809480739062926184b061b460b49274917487b380736152653264b192b1b671b251b7414231637072407230213061207210321074bab6a742b521b5b26597b4)) = box19941_28_gram114_run32 := by decide +kernel

private theorem box19941_28_gram114_run : box19941_28_gram112_right.bind (run row19941Orientation.signs 64 0x809480739062926184b061b460b49274917487b380736152653264b192b1b671b251b7414231637072407230213061207210321074bab6a742b521b5b26597b460b49184b974a67487b374b164b1b7a1b6714371b251b741703184b021306120321074ba71baa1b461b460b4215374b164b154b143b140b1b671213061203210) = box19941_28_gram114_run32 :=
  run_from_eq row19941Orientation.signs 32 32 0x809480739062926184b061b460b49274917487b380736152653264b192b1b671b251b7414231637072407230213061207210321074bab6a742b521b5b26597b460b49184b974a67487b374b164b1b7a1b6714371b251b741703184b021306120321074ba71baa1b461b460b4215374b164b154b143b140b1b671213061203210 box19941_28_gram114_run0_eq (box19941_28_gram114_run32_eq)

def box19941_28_gram114 : Tree 12 := .close 64 0x809480739062926184b061b460b49274917487b380736152653264b192b1b671b251b7414231637072407230213061207210321074bab6a742b521b5b26597b460b49184b974a67487b374b164b1b7a1b6714371b251b741703184b021306120321074ba71baa1b461b460b4215374b164b154b143b140b1b671213061203210
private theorem box19941_28_gram114_checked : box19941_28_gram114.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram112_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram114_run (by decide +kernel)

def box19941_28_gram112 : Tree 12 := .split 21 0x2153b6526052653250b1b9748173b073b251703174ba71ba63b870b487b381b3b07353b1b671b731b031 4 11 (62597051295646) box19941_28_gram113 box19941_28_gram114
private theorem box19941_28_gram112_checked : box19941_28_gram112.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram111_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram112_run box19941_28_gram112_left_eq box19941_28_gram112_right_eq box19941_28_gram113_checked box19941_28_gram114_checked

private def box19941_28_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram111_right.bind (run row19941Orientation.signs 8 0x65716120605250b1b073708187b381b3))).map Grid.toRows)
private def box19941_28_gram115_run0 : Option (Grid 12) := box19941_28_gram115_run0Rows.map Grid.ofRows
private theorem box19941_28_gram115_run0_eq : (box19941_28_gram111_right.bind (run row19941Orientation.signs 8 0x65716120605250b1b073708187b381b3)) = box19941_28_gram115_run0 := by decide +kernel

private theorem box19941_28_gram115_run : box19941_28_gram111_right.bind (run row19941Orientation.signs 8 0x65716120605250b1b073708187b381b3) = box19941_28_gram115_run0 :=
  box19941_28_gram115_run0_eq

private def box19941_28_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram115_run0 0 0 4 11 (62597051295646) false).map Grid.toRows)
private def box19941_28_gram115_left : Option (Grid 12) := box19941_28_gram115_leftRows.map Grid.ofRows
private theorem box19941_28_gram115_left_eq : splitChild? row19941Orientation.signs box19941_28_gram115_run0 0 0 4 11 (62597051295646) false = box19941_28_gram115_left := by decide +kernel

private def box19941_28_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram115_run0 0 0 4 11 (62597051295646) true).map Grid.toRows)
private def box19941_28_gram115_right : Option (Grid 12) := box19941_28_gram115_rightRows.map Grid.ofRows
private theorem box19941_28_gram115_right_eq : splitChild? row19941Orientation.signs box19941_28_gram115_run0 0 0 4 11 (62597051295646) true = box19941_28_gram115_right := by decide +kernel

private def box19941_28_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram115_left.bind (run row19941Orientation.signs 11 0x61206052653250b16320b07360527031708171baa1b4))).map Grid.toRows)
private def box19941_28_gram116_run0 : Option (Grid 12) := box19941_28_gram116_run0Rows.map Grid.ofRows
private theorem box19941_28_gram116_run0_eq : (box19941_28_gram115_left.bind (run row19941Orientation.signs 11 0x61206052653250b16320b07360527031708171baa1b4)) = box19941_28_gram116_run0 := by decide +kernel

private theorem box19941_28_gram116_run : box19941_28_gram115_left.bind (run row19941Orientation.signs 11 0x61206052653250b16320b07360527031708171baa1b4) = box19941_28_gram116_run0 :=
  box19941_28_gram116_run0_eq

private def box19941_28_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram116_run0 0 0 1 11 (68233499468469) false).map Grid.toRows)
private def box19941_28_gram116_left : Option (Grid 12) := box19941_28_gram116_leftRows.map Grid.ofRows
private theorem box19941_28_gram116_left_eq : splitChild? row19941Orientation.signs box19941_28_gram116_run0 0 0 1 11 (68233499468469) false = box19941_28_gram116_left := by decide +kernel

private def box19941_28_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram116_run0 0 0 1 11 (68233499468469) true).map Grid.toRows)
private def box19941_28_gram116_right : Option (Grid 12) := box19941_28_gram116_rightRows.map Grid.ofRows
private theorem box19941_28_gram116_right_eq : splitChild? row19941Orientation.signs box19941_28_gram116_run0 0 0 1 11 (68233499468469) true = box19941_28_gram116_right := by decide +kernel

private def box19941_28_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram116_left.bind (run row19941Orientation.signs 32 0xb460b640b630b054506260526532b6a1635161b0b680321061b460b4869421536052653264b1b6a16351534161b0b680a63061b4869460526532b671635184b064b061b0431071baa1b480b3b652605254b1a3b1a0b150b140b1b671b251b051b731b031))).map Grid.toRows)
private def box19941_28_gram117_run0 : Option (Grid 12) := box19941_28_gram117_run0Rows.map Grid.ofRows
private theorem box19941_28_gram117_run0_eq : (box19941_28_gram116_left.bind (run row19941Orientation.signs 32 0xb460b640b630b054506260526532b6a1635161b0b680321061b460b4869421536052653264b1b6a16351534161b0b680a63061b4869460526532b671635184b064b061b0431071baa1b480b3b652605254b1a3b1a0b150b140b1b671b251b051b731b031)) = box19941_28_gram117_run0 := by decide +kernel

private def box19941_28_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram117_run0.bind (run row19941Orientation.signs 18 0xb460b640b630b054506260526532b6a1635161b0b680321061b460b48694215360526532))).map Grid.toRows)
private def box19941_28_gram117_run32 : Option (Grid 12) := box19941_28_gram117_run32Rows.map Grid.ofRows
private theorem box19941_28_gram117_run32_eq : (box19941_28_gram117_run0.bind (run row19941Orientation.signs 18 0xb460b640b630b054506260526532b6a1635161b0b680321061b460b48694215360526532)) = box19941_28_gram117_run32 := by decide +kernel

private theorem box19941_28_gram117_run : box19941_28_gram116_left.bind (run row19941Orientation.signs 50 0xb460b640b630b054506260526532b6a1635161b0b680321061b460b4869421536052653264b1b6a16351534161b0b680a63061b4869460526532b671635184b064b061b0431071baa1b480b3b652605254b1a3b1a0b150b140b1b671b251b051b731b031) = box19941_28_gram117_run32 :=
  run_from_eq row19941Orientation.signs 32 18 0xb460b640b630b054506260526532b6a1635161b0b680321061b460b4869421536052653264b1b6a16351534161b0b680a63061b4869460526532b671635184b064b061b0431071baa1b480b3b652605254b1a3b1a0b150b140b1b671b251b051b731b031 box19941_28_gram117_run0_eq (box19941_28_gram117_run32_eq)

def box19941_28_gram117 : Tree 12 := .close 50 0xb460b640b630b054506260526532b6a1635161b0b680321061b460b4869421536052653264b1b6a16351534161b0b680a63061b4869460526532b671635184b064b061b0431071baa1b480b3b652605254b1a3b1a0b150b140b1b671b251b051b731b031
private theorem box19941_28_gram117_checked : box19941_28_gram117.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram116_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram117_run (by decide +kernel)

private def box19941_28_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram116_right.bind (run row19941Orientation.signs 32 0x64b1b6a761b4b671a6306120a0b460b46052653264b1a3b150b140b1b671a05184b06320612071baa5b4a1b460b4b073b652605254b150b140b1b671b251b051b731))).map Grid.toRows)
private def box19941_28_gram118_run0 : Option (Grid 12) := box19941_28_gram118_run0Rows.map Grid.ofRows
private theorem box19941_28_gram118_run0_eq : (box19941_28_gram116_right.bind (run row19941Orientation.signs 32 0x64b1b6a761b4b671a6306120a0b460b46052653264b1a3b150b140b1b671a05184b06320612071baa5b4a1b460b4b073b652605254b150b140b1b671b251b051b731)) = box19941_28_gram118_run0 := by decide +kernel

private def box19941_28_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram118_run0.bind (run row19941Orientation.signs 1 0x64b1))).map Grid.toRows)
private def box19941_28_gram118_run32 : Option (Grid 12) := box19941_28_gram118_run32Rows.map Grid.ofRows
private theorem box19941_28_gram118_run32_eq : (box19941_28_gram118_run0.bind (run row19941Orientation.signs 1 0x64b1)) = box19941_28_gram118_run32 := by decide +kernel

private theorem box19941_28_gram118_run : box19941_28_gram116_right.bind (run row19941Orientation.signs 33 0x64b1b6a761b4b671a6306120a0b460b46052653264b1a3b150b140b1b671a05184b06320612071baa5b4a1b460b4b073b652605254b150b140b1b671b251b051b731) = box19941_28_gram118_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x64b1b6a761b4b671a6306120a0b460b46052653264b1a3b150b140b1b671a05184b06320612071baa5b4a1b460b4b073b652605254b150b140b1b671b251b051b731 box19941_28_gram118_run0_eq (box19941_28_gram118_run32_eq)

private def box19941_28_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram118_run32 0 0 3 11 (-124597981196698) false).map Grid.toRows)
private def box19941_28_gram118_left : Option (Grid 12) := box19941_28_gram118_leftRows.map Grid.ofRows
private theorem box19941_28_gram118_left_eq : splitChild? row19941Orientation.signs box19941_28_gram118_run32 0 0 3 11 (-124597981196698) false = box19941_28_gram118_left := by decide +kernel

private def box19941_28_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram118_run32 0 0 3 11 (-124597981196698) true).map Grid.toRows)
private def box19941_28_gram118_right : Option (Grid 12) := box19941_28_gram118_rightRows.map Grid.ofRows
private theorem box19941_28_gram118_right_eq : splitChild? row19941Orientation.signs box19941_28_gram118_run32 0 0 3 11 (-124597981196698) true = box19941_28_gram118_right := by decide +kernel

private def box19941_28_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram118_left.bind (run row19941Orientation.signs 32 0x40988094906292b1b98184b0b980b940213032109076b26560b491848173807321536052653264b163b150b140b19781b671b2519041703184b021306120321071ba61b460b4918487b381b380b3b073215353b1b671b731b031))).map Grid.toRows)
private def box19941_28_gram119_run0 : Option (Grid 12) := box19941_28_gram119_run0Rows.map Grid.ofRows
private theorem box19941_28_gram119_run0_eq : (box19941_28_gram118_left.bind (run row19941Orientation.signs 32 0x40988094906292b1b98184b0b980b940213032109076b26560b491848173807321536052653264b163b150b140b19781b671b2519041703184b021306120321071ba61b460b4918487b381b380b3b073215353b1b671b731b031)) = box19941_28_gram119_run0 := by decide +kernel

private def box19941_28_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram119_run0.bind (run row19941Orientation.signs 13 0x40988094906292b1b98184b0b980b940213032109076b26560b4))).map Grid.toRows)
private def box19941_28_gram119_run32 : Option (Grid 12) := box19941_28_gram119_run32Rows.map Grid.ofRows
private theorem box19941_28_gram119_run32_eq : (box19941_28_gram119_run0.bind (run row19941Orientation.signs 13 0x40988094906292b1b98184b0b980b940213032109076b26560b4)) = box19941_28_gram119_run32 := by decide +kernel

private theorem box19941_28_gram119_run : box19941_28_gram118_left.bind (run row19941Orientation.signs 45 0x40988094906292b1b98184b0b980b940213032109076b26560b491848173807321536052653264b163b150b140b19781b671b2519041703184b021306120321071ba61b460b4918487b381b380b3b073215353b1b671b731b031) = box19941_28_gram119_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0x40988094906292b1b98184b0b980b940213032109076b26560b491848173807321536052653264b163b150b140b19781b671b2519041703184b021306120321071ba61b460b4918487b381b380b3b073215353b1b671b731b031 box19941_28_gram119_run0_eq (box19941_28_gram119_run32_eq)

def box19941_28_gram119 : Tree 12 := .close 45 0x40988094906292b1b98184b0b980b940213032109076b26560b491848173807321536052653264b163b150b140b19781b671b2519041703184b021306120321071ba61b460b4918487b381b380b3b073215353b1b671b731b031
private theorem box19941_28_gram119_checked : box19941_28_gram119.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram118_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram119_run (by decide +kernel)

private def box19941_28_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram118_right.bind (run row19941Orientation.signs 20 0x6540652060b4b654b0545062605264b1b6a1b67161b0b6a0a6306520a0b460b4605250b140b1b031))).map Grid.toRows)
private def box19941_28_gram120_run0 : Option (Grid 12) := box19941_28_gram120_run0Rows.map Grid.ofRows
private theorem box19941_28_gram120_run0_eq : (box19941_28_gram118_right.bind (run row19941Orientation.signs 20 0x6540652060b4b654b0545062605264b1b6a1b67161b0b6a0a6306520a0b460b4605250b140b1b031)) = box19941_28_gram120_run0 := by decide +kernel

private theorem box19941_28_gram120_run : box19941_28_gram118_right.bind (run row19941Orientation.signs 20 0x6540652060b4b654b0545062605264b1b6a1b67161b0b6a0a6306520a0b460b4605250b140b1b031) = box19941_28_gram120_run0 :=
  box19941_28_gram120_run0_eq

def box19941_28_gram120 : Tree 12 := .close 20 0x6540652060b4b654b0545062605264b1b6a1b67161b0b6a0a6306520a0b460b4605250b140b1b031
private theorem box19941_28_gram120_checked : box19941_28_gram120.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram118_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram120_run (by decide +kernel)

def box19941_28_gram118 : Tree 12 := .split 33 0x64b1b6a761b4b671a6306120a0b460b46052653264b1a3b150b140b1b671a05184b06320612071baa5b4a1b460b4b073b652605254b150b140b1b671b251b051b731 3 11 (-124597981196698) box19941_28_gram119 box19941_28_gram120
private theorem box19941_28_gram118_checked : box19941_28_gram118.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram116_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram118_run box19941_28_gram118_left_eq box19941_28_gram118_right_eq box19941_28_gram119_checked box19941_28_gram120_checked

def box19941_28_gram116 : Tree 12 := .split 11 0x61206052653250b16320b07360527031708171baa1b4 1 11 (68233499468469) box19941_28_gram117 box19941_28_gram118
private theorem box19941_28_gram116_checked : box19941_28_gram116.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram115_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram116_run box19941_28_gram116_left_eq box19941_28_gram116_right_eq box19941_28_gram117_checked box19941_28_gram118_checked

private def box19941_28_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram115_right.bind (run row19941Orientation.signs 11 0x6152653263706052653250b16370b073703171baa1b4))).map Grid.toRows)
private def box19941_28_gram121_run0 : Option (Grid 12) := box19941_28_gram121_run0Rows.map Grid.ofRows
private theorem box19941_28_gram121_run0_eq : (box19941_28_gram115_right.bind (run row19941Orientation.signs 11 0x6152653263706052653250b16370b073703171baa1b4)) = box19941_28_gram121_run0 := by decide +kernel

private theorem box19941_28_gram121_run : box19941_28_gram115_right.bind (run row19941Orientation.signs 11 0x6152653263706052653250b16370b073703171baa1b4) = box19941_28_gram121_run0 :=
  box19941_28_gram121_run0_eq

private def box19941_28_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram121_run0 0 0 1 11 (68233499468469) false).map Grid.toRows)
private def box19941_28_gram121_left : Option (Grid 12) := box19941_28_gram121_leftRows.map Grid.ofRows
private theorem box19941_28_gram121_left_eq : splitChild? row19941Orientation.signs box19941_28_gram121_run0 0 0 1 11 (68233499468469) false = box19941_28_gram121_left := by decide +kernel

private def box19941_28_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram121_run0 0 0 1 11 (68233499468469) true).map Grid.toRows)
private def box19941_28_gram121_right : Option (Grid 12) := box19941_28_gram121_rightRows.map Grid.ofRows
private theorem box19941_28_gram121_right_eq : splitChild? row19941Orientation.signs box19941_28_gram121_run0 0 0 1 11 (68233499468469) true = box19941_28_gram121_right := by decide +kernel

private def box19941_28_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram121_left.bind (run row19941Orientation.signs 32 0x60a7a0b460b4b064b654a65460526532b6a1a67164b061b0637061b460b460526532b6a1b671703164b061b06370a63071baa5b4a1b460b4b652605254b1a3b1a0b150b140b1b671b251b051b731b031))).map Grid.toRows)
private def box19941_28_gram122_run0 : Option (Grid 12) := box19941_28_gram122_run0Rows.map Grid.ofRows
private theorem box19941_28_gram122_run0_eq : (box19941_28_gram121_left.bind (run row19941Orientation.signs 32 0x60a7a0b460b4b064b654a65460526532b6a1a67164b061b0637061b460b460526532b6a1b671703164b061b06370a63071baa5b4a1b460b4b652605254b1a3b1a0b150b140b1b671b251b051b731b031)) = box19941_28_gram122_run0 := by decide +kernel

private def box19941_28_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram122_run0.bind (run row19941Orientation.signs 8 0x60a7a0b460b4b064b654a65460526532))).map Grid.toRows)
private def box19941_28_gram122_run32 : Option (Grid 12) := box19941_28_gram122_run32Rows.map Grid.ofRows
private theorem box19941_28_gram122_run32_eq : (box19941_28_gram122_run0.bind (run row19941Orientation.signs 8 0x60a7a0b460b4b064b654a65460526532)) = box19941_28_gram122_run32 := by decide +kernel

private theorem box19941_28_gram122_run : box19941_28_gram121_left.bind (run row19941Orientation.signs 40 0x60a7a0b460b4b064b654a65460526532b6a1a67164b061b0637061b460b460526532b6a1b671703164b061b06370a63071baa5b4a1b460b4b652605254b1a3b1a0b150b140b1b671b251b051b731b031) = box19941_28_gram122_run32 :=
  run_from_eq row19941Orientation.signs 32 8 0x60a7a0b460b4b064b654a65460526532b6a1a67164b061b0637061b460b460526532b6a1b671703164b061b06370a63071baa5b4a1b460b4b652605254b1a3b1a0b150b140b1b671b251b051b731b031 box19941_28_gram122_run0_eq (box19941_28_gram122_run32_eq)

def box19941_28_gram122 : Tree 12 := .close 40 0x60a7a0b460b4b064b654a65460526532b6a1a67164b061b0637061b460b460526532b6a1b671703164b061b06370a63071baa5b4a1b460b4b652605254b1a3b1a0b150b140b1b671b251b051b731b031
private theorem box19941_28_gram122_checked : box19941_28_gram122.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram121_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram122_run (by decide +kernel)

private def box19941_28_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram121_right.bind (run row19941Orientation.signs 32 0x506265b150b1b6a1a67161b460b4b654b0636152653264b140b1b6a16371b0512130321021b5b26561b4b654536250626152653264b1b6a163712130321021b5b26561b460b4b6546152653264b1b6a163702130321021b5b26561b460b4b6546152653264b1b6a1637061b460b4b6546152653264b1b6a1b671637061b460b46152653264b1b6716370b6a760b4a653615260526532a5b150b140b1b67170316370612071baa1b460b4b073b652605254b1a3b150b140b1b671b251b051b731))).map Grid.toRows)
private def box19941_28_gram123_run0 : Option (Grid 12) := box19941_28_gram123_run0Rows.map Grid.ofRows
private theorem box19941_28_gram123_run0_eq : (box19941_28_gram121_right.bind (run row19941Orientation.signs 32 0x506265b150b1b6a1a67161b460b4b654b0636152653264b140b1b6a16371b0512130321021b5b26561b4b654536250626152653264b1b6a163712130321021b5b26561b460b4b6546152653264b1b6a163702130321021b5b26561b460b4b6546152653264b1b6a1637061b460b4b6546152653264b1b6a1b671637061b460b46152653264b1b6716370b6a760b4a653615260526532a5b150b140b1b67170316370612071baa1b460b4b073b652605254b1a3b150b140b1b671b251b051b731)) = box19941_28_gram123_run0 := by decide +kernel

private def box19941_28_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram123_run0.bind (run row19941Orientation.signs 32 0x506265b150b1b6a1a67161b460b4b654b0636152653264b140b1b6a16371b0512130321021b5b26561b4b654536250626152653264b1b6a163712130321021b5b26561b460b4b6546152653264b1b6a163702130321021b5b26561b460b4b6546152653264b1b6a1637061b460b4b6546152653264b1b6a1b671637061b460b4))).map Grid.toRows)
private def box19941_28_gram123_run32 : Option (Grid 12) := box19941_28_gram123_run32Rows.map Grid.ofRows
private theorem box19941_28_gram123_run32_eq : (box19941_28_gram123_run0.bind (run row19941Orientation.signs 32 0x506265b150b1b6a1a67161b460b4b654b0636152653264b140b1b6a16371b0512130321021b5b26561b4b654536250626152653264b1b6a163712130321021b5b26561b460b4b6546152653264b1b6a163702130321021b5b26561b460b4b6546152653264b1b6a1637061b460b4b6546152653264b1b6a1b671637061b460b4)) = box19941_28_gram123_run32 := by decide +kernel

private def box19941_28_gram123_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram123_run32.bind (run row19941Orientation.signs 32 0x506265b150b1b6a1a67161b460b4b654b0636152653264b140b1b6a16371b0512130321021b5b26561b4b654536250626152653264b1b6a163712130321021b5))).map Grid.toRows)
private def box19941_28_gram123_run64 : Option (Grid 12) := box19941_28_gram123_run64Rows.map Grid.ofRows
private theorem box19941_28_gram123_run64_eq : (box19941_28_gram123_run32.bind (run row19941Orientation.signs 32 0x506265b150b1b6a1a67161b460b4b654b0636152653264b140b1b6a16371b0512130321021b5b26561b4b654536250626152653264b1b6a163712130321021b5)) = box19941_28_gram123_run64 := by decide +kernel

private theorem box19941_28_gram123_run : box19941_28_gram121_right.bind (run row19941Orientation.signs 96 0x506265b150b1b6a1a67161b460b4b654b0636152653264b140b1b6a16371b0512130321021b5b26561b4b654536250626152653264b1b6a163712130321021b5b26561b460b4b6546152653264b1b6a163702130321021b5b26561b460b4b6546152653264b1b6a1637061b460b4b6546152653264b1b6a1b671637061b460b46152653264b1b6716370b6a760b4a653615260526532a5b150b140b1b67170316370612071baa1b460b4b073b652605254b1a3b150b140b1b671b251b051b731) = box19941_28_gram123_run64 :=
  run_from_eq row19941Orientation.signs 32 64 0x506265b150b1b6a1a67161b460b4b654b0636152653264b140b1b6a16371b0512130321021b5b26561b4b654536250626152653264b1b6a163712130321021b5b26561b460b4b6546152653264b1b6a163702130321021b5b26561b460b4b6546152653264b1b6a1637061b460b4b6546152653264b1b6a1b671637061b460b46152653264b1b6716370b6a760b4a653615260526532a5b150b140b1b67170316370612071baa1b460b4b073b652605254b1a3b150b140b1b671b251b051b731 box19941_28_gram123_run0_eq (run_from_eq row19941Orientation.signs 32 32 0x506265b150b1b6a1a67161b460b4b654b0636152653264b140b1b6a16371b0512130321021b5b26561b4b654536250626152653264b1b6a163712130321021b5b26561b460b4b6546152653264b1b6a163702130321021b5b26561b460b4b6546152653264b1b6a1637061b460b4b6546152653264b1b6a1b671637061b460b4 box19941_28_gram123_run32_eq (box19941_28_gram123_run64_eq))

def box19941_28_gram123 : Tree 12 := .close 96 0x506265b150b1b6a1a67161b460b4b654b0636152653264b140b1b6a16371b0512130321021b5b26561b4b654536250626152653264b1b6a163712130321021b5b26561b460b4b6546152653264b1b6a163702130321021b5b26561b460b4b6546152653264b1b6a1637061b460b4b6546152653264b1b6a1b671637061b460b46152653264b1b6716370b6a760b4a653615260526532a5b150b140b1b67170316370612071baa1b460b4b073b652605254b1a3b150b140b1b671b251b051b731
private theorem box19941_28_gram123_checked : box19941_28_gram123.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram121_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram123_run (by decide +kernel)

def box19941_28_gram121 : Tree 12 := .split 11 0x6152653263706052653250b16370b073703171baa1b4 1 11 (68233499468469) box19941_28_gram122 box19941_28_gram123
private theorem box19941_28_gram121_checked : box19941_28_gram121.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram115_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram121_run box19941_28_gram121_left_eq box19941_28_gram121_right_eq box19941_28_gram122_checked box19941_28_gram123_checked

def box19941_28_gram115 : Tree 12 := .split 8 0x65716120605250b1b073708187b381b3 4 11 (62597051295646) box19941_28_gram116 box19941_28_gram121
private theorem box19941_28_gram115_checked : box19941_28_gram115.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram111_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram115_run box19941_28_gram115_left_eq box19941_28_gram115_right_eq box19941_28_gram116_checked box19941_28_gram121_checked

def box19941_28_gram111 : Tree 12 := .split 9 0x70816571a05174baa1b487b381b3b731b031 3 11 (-130234429369521) box19941_28_gram112 box19941_28_gram115
theorem box19941_28_gram111_checked : box19941_28_gram111.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram97_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram111_run box19941_28_gram111_left_eq box19941_28_gram111_right_eq box19941_28_gram112_checked box19941_28_gram115_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
