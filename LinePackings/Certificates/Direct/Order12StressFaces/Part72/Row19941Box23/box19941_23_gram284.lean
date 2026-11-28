module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.Bounds

/-! # Gram checks for row 19941 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_23_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram274_right.bind (run row19941Orientation.signs 3 0x7430435154b1))).map Grid.toRows)
private def box19941_23_gram284_run0 : Option (Grid 12) := box19941_23_gram284_run0Rows.map Grid.ofRows
private theorem box19941_23_gram284_run0_eq : (box19941_23_gram274_right.bind (run row19941Orientation.signs 3 0x7430435154b1)) = box19941_23_gram284_run0 := by decide +kernel

private theorem box19941_23_gram284_run : box19941_23_gram274_right.bind (run row19941Orientation.signs 3 0x7430435154b1) = box19941_23_gram284_run0 :=
  box19941_23_gram284_run0_eq

private def box19941_23_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram284_run0 0 0 4 11 (60200440474820) false).map Grid.toRows)
private def box19941_23_gram284_left : Option (Grid 12) := box19941_23_gram284_leftRows.map Grid.ofRows
private theorem box19941_23_gram284_left_eq : splitChild? row19941Orientation.signs box19941_23_gram284_run0 0 0 4 11 (60200440474820) false = box19941_23_gram284_left := by decide +kernel

private def box19941_23_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram284_run0 0 0 4 11 (60200440474820) true).map Grid.toRows)
private def box19941_23_gram284_right : Option (Grid 12) := box19941_23_gram284_rightRows.map Grid.ofRows
private theorem box19941_23_gram284_right_eq : splitChild? row19941Orientation.signs box19941_23_gram284_run0 0 0 4 11 (60200440474820) true = box19941_23_gram284_right := by decide +kernel

private def box19941_23_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram284_left.bind (run row19941Orientation.signs 7 0x75bab75474304351a2b5a5b454b1))).map Grid.toRows)
private def box19941_23_gram285_run0 : Option (Grid 12) := box19941_23_gram285_run0Rows.map Grid.ofRows
private theorem box19941_23_gram285_run0_eq : (box19941_23_gram284_left.bind (run row19941Orientation.signs 7 0x75bab75474304351a2b5a5b454b1)) = box19941_23_gram285_run0 := by decide +kernel

private theorem box19941_23_gram285_run : box19941_23_gram284_left.bind (run row19941Orientation.signs 7 0x75bab75474304351a2b5a5b454b1) = box19941_23_gram285_run0 :=
  box19941_23_gram285_run0_eq

private def box19941_23_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram285_run0 0 0 1 11 (82972851789725) false).map Grid.toRows)
private def box19941_23_gram285_left : Option (Grid 12) := box19941_23_gram285_leftRows.map Grid.ofRows
private theorem box19941_23_gram285_left_eq : splitChild? row19941Orientation.signs box19941_23_gram285_run0 0 0 1 11 (82972851789725) false = box19941_23_gram285_left := by decide +kernel

private def box19941_23_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram285_run0 0 0 1 11 (82972851789725) true).map Grid.toRows)
private def box19941_23_gram285_right : Option (Grid 12) := box19941_23_gram285_rightRows.map Grid.ofRows
private theorem box19941_23_gram285_right_eq : splitChild? row19941Orientation.signs box19941_23_gram285_run0 0 0 1 11 (82972851789725) true = box19941_23_gram285_right := by decide +kernel

private def box19941_23_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram285_left.bind (run row19941Orientation.signs 17 0x65716120a253605250b1b341a341b0734351705175baa5b4a1b4b75454b1b051b341))).map Grid.toRows)
private def box19941_23_gram286_run0 : Option (Grid 12) := box19941_23_gram286_run0Rows.map Grid.ofRows
private theorem box19941_23_gram286_run0_eq : (box19941_23_gram285_left.bind (run row19941Orientation.signs 17 0x65716120a253605250b1b341a341b0734351705175baa5b4a1b4b75454b1b051b341)) = box19941_23_gram286_run0 := by decide +kernel

private theorem box19941_23_gram286_run : box19941_23_gram285_left.bind (run row19941Orientation.signs 17 0x65716120a253605250b1b341a341b0734351705175baa5b4a1b4b75454b1b051b341) = box19941_23_gram286_run0 :=
  box19941_23_gram286_run0_eq

private def box19941_23_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram286_run0 0 0 3 11 (-108175065080246) false).map Grid.toRows)
private def box19941_23_gram286_left : Option (Grid 12) := box19941_23_gram286_leftRows.map Grid.ofRows
private theorem box19941_23_gram286_left_eq : splitChild? row19941Orientation.signs box19941_23_gram286_run0 0 0 3 11 (-108175065080246) false = box19941_23_gram286_left := by decide +kernel

private def box19941_23_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram286_run0 0 0 3 11 (-108175065080246) true).map Grid.toRows)
private def box19941_23_gram286_right : Option (Grid 12) := box19941_23_gram286_rightRows.map Grid.ofRows
private theorem box19941_23_gram286_right_eq : splitChild? row19941Orientation.signs box19941_23_gram286_run0 0 0 3 11 (-108175065080246) true = box19941_23_gram286_right := by decide +kernel

private def box19941_23_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram286_left.bind (run row19941Orientation.signs 31 0xb671b6a761526052a632653250b140b1b730a630632071bab0736052653250b1b730632070b3b0736153605250b1a051705175ba43ba71ba81b3b073b731))).map Grid.toRows)
private def box19941_23_gram287_run0 : Option (Grid 12) := box19941_23_gram287_run0Rows.map Grid.ofRows
private theorem box19941_23_gram287_run0_eq : (box19941_23_gram286_left.bind (run row19941Orientation.signs 31 0xb671b6a761526052a632653250b140b1b730a630632071bab0736052653250b1b730632070b3b0736153605250b1a051705175ba43ba71ba81b3b073b731)) = box19941_23_gram287_run0 := by decide +kernel

private theorem box19941_23_gram287_run : box19941_23_gram286_left.bind (run row19941Orientation.signs 31 0xb671b6a761526052a632653250b140b1b730a630632071bab0736052653250b1b730632070b3b0736153605250b1a051705175ba43ba71ba81b3b073b731) = box19941_23_gram287_run0 :=
  box19941_23_gram287_run0_eq

private def box19941_23_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram287_run0 0 0 4 11 (54507337646093) false).map Grid.toRows)
private def box19941_23_gram287_left : Option (Grid 12) := box19941_23_gram287_leftRows.map Grid.ofRows
private theorem box19941_23_gram287_left_eq : splitChild? row19941Orientation.signs box19941_23_gram287_run0 0 0 4 11 (54507337646093) false = box19941_23_gram287_left := by decide +kernel

private def box19941_23_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram287_run0 0 0 4 11 (54507337646093) true).map Grid.toRows)
private def box19941_23_gram287_right : Option (Grid 12) := box19941_23_gram287_rightRows.map Grid.ofRows
private theorem box19941_23_gram287_right_eq : splitChild? row19941Orientation.signs box19941_23_gram287_run0 0 0 4 11 (54507337646093) true = box19941_23_gram287_right := by decide +kernel

private def box19941_23_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram287_left.bind (run row19941Orientation.signs 32 0x906490626052653264b063b092a0b680a960a260a940a63090766375a0b460b48694908480b39753a25395436052653250b140b15341b031903184b064b0b680b6a76375a3b486949384918484b380b3b04343b143519541a63075ba43baa5b4a3b4a0b460b454b184b064b0))).map Grid.toRows)
private def box19941_23_gram288_run0 : Option (Grid 12) := box19941_23_gram288_run0Rows.map Grid.ofRows
private theorem box19941_23_gram288_run0_eq : (box19941_23_gram287_left.bind (run row19941Orientation.signs 32 0x906490626052653264b063b092a0b680a960a260a940a63090766375a0b460b48694908480b39753a25395436052653250b140b15341b031903184b064b0b680b6a76375a3b486949384918484b380b3b04343b143519541a63075ba43baa5b4a3b4a0b460b454b184b064b0)) = box19941_23_gram288_run0 := by decide +kernel

private def box19941_23_gram288_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram288_run0.bind (run row19941Orientation.signs 22 0x906490626052653264b063b092a0b680a960a260a940a63090766375a0b460b48694908480b39753a2539543))).map Grid.toRows)
private def box19941_23_gram288_run32 : Option (Grid 12) := box19941_23_gram288_run32Rows.map Grid.ofRows
private theorem box19941_23_gram288_run32_eq : (box19941_23_gram288_run0.bind (run row19941Orientation.signs 22 0x906490626052653264b063b092a0b680a960a260a940a63090766375a0b460b48694908480b39753a2539543)) = box19941_23_gram288_run32 := by decide +kernel

private theorem box19941_23_gram288_run : box19941_23_gram287_left.bind (run row19941Orientation.signs 54 0x906490626052653264b063b092a0b680a960a260a940a63090766375a0b460b48694908480b39753a25395436052653250b140b15341b031903184b064b0b680b6a76375a3b486949384918484b380b3b04343b143519541a63075ba43baa5b4a3b4a0b460b454b184b064b0) = box19941_23_gram288_run32 :=
  run_from_eq row19941Orientation.signs 32 22 0x906490626052653264b063b092a0b680a960a260a940a63090766375a0b460b48694908480b39753a25395436052653250b140b15341b031903184b064b0b680b6a76375a3b486949384918484b380b3b04343b143519541a63075ba43baa5b4a3b4a0b460b454b184b064b0 box19941_23_gram288_run0_eq (box19941_23_gram288_run32_eq)

def box19941_23_gram288 : Tree 12 := .close 54 0x906490626052653264b063b092a0b680a960a260a940a63090766375a0b460b48694908480b39753a25395436052653250b140b15341b031903184b064b0b680b6a76375a3b486949384918484b380b3b04343b143519541a63075ba43baa5b4a3b4a0b460b454b184b064b0
private theorem box19941_23_gram288_checked : box19941_23_gram288.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram287_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram288_run (by decide +kernel)

private def box19941_23_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram287_right.bind (run row19941Orientation.signs 32 0x637561b486946152653264b1b680637561b486946152653264b1b680637561b460b486946152653264b1637561b46152653264b1b6a763756532b671a63063756152653263756532637575ba71baa5b4a3b4a1b4a0b454b140b184b0))).map Grid.toRows)
private def box19941_23_gram289_run0 : Option (Grid 12) := box19941_23_gram289_run0Rows.map Grid.ofRows
private theorem box19941_23_gram289_run0_eq : (box19941_23_gram287_right.bind (run row19941Orientation.signs 32 0x637561b486946152653264b1b680637561b486946152653264b1b680637561b460b486946152653264b1637561b46152653264b1b6a763756532b671a63063756152653263756532637575ba71baa5b4a3b4a1b4a0b454b140b184b0)) = box19941_23_gram289_run0 := by decide +kernel

private def box19941_23_gram289_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram289_run0.bind (run row19941Orientation.signs 14 0x637561b486946152653264b1b680637561b486946152653264b1b680))).map Grid.toRows)
private def box19941_23_gram289_run32 : Option (Grid 12) := box19941_23_gram289_run32Rows.map Grid.ofRows
private theorem box19941_23_gram289_run32_eq : (box19941_23_gram289_run0.bind (run row19941Orientation.signs 14 0x637561b486946152653264b1b680637561b486946152653264b1b680)) = box19941_23_gram289_run32 := by decide +kernel

private theorem box19941_23_gram289_run : box19941_23_gram287_right.bind (run row19941Orientation.signs 46 0x637561b486946152653264b1b680637561b486946152653264b1b680637561b460b486946152653264b1637561b46152653264b1b6a763756532b671a63063756152653263756532637575ba71baa5b4a3b4a1b4a0b454b140b184b0) = box19941_23_gram289_run32 :=
  run_from_eq row19941Orientation.signs 32 14 0x637561b486946152653264b1b680637561b486946152653264b1b680637561b460b486946152653264b1637561b46152653264b1b6a763756532b671a63063756152653263756532637575ba71baa5b4a3b4a1b4a0b454b140b184b0 box19941_23_gram289_run0_eq (box19941_23_gram289_run32_eq)

private def box19941_23_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram289_run32 0 0 1 11 (77279748960999) false).map Grid.toRows)
private def box19941_23_gram289_left : Option (Grid 12) := box19941_23_gram289_leftRows.map Grid.ofRows
private theorem box19941_23_gram289_left_eq : splitChild? row19941Orientation.signs box19941_23_gram289_run32 0 0 1 11 (77279748960999) false = box19941_23_gram289_left := by decide +kernel

private def box19941_23_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram289_run32 0 0 1 11 (77279748960999) true).map Grid.toRows)
private def box19941_23_gram289_right : Option (Grid 12) := box19941_23_gram289_rightRows.map Grid.ofRows
private theorem box19941_23_gram289_right_eq : splitChild? row19941Orientation.signs box19941_23_gram289_run32 0 0 1 11 (77279748960999) true = box19941_23_gram289_right := by decide +kernel

private def box19941_23_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram289_left.bind (run row19941Orientation.signs 11 0xb064b65454b36052653254b143b150b140b1b031b680))).map Grid.toRows)
private def box19941_23_gram290_run0 : Option (Grid 12) := box19941_23_gram290_run0Rows.map Grid.ofRows
private theorem box19941_23_gram290_run0_eq : (box19941_23_gram289_left.bind (run row19941Orientation.signs 11 0xb064b65454b36052653254b143b150b140b1b031b680)) = box19941_23_gram290_run0 := by decide +kernel

private theorem box19941_23_gram290_run : box19941_23_gram289_left.bind (run row19941Orientation.signs 11 0xb064b65454b36052653254b143b150b140b1b031b680) = box19941_23_gram290_run0 :=
  box19941_23_gram290_run0_eq

def box19941_23_gram290 : Tree 12 := .close 11 0xb064b65454b36052653254b143b150b140b1b031b680
private theorem box19941_23_gram290_checked : box19941_23_gram290.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram289_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram290_run (by decide +kernel)

private def box19941_23_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram289_right.bind (run row19941Orientation.signs 11 0x60b4b6546052653264b154b150b140b1b651b051b031))).map Grid.toRows)
private def box19941_23_gram291_run0 : Option (Grid 12) := box19941_23_gram291_run0Rows.map Grid.ofRows
private theorem box19941_23_gram291_run0_eq : (box19941_23_gram289_right.bind (run row19941Orientation.signs 11 0x60b4b6546052653264b154b150b140b1b651b051b031)) = box19941_23_gram291_run0 := by decide +kernel

private theorem box19941_23_gram291_run : box19941_23_gram289_right.bind (run row19941Orientation.signs 11 0x60b4b6546052653264b154b150b140b1b651b051b031) = box19941_23_gram291_run0 :=
  box19941_23_gram291_run0_eq

def box19941_23_gram291 : Tree 12 := .close 11 0x60b4b6546052653264b154b150b140b1b651b051b031
private theorem box19941_23_gram291_checked : box19941_23_gram291.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram289_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram291_run (by decide +kernel)

def box19941_23_gram289 : Tree 12 := .split 46 0x637561b486946152653264b1b680637561b486946152653264b1b680637561b460b486946152653264b1637561b46152653264b1b6a763756532b671a63063756152653263756532637575ba71baa5b4a3b4a1b4a0b454b140b184b0 1 11 (77279748960999) box19941_23_gram290 box19941_23_gram291
private theorem box19941_23_gram289_checked : box19941_23_gram289.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram287_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram289_run box19941_23_gram289_left_eq box19941_23_gram289_right_eq box19941_23_gram290_checked box19941_23_gram291_checked

def box19941_23_gram287 : Tree 12 := .split 31 0xb671b6a761526052a632653250b140b1b730a630632071bab0736052653250b1b730632070b3b0736153605250b1a051705175ba43ba71ba81b3b073b731 4 11 (54507337646093) box19941_23_gram288 box19941_23_gram289
private theorem box19941_23_gram287_checked : box19941_23_gram287.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram286_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram287_run box19941_23_gram287_left_eq box19941_23_gram287_right_eq box19941_23_gram288_checked box19941_23_gram289_checked

private def box19941_23_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram286_right.bind (run row19941Orientation.signs 4 0x105353b150b1b031))).map Grid.toRows)
private def box19941_23_gram292_run0 : Option (Grid 12) := box19941_23_gram292_run0Rows.map Grid.ofRows
private theorem box19941_23_gram292_run0_eq : (box19941_23_gram286_right.bind (run row19941Orientation.signs 4 0x105353b150b1b031)) = box19941_23_gram292_run0 := by decide +kernel

private theorem box19941_23_gram292_run : box19941_23_gram286_right.bind (run row19941Orientation.signs 4 0x105353b150b1b031) = box19941_23_gram292_run0 :=
  box19941_23_gram292_run0_eq

def box19941_23_gram292 : Tree 12 := .close 4 0x105353b150b1b031
private theorem box19941_23_gram292_checked : box19941_23_gram292.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram286_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram292_run (by decide +kernel)

def box19941_23_gram286 : Tree 12 := .split 17 0x65716120a253605250b1b341a341b0734351705175baa5b4a1b4b75454b1b051b341 3 11 (-108175065080246) box19941_23_gram287 box19941_23_gram292
private theorem box19941_23_gram286_checked : box19941_23_gram286.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram285_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram286_run box19941_23_gram286_left_eq box19941_23_gram286_right_eq box19941_23_gram287_checked box19941_23_gram292_checked

private def box19941_23_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram285_right.bind (run row19941Orientation.signs 19 0xa0516520605250b17051a34175bab754b07374534351705175baa5b4a1b454b1b251b051b731))).map Grid.toRows)
private def box19941_23_gram293_run0 : Option (Grid 12) := box19941_23_gram293_run0Rows.map Grid.ofRows
private theorem box19941_23_gram293_run0_eq : (box19941_23_gram285_right.bind (run row19941Orientation.signs 19 0xa0516520605250b17051a34175bab754b07374534351705175baa5b4a1b454b1b251b051b731)) = box19941_23_gram293_run0 := by decide +kernel

private theorem box19941_23_gram293_run : box19941_23_gram285_right.bind (run row19941Orientation.signs 19 0xa0516520605250b17051a34175bab754b07374534351705175baa5b4a1b454b1b251b051b731) = box19941_23_gram293_run0 :=
  box19941_23_gram293_run0_eq

private def box19941_23_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram293_run0 0 0 3 11 (-105745263104633) false).map Grid.toRows)
private def box19941_23_gram293_left : Option (Grid 12) := box19941_23_gram293_leftRows.map Grid.ofRows
private theorem box19941_23_gram293_left_eq : splitChild? row19941Orientation.signs box19941_23_gram293_run0 0 0 3 11 (-105745263104633) false = box19941_23_gram293_left := by decide +kernel

private def box19941_23_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram293_run0 0 0 3 11 (-105745263104633) true).map Grid.toRows)
private def box19941_23_gram293_right : Option (Grid 12) := box19941_23_gram293_rightRows.map Grid.ofRows
private theorem box19941_23_gram293_right_eq : splitChild? row19941Orientation.signs box19941_23_gram293_run0 0 0 3 11 (-105745263104633) true = box19941_23_gram293_right := by decide +kernel

private def box19941_23_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram293_left.bind (run row19941Orientation.signs 28 0x60b4b671612060b4b671612060b4b6716120b6a76532a63063206052653250b16320a0b4b0738073403184b043ba71ba87b381b370b3b731))).map Grid.toRows)
private def box19941_23_gram294_run0 : Option (Grid 12) := box19941_23_gram294_run0Rows.map Grid.ofRows
private theorem box19941_23_gram294_run0_eq : (box19941_23_gram293_left.bind (run row19941Orientation.signs 28 0x60b4b671612060b4b671612060b4b6716120b6a76532a63063206052653250b16320a0b4b0738073403184b043ba71ba87b381b370b3b731)) = box19941_23_gram294_run0 := by decide +kernel

private theorem box19941_23_gram294_run : box19941_23_gram293_left.bind (run row19941Orientation.signs 28 0x60b4b671612060b4b671612060b4b6716120b6a76532a63063206052653250b16320a0b4b0738073403184b043ba71ba87b381b370b3b731) = box19941_23_gram294_run0 :=
  box19941_23_gram294_run0_eq

private def box19941_23_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram294_run0 0 0 1 11 (88665954618451) false).map Grid.toRows)
private def box19941_23_gram294_left : Option (Grid 12) := box19941_23_gram294_leftRows.map Grid.ofRows
private theorem box19941_23_gram294_left_eq : splitChild? row19941Orientation.signs box19941_23_gram294_run0 0 0 1 11 (88665954618451) false = box19941_23_gram294_left := by decide +kernel

private def box19941_23_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram294_run0 0 0 1 11 (88665954618451) true).map Grid.toRows)
private def box19941_23_gram294_right : Option (Grid 12) := box19941_23_gram294_rightRows.map Grid.ofRows
private theorem box19941_23_gram294_right_eq : splitChild? row19941Orientation.signs box19941_23_gram294_run0 0 0 1 11 (88665954618451) true = box19941_23_gram294_right := by decide +kernel

private def box19941_23_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram294_left.bind (run row19941Orientation.signs 32 0x809480b3b063906240b1b6a19271976172616130213061b460b4918484b064b063b0b630b0515062605260b4b6546532978164b0b680637586946532403184b064b0b68063203210b6a7869491848173807321534351534184b064b0a63075bab6a7a5b487b3605254b150b1b671b051b731a630))).map Grid.toRows)
private def box19941_23_gram295_run0 : Option (Grid 12) := box19941_23_gram295_run0Rows.map Grid.ofRows
private theorem box19941_23_gram295_run0_eq : (box19941_23_gram294_left.bind (run row19941Orientation.signs 32 0x809480b3b063906240b1b6a19271976172616130213061b460b4918484b064b063b0b630b0515062605260b4b6546532978164b0b680637586946532403184b064b0b68063203210b6a7869491848173807321534351534184b064b0a63075bab6a7a5b487b3605254b150b1b671b051b731a630)) = box19941_23_gram295_run0 := by decide +kernel

private def box19941_23_gram295_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram295_run0.bind (run row19941Orientation.signs 26 0x809480b3b063906240b1b6a19271976172616130213061b460b4918484b064b063b0b630b0515062605260b4b6546532978164b0))).map Grid.toRows)
private def box19941_23_gram295_run32 : Option (Grid 12) := box19941_23_gram295_run32Rows.map Grid.ofRows
private theorem box19941_23_gram295_run32_eq : (box19941_23_gram295_run0.bind (run row19941Orientation.signs 26 0x809480b3b063906240b1b6a19271976172616130213061b460b4918484b064b063b0b630b0515062605260b4b6546532978164b0)) = box19941_23_gram295_run32 := by decide +kernel

private theorem box19941_23_gram295_run : box19941_23_gram294_left.bind (run row19941Orientation.signs 58 0x809480b3b063906240b1b6a19271976172616130213061b460b4918484b064b063b0b630b0515062605260b4b6546532978164b0b680637586946532403184b064b0b68063203210b6a7869491848173807321534351534184b064b0a63075bab6a7a5b487b3605254b150b1b671b051b731a630) = box19941_23_gram295_run32 :=
  run_from_eq row19941Orientation.signs 32 26 0x809480b3b063906240b1b6a19271976172616130213061b460b4918484b064b063b0b630b0515062605260b4b6546532978164b0b680637586946532403184b064b0b68063203210b6a7869491848173807321534351534184b064b0a63075bab6a7a5b487b3605254b150b1b671b051b731a630 box19941_23_gram295_run0_eq (box19941_23_gram295_run32_eq)

def box19941_23_gram295 : Tree 12 := .close 58 0x809480b3b063906240b1b6a19271976172616130213061b460b4918484b064b063b0b630b0515062605260b4b6546532978164b0b680637586946532403184b064b0b68063203210b6a7869491848173807321534351534184b064b0a63075bab6a7a5b487b3605254b150b1b671b051b731a630
private theorem box19941_23_gram295_checked : box19941_23_gram295.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram294_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram295_run (by decide +kernel)

private def box19941_23_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram294_right.bind (run row19941Orientation.signs 32 0xb980b940409880949084b05480a3b063a063a6539062506260526532927197617261a3419041403184b063b061b0b63021306320321043bab6a761b460b49184b654a8b38173807372532153605265329781b6714351a3415341403184b064b0a6306320612071bab6a7a1b460b4918487b381b3605254b143b150b140b1b671b051b731a630))).map Grid.toRows)
private def box19941_23_gram296_run0 : Option (Grid 12) := box19941_23_gram296_run0Rows.map Grid.ofRows
private theorem box19941_23_gram296_run0_eq : (box19941_23_gram294_right.bind (run row19941Orientation.signs 32 0xb980b940409880949084b05480a3b063a063a6539062506260526532927197617261a3419041403184b063b061b0b63021306320321043bab6a761b460b49184b654a8b38173807372532153605265329781b6714351a3415341403184b064b0a6306320612071bab6a7a1b460b4918487b381b3605254b143b150b140b1b671b051b731a630)) = box19941_23_gram296_run0 := by decide +kernel

private def box19941_23_gram296_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram296_run0.bind (run row19941Orientation.signs 32 0xb980b940409880949084b05480a3b063a063a6539062506260526532927197617261a3419041403184b063b061b0b63021306320321043bab6a761b460b49184b654a8b38173))).map Grid.toRows)
private def box19941_23_gram296_run32 : Option (Grid 12) := box19941_23_gram296_run32Rows.map Grid.ofRows
private theorem box19941_23_gram296_run32_eq : (box19941_23_gram296_run0.bind (run row19941Orientation.signs 32 0xb980b940409880949084b05480a3b063a063a6539062506260526532927197617261a3419041403184b063b061b0b63021306320321043bab6a761b460b49184b654a8b38173)) = box19941_23_gram296_run32 := by decide +kernel

private def box19941_23_gram296_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram296_run32.bind (run row19941Orientation.signs 3 0xb980b9404098))).map Grid.toRows)
private def box19941_23_gram296_run64 : Option (Grid 12) := box19941_23_gram296_run64Rows.map Grid.ofRows
private theorem box19941_23_gram296_run64_eq : (box19941_23_gram296_run32.bind (run row19941Orientation.signs 3 0xb980b9404098)) = box19941_23_gram296_run64 := by decide +kernel

private theorem box19941_23_gram296_run : box19941_23_gram294_right.bind (run row19941Orientation.signs 67 0xb980b940409880949084b05480a3b063a063a6539062506260526532927197617261a3419041403184b063b061b0b63021306320321043bab6a761b460b49184b654a8b38173807372532153605265329781b6714351a3415341403184b064b0a6306320612071bab6a7a1b460b4918487b381b3605254b143b150b140b1b671b051b731a630) = box19941_23_gram296_run64 :=
  run_from_eq row19941Orientation.signs 32 35 0xb980b940409880949084b05480a3b063a063a6539062506260526532927197617261a3419041403184b063b061b0b63021306320321043bab6a761b460b49184b654a8b38173807372532153605265329781b6714351a3415341403184b064b0a6306320612071bab6a7a1b460b4918487b381b3605254b143b150b140b1b671b051b731a630 box19941_23_gram296_run0_eq (run_from_eq row19941Orientation.signs 32 3 0xb980b940409880949084b05480a3b063a063a6539062506260526532927197617261a3419041403184b063b061b0b63021306320321043bab6a761b460b49184b654a8b38173 box19941_23_gram296_run32_eq (box19941_23_gram296_run64_eq))

def box19941_23_gram296 : Tree 12 := .close 67 0xb980b940409880949084b05480a3b063a063a6539062506260526532927197617261a3419041403184b063b061b0b63021306320321043bab6a761b460b49184b654a8b38173807372532153605265329781b6714351a3415341403184b064b0a6306320612071bab6a7a1b460b4918487b381b3605254b143b150b140b1b671b051b731a630
private theorem box19941_23_gram296_checked : box19941_23_gram296.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram294_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram296_run (by decide +kernel)

def box19941_23_gram294 : Tree 12 := .split 28 0x60b4b671612060b4b671612060b4b6716120b6a76532a63063206052653250b16320a0b4b0738073403184b043ba71ba87b381b370b3b731 1 11 (88665954618451) box19941_23_gram295 box19941_23_gram296
private theorem box19941_23_gram294_checked : box19941_23_gram294.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram293_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram294_run box19941_23_gram294_left_eq box19941_23_gram294_right_eq box19941_23_gram295_checked box19941_23_gram296_checked

private def box19941_23_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram293_right.bind (run row19941Orientation.signs 10 0x54b3536265325431321021b5b25343b1534143ba))).map Grid.toRows)
private def box19941_23_gram297_run0 : Option (Grid 12) := box19941_23_gram297_run0Rows.map Grid.ofRows
private theorem box19941_23_gram297_run0_eq : (box19941_23_gram293_right.bind (run row19941Orientation.signs 10 0x54b3536265325431321021b5b25343b1534143ba)) = box19941_23_gram297_run0 := by decide +kernel

private theorem box19941_23_gram297_run : box19941_23_gram293_right.bind (run row19941Orientation.signs 10 0x54b3536265325431321021b5b25343b1534143ba) = box19941_23_gram297_run0 :=
  box19941_23_gram297_run0_eq

def box19941_23_gram297 : Tree 12 := .close 10 0x54b3536265325431321021b5b25343b1534143ba
private theorem box19941_23_gram297_checked : box19941_23_gram297.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram293_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram297_run (by decide +kernel)

def box19941_23_gram293 : Tree 12 := .split 19 0xa0516520605250b17051a34175bab754b07374534351705175baa5b4a1b454b1b251b051b731 3 11 (-105745263104633) box19941_23_gram294 box19941_23_gram297
private theorem box19941_23_gram293_checked : box19941_23_gram293.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram285_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram293_run box19941_23_gram293_left_eq box19941_23_gram293_right_eq box19941_23_gram294_checked box19941_23_gram297_checked

def box19941_23_gram285 : Tree 12 := .split 7 0x75bab75474304351a2b5a5b454b1 1 11 (82972851789725) box19941_23_gram286 box19941_23_gram293
private theorem box19941_23_gram285_checked : box19941_23_gram285.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram284_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram285_run box19941_23_gram285_left_eq box19941_23_gram285_right_eq box19941_23_gram286_checked box19941_23_gram293_checked

private theorem box19941_23_gram298_run : box19941_23_gram284_right.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram284_right :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram284_right

private def box19941_23_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram284_right 0 0 1 11 (82972851789725) false).map Grid.toRows)
private def box19941_23_gram298_left : Option (Grid 12) := box19941_23_gram298_leftRows.map Grid.ofRows
private theorem box19941_23_gram298_left_eq : splitChild? row19941Orientation.signs box19941_23_gram284_right 0 0 1 11 (82972851789725) false = box19941_23_gram298_left := by decide +kernel

private def box19941_23_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram284_right 0 0 1 11 (82972851789725) true).map Grid.toRows)
private def box19941_23_gram298_right : Option (Grid 12) := box19941_23_gram298_rightRows.map Grid.ofRows
private theorem box19941_23_gram298_right_eq : splitChild? row19941Orientation.signs box19941_23_gram284_right 0 0 1 11 (82972851789725) true = box19941_23_gram298_right := by decide +kernel

private def box19941_23_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram298_left.bind (run row19941Orientation.signs 23 0xb073703171bab75474bab75474bab75474bab75474bab75475ba74bab754705175baa5b4a1b4b75474b154b1b051))).map Grid.toRows)
private def box19941_23_gram299_run0 : Option (Grid 12) := box19941_23_gram299_run0Rows.map Grid.ofRows
private theorem box19941_23_gram299_run0_eq : (box19941_23_gram298_left.bind (run row19941Orientation.signs 23 0xb073703171bab75474bab75474bab75474bab75474bab75475ba74bab754705175baa5b4a1b4b75474b154b1b051)) = box19941_23_gram299_run0 := by decide +kernel

private theorem box19941_23_gram299_run : box19941_23_gram298_left.bind (run row19941Orientation.signs 23 0xb073703171bab75474bab75474bab75474bab75474bab75475ba74bab754705175baa5b4a1b4b75474b154b1b051) = box19941_23_gram299_run0 :=
  box19941_23_gram299_run0_eq

private def box19941_23_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram299_run0 0 0 3 11 (-106078850061334) false).map Grid.toRows)
private def box19941_23_gram299_left : Option (Grid 12) := box19941_23_gram299_leftRows.map Grid.ofRows
private theorem box19941_23_gram299_left_eq : splitChild? row19941Orientation.signs box19941_23_gram299_run0 0 0 3 11 (-106078850061334) false = box19941_23_gram299_left := by decide +kernel

private def box19941_23_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram299_run0 0 0 3 11 (-106078850061334) true).map Grid.toRows)
private def box19941_23_gram299_right : Option (Grid 12) := box19941_23_gram299_rightRows.map Grid.ofRows
private theorem box19941_23_gram299_right_eq : splitChild? row19941Orientation.signs box19941_23_gram299_run0 0 0 3 11 (-106078850061334) true = box19941_23_gram299_right := by decide +kernel

private def box19941_23_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram299_left.bind (run row19941Orientation.signs 12 0x74baa6536052653250b16370b7306175a3b4b073605250b1))).map Grid.toRows)
private def box19941_23_gram300_run0 : Option (Grid 12) := box19941_23_gram300_run0Rows.map Grid.ofRows
private theorem box19941_23_gram300_run0_eq : (box19941_23_gram299_left.bind (run row19941Orientation.signs 12 0x74baa6536052653250b16370b7306175a3b4b073605250b1)) = box19941_23_gram300_run0 := by decide +kernel

private theorem box19941_23_gram300_run : box19941_23_gram299_left.bind (run row19941Orientation.signs 12 0x74baa6536052653250b16370b7306175a3b4b073605250b1) = box19941_23_gram300_run0 :=
  box19941_23_gram300_run0_eq

private def box19941_23_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram300_run0 0 0 4 11 (65893543303546) false).map Grid.toRows)
private def box19941_23_gram300_left : Option (Grid 12) := box19941_23_gram300_leftRows.map Grid.ofRows
private theorem box19941_23_gram300_left_eq : splitChild? row19941Orientation.signs box19941_23_gram300_run0 0 0 4 11 (65893543303546) false = box19941_23_gram300_left := by decide +kernel

private def box19941_23_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram300_run0 0 0 4 11 (65893543303546) true).map Grid.toRows)
private def box19941_23_gram300_right : Option (Grid 12) := box19941_23_gram300_rightRows.map Grid.ofRows
private theorem box19941_23_gram300_right_eq : splitChild? row19941Orientation.signs box19941_23_gram300_run0 0 0 4 11 (65893543303546) true = box19941_23_gram300_right := by decide +kernel

private def box19941_23_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram300_left.bind (run row19941Orientation.signs 32 0xb6a1a67161b0b630b054506261b460b4b65464b1b6a1b6a7a675a6536152653275b16370a3b461b460b4b6714371703171bab6a7b754a65361526532637074ba60b4b754b6714351703164b0612075ba74ba71bab6a7a5b4a1b4b75474b154b140b1))).map Grid.toRows)
private def box19941_23_gram301_run0 : Option (Grid 12) := box19941_23_gram301_run0Rows.map Grid.ofRows
private theorem box19941_23_gram301_run0_eq : (box19941_23_gram300_left.bind (run row19941Orientation.signs 32 0xb6a1a67161b0b630b054506261b460b4b65464b1b6a1b6a7a675a6536152653275b16370a3b461b460b4b6714371703171bab6a7b754a65361526532637074ba60b4b754b6714351703164b0612075ba74ba71bab6a7a5b4a1b4b75474b154b140b1)) = box19941_23_gram301_run0 := by decide +kernel

private def box19941_23_gram301_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram301_run0.bind (run row19941Orientation.signs 17 0xb6a1a67161b0b630b054506261b460b4b65464b1b6a1b6a7a675a6536152653275b1))).map Grid.toRows)
private def box19941_23_gram301_run32 : Option (Grid 12) := box19941_23_gram301_run32Rows.map Grid.ofRows
private theorem box19941_23_gram301_run32_eq : (box19941_23_gram301_run0.bind (run row19941Orientation.signs 17 0xb6a1a67161b0b630b054506261b460b4b65464b1b6a1b6a7a675a6536152653275b1)) = box19941_23_gram301_run32 := by decide +kernel

private theorem box19941_23_gram301_run : box19941_23_gram300_left.bind (run row19941Orientation.signs 49 0xb6a1a67161b0b630b054506261b460b4b65464b1b6a1b6a7a675a6536152653275b16370a3b461b460b4b6714371703171bab6a7b754a65361526532637074ba60b4b754b6714351703164b0612075ba74ba71bab6a7a5b4a1b4b75474b154b140b1) = box19941_23_gram301_run32 :=
  run_from_eq row19941Orientation.signs 32 17 0xb6a1a67161b0b630b054506261b460b4b65464b1b6a1b6a7a675a6536152653275b16370a3b461b460b4b6714371703171bab6a7b754a65361526532637074ba60b4b754b6714351703164b0612075ba74ba71bab6a7a5b4a1b4b75474b154b140b1 box19941_23_gram301_run0_eq (box19941_23_gram301_run32_eq)

def box19941_23_gram301 : Tree 12 := .close 49 0xb6a1a67161b0b630b054506261b460b4b65464b1b6a1b6a7a675a6536152653275b16370a3b461b460b4b6714371703171bab6a7b754a65361526532637074ba60b4b754b6714351703164b0612075ba74ba71bab6a7a5b4a1b4b75474b154b140b1
private theorem box19941_23_gram301_checked : box19941_23_gram301.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram300_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram301_run (by decide +kernel)

private def box19941_23_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram300_right.bind (run row19941Orientation.signs 6 0xba71b7a1b74174baa1b4b754))).map Grid.toRows)
private def box19941_23_gram302_run0 : Option (Grid 12) := box19941_23_gram302_run0Rows.map Grid.ofRows
private theorem box19941_23_gram302_run0_eq : (box19941_23_gram300_right.bind (run row19941Orientation.signs 6 0xba71b7a1b74174baa1b4b754)) = box19941_23_gram302_run0 := by decide +kernel

private theorem box19941_23_gram302_run : box19941_23_gram300_right.bind (run row19941Orientation.signs 6 0xba71b7a1b74174baa1b4b754) = box19941_23_gram302_run0 :=
  box19941_23_gram302_run0_eq

def box19941_23_gram302 : Tree 12 := .close 6 0xba71b7a1b74174baa1b4b754
private theorem box19941_23_gram302_checked : box19941_23_gram302.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram300_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram302_run (by decide +kernel)

def box19941_23_gram300 : Tree 12 := .split 12 0x74baa6536052653250b16370b7306175a3b4b073605250b1 4 11 (65893543303546) box19941_23_gram301 box19941_23_gram302
private theorem box19941_23_gram300_checked : box19941_23_gram300.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram299_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram300_run box19941_23_gram300_left_eq box19941_23_gram300_right_eq box19941_23_gram301_checked box19941_23_gram302_checked

private def box19941_23_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram299_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_23_gram303_run0 : Option (Grid 12) := box19941_23_gram303_run0Rows.map Grid.ofRows
private theorem box19941_23_gram303_run0_eq : (box19941_23_gram299_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_23_gram303_run0 := by decide +kernel

private theorem box19941_23_gram303_run : box19941_23_gram299_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_23_gram303_run0 :=
  box19941_23_gram303_run0_eq

def box19941_23_gram303 : Tree 12 := .close 1 0xb031
private theorem box19941_23_gram303_checked : box19941_23_gram303.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram299_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram303_run (by decide +kernel)

def box19941_23_gram299 : Tree 12 := .split 23 0xb073703171bab75474bab75474bab75474bab75474bab75475ba74bab754705175baa5b4a1b4b75474b154b1b051 3 11 (-106078850061334) box19941_23_gram300 box19941_23_gram303
private theorem box19941_23_gram299_checked : box19941_23_gram299.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram298_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram299_run box19941_23_gram299_left_eq box19941_23_gram299_right_eq box19941_23_gram300_checked box19941_23_gram303_checked

private def box19941_23_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram298_right.bind (run row19941Orientation.signs 18 0x653265716320605250b171bab754b0737051a34175ba74ba71baa5b4a1b454b1b051b731))).map Grid.toRows)
private def box19941_23_gram304_run0 : Option (Grid 12) := box19941_23_gram304_run0Rows.map Grid.ofRows
private theorem box19941_23_gram304_run0_eq : (box19941_23_gram298_right.bind (run row19941Orientation.signs 18 0x653265716320605250b171bab754b0737051a34175ba74ba71baa5b4a1b454b1b051b731)) = box19941_23_gram304_run0 := by decide +kernel

private theorem box19941_23_gram304_run : box19941_23_gram298_right.bind (run row19941Orientation.signs 18 0x653265716320605250b171bab754b0737051a34175ba74ba71baa5b4a1b454b1b051b731) = box19941_23_gram304_run0 :=
  box19941_23_gram304_run0_eq

private def box19941_23_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram304_run0 0 0 3 11 (-105745263104633) false).map Grid.toRows)
private def box19941_23_gram304_left : Option (Grid 12) := box19941_23_gram304_leftRows.map Grid.ofRows
private theorem box19941_23_gram304_left_eq : splitChild? row19941Orientation.signs box19941_23_gram304_run0 0 0 3 11 (-105745263104633) false = box19941_23_gram304_left := by decide +kernel

private def box19941_23_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram304_run0 0 0 3 11 (-105745263104633) true).map Grid.toRows)
private def box19941_23_gram304_right : Option (Grid 12) := box19941_23_gram304_rightRows.map Grid.ofRows
private theorem box19941_23_gram304_right_eq : splitChild? row19941Orientation.signs box19941_23_gram304_run0 0 0 3 11 (-105745263104633) true = box19941_23_gram304_right := by decide +kernel

private def box19941_23_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram304_left.bind (run row19941Orientation.signs 7 0xb6a7a65365326320605250b1b073))).map Grid.toRows)
private def box19941_23_gram305_run0 : Option (Grid 12) := box19941_23_gram305_run0Rows.map Grid.ofRows
private theorem box19941_23_gram305_run0_eq : (box19941_23_gram304_left.bind (run row19941Orientation.signs 7 0xb6a7a65365326320605250b1b073)) = box19941_23_gram305_run0 := by decide +kernel

private theorem box19941_23_gram305_run : box19941_23_gram304_left.bind (run row19941Orientation.signs 7 0xb6a7a65365326320605250b1b073) = box19941_23_gram305_run0 :=
  box19941_23_gram305_run0_eq

private def box19941_23_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram305_run0 0 0 1 11 (88665954618451) false).map Grid.toRows)
private def box19941_23_gram305_left : Option (Grid 12) := box19941_23_gram305_leftRows.map Grid.ofRows
private theorem box19941_23_gram305_left_eq : splitChild? row19941Orientation.signs box19941_23_gram305_run0 0 0 1 11 (88665954618451) false = box19941_23_gram305_left := by decide +kernel

private def box19941_23_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram305_run0 0 0 1 11 (88665954618451) true).map Grid.toRows)
private def box19941_23_gram305_right : Option (Grid 12) := box19941_23_gram305_rightRows.map Grid.ofRows
private theorem box19941_23_gram305_right_eq : splitChild? row19941Orientation.signs box19941_23_gram305_run0 0 0 1 11 (88665954618451) true = box19941_23_gram305_right := by decide +kernel

private def box19941_23_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram305_left.bind (run row19941Orientation.signs 32 0x6052653265b1b6a1603163b0613061b4b6a164b063b0b6306130637561b460b4b6546052653264b0b6a76375a6536532b6716130637560b46052653275b1b67171ba6375a1b475b154b150b140b1b051b7316120))).map Grid.toRows)
private def box19941_23_gram306_run0 : Option (Grid 12) := box19941_23_gram306_run0Rows.map Grid.ofRows
private theorem box19941_23_gram306_run0_eq : (box19941_23_gram305_left.bind (run row19941Orientation.signs 32 0x6052653265b1b6a1603163b0613061b4b6a164b063b0b6306130637561b460b4b6546052653264b0b6a76375a6536532b6716130637560b46052653275b1b67171ba6375a1b475b154b150b140b1b051b7316120)) = box19941_23_gram306_run0 := by decide +kernel

private def box19941_23_gram306_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram306_run0.bind (run row19941Orientation.signs 10 0x6052653265b1b6a1603163b0613061b4b6a164b0))).map Grid.toRows)
private def box19941_23_gram306_run32 : Option (Grid 12) := box19941_23_gram306_run32Rows.map Grid.ofRows
private theorem box19941_23_gram306_run32_eq : (box19941_23_gram306_run0.bind (run row19941Orientation.signs 10 0x6052653265b1b6a1603163b0613061b4b6a164b0)) = box19941_23_gram306_run32 := by decide +kernel

private theorem box19941_23_gram306_run : box19941_23_gram305_left.bind (run row19941Orientation.signs 42 0x6052653265b1b6a1603163b0613061b4b6a164b063b0b6306130637561b460b4b6546052653264b0b6a76375a6536532b6716130637560b46052653275b1b67171ba6375a1b475b154b150b140b1b051b7316120) = box19941_23_gram306_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0x6052653265b1b6a1603163b0613061b4b6a164b063b0b6306130637561b460b4b6546052653264b0b6a76375a6536532b6716130637560b46052653275b1b67171ba6375a1b475b154b150b140b1b051b7316120 box19941_23_gram306_run0_eq (box19941_23_gram306_run32_eq)

def box19941_23_gram306 : Tree 12 := .close 42 0x6052653265b1b6a1603163b0613061b4b6a164b063b0b6306130637561b460b4b6546052653264b0b6a76375a6536532b6716130637560b46052653275b1b67171ba6375a1b475b154b150b140b1b051b7316120
private theorem box19941_23_gram306_checked : box19941_23_gram306.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram305_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram306_run (by decide +kernel)

private def box19941_23_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram305_right.bind (run row19941Orientation.signs 32 0x631061ba63a560b4b65460526532a6b164b1b6a163b061b0b630637561b460b4b65460526532b67164b06120b6a76375a5b460b4a653605275b154b1a3b150b140b1b671b051b7316120))).map Grid.toRows)
private def box19941_23_gram307_run0 : Option (Grid 12) := box19941_23_gram307_run0Rows.map Grid.ofRows
private theorem box19941_23_gram307_run0_eq : (box19941_23_gram305_right.bind (run row19941Orientation.signs 32 0x631061ba63a560b4b65460526532a6b164b1b6a163b061b0b630637561b460b4b65460526532b67164b06120b6a76375a5b460b4a653605275b154b1a3b150b140b1b671b051b7316120)) = box19941_23_gram307_run0 := by decide +kernel

private def box19941_23_gram307_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram307_run0.bind (run row19941Orientation.signs 5 0x631061ba63a560b4b654))).map Grid.toRows)
private def box19941_23_gram307_run32 : Option (Grid 12) := box19941_23_gram307_run32Rows.map Grid.ofRows
private theorem box19941_23_gram307_run32_eq : (box19941_23_gram307_run0.bind (run row19941Orientation.signs 5 0x631061ba63a560b4b654)) = box19941_23_gram307_run32 := by decide +kernel

private theorem box19941_23_gram307_run : box19941_23_gram305_right.bind (run row19941Orientation.signs 37 0x631061ba63a560b4b65460526532a6b164b1b6a163b061b0b630637561b460b4b65460526532b67164b06120b6a76375a5b460b4a653605275b154b1a3b150b140b1b671b051b7316120) = box19941_23_gram307_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0x631061ba63a560b4b65460526532a6b164b1b6a163b061b0b630637561b460b4b65460526532b67164b06120b6a76375a5b460b4a653605275b154b1a3b150b140b1b671b051b7316120 box19941_23_gram307_run0_eq (box19941_23_gram307_run32_eq)

def box19941_23_gram307 : Tree 12 := .close 37 0x631061ba63a560b4b65460526532a6b164b1b6a163b061b0b630637561b460b4b65460526532b67164b06120b6a76375a5b460b4a653605275b154b1a3b150b140b1b671b051b7316120
private theorem box19941_23_gram307_checked : box19941_23_gram307.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram305_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram307_run (by decide +kernel)

def box19941_23_gram305 : Tree 12 := .split 7 0xb6a7a65365326320605250b1b073 1 11 (88665954618451) box19941_23_gram306 box19941_23_gram307
private theorem box19941_23_gram305_checked : box19941_23_gram305.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram304_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram305_run box19941_23_gram305_left_eq box19941_23_gram305_right_eq box19941_23_gram306_checked box19941_23_gram307_checked

private def box19941_23_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram304_right.bind (run row19941Orientation.signs 8 0x6532632074ba605250b143bab073b730))).map Grid.toRows)
private def box19941_23_gram308_run0 : Option (Grid 12) := box19941_23_gram308_run0Rows.map Grid.ofRows
private theorem box19941_23_gram308_run0_eq : (box19941_23_gram304_right.bind (run row19941Orientation.signs 8 0x6532632074ba605250b143bab073b730)) = box19941_23_gram308_run0 := by decide +kernel

private theorem box19941_23_gram308_run : box19941_23_gram304_right.bind (run row19941Orientation.signs 8 0x6532632074ba605250b143bab073b730) = box19941_23_gram308_run0 :=
  box19941_23_gram308_run0_eq

private def box19941_23_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram308_run0 0 0 1 11 (88665954618451) false).map Grid.toRows)
private def box19941_23_gram308_left : Option (Grid 12) := box19941_23_gram308_leftRows.map Grid.ofRows
private theorem box19941_23_gram308_left_eq : splitChild? row19941Orientation.signs box19941_23_gram308_run0 0 0 1 11 (88665954618451) false = box19941_23_gram308_left := by decide +kernel

private def box19941_23_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram308_run0 0 0 1 11 (88665954618451) true).map Grid.toRows)
private def box19941_23_gram308_right : Option (Grid 12) := box19941_23_gram308_rightRows.map Grid.ofRows
private theorem box19941_23_gram308_right_eq : splitChild? row19941Orientation.signs box19941_23_gram308_run0 0 0 1 11 (88665954618451) true = box19941_23_gram308_right := by decide +kernel

private def box19941_23_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram308_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_23_gram309_run0 : Option (Grid 12) := box19941_23_gram309_run0Rows.map Grid.ofRows
private theorem box19941_23_gram309_run0_eq : (box19941_23_gram308_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_23_gram309_run0 := by decide +kernel

private theorem box19941_23_gram309_run : box19941_23_gram308_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_23_gram309_run0 :=
  box19941_23_gram309_run0_eq

def box19941_23_gram309 : Tree 12 := .close 1 0xb031
private theorem box19941_23_gram309_checked : box19941_23_gram309.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram308_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram309_run (by decide +kernel)

private def box19941_23_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram308_right.bind (run row19941Orientation.signs 32 0xa632a26163b02130612061bab6a732a6a276a3b521b5a675637560b4a5b3a2b372b3a263b653a653b253725361535362b6326532a5b175b1a3b1b671534164b021306320321071bab6a721b5a1b4b754a653b2536052a5b154b150b140b1b671b251b051))).map Grid.toRows)
private def box19941_23_gram310_run0 : Option (Grid 12) := box19941_23_gram310_run0Rows.map Grid.ofRows
private theorem box19941_23_gram310_run0_eq : (box19941_23_gram308_right.bind (run row19941Orientation.signs 32 0xa632a26163b02130612061bab6a732a6a276a3b521b5a675637560b4a5b3a2b372b3a263b653a653b253725361535362b6326532a5b175b1a3b1b671534164b021306320321071bab6a721b5a1b4b754a653b2536052a5b154b150b140b1b671b251b051)) = box19941_23_gram310_run0 := by decide +kernel

private def box19941_23_gram310_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram310_run0.bind (run row19941Orientation.signs 18 0xa632a26163b02130612061bab6a732a6a276a3b521b5a675637560b4a5b3a2b372b3a263))).map Grid.toRows)
private def box19941_23_gram310_run32 : Option (Grid 12) := box19941_23_gram310_run32Rows.map Grid.ofRows
private theorem box19941_23_gram310_run32_eq : (box19941_23_gram310_run0.bind (run row19941Orientation.signs 18 0xa632a26163b02130612061bab6a732a6a276a3b521b5a675637560b4a5b3a2b372b3a263)) = box19941_23_gram310_run32 := by decide +kernel

private theorem box19941_23_gram310_run : box19941_23_gram308_right.bind (run row19941Orientation.signs 50 0xa632a26163b02130612061bab6a732a6a276a3b521b5a675637560b4a5b3a2b372b3a263b653a653b253725361535362b6326532a5b175b1a3b1b671534164b021306320321071bab6a721b5a1b4b754a653b2536052a5b154b150b140b1b671b251b051) = box19941_23_gram310_run32 :=
  run_from_eq row19941Orientation.signs 32 18 0xa632a26163b02130612061bab6a732a6a276a3b521b5a675637560b4a5b3a2b372b3a263b653a653b253725361535362b6326532a5b175b1a3b1b671534164b021306320321071bab6a721b5a1b4b754a653b2536052a5b154b150b140b1b671b251b051 box19941_23_gram310_run0_eq (box19941_23_gram310_run32_eq)

def box19941_23_gram310 : Tree 12 := .close 50 0xa632a26163b02130612061bab6a732a6a276a3b521b5a675637560b4a5b3a2b372b3a263b653a653b253725361535362b6326532a5b175b1a3b1b671534164b021306320321071bab6a721b5a1b4b754a653b2536052a5b154b150b140b1b671b251b051
private theorem box19941_23_gram310_checked : box19941_23_gram310.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram308_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram310_run (by decide +kernel)

def box19941_23_gram308 : Tree 12 := .split 8 0x6532632074ba605250b143bab073b730 1 11 (88665954618451) box19941_23_gram309 box19941_23_gram310
private theorem box19941_23_gram308_checked : box19941_23_gram308.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram304_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram308_run box19941_23_gram308_left_eq box19941_23_gram308_right_eq box19941_23_gram309_checked box19941_23_gram310_checked

def box19941_23_gram304 : Tree 12 := .split 18 0x653265716320605250b171bab754b0737051a34175ba74ba71baa5b4a1b454b1b051b731 3 11 (-105745263104633) box19941_23_gram305 box19941_23_gram308
private theorem box19941_23_gram304_checked : box19941_23_gram304.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram298_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram304_run box19941_23_gram304_left_eq box19941_23_gram304_right_eq box19941_23_gram305_checked box19941_23_gram308_checked

def box19941_23_gram298 : Tree 12 := .split 0 0x0 1 11 (82972851789725) box19941_23_gram299 box19941_23_gram304
private theorem box19941_23_gram298_checked : box19941_23_gram298.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram284_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram298_run box19941_23_gram298_left_eq box19941_23_gram298_right_eq box19941_23_gram299_checked box19941_23_gram304_checked

def box19941_23_gram284 : Tree 12 := .split 3 0x7430435154b1 4 11 (60200440474820) box19941_23_gram285 box19941_23_gram298
theorem box19941_23_gram284_checked : box19941_23_gram284.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram274_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram284_run box19941_23_gram284_left_eq box19941_23_gram284_right_eq box19941_23_gram285_checked box19941_23_gram298_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
