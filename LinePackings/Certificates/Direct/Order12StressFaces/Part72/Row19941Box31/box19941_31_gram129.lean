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
private def box19941_31_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram111_right.bind (run row19941Orientation.signs 5 0x708187b381b3b731b031))).map Grid.toRows)
private def box19941_31_gram129_run0 : Option (Grid 12) := box19941_31_gram129_run0Rows.map Grid.ofRows
private theorem box19941_31_gram129_run0_eq : (box19941_31_gram111_right.bind (run row19941Orientation.signs 5 0x708187b381b3b731b031)) = box19941_31_gram129_run0 := by decide +kernel

private theorem box19941_31_gram129_run : box19941_31_gram111_right.bind (run row19941Orientation.signs 5 0x708187b381b3b731b031) = box19941_31_gram129_run0 :=
  box19941_31_gram129_run0_eq

private def box19941_31_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram129_run0 0 0 3 11 (-131267027983806) false).map Grid.toRows)
private def box19941_31_gram129_left : Option (Grid 12) := box19941_31_gram129_leftRows.map Grid.ofRows
private theorem box19941_31_gram129_left_eq : splitChild? row19941Orientation.signs box19941_31_gram129_run0 0 0 3 11 (-131267027983806) false = box19941_31_gram129_left := by decide +kernel

private def box19941_31_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram129_run0 0 0 3 11 (-131267027983806) true).map Grid.toRows)
private def box19941_31_gram129_right : Option (Grid 12) := box19941_31_gram129_rightRows.map Grid.ofRows
private theorem box19941_31_gram129_right_eq : splitChild? row19941Orientation.signs box19941_31_gram129_run0 0 0 3 11 (-131267027983806) true = box19941_31_gram129_right := by decide +kernel

private def box19941_31_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram129_left.bind (run row19941Orientation.signs 18 0x5362532121303210215353622130321021535362653221303210215365b253b1b671b731))).map Grid.toRows)
private def box19941_31_gram130_run0 : Option (Grid 12) := box19941_31_gram130_run0Rows.map Grid.ofRows
private theorem box19941_31_gram130_run0_eq : (box19941_31_gram129_left.bind (run row19941Orientation.signs 18 0x5362532121303210215353622130321021535362653221303210215365b253b1b671b731)) = box19941_31_gram130_run0 := by decide +kernel

private theorem box19941_31_gram130_run : box19941_31_gram129_left.bind (run row19941Orientation.signs 18 0x5362532121303210215353622130321021535362653221303210215365b253b1b671b731) = box19941_31_gram130_run0 :=
  box19941_31_gram130_run0_eq

def box19941_31_gram130 : Tree 12 := .close 18 0x5362532121303210215353622130321021535362653221303210215365b253b1b671b731
private theorem box19941_31_gram130_checked : box19941_31_gram130.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram129_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram130_run (by decide +kernel)

private def box19941_31_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram129_right.bind (run row19941Orientation.signs 12 0x65716120605250b165716120b073605250b1708187b3b073))).map Grid.toRows)
private def box19941_31_gram131_run0 : Option (Grid 12) := box19941_31_gram131_run0Rows.map Grid.ofRows
private theorem box19941_31_gram131_run0_eq : (box19941_31_gram129_right.bind (run row19941Orientation.signs 12 0x65716120605250b165716120b073605250b1708187b3b073)) = box19941_31_gram131_run0 := by decide +kernel

private theorem box19941_31_gram131_run : box19941_31_gram129_right.bind (run row19941Orientation.signs 12 0x65716120605250b165716120b073605250b1708187b3b073) = box19941_31_gram131_run0 :=
  box19941_31_gram131_run0_eq

private def box19941_31_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram131_run0 0 0 4 11 (64039745413261) false).map Grid.toRows)
private def box19941_31_gram131_left : Option (Grid 12) := box19941_31_gram131_leftRows.map Grid.ofRows
private theorem box19941_31_gram131_left_eq : splitChild? row19941Orientation.signs box19941_31_gram131_run0 0 0 4 11 (64039745413261) false = box19941_31_gram131_left := by decide +kernel

private def box19941_31_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram131_run0 0 0 4 11 (64039745413261) true).map Grid.toRows)
private def box19941_31_gram131_right : Option (Grid 12) := box19941_31_gram131_rightRows.map Grid.ofRows
private theorem box19941_31_gram131_right_eq : splitChild? row19941Orientation.signs box19941_31_gram131_run0 0 0 4 11 (64039745413261) true = box19941_31_gram131_right := by decide +kernel

private theorem box19941_31_gram132_run : box19941_31_gram131_left.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram131_left :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram131_left

private def box19941_31_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram131_left 0 0 1 11 (69642018960806) false).map Grid.toRows)
private def box19941_31_gram132_left : Option (Grid 12) := box19941_31_gram132_leftRows.map Grid.ofRows
private theorem box19941_31_gram132_left_eq : splitChild? row19941Orientation.signs box19941_31_gram131_left 0 0 1 11 (69642018960806) false = box19941_31_gram132_left := by decide +kernel

private def box19941_31_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram131_left 0 0 1 11 (69642018960806) true).map Grid.toRows)
private def box19941_31_gram132_right : Option (Grid 12) := box19941_31_gram132_rightRows.map Grid.ofRows
private theorem box19941_31_gram132_right_eq : splitChild? row19941Orientation.signs box19941_31_gram131_left 0 0 1 11 (69642018960806) true = box19941_31_gram132_right := by decide +kernel

private def box19941_31_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram132_left.bind (run row19941Orientation.signs 19 0x6532b671a05163206052653270316320612071ba42b5a1b4b652605254b150b1b251b051b731))).map Grid.toRows)
private def box19941_31_gram133_run0 : Option (Grid 12) := box19941_31_gram133_run0Rows.map Grid.ofRows
private theorem box19941_31_gram133_run0_eq : (box19941_31_gram132_left.bind (run row19941Orientation.signs 19 0x6532b671a05163206052653270316320612071ba42b5a1b4b652605254b150b1b251b051b731)) = box19941_31_gram133_run0 := by decide +kernel

private theorem box19941_31_gram133_run : box19941_31_gram132_left.bind (run row19941Orientation.signs 19 0x6532b671a05163206052653270316320612071ba42b5a1b4b652605254b150b1b251b051b731) = box19941_31_gram133_run0 :=
  box19941_31_gram133_run0_eq

private def box19941_31_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram133_run0 0 0 3 11 (-125664754436261) false).map Grid.toRows)
private def box19941_31_gram133_left : Option (Grid 12) := box19941_31_gram133_leftRows.map Grid.ofRows
private theorem box19941_31_gram133_left_eq : splitChild? row19941Orientation.signs box19941_31_gram133_run0 0 0 3 11 (-125664754436261) false = box19941_31_gram133_left := by decide +kernel

private def box19941_31_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram133_run0 0 0 3 11 (-125664754436261) true).map Grid.toRows)
private def box19941_31_gram133_right : Option (Grid 12) := box19941_31_gram133_rightRows.map Grid.ofRows
private theorem box19941_31_gram133_right_eq : splitChild? row19941Orientation.signs box19941_31_gram133_run0 0 0 3 11 (-125664754436261) true = box19941_31_gram133_right := by decide +kernel

private def box19941_31_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram133_left.bind (run row19941Orientation.signs 32 0x931093b891b49084906292b18490b980b9406094906292b1b980b940906292b1b251b940213032109076b26560b4918490842153653264b19781b671904184b063206120321060b49184817380732153605250b140b1b671703184b021306120321071ba60b487b381b3b073215353b140b1b671b731b031))).map Grid.toRows)
private def box19941_31_gram134_run0 : Option (Grid 12) := box19941_31_gram134_run0Rows.map Grid.ofRows
private theorem box19941_31_gram134_run0_eq : (box19941_31_gram133_left.bind (run row19941Orientation.signs 32 0x931093b891b49084906292b18490b980b9406094906292b1b980b940906292b1b251b940213032109076b26560b4918490842153653264b19781b671904184b063206120321060b49184817380732153605250b140b1b671703184b021306120321071ba60b487b381b3b073215353b140b1b671b731b031)) = box19941_31_gram134_run0 := by decide +kernel

private def box19941_31_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram134_run0.bind (run row19941Orientation.signs 28 0x931093b891b49084906292b18490b980b9406094906292b1b980b940906292b1b251b940213032109076b26560b4918490842153653264b1))).map Grid.toRows)
private def box19941_31_gram134_run32 : Option (Grid 12) := box19941_31_gram134_run32Rows.map Grid.ofRows
private theorem box19941_31_gram134_run32_eq : (box19941_31_gram134_run0.bind (run row19941Orientation.signs 28 0x931093b891b49084906292b18490b980b9406094906292b1b980b940906292b1b251b940213032109076b26560b4918490842153653264b1)) = box19941_31_gram134_run32 := by decide +kernel

private theorem box19941_31_gram134_run : box19941_31_gram133_left.bind (run row19941Orientation.signs 60 0x931093b891b49084906292b18490b980b9406094906292b1b980b940906292b1b251b940213032109076b26560b4918490842153653264b19781b671904184b063206120321060b49184817380732153605250b140b1b671703184b021306120321071ba60b487b381b3b073215353b140b1b671b731b031) = box19941_31_gram134_run32 :=
  run_from_eq row19941Orientation.signs 32 28 0x931093b891b49084906292b18490b980b9406094906292b1b980b940906292b1b251b940213032109076b26560b4918490842153653264b19781b671904184b063206120321060b49184817380732153605250b140b1b671703184b021306120321071ba60b487b381b3b073215353b140b1b671b731b031 box19941_31_gram134_run0_eq (box19941_31_gram134_run32_eq)

def box19941_31_gram134 : Tree 12 := .close 60 0x931093b891b49084906292b18490b980b9406094906292b1b980b940906292b1b251b940213032109076b26560b4918490842153653264b19781b671904184b063206120321060b49184817380732153605250b140b1b671703184b021306120321071ba60b487b381b3b073215353b140b1b671b731b031
private theorem box19941_31_gram134_checked : box19941_31_gram134.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram133_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram134_run (by decide +kernel)

private def box19941_31_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram133_right.bind (run row19941Orientation.signs 26 0xb460b63063203210b6a760b42153b6526052653264b153b1b671635161b0b240a63063205310a0b460b46052a3b150b140b1b031))).map Grid.toRows)
private def box19941_31_gram135_run0 : Option (Grid 12) := box19941_31_gram135_run0Rows.map Grid.ofRows
private theorem box19941_31_gram135_run0_eq : (box19941_31_gram133_right.bind (run row19941Orientation.signs 26 0xb460b63063203210b6a760b42153b6526052653264b153b1b671635161b0b240a63063205310a0b460b46052a3b150b140b1b031)) = box19941_31_gram135_run0 := by decide +kernel

private theorem box19941_31_gram135_run : box19941_31_gram133_right.bind (run row19941Orientation.signs 26 0xb460b63063203210b6a760b42153b6526052653264b153b1b671635161b0b240a63063205310a0b460b46052a3b150b140b1b031) = box19941_31_gram135_run0 :=
  box19941_31_gram135_run0_eq

def box19941_31_gram135 : Tree 12 := .close 26 0xb460b63063203210b6a760b42153b6526052653264b153b1b671635161b0b240a63063205310a0b460b46052a3b150b140b1b031
private theorem box19941_31_gram135_checked : box19941_31_gram135.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram133_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram135_run (by decide +kernel)

def box19941_31_gram133 : Tree 12 := .split 19 0x6532b671a05163206052653270316320612071ba42b5a1b4b652605254b150b1b251b051b731 3 11 (-125664754436261) box19941_31_gram134 box19941_31_gram135
private theorem box19941_31_gram133_checked : box19941_31_gram133.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram132_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram133_run box19941_31_gram133_left_eq box19941_31_gram133_right_eq box19941_31_gram134_checked box19941_31_gram135_checked

private def box19941_31_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram132_right.bind (run row19941Orientation.signs 15 0x817360526532703184b071ba63b8a1b4b65250b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_31_gram136_run0 : Option (Grid 12) := box19941_31_gram136_run0Rows.map Grid.ofRows
private theorem box19941_31_gram136_run0_eq : (box19941_31_gram132_right.bind (run row19941Orientation.signs 15 0x817360526532703184b071ba63b8a1b4b65250b140b1b671b251b731b031)) = box19941_31_gram136_run0 := by decide +kernel

private theorem box19941_31_gram136_run : box19941_31_gram132_right.bind (run row19941Orientation.signs 15 0x817360526532703184b071ba63b8a1b4b65250b140b1b671b251b731b031) = box19941_31_gram136_run0 :=
  box19941_31_gram136_run0_eq

private def box19941_31_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram136_run0 0 0 3 11 (-125664754436261) false).map Grid.toRows)
private def box19941_31_gram136_left : Option (Grid 12) := box19941_31_gram136_leftRows.map Grid.ofRows
private theorem box19941_31_gram136_left_eq : splitChild? row19941Orientation.signs box19941_31_gram136_run0 0 0 3 11 (-125664754436261) false = box19941_31_gram136_left := by decide +kernel

private def box19941_31_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram136_run0 0 0 3 11 (-125664754436261) true).map Grid.toRows)
private def box19941_31_gram136_right : Option (Grid 12) := box19941_31_gram136_rightRows.map Grid.ofRows
private theorem box19941_31_gram136_right_eq : splitChild? row19941Orientation.signs box19941_31_gram136_run0 0 0 3 11 (-125664754436261) true = box19941_31_gram136_right := by decide +kernel

private def box19941_31_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram136_left.bind (run row19941Orientation.signs 32 0x8094906292b184b0b980b940213032109076b26560b491848173807321535362605264b150b140b19781b671b251904184b021306120321071ba61b460b4918487b381b380b370b3b073215364b153b1b671b731b031))).map Grid.toRows)
private def box19941_31_gram137_run0 : Option (Grid 12) := box19941_31_gram137_run0Rows.map Grid.ofRows
private theorem box19941_31_gram137_run0_eq : (box19941_31_gram136_left.bind (run row19941Orientation.signs 32 0x8094906292b184b0b980b940213032109076b26560b491848173807321535362605264b150b140b19781b671b251904184b021306120321071ba61b460b4918487b381b380b370b3b073215364b153b1b671b731b031)) = box19941_31_gram137_run0 := by decide +kernel

private def box19941_31_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram137_run0.bind (run row19941Orientation.signs 11 0x8094906292b184b0b980b940213032109076b26560b4))).map Grid.toRows)
private def box19941_31_gram137_run32 : Option (Grid 12) := box19941_31_gram137_run32Rows.map Grid.ofRows
private theorem box19941_31_gram137_run32_eq : (box19941_31_gram137_run0.bind (run row19941Orientation.signs 11 0x8094906292b184b0b980b940213032109076b26560b4)) = box19941_31_gram137_run32 := by decide +kernel

private theorem box19941_31_gram137_run : box19941_31_gram136_left.bind (run row19941Orientation.signs 43 0x8094906292b184b0b980b940213032109076b26560b491848173807321535362605264b150b140b19781b671b251904184b021306120321071ba61b460b4918487b381b380b370b3b073215364b153b1b671b731b031) = box19941_31_gram137_run32 :=
  run_from_eq row19941Orientation.signs 32 11 0x8094906292b184b0b980b940213032109076b26560b491848173807321535362605264b150b140b19781b671b251904184b021306120321071ba61b460b4918487b381b380b370b3b073215364b153b1b671b731b031 box19941_31_gram137_run0_eq (box19941_31_gram137_run32_eq)

def box19941_31_gram137 : Tree 12 := .close 43 0x8094906292b184b0b980b940213032109076b26560b491848173807321535362605264b150b140b19781b671b251904184b021306120321071ba61b460b4918487b381b380b370b3b073215364b153b1b671b731b031
private theorem box19941_31_gram137_checked : box19941_31_gram137.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram136_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram137_run (by decide +kernel)

private def box19941_31_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram136_right.bind (run row19941Orientation.signs 12 0xb67190416120918484b08073605250b140b187b381b3b073))).map Grid.toRows)
private def box19941_31_gram138_run0 : Option (Grid 12) := box19941_31_gram138_run0Rows.map Grid.ofRows
private theorem box19941_31_gram138_run0_eq : (box19941_31_gram136_right.bind (run row19941Orientation.signs 12 0xb67190416120918484b08073605250b140b187b381b3b073)) = box19941_31_gram138_run0 := by decide +kernel

private theorem box19941_31_gram138_run : box19941_31_gram136_right.bind (run row19941Orientation.signs 12 0xb67190416120918484b08073605250b140b187b381b3b073) = box19941_31_gram138_run0 :=
  box19941_31_gram138_run0_eq

private def box19941_31_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram138_run0 0 0 4 11 (58437471865716) false).map Grid.toRows)
private def box19941_31_gram138_left : Option (Grid 12) := box19941_31_gram138_leftRows.map Grid.ofRows
private theorem box19941_31_gram138_left_eq : splitChild? row19941Orientation.signs box19941_31_gram138_run0 0 0 4 11 (58437471865716) false = box19941_31_gram138_left := by decide +kernel

private def box19941_31_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram138_run0 0 0 4 11 (58437471865716) true).map Grid.toRows)
private def box19941_31_gram138_right : Option (Grid 12) := box19941_31_gram138_rightRows.map Grid.ofRows
private theorem box19941_31_gram138_right_eq : splitChild? row19941Orientation.signs box19941_31_gram138_run0 0 0 4 11 (58437471865716) true = box19941_31_gram138_right := by decide +kernel

private def box19941_31_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram138_left.bind (run row19941Orientation.signs 32 0x3190913093b891b49084906292a08490b980b940a940906292a0906292b1b980906292b1b98021303210a253906292b1b251b980213032109076b26560b421536532978163203210b6a7918490842153534184b0b940a630632043ba907660b481738073a3b19781b671a251a0517031612071baa9b4a5b4a1b460b454b140b164b0))).map Grid.toRows)
private def box19941_31_gram139_run0 : Option (Grid 12) := box19941_31_gram139_run0Rows.map Grid.ofRows
private theorem box19941_31_gram139_run0_eq : (box19941_31_gram138_left.bind (run row19941Orientation.signs 32 0x3190913093b891b49084906292a08490b980b940a940906292a0906292b1b980906292b1b98021303210a253906292b1b251b980213032109076b26560b421536532978163203210b6a7918490842153534184b0b940a630632043ba907660b481738073a3b19781b671a251a0517031612071baa9b4a5b4a1b460b454b140b164b0)) = box19941_31_gram139_run0 := by decide +kernel

private def box19941_31_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram139_run0.bind (run row19941Orientation.signs 32 0x3190913093b891b49084906292a08490b980b940a940906292a0906292b1b980906292b1b98021303210a253906292b1b251b980213032109076b26560b421536532))).map Grid.toRows)
private def box19941_31_gram139_run32 : Option (Grid 12) := box19941_31_gram139_run32Rows.map Grid.ofRows
private theorem box19941_31_gram139_run32_eq : (box19941_31_gram139_run0.bind (run row19941Orientation.signs 32 0x3190913093b891b49084906292a08490b980b940a940906292a0906292b1b980906292b1b98021303210a253906292b1b251b980213032109076b26560b421536532)) = box19941_31_gram139_run32 := by decide +kernel

private def box19941_31_gram139_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram139_run32.bind (run row19941Orientation.signs 1 0x3190))).map Grid.toRows)
private def box19941_31_gram139_run64 : Option (Grid 12) := box19941_31_gram139_run64Rows.map Grid.ofRows
private theorem box19941_31_gram139_run64_eq : (box19941_31_gram139_run32.bind (run row19941Orientation.signs 1 0x3190)) = box19941_31_gram139_run64 := by decide +kernel

private theorem box19941_31_gram139_run : box19941_31_gram138_left.bind (run row19941Orientation.signs 65 0x3190913093b891b49084906292a08490b980b940a940906292a0906292b1b980906292b1b98021303210a253906292b1b251b980213032109076b26560b421536532978163203210b6a7918490842153534184b0b940a630632043ba907660b481738073a3b19781b671a251a0517031612071baa9b4a5b4a1b460b454b140b164b0) = box19941_31_gram139_run64 :=
  run_from_eq row19941Orientation.signs 32 33 0x3190913093b891b49084906292a08490b980b940a940906292a0906292b1b980906292b1b98021303210a253906292b1b251b980213032109076b26560b421536532978163203210b6a7918490842153534184b0b940a630632043ba907660b481738073a3b19781b671a251a0517031612071baa9b4a5b4a1b460b454b140b164b0 box19941_31_gram139_run0_eq (run_from_eq row19941Orientation.signs 32 1 0x3190913093b891b49084906292a08490b980b940a940906292a0906292b1b980906292b1b98021303210a253906292b1b251b980213032109076b26560b421536532 box19941_31_gram139_run32_eq (box19941_31_gram139_run64_eq))

def box19941_31_gram139 : Tree 12 := .close 65 0x3190913093b891b49084906292a08490b980b940a940906292a0906292b1b980906292b1b98021303210a253906292b1b251b980213032109076b26560b421536532978163203210b6a7918490842153534184b0b940a630632043ba907660b481738073a3b19781b671a251a0517031612071baa9b4a5b4a1b460b454b140b164b0
private theorem box19941_31_gram139_checked : box19941_31_gram139.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram138_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram139_run (by decide +kernel)

private def box19941_31_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram138_right.bind (run row19941Orientation.signs 32 0x9130931093b891b491a49084906292b18490b980b940a940b265906292b1b671b251b980b94021303210b26560b4215390626152653264b192b1b671637021303210b26560b49184215361526532b671b251534184b0b9806370b940213061203210907660b481738073215364b143a19781b671a05153417031612043ba71baa5b4a1b460b49184908454b140b184b0))).map Grid.toRows)
private def box19941_31_gram140_run0 : Option (Grid 12) := box19941_31_gram140_run0Rows.map Grid.ofRows
private theorem box19941_31_gram140_run0_eq : (box19941_31_gram138_right.bind (run row19941Orientation.signs 32 0x9130931093b891b491a49084906292b18490b980b940a940b265906292b1b671b251b980b94021303210b26560b4215390626152653264b192b1b671637021303210b26560b49184215361526532b671b251534184b0b9806370b940213061203210907660b481738073215364b143a19781b671a05153417031612043ba71baa5b4a1b460b49184908454b140b184b0)) = box19941_31_gram140_run0 := by decide +kernel

private def box19941_31_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram140_run0.bind (run row19941Orientation.signs 32 0x9130931093b891b491a49084906292b18490b980b940a940b265906292b1b671b251b980b94021303210b26560b4215390626152653264b192b1b671637021303210b26560b49184215361526532b671))).map Grid.toRows)
private def box19941_31_gram140_run32 : Option (Grid 12) := box19941_31_gram140_run32Rows.map Grid.ofRows
private theorem box19941_31_gram140_run32_eq : (box19941_31_gram140_run0.bind (run row19941Orientation.signs 32 0x9130931093b891b491a49084906292b18490b980b940a940b265906292b1b671b251b980b94021303210b26560b4215390626152653264b192b1b671637021303210b26560b49184215361526532b671)) = box19941_31_gram140_run32 := by decide +kernel

private def box19941_31_gram140_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram140_run32.bind (run row19941Orientation.signs 8 0x9130931093b891b491a49084906292b1))).map Grid.toRows)
private def box19941_31_gram140_run64 : Option (Grid 12) := box19941_31_gram140_run64Rows.map Grid.ofRows
private theorem box19941_31_gram140_run64_eq : (box19941_31_gram140_run32.bind (run row19941Orientation.signs 8 0x9130931093b891b491a49084906292b1)) = box19941_31_gram140_run64 := by decide +kernel

private theorem box19941_31_gram140_run : box19941_31_gram138_right.bind (run row19941Orientation.signs 72 0x9130931093b891b491a49084906292b18490b980b940a940b265906292b1b671b251b980b94021303210b26560b4215390626152653264b192b1b671637021303210b26560b49184215361526532b671b251534184b0b9806370b940213061203210907660b481738073215364b143a19781b671a05153417031612043ba71baa5b4a1b460b49184908454b140b184b0) = box19941_31_gram140_run64 :=
  run_from_eq row19941Orientation.signs 32 40 0x9130931093b891b491a49084906292b18490b980b940a940b265906292b1b671b251b980b94021303210b26560b4215390626152653264b192b1b671637021303210b26560b49184215361526532b671b251534184b0b9806370b940213061203210907660b481738073215364b143a19781b671a05153417031612043ba71baa5b4a1b460b49184908454b140b184b0 box19941_31_gram140_run0_eq (run_from_eq row19941Orientation.signs 32 8 0x9130931093b891b491a49084906292b18490b980b940a940b265906292b1b671b251b980b94021303210b26560b4215390626152653264b192b1b671637021303210b26560b49184215361526532b671 box19941_31_gram140_run32_eq (box19941_31_gram140_run64_eq))

def box19941_31_gram140 : Tree 12 := .close 72 0x9130931093b891b491a49084906292b18490b980b940a940b265906292b1b671b251b980b94021303210b26560b4215390626152653264b192b1b671637021303210b26560b49184215361526532b671b251534184b0b9806370b940213061203210907660b481738073215364b143a19781b671a05153417031612043ba71baa5b4a1b460b49184908454b140b184b0
private theorem box19941_31_gram140_checked : box19941_31_gram140.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram138_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram140_run (by decide +kernel)

def box19941_31_gram138 : Tree 12 := .split 12 0xb67190416120918484b08073605250b140b187b381b3b073 4 11 (58437471865716) box19941_31_gram139 box19941_31_gram140
private theorem box19941_31_gram138_checked : box19941_31_gram138.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram136_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram138_run box19941_31_gram138_left_eq box19941_31_gram138_right_eq box19941_31_gram139_checked box19941_31_gram140_checked

def box19941_31_gram136 : Tree 12 := .split 15 0x817360526532703184b071ba63b8a1b4b65250b140b1b671b251b731b031 3 11 (-125664754436261) box19941_31_gram137 box19941_31_gram138
private theorem box19941_31_gram136_checked : box19941_31_gram136.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram132_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram136_run box19941_31_gram136_left_eq box19941_31_gram136_right_eq box19941_31_gram137_checked box19941_31_gram138_checked

def box19941_31_gram132 : Tree 12 := .split 0 0x0 1 11 (69642018960806) box19941_31_gram133 box19941_31_gram136
private theorem box19941_31_gram132_checked : box19941_31_gram132.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram131_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram132_run box19941_31_gram132_left_eq box19941_31_gram132_right_eq box19941_31_gram133_checked box19941_31_gram136_checked

private def box19941_31_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram131_right.bind (run row19941Orientation.signs 3 0x703171baa1b4))).map Grid.toRows)
private def box19941_31_gram141_run0 : Option (Grid 12) := box19941_31_gram141_run0Rows.map Grid.ofRows
private theorem box19941_31_gram141_run0_eq : (box19941_31_gram131_right.bind (run row19941Orientation.signs 3 0x703171baa1b4)) = box19941_31_gram141_run0 := by decide +kernel

private theorem box19941_31_gram141_run : box19941_31_gram131_right.bind (run row19941Orientation.signs 3 0x703171baa1b4) = box19941_31_gram141_run0 :=
  box19941_31_gram141_run0_eq

private def box19941_31_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram141_run0 0 0 1 11 (69642018960806) false).map Grid.toRows)
private def box19941_31_gram141_left : Option (Grid 12) := box19941_31_gram141_leftRows.map Grid.ofRows
private theorem box19941_31_gram141_left_eq : splitChild? row19941Orientation.signs box19941_31_gram141_run0 0 0 1 11 (69642018960806) false = box19941_31_gram141_left := by decide +kernel

private def box19941_31_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram141_run0 0 0 1 11 (69642018960806) true).map Grid.toRows)
private def box19941_31_gram141_right : Option (Grid 12) := box19941_31_gram141_rightRows.map Grid.ofRows
private theorem box19941_31_gram141_right_eq : splitChild? row19941Orientation.signs box19941_31_gram141_run0 0 0 1 11 (69642018960806) true = box19941_31_gram141_right := by decide +kernel

private def box19941_31_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram141_left.bind (run row19941Orientation.signs 32 0x61b460b46152653264b1b671637060b461526532b671637060b461526532b671637060b461526532b671637060b461526532b67184b06370612060b495a46052653250b140b1b6717031637075ba74ba71baa5b4a1b4b073b652605254b150b1b251b051b731))).map Grid.toRows)
private def box19941_31_gram142_run0 : Option (Grid 12) := box19941_31_gram142_run0Rows.map Grid.ofRows
private theorem box19941_31_gram142_run0_eq : (box19941_31_gram141_left.bind (run row19941Orientation.signs 32 0x61b460b46152653264b1b671637060b461526532b671637060b461526532b671637060b461526532b671637060b461526532b67184b06370612060b495a46052653250b140b1b6717031637075ba74ba71baa5b4a1b4b073b652605254b150b1b251b051b731)) = box19941_31_gram142_run0 := by decide +kernel

private def box19941_31_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram142_run0.bind (run row19941Orientation.signs 19 0x61b460b46152653264b1b671637060b461526532b671637060b461526532b671637060b46152))).map Grid.toRows)
private def box19941_31_gram142_run32 : Option (Grid 12) := box19941_31_gram142_run32Rows.map Grid.ofRows
private theorem box19941_31_gram142_run32_eq : (box19941_31_gram142_run0.bind (run row19941Orientation.signs 19 0x61b460b46152653264b1b671637060b461526532b671637060b461526532b671637060b46152)) = box19941_31_gram142_run32 := by decide +kernel

private theorem box19941_31_gram142_run : box19941_31_gram141_left.bind (run row19941Orientation.signs 51 0x61b460b46152653264b1b671637060b461526532b671637060b461526532b671637060b461526532b671637060b461526532b67184b06370612060b495a46052653250b140b1b6717031637075ba74ba71baa5b4a1b4b073b652605254b150b1b251b051b731) = box19941_31_gram142_run32 :=
  run_from_eq row19941Orientation.signs 32 19 0x61b460b46152653264b1b671637060b461526532b671637060b461526532b671637060b461526532b671637060b461526532b67184b06370612060b495a46052653250b140b1b6717031637075ba74ba71baa5b4a1b4b073b652605254b150b1b251b051b731 box19941_31_gram142_run0_eq (box19941_31_gram142_run32_eq)

private def box19941_31_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram142_run32 0 0 3 11 (-125664754436261) false).map Grid.toRows)
private def box19941_31_gram142_left : Option (Grid 12) := box19941_31_gram142_leftRows.map Grid.ofRows
private theorem box19941_31_gram142_left_eq : splitChild? row19941Orientation.signs box19941_31_gram142_run32 0 0 3 11 (-125664754436261) false = box19941_31_gram142_left := by decide +kernel

private def box19941_31_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram142_run32 0 0 3 11 (-125664754436261) true).map Grid.toRows)
private def box19941_31_gram142_right : Option (Grid 12) := box19941_31_gram142_rightRows.map Grid.ofRows
private theorem box19941_31_gram142_right_eq : splitChild? row19941Orientation.signs box19941_31_gram142_run32 0 0 3 11 (-125664754436261) true = box19941_31_gram142_right := by decide +kernel

private def box19941_31_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram142_left.bind (run row19941Orientation.signs 32 0x86a18691a871a671874184b091b08490b98061209087907621b561759765b26560b495749174a8b387b38173b07380736052653275b164b150b140b1b671b7417541703163b061b063702130321074ba71baa3b7b6a721b59765b26560b49184957487b381b3b073653297b1a6b175b174b153b1b7a1b671b7316370))).map Grid.toRows)
private def box19941_31_gram143_run0 : Option (Grid 12) := box19941_31_gram143_run0Rows.map Grid.ofRows
private theorem box19941_31_gram143_run0_eq : (box19941_31_gram142_left.bind (run row19941Orientation.signs 32 0x86a18691a871a671874184b091b08490b98061209087907621b561759765b26560b495749174a8b387b38173b07380736052653275b164b150b140b1b671b7417541703163b061b063702130321074ba71baa3b7b6a721b59765b26560b49184957487b381b3b073653297b1a6b175b174b153b1b7a1b671b7316370)) = box19941_31_gram143_run0 := by decide +kernel

private def box19941_31_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram143_run0.bind (run row19941Orientation.signs 30 0x86a18691a871a671874184b091b08490b98061209087907621b561759765b26560b495749174a8b387b38173b07380736052653275b164b150b140b1))).map Grid.toRows)
private def box19941_31_gram143_run32 : Option (Grid 12) := box19941_31_gram143_run32Rows.map Grid.ofRows
private theorem box19941_31_gram143_run32_eq : (box19941_31_gram143_run0.bind (run row19941Orientation.signs 30 0x86a18691a871a671874184b091b08490b98061209087907621b561759765b26560b495749174a8b387b38173b07380736052653275b164b150b140b1)) = box19941_31_gram143_run32 := by decide +kernel

private theorem box19941_31_gram143_run : box19941_31_gram142_left.bind (run row19941Orientation.signs 62 0x86a18691a871a671874184b091b08490b98061209087907621b561759765b26560b495749174a8b387b38173b07380736052653275b164b150b140b1b671b7417541703163b061b063702130321074ba71baa3b7b6a721b59765b26560b49184957487b381b3b073653297b1a6b175b174b153b1b7a1b671b7316370) = box19941_31_gram143_run32 :=
  run_from_eq row19941Orientation.signs 32 30 0x86a18691a871a671874184b091b08490b98061209087907621b561759765b26560b495749174a8b387b38173b07380736052653275b164b150b140b1b671b7417541703163b061b063702130321074ba71baa3b7b6a721b59765b26560b49184957487b381b3b073653297b1a6b175b174b153b1b7a1b671b7316370 box19941_31_gram143_run0_eq (box19941_31_gram143_run32_eq)

def box19941_31_gram143 : Tree 12 := .close 62 0x86a18691a871a671874184b091b08490b98061209087907621b561759765b26560b495749174a8b387b38173b07380736052653275b164b150b140b1b671b7417541703163b061b063702130321074ba71baa3b7b6a721b59765b26560b49184957487b381b3b073653297b1a6b175b174b153b1b7a1b671b7316370
private theorem box19941_31_gram143_checked : box19941_31_gram143.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram142_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram143_run (by decide +kernel)

private def box19941_31_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram142_right.bind (run row19941Orientation.signs 13 0xb460b640b630b6a7637560b46052a6b175b150b140b1b731b031))).map Grid.toRows)
private def box19941_31_gram144_run0 : Option (Grid 12) := box19941_31_gram144_run0Rows.map Grid.ofRows
private theorem box19941_31_gram144_run0_eq : (box19941_31_gram142_right.bind (run row19941Orientation.signs 13 0xb460b640b630b6a7637560b46052a6b175b150b140b1b731b031)) = box19941_31_gram144_run0 := by decide +kernel

private theorem box19941_31_gram144_run : box19941_31_gram142_right.bind (run row19941Orientation.signs 13 0xb460b640b630b6a7637560b46052a6b175b150b140b1b731b031) = box19941_31_gram144_run0 :=
  box19941_31_gram144_run0_eq

def box19941_31_gram144 : Tree 12 := .close 13 0xb460b640b630b6a7637560b46052a6b175b150b140b1b731b031
private theorem box19941_31_gram144_checked : box19941_31_gram144.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram142_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram144_run (by decide +kernel)

def box19941_31_gram142 : Tree 12 := .split 51 0x61b460b46152653264b1b671637060b461526532b671637060b461526532b671637060b461526532b671637060b461526532b67184b06370612060b495a46052653250b140b1b6717031637075ba74ba71baa5b4a1b4b073b652605254b150b1b251b051b731 3 11 (-125664754436261) box19941_31_gram143 box19941_31_gram144
private theorem box19941_31_gram142_checked : box19941_31_gram142.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram141_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram142_run box19941_31_gram142_left_eq box19941_31_gram142_right_eq box19941_31_gram143_checked box19941_31_gram144_checked

private def box19941_31_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram141_right.bind (run row19941Orientation.signs 32 0x21b5b26560b4b6716152653264b1637060b4b67161526532637084b060b4b97480736052653250b140b1703164b074ba71ba63b8a1b487b3b073b65254b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_31_gram145_run0 : Option (Grid 12) := box19941_31_gram145_run0Rows.map Grid.ofRows
private theorem box19941_31_gram145_run0_eq : (box19941_31_gram141_right.bind (run row19941Orientation.signs 32 0x21b5b26560b4b6716152653264b1637060b4b67161526532637084b060b4b97480736052653250b140b1703164b074ba71ba63b8a1b487b3b073b65254b140b1b671b251b731b031)) = box19941_31_gram145_run0 := by decide +kernel

private def box19941_31_gram145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram145_run0.bind (run row19941Orientation.signs 4 0x21b5b26560b4b671))).map Grid.toRows)
private def box19941_31_gram145_run32 : Option (Grid 12) := box19941_31_gram145_run32Rows.map Grid.ofRows
private theorem box19941_31_gram145_run32_eq : (box19941_31_gram145_run0.bind (run row19941Orientation.signs 4 0x21b5b26560b4b671)) = box19941_31_gram145_run32 := by decide +kernel

private theorem box19941_31_gram145_run : box19941_31_gram141_right.bind (run row19941Orientation.signs 36 0x21b5b26560b4b6716152653264b1637060b4b67161526532637084b060b4b97480736052653250b140b1703164b074ba71ba63b8a1b487b3b073b65254b140b1b671b251b731b031) = box19941_31_gram145_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0x21b5b26560b4b6716152653264b1637060b4b67161526532637084b060b4b97480736052653250b140b1703164b074ba71ba63b8a1b487b3b073b65254b140b1b671b251b731b031 box19941_31_gram145_run0_eq (box19941_31_gram145_run32_eq)

private def box19941_31_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram145_run32 0 0 3 11 (-125664754436261) false).map Grid.toRows)
private def box19941_31_gram145_left : Option (Grid 12) := box19941_31_gram145_leftRows.map Grid.ofRows
private theorem box19941_31_gram145_left_eq : splitChild? row19941Orientation.signs box19941_31_gram145_run32 0 0 3 11 (-125664754436261) false = box19941_31_gram145_left := by decide +kernel

private def box19941_31_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram145_run32 0 0 3 11 (-125664754436261) true).map Grid.toRows)
private def box19941_31_gram145_right : Option (Grid 12) := box19941_31_gram145_rightRows.map Grid.ofRows
private theorem box19941_31_gram145_right_eq : splitChild? row19941Orientation.signs box19941_31_gram145_run32 0 0 3 11 (-125664754436261) true = box19941_31_gram145_right := by decide +kernel

private def box19941_31_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram145_left.bind (run row19941Orientation.signs 32 0x80948073906260b49274605274b164b192b142b150b140b1b6a1978184b0b63021307210321074ba42b521b5b26561b49184b97487b381b380b3b073a6b140b1b7a1b671b731b031))).map Grid.toRows)
private def box19941_31_gram146_run0 : Option (Grid 12) := box19941_31_gram146_run0Rows.map Grid.ofRows
private theorem box19941_31_gram146_run0_eq : (box19941_31_gram145_left.bind (run row19941Orientation.signs 32 0x80948073906260b49274605274b164b192b142b150b140b1b6a1978184b0b63021307210321074ba42b521b5b26561b49184b97487b381b380b3b073a6b140b1b7a1b671b731b031)) = box19941_31_gram146_run0 := by decide +kernel

private def box19941_31_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram146_run0.bind (run row19941Orientation.signs 4 0x80948073906260b4))).map Grid.toRows)
private def box19941_31_gram146_run32 : Option (Grid 12) := box19941_31_gram146_run32Rows.map Grid.ofRows
private theorem box19941_31_gram146_run32_eq : (box19941_31_gram146_run0.bind (run row19941Orientation.signs 4 0x80948073906260b4)) = box19941_31_gram146_run32 := by decide +kernel

private theorem box19941_31_gram146_run : box19941_31_gram145_left.bind (run row19941Orientation.signs 36 0x80948073906260b49274605274b164b192b142b150b140b1b6a1978184b0b63021307210321074ba42b521b5b26561b49184b97487b381b380b3b073a6b140b1b7a1b671b731b031) = box19941_31_gram146_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0x80948073906260b49274605274b164b192b142b150b140b1b6a1978184b0b63021307210321074ba42b521b5b26561b49184b97487b381b380b3b073a6b140b1b7a1b671b731b031 box19941_31_gram146_run0_eq (box19941_31_gram146_run32_eq)

def box19941_31_gram146 : Tree 12 := .close 36 0x80948073906260b49274605274b164b192b142b150b140b1b6a1978184b0b63021307210321074ba42b521b5b26561b49184b97487b381b380b3b073a6b140b1b7a1b671b731b031
private theorem box19941_31_gram146_checked : box19941_31_gram146.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram145_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram146_run (by decide +kernel)

private def box19941_31_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram145_right.bind (run row19941Orientation.signs 32 0xb094b08480b3b0939062b0519231903193b08490b980b940913093b891b4609490849062506292b1b2518490b980b9402130321021b5b26560b491a491849084a964b6549062653264b192b1b6a184b063b0b980b94090626152653292b140b1b6a1b251b05163b0b9802130321061b45362906250626152653292b1b6a1b251904163b0b98021303210907621b5b26561b460b4918461526532b6a19781904184b063b0b6302130321021b5b26561b460b491848173807361526052653264b150b140b1b6a1b67184b0637061b460b487b381b3b07361526532a6b1637021303210))).map Grid.toRows)
private def box19941_31_gram147_run0 : Option (Grid 12) := box19941_31_gram147_run0Rows.map Grid.ofRows
private theorem box19941_31_gram147_run0_eq : (box19941_31_gram145_right.bind (run row19941Orientation.signs 32 0xb094b08480b3b0939062b0519231903193b08490b980b940913093b891b4609490849062506292b1b2518490b980b9402130321021b5b26560b491a491849084a964b6549062653264b192b1b6a184b063b0b980b94090626152653292b140b1b6a1b251b05163b0b9802130321061b45362906250626152653292b1b6a1b251904163b0b98021303210907621b5b26561b460b4918461526532b6a19781904184b063b0b6302130321021b5b26561b460b491848173807361526052653264b150b140b1b6a1b67184b0637061b460b487b381b3b07361526532a6b1637021303210)) = box19941_31_gram147_run0 := by decide +kernel

private def box19941_31_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram147_run0.bind (run row19941Orientation.signs 32 0xb094b08480b3b0939062b0519231903193b08490b980b940913093b891b4609490849062506292b1b2518490b980b9402130321021b5b26560b491a491849084a964b6549062653264b192b1b6a184b063b0b980b94090626152653292b140b1b6a1b251b05163b0b9802130321061b45362906250626152653292b1b6a1b251904163b0b98021303210907621b5b26561b460b4918461526532b6a19781904184b0))).map Grid.toRows)
private def box19941_31_gram147_run32 : Option (Grid 12) := box19941_31_gram147_run32Rows.map Grid.ofRows
private theorem box19941_31_gram147_run32_eq : (box19941_31_gram147_run0.bind (run row19941Orientation.signs 32 0xb094b08480b3b0939062b0519231903193b08490b980b940913093b891b4609490849062506292b1b2518490b980b9402130321021b5b26560b491a491849084a964b6549062653264b192b1b6a184b063b0b980b94090626152653292b140b1b6a1b251b05163b0b9802130321061b45362906250626152653292b1b6a1b251904163b0b98021303210907621b5b26561b460b4918461526532b6a19781904184b0)) = box19941_31_gram147_run32 := by decide +kernel

private def box19941_31_gram147_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram147_run32.bind (run row19941Orientation.signs 32 0xb094b08480b3b0939062b0519231903193b08490b980b940913093b891b4609490849062506292b1b2518490b980b9402130321021b5b26560b491a491849084a964b6549062653264b192b1b6a184b063b0b980b94090626152653292b140b1b6a1))).map Grid.toRows)
private def box19941_31_gram147_run64 : Option (Grid 12) := box19941_31_gram147_run64Rows.map Grid.ofRows
private theorem box19941_31_gram147_run64_eq : (box19941_31_gram147_run32.bind (run row19941Orientation.signs 32 0xb094b08480b3b0939062b0519231903193b08490b980b940913093b891b4609490849062506292b1b2518490b980b9402130321021b5b26560b491a491849084a964b6549062653264b192b1b6a184b063b0b980b94090626152653292b140b1b6a1)) = box19941_31_gram147_run64 := by decide +kernel

private def box19941_31_gram147_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram147_run64.bind (run row19941Orientation.signs 17 0xb094b08480b3b0939062b0519231903193b08490b980b940913093b891b460949084))).map Grid.toRows)
private def box19941_31_gram147_run96 : Option (Grid 12) := box19941_31_gram147_run96Rows.map Grid.ofRows
private theorem box19941_31_gram147_run96_eq : (box19941_31_gram147_run64.bind (run row19941Orientation.signs 17 0xb094b08480b3b0939062b0519231903193b08490b980b940913093b891b460949084)) = box19941_31_gram147_run96 := by decide +kernel

private theorem box19941_31_gram147_run : box19941_31_gram145_right.bind (run row19941Orientation.signs 113 0xb094b08480b3b0939062b0519231903193b08490b980b940913093b891b4609490849062506292b1b2518490b980b9402130321021b5b26560b491a491849084a964b6549062653264b192b1b6a184b063b0b980b94090626152653292b140b1b6a1b251b05163b0b9802130321061b45362906250626152653292b1b6a1b251904163b0b98021303210907621b5b26561b460b4918461526532b6a19781904184b063b0b6302130321021b5b26561b460b491848173807361526052653264b150b140b1b6a1b67184b0637061b460b487b381b3b07361526532a6b1637021303210) = box19941_31_gram147_run96 :=
  run_from_eq row19941Orientation.signs 32 81 0xb094b08480b3b0939062b0519231903193b08490b980b940913093b891b4609490849062506292b1b2518490b980b9402130321021b5b26560b491a491849084a964b6549062653264b192b1b6a184b063b0b980b94090626152653292b140b1b6a1b251b05163b0b9802130321061b45362906250626152653292b1b6a1b251904163b0b98021303210907621b5b26561b460b4918461526532b6a19781904184b063b0b6302130321021b5b26561b460b491848173807361526052653264b150b140b1b6a1b67184b0637061b460b487b381b3b07361526532a6b1637021303210 box19941_31_gram147_run0_eq (run_from_eq row19941Orientation.signs 32 49 0xb094b08480b3b0939062b0519231903193b08490b980b940913093b891b4609490849062506292b1b2518490b980b9402130321021b5b26560b491a491849084a964b6549062653264b192b1b6a184b063b0b980b94090626152653292b140b1b6a1b251b05163b0b9802130321061b45362906250626152653292b1b6a1b251904163b0b98021303210907621b5b26561b460b4918461526532b6a19781904184b0 box19941_31_gram147_run32_eq (run_from_eq row19941Orientation.signs 32 17 0xb094b08480b3b0939062b0519231903193b08490b980b940913093b891b4609490849062506292b1b2518490b980b9402130321021b5b26560b491a491849084a964b6549062653264b192b1b6a184b063b0b980b94090626152653292b140b1b6a1 box19941_31_gram147_run64_eq (box19941_31_gram147_run96_eq)))

def box19941_31_gram147 : Tree 12 := .close 113 0xb094b08480b3b0939062b0519231903193b08490b980b940913093b891b4609490849062506292b1b2518490b980b9402130321021b5b26560b491a491849084a964b6549062653264b192b1b6a184b063b0b980b94090626152653292b140b1b6a1b251b05163b0b9802130321061b45362906250626152653292b1b6a1b251904163b0b98021303210907621b5b26561b460b4918461526532b6a19781904184b063b0b6302130321021b5b26561b460b491848173807361526052653264b150b140b1b6a1b67184b0637061b460b487b381b3b07361526532a6b1637021303210
private theorem box19941_31_gram147_checked : box19941_31_gram147.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram145_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram147_run (by decide +kernel)

def box19941_31_gram145 : Tree 12 := .split 36 0x21b5b26560b4b6716152653264b1637060b4b67161526532637084b060b4b97480736052653250b140b1703164b074ba71ba63b8a1b487b3b073b65254b140b1b671b251b731b031 3 11 (-125664754436261) box19941_31_gram146 box19941_31_gram147
private theorem box19941_31_gram145_checked : box19941_31_gram145.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram141_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram145_run box19941_31_gram145_left_eq box19941_31_gram145_right_eq box19941_31_gram146_checked box19941_31_gram147_checked

def box19941_31_gram141 : Tree 12 := .split 3 0x703171baa1b4 1 11 (69642018960806) box19941_31_gram142 box19941_31_gram145
private theorem box19941_31_gram141_checked : box19941_31_gram141.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram131_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram141_run box19941_31_gram141_left_eq box19941_31_gram141_right_eq box19941_31_gram142_checked box19941_31_gram145_checked

def box19941_31_gram131 : Tree 12 := .split 12 0x65716120605250b165716120b073605250b1708187b3b073 4 11 (64039745413261) box19941_31_gram132 box19941_31_gram141
private theorem box19941_31_gram131_checked : box19941_31_gram131.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram129_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram131_run box19941_31_gram131_left_eq box19941_31_gram131_right_eq box19941_31_gram132_checked box19941_31_gram141_checked

def box19941_31_gram129 : Tree 12 := .split 5 0x708187b381b3b731b031 3 11 (-131267027983806) box19941_31_gram130 box19941_31_gram131
theorem box19941_31_gram129_checked : box19941_31_gram129.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram111_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram129_run box19941_31_gram129_left_eq box19941_31_gram129_right_eq box19941_31_gram130_checked box19941_31_gram131_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
