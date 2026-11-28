module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box31.Bounds

/-! # Gram checks for row 23860 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_31_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram314_right.bind (run row23860Orientation.signs 5 0x65b24251b253b281b351))).map Grid.toRows)
private def box23860_31_gram370_run0 : Option (Grid 12) := box23860_31_gram370_run0Rows.map Grid.ofRows
private theorem box23860_31_gram370_run0_eq : (box23860_31_gram314_right.bind (run row23860Orientation.signs 5 0x65b24251b253b281b351)) = box23860_31_gram370_run0 := by decide +kernel

private theorem box23860_31_gram370_run : box23860_31_gram314_right.bind (run row23860Orientation.signs 5 0x65b24251b253b281b351) = box23860_31_gram370_run0 :=
  box23860_31_gram370_run0_eq

private def box23860_31_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram370_run0 0 0 0 5 (168875876061014) false).map Grid.toRows)
private def box23860_31_gram370_left : Option (Grid 12) := box23860_31_gram370_leftRows.map Grid.ofRows
private theorem box23860_31_gram370_left_eq : splitChild? row23860Orientation.signs box23860_31_gram370_run0 0 0 0 5 (168875876061014) false = box23860_31_gram370_left := by decide +kernel

private def box23860_31_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram370_run0 0 0 0 5 (168875876061014) true).map Grid.toRows)
private def box23860_31_gram370_right : Option (Grid 12) := box23860_31_gram370_rightRows.map Grid.ofRows
private theorem box23860_31_gram370_right_eq : splitChild? row23860Orientation.signs box23860_31_gram370_run0 0 0 0 5 (168875876061014) true = box23860_31_gram370_right := by decide +kernel

private def box23860_31_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram370_left.bind (run row23860Orientation.signs 7 0x521021b6b2536152b35121505310))).map Grid.toRows)
private def box23860_31_gram371_run0 : Option (Grid 12) := box23860_31_gram371_run0Rows.map Grid.ofRows
private theorem box23860_31_gram371_run0_eq : (box23860_31_gram370_left.bind (run row23860Orientation.signs 7 0x521021b6b2536152b35121505310)) = box23860_31_gram371_run0 := by decide +kernel

private theorem box23860_31_gram371_run : box23860_31_gram370_left.bind (run row23860Orientation.signs 7 0x521021b6b2536152b35121505310) = box23860_31_gram371_run0 :=
  box23860_31_gram371_run0_eq

def box23860_31_gram371 : Tree 12 := .close 7 0x521021b6b2536152b35121505310
private theorem box23860_31_gram371_checked : box23860_31_gram371.checkToFrom row23860Orientation.signs (fun _ => false) box23860_31_gram370_left = true :=
  Tree.checkToFrom_close_eq box23860_31_gram371_run (by decide +kernel)

private def box23860_31_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram370_right.bind (run row23860Orientation.signs 9 0x2130321061b5b253215332102153b3515310))).map Grid.toRows)
private def box23860_31_gram372_run0 : Option (Grid 12) := box23860_31_gram372_run0Rows.map Grid.ofRows
private theorem box23860_31_gram372_run0_eq : (box23860_31_gram370_right.bind (run row23860Orientation.signs 9 0x2130321061b5b253215332102153b3515310)) = box23860_31_gram372_run0 := by decide +kernel

private theorem box23860_31_gram372_run : box23860_31_gram370_right.bind (run row23860Orientation.signs 9 0x2130321061b5b253215332102153b3515310) = box23860_31_gram372_run0 :=
  box23860_31_gram372_run0_eq

private def box23860_31_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram372_run0 0 0 1 11 (178373719601882) false).map Grid.toRows)
private def box23860_31_gram372_left : Option (Grid 12) := box23860_31_gram372_leftRows.map Grid.ofRows
private theorem box23860_31_gram372_left_eq : splitChild? row23860Orientation.signs box23860_31_gram372_run0 0 0 1 11 (178373719601882) false = box23860_31_gram372_left := by decide +kernel

private def box23860_31_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram372_run0 0 0 1 11 (178373719601882) true).map Grid.toRows)
private def box23860_31_gram372_right : Option (Grid 12) := box23860_31_gram372_rightRows.map Grid.ofRows
private theorem box23860_31_gram372_right_eq : splitChild? row23860Orientation.signs box23860_31_gram372_run0 0 0 1 11 (178373719601882) true = box23860_31_gram372_right := by decide +kernel

private def box23860_31_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram372_left.bind (run row23860Orientation.signs 32 0xb62121b0b1206120b21061b881b621b661b5b25365b2b0628671b261b061b321532121b07160321076b861b881b621b661b5b25365b2b062604286b1b7818671b261b06153414231b321432142607160321076b861b881b6718661b521b5b253215365b27062604286b1b78176818671b261534142314031b3214321426071603210718661b521b581b3b253215365b27062605276818671b2614031b32171203210718661b521b581b3b253215365b2706286b17681b261b35143515341321021b661b5b253215365b286b154b143b171203210))).map Grid.toRows)
private def box23860_31_gram373_run0 : Option (Grid 12) := box23860_31_gram373_run0Rows.map Grid.ofRows
private theorem box23860_31_gram373_run0_eq : (box23860_31_gram372_left.bind (run row23860Orientation.signs 32 0xb62121b0b1206120b21061b881b621b661b5b25365b2b0628671b261b061b321532121b07160321076b861b881b621b661b5b25365b2b062604286b1b7818671b261b06153414231b321432142607160321076b861b881b6718661b521b5b253215365b27062604286b1b78176818671b261534142314031b3214321426071603210718661b521b581b3b253215365b27062605276818671b2614031b32171203210718661b521b581b3b253215365b2706286b17681b261b35143515341321021b661b5b253215365b286b154b143b171203210)) = box23860_31_gram373_run0 := by decide +kernel

private def box23860_31_gram373_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram373_run0.bind (run row23860Orientation.signs 32 0xb62121b0b1206120b21061b881b621b661b5b25365b2b0628671b261b061b321532121b07160321076b861b881b621b661b5b25365b2b062604286b1b7818671b261b06153414231b321432142607160321076b861b881b6718661b521b5b253215365b27062604286b1b78176818671b261534142314031b3214321426071603210718661b521b581b3b253215365b270626052))).map Grid.toRows)
private def box23860_31_gram373_run32 : Option (Grid 12) := box23860_31_gram373_run32Rows.map Grid.ofRows
private theorem box23860_31_gram373_run32_eq : (box23860_31_gram373_run0.bind (run row23860Orientation.signs 32 0xb62121b0b1206120b21061b881b621b661b5b25365b2b0628671b261b061b321532121b07160321076b861b881b621b661b5b25365b2b062604286b1b7818671b261b06153414231b321432142607160321076b861b881b6718661b521b5b253215365b27062604286b1b78176818671b261534142314031b3214321426071603210718661b521b581b3b253215365b270626052)) = box23860_31_gram373_run32 := by decide +kernel

private def box23860_31_gram373_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram373_run32.bind (run row23860Orientation.signs 32 0xb62121b0b1206120b21061b881b621b661b5b25365b2b0628671b261b061b321532121b07160321076b861b881b621b661b5b25365b2b062604286b1b7818671b261b06153414231b321432142607160321076b8))).map Grid.toRows)
private def box23860_31_gram373_run64 : Option (Grid 12) := box23860_31_gram373_run64Rows.map Grid.ofRows
private theorem box23860_31_gram373_run64_eq : (box23860_31_gram373_run32.bind (run row23860Orientation.signs 32 0xb62121b0b1206120b21061b881b621b661b5b25365b2b0628671b261b061b321532121b07160321076b861b881b621b661b5b25365b2b062604286b1b7818671b261b06153414231b321432142607160321076b8)) = box23860_31_gram373_run64 := by decide +kernel

private def box23860_31_gram373_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram373_run64.bind (run row23860Orientation.signs 10 0xb62121b0b1206120b21061b881b621b661b5b253))).map Grid.toRows)
private def box23860_31_gram373_run96 : Option (Grid 12) := box23860_31_gram373_run96Rows.map Grid.ofRows
private theorem box23860_31_gram373_run96_eq : (box23860_31_gram373_run64.bind (run row23860Orientation.signs 10 0xb62121b0b1206120b21061b881b621b661b5b253)) = box23860_31_gram373_run96 := by decide +kernel

private theorem box23860_31_gram373_run : box23860_31_gram372_left.bind (run row23860Orientation.signs 106 0xb62121b0b1206120b21061b881b621b661b5b25365b2b0628671b261b061b321532121b07160321076b861b881b621b661b5b25365b2b062604286b1b7818671b261b06153414231b321432142607160321076b861b881b6718661b521b5b253215365b27062604286b1b78176818671b261534142314031b3214321426071603210718661b521b581b3b253215365b27062605276818671b2614031b32171203210718661b521b581b3b253215365b2706286b17681b261b35143515341321021b661b5b253215365b286b154b143b171203210) = box23860_31_gram373_run96 :=
  run_from_eq row23860Orientation.signs 32 74 0xb62121b0b1206120b21061b881b621b661b5b25365b2b0628671b261b061b321532121b07160321076b861b881b621b661b5b25365b2b062604286b1b7818671b261b06153414231b321432142607160321076b861b881b6718661b521b5b253215365b27062604286b1b78176818671b261534142314031b3214321426071603210718661b521b581b3b253215365b27062605276818671b2614031b32171203210718661b521b581b3b253215365b2706286b17681b261b35143515341321021b661b5b253215365b286b154b143b171203210 box23860_31_gram373_run0_eq (run_from_eq row23860Orientation.signs 32 42 0xb62121b0b1206120b21061b881b621b661b5b25365b2b0628671b261b061b321532121b07160321076b861b881b621b661b5b25365b2b062604286b1b7818671b261b06153414231b321432142607160321076b861b881b6718661b521b5b253215365b27062604286b1b78176818671b261534142314031b3214321426071603210718661b521b581b3b253215365b270626052 box23860_31_gram373_run32_eq (run_from_eq row23860Orientation.signs 32 10 0xb62121b0b1206120b21061b881b621b661b5b25365b2b0628671b261b061b321532121b07160321076b861b881b621b661b5b25365b2b062604286b1b7818671b261b06153414231b321432142607160321076b8 box23860_31_gram373_run64_eq (box23860_31_gram373_run96_eq)))

def box23860_31_gram373 : Tree 12 := .close 106 0xb62121b0b1206120b21061b881b621b661b5b25365b2b0628671b261b061b321532121b07160321076b861b881b621b661b5b25365b2b062604286b1b7818671b261b06153414231b321432142607160321076b861b881b6718661b521b5b253215365b27062604286b1b78176818671b261534142314031b3214321426071603210718661b521b581b3b253215365b27062605276818671b2614031b32171203210718661b521b581b3b253215365b2706286b17681b261b35143515341321021b661b5b253215365b286b154b143b171203210
private theorem box23860_31_gram373_checked : box23860_31_gram373.checkToFrom row23860Orientation.signs (fun _ => false) box23860_31_gram372_left = true :=
  Tree.checkToFrom_close_eq box23860_31_gram373_run (by decide +kernel)

private def box23860_31_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram372_right.bind (run row23860Orientation.signs 1 0xb031))).map Grid.toRows)
private def box23860_31_gram374_run0 : Option (Grid 12) := box23860_31_gram374_run0Rows.map Grid.ofRows
private theorem box23860_31_gram374_run0_eq : (box23860_31_gram372_right.bind (run row23860Orientation.signs 1 0xb031)) = box23860_31_gram374_run0 := by decide +kernel

private theorem box23860_31_gram374_run : box23860_31_gram372_right.bind (run row23860Orientation.signs 1 0xb031) = box23860_31_gram374_run0 :=
  box23860_31_gram374_run0_eq

def box23860_31_gram374 : Tree 12 := .close 1 0xb031
private theorem box23860_31_gram374_checked : box23860_31_gram374.checkToFrom row23860Orientation.signs (fun _ => false) box23860_31_gram372_right = true :=
  Tree.checkToFrom_close_eq box23860_31_gram374_run (by decide +kernel)

def box23860_31_gram372 : Tree 12 := .split 9 0x2130321061b5b253215332102153b3515310 1 11 (178373719601882) box23860_31_gram373 box23860_31_gram374
private theorem box23860_31_gram372_checked : box23860_31_gram372.checkToFrom row23860Orientation.signs (fun _ => false) box23860_31_gram370_right = true :=
  Tree.checkToFrom_split_eq box23860_31_gram372_run box23860_31_gram372_left_eq box23860_31_gram372_right_eq box23860_31_gram373_checked box23860_31_gram374_checked

def box23860_31_gram370 : Tree 12 := .split 5 0x65b24251b253b281b351 0 5 (168875876061014) box23860_31_gram371 box23860_31_gram372
theorem box23860_31_gram370_checked : box23860_31_gram370.checkToFrom row23860Orientation.signs (fun _ => false) box23860_31_gram314_right = true :=
  Tree.checkToFrom_split_eq box23860_31_gram370_run box23860_31_gram370_left_eq box23860_31_gram370_right_eq box23860_31_gram371_checked box23860_31_gram372_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
