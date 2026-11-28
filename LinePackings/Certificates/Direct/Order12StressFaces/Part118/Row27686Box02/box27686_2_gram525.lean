module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

/-! # Gram checks for row 27686 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_2_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram507_right.bind (run row27686Orientation.signs 4 0x9541a47154717031))).map Grid.toRows)
private def box27686_2_gram525_run0 : Option (Grid 12) := box27686_2_gram525_run0Rows.map Grid.ofRows
private theorem box27686_2_gram525_run0_eq : (box27686_2_gram507_right.bind (run row27686Orientation.signs 4 0x9541a47154717031)) = box27686_2_gram525_run0 := by decide +kernel

private theorem box27686_2_gram525_run : box27686_2_gram507_right.bind (run row27686Orientation.signs 4 0x9541a47154717031) = box27686_2_gram525_run0 :=
  box27686_2_gram525_run0_eq

private def box27686_2_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram525_run0 0 0 1 10 (133219048460435) false).map Grid.toRows)
private def box27686_2_gram525_left : Option (Grid 12) := box27686_2_gram525_leftRows.map Grid.ofRows
private theorem box27686_2_gram525_left_eq : splitChild? row27686Orientation.signs box27686_2_gram525_run0 0 0 1 10 (133219048460435) false = box27686_2_gram525_left := by decide +kernel

private def box27686_2_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram525_run0 0 0 1 10 (133219048460435) true).map Grid.toRows)
private def box27686_2_gram525_right : Option (Grid 12) := box27686_2_gram525_rightRows.map Grid.ofRows
private theorem box27686_2_gram525_right_eq : splitChild? row27686Orientation.signs box27686_2_gram525_run0 0 0 1 10 (133219048460435) true = box27686_2_gram525_right := by decide +kernel

private def box27686_2_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram525_left.bind (run row27686Orientation.signs 3 0x75a1a471a941))).map Grid.toRows)
private def box27686_2_gram526_run0 : Option (Grid 12) := box27686_2_gram526_run0Rows.map Grid.ofRows
private theorem box27686_2_gram526_run0_eq : (box27686_2_gram525_left.bind (run row27686Orientation.signs 3 0x75a1a471a941)) = box27686_2_gram526_run0 := by decide +kernel

private theorem box27686_2_gram526_run : box27686_2_gram525_left.bind (run row27686Orientation.signs 3 0x75a1a471a941) = box27686_2_gram526_run0 :=
  box27686_2_gram526_run0_eq

private def box27686_2_gram526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram526_run0 0 0 3 7 (22388331805466) false).map Grid.toRows)
private def box27686_2_gram526_left : Option (Grid 12) := box27686_2_gram526_leftRows.map Grid.ofRows
private theorem box27686_2_gram526_left_eq : splitChild? row27686Orientation.signs box27686_2_gram526_run0 0 0 3 7 (22388331805466) false = box27686_2_gram526_left := by decide +kernel

private def box27686_2_gram526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram526_run0 0 0 3 7 (22388331805466) true).map Grid.toRows)
private def box27686_2_gram526_right : Option (Grid 12) := box27686_2_gram526_rightRows.map Grid.ofRows
private theorem box27686_2_gram526_right_eq : splitChild? row27686Orientation.signs box27686_2_gram526_run0 0 0 3 7 (22388331805466) true = box27686_2_gram526_right := by decide +kernel

private def box27686_2_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram526_left.bind (run row27686Orientation.signs 6 0x2130321087a32173a3713270))).map Grid.toRows)
private def box27686_2_gram527_run0 : Option (Grid 12) := box27686_2_gram527_run0Rows.map Grid.ofRows
private theorem box27686_2_gram527_run0_eq : (box27686_2_gram526_left.bind (run row27686Orientation.signs 6 0x2130321087a32173a3713270)) = box27686_2_gram527_run0 := by decide +kernel

private theorem box27686_2_gram527_run : box27686_2_gram526_left.bind (run row27686Orientation.signs 6 0x2130321087a32173a3713270) = box27686_2_gram527_run0 :=
  box27686_2_gram527_run0_eq

private def box27686_2_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram527_run0 0 0 1 7 (-73949891345038) false).map Grid.toRows)
private def box27686_2_gram527_left : Option (Grid 12) := box27686_2_gram527_leftRows.map Grid.ofRows
private theorem box27686_2_gram527_left_eq : splitChild? row27686Orientation.signs box27686_2_gram527_run0 0 0 1 7 (-73949891345038) false = box27686_2_gram527_left := by decide +kernel

private def box27686_2_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram527_run0 0 0 1 7 (-73949891345038) true).map Grid.toRows)
private def box27686_2_gram527_right : Option (Grid 12) := box27686_2_gram527_rightRows.map Grid.ofRows
private theorem box27686_2_gram527_right_eq : splitChild? row27686Orientation.signs box27686_2_gram527_run0 0 0 1 7 (-73949891345038) true = box27686_2_gram527_right := by decide +kernel

private def box27686_2_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram527_left.bind (run row27686Orientation.signs 24 0x40a8a098a083807380918471a9409140a09491748493a98397834031981087a3a0738073914387a1a471a37143717031))).map Grid.toRows)
private def box27686_2_gram528_run0 : Option (Grid 12) := box27686_2_gram528_run0Rows.map Grid.ofRows
private theorem box27686_2_gram528_run0_eq : (box27686_2_gram527_left.bind (run row27686Orientation.signs 24 0x40a8a098a083807380918471a9409140a09491748493a98397834031981087a3a0738073914387a1a471a37143717031)) = box27686_2_gram528_run0 := by decide +kernel

private theorem box27686_2_gram528_run : box27686_2_gram527_left.bind (run row27686Orientation.signs 24 0x40a8a098a083807380918471a9409140a09491748493a98397834031981087a3a0738073914387a1a471a37143717031) = box27686_2_gram528_run0 :=
  box27686_2_gram528_run0_eq

def box27686_2_gram528 : Tree 12 := .close 24 0x40a8a098a083807380918471a9409140a09491748493a98397834031981087a3a0738073914387a1a471a37143717031
private theorem box27686_2_gram528_checked : box27686_2_gram528.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram527_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram528_run (by decide +kernel)

private def box27686_2_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram527_right.bind (run row27686Orientation.signs 32 0x8621619086b996b861a5827381732173605296a187415031a6218621a94098402130321061a591748493a9839783a273827352738173217380735073a653635298718471973140316320321087a3847352732173a0739143607287a175a1a37153714371703121303210))).map Grid.toRows)
private def box27686_2_gram529_run0 : Option (Grid 12) := box27686_2_gram529_run0Rows.map Grid.ofRows
private theorem box27686_2_gram529_run0_eq : (box27686_2_gram527_right.bind (run row27686Orientation.signs 32 0x8621619086b996b861a5827381732173605296a187415031a6218621a94098402130321061a591748493a9839783a273827352738173217380735073a653635298718471973140316320321087a3847352732173a0739143607287a175a1a37153714371703121303210)) = box27686_2_gram529_run0 := by decide +kernel

private def box27686_2_gram529_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram529_run0.bind (run row27686Orientation.signs 21 0x8621619086b996b861a5827381732173605296a187415031a6218621a94098402130321061a591748493))).map Grid.toRows)
private def box27686_2_gram529_run32 : Option (Grid 12) := box27686_2_gram529_run32Rows.map Grid.ofRows
private theorem box27686_2_gram529_run32_eq : (box27686_2_gram529_run0.bind (run row27686Orientation.signs 21 0x8621619086b996b861a5827381732173605296a187415031a6218621a94098402130321061a591748493)) = box27686_2_gram529_run32 := by decide +kernel

private theorem box27686_2_gram529_run : box27686_2_gram527_right.bind (run row27686Orientation.signs 53 0x8621619086b996b861a5827381732173605296a187415031a6218621a94098402130321061a591748493a9839783a273827352738173217380735073a653635298718471973140316320321087a3847352732173a0739143607287a175a1a37153714371703121303210) = box27686_2_gram529_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x8621619086b996b861a5827381732173605296a187415031a6218621a94098402130321061a591748493a9839783a273827352738173217380735073a653635298718471973140316320321087a3847352732173a0739143607287a175a1a37153714371703121303210 box27686_2_gram529_run0_eq (box27686_2_gram529_run32_eq)

def box27686_2_gram529 : Tree 12 := .close 53 0x8621619086b996b861a5827381732173605296a187415031a6218621a94098402130321061a591748493a9839783a273827352738173217380735073a653635298718471973140316320321087a3847352732173a0739143607287a175a1a37153714371703121303210
private theorem box27686_2_gram529_checked : box27686_2_gram529.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram527_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram529_run (by decide +kernel)

def box27686_2_gram527 : Tree 12 := .split 6 0x2130321087a32173a3713270 1 7 (-73949891345038) box27686_2_gram528 box27686_2_gram529
private theorem box27686_2_gram527_checked : box27686_2_gram527.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram526_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram527_run box27686_2_gram527_left_eq box27686_2_gram527_right_eq box27686_2_gram528_checked box27686_2_gram529_checked

private def box27686_2_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram526_right.bind (run row27686Orientation.signs 15 0x98408493984098108473807387a1a341403187a384939143a37143717031))).map Grid.toRows)
private def box27686_2_gram530_run0 : Option (Grid 12) := box27686_2_gram530_run0Rows.map Grid.ofRows
private theorem box27686_2_gram530_run0_eq : (box27686_2_gram526_right.bind (run row27686Orientation.signs 15 0x98408493984098108473807387a1a341403187a384939143a37143717031)) = box27686_2_gram530_run0 := by decide +kernel

private theorem box27686_2_gram530_run : box27686_2_gram526_right.bind (run row27686Orientation.signs 15 0x98408493984098108473807387a1a341403187a384939143a37143717031) = box27686_2_gram530_run0 :=
  box27686_2_gram530_run0_eq

private def box27686_2_gram530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram530_run0 0 0 1 7 (-73949891345038) false).map Grid.toRows)
private def box27686_2_gram530_left : Option (Grid 12) := box27686_2_gram530_leftRows.map Grid.ofRows
private theorem box27686_2_gram530_left_eq : splitChild? row27686Orientation.signs box27686_2_gram530_run0 0 0 1 7 (-73949891345038) false = box27686_2_gram530_left := by decide +kernel

private def box27686_2_gram530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram530_run0 0 0 1 7 (-73949891345038) true).map Grid.toRows)
private def box27686_2_gram530_right : Option (Grid 12) := box27686_2_gram530_rightRows.map Grid.ofRows
private theorem box27686_2_gram530_right_eq : splitChild? row27686Orientation.signs box27686_2_gram530_run0 0 0 1 7 (-73949891345038) true = box27686_2_gram530_right := by decide +kernel

private def box27686_2_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram530_left.bind (run row27686Orientation.signs 22 0x80a4a0948493a983a073807380918471a341403198a084a0a490a94087a3a983a0739143a471a37143717031))).map Grid.toRows)
private def box27686_2_gram531_run0 : Option (Grid 12) := box27686_2_gram531_run0Rows.map Grid.ofRows
private theorem box27686_2_gram531_run0_eq : (box27686_2_gram530_left.bind (run row27686Orientation.signs 22 0x80a4a0948493a983a073807380918471a341403198a084a0a490a94087a3a983a0739143a471a37143717031)) = box27686_2_gram531_run0 := by decide +kernel

private theorem box27686_2_gram531_run : box27686_2_gram530_left.bind (run row27686Orientation.signs 22 0x80a4a0948493a983a073807380918471a341403198a084a0a490a94087a3a983a0739143a471a37143717031) = box27686_2_gram531_run0 :=
  box27686_2_gram531_run0_eq

def box27686_2_gram531 : Tree 12 := .close 22 0x80a4a0948493a983a073807380918471a341403198a084a0a490a94087a3a983a0739143a471a37143717031
private theorem box27686_2_gram531_checked : box27686_2_gram531.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram530_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram531_run (by decide +kernel)

private def box27686_2_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram530_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273ba32b7818741a341a4903210b39884a7b794b194917498a387a3a9839783a27381732173a0738741a341a490a9409840321087a38493a98381732173a073987184718741a34197314031327087a384938473914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_2_gram532_run0 : Option (Grid 12) := box27686_2_gram532_run0Rows.map Grid.ofRows
private theorem box27686_2_gram532_run0_eq : (box27686_2_gram530_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273ba32b7818741a341a4903210b39884a7b794b194917498a387a3a9839783a27381732173a0738741a341a490a9409840321087a38493a98381732173a073987184718741a34197314031327087a384938473914375a1a471a371537143717031)) = box27686_2_gram532_run0 := by decide +kernel

private def box27686_2_gram532_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram532_run0.bind (run row27686Orientation.signs 21 0x52b6b2a3b573a2735273ba32b7818741a341a4903210b39884a7b794b194917498a387a3a9839783a273))).map Grid.toRows)
private def box27686_2_gram532_run32 : Option (Grid 12) := box27686_2_gram532_run32Rows.map Grid.ofRows
private theorem box27686_2_gram532_run32_eq : (box27686_2_gram532_run0.bind (run row27686Orientation.signs 21 0x52b6b2a3b573a2735273ba32b7818741a341a4903210b39884a7b794b194917498a387a3a9839783a273)) = box27686_2_gram532_run32 := by decide +kernel

private theorem box27686_2_gram532_run : box27686_2_gram530_right.bind (run row27686Orientation.signs 53 0x52b6b2a3b573a2735273ba32b7818741a341a4903210b39884a7b794b194917498a387a3a9839783a27381732173a0738741a341a490a9409840321087a38493a98381732173a073987184718741a34197314031327087a384938473914375a1a471a371537143717031) = box27686_2_gram532_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x52b6b2a3b573a2735273ba32b7818741a341a4903210b39884a7b794b194917498a387a3a9839783a27381732173a0738741a341a490a9409840321087a38493a98381732173a073987184718741a34197314031327087a384938473914375a1a471a371537143717031 box27686_2_gram532_run0_eq (box27686_2_gram532_run32_eq)

def box27686_2_gram532 : Tree 12 := .close 53 0x52b6b2a3b573a2735273ba32b7818741a341a4903210b39884a7b794b194917498a387a3a9839783a27381732173a0738741a341a490a9409840321087a38493a98381732173a073987184718741a34197314031327087a384938473914375a1a471a371537143717031
private theorem box27686_2_gram532_checked : box27686_2_gram532.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram530_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram532_run (by decide +kernel)

def box27686_2_gram530 : Tree 12 := .split 15 0x98408493984098108473807387a1a341403187a384939143a37143717031 1 7 (-73949891345038) box27686_2_gram531 box27686_2_gram532
private theorem box27686_2_gram530_checked : box27686_2_gram530.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram526_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram530_run box27686_2_gram530_left_eq box27686_2_gram530_right_eq box27686_2_gram531_checked box27686_2_gram532_checked

def box27686_2_gram526 : Tree 12 := .split 3 0x75a1a471a941 3 7 (22388331805466) box27686_2_gram527 box27686_2_gram530
private theorem box27686_2_gram526_checked : box27686_2_gram526.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram525_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram526_run box27686_2_gram526_left_eq box27686_2_gram526_right_eq box27686_2_gram527_checked box27686_2_gram530_checked

private def box27686_2_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram525_right.bind (run row27686Orientation.signs 3 0x87a175a1a941))).map Grid.toRows)
private def box27686_2_gram533_run0 : Option (Grid 12) := box27686_2_gram533_run0Rows.map Grid.ofRows
private theorem box27686_2_gram533_run0_eq : (box27686_2_gram525_right.bind (run row27686Orientation.signs 3 0x87a175a1a941)) = box27686_2_gram533_run0 := by decide +kernel

private theorem box27686_2_gram533_run : box27686_2_gram525_right.bind (run row27686Orientation.signs 3 0x87a175a1a941) = box27686_2_gram533_run0 :=
  box27686_2_gram533_run0_eq

private def box27686_2_gram533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram533_run0 0 0 3 7 (22388331805466) false).map Grid.toRows)
private def box27686_2_gram533_left : Option (Grid 12) := box27686_2_gram533_leftRows.map Grid.ofRows
private theorem box27686_2_gram533_left_eq : splitChild? row27686Orientation.signs box27686_2_gram533_run0 0 0 3 7 (22388331805466) false = box27686_2_gram533_left := by decide +kernel

private def box27686_2_gram533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram533_run0 0 0 3 7 (22388331805466) true).map Grid.toRows)
private def box27686_2_gram533_right : Option (Grid 12) := box27686_2_gram533_rightRows.map Grid.ofRows
private theorem box27686_2_gram533_right_eq : splitChild? row27686Orientation.signs box27686_2_gram533_run0 0 0 3 7 (22388331805466) true = box27686_2_gram533_right := by decide +kernel

private def box27686_2_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram533_left.bind (run row27686Orientation.signs 19 0x5273637232102173213032102173213032102173213032102173213032102173213053713270))).map Grid.toRows)
private def box27686_2_gram534_run0 : Option (Grid 12) := box27686_2_gram534_run0Rows.map Grid.ofRows
private theorem box27686_2_gram534_run0_eq : (box27686_2_gram533_left.bind (run row27686Orientation.signs 19 0x5273637232102173213032102173213032102173213032102173213032102173213053713270)) = box27686_2_gram534_run0 := by decide +kernel

private theorem box27686_2_gram534_run : box27686_2_gram533_left.bind (run row27686Orientation.signs 19 0x5273637232102173213032102173213032102173213032102173213032102173213053713270) = box27686_2_gram534_run0 :=
  box27686_2_gram534_run0_eq

private def box27686_2_gram534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram534_run0 0 0 1 7 (-73949891345038) false).map Grid.toRows)
private def box27686_2_gram534_left : Option (Grid 12) := box27686_2_gram534_leftRows.map Grid.ofRows
private theorem box27686_2_gram534_left_eq : splitChild? row27686Orientation.signs box27686_2_gram534_run0 0 0 1 7 (-73949891345038) false = box27686_2_gram534_left := by decide +kernel

private def box27686_2_gram534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram534_run0 0 0 1 7 (-73949891345038) true).map Grid.toRows)
private def box27686_2_gram534_right : Option (Grid 12) := box27686_2_gram534_rightRows.map Grid.ofRows
private theorem box27686_2_gram534_right_eq : splitChild? row27686Orientation.signs box27686_2_gram534_run0 0 0 1 7 (-73949891345038) true = box27686_2_gram534_right := by decide +kernel

private def box27686_2_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram534_left.bind (run row27686Orientation.signs 32 0x719696a561a5a6759574917497a395a375a3a693a983a3828261762163219840321086b984a798b661a58793849321739671a62186217621984097408430321061a58493a27382732173807376a29741a621a94098409140321061a587a384938473a2732173a07380738091a3414031a621321061a587a3a27321739853a653954391436352a4715471a371537143717031))).map Grid.toRows)
private def box27686_2_gram535_run0 : Option (Grid 12) := box27686_2_gram535_run0Rows.map Grid.ofRows
private theorem box27686_2_gram535_run0_eq : (box27686_2_gram534_left.bind (run row27686Orientation.signs 32 0x719696a561a5a6759574917497a395a375a3a693a983a3828261762163219840321086b984a798b661a58793849321739671a62186217621984097408430321061a58493a27382732173807376a29741a621a94098409140321061a587a384938473a2732173a07380738091a3414031a621321061a587a3a27321739853a653954391436352a4715471a371537143717031)) = box27686_2_gram535_run0 := by decide +kernel

private def box27686_2_gram535_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram535_run0.bind (run row27686Orientation.signs 32 0x719696a561a5a6759574917497a395a375a3a693a983a3828261762163219840321086b984a798b661a58793849321739671a62186217621984097408430321061a58493a27382732173807376a29741a621))).map Grid.toRows)
private def box27686_2_gram535_run32 : Option (Grid 12) := box27686_2_gram535_run32Rows.map Grid.ofRows
private theorem box27686_2_gram535_run32_eq : (box27686_2_gram535_run0.bind (run row27686Orientation.signs 32 0x719696a561a5a6759574917497a395a375a3a693a983a3828261762163219840321086b984a798b661a58793849321739671a62186217621984097408430321061a58493a27382732173807376a29741a621)) = box27686_2_gram535_run32 := by decide +kernel

private def box27686_2_gram535_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram535_run32.bind (run row27686Orientation.signs 9 0x719696a561a5a6759574917497a395a375a3))).map Grid.toRows)
private def box27686_2_gram535_run64 : Option (Grid 12) := box27686_2_gram535_run64Rows.map Grid.ofRows
private theorem box27686_2_gram535_run64_eq : (box27686_2_gram535_run32.bind (run row27686Orientation.signs 9 0x719696a561a5a6759574917497a395a375a3)) = box27686_2_gram535_run64 := by decide +kernel

private theorem box27686_2_gram535_run : box27686_2_gram534_left.bind (run row27686Orientation.signs 73 0x719696a561a5a6759574917497a395a375a3a693a983a3828261762163219840321086b984a798b661a58793849321739671a62186217621984097408430321061a58493a27382732173807376a29741a621a94098409140321061a587a384938473a2732173a07380738091a3414031a621321061a587a3a27321739853a653954391436352a4715471a371537143717031) = box27686_2_gram535_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x719696a561a5a6759574917497a395a375a3a693a983a3828261762163219840321086b984a798b661a58793849321739671a62186217621984097408430321061a58493a27382732173807376a29741a621a94098409140321061a587a384938473a2732173a07380738091a3414031a621321061a587a3a27321739853a653954391436352a4715471a371537143717031 box27686_2_gram535_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x719696a561a5a6759574917497a395a375a3a693a983a3828261762163219840321086b984a798b661a58793849321739671a62186217621984097408430321061a58493a27382732173807376a29741a621 box27686_2_gram535_run32_eq (box27686_2_gram535_run64_eq))

def box27686_2_gram535 : Tree 12 := .close 73 0x719696a561a5a6759574917497a395a375a3a693a983a3828261762163219840321086b984a798b661a58793849321739671a62186217621984097408430321061a58493a27382732173807376a29741a621a94098409140321061a587a384938473a2732173a07380738091a3414031a621321061a587a3a27321739853a653954391436352a4715471a371537143717031
private theorem box27686_2_gram535_checked : box27686_2_gram535.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram534_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram535_run (by decide +kernel)

private def box27686_2_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram534_right.bind (run row27686Orientation.signs 32 0x409884a798b686a5a67587a375a380a3a693a9838573a073a3828732967182616321a9402130321086b998b661a5a273827321739671a05197419731a62186217621984091402130321061a584938473a27382732173807350739853954376a280918571547150314031a6212130321061a587a375a3a2732173a6539143635287a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_2_gram536_run0 : Option (Grid 12) := box27686_2_gram536_run0Rows.map Grid.ofRows
private theorem box27686_2_gram536_run0_eq : (box27686_2_gram534_right.bind (run row27686Orientation.signs 32 0x409884a798b686a5a67587a375a380a3a693a9838573a073a3828732967182616321a9402130321086b998b661a5a273827321739671a05197419731a62186217621984091402130321061a584938473a27382732173807350739853954376a280918571547150314031a6212130321061a587a375a3a2732173a6539143635287a1a471a3716371537143717031)) = box27686_2_gram536_run0 := by decide +kernel

private def box27686_2_gram536_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram536_run0.bind (run row27686Orientation.signs 32 0x409884a798b686a5a67587a375a380a3a693a9838573a073a3828732967182616321a9402130321086b998b661a5a273827321739671a05197419731a62186217621984091402130321061a58493))).map Grid.toRows)
private def box27686_2_gram536_run32 : Option (Grid 12) := box27686_2_gram536_run32Rows.map Grid.ofRows
private theorem box27686_2_gram536_run32_eq : (box27686_2_gram536_run0.bind (run row27686Orientation.signs 32 0x409884a798b686a5a67587a375a380a3a693a9838573a073a3828732967182616321a9402130321086b998b661a5a273827321739671a05197419731a62186217621984091402130321061a58493)) = box27686_2_gram536_run32 := by decide +kernel

private def box27686_2_gram536_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram536_run32.bind (run row27686Orientation.signs 7 0x409884a798b686a5a67587a375a3))).map Grid.toRows)
private def box27686_2_gram536_run64 : Option (Grid 12) := box27686_2_gram536_run64Rows.map Grid.ofRows
private theorem box27686_2_gram536_run64_eq : (box27686_2_gram536_run32.bind (run row27686Orientation.signs 7 0x409884a798b686a5a67587a375a3)) = box27686_2_gram536_run64 := by decide +kernel

private theorem box27686_2_gram536_run : box27686_2_gram534_right.bind (run row27686Orientation.signs 71 0x409884a798b686a5a67587a375a380a3a693a9838573a073a3828732967182616321a9402130321086b998b661a5a273827321739671a05197419731a62186217621984091402130321061a584938473a27382732173807350739853954376a280918571547150314031a6212130321061a587a375a3a2732173a6539143635287a1a471a3716371537143717031) = box27686_2_gram536_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x409884a798b686a5a67587a375a380a3a693a9838573a073a3828732967182616321a9402130321086b998b661a5a273827321739671a05197419731a62186217621984091402130321061a584938473a27382732173807350739853954376a280918571547150314031a6212130321061a587a375a3a2732173a6539143635287a1a471a3716371537143717031 box27686_2_gram536_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x409884a798b686a5a67587a375a380a3a693a9838573a073a3828732967182616321a9402130321086b998b661a5a273827321739671a05197419731a62186217621984091402130321061a58493 box27686_2_gram536_run32_eq (box27686_2_gram536_run64_eq))

def box27686_2_gram536 : Tree 12 := .close 71 0x409884a798b686a5a67587a375a380a3a693a9838573a073a3828732967182616321a9402130321086b998b661a5a273827321739671a05197419731a62186217621984091402130321061a584938473a27382732173807350739853954376a280918571547150314031a6212130321061a587a375a3a2732173a6539143635287a1a471a3716371537143717031
private theorem box27686_2_gram536_checked : box27686_2_gram536.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram534_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram536_run (by decide +kernel)

def box27686_2_gram534 : Tree 12 := .split 19 0x5273637232102173213032102173213032102173213032102173213032102173213053713270 1 7 (-73949891345038) box27686_2_gram535 box27686_2_gram536
private theorem box27686_2_gram534_checked : box27686_2_gram534.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram533_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram534_run box27686_2_gram534_left_eq box27686_2_gram534_right_eq box27686_2_gram535_checked box27686_2_gram536_checked

private theorem box27686_2_gram537_run : box27686_2_gram533_right.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram533_right :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram533_right

private def box27686_2_gram537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram533_right 0 0 1 7 (-73949891345038) false).map Grid.toRows)
private def box27686_2_gram537_left : Option (Grid 12) := box27686_2_gram537_leftRows.map Grid.ofRows
private theorem box27686_2_gram537_left_eq : splitChild? row27686Orientation.signs box27686_2_gram533_right 0 0 1 7 (-73949891345038) false = box27686_2_gram537_left := by decide +kernel

private def box27686_2_gram537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram533_right 0 0 1 7 (-73949891345038) true).map Grid.toRows)
private def box27686_2_gram537_right : Option (Grid 12) := box27686_2_gram537_rightRows.map Grid.ofRows
private theorem box27686_2_gram537_right_eq : splitChild? row27686Orientation.signs box27686_2_gram533_right 0 0 1 7 (-73949891345038) true = box27686_2_gram537_right := by decide +kernel

private def box27686_2_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram537_left.bind (run row27686Orientation.signs 32 0xa693a983a673a3826372769196718261762186b996b861a59671a621862161a597a3a9839873827376a2a621984084a761a5879384938073a65363529871a9409740914087a3a27352732173a07363725371a341973140313270914375a1a471a371637143717031))).map Grid.toRows)
private def box27686_2_gram538_run0 : Option (Grid 12) := box27686_2_gram538_run0Rows.map Grid.ofRows
private theorem box27686_2_gram538_run0_eq : (box27686_2_gram537_left.bind (run row27686Orientation.signs 32 0xa693a983a673a3826372769196718261762186b996b861a59671a621862161a597a3a9839873827376a2a621984084a761a5879384938073a65363529871a9409740914087a3a27352732173a07363725371a341973140313270914375a1a471a371637143717031)) = box27686_2_gram538_run0 := by decide +kernel

private def box27686_2_gram538_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram538_run0.bind (run row27686Orientation.signs 20 0xa693a983a673a3826372769196718261762186b996b861a59671a621862161a597a3a98398738273))).map Grid.toRows)
private def box27686_2_gram538_run32 : Option (Grid 12) := box27686_2_gram538_run32Rows.map Grid.ofRows
private theorem box27686_2_gram538_run32_eq : (box27686_2_gram538_run0.bind (run row27686Orientation.signs 20 0xa693a983a673a3826372769196718261762186b996b861a59671a621862161a597a3a98398738273)) = box27686_2_gram538_run32 := by decide +kernel

private theorem box27686_2_gram538_run : box27686_2_gram537_left.bind (run row27686Orientation.signs 52 0xa693a983a673a3826372769196718261762186b996b861a59671a621862161a597a3a9839873827376a2a621984084a761a5879384938073a65363529871a9409740914087a3a27352732173a07363725371a341973140313270914375a1a471a371637143717031) = box27686_2_gram538_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0xa693a983a673a3826372769196718261762186b996b861a59671a621862161a597a3a9839873827376a2a621984084a761a5879384938073a65363529871a9409740914087a3a27352732173a07363725371a341973140313270914375a1a471a371637143717031 box27686_2_gram538_run0_eq (box27686_2_gram538_run32_eq)

def box27686_2_gram538 : Tree 12 := .close 52 0xa693a983a673a3826372769196718261762186b996b861a59671a621862161a597a3a9839873827376a2a621984084a761a5879384938073a65363529871a9409740914087a3a27352732173a07363725371a341973140313270914375a1a471a371637143717031
private theorem box27686_2_gram538_checked : box27686_2_gram538.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram537_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram538_run (by decide +kernel)

private def box27686_2_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram537_right.bind (run row27686Orientation.signs 32 0x917696a561a5a675976576949574917497a395a375a3a693a983a173a38296716471637182617621321086b998b661a58273217396716451a62186217621321061a5a27382732173a6219840321061a58493a27321738073a653765363525471537197419731a940984091406320321084a787a352732173a0738073a3414031327087a38493985395439143a072607287a175a18571a4715471a371537143717031))).map Grid.toRows)
private def box27686_2_gram539_run0 : Option (Grid 12) := box27686_2_gram539_run0Rows.map Grid.ofRows
private theorem box27686_2_gram539_run0_eq : (box27686_2_gram537_right.bind (run row27686Orientation.signs 32 0x917696a561a5a675976576949574917497a395a375a3a693a983a173a38296716471637182617621321086b998b661a58273217396716451a62186217621321061a5a27382732173a6219840321061a58493a27321738073a653765363525471537197419731a940984091406320321084a787a352732173a0738073a3414031327087a38493985395439143a072607287a175a18571a4715471a371537143717031)) = box27686_2_gram539_run0 := by decide +kernel

private def box27686_2_gram539_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram539_run0.bind (run row27686Orientation.signs 32 0x917696a561a5a675976576949574917497a395a375a3a693a983a173a38296716471637182617621321086b998b661a58273217396716451a62186217621321061a5a27382732173a6219840321061a58493a27321738073a6537653635254715371))).map Grid.toRows)
private def box27686_2_gram539_run32 : Option (Grid 12) := box27686_2_gram539_run32Rows.map Grid.ofRows
private theorem box27686_2_gram539_run32_eq : (box27686_2_gram539_run0.bind (run row27686Orientation.signs 32 0x917696a561a5a675976576949574917497a395a375a3a693a983a173a38296716471637182617621321086b998b661a58273217396716451a62186217621321061a5a27382732173a6219840321061a58493a27321738073a6537653635254715371)) = box27686_2_gram539_run32 := by decide +kernel

private def box27686_2_gram539_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram539_run32.bind (run row27686Orientation.signs 17 0x917696a561a5a675976576949574917497a395a375a3a693a983a173a38296716471))).map Grid.toRows)
private def box27686_2_gram539_run64 : Option (Grid 12) := box27686_2_gram539_run64Rows.map Grid.ofRows
private theorem box27686_2_gram539_run64_eq : (box27686_2_gram539_run32.bind (run row27686Orientation.signs 17 0x917696a561a5a675976576949574917497a395a375a3a693a983a173a38296716471)) = box27686_2_gram539_run64 := by decide +kernel

private theorem box27686_2_gram539_run : box27686_2_gram537_right.bind (run row27686Orientation.signs 81 0x917696a561a5a675976576949574917497a395a375a3a693a983a173a38296716471637182617621321086b998b661a58273217396716451a62186217621321061a5a27382732173a6219840321061a58493a27321738073a653765363525471537197419731a940984091406320321084a787a352732173a0738073a3414031327087a38493985395439143a072607287a175a18571a4715471a371537143717031) = box27686_2_gram539_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0x917696a561a5a675976576949574917497a395a375a3a693a983a173a38296716471637182617621321086b998b661a58273217396716451a62186217621321061a5a27382732173a6219840321061a58493a27321738073a653765363525471537197419731a940984091406320321084a787a352732173a0738073a3414031327087a38493985395439143a072607287a175a18571a4715471a371537143717031 box27686_2_gram539_run0_eq (run_from_eq row27686Orientation.signs 32 17 0x917696a561a5a675976576949574917497a395a375a3a693a983a173a38296716471637182617621321086b998b661a58273217396716451a62186217621321061a5a27382732173a6219840321061a58493a27321738073a6537653635254715371 box27686_2_gram539_run32_eq (box27686_2_gram539_run64_eq))

def box27686_2_gram539 : Tree 12 := .close 81 0x917696a561a5a675976576949574917497a395a375a3a693a983a173a38296716471637182617621321086b998b661a58273217396716451a62186217621321061a5a27382732173a6219840321061a58493a27321738073a653765363525471537197419731a940984091406320321084a787a352732173a0738073a3414031327087a38493985395439143a072607287a175a18571a4715471a371537143717031
private theorem box27686_2_gram539_checked : box27686_2_gram539.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram537_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram539_run (by decide +kernel)

def box27686_2_gram537 : Tree 12 := .split 0 0x0 1 7 (-73949891345038) box27686_2_gram538 box27686_2_gram539
private theorem box27686_2_gram537_checked : box27686_2_gram537.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram533_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram537_run box27686_2_gram537_left_eq box27686_2_gram537_right_eq box27686_2_gram538_checked box27686_2_gram539_checked

def box27686_2_gram533 : Tree 12 := .split 3 0x87a175a1a941 3 7 (22388331805466) box27686_2_gram534 box27686_2_gram537
private theorem box27686_2_gram533_checked : box27686_2_gram533.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram525_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram533_run box27686_2_gram533_left_eq box27686_2_gram533_right_eq box27686_2_gram534_checked box27686_2_gram537_checked

def box27686_2_gram525 : Tree 12 := .split 4 0x9541a47154717031 1 10 (133219048460435) box27686_2_gram526 box27686_2_gram533
theorem box27686_2_gram525_checked : box27686_2_gram525.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram507_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram525_run box27686_2_gram525_left_eq box27686_2_gram525_right_eq box27686_2_gram526_checked box27686_2_gram533_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
