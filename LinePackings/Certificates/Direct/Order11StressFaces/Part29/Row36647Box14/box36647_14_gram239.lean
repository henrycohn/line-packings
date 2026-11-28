module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

/-! # Gram checks for row 36647 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_14_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram238_left.bind (run row36647Orientation.signs 7 0x42512154425121a6426561949154))).map Grid.toRows)
private def box36647_14_gram239_run0 : Option (Grid 11) := box36647_14_gram239_run0Rows.map Grid.ofRows
private theorem box36647_14_gram239_run0_eq : (box36647_14_gram238_left.bind (run row36647Orientation.signs 7 0x42512154425121a6426561949154)) = box36647_14_gram239_run0 := by decide +kernel

private theorem box36647_14_gram239_run : box36647_14_gram238_left.bind (run row36647Orientation.signs 7 0x42512154425121a6426561949154) = box36647_14_gram239_run0 :=
  box36647_14_gram239_run0_eq

private def box36647_14_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram239_run0 0 0 4 6 (-188337404563329) false).map Grid.toRows)
private def box36647_14_gram239_left : Option (Grid 11) := box36647_14_gram239_leftRows.map Grid.ofRows
private theorem box36647_14_gram239_left_eq : splitChild? row36647Orientation.signs box36647_14_gram239_run0 0 0 4 6 (-188337404563329) false = box36647_14_gram239_left := by decide +kernel

private def box36647_14_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram239_run0 0 0 4 6 (-188337404563329) true).map Grid.toRows)
private def box36647_14_gram239_right : Option (Grid 11) := box36647_14_gram239_rightRows.map Grid.ofRows
private theorem box36647_14_gram239_right_eq : splitChild? row36647Orientation.signs box36647_14_gram239_run0 0 0 4 6 (-188337404563329) true = box36647_14_gram239_right := by decide +kernel

private def box36647_14_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram239_left.bind (run row36647Orientation.signs 1 0x8694))).map Grid.toRows)
private def box36647_14_gram240_run0 : Option (Grid 11) := box36647_14_gram240_run0Rows.map Grid.ofRows
private theorem box36647_14_gram240_run0_eq : (box36647_14_gram239_left.bind (run row36647Orientation.signs 1 0x8694)) = box36647_14_gram240_run0 := by decide +kernel

private theorem box36647_14_gram240_run : box36647_14_gram239_left.bind (run row36647Orientation.signs 1 0x8694) = box36647_14_gram240_run0 :=
  box36647_14_gram240_run0_eq

private def box36647_14_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram240_run0 0 0 5 6 (89710961707705) false).map Grid.toRows)
private def box36647_14_gram240_left : Option (Grid 11) := box36647_14_gram240_leftRows.map Grid.ofRows
private theorem box36647_14_gram240_left_eq : splitChild? row36647Orientation.signs box36647_14_gram240_run0 0 0 5 6 (89710961707705) false = box36647_14_gram240_left := by decide +kernel

private def box36647_14_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram240_run0 0 0 5 6 (89710961707705) true).map Grid.toRows)
private def box36647_14_gram240_right : Option (Grid 11) := box36647_14_gram240_rightRows.map Grid.ofRows
private theorem box36647_14_gram240_right_eq : splitChild? row36647Orientation.signs box36647_14_gram240_run0 0 0 5 6 (89710961707705) true = box36647_14_gram240_right := by decide +kernel

private def box36647_14_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram240_left.bind (run row36647Orientation.signs 5 0x86a442a6a465a2656152))).map Grid.toRows)
private def box36647_14_gram241_run0 : Option (Grid 11) := box36647_14_gram241_run0Rows.map Grid.ofRows
private theorem box36647_14_gram241_run0_eq : (box36647_14_gram240_left.bind (run row36647Orientation.signs 5 0x86a442a6a465a2656152)) = box36647_14_gram241_run0 := by decide +kernel

private theorem box36647_14_gram241_run : box36647_14_gram240_left.bind (run row36647Orientation.signs 5 0x86a442a6a465a2656152) = box36647_14_gram241_run0 :=
  box36647_14_gram241_run0_eq

private def box36647_14_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram241_run0 0 0 4 5 (58890198315322) false).map Grid.toRows)
private def box36647_14_gram241_left : Option (Grid 11) := box36647_14_gram241_leftRows.map Grid.ofRows
private theorem box36647_14_gram241_left_eq : splitChild? row36647Orientation.signs box36647_14_gram241_run0 0 0 4 5 (58890198315322) false = box36647_14_gram241_left := by decide +kernel

private def box36647_14_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram241_run0 0 0 4 5 (58890198315322) true).map Grid.toRows)
private def box36647_14_gram241_right : Option (Grid 11) := box36647_14_gram241_rightRows.map Grid.ofRows
private theorem box36647_14_gram241_right_eq : splitChild? row36647Orientation.signs box36647_14_gram241_run0 0 0 4 5 (58890198315322) true = box36647_14_gram241_right := by decide +kernel

private def box36647_14_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram241_left.bind (run row36647Orientation.signs 8 0x65949574745171207254708374928742804182a6819492547254915481544051502185a681a674954265a1652165956461544251))).map Grid.toRows)
private def box36647_14_gram242_run0 : Option (Grid 11) := box36647_14_gram242_run0Rows.map Grid.ofRows
private theorem box36647_14_gram242_run0_eq : (box36647_14_gram241_left.bind (run row36647Orientation.signs 8 0x65949574745171207254708374928742804182a6819492547254915481544051502185a681a674954265a1652165956461544251)) = box36647_14_gram242_run0 := by decide +kernel

private def box36647_14_gram242_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram242_run0.bind (run row36647Orientation.signs 8 0x65949574745171207254708374928742804182a6819492547254915481544051502185a6))).map Grid.toRows)
private def box36647_14_gram242_run8 : Option (Grid 11) := box36647_14_gram242_run8Rows.map Grid.ofRows
private theorem box36647_14_gram242_run8_eq : (box36647_14_gram242_run0.bind (run row36647Orientation.signs 8 0x65949574745171207254708374928742804182a6819492547254915481544051502185a6)) = box36647_14_gram242_run8 := by decide +kernel

private def box36647_14_gram242_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram242_run8.bind (run row36647Orientation.signs 8 0x65949574745171207254708374928742804182a6))).map Grid.toRows)
private def box36647_14_gram242_run16 : Option (Grid 11) := box36647_14_gram242_run16Rows.map Grid.ofRows
private theorem box36647_14_gram242_run16_eq : (box36647_14_gram242_run8.bind (run row36647Orientation.signs 8 0x65949574745171207254708374928742804182a6)) = box36647_14_gram242_run16 := by decide +kernel

private def box36647_14_gram242_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram242_run16.bind (run row36647Orientation.signs 2 0x65949574))).map Grid.toRows)
private def box36647_14_gram242_run24 : Option (Grid 11) := box36647_14_gram242_run24Rows.map Grid.ofRows
private theorem box36647_14_gram242_run24_eq : (box36647_14_gram242_run16.bind (run row36647Orientation.signs 2 0x65949574)) = box36647_14_gram242_run24 := by decide +kernel

private theorem box36647_14_gram242_run : box36647_14_gram241_left.bind (run row36647Orientation.signs 26 0x65949574745171207254708374928742804182a6819492547254915481544051502185a681a674954265a1652165956461544251) = box36647_14_gram242_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x65949574745171207254708374928742804182a6819492547254915481544051502185a681a674954265a1652165956461544251 box36647_14_gram242_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x65949574745171207254708374928742804182a6819492547254915481544051502185a6 box36647_14_gram242_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x65949574745171207254708374928742804182a6 box36647_14_gram242_run16_eq (box36647_14_gram242_run24_eq)))

def box36647_14_gram242 : Tree 11 := .close 26 0x65949574745171207254708374928742804182a6819492547254915481544051502185a681a674954265a1652165956461544251
private theorem box36647_14_gram242_checked : box36647_14_gram242.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram241_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram242_run (by decide +kernel)

private def box36647_14_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram241_right.bind (run row36647Orientation.signs 8 0x7042407174514051712042a6507672a57495a475a76571657694957476547083749260728742a76174518041712076947254715470834072745180417120815470838742804185a682a686a49254725481544051502185a681a67495a4654265a165216586a495646154a4524251))).map Grid.toRows)
private def box36647_14_gram243_run0 : Option (Grid 11) := box36647_14_gram243_run0Rows.map Grid.ofRows
private theorem box36647_14_gram243_run0_eq : (box36647_14_gram241_right.bind (run row36647Orientation.signs 8 0x7042407174514051712042a6507672a57495a475a76571657694957476547083749260728742a76174518041712076947254715470834072745180417120815470838742804185a682a686a49254725481544051502185a681a67495a4654265a165216586a495646154a4524251)) = box36647_14_gram243_run0 := by decide +kernel

private def box36647_14_gram243_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram243_run0.bind (run row36647Orientation.signs 8 0x7042407174514051712042a6507672a57495a475a76571657694957476547083749260728742a76174518041712076947254715470834072745180417120815470838742804185a682a686a49254725481544051502185a681a67495a465))).map Grid.toRows)
private def box36647_14_gram243_run8 : Option (Grid 11) := box36647_14_gram243_run8Rows.map Grid.ofRows
private theorem box36647_14_gram243_run8_eq : (box36647_14_gram243_run0.bind (run row36647Orientation.signs 8 0x7042407174514051712042a6507672a57495a475a76571657694957476547083749260728742a76174518041712076947254715470834072745180417120815470838742804185a682a686a49254725481544051502185a681a67495a465)) = box36647_14_gram243_run8 := by decide +kernel

private def box36647_14_gram243_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram243_run8.bind (run row36647Orientation.signs 8 0x7042407174514051712042a6507672a57495a475a76571657694957476547083749260728742a76174518041712076947254715470834072745180417120815470838742804185a682a686a49254))).map Grid.toRows)
private def box36647_14_gram243_run16 : Option (Grid 11) := box36647_14_gram243_run16Rows.map Grid.ofRows
private theorem box36647_14_gram243_run16_eq : (box36647_14_gram243_run8.bind (run row36647Orientation.signs 8 0x7042407174514051712042a6507672a57495a475a76571657694957476547083749260728742a76174518041712076947254715470834072745180417120815470838742804185a682a686a49254)) = box36647_14_gram243_run16 := by decide +kernel

private def box36647_14_gram243_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram243_run16.bind (run row36647Orientation.signs 8 0x7042407174514051712042a6507672a57495a475a76571657694957476547083749260728742a76174518041712076947254715470834072745180417120))).map Grid.toRows)
private def box36647_14_gram243_run24 : Option (Grid 11) := box36647_14_gram243_run24Rows.map Grid.ofRows
private theorem box36647_14_gram243_run24_eq : (box36647_14_gram243_run16.bind (run row36647Orientation.signs 8 0x7042407174514051712042a6507672a57495a475a76571657694957476547083749260728742a76174518041712076947254715470834072745180417120)) = box36647_14_gram243_run24 := by decide +kernel

private def box36647_14_gram243_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram243_run24.bind (run row36647Orientation.signs 8 0x7042407174514051712042a6507672a57495a475a76571657694957476547083749260728742a761745180417120))).map Grid.toRows)
private def box36647_14_gram243_run32 : Option (Grid 11) := box36647_14_gram243_run32Rows.map Grid.ofRows
private theorem box36647_14_gram243_run32_eq : (box36647_14_gram243_run24.bind (run row36647Orientation.signs 8 0x7042407174514051712042a6507672a57495a475a76571657694957476547083749260728742a761745180417120)) = box36647_14_gram243_run32 := by decide +kernel

private def box36647_14_gram243_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram243_run32.bind (run row36647Orientation.signs 8 0x7042407174514051712042a6507672a57495a475a7657165769495747654))).map Grid.toRows)
private def box36647_14_gram243_run40 : Option (Grid 11) := box36647_14_gram243_run40Rows.map Grid.ofRows
private theorem box36647_14_gram243_run40_eq : (box36647_14_gram243_run32.bind (run row36647Orientation.signs 8 0x7042407174514051712042a6507672a57495a475a7657165769495747654)) = box36647_14_gram243_run40 := by decide +kernel

private def box36647_14_gram243_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram243_run40.bind (run row36647Orientation.signs 7 0x7042407174514051712042a65076))).map Grid.toRows)
private def box36647_14_gram243_run48 : Option (Grid 11) := box36647_14_gram243_run48Rows.map Grid.ofRows
private theorem box36647_14_gram243_run48_eq : (box36647_14_gram243_run40.bind (run row36647Orientation.signs 7 0x7042407174514051712042a65076)) = box36647_14_gram243_run48 := by decide +kernel

private theorem box36647_14_gram243_run : box36647_14_gram241_right.bind (run row36647Orientation.signs 55 0x7042407174514051712042a6507672a57495a475a76571657694957476547083749260728742a76174518041712076947254715470834072745180417120815470838742804185a682a686a49254725481544051502185a681a67495a4654265a165216586a495646154a4524251) = box36647_14_gram243_run48 :=
  run_from_eq row36647Orientation.signs 8 47 0x7042407174514051712042a6507672a57495a475a76571657694957476547083749260728742a76174518041712076947254715470834072745180417120815470838742804185a682a686a49254725481544051502185a681a67495a4654265a165216586a495646154a4524251 box36647_14_gram243_run0_eq (run_from_eq row36647Orientation.signs 8 39 0x7042407174514051712042a6507672a57495a475a76571657694957476547083749260728742a76174518041712076947254715470834072745180417120815470838742804185a682a686a49254725481544051502185a681a67495a465 box36647_14_gram243_run8_eq (run_from_eq row36647Orientation.signs 8 31 0x7042407174514051712042a6507672a57495a475a76571657694957476547083749260728742a76174518041712076947254715470834072745180417120815470838742804185a682a686a49254 box36647_14_gram243_run16_eq (run_from_eq row36647Orientation.signs 8 23 0x7042407174514051712042a6507672a57495a475a76571657694957476547083749260728742a76174518041712076947254715470834072745180417120 box36647_14_gram243_run24_eq (run_from_eq row36647Orientation.signs 8 15 0x7042407174514051712042a6507672a57495a475a76571657694957476547083749260728742a761745180417120 box36647_14_gram243_run32_eq (run_from_eq row36647Orientation.signs 8 7 0x7042407174514051712042a6507672a57495a475a7657165769495747654 box36647_14_gram243_run40_eq (box36647_14_gram243_run48_eq))))))

def box36647_14_gram243 : Tree 11 := .close 55 0x7042407174514051712042a6507672a57495a475a76571657694957476547083749260728742a76174518041712076947254715470834072745180417120815470838742804185a682a686a49254725481544051502185a681a67495a4654265a165216586a495646154a4524251
private theorem box36647_14_gram243_checked : box36647_14_gram243.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram241_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram243_run (by decide +kernel)

def box36647_14_gram241 : Tree 11 := .split 5 0x86a442a6a465a2656152 4 5 (58890198315322) box36647_14_gram242 box36647_14_gram243
private theorem box36647_14_gram241_checked : box36647_14_gram241.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram240_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram241_run box36647_14_gram241_left_eq box36647_14_gram241_right_eq box36647_14_gram242_checked box36647_14_gram243_checked

private def box36647_14_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram240_right.bind (run row36647Orientation.signs 8 0x42a6a45285a642a6a45242a686a481a6a465a265a165716561546152))).map Grid.toRows)
private def box36647_14_gram244_run0 : Option (Grid 11) := box36647_14_gram244_run0Rows.map Grid.ofRows
private theorem box36647_14_gram244_run0_eq : (box36647_14_gram240_right.bind (run row36647Orientation.signs 8 0x42a6a45285a642a6a45242a686a481a6a465a265a165716561546152)) = box36647_14_gram244_run0 := by decide +kernel

private def box36647_14_gram244_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram244_run0.bind (run row36647Orientation.signs 6 0x42a6a45285a642a6a45242a6))).map Grid.toRows)
private def box36647_14_gram244_run8 : Option (Grid 11) := box36647_14_gram244_run8Rows.map Grid.ofRows
private theorem box36647_14_gram244_run8_eq : (box36647_14_gram244_run0.bind (run row36647Orientation.signs 6 0x42a6a45285a642a6a45242a6)) = box36647_14_gram244_run8 := by decide +kernel

private theorem box36647_14_gram244_run : box36647_14_gram240_right.bind (run row36647Orientation.signs 14 0x42a6a45285a642a6a45242a686a481a6a465a265a165716561546152) = box36647_14_gram244_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x42a6a45285a642a6a45242a686a481a6a465a265a165716561546152 box36647_14_gram244_run0_eq (box36647_14_gram244_run8_eq)

private def box36647_14_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram244_run8 0 0 4 5 (58890198315322) false).map Grid.toRows)
private def box36647_14_gram244_left : Option (Grid 11) := box36647_14_gram244_leftRows.map Grid.ofRows
private theorem box36647_14_gram244_left_eq : splitChild? row36647Orientation.signs box36647_14_gram244_run8 0 0 4 5 (58890198315322) false = box36647_14_gram244_left := by decide +kernel

private def box36647_14_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram244_run8 0 0 4 5 (58890198315322) true).map Grid.toRows)
private def box36647_14_gram244_right : Option (Grid 11) := box36647_14_gram244_rightRows.map Grid.ofRows
private theorem box36647_14_gram244_right_eq : splitChild? row36647Orientation.signs box36647_14_gram244_run8 0 0 4 5 (58890198315322) true = box36647_14_gram244_right := by decide +kernel

private def box36647_14_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram244_left.bind (run row36647Orientation.signs 8 0x807387428041704172a57495a7657165769495747654815440727451712085a670838742a791804182a642a686a4a9647254915481547154a4524051502185a642a67495a4659564865461542154a4524251))).map Grid.toRows)
private def box36647_14_gram245_run0 : Option (Grid 11) := box36647_14_gram245_run0Rows.map Grid.ofRows
private theorem box36647_14_gram245_run0_eq : (box36647_14_gram244_left.bind (run row36647Orientation.signs 8 0x807387428041704172a57495a7657165769495747654815440727451712085a670838742a791804182a642a686a4a9647254915481547154a4524051502185a642a67495a4659564865461542154a4524251)) = box36647_14_gram245_run0 := by decide +kernel

private def box36647_14_gram245_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram245_run0.bind (run row36647Orientation.signs 8 0x807387428041704172a57495a7657165769495747654815440727451712085a670838742a791804182a642a686a4a9647254915481547154a4524051502185a642a6))).map Grid.toRows)
private def box36647_14_gram245_run8 : Option (Grid 11) := box36647_14_gram245_run8Rows.map Grid.ofRows
private theorem box36647_14_gram245_run8_eq : (box36647_14_gram245_run0.bind (run row36647Orientation.signs 8 0x807387428041704172a57495a7657165769495747654815440727451712085a670838742a791804182a642a686a4a9647254915481547154a4524051502185a642a6)) = box36647_14_gram245_run8 := by decide +kernel

private def box36647_14_gram245_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram245_run8.bind (run row36647Orientation.signs 8 0x807387428041704172a57495a7657165769495747654815440727451712085a670838742a791804182a642a686a4a9647254))).map Grid.toRows)
private def box36647_14_gram245_run16 : Option (Grid 11) := box36647_14_gram245_run16Rows.map Grid.ofRows
private theorem box36647_14_gram245_run16_eq : (box36647_14_gram245_run8.bind (run row36647Orientation.signs 8 0x807387428041704172a57495a7657165769495747654815440727451712085a670838742a791804182a642a686a4a9647254)) = box36647_14_gram245_run16 := by decide +kernel

private def box36647_14_gram245_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram245_run16.bind (run row36647Orientation.signs 8 0x807387428041704172a57495a7657165769495747654815440727451712085a67083))).map Grid.toRows)
private def box36647_14_gram245_run24 : Option (Grid 11) := box36647_14_gram245_run24Rows.map Grid.ofRows
private theorem box36647_14_gram245_run24_eq : (box36647_14_gram245_run16.bind (run row36647Orientation.signs 8 0x807387428041704172a57495a7657165769495747654815440727451712085a67083)) = box36647_14_gram245_run24 := by decide +kernel

private def box36647_14_gram245_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram245_run24.bind (run row36647Orientation.signs 8 0x807387428041704172a57495a76571657694))).map Grid.toRows)
private def box36647_14_gram245_run32 : Option (Grid 11) := box36647_14_gram245_run32Rows.map Grid.ofRows
private theorem box36647_14_gram245_run32_eq : (box36647_14_gram245_run24.bind (run row36647Orientation.signs 8 0x807387428041704172a57495a76571657694)) = box36647_14_gram245_run32 := by decide +kernel

private def box36647_14_gram245_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram245_run32.bind (run row36647Orientation.signs 1 0x8073))).map Grid.toRows)
private def box36647_14_gram245_run40 : Option (Grid 11) := box36647_14_gram245_run40Rows.map Grid.ofRows
private theorem box36647_14_gram245_run40_eq : (box36647_14_gram245_run32.bind (run row36647Orientation.signs 1 0x8073)) = box36647_14_gram245_run40 := by decide +kernel

private theorem box36647_14_gram245_run : box36647_14_gram244_left.bind (run row36647Orientation.signs 41 0x807387428041704172a57495a7657165769495747654815440727451712085a670838742a791804182a642a686a4a9647254915481547154a4524051502185a642a67495a4659564865461542154a4524251) = box36647_14_gram245_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x807387428041704172a57495a7657165769495747654815440727451712085a670838742a791804182a642a686a4a9647254915481547154a4524051502185a642a67495a4659564865461542154a4524251 box36647_14_gram245_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x807387428041704172a57495a7657165769495747654815440727451712085a670838742a791804182a642a686a4a9647254915481547154a4524051502185a642a6 box36647_14_gram245_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x807387428041704172a57495a7657165769495747654815440727451712085a670838742a791804182a642a686a4a9647254 box36647_14_gram245_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x807387428041704172a57495a7657165769495747654815440727451712085a67083 box36647_14_gram245_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x807387428041704172a57495a76571657694 box36647_14_gram245_run32_eq (box36647_14_gram245_run40_eq)))))

def box36647_14_gram245 : Tree 11 := .close 41 0x807387428041704172a57495a7657165769495747654815440727451712085a670838742a791804182a642a686a4a9647254915481547154a4524051502185a642a67495a4659564865461542154a4524251
private theorem box36647_14_gram245_checked : box36647_14_gram245.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram244_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram245_run (by decide +kernel)

private def box36647_14_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram244_right.bind (run row36647Orientation.signs 8 0x107660757165706576947654708380737492807260528742745170215021712082a672a5a76586a4769492547154215470838742a79174518041712042a672a57083a4528742a791a96140518041502182a642a672549154815471542154a4524051502185a642a67495a16586a4a964956461542154a4524251))).map Grid.toRows)
private def box36647_14_gram246_run0 : Option (Grid 11) := box36647_14_gram246_run0Rows.map Grid.ofRows
private theorem box36647_14_gram246_run0_eq : (box36647_14_gram244_right.bind (run row36647Orientation.signs 8 0x107660757165706576947654708380737492807260528742745170215021712082a672a5a76586a4769492547154215470838742a79174518041712042a672a57083a4528742a791a96140518041502182a642a672549154815471542154a4524051502185a642a67495a16586a4a964956461542154a4524251)) = box36647_14_gram246_run0 := by decide +kernel

private def box36647_14_gram246_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram246_run0.bind (run row36647Orientation.signs 8 0x107660757165706576947654708380737492807260528742745170215021712082a672a5a76586a4769492547154215470838742a79174518041712042a672a57083a4528742a791a96140518041502182a642a672549154815471542154a4524051502185a642a67495))).map Grid.toRows)
private def box36647_14_gram246_run8 : Option (Grid 11) := box36647_14_gram246_run8Rows.map Grid.ofRows
private theorem box36647_14_gram246_run8_eq : (box36647_14_gram246_run0.bind (run row36647Orientation.signs 8 0x107660757165706576947654708380737492807260528742745170215021712082a672a5a76586a4769492547154215470838742a79174518041712042a672a57083a4528742a791a96140518041502182a642a672549154815471542154a4524051502185a642a67495)) = box36647_14_gram246_run8 := by decide +kernel

private def box36647_14_gram246_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram246_run8.bind (run row36647Orientation.signs 8 0x107660757165706576947654708380737492807260528742745170215021712082a672a5a76586a4769492547154215470838742a79174518041712042a672a57083a4528742a791a96140518041502182a642a6725491548154))).map Grid.toRows)
private def box36647_14_gram246_run16 : Option (Grid 11) := box36647_14_gram246_run16Rows.map Grid.ofRows
private theorem box36647_14_gram246_run16_eq : (box36647_14_gram246_run8.bind (run row36647Orientation.signs 8 0x107660757165706576947654708380737492807260528742745170215021712082a672a5a76586a4769492547154215470838742a79174518041712042a672a57083a4528742a791a96140518041502182a642a6725491548154)) = box36647_14_gram246_run16 := by decide +kernel

private def box36647_14_gram246_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram246_run16.bind (run row36647Orientation.signs 8 0x107660757165706576947654708380737492807260528742745170215021712082a672a5a76586a4769492547154215470838742a79174518041712042a672a57083a4528742a791a961))).map Grid.toRows)
private def box36647_14_gram246_run24 : Option (Grid 11) := box36647_14_gram246_run24Rows.map Grid.ofRows
private theorem box36647_14_gram246_run24_eq : (box36647_14_gram246_run16.bind (run row36647Orientation.signs 8 0x107660757165706576947654708380737492807260528742745170215021712082a672a5a76586a4769492547154215470838742a79174518041712042a672a57083a4528742a791a961)) = box36647_14_gram246_run24 := by decide +kernel

private def box36647_14_gram246_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram246_run24.bind (run row36647Orientation.signs 8 0x107660757165706576947654708380737492807260528742745170215021712082a672a5a76586a4769492547154215470838742a79174518041))).map Grid.toRows)
private def box36647_14_gram246_run32 : Option (Grid 11) := box36647_14_gram246_run32Rows.map Grid.ofRows
private theorem box36647_14_gram246_run32_eq : (box36647_14_gram246_run24.bind (run row36647Orientation.signs 8 0x107660757165706576947654708380737492807260528742745170215021712082a672a5a76586a4769492547154215470838742a79174518041)) = box36647_14_gram246_run32 := by decide +kernel

private def box36647_14_gram246_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram246_run32.bind (run row36647Orientation.signs 8 0x107660757165706576947654708380737492807260528742745170215021712082a672a5a76586a47694))).map Grid.toRows)
private def box36647_14_gram246_run40 : Option (Grid 11) := box36647_14_gram246_run40Rows.map Grid.ofRows
private theorem box36647_14_gram246_run40_eq : (box36647_14_gram246_run32.bind (run row36647Orientation.signs 8 0x107660757165706576947654708380737492807260528742745170215021712082a672a5a76586a47694)) = box36647_14_gram246_run40 := by decide +kernel

private def box36647_14_gram246_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram246_run40.bind (run row36647Orientation.signs 8 0x1076607571657065769476547083807374928072605287427451))).map Grid.toRows)
private def box36647_14_gram246_run48 : Option (Grid 11) := box36647_14_gram246_run48Rows.map Grid.ofRows
private theorem box36647_14_gram246_run48_eq : (box36647_14_gram246_run40.bind (run row36647Orientation.signs 8 0x1076607571657065769476547083807374928072605287427451)) = box36647_14_gram246_run48 := by decide +kernel

private def box36647_14_gram246_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram246_run48.bind (run row36647Orientation.signs 5 0x10766075716570657694))).map Grid.toRows)
private def box36647_14_gram246_run56 : Option (Grid 11) := box36647_14_gram246_run56Rows.map Grid.ofRows
private theorem box36647_14_gram246_run56_eq : (box36647_14_gram246_run48.bind (run row36647Orientation.signs 5 0x10766075716570657694)) = box36647_14_gram246_run56 := by decide +kernel

private theorem box36647_14_gram246_run : box36647_14_gram244_right.bind (run row36647Orientation.signs 61 0x107660757165706576947654708380737492807260528742745170215021712082a672a5a76586a4769492547154215470838742a79174518041712042a672a57083a4528742a791a96140518041502182a642a672549154815471542154a4524051502185a642a67495a16586a4a964956461542154a4524251) = box36647_14_gram246_run56 :=
  run_from_eq row36647Orientation.signs 8 53 0x107660757165706576947654708380737492807260528742745170215021712082a672a5a76586a4769492547154215470838742a79174518041712042a672a57083a4528742a791a96140518041502182a642a672549154815471542154a4524051502185a642a67495a16586a4a964956461542154a4524251 box36647_14_gram246_run0_eq (run_from_eq row36647Orientation.signs 8 45 0x107660757165706576947654708380737492807260528742745170215021712082a672a5a76586a4769492547154215470838742a79174518041712042a672a57083a4528742a791a96140518041502182a642a672549154815471542154a4524051502185a642a67495 box36647_14_gram246_run8_eq (run_from_eq row36647Orientation.signs 8 37 0x107660757165706576947654708380737492807260528742745170215021712082a672a5a76586a4769492547154215470838742a79174518041712042a672a57083a4528742a791a96140518041502182a642a6725491548154 box36647_14_gram246_run16_eq (run_from_eq row36647Orientation.signs 8 29 0x107660757165706576947654708380737492807260528742745170215021712082a672a5a76586a4769492547154215470838742a79174518041712042a672a57083a4528742a791a961 box36647_14_gram246_run24_eq (run_from_eq row36647Orientation.signs 8 21 0x107660757165706576947654708380737492807260528742745170215021712082a672a5a76586a4769492547154215470838742a79174518041 box36647_14_gram246_run32_eq (run_from_eq row36647Orientation.signs 8 13 0x107660757165706576947654708380737492807260528742745170215021712082a672a5a76586a47694 box36647_14_gram246_run40_eq (run_from_eq row36647Orientation.signs 8 5 0x1076607571657065769476547083807374928072605287427451 box36647_14_gram246_run48_eq (box36647_14_gram246_run56_eq)))))))

def box36647_14_gram246 : Tree 11 := .close 61 0x107660757165706576947654708380737492807260528742745170215021712082a672a5a76586a4769492547154215470838742a79174518041712042a672a57083a4528742a791a96140518041502182a642a672549154815471542154a4524051502185a642a67495a16586a4a964956461542154a4524251
private theorem box36647_14_gram246_checked : box36647_14_gram246.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram244_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram246_run (by decide +kernel)

def box36647_14_gram244 : Tree 11 := .split 14 0x42a6a45285a642a6a45242a686a481a6a465a265a165716561546152 4 5 (58890198315322) box36647_14_gram245 box36647_14_gram246
private theorem box36647_14_gram244_checked : box36647_14_gram244.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram240_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram244_run box36647_14_gram244_left_eq box36647_14_gram244_right_eq box36647_14_gram245_checked box36647_14_gram246_checked

def box36647_14_gram240 : Tree 11 := .split 1 0x8694 5 6 (89710961707705) box36647_14_gram241 box36647_14_gram244
private theorem box36647_14_gram240_checked : box36647_14_gram240.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram239_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram240_run box36647_14_gram240_left_eq box36647_14_gram240_right_eq box36647_14_gram241_checked box36647_14_gram244_checked

private def box36647_14_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram239_right.bind (run row36647Orientation.signs 2 0x215442a6))).map Grid.toRows)
private def box36647_14_gram247_run0 : Option (Grid 11) := box36647_14_gram247_run0Rows.map Grid.ofRows
private theorem box36647_14_gram247_run0_eq : (box36647_14_gram239_right.bind (run row36647Orientation.signs 2 0x215442a6)) = box36647_14_gram247_run0 := by decide +kernel

private theorem box36647_14_gram247_run : box36647_14_gram239_right.bind (run row36647Orientation.signs 2 0x215442a6) = box36647_14_gram247_run0 :=
  box36647_14_gram247_run0_eq

private def box36647_14_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram247_run0 0 0 5 6 (89710961707705) false).map Grid.toRows)
private def box36647_14_gram247_left : Option (Grid 11) := box36647_14_gram247_leftRows.map Grid.ofRows
private theorem box36647_14_gram247_left_eq : splitChild? row36647Orientation.signs box36647_14_gram247_run0 0 0 5 6 (89710961707705) false = box36647_14_gram247_left := by decide +kernel

private def box36647_14_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram247_run0 0 0 5 6 (89710961707705) true).map Grid.toRows)
private def box36647_14_gram247_right : Option (Grid 11) := box36647_14_gram247_rightRows.map Grid.ofRows
private theorem box36647_14_gram247_right_eq : splitChild? row36647Orientation.signs box36647_14_gram247_run0 0 0 5 6 (89710961707705) true = box36647_14_gram247_right := by decide +kernel

private def box36647_14_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram247_left.bind (run row36647Orientation.signs 8 0x721071547083807287427451804171207254708382737492407287427021327072547154708382737492874232707254708374928742804182a681a686a492547254405150217495a465a2654265a1652165956461546152))).map Grid.toRows)
private def box36647_14_gram248_run0 : Option (Grid 11) := box36647_14_gram248_run0Rows.map Grid.ofRows
private theorem box36647_14_gram248_run0_eq : (box36647_14_gram247_left.bind (run row36647Orientation.signs 8 0x721071547083807287427451804171207254708382737492407287427021327072547154708382737492874232707254708374928742804182a681a686a492547254405150217495a465a2654265a1652165956461546152)) = box36647_14_gram248_run0 := by decide +kernel

private def box36647_14_gram248_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram248_run0.bind (run row36647Orientation.signs 8 0x721071547083807287427451804171207254708382737492407287427021327072547154708382737492874232707254708374928742804182a681a686a492547254405150217495))).map Grid.toRows)
private def box36647_14_gram248_run8 : Option (Grid 11) := box36647_14_gram248_run8Rows.map Grid.ofRows
private theorem box36647_14_gram248_run8_eq : (box36647_14_gram248_run0.bind (run row36647Orientation.signs 8 0x721071547083807287427451804171207254708382737492407287427021327072547154708382737492874232707254708374928742804182a681a686a492547254405150217495)) = box36647_14_gram248_run8 := by decide +kernel

private def box36647_14_gram248_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram248_run8.bind (run row36647Orientation.signs 8 0x7210715470838072874274518041712072547083827374924072874270213270725471547083827374928742327072547083749287428041))).map Grid.toRows)
private def box36647_14_gram248_run16 : Option (Grid 11) := box36647_14_gram248_run16Rows.map Grid.ofRows
private theorem box36647_14_gram248_run16_eq : (box36647_14_gram248_run8.bind (run row36647Orientation.signs 8 0x7210715470838072874274518041712072547083827374924072874270213270725471547083827374928742327072547083749287428041)) = box36647_14_gram248_run16 := by decide +kernel

private def box36647_14_gram248_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram248_run16.bind (run row36647Orientation.signs 8 0x72107154708380728742745180417120725470838273749240728742702132707254715470838273))).map Grid.toRows)
private def box36647_14_gram248_run24 : Option (Grid 11) := box36647_14_gram248_run24Rows.map Grid.ofRows
private theorem box36647_14_gram248_run24_eq : (box36647_14_gram248_run16.bind (run row36647Orientation.signs 8 0x72107154708380728742745180417120725470838273749240728742702132707254715470838273)) = box36647_14_gram248_run24 := by decide +kernel

private def box36647_14_gram248_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram248_run24.bind (run row36647Orientation.signs 8 0x721071547083807287427451804171207254708382737492))).map Grid.toRows)
private def box36647_14_gram248_run32 : Option (Grid 11) := box36647_14_gram248_run32Rows.map Grid.ofRows
private theorem box36647_14_gram248_run32_eq : (box36647_14_gram248_run24.bind (run row36647Orientation.signs 8 0x721071547083807287427451804171207254708382737492)) = box36647_14_gram248_run32 := by decide +kernel

private def box36647_14_gram248_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram248_run32.bind (run row36647Orientation.signs 4 0x7210715470838072))).map Grid.toRows)
private def box36647_14_gram248_run40 : Option (Grid 11) := box36647_14_gram248_run40Rows.map Grid.ofRows
private theorem box36647_14_gram248_run40_eq : (box36647_14_gram248_run32.bind (run row36647Orientation.signs 4 0x7210715470838072)) = box36647_14_gram248_run40 := by decide +kernel

private theorem box36647_14_gram248_run : box36647_14_gram247_left.bind (run row36647Orientation.signs 44 0x721071547083807287427451804171207254708382737492407287427021327072547154708382737492874232707254708374928742804182a681a686a492547254405150217495a465a2654265a1652165956461546152) = box36647_14_gram248_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0x721071547083807287427451804171207254708382737492407287427021327072547154708382737492874232707254708374928742804182a681a686a492547254405150217495a465a2654265a1652165956461546152 box36647_14_gram248_run0_eq (run_from_eq row36647Orientation.signs 8 28 0x721071547083807287427451804171207254708382737492407287427021327072547154708382737492874232707254708374928742804182a681a686a492547254405150217495 box36647_14_gram248_run8_eq (run_from_eq row36647Orientation.signs 8 20 0x7210715470838072874274518041712072547083827374924072874270213270725471547083827374928742327072547083749287428041 box36647_14_gram248_run16_eq (run_from_eq row36647Orientation.signs 8 12 0x72107154708380728742745180417120725470838273749240728742702132707254715470838273 box36647_14_gram248_run24_eq (run_from_eq row36647Orientation.signs 8 4 0x721071547083807287427451804171207254708382737492 box36647_14_gram248_run32_eq (box36647_14_gram248_run40_eq)))))

def box36647_14_gram248 : Tree 11 := .close 44 0x721071547083807287427451804171207254708382737492407287427021327072547154708382737492874232707254708374928742804182a681a686a492547254405150217495a465a2654265a1652165956461546152
private theorem box36647_14_gram248_checked : box36647_14_gram248.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram247_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram248_run (by decide +kernel)

private def box36647_14_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram247_right.bind (run row36647Orientation.signs 8 0x4073704374927482438243724072704287324051827032707450873080a9a0985097a0847254905470547083827380737492907240728742706174518041a0215021712082a981a942a6a964986476549254725471542154705470837492a4526052874240518041502182a981a982a642a686a4a96498649254725421547492a452506142a686a4925472549154a45260524051502142a621a67495a465a265a165956461546152a0525021))).map Grid.toRows)
private def box36647_14_gram249_run0 : Option (Grid 11) := box36647_14_gram249_run0Rows.map Grid.ofRows
private theorem box36647_14_gram249_run0_eq : (box36647_14_gram247_right.bind (run row36647Orientation.signs 8 0x4073704374927482438243724072704287324051827032707450873080a9a0985097a0847254905470547083827380737492907240728742706174518041a0215021712082a981a942a6a964986476549254725471542154705470837492a4526052874240518041502182a981a982a642a686a4a96498649254725421547492a452506142a686a4925472549154a45260524051502142a621a67495a465a265a165956461546152a0525021)) = box36647_14_gram249_run0 := by decide +kernel

private def box36647_14_gram249_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram249_run0.bind (run row36647Orientation.signs 8 0x4073704374927482438243724072704287324051827032707450873080a9a0985097a0847254905470547083827380737492907240728742706174518041a0215021712082a981a942a6a964986476549254725471542154705470837492a4526052874240518041502182a981a982a642a686a4a96498649254725421547492a452506142a686a4925472549154a45260524051502142a621a67495))).map Grid.toRows)
private def box36647_14_gram249_run8 : Option (Grid 11) := box36647_14_gram249_run8Rows.map Grid.ofRows
private theorem box36647_14_gram249_run8_eq : (box36647_14_gram249_run0.bind (run row36647Orientation.signs 8 0x4073704374927482438243724072704287324051827032707450873080a9a0985097a0847254905470547083827380737492907240728742706174518041a0215021712082a981a942a6a964986476549254725471542154705470837492a4526052874240518041502182a981a982a642a686a4a96498649254725421547492a452506142a686a4925472549154a45260524051502142a621a67495)) = box36647_14_gram249_run8 := by decide +kernel

private def box36647_14_gram249_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram249_run8.bind (run row36647Orientation.signs 8 0x4073704374927482438243724072704287324051827032707450873080a9a0985097a0847254905470547083827380737492907240728742706174518041a0215021712082a981a942a6a964986476549254725471542154705470837492a4526052874240518041502182a981a982a642a686a4a96498649254725421547492a452506142a686a492547254))).map Grid.toRows)
private def box36647_14_gram249_run16 : Option (Grid 11) := box36647_14_gram249_run16Rows.map Grid.ofRows
private theorem box36647_14_gram249_run16_eq : (box36647_14_gram249_run8.bind (run row36647Orientation.signs 8 0x4073704374927482438243724072704287324051827032707450873080a9a0985097a0847254905470547083827380737492907240728742706174518041a0215021712082a981a942a6a964986476549254725471542154705470837492a4526052874240518041502182a981a982a642a686a4a96498649254725421547492a452506142a686a492547254)) = box36647_14_gram249_run16 := by decide +kernel

private def box36647_14_gram249_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram249_run16.bind (run row36647Orientation.signs 8 0x4073704374927482438243724072704287324051827032707450873080a9a0985097a0847254905470547083827380737492907240728742706174518041a0215021712082a981a942a6a964986476549254725471542154705470837492a4526052874240518041502182a981a982a642a686a4a964986492547254))).map Grid.toRows)
private def box36647_14_gram249_run24 : Option (Grid 11) := box36647_14_gram249_run24Rows.map Grid.ofRows
private theorem box36647_14_gram249_run24_eq : (box36647_14_gram249_run16.bind (run row36647Orientation.signs 8 0x4073704374927482438243724072704287324051827032707450873080a9a0985097a0847254905470547083827380737492907240728742706174518041a0215021712082a981a942a6a964986476549254725471542154705470837492a4526052874240518041502182a981a982a642a686a4a964986492547254)) = box36647_14_gram249_run24 := by decide +kernel

private def box36647_14_gram249_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram249_run24.bind (run row36647Orientation.signs 8 0x4073704374927482438243724072704287324051827032707450873080a9a0985097a0847254905470547083827380737492907240728742706174518041a0215021712082a981a942a6a964986476549254725471542154705470837492a4526052874240518041502182a9))).map Grid.toRows)
private def box36647_14_gram249_run32 : Option (Grid 11) := box36647_14_gram249_run32Rows.map Grid.ofRows
private theorem box36647_14_gram249_run32_eq : (box36647_14_gram249_run24.bind (run row36647Orientation.signs 8 0x4073704374927482438243724072704287324051827032707450873080a9a0985097a0847254905470547083827380737492907240728742706174518041a0215021712082a981a942a6a964986476549254725471542154705470837492a4526052874240518041502182a9)) = box36647_14_gram249_run32 := by decide +kernel

private def box36647_14_gram249_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram249_run32.bind (run row36647Orientation.signs 8 0x4073704374927482438243724072704287324051827032707450873080a9a0985097a0847254905470547083827380737492907240728742706174518041a0215021712082a981a942a6a96498647654925472547154215470547083))).map Grid.toRows)
private def box36647_14_gram249_run40 : Option (Grid 11) := box36647_14_gram249_run40Rows.map Grid.ofRows
private theorem box36647_14_gram249_run40_eq : (box36647_14_gram249_run32.bind (run row36647Orientation.signs 8 0x4073704374927482438243724072704287324051827032707450873080a9a0985097a0847254905470547083827380737492907240728742706174518041a0215021712082a981a942a6a96498647654925472547154215470547083)) = box36647_14_gram249_run40 := by decide +kernel

private def box36647_14_gram249_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram249_run40.bind (run row36647Orientation.signs 8 0x4073704374927482438243724072704287324051827032707450873080a9a0985097a0847254905470547083827380737492907240728742706174518041a0215021712082a981a942a6a964))).map Grid.toRows)
private def box36647_14_gram249_run48 : Option (Grid 11) := box36647_14_gram249_run48Rows.map Grid.ofRows
private theorem box36647_14_gram249_run48_eq : (box36647_14_gram249_run40.bind (run row36647Orientation.signs 8 0x4073704374927482438243724072704287324051827032707450873080a9a0985097a0847254905470547083827380737492907240728742706174518041a0215021712082a981a942a6a964)) = box36647_14_gram249_run48 := by decide +kernel

private def box36647_14_gram249_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram249_run48.bind (run row36647Orientation.signs 8 0x4073704374927482438243724072704287324051827032707450873080a9a0985097a084725490547054708382738073749290724072874270617451))).map Grid.toRows)
private def box36647_14_gram249_run56 : Option (Grid 11) := box36647_14_gram249_run56Rows.map Grid.ofRows
private theorem box36647_14_gram249_run56_eq : (box36647_14_gram249_run48.bind (run row36647Orientation.signs 8 0x4073704374927482438243724072704287324051827032707450873080a9a0985097a084725490547054708382738073749290724072874270617451)) = box36647_14_gram249_run56 := by decide +kernel

private def box36647_14_gram249_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram249_run56.bind (run row36647Orientation.signs 8 0x4073704374927482438243724072704287324051827032707450873080a9a0985097a0847254905470547083))).map Grid.toRows)
private def box36647_14_gram249_run64 : Option (Grid 11) := box36647_14_gram249_run64Rows.map Grid.ofRows
private theorem box36647_14_gram249_run64_eq : (box36647_14_gram249_run56.bind (run row36647Orientation.signs 8 0x4073704374927482438243724072704287324051827032707450873080a9a0985097a0847254905470547083)) = box36647_14_gram249_run64 := by decide +kernel

private def box36647_14_gram249_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram249_run64.bind (run row36647Orientation.signs 8 0x40737043749274824382437240727042873240518270327074508730))).map Grid.toRows)
private def box36647_14_gram249_run72 : Option (Grid 11) := box36647_14_gram249_run72Rows.map Grid.ofRows
private theorem box36647_14_gram249_run72_eq : (box36647_14_gram249_run64.bind (run row36647Orientation.signs 8 0x40737043749274824382437240727042873240518270327074508730)) = box36647_14_gram249_run72 := by decide +kernel

private def box36647_14_gram249_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram249_run72.bind (run row36647Orientation.signs 6 0x407370437492748243824372))).map Grid.toRows)
private def box36647_14_gram249_run80 : Option (Grid 11) := box36647_14_gram249_run80Rows.map Grid.ofRows
private theorem box36647_14_gram249_run80_eq : (box36647_14_gram249_run72.bind (run row36647Orientation.signs 6 0x407370437492748243824372)) = box36647_14_gram249_run80 := by decide +kernel

private theorem box36647_14_gram249_run : box36647_14_gram247_right.bind (run row36647Orientation.signs 86 0x4073704374927482438243724072704287324051827032707450873080a9a0985097a0847254905470547083827380737492907240728742706174518041a0215021712082a981a942a6a964986476549254725471542154705470837492a4526052874240518041502182a981a982a642a686a4a96498649254725421547492a452506142a686a4925472549154a45260524051502142a621a67495a465a265a165956461546152a0525021) = box36647_14_gram249_run80 :=
  run_from_eq row36647Orientation.signs 8 78 0x4073704374927482438243724072704287324051827032707450873080a9a0985097a0847254905470547083827380737492907240728742706174518041a0215021712082a981a942a6a964986476549254725471542154705470837492a4526052874240518041502182a981a982a642a686a4a96498649254725421547492a452506142a686a4925472549154a45260524051502142a621a67495a465a265a165956461546152a0525021 box36647_14_gram249_run0_eq (run_from_eq row36647Orientation.signs 8 70 0x4073704374927482438243724072704287324051827032707450873080a9a0985097a0847254905470547083827380737492907240728742706174518041a0215021712082a981a942a6a964986476549254725471542154705470837492a4526052874240518041502182a981a982a642a686a4a96498649254725421547492a452506142a686a4925472549154a45260524051502142a621a67495 box36647_14_gram249_run8_eq (run_from_eq row36647Orientation.signs 8 62 0x4073704374927482438243724072704287324051827032707450873080a9a0985097a0847254905470547083827380737492907240728742706174518041a0215021712082a981a942a6a964986476549254725471542154705470837492a4526052874240518041502182a981a982a642a686a4a96498649254725421547492a452506142a686a492547254 box36647_14_gram249_run16_eq (run_from_eq row36647Orientation.signs 8 54 0x4073704374927482438243724072704287324051827032707450873080a9a0985097a0847254905470547083827380737492907240728742706174518041a0215021712082a981a942a6a964986476549254725471542154705470837492a4526052874240518041502182a981a982a642a686a4a964986492547254 box36647_14_gram249_run24_eq (run_from_eq row36647Orientation.signs 8 46 0x4073704374927482438243724072704287324051827032707450873080a9a0985097a0847254905470547083827380737492907240728742706174518041a0215021712082a981a942a6a964986476549254725471542154705470837492a4526052874240518041502182a9 box36647_14_gram249_run32_eq (run_from_eq row36647Orientation.signs 8 38 0x4073704374927482438243724072704287324051827032707450873080a9a0985097a0847254905470547083827380737492907240728742706174518041a0215021712082a981a942a6a96498647654925472547154215470547083 box36647_14_gram249_run40_eq (run_from_eq row36647Orientation.signs 8 30 0x4073704374927482438243724072704287324051827032707450873080a9a0985097a0847254905470547083827380737492907240728742706174518041a0215021712082a981a942a6a964 box36647_14_gram249_run48_eq (run_from_eq row36647Orientation.signs 8 22 0x4073704374927482438243724072704287324051827032707450873080a9a0985097a084725490547054708382738073749290724072874270617451 box36647_14_gram249_run56_eq (run_from_eq row36647Orientation.signs 8 14 0x4073704374927482438243724072704287324051827032707450873080a9a0985097a0847254905470547083 box36647_14_gram249_run64_eq (run_from_eq row36647Orientation.signs 8 6 0x40737043749274824382437240727042873240518270327074508730 box36647_14_gram249_run72_eq (box36647_14_gram249_run80_eq))))))))))

def box36647_14_gram249 : Tree 11 := .close 86 0x4073704374927482438243724072704287324051827032707450873080a9a0985097a0847254905470547083827380737492907240728742706174518041a0215021712082a981a942a6a964986476549254725471542154705470837492a4526052874240518041502182a981a982a642a686a4a96498649254725421547492a452506142a686a4925472549154a45260524051502142a621a67495a465a265a165956461546152a0525021
private theorem box36647_14_gram249_checked : box36647_14_gram249.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram247_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram249_run (by decide +kernel)

def box36647_14_gram247 : Tree 11 := .split 2 0x215442a6 5 6 (89710961707705) box36647_14_gram248 box36647_14_gram249
private theorem box36647_14_gram247_checked : box36647_14_gram247.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram239_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram247_run box36647_14_gram247_left_eq box36647_14_gram247_right_eq box36647_14_gram248_checked box36647_14_gram249_checked

def box36647_14_gram239 : Tree 11 := .split 7 0x42512154425121a6426561949154 4 6 (-188337404563329) box36647_14_gram240 box36647_14_gram247
theorem box36647_14_gram239_checked : box36647_14_gram239.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram238_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram239_run box36647_14_gram239_left_eq box36647_14_gram239_right_eq box36647_14_gram240_checked box36647_14_gram247_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
