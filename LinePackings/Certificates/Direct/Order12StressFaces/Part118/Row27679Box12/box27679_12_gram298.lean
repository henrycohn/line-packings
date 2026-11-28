module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.Bounds

/-! # Gram checks for row 27679 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_12_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram136_right.bind (run row27679Orientation.signs 4 0xb193918398439143))).map Grid.toRows)
private def box27679_12_gram298_run0 : Option (Grid 12) := box27679_12_gram298_run0Rows.map Grid.ofRows
private theorem box27679_12_gram298_run0_eq : (box27679_12_gram136_right.bind (run row27679Orientation.signs 4 0xb193918398439143)) = box27679_12_gram298_run0 := by decide +kernel

private theorem box27679_12_gram298_run : box27679_12_gram136_right.bind (run row27679Orientation.signs 4 0xb193918398439143) = box27679_12_gram298_run0 :=
  box27679_12_gram298_run0_eq

private def box27679_12_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram298_run0 0 0 1 7 (-62094916287866) false).map Grid.toRows)
private def box27679_12_gram298_left : Option (Grid 12) := box27679_12_gram298_leftRows.map Grid.ofRows
private theorem box27679_12_gram298_left_eq : splitChild? row27679Orientation.signs box27679_12_gram298_run0 0 0 1 7 (-62094916287866) false = box27679_12_gram298_left := by decide +kernel

private def box27679_12_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram298_run0 0 0 1 7 (-62094916287866) true).map Grid.toRows)
private def box27679_12_gram298_right : Option (Grid 12) := box27679_12_gram298_rightRows.map Grid.ofRows
private theorem box27679_12_gram298_right_eq : splitChild? row27679Orientation.signs box27679_12_gram298_run0 0 0 1 7 (-62094916287866) true = box27679_12_gram298_right := by decide +kernel

private theorem box27679_12_gram299_run : box27679_12_gram298_left.bind (run row27679Orientation.signs 0 0x0) = box27679_12_gram298_left :=
  run_from_zero row27679Orientation.signs 0 box27679_12_gram298_left

private def box27679_12_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram298_left 0 0 1 7 (-79848293689570) false).map Grid.toRows)
private def box27679_12_gram299_left : Option (Grid 12) := box27679_12_gram299_leftRows.map Grid.ofRows
private theorem box27679_12_gram299_left_eq : splitChild? row27679Orientation.signs box27679_12_gram298_left 0 0 1 7 (-79848293689570) false = box27679_12_gram299_left := by decide +kernel

private def box27679_12_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram298_left 0 0 1 7 (-79848293689570) true).map Grid.toRows)
private def box27679_12_gram299_right : Option (Grid 12) := box27679_12_gram299_rightRows.map Grid.ofRows
private theorem box27679_12_gram299_right_eq : splitChild? row27679Orientation.signs box27679_12_gram298_left 0 0 1 7 (-79848293689570) true = box27679_12_gram299_right := by decide +kernel

private theorem box27679_12_gram300_run : box27679_12_gram299_left.bind (run row27679Orientation.signs 0 0x0) = box27679_12_gram299_left :=
  run_from_zero row27679Orientation.signs 0 box27679_12_gram299_left

private def box27679_12_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram299_left 0 0 3 4 (175360650359626) false).map Grid.toRows)
private def box27679_12_gram300_left : Option (Grid 12) := box27679_12_gram300_leftRows.map Grid.ofRows
private theorem box27679_12_gram300_left_eq : splitChild? row27679Orientation.signs box27679_12_gram299_left 0 0 3 4 (175360650359626) false = box27679_12_gram300_left := by decide +kernel

private def box27679_12_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram299_left 0 0 3 4 (175360650359626) true).map Grid.toRows)
private def box27679_12_gram300_right : Option (Grid 12) := box27679_12_gram300_rightRows.map Grid.ofRows
private theorem box27679_12_gram300_right_eq : splitChild? row27679Orientation.signs box27679_12_gram299_left 0 0 3 4 (175360650359626) true = box27679_12_gram300_right := by decide +kernel

private def box27679_12_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram300_left.bind (run row27679Orientation.signs 7 0x9831819398439143904380434031))).map Grid.toRows)
private def box27679_12_gram301_run0 : Option (Grid 12) := box27679_12_gram301_run0Rows.map Grid.ofRows
private theorem box27679_12_gram301_run0_eq : (box27679_12_gram300_left.bind (run row27679Orientation.signs 7 0x9831819398439143904380434031)) = box27679_12_gram301_run0 := by decide +kernel

private theorem box27679_12_gram301_run : box27679_12_gram300_left.bind (run row27679Orientation.signs 7 0x9831819398439143904380434031) = box27679_12_gram301_run0 :=
  box27679_12_gram301_run0_eq

private def box27679_12_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram301_run0 0 0 1 7 (-88724982390422) false).map Grid.toRows)
private def box27679_12_gram301_left : Option (Grid 12) := box27679_12_gram301_leftRows.map Grid.ofRows
private theorem box27679_12_gram301_left_eq : splitChild? row27679Orientation.signs box27679_12_gram301_run0 0 0 1 7 (-88724982390422) false = box27679_12_gram301_left := by decide +kernel

private def box27679_12_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram301_run0 0 0 1 7 (-88724982390422) true).map Grid.toRows)
private def box27679_12_gram301_right : Option (Grid 12) := box27679_12_gram301_rightRows.map Grid.ofRows
private theorem box27679_12_gram301_right_eq : splitChild? row27679Orientation.signs box27679_12_gram301_run0 0 0 1 7 (-88724982390422) true = box27679_12_gram301_right := by decide +kernel

private def box27679_12_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram301_left.bind (run row27679Orientation.signs 22 0x75bab781b571b184b781b490b184b0847632b4903270b08475a3a9737031b490a397a387b084847397417341))).map Grid.toRows)
private def box27679_12_gram302_run0 : Option (Grid 12) := box27679_12_gram302_run0Rows.map Grid.ofRows
private theorem box27679_12_gram302_run0_eq : (box27679_12_gram301_left.bind (run row27679Orientation.signs 22 0x75bab781b571b184b781b490b184b0847632b4903270b08475a3a9737031b490a397a387b084847397417341)) = box27679_12_gram302_run0 := by decide +kernel

private theorem box27679_12_gram302_run : box27679_12_gram301_left.bind (run row27679Orientation.signs 22 0x75bab781b571b184b781b490b184b0847632b4903270b08475a3a9737031b490a397a387b084847397417341) = box27679_12_gram302_run0 :=
  box27679_12_gram302_run0_eq

private def box27679_12_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram302_run0 0 0 3 4 (170290721252546) false).map Grid.toRows)
private def box27679_12_gram302_left : Option (Grid 12) := box27679_12_gram302_leftRows.map Grid.ofRows
private theorem box27679_12_gram302_left_eq : splitChild? row27679Orientation.signs box27679_12_gram302_run0 0 0 3 4 (170290721252546) false = box27679_12_gram302_left := by decide +kernel

private def box27679_12_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram302_run0 0 0 3 4 (170290721252546) true).map Grid.toRows)
private def box27679_12_gram302_right : Option (Grid 12) := box27679_12_gram302_rightRows.map Grid.ofRows
private theorem box27679_12_gram302_right_eq : splitChild? row27679Orientation.signs box27679_12_gram302_run0 0 0 3 4 (170290721252546) true = box27679_12_gram302_right := by decide +kernel

private def box27679_12_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram302_left.bind (run row27679Orientation.signs 32 0xb0a4a091a471a9b0b490a190a0b9a4b8a175a965a6737532a091a8719571a3715371a9b075baa3b8b5a75296a175b584b0845273a0737532a871957185715471a3715371b49075ba85a7a187a0875296a895a17552737532b571957185715371a9b075baa087529652737532b781b5719571b19075ba75965296b0845273b781b5719571b490b19075bab084b781b571b490b190927075baa897a097b084b781b57197419731b490b19075bab184b084819384739843914390438043b5714031))).map Grid.toRows)
private def box27679_12_gram303_run0 : Option (Grid 12) := box27679_12_gram303_run0Rows.map Grid.ofRows
private theorem box27679_12_gram303_run0_eq : (box27679_12_gram302_left.bind (run row27679Orientation.signs 32 0xb0a4a091a471a9b0b490a190a0b9a4b8a175a965a6737532a091a8719571a3715371a9b075baa3b8b5a75296a175b584b0845273a0737532a871957185715471a3715371b49075ba85a7a187a0875296a895a17552737532b571957185715371a9b075baa087529652737532b781b5719571b19075ba75965296b0845273b781b5719571b490b19075bab084b781b571b490b190927075baa897a097b084b781b57197419731b490b19075bab184b084819384739843914390438043b5714031)) = box27679_12_gram303_run0 := by decide +kernel

private def box27679_12_gram303_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram303_run0.bind (run row27679Orientation.signs 32 0xb0a4a091a471a9b0b490a190a0b9a4b8a175a965a6737532a091a8719571a3715371a9b075baa3b8b5a75296a175b584b0845273a0737532a871957185715471a3715371b49075ba85a7a187a0875296a895a17552737532b571957185715371a9b075baa087529652737532b781b5719571b19075ba75965296b0845273b781))).map Grid.toRows)
private def box27679_12_gram303_run32 : Option (Grid 12) := box27679_12_gram303_run32Rows.map Grid.ofRows
private theorem box27679_12_gram303_run32_eq : (box27679_12_gram303_run0.bind (run row27679Orientation.signs 32 0xb0a4a091a471a9b0b490a190a0b9a4b8a175a965a6737532a091a8719571a3715371a9b075baa3b8b5a75296a175b584b0845273a0737532a871957185715471a3715371b49075ba85a7a187a0875296a895a17552737532b571957185715371a9b075baa087529652737532b781b5719571b19075ba75965296b0845273b781)) = box27679_12_gram303_run32 := by decide +kernel

private def box27679_12_gram303_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram303_run32.bind (run row27679Orientation.signs 32 0xb0a4a091a471a9b0b490a190a0b9a4b8a175a965a6737532a091a8719571a3715371a9b075baa3b8b5a75296a175b584b0845273a0737532a871957185715471))).map Grid.toRows)
private def box27679_12_gram303_run64 : Option (Grid 12) := box27679_12_gram303_run64Rows.map Grid.ofRows
private theorem box27679_12_gram303_run64_eq : (box27679_12_gram303_run32.bind (run row27679Orientation.signs 32 0xb0a4a091a471a9b0b490a190a0b9a4b8a175a965a6737532a091a8719571a3715371a9b075baa3b8b5a75296a175b584b0845273a0737532a871957185715471)) = box27679_12_gram303_run64 := by decide +kernel

private theorem box27679_12_gram303_run : box27679_12_gram302_left.bind (run row27679Orientation.signs 96 0xb0a4a091a471a9b0b490a190a0b9a4b8a175a965a6737532a091a8719571a3715371a9b075baa3b8b5a75296a175b584b0845273a0737532a871957185715471a3715371b49075ba85a7a187a0875296a895a17552737532b571957185715371a9b075baa087529652737532b781b5719571b19075ba75965296b0845273b781b5719571b490b19075bab084b781b571b490b190927075baa897a097b084b781b57197419731b490b19075bab184b084819384739843914390438043b5714031) = box27679_12_gram303_run64 :=
  run_from_eq row27679Orientation.signs 32 64 0xb0a4a091a471a9b0b490a190a0b9a4b8a175a965a6737532a091a8719571a3715371a9b075baa3b8b5a75296a175b584b0845273a0737532a871957185715471a3715371b49075ba85a7a187a0875296a895a17552737532b571957185715371a9b075baa087529652737532b781b5719571b19075ba75965296b0845273b781b5719571b490b19075bab084b781b571b490b190927075baa897a097b084b781b57197419731b490b19075bab184b084819384739843914390438043b5714031 box27679_12_gram303_run0_eq (run_from_eq row27679Orientation.signs 32 32 0xb0a4a091a471a9b0b490a190a0b9a4b8a175a965a6737532a091a8719571a3715371a9b075baa3b8b5a75296a175b584b0845273a0737532a871957185715471a3715371b49075ba85a7a187a0875296a895a17552737532b571957185715371a9b075baa087529652737532b781b5719571b19075ba75965296b0845273b781 box27679_12_gram303_run32_eq (box27679_12_gram303_run64_eq))

def box27679_12_gram303 : Tree 12 := .close 96 0xb0a4a091a471a9b0b490a190a0b9a4b8a175a965a6737532a091a8719571a3715371a9b075baa3b8b5a75296a175b584b0845273a0737532a871957185715471a3715371b49075ba85a7a187a0875296a895a17552737532b571957185715371a9b075baa087529652737532b781b5719571b19075ba75965296b0845273b781b5719571b490b19075bab084b781b571b490b190927075baa897a097b084b781b57197419731b490b19075bab184b084819384739843914390438043b5714031
private theorem box27679_12_gram303_checked : box27679_12_gram303.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram302_left = true :=
  Tree.checkToFrom_close_eq box27679_12_gram303_run (by decide +kernel)

private def box27679_12_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram302_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_12_gram304_run0 : Option (Grid 12) := box27679_12_gram304_run0Rows.map Grid.ofRows
private theorem box27679_12_gram304_run0_eq : (box27679_12_gram302_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_12_gram304_run0 := by decide +kernel

private theorem box27679_12_gram304_run : box27679_12_gram302_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_12_gram304_run0 :=
  box27679_12_gram304_run0_eq

def box27679_12_gram304 : Tree 12 := .close 1 0x7043
private theorem box27679_12_gram304_checked : box27679_12_gram304.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram302_right = true :=
  Tree.checkToFrom_close_eq box27679_12_gram304_run (by decide +kernel)

def box27679_12_gram302 : Tree 12 := .split 22 0x75bab781b571b184b781b490b184b0847632b4903270b08475a3a9737031b490a397a387b084847397417341 3 4 (170290721252546) box27679_12_gram303 box27679_12_gram304
private theorem box27679_12_gram302_checked : box27679_12_gram302.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram301_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram302_run box27679_12_gram302_left_eq box27679_12_gram302_right_eq box27679_12_gram303_checked box27679_12_gram304_checked

private def box27679_12_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram301_right.bind (run row27679Orientation.signs 32 0x75bab781b571b49075bab184b084b781b571b49075bab184b084b571b49075bab781b571b184b08475637632b781b4903270b184b08475a37031b490a1b8a897a397a387b184b084847397417341))).map Grid.toRows)
private def box27679_12_gram305_run0 : Option (Grid 12) := box27679_12_gram305_run0Rows.map Grid.ofRows
private theorem box27679_12_gram305_run0_eq : (box27679_12_gram301_right.bind (run row27679Orientation.signs 32 0x75bab781b571b49075bab184b084b781b571b49075bab184b084b571b49075bab781b571b184b08475637632b781b4903270b184b08475a37031b490a1b8a897a397a387b184b084847397417341)) = box27679_12_gram305_run0 := by decide +kernel

private def box27679_12_gram305_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram305_run0.bind (run row27679Orientation.signs 7 0x75bab781b571b49075bab184b084))).map Grid.toRows)
private def box27679_12_gram305_run32 : Option (Grid 12) := box27679_12_gram305_run32Rows.map Grid.ofRows
private theorem box27679_12_gram305_run32_eq : (box27679_12_gram305_run0.bind (run row27679Orientation.signs 7 0x75bab781b571b49075bab184b084)) = box27679_12_gram305_run32 := by decide +kernel

private theorem box27679_12_gram305_run : box27679_12_gram301_right.bind (run row27679Orientation.signs 39 0x75bab781b571b49075bab184b084b781b571b49075bab184b084b571b49075bab781b571b184b08475637632b781b4903270b184b08475a37031b490a1b8a897a397a387b184b084847397417341) = box27679_12_gram305_run32 :=
  run_from_eq row27679Orientation.signs 32 7 0x75bab781b571b49075bab184b084b781b571b49075bab184b084b571b49075bab781b571b184b08475637632b781b4903270b184b08475a37031b490a1b8a897a397a387b184b084847397417341 box27679_12_gram305_run0_eq (box27679_12_gram305_run32_eq)

private def box27679_12_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram305_run32 0 0 3 4 (170290721252546) false).map Grid.toRows)
private def box27679_12_gram305_left : Option (Grid 12) := box27679_12_gram305_leftRows.map Grid.ofRows
private theorem box27679_12_gram305_left_eq : splitChild? row27679Orientation.signs box27679_12_gram305_run32 0 0 3 4 (170290721252546) false = box27679_12_gram305_left := by decide +kernel

private def box27679_12_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram305_run32 0 0 3 4 (170290721252546) true).map Grid.toRows)
private def box27679_12_gram305_right : Option (Grid 12) := box27679_12_gram305_rightRows.map Grid.ofRows
private theorem box27679_12_gram305_right_eq : splitChild? row27679Orientation.signs box27679_12_gram305_run32 0 0 3 4 (170290721252546) true = box27679_12_gram305_right := by decide +kernel

private def box27679_12_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram305_left.bind (run row27679Orientation.signs 32 0xa0b9a965a673a0919571a3719761a9b075baa0b9a3b8b5a761a5a175a965b084a174a67376537532b7a1a091a871b5719571a3715371a9b075baa4b8a3b85296a17552737532a871b57195715371a0515041b49075ba5296a165a67352737532b781b57195715471a3715371b19075baa3b85296a165b084a67352737532b781a871b5719571a3715371b490b19075baa3b8a187a08775965296a165b084a6735273b781a871b5719571a371b490b19075baa187a165b084a673b781b571b490b190927075baa8b7a3976197b084b781b57197419731b490b19075bab184b084819384739843914390438043b5714031))).map Grid.toRows)
private def box27679_12_gram306_run0 : Option (Grid 12) := box27679_12_gram306_run0Rows.map Grid.ofRows
private theorem box27679_12_gram306_run0_eq : (box27679_12_gram305_left.bind (run row27679Orientation.signs 32 0xa0b9a965a673a0919571a3719761a9b075baa0b9a3b8b5a761a5a175a965b084a174a67376537532b7a1a091a871b5719571a3715371a9b075baa4b8a3b85296a17552737532a871b57195715371a0515041b49075ba5296a165a67352737532b781b57195715471a3715371b19075baa3b85296a165b084a67352737532b781a871b5719571a3715371b490b19075baa3b8a187a08775965296a165b084a6735273b781a871b5719571a371b490b19075baa187a165b084a673b781b571b490b190927075baa8b7a3976197b084b781b57197419731b490b19075bab184b084819384739843914390438043b5714031)) = box27679_12_gram306_run0 := by decide +kernel

private def box27679_12_gram306_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram306_run0.bind (run row27679Orientation.signs 32 0xa0b9a965a673a0919571a3719761a9b075baa0b9a3b8b5a761a5a175a965b084a174a67376537532b7a1a091a871b5719571a3715371a9b075baa4b8a3b85296a17552737532a871b57195715371a0515041b49075ba5296a165a67352737532b781b57195715471a3715371b19075baa3b85296a165b084a67352737532b781a871b5719571a3715371b490b19075baa3b8a187a08775965296a165b084a6735273b781a871b5719571a371b490b190))).map Grid.toRows)
private def box27679_12_gram306_run32 : Option (Grid 12) := box27679_12_gram306_run32Rows.map Grid.ofRows
private theorem box27679_12_gram306_run32_eq : (box27679_12_gram306_run0.bind (run row27679Orientation.signs 32 0xa0b9a965a673a0919571a3719761a9b075baa0b9a3b8b5a761a5a175a965b084a174a67376537532b7a1a091a871b5719571a3715371a9b075baa4b8a3b85296a17552737532a871b57195715371a0515041b49075ba5296a165a67352737532b781b57195715471a3715371b19075baa3b85296a165b084a67352737532b781a871b5719571a3715371b490b19075baa3b8a187a08775965296a165b084a6735273b781a871b5719571a371b490b190)) = box27679_12_gram306_run32 := by decide +kernel

private def box27679_12_gram306_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram306_run32.bind (run row27679Orientation.signs 32 0xa0b9a965a673a0919571a3719761a9b075baa0b9a3b8b5a761a5a175a965b084a174a67376537532b7a1a091a871b5719571a3715371a9b075baa4b8a3b85296a17552737532a871b57195715371a0515041b49075ba5296a165a67352737532b781b57195715471a3715371b19075ba))).map Grid.toRows)
private def box27679_12_gram306_run64 : Option (Grid 12) := box27679_12_gram306_run64Rows.map Grid.ofRows
private theorem box27679_12_gram306_run64_eq : (box27679_12_gram306_run32.bind (run row27679Orientation.signs 32 0xa0b9a965a673a0919571a3719761a9b075baa0b9a3b8b5a761a5a175a965b084a174a67376537532b7a1a091a871b5719571a3715371a9b075baa4b8a3b85296a17552737532a871b57195715371a0515041b49075ba5296a165a67352737532b781b57195715471a3715371b19075ba)) = box27679_12_gram306_run64 := by decide +kernel

private def box27679_12_gram306_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram306_run64.bind (run row27679Orientation.signs 24 0xa0b9a965a673a0919571a3719761a9b075baa0b9a3b8b5a761a5a175a965b084a174a67376537532b7a1a091a871b571))).map Grid.toRows)
private def box27679_12_gram306_run96 : Option (Grid 12) := box27679_12_gram306_run96Rows.map Grid.ofRows
private theorem box27679_12_gram306_run96_eq : (box27679_12_gram306_run64.bind (run row27679Orientation.signs 24 0xa0b9a965a673a0919571a3719761a9b075baa0b9a3b8b5a761a5a175a965b084a174a67376537532b7a1a091a871b571)) = box27679_12_gram306_run96 := by decide +kernel

private theorem box27679_12_gram306_run : box27679_12_gram305_left.bind (run row27679Orientation.signs 120 0xa0b9a965a673a0919571a3719761a9b075baa0b9a3b8b5a761a5a175a965b084a174a67376537532b7a1a091a871b5719571a3715371a9b075baa4b8a3b85296a17552737532a871b57195715371a0515041b49075ba5296a165a67352737532b781b57195715471a3715371b19075baa3b85296a165b084a67352737532b781a871b5719571a3715371b490b19075baa3b8a187a08775965296a165b084a6735273b781a871b5719571a371b490b19075baa187a165b084a673b781b571b490b190927075baa8b7a3976197b084b781b57197419731b490b19075bab184b084819384739843914390438043b5714031) = box27679_12_gram306_run96 :=
  run_from_eq row27679Orientation.signs 32 88 0xa0b9a965a673a0919571a3719761a9b075baa0b9a3b8b5a761a5a175a965b084a174a67376537532b7a1a091a871b5719571a3715371a9b075baa4b8a3b85296a17552737532a871b57195715371a0515041b49075ba5296a165a67352737532b781b57195715471a3715371b19075baa3b85296a165b084a67352737532b781a871b5719571a3715371b490b19075baa3b8a187a08775965296a165b084a6735273b781a871b5719571a371b490b19075baa187a165b084a673b781b571b490b190927075baa8b7a3976197b084b781b57197419731b490b19075bab184b084819384739843914390438043b5714031 box27679_12_gram306_run0_eq (run_from_eq row27679Orientation.signs 32 56 0xa0b9a965a673a0919571a3719761a9b075baa0b9a3b8b5a761a5a175a965b084a174a67376537532b7a1a091a871b5719571a3715371a9b075baa4b8a3b85296a17552737532a871b57195715371a0515041b49075ba5296a165a67352737532b781b57195715471a3715371b19075baa3b85296a165b084a67352737532b781a871b5719571a3715371b490b19075baa3b8a187a08775965296a165b084a6735273b781a871b5719571a371b490b190 box27679_12_gram306_run32_eq (run_from_eq row27679Orientation.signs 32 24 0xa0b9a965a673a0919571a3719761a9b075baa0b9a3b8b5a761a5a175a965b084a174a67376537532b7a1a091a871b5719571a3715371a9b075baa4b8a3b85296a17552737532a871b57195715371a0515041b49075ba5296a165a67352737532b781b57195715471a3715371b19075ba box27679_12_gram306_run64_eq (box27679_12_gram306_run96_eq)))

def box27679_12_gram306 : Tree 12 := .close 120 0xa0b9a965a673a0919571a3719761a9b075baa0b9a3b8b5a761a5a175a965b084a174a67376537532b7a1a091a871b5719571a3715371a9b075baa4b8a3b85296a17552737532a871b57195715371a0515041b49075ba5296a165a67352737532b781b57195715471a3715371b19075baa3b85296a165b084a67352737532b781a871b5719571a3715371b490b19075baa3b8a187a08775965296a165b084a6735273b781a871b5719571a371b490b19075baa187a165b084a673b781b571b490b190927075baa8b7a3976197b084b781b57197419731b490b19075bab184b084819384739843914390438043b5714031
private theorem box27679_12_gram306_checked : box27679_12_gram306.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram305_left = true :=
  Tree.checkToFrom_close_eq box27679_12_gram306_run (by decide +kernel)

private def box27679_12_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram305_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_12_gram307_run0 : Option (Grid 12) := box27679_12_gram307_run0Rows.map Grid.ofRows
private theorem box27679_12_gram307_run0_eq : (box27679_12_gram305_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_12_gram307_run0 := by decide +kernel

private theorem box27679_12_gram307_run : box27679_12_gram305_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_12_gram307_run0 :=
  box27679_12_gram307_run0_eq

def box27679_12_gram307 : Tree 12 := .close 1 0x7043
private theorem box27679_12_gram307_checked : box27679_12_gram307.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram305_right = true :=
  Tree.checkToFrom_close_eq box27679_12_gram307_run (by decide +kernel)

def box27679_12_gram305 : Tree 12 := .split 39 0x75bab781b571b49075bab184b084b781b571b49075bab184b084b571b49075bab781b571b184b08475637632b781b4903270b184b08475a37031b490a1b8a897a397a387b184b084847397417341 3 4 (170290721252546) box27679_12_gram306 box27679_12_gram307
private theorem box27679_12_gram305_checked : box27679_12_gram305.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram301_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram305_run box27679_12_gram305_left_eq box27679_12_gram305_right_eq box27679_12_gram306_checked box27679_12_gram307_checked

def box27679_12_gram301 : Tree 12 := .split 7 0x9831819398439143904380434031 1 7 (-88724982390422) box27679_12_gram302 box27679_12_gram305
private theorem box27679_12_gram301_checked : box27679_12_gram301.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram300_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram301_run box27679_12_gram301_left_eq box27679_12_gram301_right_eq box27679_12_gram302_checked box27679_12_gram305_checked

private def box27679_12_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram300_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_12_gram308_run0 : Option (Grid 12) := box27679_12_gram308_run0Rows.map Grid.ofRows
private theorem box27679_12_gram308_run0_eq : (box27679_12_gram300_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_12_gram308_run0 := by decide +kernel

private theorem box27679_12_gram308_run : box27679_12_gram300_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_12_gram308_run0 :=
  box27679_12_gram308_run0_eq

def box27679_12_gram308 : Tree 12 := .close 1 0x7043
private theorem box27679_12_gram308_checked : box27679_12_gram308.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram300_right = true :=
  Tree.checkToFrom_close_eq box27679_12_gram308_run (by decide +kernel)

def box27679_12_gram300 : Tree 12 := .split 0 0x0 3 4 (175360650359626) box27679_12_gram301 box27679_12_gram308
private theorem box27679_12_gram300_checked : box27679_12_gram300.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram299_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram300_run box27679_12_gram300_left_eq box27679_12_gram300_right_eq box27679_12_gram301_checked box27679_12_gram308_checked

private def box27679_12_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram299_right.bind (run row27679Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27679_12_gram309_run0 : Option (Grid 12) := box27679_12_gram309_run0Rows.map Grid.ofRows
private theorem box27679_12_gram309_run0_eq : (box27679_12_gram299_right.bind (run row27679Orientation.signs 1 0x7341)) = box27679_12_gram309_run0 := by decide +kernel

private theorem box27679_12_gram309_run : box27679_12_gram299_right.bind (run row27679Orientation.signs 1 0x7341) = box27679_12_gram309_run0 :=
  box27679_12_gram309_run0_eq

private def box27679_12_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram309_run0 0 0 3 4 (174838824980979) false).map Grid.toRows)
private def box27679_12_gram309_left : Option (Grid 12) := box27679_12_gram309_leftRows.map Grid.ofRows
private theorem box27679_12_gram309_left_eq : splitChild? row27679Orientation.signs box27679_12_gram309_run0 0 0 3 4 (174838824980979) false = box27679_12_gram309_left := by decide +kernel

private def box27679_12_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram309_run0 0 0 3 4 (174838824980979) true).map Grid.toRows)
private def box27679_12_gram309_right : Option (Grid 12) := box27679_12_gram309_rightRows.map Grid.ofRows
private theorem box27679_12_gram309_right_eq : splitChild? row27679Orientation.signs box27679_12_gram309_run0 0 0 3 4 (174838824980979) true = box27679_12_gram309_right := by decide +kernel

private def box27679_12_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram309_left.bind (run row27679Orientation.signs 9 0xb184b0848193847398439143904380434031))).map Grid.toRows)
private def box27679_12_gram310_run0 : Option (Grid 12) := box27679_12_gram310_run0Rows.map Grid.ofRows
private theorem box27679_12_gram310_run0_eq : (box27679_12_gram309_left.bind (run row27679Orientation.signs 9 0xb184b0848193847398439143904380434031)) = box27679_12_gram310_run0 := by decide +kernel

private theorem box27679_12_gram310_run : box27679_12_gram309_left.bind (run row27679Orientation.signs 9 0xb184b0848193847398439143904380434031) = box27679_12_gram310_run0 :=
  box27679_12_gram310_run0_eq

private def box27679_12_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram310_run0 0 0 1 7 (-70971604988718) false).map Grid.toRows)
private def box27679_12_gram310_left : Option (Grid 12) := box27679_12_gram310_leftRows.map Grid.ofRows
private theorem box27679_12_gram310_left_eq : splitChild? row27679Orientation.signs box27679_12_gram310_run0 0 0 1 7 (-70971604988718) false = box27679_12_gram310_left := by decide +kernel

private def box27679_12_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram310_run0 0 0 1 7 (-70971604988718) true).map Grid.toRows)
private def box27679_12_gram310_right : Option (Grid 12) := box27679_12_gram310_rightRows.map Grid.ofRows
private theorem box27679_12_gram310_right_eq : splitChild? row27679Orientation.signs box27679_12_gram310_run0 0 0 1 7 (-70971604988718) true = box27679_12_gram310_right := by decide +kernel

private def box27679_12_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram310_left.bind (run row27679Orientation.signs 32 0x7062769161a560946493a673a37163716431a3b861a5a165a673a871a3716371a3b861a5a165a673a871a371a3b8a165a67361737632a871a3713270a187a165a6736173763270313270a3b8a8b7a397b7819741734197317031b190))).map Grid.toRows)
private def box27679_12_gram311_run0 : Option (Grid 12) := box27679_12_gram311_run0Rows.map Grid.ofRows
private theorem box27679_12_gram311_run0_eq : (box27679_12_gram310_left.bind (run row27679Orientation.signs 32 0x7062769161a560946493a673a37163716431a3b861a5a165a673a871a3716371a3b861a5a165a673a871a371a3b8a165a67361737632a871a3713270a187a165a6736173763270313270a3b8a8b7a397b7819741734197317031b190)) = box27679_12_gram311_run0 := by decide +kernel

private def box27679_12_gram311_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram311_run0.bind (run row27679Orientation.signs 14 0x7062769161a560946493a673a37163716431a3b861a5a165a673a871))).map Grid.toRows)
private def box27679_12_gram311_run32 : Option (Grid 12) := box27679_12_gram311_run32Rows.map Grid.ofRows
private theorem box27679_12_gram311_run32_eq : (box27679_12_gram311_run0.bind (run row27679Orientation.signs 14 0x7062769161a560946493a673a37163716431a3b861a5a165a673a871)) = box27679_12_gram311_run32 := by decide +kernel

private theorem box27679_12_gram311_run : box27679_12_gram310_left.bind (run row27679Orientation.signs 46 0x7062769161a560946493a673a37163716431a3b861a5a165a673a871a3716371a3b861a5a165a673a871a371a3b8a165a67361737632a871a3713270a187a165a6736173763270313270a3b8a8b7a397b7819741734197317031b190) = box27679_12_gram311_run32 :=
  run_from_eq row27679Orientation.signs 32 14 0x7062769161a560946493a673a37163716431a3b861a5a165a673a871a3716371a3b861a5a165a673a871a371a3b8a165a67361737632a871a3713270a187a165a6736173763270313270a3b8a8b7a397b7819741734197317031b190 box27679_12_gram311_run0_eq (box27679_12_gram311_run32_eq)

def box27679_12_gram311 : Tree 12 := .close 46 0x7062769161a560946493a673a37163716431a3b861a5a165a673a871a3716371a3b861a5a165a673a871a371a3b8a165a67361737632a871a3713270a187a165a6736173763270313270a3b8a8b7a397b7819741734197317031b190
private theorem box27679_12_gram311_checked : box27679_12_gram311.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram310_left = true :=
  Tree.checkToFrom_close_eq box27679_12_gram311_run (by decide +kernel)

private def box27679_12_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram310_right.bind (run row27679Orientation.signs 21 0x719661a5a6737632a3713270a187a165a6736173763270313270a3b8a8b7a397b7819741734197317031))).map Grid.toRows)
private def box27679_12_gram312_run0 : Option (Grid 12) := box27679_12_gram312_run0Rows.map Grid.ofRows
private theorem box27679_12_gram312_run0_eq : (box27679_12_gram310_right.bind (run row27679Orientation.signs 21 0x719661a5a6737632a3713270a187a165a6736173763270313270a3b8a8b7a397b7819741734197317031)) = box27679_12_gram312_run0 := by decide +kernel

private theorem box27679_12_gram312_run : box27679_12_gram310_right.bind (run row27679Orientation.signs 21 0x719661a5a6737632a3713270a187a165a6736173763270313270a3b8a8b7a397b7819741734197317031) = box27679_12_gram312_run0 :=
  box27679_12_gram312_run0_eq

def box27679_12_gram312 : Tree 12 := .close 21 0x719661a5a6737632a3713270a187a165a6736173763270313270a3b8a8b7a397b7819741734197317031
private theorem box27679_12_gram312_checked : box27679_12_gram312.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram310_right = true :=
  Tree.checkToFrom_close_eq box27679_12_gram312_run (by decide +kernel)

def box27679_12_gram310 : Tree 12 := .split 9 0xb184b0848193847398439143904380434031 1 7 (-70971604988718) box27679_12_gram311 box27679_12_gram312
private theorem box27679_12_gram310_checked : box27679_12_gram310.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram309_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram310_run box27679_12_gram310_left_eq box27679_12_gram310_right_eq box27679_12_gram311_checked box27679_12_gram312_checked

private def box27679_12_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram309_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_12_gram313_run0 : Option (Grid 12) := box27679_12_gram313_run0Rows.map Grid.ofRows
private theorem box27679_12_gram313_run0_eq : (box27679_12_gram309_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_12_gram313_run0 := by decide +kernel

private theorem box27679_12_gram313_run : box27679_12_gram309_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_12_gram313_run0 :=
  box27679_12_gram313_run0_eq

def box27679_12_gram313 : Tree 12 := .close 1 0x7043
private theorem box27679_12_gram313_checked : box27679_12_gram313.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram309_right = true :=
  Tree.checkToFrom_close_eq box27679_12_gram313_run (by decide +kernel)

def box27679_12_gram309 : Tree 12 := .split 1 0x7341 3 4 (174838824980979) box27679_12_gram310 box27679_12_gram313
private theorem box27679_12_gram309_checked : box27679_12_gram309.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram299_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram309_run box27679_12_gram309_left_eq box27679_12_gram309_right_eq box27679_12_gram310_checked box27679_12_gram313_checked

def box27679_12_gram299 : Tree 12 := .split 0 0x0 1 7 (-79848293689570) box27679_12_gram300 box27679_12_gram309
private theorem box27679_12_gram299_checked : box27679_12_gram299.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram298_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram299_run box27679_12_gram299_left_eq box27679_12_gram299_right_eq box27679_12_gram300_checked box27679_12_gram309_checked

private def box27679_12_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram298_right.bind (run row27679Orientation.signs 23 0xa8b77032b7817341703132707194b1849743703243717341327070317194819391839843974391434371b7417341))).map Grid.toRows)
private def box27679_12_gram314_run0 : Option (Grid 12) := box27679_12_gram314_run0Rows.map Grid.ofRows
private theorem box27679_12_gram314_run0_eq : (box27679_12_gram298_right.bind (run row27679Orientation.signs 23 0xa8b77032b7817341703132707194b1849743703243717341327070317194819391839843974391434371b7417341)) = box27679_12_gram314_run0 := by decide +kernel

private theorem box27679_12_gram314_run : box27679_12_gram298_right.bind (run row27679Orientation.signs 23 0xa8b77032b7817341703132707194b1849743703243717341327070317194819391839843974391434371b7417341) = box27679_12_gram314_run0 :=
  box27679_12_gram314_run0_eq

private def box27679_12_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram314_run0 0 0 1 7 (-45126080913248) false).map Grid.toRows)
private def box27679_12_gram314_left : Option (Grid 12) := box27679_12_gram314_leftRows.map Grid.ofRows
private theorem box27679_12_gram314_left_eq : splitChild? row27679Orientation.signs box27679_12_gram314_run0 0 0 1 7 (-45126080913248) false = box27679_12_gram314_left := by decide +kernel

private def box27679_12_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram314_run0 0 0 1 7 (-45126080913248) true).map Grid.toRows)
private def box27679_12_gram314_right : Option (Grid 12) := box27679_12_gram314_rightRows.map Grid.ofRows
private theorem box27679_12_gram314_right_eq : splitChild? row27679Orientation.signs box27679_12_gram314_run0 0 0 1 7 (-45126080913248) true = box27679_12_gram314_right := by decide +kernel

private def box27679_12_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram314_left.bind (run row27679Orientation.signs 32 0x706276a1a671a651603161a5a165a67361737632a3716371a341321061a5a165a673617321737632a471a34121303210a397a17575a32173a471a37197415341703121303210a397a187a1759174217397439143547143719741734132702130))).map Grid.toRows)
private def box27679_12_gram315_run0 : Option (Grid 12) := box27679_12_gram315_run0Rows.map Grid.ofRows
private theorem box27679_12_gram315_run0_eq : (box27679_12_gram314_left.bind (run row27679Orientation.signs 32 0x706276a1a671a651603161a5a165a67361737632a3716371a341321061a5a165a673617321737632a471a34121303210a397a17575a32173a471a37197415341703121303210a397a187a1759174217397439143547143719741734132702130)) = box27679_12_gram315_run0 := by decide +kernel

private def box27679_12_gram315_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram315_run0.bind (run row27679Orientation.signs 16 0x706276a1a671a651603161a5a165a67361737632a3716371a341321061a5a165))).map Grid.toRows)
private def box27679_12_gram315_run32 : Option (Grid 12) := box27679_12_gram315_run32Rows.map Grid.ofRows
private theorem box27679_12_gram315_run32_eq : (box27679_12_gram315_run0.bind (run row27679Orientation.signs 16 0x706276a1a671a651603161a5a165a67361737632a3716371a341321061a5a165)) = box27679_12_gram315_run32 := by decide +kernel

private theorem box27679_12_gram315_run : box27679_12_gram314_left.bind (run row27679Orientation.signs 48 0x706276a1a671a651603161a5a165a67361737632a3716371a341321061a5a165a673617321737632a471a34121303210a397a17575a32173a471a37197415341703121303210a397a187a1759174217397439143547143719741734132702130) = box27679_12_gram315_run32 :=
  run_from_eq row27679Orientation.signs 32 16 0x706276a1a671a651603161a5a165a67361737632a3716371a341321061a5a165a673617321737632a471a34121303210a397a17575a32173a471a37197415341703121303210a397a187a1759174217397439143547143719741734132702130 box27679_12_gram315_run0_eq (box27679_12_gram315_run32_eq)

def box27679_12_gram315 : Tree 12 := .close 48 0x706276a1a671a651603161a5a165a67361737632a3716371a341321061a5a165a673617321737632a471a34121303210a397a17575a32173a471a37197415341703121303210a397a187a1759174217397439143547143719741734132702130
private theorem box27679_12_gram315_checked : box27679_12_gram315.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram314_left = true :=
  Tree.checkToFrom_close_eq box27679_12_gram315_run (by decide +kernel)

private def box27679_12_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram314_right.bind (run row27679Orientation.signs 2 0x80438471))).map Grid.toRows)
private def box27679_12_gram316_run0 : Option (Grid 12) := box27679_12_gram316_run0Rows.map Grid.ofRows
private theorem box27679_12_gram316_run0_eq : (box27679_12_gram314_right.bind (run row27679Orientation.signs 2 0x80438471)) = box27679_12_gram316_run0 := by decide +kernel

private theorem box27679_12_gram316_run : box27679_12_gram314_right.bind (run row27679Orientation.signs 2 0x80438471) = box27679_12_gram316_run0 :=
  box27679_12_gram316_run0_eq

def box27679_12_gram316 : Tree 12 := .close 2 0x80438471
private theorem box27679_12_gram316_checked : box27679_12_gram316.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram314_right = true :=
  Tree.checkToFrom_close_eq box27679_12_gram316_run (by decide +kernel)

def box27679_12_gram314 : Tree 12 := .split 23 0xa8b77032b7817341703132707194b1849743703243717341327070317194819391839843974391434371b7417341 1 7 (-45126080913248) box27679_12_gram315 box27679_12_gram316
private theorem box27679_12_gram314_checked : box27679_12_gram314.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram298_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram314_run box27679_12_gram314_left_eq box27679_12_gram314_right_eq box27679_12_gram315_checked box27679_12_gram316_checked

def box27679_12_gram298 : Tree 12 := .split 4 0xb193918398439143 1 7 (-62094916287866) box27679_12_gram299 box27679_12_gram314
theorem box27679_12_gram298_checked : box27679_12_gram298.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram136_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram298_run box27679_12_gram298_left_eq box27679_12_gram298_right_eq box27679_12_gram299_checked box27679_12_gram314_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
