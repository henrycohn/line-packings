module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.Bounds

/-! # Gram checks for row 27679 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_13_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram266_right.bind (run row27679Orientation.signs 12 0xa1b8a89797419831b184b193819398439143904380434031))).map Grid.toRows)
private def box27679_13_gram274_run0 : Option (Grid 12) := box27679_13_gram274_run0Rows.map Grid.ofRows
private theorem box27679_13_gram274_run0_eq : (box27679_13_gram266_right.bind (run row27679Orientation.signs 12 0xa1b8a89797419831b184b193819398439143904380434031)) = box27679_13_gram274_run0 := by decide +kernel

private theorem box27679_13_gram274_run : box27679_13_gram266_right.bind (run row27679Orientation.signs 12 0xa1b8a89797419831b184b193819398439143904380434031) = box27679_13_gram274_run0 :=
  box27679_13_gram274_run0_eq

private def box27679_13_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram274_run0 0 0 1 7 (-92701416447983) false).map Grid.toRows)
private def box27679_13_gram274_left : Option (Grid 12) := box27679_13_gram274_leftRows.map Grid.ofRows
private theorem box27679_13_gram274_left_eq : splitChild? row27679Orientation.signs box27679_13_gram274_run0 0 0 1 7 (-92701416447983) false = box27679_13_gram274_left := by decide +kernel

private def box27679_13_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram274_run0 0 0 1 7 (-92701416447983) true).map Grid.toRows)
private def box27679_13_gram274_right : Option (Grid 12) := box27679_13_gram274_rightRows.map Grid.ofRows
private theorem box27679_13_gram274_right_eq : splitChild? row27679Orientation.signs box27679_13_gram274_run0 0 0 1 7 (-92701416447983) true = box27679_13_gram274_right := by decide +kernel

private def box27679_13_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram274_left.bind (run row27679Orientation.signs 32 0x75bab571b490b19075bab084b571b490b19075bab084b571b790b490b19075bab0847632b571b790b490b19075ba6397b084b571b790b490b19075bab0847632b571b790b4906397b0847632b4903270b08475a3b7817031b490a397a387b184b084b793847397417341))).map Grid.toRows)
private def box27679_13_gram275_run0 : Option (Grid 12) := box27679_13_gram275_run0Rows.map Grid.ofRows
private theorem box27679_13_gram275_run0_eq : (box27679_13_gram274_left.bind (run row27679Orientation.signs 32 0x75bab571b490b19075bab084b571b490b19075bab084b571b790b490b19075bab0847632b571b790b490b19075ba6397b084b571b790b490b19075bab0847632b571b790b4906397b0847632b4903270b08475a3b7817031b490a397a387b184b084b793847397417341)) = box27679_13_gram275_run0 := by decide +kernel

private def box27679_13_gram275_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram275_run0.bind (run row27679Orientation.signs 21 0x75bab571b490b19075bab084b571b490b19075bab084b571b790b490b19075bab0847632b571b790b490))).map Grid.toRows)
private def box27679_13_gram275_run32 : Option (Grid 12) := box27679_13_gram275_run32Rows.map Grid.ofRows
private theorem box27679_13_gram275_run32_eq : (box27679_13_gram275_run0.bind (run row27679Orientation.signs 21 0x75bab571b490b19075bab084b571b490b19075bab084b571b790b490b19075bab0847632b571b790b490)) = box27679_13_gram275_run32 := by decide +kernel

private theorem box27679_13_gram275_run : box27679_13_gram274_left.bind (run row27679Orientation.signs 53 0x75bab571b490b19075bab084b571b490b19075bab084b571b790b490b19075bab0847632b571b790b490b19075ba6397b084b571b790b490b19075bab0847632b571b790b4906397b0847632b4903270b08475a3b7817031b490a397a387b184b084b793847397417341) = box27679_13_gram275_run32 :=
  run_from_eq row27679Orientation.signs 32 21 0x75bab571b490b19075bab084b571b490b19075bab084b571b790b490b19075bab0847632b571b790b490b19075ba6397b084b571b790b490b19075bab0847632b571b790b4906397b0847632b4903270b08475a3b7817031b490a397a387b184b084b793847397417341 box27679_13_gram275_run0_eq (box27679_13_gram275_run32_eq)

private def box27679_13_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram275_run32 0 0 3 4 (162330584215563) false).map Grid.toRows)
private def box27679_13_gram275_left : Option (Grid 12) := box27679_13_gram275_leftRows.map Grid.ofRows
private theorem box27679_13_gram275_left_eq : splitChild? row27679Orientation.signs box27679_13_gram275_run32 0 0 3 4 (162330584215563) false = box27679_13_gram275_left := by decide +kernel

private def box27679_13_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram275_run32 0 0 3 4 (162330584215563) true).map Grid.toRows)
private def box27679_13_gram275_right : Option (Grid 12) := box27679_13_gram275_rightRows.map Grid.ofRows
private theorem box27679_13_gram275_right_eq : splitChild? row27679Orientation.signs box27679_13_gram275_run32 0 0 3 4 (162330584215563) true = box27679_13_gram275_right := by decide +kernel

private def box27679_13_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram275_left.bind (run row27679Orientation.signs 32 0xb1a7b197b7a5a175b584753285715471537175bab5a785a775965296a89552737632a971b5719571857175ba639775967632b5719571b790b490b190927075ba63977596b0847632b781b57195719741b790b490b1903270974075ba6397b184b08481938473b54391439043804354717341704154314031))).map Grid.toRows)
private def box27679_13_gram276_run0 : Option (Grid 12) := box27679_13_gram276_run0Rows.map Grid.ofRows
private theorem box27679_13_gram276_run0_eq : (box27679_13_gram275_left.bind (run row27679Orientation.signs 32 0xb1a7b197b7a5a175b584753285715471537175bab5a785a775965296a89552737632a971b5719571857175ba639775967632b5719571b790b490b190927075ba63977596b0847632b781b57195719741b790b490b1903270974075ba6397b184b08481938473b54391439043804354717341704154314031)) = box27679_13_gram276_run0 := by decide +kernel

private def box27679_13_gram276_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram276_run0.bind (run row27679Orientation.signs 28 0xb1a7b197b7a5a175b584753285715471537175bab5a785a775965296a89552737632a971b5719571857175ba639775967632b5719571b790))).map Grid.toRows)
private def box27679_13_gram276_run32 : Option (Grid 12) := box27679_13_gram276_run32Rows.map Grid.ofRows
private theorem box27679_13_gram276_run32_eq : (box27679_13_gram276_run0.bind (run row27679Orientation.signs 28 0xb1a7b197b7a5a175b584753285715471537175bab5a785a775965296a89552737632a971b5719571857175ba639775967632b5719571b790)) = box27679_13_gram276_run32 := by decide +kernel

private theorem box27679_13_gram276_run : box27679_13_gram275_left.bind (run row27679Orientation.signs 60 0xb1a7b197b7a5a175b584753285715471537175bab5a785a775965296a89552737632a971b5719571857175ba639775967632b5719571b790b490b190927075ba63977596b0847632b781b57195719741b790b490b1903270974075ba6397b184b08481938473b54391439043804354717341704154314031) = box27679_13_gram276_run32 :=
  run_from_eq row27679Orientation.signs 32 28 0xb1a7b197b7a5a175b584753285715471537175bab5a785a775965296a89552737632a971b5719571857175ba639775967632b5719571b790b490b190927075ba63977596b0847632b781b57195719741b790b490b1903270974075ba6397b184b08481938473b54391439043804354717341704154314031 box27679_13_gram276_run0_eq (box27679_13_gram276_run32_eq)

def box27679_13_gram276 : Tree 12 := .close 60 0xb1a7b197b7a5a175b584753285715471537175bab5a785a775965296a89552737632a971b5719571857175ba639775967632b5719571b790b490b190927075ba63977596b0847632b781b57195719741b790b490b1903270974075ba6397b184b08481938473b54391439043804354717341704154314031
private theorem box27679_13_gram276_checked : box27679_13_gram276.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram275_left = true :=
  Tree.checkToFrom_close_eq box27679_13_gram276_run (by decide +kernel)

private def box27679_13_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram275_right.bind (run row27679Orientation.signs 32 0x3295927532759765926552737632753295715371527175bab5a763977596529621737632b5719571b790b1909270327075ba63977596b0847632b781b571957197417031b790b490b190327075ba6397b184b084819384739843b5439143904380435471734170414031))).map Grid.toRows)
private def box27679_13_gram277_run0 : Option (Grid 12) := box27679_13_gram277_run0Rows.map Grid.ofRows
private theorem box27679_13_gram277_run0_eq : (box27679_13_gram275_right.bind (run row27679Orientation.signs 32 0x3295927532759765926552737632753295715371527175bab5a763977596529621737632b5719571b790b1909270327075ba63977596b0847632b781b571957197417031b790b490b190327075ba6397b184b084819384739843b5439143904380435471734170414031)) = box27679_13_gram277_run0 := by decide +kernel

private def box27679_13_gram277_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram277_run0.bind (run row27679Orientation.signs 21 0x3295927532759765926552737632753295715371527175bab5a763977596529621737632b5719571b790))).map Grid.toRows)
private def box27679_13_gram277_run32 : Option (Grid 12) := box27679_13_gram277_run32Rows.map Grid.ofRows
private theorem box27679_13_gram277_run32_eq : (box27679_13_gram277_run0.bind (run row27679Orientation.signs 21 0x3295927532759765926552737632753295715371527175bab5a763977596529621737632b5719571b790)) = box27679_13_gram277_run32 := by decide +kernel

private theorem box27679_13_gram277_run : box27679_13_gram275_right.bind (run row27679Orientation.signs 53 0x3295927532759765926552737632753295715371527175bab5a763977596529621737632b5719571b790b1909270327075ba63977596b0847632b781b571957197417031b790b490b190327075ba6397b184b084819384739843b5439143904380435471734170414031) = box27679_13_gram277_run32 :=
  run_from_eq row27679Orientation.signs 32 21 0x3295927532759765926552737632753295715371527175bab5a763977596529621737632b5719571b790b1909270327075ba63977596b0847632b781b571957197417031b790b490b190327075ba6397b184b084819384739843b5439143904380435471734170414031 box27679_13_gram277_run0_eq (box27679_13_gram277_run32_eq)

def box27679_13_gram277 : Tree 12 := .close 53 0x3295927532759765926552737632753295715371527175bab5a763977596529621737632b5719571b790b1909270327075ba63977596b0847632b781b571957197417031b790b490b190327075ba6397b184b084819384739843b5439143904380435471734170414031
private theorem box27679_13_gram277_checked : box27679_13_gram277.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram275_right = true :=
  Tree.checkToFrom_close_eq box27679_13_gram277_run (by decide +kernel)

def box27679_13_gram275 : Tree 12 := .split 53 0x75bab571b490b19075bab084b571b490b19075bab084b571b790b490b19075bab0847632b571b790b490b19075ba6397b084b571b790b490b19075bab0847632b571b790b4906397b0847632b4903270b08475a3b7817031b490a397a387b184b084b793847397417341 3 4 (162330584215563) box27679_13_gram276 box27679_13_gram277
private theorem box27679_13_gram275_checked : box27679_13_gram275.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram274_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram275_run box27679_13_gram275_left_eq box27679_13_gram275_right_eq box27679_13_gram276_checked box27679_13_gram277_checked

private def box27679_13_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram274_right.bind (run row27679Orientation.signs 21 0xb4906197a165b084a6737632b49032706197a187b084763270313270a897a397a3878473974173417041))).map Grid.toRows)
private def box27679_13_gram278_run0 : Option (Grid 12) := box27679_13_gram278_run0Rows.map Grid.ofRows
private theorem box27679_13_gram278_run0_eq : (box27679_13_gram274_right.bind (run row27679Orientation.signs 21 0xb4906197a165b084a6737632b49032706197a187b084763270313270a897a397a3878473974173417041)) = box27679_13_gram278_run0 := by decide +kernel

private theorem box27679_13_gram278_run : box27679_13_gram274_right.bind (run row27679Orientation.signs 21 0xb4906197a165b084a6737632b49032706197a187b084763270313270a897a397a3878473974173417041) = box27679_13_gram278_run0 :=
  box27679_13_gram278_run0_eq

private def box27679_13_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram278_run0 0 0 3 4 (162330584215563) false).map Grid.toRows)
private def box27679_13_gram278_left : Option (Grid 12) := box27679_13_gram278_leftRows.map Grid.ofRows
private theorem box27679_13_gram278_left_eq : splitChild? row27679Orientation.signs box27679_13_gram278_run0 0 0 3 4 (162330584215563) false = box27679_13_gram278_left := by decide +kernel

private def box27679_13_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram278_run0 0 0 3 4 (162330584215563) true).map Grid.toRows)
private def box27679_13_gram278_right : Option (Grid 12) := box27679_13_gram278_rightRows.map Grid.ofRows
private theorem box27679_13_gram278_right_eq : splitChild? row27679Orientation.signs box27679_13_gram278_run0 0 0 3 4 (162330584215563) true = box27679_13_gram278_right := by decide +kernel

private def box27679_13_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram278_left.bind (run row27679Orientation.signs 32 0xb0a4b0a1a091a471a9b0b490b190a190a0b9a4b8b1a7a165a673a0737632b091a971a871a371a9b0a3b8b1a763976197a187a087a165b084a673a0737632a871a371b790b490a89763976197a165b084a6737632a3719741b49032706197a387a165b084a67384739143904380437632a371734170414031))).map Grid.toRows)
private def box27679_13_gram279_run0 : Option (Grid 12) := box27679_13_gram279_run0Rows.map Grid.ofRows
private theorem box27679_13_gram279_run0_eq : (box27679_13_gram278_left.bind (run row27679Orientation.signs 32 0xb0a4b0a1a091a471a9b0b490b190a190a0b9a4b8b1a7a165a673a0737632b091a971a871a371a9b0a3b8b1a763976197a187a087a165b084a673a0737632a871a371b790b490a89763976197a165b084a6737632a3719741b49032706197a387a165b084a67384739143904380437632a371734170414031)) = box27679_13_gram279_run0 := by decide +kernel

private def box27679_13_gram279_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram279_run0.bind (run row27679Orientation.signs 28 0xb0a4b0a1a091a471a9b0b490b190a190a0b9a4b8b1a7a165a673a0737632b091a971a871a371a9b0a3b8b1a763976197a187a087a165b084))).map Grid.toRows)
private def box27679_13_gram279_run32 : Option (Grid 12) := box27679_13_gram279_run32Rows.map Grid.ofRows
private theorem box27679_13_gram279_run32_eq : (box27679_13_gram279_run0.bind (run row27679Orientation.signs 28 0xb0a4b0a1a091a471a9b0b490b190a190a0b9a4b8b1a7a165a673a0737632b091a971a871a371a9b0a3b8b1a763976197a187a087a165b084)) = box27679_13_gram279_run32 := by decide +kernel

private theorem box27679_13_gram279_run : box27679_13_gram278_left.bind (run row27679Orientation.signs 60 0xb0a4b0a1a091a471a9b0b490b190a190a0b9a4b8b1a7a165a673a0737632b091a971a871a371a9b0a3b8b1a763976197a187a087a165b084a673a0737632a871a371b790b490a89763976197a165b084a6737632a3719741b49032706197a387a165b084a67384739143904380437632a371734170414031) = box27679_13_gram279_run32 :=
  run_from_eq row27679Orientation.signs 32 28 0xb0a4b0a1a091a471a9b0b490b190a190a0b9a4b8b1a7a165a673a0737632b091a971a871a371a9b0a3b8b1a763976197a187a087a165b084a673a0737632a871a371b790b490a89763976197a165b084a6737632a3719741b49032706197a387a165b084a67384739143904380437632a371734170414031 box27679_13_gram279_run0_eq (box27679_13_gram279_run32_eq)

def box27679_13_gram279 : Tree 12 := .close 60 0xb0a4b0a1a091a471a9b0b490b190a190a0b9a4b8b1a7a165a673a0737632b091a971a871a371a9b0a3b8b1a763976197a187a087a165b084a673a0737632a871a371b790b490a89763976197a165b084a6737632a3719741b49032706197a387a165b084a67384739143904380437632a371734170414031
private theorem box27679_13_gram279_checked : box27679_13_gram279.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram278_left = true :=
  Tree.checkToFrom_close_eq box27679_13_gram279_run (by decide +kernel)

private def box27679_13_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram278_right.bind (run row27679Orientation.signs 32 0xa8b4a871a471b490a4b8a1b8b1a7a165b084a6737632a871a371b790b490b1903270a89763976197a165b084a6737632a37197417031b49032706197a387a165b0848193a67384739843914390438043a371734170414031))).map Grid.toRows)
private def box27679_13_gram280_run0 : Option (Grid 12) := box27679_13_gram280_run0Rows.map Grid.ofRows
private theorem box27679_13_gram280_run0_eq : (box27679_13_gram278_right.bind (run row27679Orientation.signs 32 0xa8b4a871a471b490a4b8a1b8b1a7a165b084a6737632a871a371b790b490b1903270a89763976197a165b084a6737632a37197417031b49032706197a387a165b0848193a67384739843914390438043a371734170414031)) = box27679_13_gram280_run0 := by decide +kernel

private def box27679_13_gram280_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram280_run0.bind (run row27679Orientation.signs 12 0xa8b4a871a471b490a4b8a1b8b1a7a165b084a6737632a871))).map Grid.toRows)
private def box27679_13_gram280_run32 : Option (Grid 12) := box27679_13_gram280_run32Rows.map Grid.ofRows
private theorem box27679_13_gram280_run32_eq : (box27679_13_gram280_run0.bind (run row27679Orientation.signs 12 0xa8b4a871a471b490a4b8a1b8b1a7a165b084a6737632a871)) = box27679_13_gram280_run32 := by decide +kernel

private theorem box27679_13_gram280_run : box27679_13_gram278_right.bind (run row27679Orientation.signs 44 0xa8b4a871a471b490a4b8a1b8b1a7a165b084a6737632a871a371b790b490b1903270a89763976197a165b084a6737632a37197417031b49032706197a387a165b0848193a67384739843914390438043a371734170414031) = box27679_13_gram280_run32 :=
  run_from_eq row27679Orientation.signs 32 12 0xa8b4a871a471b490a4b8a1b8b1a7a165b084a6737632a871a371b790b490b1903270a89763976197a165b084a6737632a37197417031b49032706197a387a165b0848193a67384739843914390438043a371734170414031 box27679_13_gram280_run0_eq (box27679_13_gram280_run32_eq)

def box27679_13_gram280 : Tree 12 := .close 44 0xa8b4a871a471b490a4b8a1b8b1a7a165b084a6737632a871a371b790b490b1903270a89763976197a165b084a6737632a37197417031b49032706197a387a165b0848193a67384739843914390438043a371734170414031
private theorem box27679_13_gram280_checked : box27679_13_gram280.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram278_right = true :=
  Tree.checkToFrom_close_eq box27679_13_gram280_run (by decide +kernel)

def box27679_13_gram278 : Tree 12 := .split 21 0xb4906197a165b084a6737632b49032706197a187b084763270313270a897a397a3878473974173417041 3 4 (162330584215563) box27679_13_gram279 box27679_13_gram280
private theorem box27679_13_gram278_checked : box27679_13_gram278.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram274_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram278_run box27679_13_gram278_left_eq box27679_13_gram278_right_eq box27679_13_gram279_checked box27679_13_gram280_checked

def box27679_13_gram274 : Tree 12 := .split 12 0xa1b8a89797419831b184b193819398439143904380434031 1 7 (-92701416447983) box27679_13_gram275 box27679_13_gram278
theorem box27679_13_gram274_checked : box27679_13_gram274.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram266_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram274_run box27679_13_gram274_left_eq box27679_13_gram274_right_eq box27679_13_gram275_checked box27679_13_gram278_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
