module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.Bounds

/-! # Gram checks for row 36653 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_14_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram630_right.bind (run row36653Orientation.signs 2 0x60834083))).map Grid.toRows)
private def box36653_14_gram714_run0 : Option (Grid 11) := box36653_14_gram714_run0Rows.map Grid.ofRows
private theorem box36653_14_gram714_run0_eq : (box36653_14_gram630_right.bind (run row36653Orientation.signs 2 0x60834083)) = box36653_14_gram714_run0 := by decide +kernel

private theorem box36653_14_gram714_run : box36653_14_gram630_right.bind (run row36653Orientation.signs 2 0x60834083) = box36653_14_gram714_run0 :=
  box36653_14_gram714_run0_eq

private def box36653_14_gram714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram714_run0 0 0 5 8 (-52726045636846) false).map Grid.toRows)
private def box36653_14_gram714_left : Option (Grid 11) := box36653_14_gram714_leftRows.map Grid.ofRows
private theorem box36653_14_gram714_left_eq : splitChild? row36653Orientation.signs box36653_14_gram714_run0 0 0 5 8 (-52726045636846) false = box36653_14_gram714_left := by decide +kernel

private def box36653_14_gram714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram714_run0 0 0 5 8 (-52726045636846) true).map Grid.toRows)
private def box36653_14_gram714_right : Option (Grid 11) := box36653_14_gram714_rightRows.map Grid.ofRows
private theorem box36653_14_gram714_right_eq : splitChild? row36653Orientation.signs box36653_14_gram714_run0 0 0 5 8 (-52726045636846) true = box36653_14_gram714_right := by decide +kernel

private def box36653_14_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram714_left.bind (run row36653Orientation.signs 2 0x60526580))).map Grid.toRows)
private def box36653_14_gram715_run0 : Option (Grid 11) := box36653_14_gram715_run0Rows.map Grid.ofRows
private theorem box36653_14_gram715_run0_eq : (box36653_14_gram714_left.bind (run row36653Orientation.signs 2 0x60526580)) = box36653_14_gram715_run0 := by decide +kernel

private theorem box36653_14_gram715_run : box36653_14_gram714_left.bind (run row36653Orientation.signs 2 0x60526580) = box36653_14_gram715_run0 :=
  box36653_14_gram715_run0_eq

private def box36653_14_gram715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram715_run0 0 0 0 5 (176009099206376) false).map Grid.toRows)
private def box36653_14_gram715_left : Option (Grid 11) := box36653_14_gram715_leftRows.map Grid.ofRows
private theorem box36653_14_gram715_left_eq : splitChild? row36653Orientation.signs box36653_14_gram715_run0 0 0 0 5 (176009099206376) false = box36653_14_gram715_left := by decide +kernel

private def box36653_14_gram715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram715_run0 0 0 0 5 (176009099206376) true).map Grid.toRows)
private def box36653_14_gram715_right : Option (Grid 11) := box36653_14_gram715_rightRows.map Grid.ofRows
private theorem box36653_14_gram715_right_eq : splitChild? row36653Orientation.signs box36653_14_gram715_run0 0 0 0 5 (176009099206376) true = box36653_14_gram715_right := by decide +kernel

private def box36653_14_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram715_left.bind (run row36653Orientation.signs 8 0x61844083805260524051438082606430813065206120312054106052405132606520408360524380652060522150652053205410))).map Grid.toRows)
private def box36653_14_gram716_run0 : Option (Grid 11) := box36653_14_gram716_run0Rows.map Grid.ofRows
private theorem box36653_14_gram716_run0_eq : (box36653_14_gram715_left.bind (run row36653Orientation.signs 8 0x61844083805260524051438082606430813065206120312054106052405132606520408360524380652060522150652053205410)) = box36653_14_gram716_run0 := by decide +kernel

private def box36653_14_gram716_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram716_run0.bind (run row36653Orientation.signs 8 0x618440838052605240514380826064308130652061203120541060524051326065204083))).map Grid.toRows)
private def box36653_14_gram716_run8 : Option (Grid 11) := box36653_14_gram716_run8Rows.map Grid.ofRows
private theorem box36653_14_gram716_run8_eq : (box36653_14_gram716_run0.bind (run row36653Orientation.signs 8 0x618440838052605240514380826064308130652061203120541060524051326065204083)) = box36653_14_gram716_run8 := by decide +kernel

private def box36653_14_gram716_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram716_run8.bind (run row36653Orientation.signs 8 0x6184408380526052405143808260643081306520))).map Grid.toRows)
private def box36653_14_gram716_run16 : Option (Grid 11) := box36653_14_gram716_run16Rows.map Grid.ofRows
private theorem box36653_14_gram716_run16_eq : (box36653_14_gram716_run8.bind (run row36653Orientation.signs 8 0x6184408380526052405143808260643081306520)) = box36653_14_gram716_run16 := by decide +kernel

private def box36653_14_gram716_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram716_run16.bind (run row36653Orientation.signs 2 0x61844083))).map Grid.toRows)
private def box36653_14_gram716_run24 : Option (Grid 11) := box36653_14_gram716_run24Rows.map Grid.ofRows
private theorem box36653_14_gram716_run24_eq : (box36653_14_gram716_run16.bind (run row36653Orientation.signs 2 0x61844083)) = box36653_14_gram716_run24 := by decide +kernel

private theorem box36653_14_gram716_run : box36653_14_gram715_left.bind (run row36653Orientation.signs 26 0x61844083805260524051438082606430813065206120312054106052405132606520408360524380652060522150652053205410) = box36653_14_gram716_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x61844083805260524051438082606430813065206120312054106052405132606520408360524380652060522150652053205410 box36653_14_gram716_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x618440838052605240514380826064308130652061203120541060524051326065204083 box36653_14_gram716_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x6184408380526052405143808260643081306520 box36653_14_gram716_run16_eq (box36653_14_gram716_run24_eq)))

private def box36653_14_gram716_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram716_run24 0 0 5 8 (-77382656350752) false).map Grid.toRows)
private def box36653_14_gram716_left : Option (Grid 11) := box36653_14_gram716_leftRows.map Grid.ofRows
private theorem box36653_14_gram716_left_eq : splitChild? row36653Orientation.signs box36653_14_gram716_run24 0 0 5 8 (-77382656350752) false = box36653_14_gram716_left := by decide +kernel

private def box36653_14_gram716_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram716_run24 0 0 5 8 (-77382656350752) true).map Grid.toRows)
private def box36653_14_gram716_right : Option (Grid 11) := box36653_14_gram716_rightRows.map Grid.ofRows
private theorem box36653_14_gram716_right_eq : splitChild? row36653Orientation.signs box36653_14_gram716_run24 0 0 5 8 (-77382656350752) true = box36653_14_gram716_right := by decide +kernel

private def box36653_14_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram716_left.bind (run row36653Orientation.signs 8 0x63414360316061206143605240514380316065205410408561848052605265808150))).map Grid.toRows)
private def box36653_14_gram717_run0 : Option (Grid 11) := box36653_14_gram717_run0Rows.map Grid.ofRows
private theorem box36653_14_gram717_run0_eq : (box36653_14_gram716_left.bind (run row36653Orientation.signs 8 0x63414360316061206143605240514380316065205410408561848052605265808150)) = box36653_14_gram717_run0 := by decide +kernel

private def box36653_14_gram717_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram717_run0.bind (run row36653Orientation.signs 8 0x634143603160612061436052405143803160))).map Grid.toRows)
private def box36653_14_gram717_run8 : Option (Grid 11) := box36653_14_gram717_run8Rows.map Grid.ofRows
private theorem box36653_14_gram717_run8_eq : (box36653_14_gram717_run0.bind (run row36653Orientation.signs 8 0x634143603160612061436052405143803160)) = box36653_14_gram717_run8 := by decide +kernel

private def box36653_14_gram717_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram717_run8.bind (run row36653Orientation.signs 1 0x6341))).map Grid.toRows)
private def box36653_14_gram717_run16 : Option (Grid 11) := box36653_14_gram717_run16Rows.map Grid.ofRows
private theorem box36653_14_gram717_run16_eq : (box36653_14_gram717_run8.bind (run row36653Orientation.signs 1 0x6341)) = box36653_14_gram717_run16 := by decide +kernel

private theorem box36653_14_gram717_run : box36653_14_gram716_left.bind (run row36653Orientation.signs 17 0x63414360316061206143605240514380316065205410408561848052605265808150) = box36653_14_gram717_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x63414360316061206143605240514380316065205410408561848052605265808150 box36653_14_gram717_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x634143603160612061436052405143803160 box36653_14_gram717_run8_eq (box36653_14_gram717_run16_eq))

def box36653_14_gram717 : Tree 11 := .close 17 0x63414360316061206143605240514380316065205410408561848052605265808150
private theorem box36653_14_gram717_checked : box36653_14_gram717.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram716_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram717_run (by decide +kernel)

private theorem box36653_14_gram718_run : box36653_14_gram716_right.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram716_right :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram716_right

private def box36653_14_gram718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram716_right 0 0 0 8 (175898556041540) false).map Grid.toRows)
private def box36653_14_gram718_left : Option (Grid 11) := box36653_14_gram718_leftRows.map Grid.ofRows
private theorem box36653_14_gram718_left_eq : splitChild? row36653Orientation.signs box36653_14_gram716_right 0 0 0 8 (175898556041540) false = box36653_14_gram718_left := by decide +kernel

private def box36653_14_gram718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram716_right 0 0 0 8 (175898556041540) true).map Grid.toRows)
private def box36653_14_gram718_right : Option (Grid 11) := box36653_14_gram718_rightRows.map Grid.ofRows
private theorem box36653_14_gram718_right_eq : splitChild? row36653Orientation.signs box36653_14_gram716_right 0 0 0 8 (175898556041540) true = box36653_14_gram718_right := by decide +kernel

private def box36653_14_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram718_left.bind (run row36653Orientation.signs 8 0x605454634063645365435062605240516531543153604360316065206120651053a8a3546143605240515431438053603160651053a8a384408361436431438031808150))).map Grid.toRows)
private def box36653_14_gram719_run0 : Option (Grid 11) := box36653_14_gram719_run0Rows.map Grid.ofRows
private theorem box36653_14_gram719_run0_eq : (box36653_14_gram718_left.bind (run row36653Orientation.signs 8 0x605454634063645365435062605240516531543153604360316065206120651053a8a3546143605240515431438053603160651053a8a384408361436431438031808150)) = box36653_14_gram719_run0 := by decide +kernel

private def box36653_14_gram719_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram719_run0.bind (run row36653Orientation.signs 8 0x605454634063645365435062605240516531543153604360316065206120651053a8a35461436052405154314380536031606510))).map Grid.toRows)
private def box36653_14_gram719_run8 : Option (Grid 11) := box36653_14_gram719_run8Rows.map Grid.ofRows
private theorem box36653_14_gram719_run8_eq : (box36653_14_gram719_run0.bind (run row36653Orientation.signs 8 0x605454634063645365435062605240516531543153604360316065206120651053a8a35461436052405154314380536031606510)) = box36653_14_gram719_run8 := by decide +kernel

private def box36653_14_gram719_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram719_run8.bind (run row36653Orientation.signs 8 0x605454634063645365435062605240516531543153604360316065206120651053a8a354))).map Grid.toRows)
private def box36653_14_gram719_run16 : Option (Grid 11) := box36653_14_gram719_run16Rows.map Grid.ofRows
private theorem box36653_14_gram719_run16_eq : (box36653_14_gram719_run8.bind (run row36653Orientation.signs 8 0x605454634063645365435062605240516531543153604360316065206120651053a8a354)) = box36653_14_gram719_run16 := by decide +kernel

private def box36653_14_gram719_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram719_run16.bind (run row36653Orientation.signs 8 0x6054546340636453654350626052405165315431))).map Grid.toRows)
private def box36653_14_gram719_run24 : Option (Grid 11) := box36653_14_gram719_run24Rows.map Grid.ofRows
private theorem box36653_14_gram719_run24_eq : (box36653_14_gram719_run16.bind (run row36653Orientation.signs 8 0x6054546340636453654350626052405165315431)) = box36653_14_gram719_run24 := by decide +kernel

private def box36653_14_gram719_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram719_run24.bind (run row36653Orientation.signs 2 0x60545463))).map Grid.toRows)
private def box36653_14_gram719_run32 : Option (Grid 11) := box36653_14_gram719_run32Rows.map Grid.ofRows
private theorem box36653_14_gram719_run32_eq : (box36653_14_gram719_run24.bind (run row36653Orientation.signs 2 0x60545463)) = box36653_14_gram719_run32 := by decide +kernel

private theorem box36653_14_gram719_run : box36653_14_gram718_left.bind (run row36653Orientation.signs 34 0x605454634063645365435062605240516531543153604360316065206120651053a8a3546143605240515431438053603160651053a8a384408361436431438031808150) = box36653_14_gram719_run32 :=
  run_from_eq row36653Orientation.signs 8 26 0x605454634063645365435062605240516531543153604360316065206120651053a8a3546143605240515431438053603160651053a8a384408361436431438031808150 box36653_14_gram719_run0_eq (run_from_eq row36653Orientation.signs 8 18 0x605454634063645365435062605240516531543153604360316065206120651053a8a35461436052405154314380536031606510 box36653_14_gram719_run8_eq (run_from_eq row36653Orientation.signs 8 10 0x605454634063645365435062605240516531543153604360316065206120651053a8a354 box36653_14_gram719_run16_eq (run_from_eq row36653Orientation.signs 8 2 0x6054546340636453654350626052405165315431 box36653_14_gram719_run24_eq (box36653_14_gram719_run32_eq))))

def box36653_14_gram719 : Tree 11 := .close 34 0x605454634063645365435062605240516531543153604360316065206120651053a8a3546143605240515431438053603160651053a8a384408361436431438031808150
private theorem box36653_14_gram719_checked : box36653_14_gram719.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram718_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram719_run (by decide +kernel)

private def box36653_14_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram718_right.bind (run row36653Orientation.signs 8 0x60416120641040856184605264316580318081508130))).map Grid.toRows)
private def box36653_14_gram720_run0 : Option (Grid 11) := box36653_14_gram720_run0Rows.map Grid.ofRows
private theorem box36653_14_gram720_run0_eq : (box36653_14_gram718_right.bind (run row36653Orientation.signs 8 0x60416120641040856184605264316580318081508130)) = box36653_14_gram720_run0 := by decide +kernel

private def box36653_14_gram720_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram720_run0.bind (run row36653Orientation.signs 3 0x604161206410))).map Grid.toRows)
private def box36653_14_gram720_run8 : Option (Grid 11) := box36653_14_gram720_run8Rows.map Grid.ofRows
private theorem box36653_14_gram720_run8_eq : (box36653_14_gram720_run0.bind (run row36653Orientation.signs 3 0x604161206410)) = box36653_14_gram720_run8 := by decide +kernel

private theorem box36653_14_gram720_run : box36653_14_gram718_right.bind (run row36653Orientation.signs 11 0x60416120641040856184605264316580318081508130) = box36653_14_gram720_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x60416120641040856184605264316580318081508130 box36653_14_gram720_run0_eq (box36653_14_gram720_run8_eq)

def box36653_14_gram720 : Tree 11 := .close 11 0x60416120641040856184605264316580318081508130
private theorem box36653_14_gram720_checked : box36653_14_gram720.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram718_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram720_run (by decide +kernel)

def box36653_14_gram718 : Tree 11 := .split 0 0x0 0 8 (175898556041540) box36653_14_gram719 box36653_14_gram720
private theorem box36653_14_gram718_checked : box36653_14_gram718.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram716_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram718_run box36653_14_gram718_left_eq box36653_14_gram718_right_eq box36653_14_gram719_checked box36653_14_gram720_checked

def box36653_14_gram716 : Tree 11 := .split 26 0x61844083805260524051438082606430813065206120312054106052405132606520408360524380652060522150652053205410 5 8 (-77382656350752) box36653_14_gram717 box36653_14_gram718
private theorem box36653_14_gram716_checked : box36653_14_gram716.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram715_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram716_run box36653_14_gram716_left_eq box36653_14_gram716_right_eq box36653_14_gram717_checked box36653_14_gram718_checked

private def box36653_14_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram715_right.bind (run row36653Orientation.signs 8 0x504154866485645343805360652054104085605240516580652053205410))).map Grid.toRows)
private def box36653_14_gram721_run0 : Option (Grid 11) := box36653_14_gram721_run0Rows.map Grid.ofRows
private theorem box36653_14_gram721_run0_eq : (box36653_14_gram715_right.bind (run row36653Orientation.signs 8 0x504154866485645343805360652054104085605240516580652053205410)) = box36653_14_gram721_run0 := by decide +kernel

private def box36653_14_gram721_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram721_run0.bind (run row36653Orientation.signs 7 0x5041548664856453438053606520))).map Grid.toRows)
private def box36653_14_gram721_run8 : Option (Grid 11) := box36653_14_gram721_run8Rows.map Grid.ofRows
private theorem box36653_14_gram721_run8_eq : (box36653_14_gram721_run0.bind (run row36653Orientation.signs 7 0x5041548664856453438053606520)) = box36653_14_gram721_run8 := by decide +kernel

private theorem box36653_14_gram721_run : box36653_14_gram715_right.bind (run row36653Orientation.signs 15 0x504154866485645343805360652054104085605240516580652053205410) = box36653_14_gram721_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x504154866485645343805360652054104085605240516580652053205410 box36653_14_gram721_run0_eq (box36653_14_gram721_run8_eq)

def box36653_14_gram721 : Tree 11 := .close 15 0x504154866485645343805360652054104085605240516580652053205410
private theorem box36653_14_gram721_checked : box36653_14_gram721.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram715_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram721_run (by decide +kernel)

def box36653_14_gram715 : Tree 11 := .split 2 0x60526580 0 5 (176009099206376) box36653_14_gram716 box36653_14_gram721
private theorem box36653_14_gram715_checked : box36653_14_gram715.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram714_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram715_run box36653_14_gram715_left_eq box36653_14_gram715_right_eq box36653_14_gram716_checked box36653_14_gram721_checked

private theorem box36653_14_gram722_run : box36653_14_gram714_right.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram714_right :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram714_right

private def box36653_14_gram722_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram714_right 0 0 0 5 (176009099206376) false).map Grid.toRows)
private def box36653_14_gram722_left : Option (Grid 11) := box36653_14_gram722_leftRows.map Grid.ofRows
private theorem box36653_14_gram722_left_eq : splitChild? row36653Orientation.signs box36653_14_gram714_right 0 0 0 5 (176009099206376) false = box36653_14_gram722_left := by decide +kernel

private def box36653_14_gram722_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram714_right 0 0 0 5 (176009099206376) true).map Grid.toRows)
private def box36653_14_gram722_right : Option (Grid 11) := box36653_14_gram722_rightRows.map Grid.ofRows
private theorem box36653_14_gram722_right_eq : splitChild? row36653Orientation.signs box36653_14_gram714_right 0 0 0 5 (176009099206376) true = box36653_14_gram722_right := by decide +kernel

private def box36653_14_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram722_left.bind (run row36653Orientation.signs 5 0x61203120405121505410))).map Grid.toRows)
private def box36653_14_gram723_run0 : Option (Grid 11) := box36653_14_gram723_run0Rows.map Grid.ofRows
private theorem box36653_14_gram723_run0_eq : (box36653_14_gram722_left.bind (run row36653Orientation.signs 5 0x61203120405121505410)) = box36653_14_gram723_run0 := by decide +kernel

private theorem box36653_14_gram723_run : box36653_14_gram722_left.bind (run row36653Orientation.signs 5 0x61203120405121505410) = box36653_14_gram723_run0 :=
  box36653_14_gram723_run0_eq

private def box36653_14_gram723_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram723_run0 0 0 0 8 (176009099206376) false).map Grid.toRows)
private def box36653_14_gram723_left : Option (Grid 11) := box36653_14_gram723_leftRows.map Grid.ofRows
private theorem box36653_14_gram723_left_eq : splitChild? row36653Orientation.signs box36653_14_gram723_run0 0 0 0 8 (176009099206376) false = box36653_14_gram723_left := by decide +kernel

private def box36653_14_gram723_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram723_run0 0 0 0 8 (176009099206376) true).map Grid.toRows)
private def box36653_14_gram723_right : Option (Grid 11) := box36653_14_gram723_rightRows.map Grid.ofRows
private theorem box36653_14_gram723_right_eq : splitChild? row36653Orientation.signs box36653_14_gram723_run0 0 0 0 8 (176009099206376) true = box36653_14_gram723_right := by decide +kernel

private def box36653_14_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram723_left.bind (run row36653Orientation.signs 8 0x6520651061436052438031606520651040636143605231606520651060526584643143806510614340515410618464314380618440836582643143808230618464834083438031808130))).map Grid.toRows)
private def box36653_14_gram724_run0 : Option (Grid 11) := box36653_14_gram724_run0Rows.map Grid.ofRows
private theorem box36653_14_gram724_run0_eq : (box36653_14_gram723_left.bind (run row36653Orientation.signs 8 0x6520651061436052438031606520651040636143605231606520651060526584643143806510614340515410618464314380618440836582643143808230618464834083438031808130)) = box36653_14_gram724_run0 := by decide +kernel

private def box36653_14_gram724_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram724_run0.bind (run row36653Orientation.signs 8 0x65206510614360524380316065206510406361436052316065206510605265846431438065106143405154106184643143806184408365826431))).map Grid.toRows)
private def box36653_14_gram724_run8 : Option (Grid 11) := box36653_14_gram724_run8Rows.map Grid.ofRows
private theorem box36653_14_gram724_run8_eq : (box36653_14_gram724_run0.bind (run row36653Orientation.signs 8 0x65206510614360524380316065206510406361436052316065206510605265846431438065106143405154106184643143806184408365826431)) = box36653_14_gram724_run8 := by decide +kernel

private def box36653_14_gram724_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram724_run8.bind (run row36653Orientation.signs 8 0x652065106143605243803160652065104063614360523160652065106052658464314380651061434051))).map Grid.toRows)
private def box36653_14_gram724_run16 : Option (Grid 11) := box36653_14_gram724_run16Rows.map Grid.ofRows
private theorem box36653_14_gram724_run16_eq : (box36653_14_gram724_run8.bind (run row36653Orientation.signs 8 0x652065106143605243803160652065104063614360523160652065106052658464314380651061434051)) = box36653_14_gram724_run16 := by decide +kernel

private def box36653_14_gram724_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram724_run16.bind (run row36653Orientation.signs 8 0x6520651061436052438031606520651040636143605231606520))).map Grid.toRows)
private def box36653_14_gram724_run24 : Option (Grid 11) := box36653_14_gram724_run24Rows.map Grid.ofRows
private theorem box36653_14_gram724_run24_eq : (box36653_14_gram724_run16.bind (run row36653Orientation.signs 8 0x6520651061436052438031606520651040636143605231606520)) = box36653_14_gram724_run24 := by decide +kernel

private def box36653_14_gram724_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram724_run24.bind (run row36653Orientation.signs 5 0x65206510614360524380))).map Grid.toRows)
private def box36653_14_gram724_run32 : Option (Grid 11) := box36653_14_gram724_run32Rows.map Grid.ofRows
private theorem box36653_14_gram724_run32_eq : (box36653_14_gram724_run24.bind (run row36653Orientation.signs 5 0x65206510614360524380)) = box36653_14_gram724_run32 := by decide +kernel

private theorem box36653_14_gram724_run : box36653_14_gram723_left.bind (run row36653Orientation.signs 37 0x6520651061436052438031606520651040636143605231606520651060526584643143806510614340515410618464314380618440836582643143808230618464834083438031808130) = box36653_14_gram724_run32 :=
  run_from_eq row36653Orientation.signs 8 29 0x6520651061436052438031606520651040636143605231606520651060526584643143806510614340515410618464314380618440836582643143808230618464834083438031808130 box36653_14_gram724_run0_eq (run_from_eq row36653Orientation.signs 8 21 0x65206510614360524380316065206510406361436052316065206510605265846431438065106143405154106184643143806184408365826431 box36653_14_gram724_run8_eq (run_from_eq row36653Orientation.signs 8 13 0x652065106143605243803160652065104063614360523160652065106052658464314380651061434051 box36653_14_gram724_run16_eq (run_from_eq row36653Orientation.signs 8 5 0x6520651061436052438031606520651040636143605231606520 box36653_14_gram724_run24_eq (box36653_14_gram724_run32_eq))))

def box36653_14_gram724 : Tree 11 := .close 37 0x6520651061436052438031606520651040636143605231606520651060526584643143806510614340515410618464314380618440836582643143808230618464834083438031808130
private theorem box36653_14_gram724_checked : box36653_14_gram724.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram723_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram724_run (by decide +kernel)

private def box36653_14_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram723_right.bind (run row36653Orientation.signs 8 0x605454634063506260524051643154313160652053206510438553a461436052326143805360316054106584a3544083614360524051643143806520532061205410321061846483608340836580438031808130))).map Grid.toRows)
private def box36653_14_gram725_run0 : Option (Grid 11) := box36653_14_gram725_run0Rows.map Grid.ofRows
private theorem box36653_14_gram725_run0_eq : (box36653_14_gram723_right.bind (run row36653Orientation.signs 8 0x605454634063506260524051643154313160652053206510438553a461436052326143805360316054106584a3544083614360524051643143806520532061205410321061846483608340836580438031808130)) = box36653_14_gram725_run0 := by decide +kernel

private def box36653_14_gram725_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram725_run0.bind (run row36653Orientation.signs 8 0x605454634063506260524051643154313160652053206510438553a461436052326143805360316054106584a35440836143605240516431438065205320612054103210))).map Grid.toRows)
private def box36653_14_gram725_run8 : Option (Grid 11) := box36653_14_gram725_run8Rows.map Grid.ofRows
private theorem box36653_14_gram725_run8_eq : (box36653_14_gram725_run0.bind (run row36653Orientation.signs 8 0x605454634063506260524051643154313160652053206510438553a461436052326143805360316054106584a35440836143605240516431438065205320612054103210)) = box36653_14_gram725_run8 := by decide +kernel

private def box36653_14_gram725_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram725_run8.bind (run row36653Orientation.signs 8 0x605454634063506260524051643154313160652053206510438553a461436052326143805360316054106584a354408361436052))).map Grid.toRows)
private def box36653_14_gram725_run16 : Option (Grid 11) := box36653_14_gram725_run16Rows.map Grid.ofRows
private theorem box36653_14_gram725_run16_eq : (box36653_14_gram725_run8.bind (run row36653Orientation.signs 8 0x605454634063506260524051643154313160652053206510438553a461436052326143805360316054106584a354408361436052)) = box36653_14_gram725_run16 := by decide +kernel

private def box36653_14_gram725_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram725_run16.bind (run row36653Orientation.signs 8 0x605454634063506260524051643154313160652053206510438553a46143605232614380))).map Grid.toRows)
private def box36653_14_gram725_run24 : Option (Grid 11) := box36653_14_gram725_run24Rows.map Grid.ofRows
private theorem box36653_14_gram725_run24_eq : (box36653_14_gram725_run16.bind (run row36653Orientation.signs 8 0x605454634063506260524051643154313160652053206510438553a46143605232614380)) = box36653_14_gram725_run24 := by decide +kernel

private def box36653_14_gram725_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram725_run24.bind (run row36653Orientation.signs 8 0x6054546340635062605240516431543131606520))).map Grid.toRows)
private def box36653_14_gram725_run32 : Option (Grid 11) := box36653_14_gram725_run32Rows.map Grid.ofRows
private theorem box36653_14_gram725_run32_eq : (box36653_14_gram725_run24.bind (run row36653Orientation.signs 8 0x6054546340635062605240516431543131606520)) = box36653_14_gram725_run32 := by decide +kernel

private def box36653_14_gram725_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram725_run32.bind (run row36653Orientation.signs 2 0x60545463))).map Grid.toRows)
private def box36653_14_gram725_run40 : Option (Grid 11) := box36653_14_gram725_run40Rows.map Grid.ofRows
private theorem box36653_14_gram725_run40_eq : (box36653_14_gram725_run32.bind (run row36653Orientation.signs 2 0x60545463)) = box36653_14_gram725_run40 := by decide +kernel

private theorem box36653_14_gram725_run : box36653_14_gram723_right.bind (run row36653Orientation.signs 42 0x605454634063506260524051643154313160652053206510438553a461436052326143805360316054106584a3544083614360524051643143806520532061205410321061846483608340836580438031808130) = box36653_14_gram725_run40 :=
  run_from_eq row36653Orientation.signs 8 34 0x605454634063506260524051643154313160652053206510438553a461436052326143805360316054106584a3544083614360524051643143806520532061205410321061846483608340836580438031808130 box36653_14_gram725_run0_eq (run_from_eq row36653Orientation.signs 8 26 0x605454634063506260524051643154313160652053206510438553a461436052326143805360316054106584a35440836143605240516431438065205320612054103210 box36653_14_gram725_run8_eq (run_from_eq row36653Orientation.signs 8 18 0x605454634063506260524051643154313160652053206510438553a461436052326143805360316054106584a354408361436052 box36653_14_gram725_run16_eq (run_from_eq row36653Orientation.signs 8 10 0x605454634063506260524051643154313160652053206510438553a46143605232614380 box36653_14_gram725_run24_eq (run_from_eq row36653Orientation.signs 8 2 0x6054546340635062605240516431543131606520 box36653_14_gram725_run32_eq (box36653_14_gram725_run40_eq)))))

def box36653_14_gram725 : Tree 11 := .close 42 0x605454634063506260524051643154313160652053206510438553a461436052326143805360316054106584a3544083614360524051643143806520532061205410321061846483608340836580438031808130
private theorem box36653_14_gram725_checked : box36653_14_gram725.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram723_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram725_run (by decide +kernel)

def box36653_14_gram723 : Tree 11 := .split 5 0x61203120405121505410 0 8 (176009099206376) box36653_14_gram724 box36653_14_gram725
private theorem box36653_14_gram723_checked : box36653_14_gram723.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram722_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram723_run box36653_14_gram723_left_eq box36653_14_gram723_right_eq box36653_14_gram724_checked box36653_14_gram725_checked

private def box36653_14_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram722_right.bind (run row36653Orientation.signs 5 0x61203120405121505410))).map Grid.toRows)
private def box36653_14_gram726_run0 : Option (Grid 11) := box36653_14_gram726_run0Rows.map Grid.ofRows
private theorem box36653_14_gram726_run0_eq : (box36653_14_gram722_right.bind (run row36653Orientation.signs 5 0x61203120405121505410)) = box36653_14_gram726_run0 := by decide +kernel

private theorem box36653_14_gram726_run : box36653_14_gram722_right.bind (run row36653Orientation.signs 5 0x61203120405121505410) = box36653_14_gram726_run0 :=
  box36653_14_gram726_run0_eq

private def box36653_14_gram726_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram726_run0 0 0 0 8 (176009099206376) false).map Grid.toRows)
private def box36653_14_gram726_left : Option (Grid 11) := box36653_14_gram726_leftRows.map Grid.ofRows
private theorem box36653_14_gram726_left_eq : splitChild? row36653Orientation.signs box36653_14_gram726_run0 0 0 0 8 (176009099206376) false = box36653_14_gram726_left := by decide +kernel

private def box36653_14_gram726_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram726_run0 0 0 0 8 (176009099206376) true).map Grid.toRows)
private def box36653_14_gram726_right : Option (Grid 11) := box36653_14_gram726_rightRows.map Grid.ofRows
private theorem box36653_14_gram726_right_eq : splitChild? row36653Orientation.signs box36653_14_gram726_run0 0 0 0 8 (176009099206376) true = box36653_14_gram726_right := by decide +kernel

private def box36653_14_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram726_left.bind (run row36653Orientation.signs 8 0x5041548640636052652065106143605265206584643143805410618464834083438031808130))).map Grid.toRows)
private def box36653_14_gram727_run0 : Option (Grid 11) := box36653_14_gram727_run0Rows.map Grid.ofRows
private theorem box36653_14_gram727_run0_eq : (box36653_14_gram726_left.bind (run row36653Orientation.signs 8 0x5041548640636052652065106143605265206584643143805410618464834083438031808130)) = box36653_14_gram727_run0 := by decide +kernel

private def box36653_14_gram727_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram727_run0.bind (run row36653Orientation.signs 8 0x50415486406360526520651061436052652065846431))).map Grid.toRows)
private def box36653_14_gram727_run8 : Option (Grid 11) := box36653_14_gram727_run8Rows.map Grid.ofRows
private theorem box36653_14_gram727_run8_eq : (box36653_14_gram727_run0.bind (run row36653Orientation.signs 8 0x50415486406360526520651061436052652065846431)) = box36653_14_gram727_run8 := by decide +kernel

private def box36653_14_gram727_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram727_run8.bind (run row36653Orientation.signs 3 0x504154864063))).map Grid.toRows)
private def box36653_14_gram727_run16 : Option (Grid 11) := box36653_14_gram727_run16Rows.map Grid.ofRows
private theorem box36653_14_gram727_run16_eq : (box36653_14_gram727_run8.bind (run row36653Orientation.signs 3 0x504154864063)) = box36653_14_gram727_run16 := by decide +kernel

private theorem box36653_14_gram727_run : box36653_14_gram726_left.bind (run row36653Orientation.signs 19 0x5041548640636052652065106143605265206584643143805410618464834083438031808130) = box36653_14_gram727_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x5041548640636052652065106143605265206584643143805410618464834083438031808130 box36653_14_gram727_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x50415486406360526520651061436052652065846431 box36653_14_gram727_run8_eq (box36653_14_gram727_run16_eq))

def box36653_14_gram727 : Tree 11 := .close 19 0x5041548640636052652065106143605265206584643143805410618464834083438031808130
private theorem box36653_14_gram727_checked : box36653_14_gram727.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram726_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram727_run (by decide +kernel)

private def box36653_14_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram726_right.bind (run row36653Orientation.signs 8 0x5041548665846430652054104083605265804380))).map Grid.toRows)
private def box36653_14_gram728_run0 : Option (Grid 11) := box36653_14_gram728_run0Rows.map Grid.ofRows
private theorem box36653_14_gram728_run0_eq : (box36653_14_gram726_right.bind (run row36653Orientation.signs 8 0x5041548665846430652054104083605265804380)) = box36653_14_gram728_run0 := by decide +kernel

private def box36653_14_gram728_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram728_run0.bind (run row36653Orientation.signs 2 0x50415486))).map Grid.toRows)
private def box36653_14_gram728_run8 : Option (Grid 11) := box36653_14_gram728_run8Rows.map Grid.ofRows
private theorem box36653_14_gram728_run8_eq : (box36653_14_gram728_run0.bind (run row36653Orientation.signs 2 0x50415486)) = box36653_14_gram728_run8 := by decide +kernel

private theorem box36653_14_gram728_run : box36653_14_gram726_right.bind (run row36653Orientation.signs 10 0x5041548665846430652054104083605265804380) = box36653_14_gram728_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x5041548665846430652054104083605265804380 box36653_14_gram728_run0_eq (box36653_14_gram728_run8_eq)

def box36653_14_gram728 : Tree 11 := .close 10 0x5041548665846430652054104083605265804380
private theorem box36653_14_gram728_checked : box36653_14_gram728.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram726_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram728_run (by decide +kernel)

def box36653_14_gram726 : Tree 11 := .split 5 0x61203120405121505410 0 8 (176009099206376) box36653_14_gram727 box36653_14_gram728
private theorem box36653_14_gram726_checked : box36653_14_gram726.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram722_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram726_run box36653_14_gram726_left_eq box36653_14_gram726_right_eq box36653_14_gram727_checked box36653_14_gram728_checked

def box36653_14_gram722 : Tree 11 := .split 0 0x0 0 5 (176009099206376) box36653_14_gram723 box36653_14_gram726
private theorem box36653_14_gram722_checked : box36653_14_gram722.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram714_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram722_run box36653_14_gram722_left_eq box36653_14_gram722_right_eq box36653_14_gram723_checked box36653_14_gram726_checked

def box36653_14_gram714 : Tree 11 := .split 2 0x60834083 5 8 (-52726045636846) box36653_14_gram715 box36653_14_gram722
theorem box36653_14_gram714_checked : box36653_14_gram714.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram630_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram714_run box36653_14_gram714_left_eq box36653_14_gram714_right_eq box36653_14_gram715_checked box36653_14_gram722_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
