module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

/-! # Gram checks for row 12112 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_29_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram741_right.bind (run row12112Orientation.signs 8 0xb173b263b372b263b372b263b3727285))).map Grid.toRows)
private def box12112_29_gram767_run0 : Option (Grid 12) := box12112_29_gram767_run0Rows.map Grid.ofRows
private theorem box12112_29_gram767_run0_eq : (box12112_29_gram741_right.bind (run row12112Orientation.signs 8 0xb173b263b372b263b372b263b3727285)) = box12112_29_gram767_run0 := by decide +kernel

private theorem box12112_29_gram767_run : box12112_29_gram741_right.bind (run row12112Orientation.signs 8 0xb173b263b372b263b372b263b3727285) = box12112_29_gram767_run0 :=
  box12112_29_gram767_run0_eq

private def box12112_29_gram767_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram767_run0 0 0 2 3 (41425312911852) false).map Grid.toRows)
private def box12112_29_gram767_left : Option (Grid 12) := box12112_29_gram767_leftRows.map Grid.ofRows
private theorem box12112_29_gram767_left_eq : splitChild? row12112Orientation.signs box12112_29_gram767_run0 0 0 2 3 (41425312911852) false = box12112_29_gram767_left := by decide +kernel

private def box12112_29_gram767_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram767_run0 0 0 2 3 (41425312911852) true).map Grid.toRows)
private def box12112_29_gram767_right : Option (Grid 12) := box12112_29_gram767_rightRows.map Grid.ofRows
private theorem box12112_29_gram767_right_eq : splitChild? row12112Orientation.signs box12112_29_gram767_run0 0 0 2 3 (41425312911852) true = box12112_29_gram767_right := by decide +kernel

private def box12112_29_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram767_left.bind (run row12112Orientation.signs 32 0x325151baa1865186a8b5b8635163b372b832a6328632b53281326132a3b8a2b8a3b65386a8b5b863b563b26372638163a6b26382b372b8328632b532b132a2658673b263b372763265327283b2637263b37261322130))).map Grid.toRows)
private def box12112_29_gram768_run0 : Option (Grid 12) := box12112_29_gram768_run0Rows.map Grid.ofRows
private theorem box12112_29_gram768_run0_eq : (box12112_29_gram767_left.bind (run row12112Orientation.signs 32 0x325151baa1865186a8b5b8635163b372b832a6328632b53281326132a3b8a2b8a3b65386a8b5b863b563b26372638163a6b26382b372b8328632b532b132a2658673b263b372763265327283b2637263b37261322130)) = box12112_29_gram768_run0 := by decide +kernel

private def box12112_29_gram768_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram768_run0.bind (run row12112Orientation.signs 11 0x325151baa1865186a8b5b8635163b372b832a6328632))).map Grid.toRows)
private def box12112_29_gram768_run32 : Option (Grid 12) := box12112_29_gram768_run32Rows.map Grid.ofRows
private theorem box12112_29_gram768_run32_eq : (box12112_29_gram768_run0.bind (run row12112Orientation.signs 11 0x325151baa1865186a8b5b8635163b372b832a6328632)) = box12112_29_gram768_run32 := by decide +kernel

private theorem box12112_29_gram768_run : box12112_29_gram767_left.bind (run row12112Orientation.signs 43 0x325151baa1865186a8b5b8635163b372b832a6328632b53281326132a3b8a2b8a3b65386a8b5b863b563b26372638163a6b26382b372b8328632b532b132a2658673b263b372763265327283b2637263b37261322130) = box12112_29_gram768_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x325151baa1865186a8b5b8635163b372b832a6328632b53281326132a3b8a2b8a3b65386a8b5b863b563b26372638163a6b26382b372b8328632b532b132a2658673b263b372763265327283b2637263b37261322130 box12112_29_gram768_run0_eq (box12112_29_gram768_run32_eq)

def box12112_29_gram768 : Tree 12 := .close 43 0x325151baa1865186a8b5b8635163b372b832a6328632b53281326132a3b8a2b8a3b65386a8b5b863b563b26372638163a6b26382b372b8328632b532b132a2658673b263b372763265327283b2637263b37261322130
private theorem box12112_29_gram768_checked : box12112_29_gram768.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram767_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram768_run (by decide +kernel)

private def box12112_29_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram767_right.bind (run row12112Orientation.signs 2 0x51322130))).map Grid.toRows)
private def box12112_29_gram769_run0 : Option (Grid 12) := box12112_29_gram769_run0Rows.map Grid.ofRows
private theorem box12112_29_gram769_run0_eq : (box12112_29_gram767_right.bind (run row12112Orientation.signs 2 0x51322130)) = box12112_29_gram769_run0 := by decide +kernel

private theorem box12112_29_gram769_run : box12112_29_gram767_right.bind (run row12112Orientation.signs 2 0x51322130) = box12112_29_gram769_run0 :=
  box12112_29_gram769_run0_eq

private def box12112_29_gram769_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram769_run0 0 0 3 6 (56621790610040) false).map Grid.toRows)
private def box12112_29_gram769_left : Option (Grid 12) := box12112_29_gram769_leftRows.map Grid.ofRows
private theorem box12112_29_gram769_left_eq : splitChild? row12112Orientation.signs box12112_29_gram769_run0 0 0 3 6 (56621790610040) false = box12112_29_gram769_left := by decide +kernel

private def box12112_29_gram769_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram769_run0 0 0 3 6 (56621790610040) true).map Grid.toRows)
private def box12112_29_gram769_right : Option (Grid 12) := box12112_29_gram769_rightRows.map Grid.ofRows
private theorem box12112_29_gram769_right_eq : splitChild? row12112Orientation.signs box12112_29_gram769_run0 0 0 3 6 (56621790610040) true = box12112_29_gram769_right := by decide +kernel

private def box12112_29_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram769_left.bind (run row12112Orientation.signs 13 0xb863b263b3728673b263b3727632728372637285768375636532))).map Grid.toRows)
private def box12112_29_gram770_run0 : Option (Grid 12) := box12112_29_gram770_run0Rows.map Grid.ofRows
private theorem box12112_29_gram770_run0_eq : (box12112_29_gram769_left.bind (run row12112Orientation.signs 13 0xb863b263b3728673b263b3727632728372637285768375636532)) = box12112_29_gram770_run0 := by decide +kernel

private theorem box12112_29_gram770_run : box12112_29_gram769_left.bind (run row12112Orientation.signs 13 0xb863b263b3728673b263b3727632728372637285768375636532) = box12112_29_gram770_run0 :=
  box12112_29_gram770_run0_eq

private def box12112_29_gram770_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram770_run0 0 0 2 8 (-130578416770590) false).map Grid.toRows)
private def box12112_29_gram770_left : Option (Grid 12) := box12112_29_gram770_leftRows.map Grid.ofRows
private theorem box12112_29_gram770_left_eq : splitChild? row12112Orientation.signs box12112_29_gram770_run0 0 0 2 8 (-130578416770590) false = box12112_29_gram770_left := by decide +kernel

private def box12112_29_gram770_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram770_run0 0 0 2 8 (-130578416770590) true).map Grid.toRows)
private def box12112_29_gram770_right : Option (Grid 12) := box12112_29_gram770_rightRows.map Grid.ofRows
private theorem box12112_29_gram770_right_eq : splitChild? row12112Orientation.signs box12112_29_gram770_run0 0 0 2 8 (-130578416770590) true = box12112_29_gram770_right := by decide +kernel

private def box12112_29_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram770_left.bind (run row12112Orientation.signs 15 0xb372a285b263b372a8b5b863b563b263b372b263b3729286728381638632))).map Grid.toRows)
private def box12112_29_gram771_run0 : Option (Grid 12) := box12112_29_gram771_run0Rows.map Grid.ofRows
private theorem box12112_29_gram771_run0_eq : (box12112_29_gram770_left.bind (run row12112Orientation.signs 15 0xb372a285b263b372a8b5b863b563b263b372b263b3729286728381638632)) = box12112_29_gram771_run0 := by decide +kernel

private theorem box12112_29_gram771_run : box12112_29_gram770_left.bind (run row12112Orientation.signs 15 0xb372a285b263b372a8b5b863b563b263b372b263b3729286728381638632) = box12112_29_gram771_run0 :=
  box12112_29_gram771_run0_eq

private def box12112_29_gram771_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram771_run0 0 0 2 3 (47474407035858) false).map Grid.toRows)
private def box12112_29_gram771_left : Option (Grid 12) := box12112_29_gram771_leftRows.map Grid.ofRows
private theorem box12112_29_gram771_left_eq : splitChild? row12112Orientation.signs box12112_29_gram771_run0 0 0 2 3 (47474407035858) false = box12112_29_gram771_left := by decide +kernel

private def box12112_29_gram771_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram771_run0 0 0 2 3 (47474407035858) true).map Grid.toRows)
private def box12112_29_gram771_right : Option (Grid 12) := box12112_29_gram771_rightRows.map Grid.ofRows
private theorem box12112_29_gram771_right_eq : splitChild? row12112Orientation.signs box12112_29_gram771_run0 0 0 2 3 (47474407035858) true = box12112_29_gram771_right := by decide +kernel

private def box12112_29_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram771_left.bind (run row12112Orientation.signs 14 0x51bab1a5a194b563538251829162a1526532b1328132613251322130))).map Grid.toRows)
private def box12112_29_gram772_run0 : Option (Grid 12) := box12112_29_gram772_run0Rows.map Grid.ofRows
private theorem box12112_29_gram772_run0_eq : (box12112_29_gram771_left.bind (run row12112Orientation.signs 14 0x51bab1a5a194b563538251829162a1526532b1328132613251322130)) = box12112_29_gram772_run0 := by decide +kernel

private theorem box12112_29_gram772_run : box12112_29_gram771_left.bind (run row12112Orientation.signs 14 0x51bab1a5a194b563538251829162a1526532b1328132613251322130) = box12112_29_gram772_run0 :=
  box12112_29_gram772_run0_eq

def box12112_29_gram772 : Tree 12 := .close 14 0x51bab1a5a194b563538251829162a1526532b1328132613251322130
private theorem box12112_29_gram772_checked : box12112_29_gram772.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram771_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram772_run (by decide +kernel)

private def box12112_29_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram771_right.bind (run row12112Orientation.signs 14 0x532151bab1a5a194b56353829162a152b5326532b132613251322130))).map Grid.toRows)
private def box12112_29_gram773_run0 : Option (Grid 12) := box12112_29_gram773_run0Rows.map Grid.ofRows
private theorem box12112_29_gram773_run0_eq : (box12112_29_gram771_right.bind (run row12112Orientation.signs 14 0x532151bab1a5a194b56353829162a152b5326532b132613251322130)) = box12112_29_gram773_run0 := by decide +kernel

private theorem box12112_29_gram773_run : box12112_29_gram771_right.bind (run row12112Orientation.signs 14 0x532151bab1a5a194b56353829162a152b5326532b132613251322130) = box12112_29_gram773_run0 :=
  box12112_29_gram773_run0_eq

def box12112_29_gram773 : Tree 12 := .close 14 0x532151bab1a5a194b56353829162a152b5326532b132613251322130
private theorem box12112_29_gram773_checked : box12112_29_gram773.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram771_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram773_run (by decide +kernel)

def box12112_29_gram771 : Tree 12 := .split 15 0xb372a285b263b372a8b5b863b563b263b372b263b3729286728381638632 2 3 (47474407035858) box12112_29_gram772 box12112_29_gram773
private theorem box12112_29_gram771_checked : box12112_29_gram771.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram770_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram771_run box12112_29_gram771_left_eq box12112_29_gram771_right_eq box12112_29_gram772_checked box12112_29_gram773_checked

private def box12112_29_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram770_right.bind (run row12112Orientation.signs 15 0xb1a5b563b372b172a152653271325132a2b85386a8b57283b563b8328632))).map Grid.toRows)
private def box12112_29_gram774_run0 : Option (Grid 12) := box12112_29_gram774_run0Rows.map Grid.ofRows
private theorem box12112_29_gram774_run0_eq : (box12112_29_gram770_right.bind (run row12112Orientation.signs 15 0xb1a5b563b372b172a152653271325132a2b85386a8b57283b563b8328632)) = box12112_29_gram774_run0 := by decide +kernel

private theorem box12112_29_gram774_run : box12112_29_gram770_right.bind (run row12112Orientation.signs 15 0xb1a5b563b372b172a152653271325132a2b85386a8b57283b563b8328632) = box12112_29_gram774_run0 :=
  box12112_29_gram774_run0_eq

def box12112_29_gram774 : Tree 12 := .close 15 0xb1a5b563b372b172a152653271325132a2b85386a8b57283b563b8328632
private theorem box12112_29_gram774_checked : box12112_29_gram774.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram770_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram774_run (by decide +kernel)

def box12112_29_gram770 : Tree 12 := .split 13 0xb863b263b3728673b263b3727632728372637285768375636532 2 8 (-130578416770590) box12112_29_gram771 box12112_29_gram774
private theorem box12112_29_gram770_checked : box12112_29_gram770.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram769_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram770_run box12112_29_gram770_left_eq box12112_29_gram770_right_eq box12112_29_gram771_checked box12112_29_gram774_checked

private def box12112_29_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram769_right.bind (run row12112Orientation.signs 24 0xa8b5a285b863b563b2638163a6b2b372b1328673b263b37276327283b2637263b372728576837563b263726365326132))).map Grid.toRows)
private def box12112_29_gram775_run0 : Option (Grid 12) := box12112_29_gram775_run0Rows.map Grid.ofRows
private theorem box12112_29_gram775_run0_eq : (box12112_29_gram769_right.bind (run row12112Orientation.signs 24 0xa8b5a285b863b563b2638163a6b2b372b1328673b263b37276327283b2637263b372728576837563b263726365326132)) = box12112_29_gram775_run0 := by decide +kernel

private theorem box12112_29_gram775_run : box12112_29_gram769_right.bind (run row12112Orientation.signs 24 0xa8b5a285b863b563b2638163a6b2b372b1328673b263b37276327283b2637263b372728576837563b263726365326132) = box12112_29_gram775_run0 :=
  box12112_29_gram775_run0_eq

private def box12112_29_gram775_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram775_run0 0 0 2 8 (-130578416770590) false).map Grid.toRows)
private def box12112_29_gram775_left : Option (Grid 12) := box12112_29_gram775_leftRows.map Grid.ofRows
private theorem box12112_29_gram775_left_eq : splitChild? row12112Orientation.signs box12112_29_gram775_run0 0 0 2 8 (-130578416770590) false = box12112_29_gram775_left := by decide +kernel

private def box12112_29_gram775_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram775_run0 0 0 2 8 (-130578416770590) true).map Grid.toRows)
private def box12112_29_gram775_right : Option (Grid 12) := box12112_29_gram775_rightRows.map Grid.ofRows
private theorem box12112_29_gram775_right_eq : splitChild? row12112Orientation.signs box12112_29_gram775_run0 0 0 2 8 (-130578416770590) true = box12112_29_gram775_right := by decide +kernel

private def box12112_29_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram775_left.bind (run row12112Orientation.signs 4 0x9286a28581638632))).map Grid.toRows)
private def box12112_29_gram776_run0 : Option (Grid 12) := box12112_29_gram776_run0Rows.map Grid.ofRows
private theorem box12112_29_gram776_run0_eq : (box12112_29_gram775_left.bind (run row12112Orientation.signs 4 0x9286a28581638632)) = box12112_29_gram776_run0 := by decide +kernel

private theorem box12112_29_gram776_run : box12112_29_gram775_left.bind (run row12112Orientation.signs 4 0x9286a28581638632) = box12112_29_gram776_run0 :=
  box12112_29_gram776_run0_eq

private def box12112_29_gram776_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram776_run0 0 0 2 3 (47474407035858) false).map Grid.toRows)
private def box12112_29_gram776_left : Option (Grid 12) := box12112_29_gram776_leftRows.map Grid.ofRows
private theorem box12112_29_gram776_left_eq : splitChild? row12112Orientation.signs box12112_29_gram776_run0 0 0 2 3 (47474407035858) false = box12112_29_gram776_left := by decide +kernel

private def box12112_29_gram776_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram776_run0 0 0 2 3 (47474407035858) true).map Grid.toRows)
private def box12112_29_gram776_right : Option (Grid 12) := box12112_29_gram776_rightRows.map Grid.ofRows
private theorem box12112_29_gram776_right_eq : splitChild? row12112Orientation.signs box12112_29_gram776_run0 0 0 2 3 (47474407035858) true = box12112_29_gram776_right := by decide +kernel

private def box12112_29_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram776_left.bind (run row12112Orientation.signs 15 0xb1a5a194b56353825182b372b3629162a1526532b1328132613251322130))).map Grid.toRows)
private def box12112_29_gram777_run0 : Option (Grid 12) := box12112_29_gram777_run0Rows.map Grid.ofRows
private theorem box12112_29_gram777_run0_eq : (box12112_29_gram776_left.bind (run row12112Orientation.signs 15 0xb1a5a194b56353825182b372b3629162a1526532b1328132613251322130)) = box12112_29_gram777_run0 := by decide +kernel

private theorem box12112_29_gram777_run : box12112_29_gram776_left.bind (run row12112Orientation.signs 15 0xb1a5a194b56353825182b372b3629162a1526532b1328132613251322130) = box12112_29_gram777_run0 :=
  box12112_29_gram777_run0_eq

def box12112_29_gram777 : Tree 12 := .close 15 0xb1a5a194b56353825182b372b3629162a1526532b1328132613251322130
private theorem box12112_29_gram777_checked : box12112_29_gram777.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram776_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram777_run (by decide +kernel)

private def box12112_29_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram776_right.bind (run row12112Orientation.signs 11 0x51bab1a5a194b563538291626532b132613251322130))).map Grid.toRows)
private def box12112_29_gram778_run0 : Option (Grid 12) := box12112_29_gram778_run0Rows.map Grid.ofRows
private theorem box12112_29_gram778_run0_eq : (box12112_29_gram776_right.bind (run row12112Orientation.signs 11 0x51bab1a5a194b563538291626532b132613251322130)) = box12112_29_gram778_run0 := by decide +kernel

private theorem box12112_29_gram778_run : box12112_29_gram776_right.bind (run row12112Orientation.signs 11 0x51bab1a5a194b563538291626532b132613251322130) = box12112_29_gram778_run0 :=
  box12112_29_gram778_run0_eq

def box12112_29_gram778 : Tree 12 := .close 11 0x51bab1a5a194b563538291626532b132613251322130
private theorem box12112_29_gram778_checked : box12112_29_gram778.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram776_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram778_run (by decide +kernel)

def box12112_29_gram776 : Tree 12 := .split 4 0x9286a28581638632 2 3 (47474407035858) box12112_29_gram777 box12112_29_gram778
private theorem box12112_29_gram776_checked : box12112_29_gram776.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram775_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram776_run box12112_29_gram776_left_eq box12112_29_gram776_right_eq box12112_29_gram777_checked box12112_29_gram778_checked

private def box12112_29_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram775_right.bind (run row12112Orientation.signs 18 0x5321213051baa1b853863286a186a8b5b1a5b863b563658263825382a182518286328132))).map Grid.toRows)
private def box12112_29_gram779_run0 : Option (Grid 12) := box12112_29_gram779_run0Rows.map Grid.ofRows
private theorem box12112_29_gram779_run0_eq : (box12112_29_gram775_right.bind (run row12112Orientation.signs 18 0x5321213051baa1b853863286a186a8b5b1a5b863b563658263825382a182518286328132)) = box12112_29_gram779_run0 := by decide +kernel

private theorem box12112_29_gram779_run : box12112_29_gram775_right.bind (run row12112Orientation.signs 18 0x5321213051baa1b853863286a186a8b5b1a5b863b563658263825382a182518286328132) = box12112_29_gram779_run0 :=
  box12112_29_gram779_run0_eq

def box12112_29_gram779 : Tree 12 := .close 18 0x5321213051baa1b853863286a186a8b5b1a5b863b563658263825382a182518286328132
private theorem box12112_29_gram779_checked : box12112_29_gram779.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram775_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram779_run (by decide +kernel)

def box12112_29_gram775 : Tree 12 := .split 24 0xa8b5a285b863b563b2638163a6b2b372b1328673b263b37276327283b2637263b372728576837563b263726365326132 2 8 (-130578416770590) box12112_29_gram776 box12112_29_gram779
private theorem box12112_29_gram775_checked : box12112_29_gram775.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram769_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram775_run box12112_29_gram775_left_eq box12112_29_gram775_right_eq box12112_29_gram776_checked box12112_29_gram779_checked

def box12112_29_gram769 : Tree 12 := .split 2 0x51322130 3 6 (56621790610040) box12112_29_gram770 box12112_29_gram775
private theorem box12112_29_gram769_checked : box12112_29_gram769.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram767_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram769_run box12112_29_gram769_left_eq box12112_29_gram769_right_eq box12112_29_gram770_checked box12112_29_gram775_checked

def box12112_29_gram767 : Tree 12 := .split 8 0xb173b263b372b263b372b263b3727285 2 3 (41425312911852) box12112_29_gram768 box12112_29_gram769
theorem box12112_29_gram767_checked : box12112_29_gram767.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram741_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram767_run box12112_29_gram767_left_eq box12112_29_gram767_right_eq box12112_29_gram768_checked box12112_29_gram769_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
