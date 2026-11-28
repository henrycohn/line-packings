module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18788Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18788Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18788 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18788_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18788Pattern row18788Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box18788_2_start : Option (Grid 12) := box18788_2_startRows.map Grid.ofRows
private theorem box18788_2_start_eq : (some (angleStart row18788Pattern row18788Cuts (204526754952379, 204896190859312))) = box18788_2_start := by decide +kernel

private def box18788_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_2_start.bind (run row18788Orientation.signs 13 0x2130321021536152653221303210213032106153215321303210))).map Grid.toRows)
private def box18788_2_gram0_run0 : Option (Grid 12) := box18788_2_gram0_run0Rows.map Grid.ofRows
private theorem box18788_2_gram0_run0_eq : (box18788_2_start.bind (run row18788Orientation.signs 13 0x2130321021536152653221303210213032106153215321303210)) = box18788_2_gram0_run0 := by decide +kernel

private theorem box18788_2_gram0_run : box18788_2_start.bind (run row18788Orientation.signs 13 0x2130321021536152653221303210213032106153215321303210) = box18788_2_gram0_run0 :=
  box18788_2_gram0_run0_eq

private def box18788_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_2_gram0_run0 0 0 4 5 (112690954108126) false).map Grid.toRows)
private def box18788_2_gram0_left : Option (Grid 12) := box18788_2_gram0_leftRows.map Grid.ofRows
private theorem box18788_2_gram0_left_eq : splitChild? row18788Orientation.signs box18788_2_gram0_run0 0 0 4 5 (112690954108126) false = box18788_2_gram0_left := by decide +kernel

private def box18788_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_2_gram0_run0 0 0 4 5 (112690954108126) true).map Grid.toRows)
private def box18788_2_gram0_right : Option (Grid 12) := box18788_2_gram0_rightRows.map Grid.ofRows
private theorem box18788_2_gram0_right_eq : splitChild? row18788Orientation.signs box18788_2_gram0_run0 0 0 4 5 (112690954108126) true = box18788_2_gram0_right := by decide +kernel

private def box18788_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_2_gram0_left.bind (run row18788Orientation.signs 32 0x6431984032104286436582656184816365326132905164319321502121303210618485638163215361329341213032104365215365322130321098a48194915464532153a92121303210))).map Grid.toRows)
private def box18788_2_gram1_run0 : Option (Grid 12) := box18788_2_gram1_run0Rows.map Grid.ofRows
private theorem box18788_2_gram1_run0_eq : (box18788_2_gram0_left.bind (run row18788Orientation.signs 32 0x6431984032104286436582656184816365326132905164319321502121303210618485638163215361329341213032104365215365322130321098a48194915464532153a92121303210)) = box18788_2_gram1_run0 := by decide +kernel

private def box18788_2_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_2_gram1_run0.bind (run row18788Orientation.signs 5 0x64319840321042864365))).map Grid.toRows)
private def box18788_2_gram1_run32 : Option (Grid 12) := box18788_2_gram1_run32Rows.map Grid.ofRows
private theorem box18788_2_gram1_run32_eq : (box18788_2_gram1_run0.bind (run row18788Orientation.signs 5 0x64319840321042864365)) = box18788_2_gram1_run32 := by decide +kernel

private theorem box18788_2_gram1_run : box18788_2_gram0_left.bind (run row18788Orientation.signs 37 0x6431984032104286436582656184816365326132905164319321502121303210618485638163215361329341213032104365215365322130321098a48194915464532153a92121303210) = box18788_2_gram1_run32 :=
  run_from_eq row18788Orientation.signs 32 5 0x6431984032104286436582656184816365326132905164319321502121303210618485638163215361329341213032104365215365322130321098a48194915464532153a92121303210 box18788_2_gram1_run0_eq (box18788_2_gram1_run32_eq)

private def box18788_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_2_gram1_run32 0 0 3 4 (152803724815458) false).map Grid.toRows)
private def box18788_2_gram1_left : Option (Grid 12) := box18788_2_gram1_leftRows.map Grid.ofRows
private theorem box18788_2_gram1_left_eq : splitChild? row18788Orientation.signs box18788_2_gram1_run32 0 0 3 4 (152803724815458) false = box18788_2_gram1_left := by decide +kernel

private def box18788_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_2_gram1_run32 0 0 3 4 (152803724815458) true).map Grid.toRows)
private def box18788_2_gram1_right : Option (Grid 12) := box18788_2_gram1_rightRows.map Grid.ofRows
private theorem box18788_2_gram1_right_eq : splitChild? row18788Orientation.signs box18788_2_gram1_run32 0 0 3 4 (152803724815458) true = box18788_2_gram1_right := by decide +kernel

private def box18788_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_2_gram1_left.bind (run row18788Orientation.signs 28 0x4321426021303210436560845364635454634263216365326032534164314031321042864365618463545463645321538143653253415431))).map Grid.toRows)
private def box18788_2_gram2_run0 : Option (Grid 12) := box18788_2_gram2_run0Rows.map Grid.ofRows
private theorem box18788_2_gram2_run0_eq : (box18788_2_gram1_left.bind (run row18788Orientation.signs 28 0x4321426021303210436560845364635454634263216365326032534164314031321042864365618463545463645321538143653253415431)) = box18788_2_gram2_run0 := by decide +kernel

private theorem box18788_2_gram2_run : box18788_2_gram1_left.bind (run row18788Orientation.signs 28 0x4321426021303210436560845364635454634263216365326032534164314031321042864365618463545463645321538143653253415431) = box18788_2_gram2_run0 :=
  box18788_2_gram2_run0_eq

def box18788_2_gram2 : Tree 12 := .close 28 0x4321426021303210436560845364635454634263216365326032534164314031321042864365618463545463645321538143653253415431
private theorem box18788_2_gram2_checked : box18788_2_gram2.checkToFrom row18788Orientation.signs (fun _ => false) box18788_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box18788_2_gram2_run (by decide +kernel)

private def box18788_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_2_gram1_right.bind (run row18788Orientation.signs 27 0x428682939253934232616431423193216321984021303210428661848293216393429042643198404286618482938143934242314031))).map Grid.toRows)
private def box18788_2_gram3_run0 : Option (Grid 12) := box18788_2_gram3_run0Rows.map Grid.ofRows
private theorem box18788_2_gram3_run0_eq : (box18788_2_gram1_right.bind (run row18788Orientation.signs 27 0x428682939253934232616431423193216321984021303210428661848293216393429042643198404286618482938143934242314031)) = box18788_2_gram3_run0 := by decide +kernel

private theorem box18788_2_gram3_run : box18788_2_gram1_right.bind (run row18788Orientation.signs 27 0x428682939253934232616431423193216321984021303210428661848293216393429042643198404286618482938143934242314031) = box18788_2_gram3_run0 :=
  box18788_2_gram3_run0_eq

def box18788_2_gram3 : Tree 12 := .close 27 0x428682939253934232616431423193216321984021303210428661848293216393429042643198404286618482938143934242314031
private theorem box18788_2_gram3_checked : box18788_2_gram3.checkToFrom row18788Orientation.signs (fun _ => false) box18788_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box18788_2_gram3_run (by decide +kernel)

def box18788_2_gram1 : Tree 12 := .split 37 0x6431984032104286436582656184816365326132905164319321502121303210618485638163215361329341213032104365215365322130321098a48194915464532153a92121303210 3 4 (152803724815458) box18788_2_gram2 box18788_2_gram3
private theorem box18788_2_gram1_checked : box18788_2_gram1.checkToFrom row18788Orientation.signs (fun _ => false) box18788_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box18788_2_gram1_run box18788_2_gram1_left_eq box18788_2_gram1_right_eq box18788_2_gram2_checked box18788_2_gram3_checked

private def box18788_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_2_gram0_right.bind (run row18788Orientation.signs 19 0x4253653250212130321081632153613260322130321021534231213032104385215342103210))).map Grid.toRows)
private def box18788_2_gram4_run0 : Option (Grid 12) := box18788_2_gram4_run0Rows.map Grid.ofRows
private theorem box18788_2_gram4_run0_eq : (box18788_2_gram0_right.bind (run row18788Orientation.signs 19 0x4253653250212130321081632153613260322130321021534231213032104385215342103210)) = box18788_2_gram4_run0 := by decide +kernel

private theorem box18788_2_gram4_run : box18788_2_gram0_right.bind (run row18788Orientation.signs 19 0x4253653250212130321081632153613260322130321021534231213032104385215342103210) = box18788_2_gram4_run0 :=
  box18788_2_gram4_run0_eq

private def box18788_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_2_gram4_run0 0 0 3 4 (132399174142524) false).map Grid.toRows)
private def box18788_2_gram4_left : Option (Grid 12) := box18788_2_gram4_leftRows.map Grid.ofRows
private theorem box18788_2_gram4_left_eq : splitChild? row18788Orientation.signs box18788_2_gram4_run0 0 0 3 4 (132399174142524) false = box18788_2_gram4_left := by decide +kernel

private def box18788_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_2_gram4_run0 0 0 3 4 (132399174142524) true).map Grid.toRows)
private def box18788_2_gram4_right : Option (Grid 12) := box18788_2_gram4_rightRows.map Grid.ofRows
private theorem box18788_2_gram4_right_eq : splitChild? row18788Orientation.signs box18788_2_gram4_run0 0 0 3 4 (132399174142524) true = box18788_2_gram4_right := by decide +kernel

private def box18788_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_2_gram4_left.bind (run row18788Orientation.signs 1 0x8143))).map Grid.toRows)
private def box18788_2_gram5_run0 : Option (Grid 12) := box18788_2_gram5_run0Rows.map Grid.ofRows
private theorem box18788_2_gram5_run0_eq : (box18788_2_gram4_left.bind (run row18788Orientation.signs 1 0x8143)) = box18788_2_gram5_run0 := by decide +kernel

private theorem box18788_2_gram5_run : box18788_2_gram4_left.bind (run row18788Orientation.signs 1 0x8143) = box18788_2_gram5_run0 :=
  box18788_2_gram5_run0_eq

private def box18788_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_2_gram5_run0 0 0 4 5 (155481897129210) false).map Grid.toRows)
private def box18788_2_gram5_left : Option (Grid 12) := box18788_2_gram5_leftRows.map Grid.ofRows
private theorem box18788_2_gram5_left_eq : splitChild? row18788Orientation.signs box18788_2_gram5_run0 0 0 4 5 (155481897129210) false = box18788_2_gram5_left := by decide +kernel

private def box18788_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_2_gram5_run0 0 0 4 5 (155481897129210) true).map Grid.toRows)
private def box18788_2_gram5_right : Option (Grid 12) := box18788_2_gram5_rightRows.map Grid.ofRows
private theorem box18788_2_gram5_right_eq : splitChild? row18788Orientation.signs box18788_2_gram5_run0 0 0 4 5 (155481897129210) true = box18788_2_gram5_right := by decide +kernel

private def box18788_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_2_gram5_left.bind (run row18788Orientation.signs 32 0xa421213032104263216342a1a241632143212130321061844263216381434321648042602130632032106184608442632163603242a164802130321061846084645140515021213032106184a2542163645365326132603242a121303210216361846453))).map Grid.toRows)
private def box18788_2_gram6_run0 : Option (Grid 12) := box18788_2_gram6_run0Rows.map Grid.ofRows
private theorem box18788_2_gram6_run0_eq : (box18788_2_gram5_left.bind (run row18788Orientation.signs 32 0xa421213032104263216342a1a241632143212130321061844263216381434321648042602130632032106184608442632163603242a164802130321061846084645140515021213032106184a2542163645365326132603242a121303210216361846453)) = box18788_2_gram6_run0 := by decide +kernel

private def box18788_2_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_2_gram6_run0.bind (run row18788Orientation.signs 18 0xa421213032104263216342a1a24163214321213032106184426321638143432164804260))).map Grid.toRows)
private def box18788_2_gram6_run32 : Option (Grid 12) := box18788_2_gram6_run32Rows.map Grid.ofRows
private theorem box18788_2_gram6_run32_eq : (box18788_2_gram6_run0.bind (run row18788Orientation.signs 18 0xa421213032104263216342a1a24163214321213032106184426321638143432164804260)) = box18788_2_gram6_run32 := by decide +kernel

private theorem box18788_2_gram6_run : box18788_2_gram5_left.bind (run row18788Orientation.signs 50 0xa421213032104263216342a1a241632143212130321061844263216381434321648042602130632032106184608442632163603242a164802130321061846084645140515021213032106184a2542163645365326132603242a121303210216361846453) = box18788_2_gram6_run32 :=
  run_from_eq row18788Orientation.signs 32 18 0xa421213032104263216342a1a241632143212130321061844263216381434321648042602130632032106184608442632163603242a164802130321061846084645140515021213032106184a2542163645365326132603242a121303210216361846453 box18788_2_gram6_run0_eq (box18788_2_gram6_run32_eq)

def box18788_2_gram6 : Tree 12 := .close 50 0xa421213032104263216342a1a241632143212130321061844263216381434321648042602130632032106184608442632163603242a164802130321061846084645140515021213032106184a2542163645365326132603242a121303210216361846453
private theorem box18788_2_gram6_checked : box18788_2_gram6.checkToFrom row18788Orientation.signs (fun _ => false) box18788_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box18788_2_gram6_run (by decide +kernel)

private def box18788_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_2_gram5_right.bind (run row18788Orientation.signs 12 0x543232515341423121303210438521a4a254548342535341))).map Grid.toRows)
private def box18788_2_gram7_run0 : Option (Grid 12) := box18788_2_gram7_run0Rows.map Grid.ofRows
private theorem box18788_2_gram7_run0_eq : (box18788_2_gram5_right.bind (run row18788Orientation.signs 12 0x543232515341423121303210438521a4a254548342535341)) = box18788_2_gram7_run0 := by decide +kernel

private theorem box18788_2_gram7_run : box18788_2_gram5_right.bind (run row18788Orientation.signs 12 0x543232515341423121303210438521a4a254548342535341) = box18788_2_gram7_run0 :=
  box18788_2_gram7_run0_eq

def box18788_2_gram7 : Tree 12 := .close 12 0x543232515341423121303210438521a4a254548342535341
private theorem box18788_2_gram7_checked : box18788_2_gram7.checkToFrom row18788Orientation.signs (fun _ => false) box18788_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box18788_2_gram7_run (by decide +kernel)

def box18788_2_gram5 : Tree 12 := .split 1 0x8143 4 5 (155481897129210) box18788_2_gram6 box18788_2_gram7
private theorem box18788_2_gram5_checked : box18788_2_gram5.checkToFrom row18788Orientation.signs (fun _ => false) box18788_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box18788_2_gram5_run box18788_2_gram5_left_eq box18788_2_gram5_right_eq box18788_2_gram6_checked box18788_2_gram7_checked

private def box18788_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_2_gram4_right.bind (run row18788Orientation.signs 26 0x40626042603240514231503150216480213064204310321060844253215354324051534164316184425381435432643142314031))).map Grid.toRows)
private def box18788_2_gram8_run0 : Option (Grid 12) := box18788_2_gram8_run0Rows.map Grid.ofRows
private theorem box18788_2_gram8_run0_eq : (box18788_2_gram4_right.bind (run row18788Orientation.signs 26 0x40626042603240514231503150216480213064204310321060844253215354324051534164316184425381435432643142314031)) = box18788_2_gram8_run0 := by decide +kernel

private theorem box18788_2_gram8_run : box18788_2_gram4_right.bind (run row18788Orientation.signs 26 0x40626042603240514231503150216480213064204310321060844253215354324051534164316184425381435432643142314031) = box18788_2_gram8_run0 :=
  box18788_2_gram8_run0_eq

def box18788_2_gram8 : Tree 12 := .close 26 0x40626042603240514231503150216480213064204310321060844253215354324051534164316184425381435432643142314031
private theorem box18788_2_gram8_checked : box18788_2_gram8.checkToFrom row18788Orientation.signs (fun _ => false) box18788_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box18788_2_gram8_run (by decide +kernel)

def box18788_2_gram4 : Tree 12 := .split 19 0x4253653250212130321081632153613260322130321021534231213032104385215342103210 3 4 (132399174142524) box18788_2_gram5 box18788_2_gram8
private theorem box18788_2_gram4_checked : box18788_2_gram4.checkToFrom row18788Orientation.signs (fun _ => false) box18788_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box18788_2_gram4_run box18788_2_gram4_left_eq box18788_2_gram4_right_eq box18788_2_gram5_checked box18788_2_gram8_checked

def box18788_2_gram0 : Tree 12 := .split 13 0x2130321021536152653221303210213032106153215321303210 4 5 (112690954108126) box18788_2_gram1 box18788_2_gram4
private theorem box18788_2_gram0_checked : box18788_2_gram0.checkToFrom row18788Orientation.signs (fun _ => false) box18788_2_start = true :=
  Tree.checkToFrom_split_eq box18788_2_gram0_run box18788_2_gram0_left_eq box18788_2_gram0_right_eq box18788_2_gram1_checked box18788_2_gram4_checked

def box18788_2 : CoherenceTree 12 := .box box18788_2_gram0

theorem box18788_2_checked : box18788_2.withAngles row18788Pattern row18788Orientation.signs row18788Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18788Pattern) (s := row18788Orientation.signs) (cuts := row18788Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box18788_2_gram0)
    box18788_2_start_eq box18788_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
