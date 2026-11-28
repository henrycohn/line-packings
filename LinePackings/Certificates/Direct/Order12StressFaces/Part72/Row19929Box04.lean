module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19929 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19929_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19929Pattern row19929Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box19929_4_start : Option (Grid 12) := box19929_4_startRows.map Grid.ofRows
private theorem box19929_4_start_eq : (some (angleStart row19929Pattern row19929Cuts (205635062673177, 206004498580110))) = box19929_4_start := by decide +kernel

private def box19929_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_4_start.bind (run row19929Orientation.signs 32 0xa38784a5a8b385a3a873a153215360b2b051a051502121303210a387a8b3a5b3a873b253a1532153b13221303210a387a8b3a5b3a87321303210a387a8b3a873b25321533210a387a8b3a873a387a8b3a8732153603221303210a387a8b3a873215363b2a387a8b3a873b2539041321086b963b8a387b2659174a8b3b08321533251753121303210))).map Grid.toRows)
private def box19929_4_gram0_run0 : Option (Grid 12) := box19929_4_gram0_run0Rows.map Grid.ofRows
private theorem box19929_4_gram0_run0_eq : (box19929_4_start.bind (run row19929Orientation.signs 32 0xa38784a5a8b385a3a873a153215360b2b051a051502121303210a387a8b3a5b3a873b253a1532153b13221303210a387a8b3a5b3a87321303210a387a8b3a873b25321533210a387a8b3a873a387a8b3a8732153603221303210a387a8b3a873215363b2a387a8b3a873b2539041321086b963b8a387b2659174a8b3b08321533251753121303210)) = box19929_4_gram0_run0 := by decide +kernel

private def box19929_4_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_4_gram0_run0.bind (run row19929Orientation.signs 32 0xa38784a5a8b385a3a873a153215360b2b051a051502121303210a387a8b3a5b3a873b253a1532153b13221303210a387a8b3a5b3a87321303210a387a8b3a873b25321533210a387))).map Grid.toRows)
private def box19929_4_gram0_run32 : Option (Grid 12) := box19929_4_gram0_run32Rows.map Grid.ofRows
private theorem box19929_4_gram0_run32_eq : (box19929_4_gram0_run0.bind (run row19929Orientation.signs 32 0xa38784a5a8b385a3a873a153215360b2b051a051502121303210a387a8b3a5b3a873b253a1532153b13221303210a387a8b3a5b3a87321303210a387a8b3a873b25321533210a387)) = box19929_4_gram0_run32 := by decide +kernel

private def box19929_4_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_4_gram0_run32.bind (run row19929Orientation.signs 4 0xa38784a5a8b385a3))).map Grid.toRows)
private def box19929_4_gram0_run64 : Option (Grid 12) := box19929_4_gram0_run64Rows.map Grid.ofRows
private theorem box19929_4_gram0_run64_eq : (box19929_4_gram0_run32.bind (run row19929Orientation.signs 4 0xa38784a5a8b385a3)) = box19929_4_gram0_run64 := by decide +kernel

private theorem box19929_4_gram0_run : box19929_4_start.bind (run row19929Orientation.signs 68 0xa38784a5a8b385a3a873a153215360b2b051a051502121303210a387a8b3a5b3a873b253a1532153b13221303210a387a8b3a5b3a87321303210a387a8b3a873b25321533210a387a8b3a873a387a8b3a8732153603221303210a387a8b3a873215363b2a387a8b3a873b2539041321086b963b8a387b2659174a8b3b08321533251753121303210) = box19929_4_gram0_run64 :=
  run_from_eq row19929Orientation.signs 32 36 0xa38784a5a8b385a3a873a153215360b2b051a051502121303210a387a8b3a5b3a873b253a1532153b13221303210a387a8b3a5b3a87321303210a387a8b3a873b25321533210a387a8b3a873a387a8b3a8732153603221303210a387a8b3a873215363b2a387a8b3a873b2539041321086b963b8a387b2659174a8b3b08321533251753121303210 box19929_4_gram0_run0_eq (run_from_eq row19929Orientation.signs 32 4 0xa38784a5a8b385a3a873a153215360b2b051a051502121303210a387a8b3a5b3a873b253a1532153b13221303210a387a8b3a5b3a87321303210a387a8b3a873b25321533210a387 box19929_4_gram0_run32_eq (box19929_4_gram0_run64_eq))

private def box19929_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_4_gram0_run64 0 0 0 10 (-78111647785623) false).map Grid.toRows)
private def box19929_4_gram0_left : Option (Grid 12) := box19929_4_gram0_leftRows.map Grid.ofRows
private theorem box19929_4_gram0_left_eq : splitChild? row19929Orientation.signs box19929_4_gram0_run64 0 0 0 10 (-78111647785623) false = box19929_4_gram0_left := by decide +kernel

private def box19929_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_4_gram0_run64 0 0 0 10 (-78111647785623) true).map Grid.toRows)
private def box19929_4_gram0_right : Option (Grid 12) := box19929_4_gram0_rightRows.map Grid.ofRows
private theorem box19929_4_gram0_right_eq : splitChild? row19929Orientation.signs box19929_4_gram0_run64 0 0 0 10 (-78111647785623) true = box19929_4_gram0_right := by decide +kernel

private def box19929_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_4_gram0_left.bind (run row19929Orientation.signs 28 0xa387a8b376a370a3a873b25363b260b2b1329271b05161203210a38772a6a8b3a2b3a873b25372532153b13221303210a387a8b3a873b253))).map Grid.toRows)
private def box19929_4_gram1_run0 : Option (Grid 12) := box19929_4_gram1_run0Rows.map Grid.ofRows
private theorem box19929_4_gram1_run0_eq : (box19929_4_gram0_left.bind (run row19929Orientation.signs 28 0xa387a8b376a370a3a873b25363b260b2b1329271b05161203210a38772a6a8b3a2b3a873b25372532153b13221303210a387a8b3a873b253)) = box19929_4_gram1_run0 := by decide +kernel

private theorem box19929_4_gram1_run : box19929_4_gram0_left.bind (run row19929Orientation.signs 28 0xa387a8b376a370a3a873b25363b260b2b1329271b05161203210a38772a6a8b3a2b3a873b25372532153b13221303210a387a8b3a873b253) = box19929_4_gram1_run0 :=
  box19929_4_gram1_run0_eq

private def box19929_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_4_gram1_run0 0 0 0 7 (137746179212538) false).map Grid.toRows)
private def box19929_4_gram1_left : Option (Grid 12) := box19929_4_gram1_leftRows.map Grid.ofRows
private theorem box19929_4_gram1_left_eq : splitChild? row19929Orientation.signs box19929_4_gram1_run0 0 0 0 7 (137746179212538) false = box19929_4_gram1_left := by decide +kernel

private def box19929_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_4_gram1_run0 0 0 0 7 (137746179212538) true).map Grid.toRows)
private def box19929_4_gram1_right : Option (Grid 12) := box19929_4_gram1_rightRows.map Grid.ofRows
private theorem box19929_4_gram1_right_eq : splitChild? row19929Orientation.signs box19929_4_gram1_run0 0 0 0 7 (137746179212538) true = box19929_4_gram1_right := by decide +kernel

private def box19929_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_4_gram1_left.bind (run row19929Orientation.signs 27 0xa08770a67694607460b2b051a8b064b076a0b480a870b460b42080a7b187b0874296769470a3a0738073b73292718470647081707230))).map Grid.toRows)
private def box19929_4_gram2_run0 : Option (Grid 12) := box19929_4_gram2_run0Rows.map Grid.ofRows
private theorem box19929_4_gram2_run0_eq : (box19929_4_gram1_left.bind (run row19929Orientation.signs 27 0xa08770a67694607460b2b051a8b064b076a0b480a870b460b42080a7b187b0874296769470a3a0738073b73292718470647081707230)) = box19929_4_gram2_run0 := by decide +kernel

private theorem box19929_4_gram2_run : box19929_4_gram1_left.bind (run row19929Orientation.signs 27 0xa08770a67694607460b2b051a8b064b076a0b480a870b460b42080a7b187b0874296769470a3a0738073b73292718470647081707230) = box19929_4_gram2_run0 :=
  box19929_4_gram2_run0_eq

def box19929_4_gram2 : Tree 12 := .close 27 0xa08770a67694607460b2b051a8b064b076a0b480a870b460b42080a7b187b0874296769470a3a0738073b73292718470647081707230
private theorem box19929_4_gram2_checked : box19929_4_gram2.checkToFrom row19929Orientation.signs (fun _ => false) box19929_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box19929_4_gram2_run (by decide +kernel)

private def box19929_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_4_gram1_right.bind (run row19929Orientation.signs 2 0x80736480))).map Grid.toRows)
private def box19929_4_gram3_run0 : Option (Grid 12) := box19929_4_gram3_run0Rows.map Grid.ofRows
private theorem box19929_4_gram3_run0_eq : (box19929_4_gram1_right.bind (run row19929Orientation.signs 2 0x80736480)) = box19929_4_gram3_run0 := by decide +kernel

private theorem box19929_4_gram3_run : box19929_4_gram1_right.bind (run row19929Orientation.signs 2 0x80736480) = box19929_4_gram3_run0 :=
  box19929_4_gram3_run0_eq

private def box19929_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_4_gram3_run0 0 0 0 10 (-142058073182867) false).map Grid.toRows)
private def box19929_4_gram3_left : Option (Grid 12) := box19929_4_gram3_leftRows.map Grid.ofRows
private theorem box19929_4_gram3_left_eq : splitChild? row19929Orientation.signs box19929_4_gram3_run0 0 0 0 10 (-142058073182867) false = box19929_4_gram3_left := by decide +kernel

private def box19929_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_4_gram3_run0 0 0 0 10 (-142058073182867) true).map Grid.toRows)
private def box19929_4_gram3_right : Option (Grid 12) := box19929_4_gram3_rightRows.map Grid.ofRows
private theorem box19929_4_gram3_right_eq : splitChild? row19929Orientation.signs box19929_4_gram3_run0 0 0 0 10 (-142058073182867) true = box19929_4_gram3_right := by decide +kernel

private def box19929_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_4_gram3_left.bind (run row19929Orientation.signs 13 0x321032b9219792a672a6a296b9a4725375a1a971b4a0a180a230))).map Grid.toRows)
private def box19929_4_gram4_run0 : Option (Grid 12) := box19929_4_gram4_run0Rows.map Grid.ofRows
private theorem box19929_4_gram4_run0_eq : (box19929_4_gram3_left.bind (run row19929Orientation.signs 13 0x321032b9219792a672a6a296b9a4725375a1a971b4a0a180a230)) = box19929_4_gram4_run0 := by decide +kernel

private theorem box19929_4_gram4_run : box19929_4_gram3_left.bind (run row19929Orientation.signs 13 0x321032b9219792a672a6a296b9a4725375a1a971b4a0a180a230) = box19929_4_gram4_run0 :=
  box19929_4_gram4_run0_eq

def box19929_4_gram4 : Tree 12 := .close 13 0x321032b9219792a672a6a296b9a4725375a1a971b4a0a180a230
private theorem box19929_4_gram4_checked : box19929_4_gram4.checkToFrom row19929Orientation.signs (fun _ => false) box19929_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box19929_4_gram4_run (by decide +kernel)

private theorem box19929_4_gram5_run : box19929_4_gram3_right.bind (run row19929Orientation.signs 0 0x0) = box19929_4_gram3_right :=
  run_from_zero row19929Orientation.signs 0 box19929_4_gram3_right

private def box19929_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_4_gram3_right 0 0 0 7 (171875338896324) false).map Grid.toRows)
private def box19929_4_gram5_left : Option (Grid 12) := box19929_4_gram5_leftRows.map Grid.ofRows
private theorem box19929_4_gram5_left_eq : splitChild? row19929Orientation.signs box19929_4_gram3_right 0 0 0 7 (171875338896324) false = box19929_4_gram5_left := by decide +kernel

private def box19929_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_4_gram3_right 0 0 0 7 (171875338896324) true).map Grid.toRows)
private def box19929_4_gram5_right : Option (Grid 12) := box19929_4_gram5_rightRows.map Grid.ofRows
private theorem box19929_4_gram5_right_eq : splitChild? row19929Orientation.signs box19929_4_gram3_right 0 0 0 7 (171875338896324) true = box19929_4_gram5_right := by decide +kernel

private def box19929_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_4_gram5_left.bind (run row19929Orientation.signs 28 0x6094906460b290626490647090a66074b0a3a98360b2769190819271a8b061808170a940a387619491749074b083807376a0a87072307130))).map Grid.toRows)
private def box19929_4_gram6_run0 : Option (Grid 12) := box19929_4_gram6_run0Rows.map Grid.ofRows
private theorem box19929_4_gram6_run0_eq : (box19929_4_gram5_left.bind (run row19929Orientation.signs 28 0x6094906460b290626490647090a66074b0a3a98360b2769190819271a8b061808170a940a387619491749074b083807376a0a87072307130)) = box19929_4_gram6_run0 := by decide +kernel

private theorem box19929_4_gram6_run : box19929_4_gram5_left.bind (run row19929Orientation.signs 28 0x6094906460b290626490647090a66074b0a3a98360b2769190819271a8b061808170a940a387619491749074b083807376a0a87072307130) = box19929_4_gram6_run0 :=
  box19929_4_gram6_run0_eq

def box19929_4_gram6 : Tree 12 := .close 28 0x6094906460b290626490647090a66074b0a3a98360b2769190819271a8b061808170a940a387619491749074b083807376a0a87072307130
private theorem box19929_4_gram6_checked : box19929_4_gram6.checkToFrom row19929Orientation.signs (fun _ => false) box19929_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box19929_4_gram6_run (by decide +kernel)

private def box19929_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_4_gram5_right.bind (run row19929Orientation.signs 28 0x43104096609460b2b06290629281608164806180821082b661a4869190818471a18061808130a18761949174817380734371437081707130))).map Grid.toRows)
private def box19929_4_gram7_run0 : Option (Grid 12) := box19929_4_gram7_run0Rows.map Grid.ofRows
private theorem box19929_4_gram7_run0_eq : (box19929_4_gram5_right.bind (run row19929Orientation.signs 28 0x43104096609460b2b06290629281608164806180821082b661a4869190818471a18061808130a18761949174817380734371437081707130)) = box19929_4_gram7_run0 := by decide +kernel

private theorem box19929_4_gram7_run : box19929_4_gram5_right.bind (run row19929Orientation.signs 28 0x43104096609460b2b06290629281608164806180821082b661a4869190818471a18061808130a18761949174817380734371437081707130) = box19929_4_gram7_run0 :=
  box19929_4_gram7_run0_eq

def box19929_4_gram7 : Tree 12 := .close 28 0x43104096609460b2b06290629281608164806180821082b661a4869190818471a18061808130a18761949174817380734371437081707130
private theorem box19929_4_gram7_checked : box19929_4_gram7.checkToFrom row19929Orientation.signs (fun _ => false) box19929_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box19929_4_gram7_run (by decide +kernel)

def box19929_4_gram5 : Tree 12 := .split 0 0x0 0 7 (171875338896324) box19929_4_gram6 box19929_4_gram7
private theorem box19929_4_gram5_checked : box19929_4_gram5.checkToFrom row19929Orientation.signs (fun _ => false) box19929_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box19929_4_gram5_run box19929_4_gram5_left_eq box19929_4_gram5_right_eq box19929_4_gram6_checked box19929_4_gram7_checked

def box19929_4_gram3 : Tree 12 := .split 2 0x80736480 0 10 (-142058073182867) box19929_4_gram4 box19929_4_gram5
private theorem box19929_4_gram3_checked : box19929_4_gram3.checkToFrom row19929Orientation.signs (fun _ => false) box19929_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box19929_4_gram3_run box19929_4_gram3_left_eq box19929_4_gram3_right_eq box19929_4_gram4_checked box19929_4_gram5_checked

def box19929_4_gram1 : Tree 12 := .split 28 0xa387a8b376a370a3a873b25363b260b2b1329271b05161203210a38772a6a8b3a2b3a873b25372532153b13221303210a387a8b3a873b253 0 7 (137746179212538) box19929_4_gram2 box19929_4_gram3
private theorem box19929_4_gram1_checked : box19929_4_gram1.checkToFrom row19929Orientation.signs (fun _ => false) box19929_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box19929_4_gram1_run box19929_4_gram1_left_eq box19929_4_gram1_right_eq box19929_4_gram2_checked box19929_4_gram3_checked

private def box19929_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_4_gram0_right.bind (run row19929Orientation.signs 18 0x40a660a460b2b062a06264b0b42042a660a4a2b3b0a3b253a05150216480a13021303210))).map Grid.toRows)
private def box19929_4_gram8_run0 : Option (Grid 12) := box19929_4_gram8_run0Rows.map Grid.ofRows
private theorem box19929_4_gram8_run0_eq : (box19929_4_gram0_right.bind (run row19929Orientation.signs 18 0x40a660a460b2b062a06264b0b42042a660a4a2b3b0a3b253a05150216480a13021303210)) = box19929_4_gram8_run0 := by decide +kernel

private theorem box19929_4_gram8_run : box19929_4_gram0_right.bind (run row19929Orientation.signs 18 0x40a660a460b2b062a06264b0b42042a660a4a2b3b0a3b253a05150216480a13021303210) = box19929_4_gram8_run0 :=
  box19929_4_gram8_run0_eq

def box19929_4_gram8 : Tree 12 := .close 18 0x40a660a460b2b062a06264b0b42042a660a4a2b3b0a3b253a05150216480a13021303210
private theorem box19929_4_gram8_checked : box19929_4_gram8.checkToFrom row19929Orientation.signs (fun _ => false) box19929_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box19929_4_gram8_run (by decide +kernel)

def box19929_4_gram0 : Tree 12 := .split 68 0xa38784a5a8b385a3a873a153215360b2b051a051502121303210a387a8b3a5b3a873b253a1532153b13221303210a387a8b3a5b3a87321303210a387a8b3a873b25321533210a387a8b3a873a387a8b3a8732153603221303210a387a8b3a873215363b2a387a8b3a873b2539041321086b963b8a387b2659174a8b3b08321533251753121303210 0 10 (-78111647785623) box19929_4_gram1 box19929_4_gram8
private theorem box19929_4_gram0_checked : box19929_4_gram0.checkToFrom row19929Orientation.signs (fun _ => false) box19929_4_start = true :=
  Tree.checkToFrom_split_eq box19929_4_gram0_run box19929_4_gram0_left_eq box19929_4_gram0_right_eq box19929_4_gram1_checked box19929_4_gram8_checked

def box19929_4 : CoherenceTree 12 := .box box19929_4_gram0

theorem box19929_4_checked : box19929_4.withAngles row19929Pattern row19929Orientation.signs row19929Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19929Pattern) (s := row19929Orientation.signs) (cuts := row19929Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box19929_4_gram0)
    box19929_4_start_eq box19929_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
