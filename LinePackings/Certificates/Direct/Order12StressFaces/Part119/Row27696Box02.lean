module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27696 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27696_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27696Pattern row27696Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box27696_2_start : Option (Grid 12) := box27696_2_startRows.map Grid.ofRows
private theorem box27696_2_start_eq : (some (angleStart row27696Pattern row27696Cuts (204896190859312, 205265626766245))) = box27696_2_start := by decide +kernel

private def box27696_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_2_start.bind (run row27696Orientation.signs 18 0xb365b5933210b365b59321303210b36521303210b586b386a69573959863856385312130))).map Grid.toRows)
private def box27696_2_gram0_run0 : Option (Grid 12) := box27696_2_gram0_run0Rows.map Grid.ofRows
private theorem box27696_2_gram0_run0_eq : (box27696_2_start.bind (run row27696Orientation.signs 18 0xb365b5933210b365b59321303210b36521303210b586b386a69573959863856385312130)) = box27696_2_gram0_run0 := by decide +kernel

private theorem box27696_2_gram0_run : box27696_2_start.bind (run row27696Orientation.signs 18 0xb365b5933210b365b59321303210b36521303210b586b386a69573959863856385312130) = box27696_2_gram0_run0 :=
  box27696_2_gram0_run0_eq

private def box27696_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_2_gram0_run0 0 0 7 11 (-111046945961444) false).map Grid.toRows)
private def box27696_2_gram0_left : Option (Grid 12) := box27696_2_gram0_leftRows.map Grid.ofRows
private theorem box27696_2_gram0_left_eq : splitChild? row27696Orientation.signs box27696_2_gram0_run0 0 0 7 11 (-111046945961444) false = box27696_2_gram0_left := by decide +kernel

private def box27696_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_2_gram0_run0 0 0 7 11 (-111046945961444) true).map Grid.toRows)
private def box27696_2_gram0_right : Option (Grid 12) := box27696_2_gram0_rightRows.map Grid.ofRows
private theorem box27696_2_gram0_right_eq : splitChild? row27696Orientation.signs box27696_2_gram0_run0 0 0 7 11 (-111046945961444) true = box27696_2_gram0_right := by decide +kernel

private def box27696_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_2_gram0_left.bind (run row27696Orientation.signs 11 0xa985985385baa8b7b7969753765375ba73b8b79676b2))).map Grid.toRows)
private def box27696_2_gram1_run0 : Option (Grid 12) := box27696_2_gram1_run0Rows.map Grid.ofRows
private theorem box27696_2_gram1_run0_eq : (box27696_2_gram0_left.bind (run row27696Orientation.signs 11 0xa985985385baa8b7b7969753765375ba73b8b79676b2)) = box27696_2_gram1_run0 := by decide +kernel

private theorem box27696_2_gram1_run : box27696_2_gram0_left.bind (run row27696Orientation.signs 11 0xa985985385baa8b7b7969753765375ba73b8b79676b2) = box27696_2_gram1_run0 :=
  box27696_2_gram1_run0_eq

def box27696_2_gram1 : Tree 12 := .close 11 0xa985985385baa8b7b7969753765375ba73b8b79676b2
private theorem box27696_2_gram1_checked : box27696_2_gram1.checkToFrom row27696Orientation.signs (fun _ => false) box27696_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box27696_2_gram1_run (by decide +kernel)

private def box27696_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_2_gram0_right.bind (run row27696Orientation.signs 24 0xa3b86185a863985385baa3b8a863a653a3b8b184b193a863a653a3b8a895a3959185985385baa3b8a895985385baa8b7))).map Grid.toRows)
private def box27696_2_gram2_run0 : Option (Grid 12) := box27696_2_gram2_run0Rows.map Grid.ofRows
private theorem box27696_2_gram2_run0_eq : (box27696_2_gram0_right.bind (run row27696Orientation.signs 24 0xa3b86185a863985385baa3b8a863a653a3b8b184b193a863a653a3b8a895a3959185985385baa3b8a895985385baa8b7)) = box27696_2_gram2_run0 := by decide +kernel

private theorem box27696_2_gram2_run : box27696_2_gram0_right.bind (run row27696Orientation.signs 24 0xa3b86185a863985385baa3b8a863a653a3b8b184b193a863a653a3b8a895a3959185985385baa3b8a895985385baa8b7) = box27696_2_gram2_run0 :=
  box27696_2_gram2_run0_eq

private def box27696_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_2_gram2_run0 0 0 6 7 (91041561669303) false).map Grid.toRows)
private def box27696_2_gram2_left : Option (Grid 12) := box27696_2_gram2_leftRows.map Grid.ofRows
private theorem box27696_2_gram2_left_eq : splitChild? row27696Orientation.signs box27696_2_gram2_run0 0 0 6 7 (91041561669303) false = box27696_2_gram2_left := by decide +kernel

private def box27696_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_2_gram2_run0 0 0 6 7 (91041561669303) true).map Grid.toRows)
private def box27696_2_gram2_right : Option (Grid 12) := box27696_2_gram2_rightRows.map Grid.ofRows
private theorem box27696_2_gram2_right_eq : splitChild? row27696Orientation.signs box27696_2_gram2_run0 0 0 6 7 (91041561669303) true = box27696_2_gram2_right := by decide +kernel

private def box27696_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_2_gram2_left.bind (run row27696Orientation.signs 4 0x75a3756373867186))).map Grid.toRows)
private def box27696_2_gram3_run0 : Option (Grid 12) := box27696_2_gram3_run0Rows.map Grid.ofRows
private theorem box27696_2_gram3_run0_eq : (box27696_2_gram2_left.bind (run row27696Orientation.signs 4 0x75a3756373867186)) = box27696_2_gram3_run0 := by decide +kernel

private theorem box27696_2_gram3_run : box27696_2_gram2_left.bind (run row27696Orientation.signs 4 0x75a3756373867186) = box27696_2_gram3_run0 :=
  box27696_2_gram3_run0_eq

private def box27696_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_2_gram3_run0 0 0 7 11 (-63937605559043) false).map Grid.toRows)
private def box27696_2_gram3_left : Option (Grid 12) := box27696_2_gram3_leftRows.map Grid.ofRows
private theorem box27696_2_gram3_left_eq : splitChild? row27696Orientation.signs box27696_2_gram3_run0 0 0 7 11 (-63937605559043) false = box27696_2_gram3_left := by decide +kernel

private def box27696_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_2_gram3_run0 0 0 7 11 (-63937605559043) true).map Grid.toRows)
private def box27696_2_gram3_right : Option (Grid 12) := box27696_2_gram3_rightRows.map Grid.ofRows
private theorem box27696_2_gram3_right_eq : splitChild? row27696Orientation.signs box27696_2_gram3_run0 0 0 7 11 (-63937605559043) true = box27696_2_gram3_right := by decide +kernel

private theorem box27696_2_gram4_run : box27696_2_gram3_left.bind (run row27696Orientation.signs 0 0x0) = box27696_2_gram3_left :=
  run_from_zero row27696Orientation.signs 0 box27696_2_gram3_left

private def box27696_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_2_gram3_left 0 0 6 7 (61223139654561) false).map Grid.toRows)
private def box27696_2_gram4_left : Option (Grid 12) := box27696_2_gram4_leftRows.map Grid.ofRows
private theorem box27696_2_gram4_left_eq : splitChild? row27696Orientation.signs box27696_2_gram3_left 0 0 6 7 (61223139654561) false = box27696_2_gram4_left := by decide +kernel

private def box27696_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_2_gram3_left 0 0 6 7 (61223139654561) true).map Grid.toRows)
private def box27696_2_gram4_right : Option (Grid 12) := box27696_2_gram4_rightRows.map Grid.ofRows
private theorem box27696_2_gram4_right_eq : splitChild? row27696Orientation.signs box27696_2_gram3_left 0 0 6 7 (61223139654561) true = box27696_2_gram4_right := by decide +kernel

private def box27696_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_2_gram4_left.bind (run row27696Orientation.signs 5 0xa37673a5a365a6737563))).map Grid.toRows)
private def box27696_2_gram5_run0 : Option (Grid 12) := box27696_2_gram5_run0Rows.map Grid.ofRows
private theorem box27696_2_gram5_run0_eq : (box27696_2_gram4_left.bind (run row27696Orientation.signs 5 0xa37673a5a365a6737563)) = box27696_2_gram5_run0 := by decide +kernel

private theorem box27696_2_gram5_run : box27696_2_gram4_left.bind (run row27696Orientation.signs 5 0xa37673a5a365a6737563) = box27696_2_gram5_run0 :=
  box27696_2_gram5_run0_eq

def box27696_2_gram5 : Tree 12 := .close 5 0xa37673a5a365a6737563
private theorem box27696_2_gram5_checked : box27696_2_gram5.checkToFrom row27696Orientation.signs (fun _ => false) box27696_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box27696_2_gram5_run (by decide +kernel)

private def box27696_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_2_gram4_right.bind (run row27696Orientation.signs 4 0xa86375a3a6737386))).map Grid.toRows)
private def box27696_2_gram6_run0 : Option (Grid 12) := box27696_2_gram6_run0Rows.map Grid.ofRows
private theorem box27696_2_gram6_run0_eq : (box27696_2_gram4_right.bind (run row27696Orientation.signs 4 0xa86375a3a6737386)) = box27696_2_gram6_run0 := by decide +kernel

private theorem box27696_2_gram6_run : box27696_2_gram4_right.bind (run row27696Orientation.signs 4 0xa86375a3a6737386) = box27696_2_gram6_run0 :=
  box27696_2_gram6_run0_eq

private def box27696_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_2_gram6_run0 0 0 7 11 (-87492275760244) false).map Grid.toRows)
private def box27696_2_gram6_left : Option (Grid 12) := box27696_2_gram6_leftRows.map Grid.ofRows
private theorem box27696_2_gram6_left_eq : splitChild? row27696Orientation.signs box27696_2_gram6_run0 0 0 7 11 (-87492275760244) false = box27696_2_gram6_left := by decide +kernel

private def box27696_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_2_gram6_run0 0 0 7 11 (-87492275760244) true).map Grid.toRows)
private def box27696_2_gram6_right : Option (Grid 12) := box27696_2_gram6_rightRows.map Grid.ofRows
private theorem box27696_2_gram6_right_eq : splitChild? row27696Orientation.signs box27696_2_gram6_run0 0 0 7 11 (-87492275760244) true = box27696_2_gram6_right := by decide +kernel

private def box27696_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_2_gram6_left.bind (run row27696Orientation.signs 15 0x9765957475639753548175ba85a953a9a3b873b8b5a8b3a863a8a8b7b587))).map Grid.toRows)
private def box27696_2_gram7_run0 : Option (Grid 12) := box27696_2_gram7_run0Rows.map Grid.ofRows
private theorem box27696_2_gram7_run0_eq : (box27696_2_gram6_left.bind (run row27696Orientation.signs 15 0x9765957475639753548175ba85a953a9a3b873b8b5a8b3a863a8a8b7b587)) = box27696_2_gram7_run0 := by decide +kernel

private theorem box27696_2_gram7_run : box27696_2_gram6_left.bind (run row27696Orientation.signs 15 0x9765957475639753548175ba85a953a9a3b873b8b5a8b3a863a8a8b7b587) = box27696_2_gram7_run0 :=
  box27696_2_gram7_run0_eq

def box27696_2_gram7 : Tree 12 := .close 15 0x9765957475639753548175ba85a953a9a3b873b8b5a8b3a863a8a8b7b587
private theorem box27696_2_gram7_checked : box27696_2_gram7.checkToFrom row27696Orientation.signs (fun _ => false) box27696_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box27696_2_gram7_run (by decide +kernel)

private def box27696_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_2_gram6_right.bind (run row27696Orientation.signs 11 0x706360727062603173856185709485baa8b797b6b576))).map Grid.toRows)
private def box27696_2_gram8_run0 : Option (Grid 12) := box27696_2_gram8_run0Rows.map Grid.ofRows
private theorem box27696_2_gram8_run0_eq : (box27696_2_gram6_right.bind (run row27696Orientation.signs 11 0x706360727062603173856185709485baa8b797b6b576)) = box27696_2_gram8_run0 := by decide +kernel

private theorem box27696_2_gram8_run : box27696_2_gram6_right.bind (run row27696Orientation.signs 11 0x706360727062603173856185709485baa8b797b6b576) = box27696_2_gram8_run0 :=
  box27696_2_gram8_run0_eq

def box27696_2_gram8 : Tree 12 := .close 11 0x706360727062603173856185709485baa8b797b6b576
private theorem box27696_2_gram8_checked : box27696_2_gram8.checkToFrom row27696Orientation.signs (fun _ => false) box27696_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box27696_2_gram8_run (by decide +kernel)

def box27696_2_gram6 : Tree 12 := .split 4 0xa86375a3a6737386 7 11 (-87492275760244) box27696_2_gram7 box27696_2_gram8
private theorem box27696_2_gram6_checked : box27696_2_gram6.checkToFrom row27696Orientation.signs (fun _ => false) box27696_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box27696_2_gram6_run box27696_2_gram6_left_eq box27696_2_gram6_right_eq box27696_2_gram7_checked box27696_2_gram8_checked

def box27696_2_gram4 : Tree 12 := .split 0 0x0 6 7 (61223139654561) box27696_2_gram5 box27696_2_gram6
private theorem box27696_2_gram4_checked : box27696_2_gram4.checkToFrom row27696Orientation.signs (fun _ => false) box27696_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box27696_2_gram4_run box27696_2_gram4_left_eq box27696_2_gram4_right_eq box27696_2_gram5_checked box27696_2_gram6_checked

private def box27696_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_2_gram3_right.bind (run row27696Orientation.signs 14 0x312032a992a621b492a3a673a953a653a3b8a8b742b7b176b17571b4))).map Grid.toRows)
private def box27696_2_gram9_run0 : Option (Grid 12) := box27696_2_gram9_run0Rows.map Grid.ofRows
private theorem box27696_2_gram9_run0_eq : (box27696_2_gram3_right.bind (run row27696Orientation.signs 14 0x312032a992a621b492a3a673a953a653a3b8a8b742b7b176b17571b4)) = box27696_2_gram9_run0 := by decide +kernel

private theorem box27696_2_gram9_run : box27696_2_gram3_right.bind (run row27696Orientation.signs 14 0x312032a992a621b492a3a673a953a653a3b8a8b742b7b176b17571b4) = box27696_2_gram9_run0 :=
  box27696_2_gram9_run0_eq

def box27696_2_gram9 : Tree 12 := .close 14 0x312032a992a621b492a3a673a953a653a3b8a8b742b7b176b17571b4
private theorem box27696_2_gram9_checked : box27696_2_gram9.checkToFrom row27696Orientation.signs (fun _ => false) box27696_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box27696_2_gram9_run (by decide +kernel)

def box27696_2_gram3 : Tree 12 := .split 4 0x75a3756373867186 7 11 (-63937605559043) box27696_2_gram4 box27696_2_gram9
private theorem box27696_2_gram3_checked : box27696_2_gram3.checkToFrom row27696Orientation.signs (fun _ => false) box27696_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box27696_2_gram3_run box27696_2_gram3_left_eq box27696_2_gram3_right_eq box27696_2_gram4_checked box27696_2_gram9_checked

private def box27696_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_2_gram2_right.bind (run row27696Orientation.signs 32 0x917597a47194a974917491739762716292a07590a4909570a47097407130213075a932a970a9a09792767395a095978576857385987575a35073a051759097407385a19375637062736150616031))).map Grid.toRows)
private def box27696_2_gram10_run0 : Option (Grid 12) := box27696_2_gram10_run0Rows.map Grid.ofRows
private theorem box27696_2_gram10_run0_eq : (box27696_2_gram2_right.bind (run row27696Orientation.signs 32 0x917597a47194a974917491739762716292a07590a4909570a47097407130213075a932a970a9a09792767395a095978576857385987575a35073a051759097407385a19375637062736150616031)) = box27696_2_gram10_run0 := by decide +kernel

private def box27696_2_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_2_gram10_run0.bind (run row27696Orientation.signs 7 0x917597a47194a974917491739762))).map Grid.toRows)
private def box27696_2_gram10_run32 : Option (Grid 12) := box27696_2_gram10_run32Rows.map Grid.ofRows
private theorem box27696_2_gram10_run32_eq : (box27696_2_gram10_run0.bind (run row27696Orientation.signs 7 0x917597a47194a974917491739762)) = box27696_2_gram10_run32 := by decide +kernel

private theorem box27696_2_gram10_run : box27696_2_gram2_right.bind (run row27696Orientation.signs 39 0x917597a47194a974917491739762716292a07590a4909570a47097407130213075a932a970a9a09792767395a095978576857385987575a35073a051759097407385a19375637062736150616031) = box27696_2_gram10_run32 :=
  run_from_eq row27696Orientation.signs 32 7 0x917597a47194a974917491739762716292a07590a4909570a47097407130213075a932a970a9a09792767395a095978576857385987575a35073a051759097407385a19375637062736150616031 box27696_2_gram10_run0_eq (box27696_2_gram10_run32_eq)

def box27696_2_gram10 : Tree 12 := .close 39 0x917597a47194a974917491739762716292a07590a4909570a47097407130213075a932a970a9a09792767395a095978576857385987575a35073a051759097407385a19375637062736150616031
private theorem box27696_2_gram10_checked : box27696_2_gram10.checkToFrom row27696Orientation.signs (fun _ => false) box27696_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box27696_2_gram10_run (by decide +kernel)

def box27696_2_gram2 : Tree 12 := .split 24 0xa3b86185a863985385baa3b8a863a653a3b8b184b193a863a653a3b8a895a3959185985385baa3b8a895985385baa8b7 6 7 (91041561669303) box27696_2_gram3 box27696_2_gram10
private theorem box27696_2_gram2_checked : box27696_2_gram2.checkToFrom row27696Orientation.signs (fun _ => false) box27696_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27696_2_gram2_run box27696_2_gram2_left_eq box27696_2_gram2_right_eq box27696_2_gram3_checked box27696_2_gram10_checked

def box27696_2_gram0 : Tree 12 := .split 18 0xb365b5933210b365b59321303210b36521303210b586b386a69573959863856385312130 7 11 (-111046945961444) box27696_2_gram1 box27696_2_gram2
private theorem box27696_2_gram0_checked : box27696_2_gram0.checkToFrom row27696Orientation.signs (fun _ => false) box27696_2_start = true :=
  Tree.checkToFrom_split_eq box27696_2_gram0_run box27696_2_gram0_left_eq box27696_2_gram0_right_eq box27696_2_gram1_checked box27696_2_gram2_checked

def box27696_2 : CoherenceTree 12 := .box box27696_2_gram0

theorem box27696_2_checked : box27696_2.withAngles row27696Pattern row27696Orientation.signs row27696Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27696Pattern) (s := row27696Orientation.signs) (cuts := row27696Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27696_2_gram0)
    box27696_2_start_eq box27696_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
