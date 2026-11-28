module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24044Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24044Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 24044 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box24044_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row24044Pattern row24044Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box24044_6_start : Option (Grid 12) := box24044_6_startRows.map Grid.ofRows
private theorem box24044_6_start_eq : (some (angleStart row24044Pattern row24044Cuts (208221114021707, 208590549928640))) = box24044_6_start := by decide +kernel

private def box24044_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_6_start.bind (run row24044Orientation.signs 13 0x324042534321213032108051502121303210738585b1b0412140))).map Grid.toRows)
private def box24044_6_gram0_run0 : Option (Grid 12) := box24044_6_gram0_run0Rows.map Grid.ofRows
private theorem box24044_6_gram0_run0_eq : (box24044_6_start.bind (run row24044Orientation.signs 13 0x324042534321213032108051502121303210738585b1b0412140)) = box24044_6_gram0_run0 := by decide +kernel

private theorem box24044_6_gram0_run : box24044_6_start.bind (run row24044Orientation.signs 13 0x324042534321213032108051502121303210738585b1b0412140) = box24044_6_gram0_run0 :=
  box24044_6_gram0_run0_eq

private def box24044_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_6_gram0_run0 0 0 3 11 (-124451640168306) false).map Grid.toRows)
private def box24044_6_gram0_left : Option (Grid 12) := box24044_6_gram0_leftRows.map Grid.ofRows
private theorem box24044_6_gram0_left_eq : splitChild? row24044Orientation.signs box24044_6_gram0_run0 0 0 3 11 (-124451640168306) false = box24044_6_gram0_left := by decide +kernel

private def box24044_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_6_gram0_run0 0 0 3 11 (-124451640168306) true).map Grid.toRows)
private def box24044_6_gram0_right : Option (Grid 12) := box24044_6_gram0_rightRows.map Grid.ofRows
private theorem box24044_6_gram0_right_eq : splitChild? row24044Orientation.signs box24044_6_gram0_run0 0 0 3 11 (-124451640168306) true = box24044_6_gram0_right := by decide +kernel

private def box24044_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_6_gram0_left.bind (run row24044Orientation.signs 15 0x82534253405143215021324021304321324021304253215353b150b1b031))).map Grid.toRows)
private def box24044_6_gram1_run0 : Option (Grid 12) := box24044_6_gram1_run0Rows.map Grid.ofRows
private theorem box24044_6_gram1_run0_eq : (box24044_6_gram0_left.bind (run row24044Orientation.signs 15 0x82534253405143215021324021304321324021304253215353b150b1b031)) = box24044_6_gram1_run0 := by decide +kernel

private theorem box24044_6_gram1_run : box24044_6_gram0_left.bind (run row24044Orientation.signs 15 0x82534253405143215021324021304321324021304253215353b150b1b031) = box24044_6_gram1_run0 :=
  box24044_6_gram1_run0_eq

private def box24044_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_6_gram1_run0 0 0 3 11 (-140415759435291) false).map Grid.toRows)
private def box24044_6_gram1_left : Option (Grid 12) := box24044_6_gram1_leftRows.map Grid.ofRows
private theorem box24044_6_gram1_left_eq : splitChild? row24044Orientation.signs box24044_6_gram1_run0 0 0 3 11 (-140415759435291) false = box24044_6_gram1_left := by decide +kernel

private def box24044_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_6_gram1_run0 0 0 3 11 (-140415759435291) true).map Grid.toRows)
private def box24044_6_gram1_right : Option (Grid 12) := box24044_6_gram1_rightRows.map Grid.ofRows
private theorem box24044_6_gram1_right_eq : splitChild? row24044Orientation.signs box24044_6_gram1_run0 0 0 3 11 (-140415759435291) true = box24044_6_gram1_right := by decide +kernel

private def box24044_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_6_gram1_left.bind (run row24044Orientation.signs 1 0xb031))).map Grid.toRows)
private def box24044_6_gram2_run0 : Option (Grid 12) := box24044_6_gram2_run0Rows.map Grid.ofRows
private theorem box24044_6_gram2_run0_eq : (box24044_6_gram1_left.bind (run row24044Orientation.signs 1 0xb031)) = box24044_6_gram2_run0 := by decide +kernel

private theorem box24044_6_gram2_run : box24044_6_gram1_left.bind (run row24044Orientation.signs 1 0xb031) = box24044_6_gram2_run0 :=
  box24044_6_gram2_run0_eq

def box24044_6_gram2 : Tree 12 := .close 1 0xb031
private theorem box24044_6_gram2_checked : box24044_6_gram2.checkToFrom row24044Orientation.signs (fun _ => false) box24044_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box24044_6_gram2_run (by decide +kernel)

private def box24044_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_6_gram1_right.bind (run row24044Orientation.signs 32 0xa875a8b4a5b4ba60a0979785a0949762764275327032b6906490a9609240a0726072a9627642a0b17385a185a87576a4ba84a0547532743285b150216490324021307420a296a2b5a9857385a875ba84849381939183425321537532703295b185b184b1b25140514321502194b09240324021307385a87585b48493819391839083425384b140514321502194b03240213098b391b381b380b3b0834253215395439043843280b1b05140514321502132402130))).map Grid.toRows)
private def box24044_6_gram3_run0 : Option (Grid 12) := box24044_6_gram3_run0Rows.map Grid.ofRows
private theorem box24044_6_gram3_run0_eq : (box24044_6_gram1_right.bind (run row24044Orientation.signs 32 0xa875a8b4a5b4ba60a0979785a0949762764275327032b6906490a9609240a0726072a9627642a0b17385a185a87576a4ba84a0547532743285b150216490324021307420a296a2b5a9857385a875ba84849381939183425321537532703295b185b184b1b25140514321502194b09240324021307385a87585b48493819391839083425384b140514321502194b03240213098b391b381b380b3b0834253215395439043843280b1b05140514321502132402130)) = box24044_6_gram3_run0 := by decide +kernel

private def box24044_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_6_gram3_run0.bind (run row24044Orientation.signs 32 0xa875a8b4a5b4ba60a0979785a0949762764275327032b6906490a9609240a0726072a9627642a0b17385a185a87576a4ba84a0547532743285b150216490324021307420a296a2b5a9857385a875ba84849381939183425321537532703295b185b184b1b25140514321502194b0924032402130))).map Grid.toRows)
private def box24044_6_gram3_run32 : Option (Grid 12) := box24044_6_gram3_run32Rows.map Grid.ofRows
private theorem box24044_6_gram3_run32_eq : (box24044_6_gram3_run0.bind (run row24044Orientation.signs 32 0xa875a8b4a5b4ba60a0979785a0949762764275327032b6906490a9609240a0726072a9627642a0b17385a185a87576a4ba84a0547532743285b150216490324021307420a296a2b5a9857385a875ba84849381939183425321537532703295b185b184b1b25140514321502194b0924032402130)) = box24044_6_gram3_run32 := by decide +kernel

private def box24044_6_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_6_gram3_run32.bind (run row24044Orientation.signs 26 0xa875a8b4a5b4ba60a0979785a0949762764275327032b6906490a9609240a0726072a9627642a0b17385a185a87576a4ba84a054))).map Grid.toRows)
private def box24044_6_gram3_run64 : Option (Grid 12) := box24044_6_gram3_run64Rows.map Grid.ofRows
private theorem box24044_6_gram3_run64_eq : (box24044_6_gram3_run32.bind (run row24044Orientation.signs 26 0xa875a8b4a5b4ba60a0979785a0949762764275327032b6906490a9609240a0726072a9627642a0b17385a185a87576a4ba84a054)) = box24044_6_gram3_run64 := by decide +kernel

private theorem box24044_6_gram3_run : box24044_6_gram1_right.bind (run row24044Orientation.signs 90 0xa875a8b4a5b4ba60a0979785a0949762764275327032b6906490a9609240a0726072a9627642a0b17385a185a87576a4ba84a0547532743285b150216490324021307420a296a2b5a9857385a875ba84849381939183425321537532703295b185b184b1b25140514321502194b09240324021307385a87585b48493819391839083425384b140514321502194b03240213098b391b381b380b3b0834253215395439043843280b1b05140514321502132402130) = box24044_6_gram3_run64 :=
  run_from_eq row24044Orientation.signs 32 58 0xa875a8b4a5b4ba60a0979785a0949762764275327032b6906490a9609240a0726072a9627642a0b17385a185a87576a4ba84a0547532743285b150216490324021307420a296a2b5a9857385a875ba84849381939183425321537532703295b185b184b1b25140514321502194b09240324021307385a87585b48493819391839083425384b140514321502194b03240213098b391b381b380b3b0834253215395439043843280b1b05140514321502132402130 box24044_6_gram3_run0_eq (run_from_eq row24044Orientation.signs 32 26 0xa875a8b4a5b4ba60a0979785a0949762764275327032b6906490a9609240a0726072a9627642a0b17385a185a87576a4ba84a0547532743285b150216490324021307420a296a2b5a9857385a875ba84849381939183425321537532703295b185b184b1b25140514321502194b0924032402130 box24044_6_gram3_run32_eq (box24044_6_gram3_run64_eq))

def box24044_6_gram3 : Tree 12 := .close 90 0xa875a8b4a5b4ba60a0979785a0949762764275327032b6906490a9609240a0726072a9627642a0b17385a185a87576a4ba84a0547532743285b150216490324021307420a296a2b5a9857385a875ba84849381939183425321537532703295b185b184b1b25140514321502194b09240324021307385a87585b48493819391839083425384b140514321502194b03240213098b391b381b380b3b0834253215395439043843280b1b05140514321502132402130
private theorem box24044_6_gram3_checked : box24044_6_gram3.checkToFrom row24044Orientation.signs (fun _ => false) box24044_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box24044_6_gram3_run (by decide +kernel)

def box24044_6_gram1 : Tree 12 := .split 15 0x82534253405143215021324021304321324021304253215353b150b1b031 3 11 (-140415759435291) box24044_6_gram2 box24044_6_gram3
private theorem box24044_6_gram1_checked : box24044_6_gram1.checkToFrom row24044Orientation.signs (fun _ => false) box24044_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box24044_6_gram1_run box24044_6_gram1_left_eq box24044_6_gram1_right_eq box24044_6_gram2_checked box24044_6_gram3_checked

private def box24044_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_6_gram0_right.bind (run row24044Orientation.signs 32 0x4253703232404253b05140514321502121402130324042534051432150212140213032404253405143215021214021303240425380b1b0514051432150212130))).map Grid.toRows)
private def box24044_6_gram4_run0 : Option (Grid 12) := box24044_6_gram4_run0Rows.map Grid.ofRows
private theorem box24044_6_gram4_run0_eq : (box24044_6_gram0_right.bind (run row24044Orientation.signs 32 0x4253703232404253b05140514321502121402130324042534051432150212140213032404253405143215021214021303240425380b1b0514051432150212130)) = box24044_6_gram4_run0 := by decide +kernel

private theorem box24044_6_gram4_run : box24044_6_gram0_right.bind (run row24044Orientation.signs 32 0x4253703232404253b05140514321502121402130324042534051432150212140213032404253405143215021214021303240425380b1b0514051432150212130) = box24044_6_gram4_run0 :=
  box24044_6_gram4_run0_eq

private def box24044_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_6_gram4_run0 0 0 3 11 (-108108040684403) false).map Grid.toRows)
private def box24044_6_gram4_left : Option (Grid 12) := box24044_6_gram4_leftRows.map Grid.ofRows
private theorem box24044_6_gram4_left_eq : splitChild? row24044Orientation.signs box24044_6_gram4_run0 0 0 3 11 (-108108040684403) false = box24044_6_gram4_left := by decide +kernel

private def box24044_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_6_gram4_run0 0 0 3 11 (-108108040684403) true).map Grid.toRows)
private def box24044_6_gram4_right : Option (Grid 12) := box24044_6_gram4_rightRows.map Grid.ofRows
private theorem box24044_6_gram4_right_eq : splitChild? row24044Orientation.signs box24044_6_gram4_run0 0 0 3 11 (-108108040684403) true = box24044_6_gram4_right := by decide +kernel

private def box24044_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_6_gram4_left.bind (run row24044Orientation.signs 30 0x946294b0924064a774a676a44253924390437642743253b143b1405194b064b0b69064903240742053104310908380b150b140b1b03198b381b3b083))).map Grid.toRows)
private def box24044_6_gram5_run0 : Option (Grid 12) := box24044_6_gram5_run0Rows.map Grid.ofRows
private theorem box24044_6_gram5_run0_eq : (box24044_6_gram4_left.bind (run row24044Orientation.signs 30 0x946294b0924064a774a676a44253924390437642743253b143b1405194b064b0b69064903240742053104310908380b150b140b1b03198b381b3b083)) = box24044_6_gram5_run0 := by decide +kernel

private theorem box24044_6_gram5_run : box24044_6_gram4_left.bind (run row24044Orientation.signs 30 0x946294b0924064a774a676a44253924390437642743253b143b1405194b064b0b69064903240742053104310908380b150b140b1b03198b381b3b083) = box24044_6_gram5_run0 :=
  box24044_6_gram5_run0_eq

def box24044_6_gram5 : Tree 12 := .close 30 0x946294b0924064a774a676a44253924390437642743253b143b1405194b064b0b69064903240742053104310908380b150b140b1b03198b381b3b083
private theorem box24044_6_gram5_checked : box24044_6_gram5.checkToFrom row24044Orientation.signs (fun _ => false) box24044_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box24044_6_gram5_run (by decide +kernel)

private def box24044_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_6_gram4_right.bind (run row24044Orientation.signs 1 0xb031))).map Grid.toRows)
private def box24044_6_gram6_run0 : Option (Grid 12) := box24044_6_gram6_run0Rows.map Grid.ofRows
private theorem box24044_6_gram6_run0_eq : (box24044_6_gram4_right.bind (run row24044Orientation.signs 1 0xb031)) = box24044_6_gram6_run0 := by decide +kernel

private theorem box24044_6_gram6_run : box24044_6_gram4_right.bind (run row24044Orientation.signs 1 0xb031) = box24044_6_gram6_run0 :=
  box24044_6_gram6_run0_eq

def box24044_6_gram6 : Tree 12 := .close 1 0xb031
private theorem box24044_6_gram6_checked : box24044_6_gram6.checkToFrom row24044Orientation.signs (fun _ => false) box24044_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box24044_6_gram6_run (by decide +kernel)

def box24044_6_gram4 : Tree 12 := .split 32 0x4253703232404253b05140514321502121402130324042534051432150212140213032404253405143215021214021303240425380b1b0514051432150212130 3 11 (-108108040684403) box24044_6_gram5 box24044_6_gram6
private theorem box24044_6_gram4_checked : box24044_6_gram4.checkToFrom row24044Orientation.signs (fun _ => false) box24044_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box24044_6_gram4_run box24044_6_gram4_left_eq box24044_6_gram4_right_eq box24044_6_gram5_checked box24044_6_gram6_checked

def box24044_6_gram0 : Tree 12 := .split 13 0x324042534321213032108051502121303210738585b1b0412140 3 11 (-124451640168306) box24044_6_gram1 box24044_6_gram4
private theorem box24044_6_gram0_checked : box24044_6_gram0.checkToFrom row24044Orientation.signs (fun _ => false) box24044_6_start = true :=
  Tree.checkToFrom_split_eq box24044_6_gram0_run box24044_6_gram0_left_eq box24044_6_gram0_right_eq box24044_6_gram1_checked box24044_6_gram4_checked

def box24044_6 : CoherenceTree 12 := .box box24044_6_gram0

theorem box24044_6_checked : box24044_6.withAngles row24044Pattern row24044Orientation.signs row24044Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row24044Pattern) (s := row24044Orientation.signs) (cuts := row24044Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box24044_6_gram0)
    box24044_6_start_eq box24044_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
