module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19932Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19932Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19932 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19932_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19932Pattern row19932Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box19932_11_start : Option (Grid 12) := box19932_11_startRows.map Grid.ofRows
private theorem box19932_11_start_eq : (some (angleStart row19932Pattern row19932Cuts (208590549928640, 208959985835573))) = box19932_11_start := by decide +kernel

private def box19932_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_11_start.bind (run row19932Orientation.signs 17 0x213032102153321021303210215365b22130321063a7a9b695b6a974215321303210))).map Grid.toRows)
private def box19932_11_gram0_run0 : Option (Grid 12) := box19932_11_gram0_run0Rows.map Grid.ofRows
private theorem box19932_11_gram0_run0_eq : (box19932_11_start.bind (run row19932Orientation.signs 17 0x213032102153321021303210215365b22130321063a7a9b695b6a974215321303210)) = box19932_11_gram0_run0 := by decide +kernel

private theorem box19932_11_gram0_run : box19932_11_start.bind (run row19932Orientation.signs 17 0x213032102153321021303210215365b22130321063a7a9b695b6a974215321303210) = box19932_11_gram0_run0 :=
  box19932_11_gram0_run0_eq

private def box19932_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_11_gram0_run0 0 0 3 6 (103107571433114) false).map Grid.toRows)
private def box19932_11_gram0_left : Option (Grid 12) := box19932_11_gram0_leftRows.map Grid.ofRows
private theorem box19932_11_gram0_left_eq : splitChild? row19932Orientation.signs box19932_11_gram0_run0 0 0 3 6 (103107571433114) false = box19932_11_gram0_left := by decide +kernel

private def box19932_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_11_gram0_run0 0 0 3 6 (103107571433114) true).map Grid.toRows)
private def box19932_11_gram0_right : Option (Grid 12) := box19932_11_gram0_rightRows.map Grid.ofRows
private theorem box19932_11_gram0_right_eq : splitChild? row19932Orientation.signs box19932_11_gram0_run0 0 0 3 6 (103107571433114) true = box19932_11_gram0_right := by decide +kernel

private def box19932_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_11_gram0_left.bind (run row19932Orientation.signs 20 0x60325021213032102153213032102153213032102153213032102153213032106153215321303210))).map Grid.toRows)
private def box19932_11_gram1_run0 : Option (Grid 12) := box19932_11_gram1_run0Rows.map Grid.ofRows
private theorem box19932_11_gram1_run0_eq : (box19932_11_gram0_left.bind (run row19932Orientation.signs 20 0x60325021213032102153213032102153213032102153213032102153213032106153215321303210)) = box19932_11_gram1_run0 := by decide +kernel

private theorem box19932_11_gram1_run : box19932_11_gram0_left.bind (run row19932Orientation.signs 20 0x60325021213032102153213032102153213032102153213032102153213032106153215321303210) = box19932_11_gram1_run0 :=
  box19932_11_gram1_run0_eq

private def box19932_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_11_gram1_run0 0 0 0 6 (118641699201776) false).map Grid.toRows)
private def box19932_11_gram1_left : Option (Grid 12) := box19932_11_gram1_leftRows.map Grid.ofRows
private theorem box19932_11_gram1_left_eq : splitChild? row19932Orientation.signs box19932_11_gram1_run0 0 0 0 6 (118641699201776) false = box19932_11_gram1_left := by decide +kernel

private def box19932_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_11_gram1_run0 0 0 0 6 (118641699201776) true).map Grid.toRows)
private def box19932_11_gram1_right : Option (Grid 12) := box19932_11_gram1_rightRows.map Grid.ofRows
private theorem box19932_11_gram1_right_eq : splitChild? row19932Orientation.signs box19932_11_gram1_run0 0 0 0 6 (118641699201776) true = box19932_11_gram1_right := by decide +kernel

private def box19932_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_11_gram1_left.bind (run row19932Orientation.signs 32 0x6310615360535362653253616351503153606130321021966094506361539062653260329271536163515360613021303210219664756094907472536153906265326032547192717561536172616351753190315360613021303210647593659574917472536153215365326032957154717561536163517531536061302130321091a4615321536032536163515360613021303210a176615321536532536163516130))).map Grid.toRows)
private def box19932_11_gram2_run0 : Option (Grid 12) := box19932_11_gram2_run0Rows.map Grid.ofRows
private theorem box19932_11_gram2_run0_eq : (box19932_11_gram1_left.bind (run row19932Orientation.signs 32 0x6310615360535362653253616351503153606130321021966094506361539062653260329271536163515360613021303210219664756094907472536153906265326032547192717561536172616351753190315360613021303210647593659574917472536153215365326032957154717561536163517531536061302130321091a4615321536032536163515360613021303210a176615321536532536163516130)) = box19932_11_gram2_run0 := by decide +kernel

private def box19932_11_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_11_gram2_run0.bind (run row19932Orientation.signs 32 0x63106153605353626532536163515031536061303210219660945063615390626532603292715361635153606130213032102196647560949074725361539062653260325471927175615361726163517531903153606130213032106475936595749174))).map Grid.toRows)
private def box19932_11_gram2_run32 : Option (Grid 12) := box19932_11_gram2_run32Rows.map Grid.ofRows
private theorem box19932_11_gram2_run32_eq : (box19932_11_gram2_run0.bind (run row19932Orientation.signs 32 0x63106153605353626532536163515031536061303210219660945063615390626532603292715361635153606130213032102196647560949074725361539062653260325471927175615361726163517531903153606130213032106475936595749174)) = box19932_11_gram2_run32 := by decide +kernel

private def box19932_11_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_11_gram2_run32.bind (run row19932Orientation.signs 18 0x631061536053536265325361635150315360613032102196609450636153906265326032))).map Grid.toRows)
private def box19932_11_gram2_run64 : Option (Grid 12) := box19932_11_gram2_run64Rows.map Grid.ofRows
private theorem box19932_11_gram2_run64_eq : (box19932_11_gram2_run32.bind (run row19932Orientation.signs 18 0x631061536053536265325361635150315360613032102196609450636153906265326032)) = box19932_11_gram2_run64 := by decide +kernel

private theorem box19932_11_gram2_run : box19932_11_gram1_left.bind (run row19932Orientation.signs 82 0x6310615360535362653253616351503153606130321021966094506361539062653260329271536163515360613021303210219664756094907472536153906265326032547192717561536172616351753190315360613021303210647593659574917472536153215365326032957154717561536163517531536061302130321091a4615321536032536163515360613021303210a176615321536532536163516130) = box19932_11_gram2_run64 :=
  run_from_eq row19932Orientation.signs 32 50 0x6310615360535362653253616351503153606130321021966094506361539062653260329271536163515360613021303210219664756094907472536153906265326032547192717561536172616351753190315360613021303210647593659574917472536153215365326032957154717561536163517531536061302130321091a4615321536032536163515360613021303210a176615321536532536163516130 box19932_11_gram2_run0_eq (run_from_eq row19932Orientation.signs 32 18 0x63106153605353626532536163515031536061303210219660945063615390626532603292715361635153606130213032102196647560949074725361539062653260325471927175615361726163517531903153606130213032106475936595749174 box19932_11_gram2_run32_eq (box19932_11_gram2_run64_eq))

def box19932_11_gram2 : Tree 12 := .close 82 0x6310615360535362653253616351503153606130321021966094506361539062653260329271536163515360613021303210219664756094907472536153906265326032547192717561536172616351753190315360613021303210647593659574917472536153215365326032957154717561536163517531536061302130321091a4615321536032536163515360613021303210a176615321536532536163516130
private theorem box19932_11_gram2_checked : box19932_11_gram2.checkToFrom row19932Orientation.signs (fun _ => false) box19932_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box19932_11_gram2_run (by decide +kernel)

private theorem box19932_11_gram3_run : box19932_11_gram1_right.bind (run row19932Orientation.signs 0 0x0) = box19932_11_gram1_right :=
  run_from_zero row19932Orientation.signs 0 box19932_11_gram1_right

private def box19932_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_11_gram1_right 0 0 3 6 (65394931767721) false).map Grid.toRows)
private def box19932_11_gram3_left : Option (Grid 12) := box19932_11_gram3_leftRows.map Grid.ofRows
private theorem box19932_11_gram3_left_eq : splitChild? row19932Orientation.signs box19932_11_gram1_right 0 0 3 6 (65394931767721) false = box19932_11_gram3_left := by decide +kernel

private def box19932_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_11_gram1_right 0 0 3 6 (65394931767721) true).map Grid.toRows)
private def box19932_11_gram3_right : Option (Grid 12) := box19932_11_gram3_rightRows.map Grid.ofRows
private theorem box19932_11_gram3_right_eq : splitChild? row19932Orientation.signs box19932_11_gram1_right 0 0 3 6 (65394931767721) true = box19932_11_gram3_right := by decide +kernel

private def box19932_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_11_gram3_left.bind (run row19932Orientation.signs 3 0x726370636153))).map Grid.toRows)
private def box19932_11_gram4_run0 : Option (Grid 12) := box19932_11_gram4_run0Rows.map Grid.ofRows
private theorem box19932_11_gram4_run0_eq : (box19932_11_gram3_left.bind (run row19932Orientation.signs 3 0x726370636153)) = box19932_11_gram4_run0 := by decide +kernel

private theorem box19932_11_gram4_run : box19932_11_gram3_left.bind (run row19932Orientation.signs 3 0x726370636153) = box19932_11_gram4_run0 :=
  box19932_11_gram4_run0_eq

private def box19932_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_11_gram4_run0 0 0 0 6 (153069864693984) false).map Grid.toRows)
private def box19932_11_gram4_left : Option (Grid 12) := box19932_11_gram4_leftRows.map Grid.ofRows
private theorem box19932_11_gram4_left_eq : splitChild? row19932Orientation.signs box19932_11_gram4_run0 0 0 0 6 (153069864693984) false = box19932_11_gram4_left := by decide +kernel

private def box19932_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_11_gram4_run0 0 0 0 6 (153069864693984) true).map Grid.toRows)
private def box19932_11_gram4_right : Option (Grid 12) := box19932_11_gram4_rightRows.map Grid.ofRows
private theorem box19932_11_gram4_right_eq : splitChild? row19932Orientation.signs box19932_11_gram4_run0 0 0 0 6 (153069864693984) true = box19932_11_gram4_right := by decide +kernel

private def box19932_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_11_gram4_left.bind (run row19932Orientation.signs 32 0x2153536253612130321021966194917491737490719021309310321097a6219661947094a97491749074917374907190a940931064a997a690749062927190317260a940a07670949062937192719041917491a4a17672606130))).map Grid.toRows)
private def box19932_11_gram5_run0 : Option (Grid 12) := box19932_11_gram5_run0Rows.map Grid.ofRows
private theorem box19932_11_gram5_run0_eq : (box19932_11_gram4_left.bind (run row19932Orientation.signs 32 0x2153536253612130321021966194917491737490719021309310321097a6219661947094a97491749074917374907190a940931064a997a690749062927190317260a940a07670949062937192719041917491a4a17672606130)) = box19932_11_gram5_run0 := by decide +kernel

private def box19932_11_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_11_gram5_run0.bind (run row19932Orientation.signs 13 0x2153536253612130321021966194917491737490719021309310))).map Grid.toRows)
private def box19932_11_gram5_run32 : Option (Grid 12) := box19932_11_gram5_run32Rows.map Grid.ofRows
private theorem box19932_11_gram5_run32_eq : (box19932_11_gram5_run0.bind (run row19932Orientation.signs 13 0x2153536253612130321021966194917491737490719021309310)) = box19932_11_gram5_run32 := by decide +kernel

private theorem box19932_11_gram5_run : box19932_11_gram4_left.bind (run row19932Orientation.signs 45 0x2153536253612130321021966194917491737490719021309310321097a6219661947094a97491749074917374907190a940931064a997a690749062927190317260a940a07670949062937192719041917491a4a17672606130) = box19932_11_gram5_run32 :=
  run_from_eq row19932Orientation.signs 32 13 0x2153536253612130321021966194917491737490719021309310321097a6219661947094a97491749074917374907190a940931064a997a690749062927190317260a940a07670949062937192719041917491a4a17672606130 box19932_11_gram5_run0_eq (box19932_11_gram5_run32_eq)

def box19932_11_gram5 : Tree 12 := .close 45 0x2153536253612130321021966194917491737490719021309310321097a6219661947094a97491749074917374907190a940931064a997a690749062927190317260a940a07670949062937192719041917491a4a17672606130
private theorem box19932_11_gram5_checked : box19932_11_gram5.checkToFrom row19932Orientation.signs (fun _ => false) box19932_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box19932_11_gram5_run (by decide +kernel)

private def box19932_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_11_gram4_right.bind (run row19932Orientation.signs 5 0x50212130321021505062))).map Grid.toRows)
private def box19932_11_gram6_run0 : Option (Grid 12) := box19932_11_gram6_run0Rows.map Grid.ofRows
private theorem box19932_11_gram6_run0_eq : (box19932_11_gram4_right.bind (run row19932Orientation.signs 5 0x50212130321021505062)) = box19932_11_gram6_run0 := by decide +kernel

private theorem box19932_11_gram6_run : box19932_11_gram4_right.bind (run row19932Orientation.signs 5 0x50212130321021505062) = box19932_11_gram6_run0 :=
  box19932_11_gram6_run0_eq

def box19932_11_gram6 : Tree 12 := .close 5 0x50212130321021505062
private theorem box19932_11_gram6_checked : box19932_11_gram6.checkToFrom row19932Orientation.signs (fun _ => false) box19932_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box19932_11_gram6_run (by decide +kernel)

def box19932_11_gram4 : Tree 12 := .split 3 0x726370636153 0 6 (153069864693984) box19932_11_gram5 box19932_11_gram6
private theorem box19932_11_gram4_checked : box19932_11_gram4.checkToFrom row19932Orientation.signs (fun _ => false) box19932_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box19932_11_gram4_run box19932_11_gram4_left_eq box19932_11_gram4_right_eq box19932_11_gram5_checked box19932_11_gram6_checked

private def box19932_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_11_gram3_right.bind (run row19932Orientation.signs 5 0x53626532321021535362))).map Grid.toRows)
private def box19932_11_gram7_run0 : Option (Grid 12) := box19932_11_gram7_run0Rows.map Grid.ofRows
private theorem box19932_11_gram7_run0_eq : (box19932_11_gram3_right.bind (run row19932Orientation.signs 5 0x53626532321021535362)) = box19932_11_gram7_run0 := by decide +kernel

private theorem box19932_11_gram7_run : box19932_11_gram3_right.bind (run row19932Orientation.signs 5 0x53626532321021535362) = box19932_11_gram7_run0 :=
  box19932_11_gram7_run0_eq

def box19932_11_gram7 : Tree 12 := .close 5 0x53626532321021535362
private theorem box19932_11_gram7_checked : box19932_11_gram7.checkToFrom row19932Orientation.signs (fun _ => false) box19932_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box19932_11_gram7_run (by decide +kernel)

def box19932_11_gram3 : Tree 12 := .split 0 0x0 3 6 (65394931767721) box19932_11_gram4 box19932_11_gram7
private theorem box19932_11_gram3_checked : box19932_11_gram3.checkToFrom row19932Orientation.signs (fun _ => false) box19932_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box19932_11_gram3_run box19932_11_gram3_left_eq box19932_11_gram3_right_eq box19932_11_gram4_checked box19932_11_gram7_checked

def box19932_11_gram1 : Tree 12 := .split 20 0x60325021213032102153213032102153213032102153213032102153213032106153215321303210 0 6 (118641699201776) box19932_11_gram2 box19932_11_gram3
private theorem box19932_11_gram1_checked : box19932_11_gram1.checkToFrom row19932Orientation.signs (fun _ => false) box19932_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box19932_11_gram1_run box19932_11_gram1_left_eq box19932_11_gram1_right_eq box19932_11_gram2_checked box19932_11_gram3_checked

private def box19932_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_11_gram0_right.bind (run row19932Orientation.signs 17 0x60526532536160516531502121306120321061532153536260526532603250213210))).map Grid.toRows)
private def box19932_11_gram8_run0 : Option (Grid 12) := box19932_11_gram8_run0Rows.map Grid.ofRows
private theorem box19932_11_gram8_run0_eq : (box19932_11_gram0_right.bind (run row19932Orientation.signs 17 0x60526532536160516531502121306120321061532153536260526532603250213210)) = box19932_11_gram8_run0 := by decide +kernel

private theorem box19932_11_gram8_run : box19932_11_gram0_right.bind (run row19932Orientation.signs 17 0x60526532536160516531502121306120321061532153536260526532603250213210) = box19932_11_gram8_run0 :=
  box19932_11_gram8_run0_eq

def box19932_11_gram8 : Tree 12 := .close 17 0x60526532536160516531502121306120321061532153536260526532603250213210
private theorem box19932_11_gram8_checked : box19932_11_gram8.checkToFrom row19932Orientation.signs (fun _ => false) box19932_11_gram0_right = true :=
  Tree.checkToFrom_close_eq box19932_11_gram8_run (by decide +kernel)

def box19932_11_gram0 : Tree 12 := .split 17 0x213032102153321021303210215365b22130321063a7a9b695b6a974215321303210 3 6 (103107571433114) box19932_11_gram1 box19932_11_gram8
private theorem box19932_11_gram0_checked : box19932_11_gram0.checkToFrom row19932Orientation.signs (fun _ => false) box19932_11_start = true :=
  Tree.checkToFrom_split_eq box19932_11_gram0_run box19932_11_gram0_left_eq box19932_11_gram0_right_eq box19932_11_gram1_checked box19932_11_gram8_checked

def box19932_11 : CoherenceTree 12 := .box box19932_11_gram0

theorem box19932_11_checked : box19932_11.withAngles row19932Pattern row19932Orientation.signs row19932Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19932Pattern) (s := row19932Orientation.signs) (cuts := row19932Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box19932_11_gram0)
    box19932_11_start_eq box19932_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
