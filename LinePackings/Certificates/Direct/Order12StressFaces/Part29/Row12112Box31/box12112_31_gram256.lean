module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

/-! # Gram checks for row 12112 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_31_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram200_right.bind (run row12112Orientation.signs 7 0x7532752172837263863251322130))).map Grid.toRows)
private def box12112_31_gram256_run0 : Option (Grid 12) := box12112_31_gram256_run0Rows.map Grid.ofRows
private theorem box12112_31_gram256_run0_eq : (box12112_31_gram200_right.bind (run row12112Orientation.signs 7 0x7532752172837263863251322130)) = box12112_31_gram256_run0 := by decide +kernel

private theorem box12112_31_gram256_run : box12112_31_gram200_right.bind (run row12112Orientation.signs 7 0x7532752172837263863251322130) = box12112_31_gram256_run0 :=
  box12112_31_gram256_run0_eq

private def box12112_31_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram256_run0 0 0 3 6 (-12912544200996) false).map Grid.toRows)
private def box12112_31_gram256_left : Option (Grid 12) := box12112_31_gram256_leftRows.map Grid.ofRows
private theorem box12112_31_gram256_left_eq : splitChild? row12112Orientation.signs box12112_31_gram256_run0 0 0 3 6 (-12912544200996) false = box12112_31_gram256_left := by decide +kernel

private def box12112_31_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram256_run0 0 0 3 6 (-12912544200996) true).map Grid.toRows)
private def box12112_31_gram256_right : Option (Grid 12) := box12112_31_gram256_rightRows.map Grid.ofRows
private theorem box12112_31_gram256_right_eq : splitChild? row12112Orientation.signs box12112_31_gram256_run0 0 0 3 6 (-12912544200996) true = box12112_31_gram256_right := by decide +kernel

private def box12112_31_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram256_left.bind (run row12112Orientation.signs 5 0x92868673863261326032))).map Grid.toRows)
private def box12112_31_gram257_run0 : Option (Grid 12) := box12112_31_gram257_run0Rows.map Grid.ofRows
private theorem box12112_31_gram257_run0_eq : (box12112_31_gram256_left.bind (run row12112Orientation.signs 5 0x92868673863261326032)) = box12112_31_gram257_run0 := by decide +kernel

private theorem box12112_31_gram257_run : box12112_31_gram256_left.bind (run row12112Orientation.signs 5 0x92868673863261326032) = box12112_31_gram257_run0 :=
  box12112_31_gram257_run0_eq

private def box12112_31_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram257_run0 0 0 2 8 (-153676122173987) false).map Grid.toRows)
private def box12112_31_gram257_left : Option (Grid 12) := box12112_31_gram257_leftRows.map Grid.ofRows
private theorem box12112_31_gram257_left_eq : splitChild? row12112Orientation.signs box12112_31_gram257_run0 0 0 2 8 (-153676122173987) false = box12112_31_gram257_left := by decide +kernel

private def box12112_31_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram257_run0 0 0 2 8 (-153676122173987) true).map Grid.toRows)
private def box12112_31_gram257_right : Option (Grid 12) := box12112_31_gram257_rightRows.map Grid.ofRows
private theorem box12112_31_gram257_right_eq : splitChild? row12112Orientation.signs box12112_31_gram257_run0 0 0 2 8 (-153676122173987) true = box12112_31_gram257_right := by decide +kernel

private def box12112_31_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram257_left.bind (run row12112Orientation.signs 7 0x7196768391837183938286328132))).map Grid.toRows)
private def box12112_31_gram258_run0 : Option (Grid 12) := box12112_31_gram258_run0Rows.map Grid.ofRows
private theorem box12112_31_gram258_run0_eq : (box12112_31_gram257_left.bind (run row12112Orientation.signs 7 0x7196768391837183938286328132)) = box12112_31_gram258_run0 := by decide +kernel

private theorem box12112_31_gram258_run : box12112_31_gram257_left.bind (run row12112Orientation.signs 7 0x7196768391837183938286328132) = box12112_31_gram258_run0 :=
  box12112_31_gram258_run0_eq

def box12112_31_gram258 : Tree 12 := .close 7 0x7196768391837183938286328132
private theorem box12112_31_gram258_checked : box12112_31_gram258.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram257_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram258_run (by decide +kernel)

private def box12112_31_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram257_right.bind (run row12112Orientation.signs 30 0x326161946481849064804081907181968193918386929362849192868692927192868193918386929362927191729062713270329271928672858132))).map Grid.toRows)
private def box12112_31_gram259_run0 : Option (Grid 12) := box12112_31_gram259_run0Rows.map Grid.ofRows
private theorem box12112_31_gram259_run0_eq : (box12112_31_gram257_right.bind (run row12112Orientation.signs 30 0x326161946481849064804081907181968193918386929362849192868692927192868193918386929362927191729062713270329271928672858132)) = box12112_31_gram259_run0 := by decide +kernel

private theorem box12112_31_gram259_run : box12112_31_gram257_right.bind (run row12112Orientation.signs 30 0x326161946481849064804081907181968193918386929362849192868692927192868193918386929362927191729062713270329271928672858132) = box12112_31_gram259_run0 :=
  box12112_31_gram259_run0_eq

def box12112_31_gram259 : Tree 12 := .close 30 0x326161946481849064804081907181968193918386929362849192868692927192868193918386929362927191729062713270329271928672858132
private theorem box12112_31_gram259_checked : box12112_31_gram259.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram257_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram259_run (by decide +kernel)

def box12112_31_gram257 : Tree 12 := .split 5 0x92868673863261326032 2 8 (-153676122173987) box12112_31_gram258 box12112_31_gram259
private theorem box12112_31_gram257_checked : box12112_31_gram257.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram256_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram257_run box12112_31_gram257_left_eq box12112_31_gram257_right_eq box12112_31_gram258_checked box12112_31_gram259_checked

private def box12112_31_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram256_right.bind (run row12112Orientation.signs 3 0x936292716132))).map Grid.toRows)
private def box12112_31_gram260_run0 : Option (Grid 12) := box12112_31_gram260_run0Rows.map Grid.ofRows
private theorem box12112_31_gram260_run0_eq : (box12112_31_gram256_right.bind (run row12112Orientation.signs 3 0x936292716132)) = box12112_31_gram260_run0 := by decide +kernel

private theorem box12112_31_gram260_run : box12112_31_gram256_right.bind (run row12112Orientation.signs 3 0x936292716132) = box12112_31_gram260_run0 :=
  box12112_31_gram260_run0_eq

private def box12112_31_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram260_run0 0 0 2 8 (-153676122173987) false).map Grid.toRows)
private def box12112_31_gram260_left : Option (Grid 12) := box12112_31_gram260_leftRows.map Grid.ofRows
private theorem box12112_31_gram260_left_eq : splitChild? row12112Orientation.signs box12112_31_gram260_run0 0 0 2 8 (-153676122173987) false = box12112_31_gram260_left := by decide +kernel

private def box12112_31_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram260_run0 0 0 2 8 (-153676122173987) true).map Grid.toRows)
private def box12112_31_gram260_right : Option (Grid 12) := box12112_31_gram260_rightRows.map Grid.ofRows
private theorem box12112_31_gram260_right_eq : splitChild? row12112Orientation.signs box12112_31_gram260_run0 0 0 2 8 (-153676122173987) true = box12112_31_gram260_right := by decide +kernel

private def box12112_31_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram260_left.bind (run row12112Orientation.signs 4 0x8196918386328132))).map Grid.toRows)
private def box12112_31_gram261_run0 : Option (Grid 12) := box12112_31_gram261_run0Rows.map Grid.ofRows
private theorem box12112_31_gram261_run0_eq : (box12112_31_gram260_left.bind (run row12112Orientation.signs 4 0x8196918386328132)) = box12112_31_gram261_run0 := by decide +kernel

private theorem box12112_31_gram261_run : box12112_31_gram260_left.bind (run row12112Orientation.signs 4 0x8196918386328132) = box12112_31_gram261_run0 :=
  box12112_31_gram261_run0_eq

def box12112_31_gram261 : Tree 12 := .close 4 0x8196918386328132
private theorem box12112_31_gram261_checked : box12112_31_gram261.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram260_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram261_run (by decide +kernel)

private def box12112_31_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram260_right.bind (run row12112Orientation.signs 3 0x928686737285))).map Grid.toRows)
private def box12112_31_gram262_run0 : Option (Grid 12) := box12112_31_gram262_run0Rows.map Grid.ofRows
private theorem box12112_31_gram262_run0_eq : (box12112_31_gram260_right.bind (run row12112Orientation.signs 3 0x928686737285)) = box12112_31_gram262_run0 := by decide +kernel

private theorem box12112_31_gram262_run : box12112_31_gram260_right.bind (run row12112Orientation.signs 3 0x928686737285) = box12112_31_gram262_run0 :=
  box12112_31_gram262_run0_eq

private def box12112_31_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram262_run0 0 0 2 3 (48142616650169) false).map Grid.toRows)
private def box12112_31_gram262_left : Option (Grid 12) := box12112_31_gram262_leftRows.map Grid.ofRows
private theorem box12112_31_gram262_left_eq : splitChild? row12112Orientation.signs box12112_31_gram262_run0 0 0 2 3 (48142616650169) false = box12112_31_gram262_left := by decide +kernel

private def box12112_31_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram262_run0 0 0 2 3 (48142616650169) true).map Grid.toRows)
private def box12112_31_gram262_right : Option (Grid 12) := box12112_31_gram262_rightRows.map Grid.ofRows
private theorem box12112_31_gram262_right_eq : splitChild? row12112Orientation.signs box12112_31_gram262_run0 0 0 2 3 (48142616650169) true = box12112_31_gram262_right := by decide +kernel

private def box12112_31_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram262_left.bind (run row12112Orientation.signs 26 0x31606310619464916481849091839362906240819271849181969286918393628652815265328132713261325132603292712130))).map Grid.toRows)
private def box12112_31_gram263_run0 : Option (Grid 12) := box12112_31_gram263_run0Rows.map Grid.ofRows
private theorem box12112_31_gram263_run0_eq : (box12112_31_gram262_left.bind (run row12112Orientation.signs 26 0x31606310619464916481849091839362906240819271849181969286918393628652815265328132713261325132603292712130)) = box12112_31_gram263_run0 := by decide +kernel

private theorem box12112_31_gram263_run : box12112_31_gram262_left.bind (run row12112Orientation.signs 26 0x31606310619464916481849091839362906240819271849181969286918393628652815265328132713261325132603292712130) = box12112_31_gram263_run0 :=
  box12112_31_gram263_run0_eq

def box12112_31_gram263 : Tree 12 := .close 26 0x31606310619464916481849091839362906240819271849181969286918393628652815265328132713261325132603292712130
private theorem box12112_31_gram263_checked : box12112_31_gram263.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram262_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram263_run (by decide +kernel)

private def box12112_31_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram262_right.bind (run row12112Orientation.signs 8 0x61988196918381528632813261322130))).map Grid.toRows)
private def box12112_31_gram264_run0 : Option (Grid 12) := box12112_31_gram264_run0Rows.map Grid.ofRows
private theorem box12112_31_gram264_run0_eq : (box12112_31_gram262_right.bind (run row12112Orientation.signs 8 0x61988196918381528632813261322130)) = box12112_31_gram264_run0 := by decide +kernel

private theorem box12112_31_gram264_run : box12112_31_gram262_right.bind (run row12112Orientation.signs 8 0x61988196918381528632813261322130) = box12112_31_gram264_run0 :=
  box12112_31_gram264_run0_eq

def box12112_31_gram264 : Tree 12 := .close 8 0x61988196918381528632813261322130
private theorem box12112_31_gram264_checked : box12112_31_gram264.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram262_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram264_run (by decide +kernel)

def box12112_31_gram262 : Tree 12 := .split 3 0x928686737285 2 3 (48142616650169) box12112_31_gram263 box12112_31_gram264
private theorem box12112_31_gram262_checked : box12112_31_gram262.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram260_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram262_run box12112_31_gram262_left_eq box12112_31_gram262_right_eq box12112_31_gram263_checked box12112_31_gram264_checked

def box12112_31_gram260 : Tree 12 := .split 3 0x936292716132 2 8 (-153676122173987) box12112_31_gram261 box12112_31_gram262
private theorem box12112_31_gram260_checked : box12112_31_gram260.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram256_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram260_run box12112_31_gram260_left_eq box12112_31_gram260_right_eq box12112_31_gram261_checked box12112_31_gram262_checked

def box12112_31_gram256 : Tree 12 := .split 7 0x7532752172837263863251322130 3 6 (-12912544200996) box12112_31_gram257 box12112_31_gram260
theorem box12112_31_gram256_checked : box12112_31_gram256.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram200_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram256_run box12112_31_gram256_left_eq box12112_31_gram256_right_eq box12112_31_gram257_checked box12112_31_gram260_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
