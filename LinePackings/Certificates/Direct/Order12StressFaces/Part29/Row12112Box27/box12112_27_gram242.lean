module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

/-! # Gram checks for row 12112 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_27_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram212_right.bind (run row12112Orientation.signs 9 0x753272859271752172837263863251322130))).map Grid.toRows)
private def box12112_27_gram242_run0 : Option (Grid 12) := box12112_27_gram242_run0Rows.map Grid.ofRows
private theorem box12112_27_gram242_run0_eq : (box12112_27_gram212_right.bind (run row12112Orientation.signs 9 0x753272859271752172837263863251322130)) = box12112_27_gram242_run0 := by decide +kernel

private theorem box12112_27_gram242_run : box12112_27_gram212_right.bind (run row12112Orientation.signs 9 0x753272859271752172837263863251322130) = box12112_27_gram242_run0 :=
  box12112_27_gram242_run0_eq

private def box12112_27_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram242_run0 0 0 3 6 (-14799633971490) false).map Grid.toRows)
private def box12112_27_gram242_left : Option (Grid 12) := box12112_27_gram242_leftRows.map Grid.ofRows
private theorem box12112_27_gram242_left_eq : splitChild? row12112Orientation.signs box12112_27_gram242_run0 0 0 3 6 (-14799633971490) false = box12112_27_gram242_left := by decide +kernel

private def box12112_27_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram242_run0 0 0 3 6 (-14799633971490) true).map Grid.toRows)
private def box12112_27_gram242_right : Option (Grid 12) := box12112_27_gram242_rightRows.map Grid.ofRows
private theorem box12112_27_gram242_right_eq : splitChild? row12112Orientation.signs box12112_27_gram242_run0 0 0 3 6 (-14799633971490) true = box12112_27_gram242_right := by decide +kernel

private def box12112_27_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram242_left.bind (run row12112Orientation.signs 4 0x8673936286326132))).map Grid.toRows)
private def box12112_27_gram243_run0 : Option (Grid 12) := box12112_27_gram243_run0Rows.map Grid.ofRows
private theorem box12112_27_gram243_run0_eq : (box12112_27_gram242_left.bind (run row12112Orientation.signs 4 0x8673936286326132)) = box12112_27_gram243_run0 := by decide +kernel

private theorem box12112_27_gram243_run : box12112_27_gram242_left.bind (run row12112Orientation.signs 4 0x8673936286326132) = box12112_27_gram243_run0 :=
  box12112_27_gram243_run0_eq

private def box12112_27_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram243_run0 0 0 2 8 (-152481891742646) false).map Grid.toRows)
private def box12112_27_gram243_left : Option (Grid 12) := box12112_27_gram243_leftRows.map Grid.ofRows
private theorem box12112_27_gram243_left_eq : splitChild? row12112Orientation.signs box12112_27_gram243_run0 0 0 2 8 (-152481891742646) false = box12112_27_gram243_left := by decide +kernel

private def box12112_27_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram243_run0 0 0 2 8 (-152481891742646) true).map Grid.toRows)
private def box12112_27_gram243_right : Option (Grid 12) := box12112_27_gram243_rightRows.map Grid.ofRows
private theorem box12112_27_gram243_right_eq : splitChild? row12112Orientation.signs box12112_27_gram243_run0 0 0 2 8 (-152481891742646) true = box12112_27_gram243_right := by decide +kernel

private def box12112_27_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram243_left.bind (run row12112Orientation.signs 6 0x619881969183815286328132))).map Grid.toRows)
private def box12112_27_gram244_run0 : Option (Grid 12) := box12112_27_gram244_run0Rows.map Grid.ofRows
private theorem box12112_27_gram244_run0_eq : (box12112_27_gram243_left.bind (run row12112Orientation.signs 6 0x619881969183815286328132)) = box12112_27_gram244_run0 := by decide +kernel

private theorem box12112_27_gram244_run : box12112_27_gram243_left.bind (run row12112Orientation.signs 6 0x619881969183815286328132) = box12112_27_gram244_run0 :=
  box12112_27_gram244_run0_eq

def box12112_27_gram244 : Tree 12 := .close 6 0x619881969183815286328132
private theorem box12112_27_gram244_checked : box12112_27_gram244.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram243_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram244_run (by decide +kernel)

private def box12112_27_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram243_right.bind (run row12112Orientation.signs 5 0x71329286728591838132))).map Grid.toRows)
private def box12112_27_gram245_run0 : Option (Grid 12) := box12112_27_gram245_run0Rows.map Grid.ofRows
private theorem box12112_27_gram245_run0_eq : (box12112_27_gram243_right.bind (run row12112Orientation.signs 5 0x71329286728591838132)) = box12112_27_gram245_run0 := by decide +kernel

private theorem box12112_27_gram245_run : box12112_27_gram243_right.bind (run row12112Orientation.signs 5 0x71329286728591838132) = box12112_27_gram245_run0 :=
  box12112_27_gram245_run0_eq

private def box12112_27_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram245_run0 0 0 2 3 (46802205454293) false).map Grid.toRows)
private def box12112_27_gram245_left : Option (Grid 12) := box12112_27_gram245_leftRows.map Grid.ofRows
private theorem box12112_27_gram245_left_eq : splitChild? row12112Orientation.signs box12112_27_gram245_run0 0 0 2 3 (46802205454293) false = box12112_27_gram245_left := by decide +kernel

private def box12112_27_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram245_run0 0 0 2 3 (46802205454293) true).map Grid.toRows)
private def box12112_27_gram245_right : Option (Grid 12) := box12112_27_gram245_rightRows.map Grid.ofRows
private theorem box12112_27_gram245_right_eq : splitChild? row12112Orientation.signs box12112_27_gram245_run0 0 0 2 3 (46802205454293) true = box12112_27_gram245_right := by decide +kernel

private def box12112_27_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram245_left.bind (run row12112Orientation.signs 18 0x619464816480805250328491819691839362506286528152653281326132603292712130))).map Grid.toRows)
private def box12112_27_gram246_run0 : Option (Grid 12) := box12112_27_gram246_run0Rows.map Grid.ofRows
private theorem box12112_27_gram246_run0_eq : (box12112_27_gram245_left.bind (run row12112Orientation.signs 18 0x619464816480805250328491819691839362506286528152653281326132603292712130)) = box12112_27_gram246_run0 := by decide +kernel

private theorem box12112_27_gram246_run : box12112_27_gram245_left.bind (run row12112Orientation.signs 18 0x619464816480805250328491819691839362506286528152653281326132603292712130) = box12112_27_gram246_run0 :=
  box12112_27_gram246_run0_eq

def box12112_27_gram246 : Tree 12 := .close 18 0x619464816480805250328491819691839362506286528152653281326132603292712130
private theorem box12112_27_gram246_checked : box12112_27_gram246.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram245_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram246_run (by decide +kernel)

private def box12112_27_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram245_right.bind (run row12112Orientation.signs 4 0x8296863292712130))).map Grid.toRows)
private def box12112_27_gram247_run0 : Option (Grid 12) := box12112_27_gram247_run0Rows.map Grid.ofRows
private theorem box12112_27_gram247_run0_eq : (box12112_27_gram245_right.bind (run row12112Orientation.signs 4 0x8296863292712130)) = box12112_27_gram247_run0 := by decide +kernel

private theorem box12112_27_gram247_run : box12112_27_gram245_right.bind (run row12112Orientation.signs 4 0x8296863292712130) = box12112_27_gram247_run0 :=
  box12112_27_gram247_run0_eq

def box12112_27_gram247 : Tree 12 := .close 4 0x8296863292712130
private theorem box12112_27_gram247_checked : box12112_27_gram247.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram245_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram247_run (by decide +kernel)

def box12112_27_gram245 : Tree 12 := .split 5 0x71329286728591838132 2 3 (46802205454293) box12112_27_gram246 box12112_27_gram247
private theorem box12112_27_gram245_checked : box12112_27_gram245.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram243_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram245_run box12112_27_gram245_left_eq box12112_27_gram245_right_eq box12112_27_gram246_checked box12112_27_gram247_checked

def box12112_27_gram243 : Tree 12 := .split 4 0x8673936286326132 2 8 (-152481891742646) box12112_27_gram244 box12112_27_gram245
private theorem box12112_27_gram243_checked : box12112_27_gram243.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram242_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram243_run box12112_27_gram243_left_eq box12112_27_gram243_right_eq box12112_27_gram244_checked box12112_27_gram245_checked

private def box12112_27_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram242_right.bind (run row12112Orientation.signs 3 0x867393626132))).map Grid.toRows)
private def box12112_27_gram248_run0 : Option (Grid 12) := box12112_27_gram248_run0Rows.map Grid.ofRows
private theorem box12112_27_gram248_run0_eq : (box12112_27_gram242_right.bind (run row12112Orientation.signs 3 0x867393626132)) = box12112_27_gram248_run0 := by decide +kernel

private theorem box12112_27_gram248_run : box12112_27_gram242_right.bind (run row12112Orientation.signs 3 0x867393626132) = box12112_27_gram248_run0 :=
  box12112_27_gram248_run0_eq

private def box12112_27_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram248_run0 0 0 2 8 (-152481891742646) false).map Grid.toRows)
private def box12112_27_gram248_left : Option (Grid 12) := box12112_27_gram248_leftRows.map Grid.ofRows
private theorem box12112_27_gram248_left_eq : splitChild? row12112Orientation.signs box12112_27_gram248_run0 0 0 2 8 (-152481891742646) false = box12112_27_gram248_left := by decide +kernel

private def box12112_27_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram248_run0 0 0 2 8 (-152481891742646) true).map Grid.toRows)
private def box12112_27_gram248_right : Option (Grid 12) := box12112_27_gram248_rightRows.map Grid.ofRows
private theorem box12112_27_gram248_right_eq : splitChild? row12112Orientation.signs box12112_27_gram248_run0 0 0 2 8 (-152481891742646) true = box12112_27_gram248_right := by decide +kernel

private def box12112_27_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram248_left.bind (run row12112Orientation.signs 6 0x619881969183815286328132))).map Grid.toRows)
private def box12112_27_gram249_run0 : Option (Grid 12) := box12112_27_gram249_run0Rows.map Grid.ofRows
private theorem box12112_27_gram249_run0_eq : (box12112_27_gram248_left.bind (run row12112Orientation.signs 6 0x619881969183815286328132)) = box12112_27_gram249_run0 := by decide +kernel

private theorem box12112_27_gram249_run : box12112_27_gram248_left.bind (run row12112Orientation.signs 6 0x619881969183815286328132) = box12112_27_gram249_run0 :=
  box12112_27_gram249_run0_eq

def box12112_27_gram249 : Tree 12 := .close 6 0x619881969183815286328132
private theorem box12112_27_gram249_checked : box12112_27_gram249.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram248_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram249_run (by decide +kernel)

private def box12112_27_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram248_right.bind (run row12112Orientation.signs 5 0x92868673763271327285))).map Grid.toRows)
private def box12112_27_gram250_run0 : Option (Grid 12) := box12112_27_gram250_run0Rows.map Grid.ofRows
private theorem box12112_27_gram250_run0_eq : (box12112_27_gram248_right.bind (run row12112Orientation.signs 5 0x92868673763271327285)) = box12112_27_gram250_run0 := by decide +kernel

private theorem box12112_27_gram250_run : box12112_27_gram248_right.bind (run row12112Orientation.signs 5 0x92868673763271327285) = box12112_27_gram250_run0 :=
  box12112_27_gram250_run0_eq

private def box12112_27_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram250_run0 0 0 2 3 (46802205454293) false).map Grid.toRows)
private def box12112_27_gram250_left : Option (Grid 12) := box12112_27_gram250_leftRows.map Grid.ofRows
private theorem box12112_27_gram250_left_eq : splitChild? row12112Orientation.signs box12112_27_gram250_run0 0 0 2 3 (46802205454293) false = box12112_27_gram250_left := by decide +kernel

private def box12112_27_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram250_run0 0 0 2 3 (46802205454293) true).map Grid.toRows)
private def box12112_27_gram250_right : Option (Grid 12) := box12112_27_gram250_rightRows.map Grid.ofRows
private theorem box12112_27_gram250_right_eq : splitChild? row12112Orientation.signs box12112_27_gram250_run0 0 0 2 3 (46802205454293) true = box12112_27_gram250_right := by decide +kernel

private def box12112_27_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram250_left.bind (run row12112Orientation.signs 28 0x6194649164818490648091839362906240819271907184918196928672839183706393629062865281526532813261325132603292712130))).map Grid.toRows)
private def box12112_27_gram251_run0 : Option (Grid 12) := box12112_27_gram251_run0Rows.map Grid.ofRows
private theorem box12112_27_gram251_run0_eq : (box12112_27_gram250_left.bind (run row12112Orientation.signs 28 0x6194649164818490648091839362906240819271907184918196928672839183706393629062865281526532813261325132603292712130)) = box12112_27_gram251_run0 := by decide +kernel

private theorem box12112_27_gram251_run : box12112_27_gram250_left.bind (run row12112Orientation.signs 28 0x6194649164818490648091839362906240819271907184918196928672839183706393629062865281526532813261325132603292712130) = box12112_27_gram251_run0 :=
  box12112_27_gram251_run0_eq

def box12112_27_gram251 : Tree 12 := .close 28 0x6194649164818490648091839362906240819271907184918196928672839183706393629062865281526532813261325132603292712130
private theorem box12112_27_gram251_checked : box12112_27_gram251.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram250_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram251_run (by decide +kernel)

private def box12112_27_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram250_right.bind (run row12112Orientation.signs 16 0x8096908180316031619881969183867390628152863276328132613260322130))).map Grid.toRows)
private def box12112_27_gram252_run0 : Option (Grid 12) := box12112_27_gram252_run0Rows.map Grid.ofRows
private theorem box12112_27_gram252_run0_eq : (box12112_27_gram250_right.bind (run row12112Orientation.signs 16 0x8096908180316031619881969183867390628152863276328132613260322130)) = box12112_27_gram252_run0 := by decide +kernel

private theorem box12112_27_gram252_run : box12112_27_gram250_right.bind (run row12112Orientation.signs 16 0x8096908180316031619881969183867390628152863276328132613260322130) = box12112_27_gram252_run0 :=
  box12112_27_gram252_run0_eq

def box12112_27_gram252 : Tree 12 := .close 16 0x8096908180316031619881969183867390628152863276328132613260322130
private theorem box12112_27_gram252_checked : box12112_27_gram252.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram250_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram252_run (by decide +kernel)

def box12112_27_gram250 : Tree 12 := .split 5 0x92868673763271327285 2 3 (46802205454293) box12112_27_gram251 box12112_27_gram252
private theorem box12112_27_gram250_checked : box12112_27_gram250.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram248_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram250_run box12112_27_gram250_left_eq box12112_27_gram250_right_eq box12112_27_gram251_checked box12112_27_gram252_checked

def box12112_27_gram248 : Tree 12 := .split 3 0x867393626132 2 8 (-152481891742646) box12112_27_gram249 box12112_27_gram250
private theorem box12112_27_gram248_checked : box12112_27_gram248.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram242_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram248_run box12112_27_gram248_left_eq box12112_27_gram248_right_eq box12112_27_gram249_checked box12112_27_gram250_checked

def box12112_27_gram242 : Tree 12 := .split 9 0x753272859271752172837263863251322130 3 6 (-14799633971490) box12112_27_gram243 box12112_27_gram248
theorem box12112_27_gram242_checked : box12112_27_gram242.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram212_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram242_run box12112_27_gram242_left_eq box12112_27_gram242_right_eq box12112_27_gram243_checked box12112_27_gram248_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
