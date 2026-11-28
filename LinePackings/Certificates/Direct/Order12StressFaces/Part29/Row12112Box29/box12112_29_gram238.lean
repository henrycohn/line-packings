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
private def box12112_29_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram210_right.bind (run row12112Orientation.signs 7 0x7532728575217283863251322130))).map Grid.toRows)
private def box12112_29_gram238_run0 : Option (Grid 12) := box12112_29_gram238_run0Rows.map Grid.ofRows
private theorem box12112_29_gram238_run0_eq : (box12112_29_gram210_right.bind (run row12112Orientation.signs 7 0x7532728575217283863251322130)) = box12112_29_gram238_run0 := by decide +kernel

private theorem box12112_29_gram238_run : box12112_29_gram210_right.bind (run row12112Orientation.signs 7 0x7532728575217283863251322130) = box12112_29_gram238_run0 :=
  box12112_29_gram238_run0_eq

private def box12112_29_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram238_run0 0 0 3 6 (-13858654528021) false).map Grid.toRows)
private def box12112_29_gram238_left : Option (Grid 12) := box12112_29_gram238_leftRows.map Grid.ofRows
private theorem box12112_29_gram238_left_eq : splitChild? row12112Orientation.signs box12112_29_gram238_run0 0 0 3 6 (-13858654528021) false = box12112_29_gram238_left := by decide +kernel

private def box12112_29_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram238_run0 0 0 3 6 (-13858654528021) true).map Grid.toRows)
private def box12112_29_gram238_right : Option (Grid 12) := box12112_29_gram238_rightRows.map Grid.ofRows
private theorem box12112_29_gram238_right_eq : splitChild? row12112Orientation.signs box12112_29_gram238_run0 0 0 3 6 (-13858654528021) true = box12112_29_gram238_right := by decide +kernel

private def box12112_29_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram238_left.bind (run row12112Orientation.signs 5 0x93629271867386326132))).map Grid.toRows)
private def box12112_29_gram239_run0 : Option (Grid 12) := box12112_29_gram239_run0Rows.map Grid.ofRows
private theorem box12112_29_gram239_run0_eq : (box12112_29_gram238_left.bind (run row12112Orientation.signs 5 0x93629271867386326132)) = box12112_29_gram239_run0 := by decide +kernel

private theorem box12112_29_gram239_run : box12112_29_gram238_left.bind (run row12112Orientation.signs 5 0x93629271867386326132) = box12112_29_gram239_run0 :=
  box12112_29_gram239_run0_eq

private def box12112_29_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram239_run0 0 0 2 8 (-153078703905424) false).map Grid.toRows)
private def box12112_29_gram239_left : Option (Grid 12) := box12112_29_gram239_leftRows.map Grid.ofRows
private theorem box12112_29_gram239_left_eq : splitChild? row12112Orientation.signs box12112_29_gram239_run0 0 0 2 8 (-153078703905424) false = box12112_29_gram239_left := by decide +kernel

private def box12112_29_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram239_run0 0 0 2 8 (-153078703905424) true).map Grid.toRows)
private def box12112_29_gram239_right : Option (Grid 12) := box12112_29_gram239_rightRows.map Grid.ofRows
private theorem box12112_29_gram239_right_eq : splitChild? row12112Orientation.signs box12112_29_gram239_run0 0 0 2 8 (-153078703905424) true = box12112_29_gram239_right := by decide +kernel

private def box12112_29_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram239_left.bind (run row12112Orientation.signs 5 0x71967683918386328132))).map Grid.toRows)
private def box12112_29_gram240_run0 : Option (Grid 12) := box12112_29_gram240_run0Rows.map Grid.ofRows
private theorem box12112_29_gram240_run0_eq : (box12112_29_gram239_left.bind (run row12112Orientation.signs 5 0x71967683918386328132)) = box12112_29_gram240_run0 := by decide +kernel

private theorem box12112_29_gram240_run : box12112_29_gram239_left.bind (run row12112Orientation.signs 5 0x71967683918386328132) = box12112_29_gram240_run0 :=
  box12112_29_gram240_run0_eq

def box12112_29_gram240 : Tree 12 := .close 5 0x71967683918386328132
private theorem box12112_29_gram240_checked : box12112_29_gram240.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram239_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram240_run (by decide +kernel)

private def box12112_29_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram239_right.bind (run row12112Orientation.signs 3 0x713292867285))).map Grid.toRows)
private def box12112_29_gram241_run0 : Option (Grid 12) := box12112_29_gram241_run0Rows.map Grid.ofRows
private theorem box12112_29_gram241_run0_eq : (box12112_29_gram239_right.bind (run row12112Orientation.signs 3 0x713292867285)) = box12112_29_gram241_run0 := by decide +kernel

private theorem box12112_29_gram241_run : box12112_29_gram239_right.bind (run row12112Orientation.signs 3 0x713292867285) = box12112_29_gram241_run0 :=
  box12112_29_gram241_run0_eq

private def box12112_29_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram241_run0 0 0 2 3 (47474407035858) false).map Grid.toRows)
private def box12112_29_gram241_left : Option (Grid 12) := box12112_29_gram241_leftRows.map Grid.ofRows
private theorem box12112_29_gram241_left_eq : splitChild? row12112Orientation.signs box12112_29_gram241_run0 0 0 2 3 (47474407035858) false = box12112_29_gram241_left := by decide +kernel

private def box12112_29_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram241_run0 0 0 2 3 (47474407035858) true).map Grid.toRows)
private def box12112_29_gram241_right : Option (Grid 12) := box12112_29_gram241_rightRows.map Grid.ofRows
private theorem box12112_29_gram241_right_eq : splitChild? row12112Orientation.signs box12112_29_gram241_run0 0 0 2 3 (47474407035858) true = box12112_29_gram241_right := by decide +kernel

private def box12112_29_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram241_left.bind (run row12112Orientation.signs 17 0x61946481648080525032849181968193918393625062653281326132603292712130))).map Grid.toRows)
private def box12112_29_gram242_run0 : Option (Grid 12) := box12112_29_gram242_run0Rows.map Grid.ofRows
private theorem box12112_29_gram242_run0_eq : (box12112_29_gram241_left.bind (run row12112Orientation.signs 17 0x61946481648080525032849181968193918393625062653281326132603292712130)) = box12112_29_gram242_run0 := by decide +kernel

private theorem box12112_29_gram242_run : box12112_29_gram241_left.bind (run row12112Orientation.signs 17 0x61946481648080525032849181968193918393625062653281326132603292712130) = box12112_29_gram242_run0 :=
  box12112_29_gram242_run0_eq

def box12112_29_gram242 : Tree 12 := .close 17 0x61946481648080525032849181968193918393625062653281326132603292712130
private theorem box12112_29_gram242_checked : box12112_29_gram242.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram241_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram242_run (by decide +kernel)

private def box12112_29_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram241_right.bind (run row12112Orientation.signs 9 0x819691838692936286328132613292712130))).map Grid.toRows)
private def box12112_29_gram243_run0 : Option (Grid 12) := box12112_29_gram243_run0Rows.map Grid.ofRows
private theorem box12112_29_gram243_run0_eq : (box12112_29_gram241_right.bind (run row12112Orientation.signs 9 0x819691838692936286328132613292712130)) = box12112_29_gram243_run0 := by decide +kernel

private theorem box12112_29_gram243_run : box12112_29_gram241_right.bind (run row12112Orientation.signs 9 0x819691838692936286328132613292712130) = box12112_29_gram243_run0 :=
  box12112_29_gram243_run0_eq

def box12112_29_gram243 : Tree 12 := .close 9 0x819691838692936286328132613292712130
private theorem box12112_29_gram243_checked : box12112_29_gram243.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram241_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram243_run (by decide +kernel)

def box12112_29_gram241 : Tree 12 := .split 3 0x713292867285 2 3 (47474407035858) box12112_29_gram242 box12112_29_gram243
private theorem box12112_29_gram241_checked : box12112_29_gram241.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram239_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram241_run box12112_29_gram241_left_eq box12112_29_gram241_right_eq box12112_29_gram242_checked box12112_29_gram243_checked

def box12112_29_gram239 : Tree 12 := .split 5 0x93629271867386326132 2 8 (-153078703905424) box12112_29_gram240 box12112_29_gram241
private theorem box12112_29_gram239_checked : box12112_29_gram239.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram238_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram239_run box12112_29_gram239_left_eq box12112_29_gram239_right_eq box12112_29_gram240_checked box12112_29_gram241_checked

private def box12112_29_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram238_right.bind (run row12112Orientation.signs 4 0x9362927186736132))).map Grid.toRows)
private def box12112_29_gram244_run0 : Option (Grid 12) := box12112_29_gram244_run0Rows.map Grid.ofRows
private theorem box12112_29_gram244_run0_eq : (box12112_29_gram238_right.bind (run row12112Orientation.signs 4 0x9362927186736132)) = box12112_29_gram244_run0 := by decide +kernel

private theorem box12112_29_gram244_run : box12112_29_gram238_right.bind (run row12112Orientation.signs 4 0x9362927186736132) = box12112_29_gram244_run0 :=
  box12112_29_gram244_run0_eq

private def box12112_29_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram244_run0 0 0 2 8 (-153078703905424) false).map Grid.toRows)
private def box12112_29_gram244_left : Option (Grid 12) := box12112_29_gram244_leftRows.map Grid.ofRows
private theorem box12112_29_gram244_left_eq : splitChild? row12112Orientation.signs box12112_29_gram244_run0 0 0 2 8 (-153078703905424) false = box12112_29_gram244_left := by decide +kernel

private def box12112_29_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram244_run0 0 0 2 8 (-153078703905424) true).map Grid.toRows)
private def box12112_29_gram244_right : Option (Grid 12) := box12112_29_gram244_rightRows.map Grid.ofRows
private theorem box12112_29_gram244_right_eq : splitChild? row12112Orientation.signs box12112_29_gram244_run0 0 0 2 8 (-153078703905424) true = box12112_29_gram244_right := by decide +kernel

private def box12112_29_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram244_left.bind (run row12112Orientation.signs 6 0x619881969183815286328132))).map Grid.toRows)
private def box12112_29_gram245_run0 : Option (Grid 12) := box12112_29_gram245_run0Rows.map Grid.ofRows
private theorem box12112_29_gram245_run0_eq : (box12112_29_gram244_left.bind (run row12112Orientation.signs 6 0x619881969183815286328132)) = box12112_29_gram245_run0 := by decide +kernel

private theorem box12112_29_gram245_run : box12112_29_gram244_left.bind (run row12112Orientation.signs 6 0x619881969183815286328132) = box12112_29_gram245_run0 :=
  box12112_29_gram245_run0_eq

def box12112_29_gram245 : Tree 12 := .close 6 0x619881969183815286328132
private theorem box12112_29_gram245_checked : box12112_29_gram245.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram244_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram245_run (by decide +kernel)

private def box12112_29_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram244_right.bind (run row12112Orientation.signs 4 0x9286728591838152))).map Grid.toRows)
private def box12112_29_gram246_run0 : Option (Grid 12) := box12112_29_gram246_run0Rows.map Grid.ofRows
private theorem box12112_29_gram246_run0_eq : (box12112_29_gram244_right.bind (run row12112Orientation.signs 4 0x9286728591838152)) = box12112_29_gram246_run0 := by decide +kernel

private theorem box12112_29_gram246_run : box12112_29_gram244_right.bind (run row12112Orientation.signs 4 0x9286728591838152) = box12112_29_gram246_run0 :=
  box12112_29_gram246_run0_eq

private def box12112_29_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram246_run0 0 0 2 3 (47474407035858) false).map Grid.toRows)
private def box12112_29_gram246_left : Option (Grid 12) := box12112_29_gram246_leftRows.map Grid.ofRows
private theorem box12112_29_gram246_left_eq : splitChild? row12112Orientation.signs box12112_29_gram246_run0 0 0 2 3 (47474407035858) false = box12112_29_gram246_left := by decide +kernel

private def box12112_29_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram246_run0 0 0 2 3 (47474407035858) true).map Grid.toRows)
private def box12112_29_gram246_right : Option (Grid 12) := box12112_29_gram246_rightRows.map Grid.ofRows
private theorem box12112_29_gram246_right_eq : splitChild? row12112Orientation.signs box12112_29_gram246_run0 0 0 2 3 (47474407035858) true = box12112_29_gram246_right := by decide +kernel

private def box12112_29_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram246_left.bind (run row12112Orientation.signs 27 0x619464916481849064809183936290624081849192718196928672839183936286528152863265328132713261325132603292712130))).map Grid.toRows)
private def box12112_29_gram247_run0 : Option (Grid 12) := box12112_29_gram247_run0Rows.map Grid.ofRows
private theorem box12112_29_gram247_run0_eq : (box12112_29_gram246_left.bind (run row12112Orientation.signs 27 0x619464916481849064809183936290624081849192718196928672839183936286528152863265328132713261325132603292712130)) = box12112_29_gram247_run0 := by decide +kernel

private theorem box12112_29_gram247_run : box12112_29_gram246_left.bind (run row12112Orientation.signs 27 0x619464916481849064809183936290624081849192718196928672839183936286528152863265328132713261325132603292712130) = box12112_29_gram247_run0 :=
  box12112_29_gram247_run0_eq

def box12112_29_gram247 : Tree 12 := .close 27 0x619464916481849064809183936290624081849192718196928672839183936286528152863265328132713261325132603292712130
private theorem box12112_29_gram247_checked : box12112_29_gram247.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram246_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram247_run (by decide +kernel)

private def box12112_29_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram246_right.bind (run row12112Orientation.signs 11 0x63216198819691838673936286327632813261322130))).map Grid.toRows)
private def box12112_29_gram248_run0 : Option (Grid 12) := box12112_29_gram248_run0Rows.map Grid.ofRows
private theorem box12112_29_gram248_run0_eq : (box12112_29_gram246_right.bind (run row12112Orientation.signs 11 0x63216198819691838673936286327632813261322130)) = box12112_29_gram248_run0 := by decide +kernel

private theorem box12112_29_gram248_run : box12112_29_gram246_right.bind (run row12112Orientation.signs 11 0x63216198819691838673936286327632813261322130) = box12112_29_gram248_run0 :=
  box12112_29_gram248_run0_eq

def box12112_29_gram248 : Tree 12 := .close 11 0x63216198819691838673936286327632813261322130
private theorem box12112_29_gram248_checked : box12112_29_gram248.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram246_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram248_run (by decide +kernel)

def box12112_29_gram246 : Tree 12 := .split 4 0x9286728591838152 2 3 (47474407035858) box12112_29_gram247 box12112_29_gram248
private theorem box12112_29_gram246_checked : box12112_29_gram246.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram244_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram246_run box12112_29_gram246_left_eq box12112_29_gram246_right_eq box12112_29_gram247_checked box12112_29_gram248_checked

def box12112_29_gram244 : Tree 12 := .split 4 0x9362927186736132 2 8 (-153078703905424) box12112_29_gram245 box12112_29_gram246
private theorem box12112_29_gram244_checked : box12112_29_gram244.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram238_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram244_run box12112_29_gram244_left_eq box12112_29_gram244_right_eq box12112_29_gram245_checked box12112_29_gram246_checked

def box12112_29_gram238 : Tree 12 := .split 7 0x7532728575217283863251322130 3 6 (-13858654528021) box12112_29_gram239 box12112_29_gram244
theorem box12112_29_gram238_checked : box12112_29_gram238.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram210_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram238_run box12112_29_gram238_left_eq box12112_29_gram238_right_eq box12112_29_gram239_checked box12112_29_gram244_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
