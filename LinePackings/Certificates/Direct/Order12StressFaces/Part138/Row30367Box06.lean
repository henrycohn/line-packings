module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30367Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30367Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30367 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30367_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30367Pattern row30367Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box30367_6_start : Option (Grid 12) := box30367_6_startRows.map Grid.ofRows
private theorem box30367_6_start_eq : (some (angleStart row30367Pattern row30367Cuts (206004498580110, 206373934487043))) = box30367_6_start := by decide +kernel

private def box30367_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_6_start.bind (run row30367Orientation.signs 32 0x53b896a73286b38431844082a342b361312032103160324075a995b7318632848160824065a2a6826082408260814081816082406082408181608240a64360826081408121808120821075a9a38681a56084a64321ba82b5a1b5b2a585ba95b7ba97b497a386438640866384))).map Grid.toRows)
private def box30367_6_gram0_run0 : Option (Grid 12) := box30367_6_gram0_run0Rows.map Grid.ofRows
private theorem box30367_6_gram0_run0_eq : (box30367_6_start.bind (run row30367Orientation.signs 32 0x53b896a73286b38431844082a342b361312032103160324075a995b7318632848160824065a2a6826082408260814081816082406082408181608240a64360826081408121808120821075a9a38681a56084a64321ba82b5a1b5b2a585ba95b7ba97b497a386438640866384)) = box30367_6_gram0_run0 := by decide +kernel

private def box30367_6_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_6_gram0_run0.bind (run row30367Orientation.signs 22 0x53b896a73286b38431844082a342b361312032103160324075a995b7318632848160824065a2a68260824082))).map Grid.toRows)
private def box30367_6_gram0_run32 : Option (Grid 12) := box30367_6_gram0_run32Rows.map Grid.ofRows
private theorem box30367_6_gram0_run32_eq : (box30367_6_gram0_run0.bind (run row30367Orientation.signs 22 0x53b896a73286b38431844082a342b361312032103160324075a995b7318632848160824065a2a68260824082)) = box30367_6_gram0_run32 := by decide +kernel

private theorem box30367_6_gram0_run : box30367_6_start.bind (run row30367Orientation.signs 54 0x53b896a73286b38431844082a342b361312032103160324075a995b7318632848160824065a2a6826082408260814081816082406082408181608240a64360826081408121808120821075a9a38681a56084a64321ba82b5a1b5b2a585ba95b7ba97b497a386438640866384) = box30367_6_gram0_run32 :=
  run_from_eq row30367Orientation.signs 32 22 0x53b896a73286b38431844082a342b361312032103160324075a995b7318632848160824065a2a6826082408260814081816082406082408181608240a64360826081408121808120821075a9a38681a56084a64321ba82b5a1b5b2a585ba95b7ba97b497a386438640866384 box30367_6_gram0_run0_eq (box30367_6_gram0_run32_eq)

private def box30367_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_6_gram0_run32 0 0 5 6 (112772458343098) false).map Grid.toRows)
private def box30367_6_gram0_left : Option (Grid 12) := box30367_6_gram0_leftRows.map Grid.ofRows
private theorem box30367_6_gram0_left_eq : splitChild? row30367Orientation.signs box30367_6_gram0_run32 0 0 5 6 (112772458343098) false = box30367_6_gram0_left := by decide +kernel

private def box30367_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_6_gram0_run32 0 0 5 6 (112772458343098) true).map Grid.toRows)
private def box30367_6_gram0_right : Option (Grid 12) := box30367_6_gram0_rightRows.map Grid.ofRows
private theorem box30367_6_gram0_right_eq : splitChild? row30367Orientation.signs box30367_6_gram0_run32 0 0 5 6 (112772458343098) true = box30367_6_gram0_right := by decide +kernel

private def box30367_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_6_gram0_left.bind (run row30367Orientation.signs 10 0x986531605492608292ba92b6538696b5b2658263))).map Grid.toRows)
private def box30367_6_gram1_run0 : Option (Grid 12) := box30367_6_gram1_run0Rows.map Grid.ofRows
private theorem box30367_6_gram1_run0_eq : (box30367_6_gram0_left.bind (run row30367Orientation.signs 10 0x986531605492608292ba92b6538696b5b2658263)) = box30367_6_gram1_run0 := by decide +kernel

private theorem box30367_6_gram1_run : box30367_6_gram0_left.bind (run row30367Orientation.signs 10 0x986531605492608292ba92b6538696b5b2658263) = box30367_6_gram1_run0 :=
  box30367_6_gram1_run0_eq

private def box30367_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_6_gram1_run0 0 0 4 5 (100166646639528) false).map Grid.toRows)
private def box30367_6_gram1_left : Option (Grid 12) := box30367_6_gram1_leftRows.map Grid.ofRows
private theorem box30367_6_gram1_left_eq : splitChild? row30367Orientation.signs box30367_6_gram1_run0 0 0 4 5 (100166646639528) false = box30367_6_gram1_left := by decide +kernel

private def box30367_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_6_gram1_run0 0 0 4 5 (100166646639528) true).map Grid.toRows)
private def box30367_6_gram1_right : Option (Grid 12) := box30367_6_gram1_rightRows.map Grid.ofRows
private theorem box30367_6_gram1_right_eq : splitChild? row30367Orientation.signs box30367_6_gram1_run0 0 0 4 5 (100166646639528) true = box30367_6_gram1_right := by decide +kernel

private def box30367_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_6_gram1_left.bind (run row30367Orientation.signs 1 0x5084))).map Grid.toRows)
private def box30367_6_gram2_run0 : Option (Grid 12) := box30367_6_gram2_run0Rows.map Grid.ofRows
private theorem box30367_6_gram2_run0_eq : (box30367_6_gram1_left.bind (run row30367Orientation.signs 1 0x5084)) = box30367_6_gram2_run0 := by decide +kernel

private theorem box30367_6_gram2_run : box30367_6_gram1_left.bind (run row30367Orientation.signs 1 0x5084) = box30367_6_gram2_run0 :=
  box30367_6_gram2_run0_eq

private def box30367_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_6_gram2_run0 0 0 5 6 (69918544494151) false).map Grid.toRows)
private def box30367_6_gram2_left : Option (Grid 12) := box30367_6_gram2_leftRows.map Grid.ofRows
private theorem box30367_6_gram2_left_eq : splitChild? row30367Orientation.signs box30367_6_gram2_run0 0 0 5 6 (69918544494151) false = box30367_6_gram2_left := by decide +kernel

private def box30367_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_6_gram2_run0 0 0 5 6 (69918544494151) true).map Grid.toRows)
private def box30367_6_gram2_right : Option (Grid 12) := box30367_6_gram2_rightRows.map Grid.ofRows
private theorem box30367_6_gram2_right_eq : splitChild? row30367Orientation.signs box30367_6_gram2_run0 0 0 5 6 (69918544494151) true = box30367_6_gram2_right := by decide +kernel

private def box30367_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_6_gram2_left.bind (run row30367Orientation.signs 19 0x80655064605440b365b2b052b481b381408181b031605486b2658165b0655062b05260525061))).map Grid.toRows)
private def box30367_6_gram3_run0 : Option (Grid 12) := box30367_6_gram3_run0Rows.map Grid.ofRows
private theorem box30367_6_gram3_run0_eq : (box30367_6_gram2_left.bind (run row30367Orientation.signs 19 0x80655064605440b365b2b052b481b381408181b031605486b2658165b0655062b05260525061)) = box30367_6_gram3_run0 := by decide +kernel

private theorem box30367_6_gram3_run : box30367_6_gram2_left.bind (run row30367Orientation.signs 19 0x80655064605440b365b2b052b481b381408181b031605486b2658165b0655062b05260525061) = box30367_6_gram3_run0 :=
  box30367_6_gram3_run0_eq

def box30367_6_gram3 : Tree 12 := .close 19 0x80655064605440b365b2b052b481b381408181b031605486b2658165b0655062b05260525061
private theorem box30367_6_gram3_checked : box30367_6_gram3.checkToFrom row30367Orientation.signs (fun _ => false) box30367_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box30367_6_gram3_run (by decide +kernel)

private theorem box30367_6_gram4_run : box30367_6_gram2_right.bind (run row30367Orientation.signs 0 0x0) = box30367_6_gram2_right :=
  run_from_zero row30367Orientation.signs 0 box30367_6_gram2_right

private def box30367_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_6_gram2_right 0 0 4 5 (62343736961200) false).map Grid.toRows)
private def box30367_6_gram4_left : Option (Grid 12) := box30367_6_gram4_leftRows.map Grid.ofRows
private theorem box30367_6_gram4_left_eq : splitChild? row30367Orientation.signs box30367_6_gram2_right 0 0 4 5 (62343736961200) false = box30367_6_gram4_left := by decide +kernel

private def box30367_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_6_gram2_right 0 0 4 5 (62343736961200) true).map Grid.toRows)
private def box30367_6_gram4_right : Option (Grid 12) := box30367_6_gram4_rightRows.map Grid.ofRows
private theorem box30367_6_gram4_right_eq : splitChild? row30367Orientation.signs box30367_6_gram2_right 0 0 4 5 (62343736961200) true = box30367_6_gram4_right := by decide +kernel

private def box30367_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_6_gram4_left.bind (run row30367Orientation.signs 2 0xa541a154))).map Grid.toRows)
private def box30367_6_gram5_run0 : Option (Grid 12) := box30367_6_gram5_run0Rows.map Grid.ofRows
private theorem box30367_6_gram5_run0_eq : (box30367_6_gram4_left.bind (run row30367Orientation.signs 2 0xa541a154)) = box30367_6_gram5_run0 := by decide +kernel

private theorem box30367_6_gram5_run : box30367_6_gram4_left.bind (run row30367Orientation.signs 2 0xa541a154) = box30367_6_gram5_run0 :=
  box30367_6_gram5_run0_eq

def box30367_6_gram5 : Tree 12 := .close 2 0xa541a154
private theorem box30367_6_gram5_checked : box30367_6_gram5.checkToFrom row30367Orientation.signs (fun _ => false) box30367_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box30367_6_gram5_run (by decide +kernel)

private def box30367_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_6_gram4_right.bind (run row30367Orientation.signs 16 0x7295538487544082408182b581a585ba74b9ba9774659254975381435362b481))).map Grid.toRows)
private def box30367_6_gram6_run0 : Option (Grid 12) := box30367_6_gram6_run0Rows.map Grid.ofRows
private theorem box30367_6_gram6_run0_eq : (box30367_6_gram4_right.bind (run row30367Orientation.signs 16 0x7295538487544082408182b581a585ba74b9ba9774659254975381435362b481)) = box30367_6_gram6_run0 := by decide +kernel

private theorem box30367_6_gram6_run : box30367_6_gram4_right.bind (run row30367Orientation.signs 16 0x7295538487544082408182b581a585ba74b9ba9774659254975381435362b481) = box30367_6_gram6_run0 :=
  box30367_6_gram6_run0_eq

private def box30367_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_6_gram6_run0 0 0 5 6 (91345501418624) false).map Grid.toRows)
private def box30367_6_gram6_left : Option (Grid 12) := box30367_6_gram6_leftRows.map Grid.ofRows
private theorem box30367_6_gram6_left_eq : splitChild? row30367Orientation.signs box30367_6_gram6_run0 0 0 5 6 (91345501418624) false = box30367_6_gram6_left := by decide +kernel

private def box30367_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_6_gram6_run0 0 0 5 6 (91345501418624) true).map Grid.toRows)
private def box30367_6_gram6_right : Option (Grid 12) := box30367_6_gram6_rightRows.map Grid.ofRows
private theorem box30367_6_gram6_right_eq : splitChild? row30367Orientation.signs box30367_6_gram6_run0 0 0 5 6 (91345501418624) true = box30367_6_gram6_right := by decide +kernel

private def box30367_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_6_gram6_left.bind (run row30367Orientation.signs 26 0x82638653638253626352324053a8328682b5a37563758593a38240825362408132408120821053864276a3959865726521659864))).map Grid.toRows)
private def box30367_6_gram7_run0 : Option (Grid 12) := box30367_6_gram7_run0Rows.map Grid.ofRows
private theorem box30367_6_gram7_run0_eq : (box30367_6_gram6_left.bind (run row30367Orientation.signs 26 0x82638653638253626352324053a8328682b5a37563758593a38240825362408132408120821053864276a3959865726521659864)) = box30367_6_gram7_run0 := by decide +kernel

private theorem box30367_6_gram7_run : box30367_6_gram6_left.bind (run row30367Orientation.signs 26 0x82638653638253626352324053a8328682b5a37563758593a38240825362408132408120821053864276a3959865726521659864) = box30367_6_gram7_run0 :=
  box30367_6_gram7_run0_eq

def box30367_6_gram7 : Tree 12 := .close 26 0x82638653638253626352324053a8328682b5a37563758593a38240825362408132408120821053864276a3959865726521659864
private theorem box30367_6_gram7_checked : box30367_6_gram7.checkToFrom row30367Orientation.signs (fun _ => false) box30367_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box30367_6_gram7_run (by decide +kernel)

private def box30367_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_6_gram6_right.bind (run row30367Orientation.signs 15 0x432032a8427682b57295a3757465b2659265538496548573975353623240))).map Grid.toRows)
private def box30367_6_gram8_run0 : Option (Grid 12) := box30367_6_gram8_run0Rows.map Grid.ofRows
private theorem box30367_6_gram8_run0_eq : (box30367_6_gram6_right.bind (run row30367Orientation.signs 15 0x432032a8427682b57295a3757465b2659265538496548573975353623240)) = box30367_6_gram8_run0 := by decide +kernel

private theorem box30367_6_gram8_run : box30367_6_gram6_right.bind (run row30367Orientation.signs 15 0x432032a8427682b57295a3757465b2659265538496548573975353623240) = box30367_6_gram8_run0 :=
  box30367_6_gram8_run0_eq

def box30367_6_gram8 : Tree 12 := .close 15 0x432032a8427682b57295a3757465b2659265538496548573975353623240
private theorem box30367_6_gram8_checked : box30367_6_gram8.checkToFrom row30367Orientation.signs (fun _ => false) box30367_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box30367_6_gram8_run (by decide +kernel)

def box30367_6_gram6 : Tree 12 := .split 16 0x7295538487544082408182b581a585ba74b9ba9774659254975381435362b481 5 6 (91345501418624) box30367_6_gram7 box30367_6_gram8
private theorem box30367_6_gram6_checked : box30367_6_gram6.checkToFrom row30367Orientation.signs (fun _ => false) box30367_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box30367_6_gram6_run box30367_6_gram6_left_eq box30367_6_gram6_right_eq box30367_6_gram7_checked box30367_6_gram8_checked

def box30367_6_gram4 : Tree 12 := .split 0 0x0 4 5 (62343736961200) box30367_6_gram5 box30367_6_gram6
private theorem box30367_6_gram4_checked : box30367_6_gram4.checkToFrom row30367Orientation.signs (fun _ => false) box30367_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box30367_6_gram4_run box30367_6_gram4_left_eq box30367_6_gram4_right_eq box30367_6_gram5_checked box30367_6_gram6_checked

def box30367_6_gram2 : Tree 12 := .split 1 0x5084 5 6 (69918544494151) box30367_6_gram3 box30367_6_gram4
private theorem box30367_6_gram2_checked : box30367_6_gram2.checkToFrom row30367Orientation.signs (fun _ => false) box30367_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box30367_6_gram2_run box30367_6_gram2_left_eq box30367_6_gram2_right_eq box30367_6_gram3_checked box30367_6_gram4_checked

private def box30367_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_6_gram1_right.bind (run row30367Orientation.signs 11 0x84534351543131b853a881a5b395a375859354325341))).map Grid.toRows)
private def box30367_6_gram9_run0 : Option (Grid 12) := box30367_6_gram9_run0Rows.map Grid.ofRows
private theorem box30367_6_gram9_run0_eq : (box30367_6_gram1_right.bind (run row30367Orientation.signs 11 0x84534351543131b853a881a5b395a375859354325341)) = box30367_6_gram9_run0 := by decide +kernel

private theorem box30367_6_gram9_run : box30367_6_gram1_right.bind (run row30367Orientation.signs 11 0x84534351543131b853a881a5b395a375859354325341) = box30367_6_gram9_run0 :=
  box30367_6_gram9_run0_eq

def box30367_6_gram9 : Tree 12 := .close 11 0x84534351543131b853a881a5b395a375859354325341
private theorem box30367_6_gram9_checked : box30367_6_gram9.checkToFrom row30367Orientation.signs (fun _ => false) box30367_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box30367_6_gram9_run (by decide +kernel)

def box30367_6_gram1 : Tree 12 := .split 10 0x986531605492608292ba92b6538696b5b2658263 4 5 (100166646639528) box30367_6_gram2 box30367_6_gram9
private theorem box30367_6_gram1_checked : box30367_6_gram1.checkToFrom row30367Orientation.signs (fun _ => false) box30367_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box30367_6_gram1_run box30367_6_gram1_left_eq box30367_6_gram1_right_eq box30367_6_gram2_checked box30367_6_gram9_checked

private def box30367_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_6_gram0_right.bind (run row30367Orientation.signs 27 0x76535362635265326571324071ba53a832a8408682b54395a375b2655384a364a15454638263715365435362605240815061a6513240))).map Grid.toRows)
private def box30367_6_gram10_run0 : Option (Grid 12) := box30367_6_gram10_run0Rows.map Grid.ofRows
private theorem box30367_6_gram10_run0_eq : (box30367_6_gram0_right.bind (run row30367Orientation.signs 27 0x76535362635265326571324071ba53a832a8408682b54395a375b2655384a364a15454638263715365435362605240815061a6513240)) = box30367_6_gram10_run0 := by decide +kernel

private theorem box30367_6_gram10_run : box30367_6_gram0_right.bind (run row30367Orientation.signs 27 0x76535362635265326571324071ba53a832a8408682b54395a375b2655384a364a15454638263715365435362605240815061a6513240) = box30367_6_gram10_run0 :=
  box30367_6_gram10_run0_eq

def box30367_6_gram10 : Tree 12 := .close 27 0x76535362635265326571324071ba53a832a8408682b54395a375b2655384a364a15454638263715365435362605240815061a6513240
private theorem box30367_6_gram10_checked : box30367_6_gram10.checkToFrom row30367Orientation.signs (fun _ => false) box30367_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box30367_6_gram10_run (by decide +kernel)

def box30367_6_gram0 : Tree 12 := .split 54 0x53b896a73286b38431844082a342b361312032103160324075a995b7318632848160824065a2a6826082408260814081816082406082408181608240a64360826081408121808120821075a9a38681a56084a64321ba82b5a1b5b2a585ba95b7ba97b497a386438640866384 5 6 (112772458343098) box30367_6_gram1 box30367_6_gram10
private theorem box30367_6_gram0_checked : box30367_6_gram0.checkToFrom row30367Orientation.signs (fun _ => false) box30367_6_start = true :=
  Tree.checkToFrom_split_eq box30367_6_gram0_run box30367_6_gram0_left_eq box30367_6_gram0_right_eq box30367_6_gram1_checked box30367_6_gram10_checked

def box30367_6 : CoherenceTree 12 := .box box30367_6_gram0

theorem box30367_6_checked : box30367_6.withAngles row30367Pattern row30367Orientation.signs row30367Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30367Pattern) (s := row30367Orientation.signs) (cuts := row30367Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box30367_6_gram0)
    box30367_6_start_eq box30367_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
