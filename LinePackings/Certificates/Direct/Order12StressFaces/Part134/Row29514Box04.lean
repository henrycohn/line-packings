module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29514Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29514Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29514 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29514_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29514Pattern row29514Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box29514_4_start : Option (Grid 12) := box29514_4_startRows.map Grid.ofRows
private theorem box29514_4_start_eq : (some (angleStart row29514Pattern row29514Cuts (205635062673177, 206004498580110))) = box29514_4_start := by decide +kernel

private def box29514_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29514_4_start.bind (run row29514Orientation.signs 9 0x21306374b043507142703270734071407310))).map Grid.toRows)
private def box29514_4_gram0_run0 : Option (Grid 12) := box29514_4_gram0_run0Rows.map Grid.ofRows
private theorem box29514_4_gram0_run0_eq : (box29514_4_start.bind (run row29514Orientation.signs 9 0x21306374b043507142703270734071407310)) = box29514_4_gram0_run0 := by decide +kernel

private theorem box29514_4_gram0_run : box29514_4_start.bind (run row29514Orientation.signs 9 0x21306374b043507142703270734071407310) = box29514_4_gram0_run0 :=
  box29514_4_gram0_run0_eq

private def box29514_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29514Orientation.signs box29514_4_gram0_run0 0 0 2 4 (-101950244670196) false).map Grid.toRows)
private def box29514_4_gram0_left : Option (Grid 12) := box29514_4_gram0_leftRows.map Grid.ofRows
private theorem box29514_4_gram0_left_eq : splitChild? row29514Orientation.signs box29514_4_gram0_run0 0 0 2 4 (-101950244670196) false = box29514_4_gram0_left := by decide +kernel

private def box29514_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29514Orientation.signs box29514_4_gram0_run0 0 0 2 4 (-101950244670196) true).map Grid.toRows)
private def box29514_4_gram0_right : Option (Grid 12) := box29514_4_gram0_rightRows.map Grid.ofRows
private theorem box29514_4_gram0_right_eq : splitChild? row29514Orientation.signs box29514_4_gram0_run0 0 0 2 4 (-101950244670196) true = box29514_4_gram0_right := by decide +kernel

private def box29514_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29514_4_gram0_left.bind (run row29514Orientation.signs 26 0x8751872171402130812075b6b5a681758075b764a6532143b742874263427042a632843281323240427664724276327464722140))).map Grid.toRows)
private def box29514_4_gram1_run0 : Option (Grid 12) := box29514_4_gram1_run0Rows.map Grid.ofRows
private theorem box29514_4_gram1_run0_eq : (box29514_4_gram0_left.bind (run row29514Orientation.signs 26 0x8751872171402130812075b6b5a681758075b764a6532143b742874263427042a632843281323240427664724276327464722140)) = box29514_4_gram1_run0 := by decide +kernel

private theorem box29514_4_gram1_run : box29514_4_gram0_left.bind (run row29514Orientation.signs 26 0x8751872171402130812075b6b5a681758075b764a6532143b742874263427042a632843281323240427664724276327464722140) = box29514_4_gram1_run0 :=
  box29514_4_gram1_run0_eq

def box29514_4_gram1 : Tree 12 := .close 26 0x8751872171402130812075b6b5a681758075b764a6532143b742874263427042a632843281323240427664724276327464722140
private theorem box29514_4_gram1_checked : box29514_4_gram1.checkToFrom row29514Orientation.signs (fun _ => false) box29514_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box29514_4_gram1_run (by decide +kernel)

private theorem box29514_4_gram2_run : box29514_4_gram0_right.bind (run row29514Orientation.signs 0 0x0) = box29514_4_gram0_right :=
  run_from_zero row29514Orientation.signs 0 box29514_4_gram0_right

private def box29514_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29514Orientation.signs box29514_4_gram0_right 0 0 2 4 (-60466899453941) false).map Grid.toRows)
private def box29514_4_gram2_left : Option (Grid 12) := box29514_4_gram2_leftRows.map Grid.ofRows
private theorem box29514_4_gram2_left_eq : splitChild? row29514Orientation.signs box29514_4_gram0_right 0 0 2 4 (-60466899453941) false = box29514_4_gram2_left := by decide +kernel

private def box29514_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29514Orientation.signs box29514_4_gram0_right 0 0 2 4 (-60466899453941) true).map Grid.toRows)
private def box29514_4_gram2_right : Option (Grid 12) := box29514_4_gram2_rightRows.map Grid.ofRows
private theorem box29514_4_gram2_right_eq : splitChild? row29514Orientation.signs box29514_4_gram0_right 0 0 2 4 (-60466899453941) true = box29514_4_gram2_right := by decide +kernel

private def box29514_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29514_4_gram2_left.bind (run row29514Orientation.signs 15 0xb540b1655041547050415470b540634061406042504154706472b0427042))).map Grid.toRows)
private def box29514_4_gram3_run0 : Option (Grid 12) := box29514_4_gram3_run0Rows.map Grid.ofRows
private theorem box29514_4_gram3_run0_eq : (box29514_4_gram2_left.bind (run row29514Orientation.signs 15 0xb540b1655041547050415470b540634061406042504154706472b0427042)) = box29514_4_gram3_run0 := by decide +kernel

private theorem box29514_4_gram3_run : box29514_4_gram2_left.bind (run row29514Orientation.signs 15 0xb540b1655041547050415470b540634061406042504154706472b0427042) = box29514_4_gram3_run0 :=
  box29514_4_gram3_run0_eq

private def box29514_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29514Orientation.signs box29514_4_gram3_run0 0 0 2 4 (-81208572062069) false).map Grid.toRows)
private def box29514_4_gram3_left : Option (Grid 12) := box29514_4_gram3_leftRows.map Grid.ofRows
private theorem box29514_4_gram3_left_eq : splitChild? row29514Orientation.signs box29514_4_gram3_run0 0 0 2 4 (-81208572062069) false = box29514_4_gram3_left := by decide +kernel

private def box29514_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29514Orientation.signs box29514_4_gram3_run0 0 0 2 4 (-81208572062069) true).map Grid.toRows)
private def box29514_4_gram3_right : Option (Grid 12) := box29514_4_gram3_rightRows.map Grid.ofRows
private theorem box29514_4_gram3_right_eq : splitChild? row29514Orientation.signs box29514_4_gram3_run0 0 0 2 4 (-81208572062069) true = box29514_4_gram3_right := by decide +kernel

private def box29514_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29514_4_gram3_left.bind (run row29514Orientation.signs 32 0x206560b452b350b3b5a3b0935263b392634292b1507153419231b3219021b57054703240b1407140214021305086b165806592b421b4b764b2643264b164b064906494b36143647296426342b04270426042))).map Grid.toRows)
private def box29514_4_gram4_run0 : Option (Grid 12) := box29514_4_gram4_run0Rows.map Grid.ofRows
private theorem box29514_4_gram4_run0_eq : (box29514_4_gram3_left.bind (run row29514Orientation.signs 32 0x206560b452b350b3b5a3b0935263b392634292b1507153419231b3219021b57054703240b1407140214021305086b165806592b421b4b764b2643264b164b064906494b36143647296426342b04270426042)) = box29514_4_gram4_run0 := by decide +kernel

private def box29514_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29514_4_gram4_run0.bind (run row29514Orientation.signs 9 0x206560b452b350b3b5a3b0935263b3926342))).map Grid.toRows)
private def box29514_4_gram4_run32 : Option (Grid 12) := box29514_4_gram4_run32Rows.map Grid.ofRows
private theorem box29514_4_gram4_run32_eq : (box29514_4_gram4_run0.bind (run row29514Orientation.signs 9 0x206560b452b350b3b5a3b0935263b3926342)) = box29514_4_gram4_run32 := by decide +kernel

private theorem box29514_4_gram4_run : box29514_4_gram3_left.bind (run row29514Orientation.signs 41 0x206560b452b350b3b5a3b0935263b392634292b1507153419231b3219021b57054703240b1407140214021305086b165806592b421b4b764b2643264b164b064906494b36143647296426342b04270426042) = box29514_4_gram4_run32 :=
  run_from_eq row29514Orientation.signs 32 9 0x206560b452b350b3b5a3b0935263b392634292b1507153419231b3219021b57054703240b1407140214021305086b165806592b421b4b764b2643264b164b064906494b36143647296426342b04270426042 box29514_4_gram4_run0_eq (box29514_4_gram4_run32_eq)

def box29514_4_gram4 : Tree 12 := .close 41 0x206560b452b350b3b5a3b0935263b392634292b1507153419231b3219021b57054703240b1407140214021305086b165806592b421b4b764b2643264b164b064906494b36143647296426342b04270426042
private theorem box29514_4_gram4_checked : box29514_4_gram4.checkToFrom row29514Orientation.signs (fun _ => false) box29514_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box29514_4_gram4_run (by decide +kernel)

private def box29514_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29514_4_gram3_right.bind (run row29514Orientation.signs 3 0x312021433240))).map Grid.toRows)
private def box29514_4_gram5_run0 : Option (Grid 12) := box29514_4_gram5_run0Rows.map Grid.ofRows
private theorem box29514_4_gram5_run0_eq : (box29514_4_gram3_right.bind (run row29514Orientation.signs 3 0x312021433240)) = box29514_4_gram5_run0 := by decide +kernel

private theorem box29514_4_gram5_run : box29514_4_gram3_right.bind (run row29514Orientation.signs 3 0x312021433240) = box29514_4_gram5_run0 :=
  box29514_4_gram5_run0_eq

def box29514_4_gram5 : Tree 12 := .close 3 0x312021433240
private theorem box29514_4_gram5_checked : box29514_4_gram5.checkToFrom row29514Orientation.signs (fun _ => false) box29514_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box29514_4_gram5_run (by decide +kernel)

def box29514_4_gram3 : Tree 12 := .split 15 0xb540b1655041547050415470b540634061406042504154706472b0427042 2 4 (-81208572062069) box29514_4_gram4 box29514_4_gram5
private theorem box29514_4_gram3_checked : box29514_4_gram3.checkToFrom row29514Orientation.signs (fun _ => false) box29514_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box29514_4_gram3_run box29514_4_gram3_left_eq box29514_4_gram3_right_eq box29514_4_gram4_checked box29514_4_gram5_checked

private def box29514_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29514_4_gram2_right.bind (run row29514Orientation.signs 3 0x432132402140))).map Grid.toRows)
private def box29514_4_gram6_run0 : Option (Grid 12) := box29514_4_gram6_run0Rows.map Grid.ofRows
private theorem box29514_4_gram6_run0_eq : (box29514_4_gram2_right.bind (run row29514Orientation.signs 3 0x432132402140)) = box29514_4_gram6_run0 := by decide +kernel

private theorem box29514_4_gram6_run : box29514_4_gram2_right.bind (run row29514Orientation.signs 3 0x432132402140) = box29514_4_gram6_run0 :=
  box29514_4_gram6_run0_eq

def box29514_4_gram6 : Tree 12 := .close 3 0x432132402140
private theorem box29514_4_gram6_checked : box29514_4_gram6.checkToFrom row29514Orientation.signs (fun _ => false) box29514_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box29514_4_gram6_run (by decide +kernel)

def box29514_4_gram2 : Tree 12 := .split 0 0x0 2 4 (-60466899453941) box29514_4_gram3 box29514_4_gram6
private theorem box29514_4_gram2_checked : box29514_4_gram2.checkToFrom row29514Orientation.signs (fun _ => false) box29514_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box29514_4_gram2_run box29514_4_gram2_left_eq box29514_4_gram2_right_eq box29514_4_gram3_checked box29514_4_gram6_checked

def box29514_4_gram0 : Tree 12 := .split 9 0x21306374b043507142703270734071407310 2 4 (-101950244670196) box29514_4_gram1 box29514_4_gram2
private theorem box29514_4_gram0_checked : box29514_4_gram0.checkToFrom row29514Orientation.signs (fun _ => false) box29514_4_start = true :=
  Tree.checkToFrom_split_eq box29514_4_gram0_run box29514_4_gram0_left_eq box29514_4_gram0_right_eq box29514_4_gram1_checked box29514_4_gram2_checked

def box29514_4 : CoherenceTree 12 := .box box29514_4_gram0

theorem box29514_4_checked : box29514_4.withAngles row29514Pattern row29514Orientation.signs row29514Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29514Pattern) (s := row29514Orientation.signs) (cuts := row29514Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box29514_4_gram0)
    box29514_4_start_eq box29514_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
