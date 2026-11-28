module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19567 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19567_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19567Pattern row19567Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box19567_8_start : Option (Grid 12) := box19567_8_startRows.map Grid.ofRows
private theorem box19567_8_start_eq : (some (angleStart row19567Pattern row19567Cuts (206743370393976, 207112806300908))) = box19567_8_start := by decide +kernel

private def box19567_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_8_start.bind (run row19567Orientation.signs 10 0x2130321091a4a1742153213032102153ba716351))).map Grid.toRows)
private def box19567_8_gram0_run0 : Option (Grid 12) := box19567_8_gram0_run0Rows.map Grid.ofRows
private theorem box19567_8_gram0_run0_eq : (box19567_8_start.bind (run row19567Orientation.signs 10 0x2130321091a4a1742153213032102153ba716351)) = box19567_8_gram0_run0 := by decide +kernel

private theorem box19567_8_gram0_run : box19567_8_start.bind (run row19567Orientation.signs 10 0x2130321091a4a1742153213032102153ba716351) = box19567_8_gram0_run0 :=
  box19567_8_gram0_run0_eq

private def box19567_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_8_gram0_run0 0 0 3 9 (114671920349500) false).map Grid.toRows)
private def box19567_8_gram0_left : Option (Grid 12) := box19567_8_gram0_leftRows.map Grid.ofRows
private theorem box19567_8_gram0_left_eq : splitChild? row19567Orientation.signs box19567_8_gram0_run0 0 0 3 9 (114671920349500) false = box19567_8_gram0_left := by decide +kernel

private def box19567_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_8_gram0_run0 0 0 3 9 (114671920349500) true).map Grid.toRows)
private def box19567_8_gram0_right : Option (Grid 12) := box19567_8_gram0_rightRows.map Grid.ofRows
private theorem box19567_8_gram0_right_eq : splitChild? row19567Orientation.signs box19567_8_gram0_run0 0 0 3 9 (114671920349500) true = box19567_8_gram0_right := by decide +kernel

private def box19567_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_8_gram0_left.bind (run row19567Orientation.signs 22 0x43212130321021536532213032106394215321303210215321303210a294215392432130321043a921533210))).map Grid.toRows)
private def box19567_8_gram1_run0 : Option (Grid 12) := box19567_8_gram1_run0Rows.map Grid.ofRows
private theorem box19567_8_gram1_run0_eq : (box19567_8_gram0_left.bind (run row19567Orientation.signs 22 0x43212130321021536532213032106394215321303210215321303210a294215392432130321043a921533210)) = box19567_8_gram1_run0 := by decide +kernel

private theorem box19567_8_gram1_run : box19567_8_gram0_left.bind (run row19567Orientation.signs 22 0x43212130321021536532213032106394215321303210215321303210a294215392432130321043a921533210) = box19567_8_gram1_run0 :=
  box19567_8_gram1_run0_eq

private def box19567_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_8_gram1_run0 0 0 3 4 (87435061130256) false).map Grid.toRows)
private def box19567_8_gram1_left : Option (Grid 12) := box19567_8_gram1_leftRows.map Grid.ofRows
private theorem box19567_8_gram1_left_eq : splitChild? row19567Orientation.signs box19567_8_gram1_run0 0 0 3 4 (87435061130256) false = box19567_8_gram1_left := by decide +kernel

private def box19567_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_8_gram1_run0 0 0 3 4 (87435061130256) true).map Grid.toRows)
private def box19567_8_gram1_right : Option (Grid 12) := box19567_8_gram1_rightRows.map Grid.ofRows
private theorem box19567_8_gram1_right_eq : splitChild? row19567Orientation.signs box19567_8_gram1_run0 0 0 3 4 (87435061130256) true = box19567_8_gram1_right := by decide +kernel

private def box19567_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_8_gram1_left.bind (run row19567Orientation.signs 13 0x5362321021535362213032102153536232102153536253616394))).map Grid.toRows)
private def box19567_8_gram2_run0 : Option (Grid 12) := box19567_8_gram2_run0Rows.map Grid.ofRows
private theorem box19567_8_gram2_run0_eq : (box19567_8_gram1_left.bind (run row19567Orientation.signs 13 0x5362321021535362213032102153536232102153536253616394)) = box19567_8_gram2_run0 := by decide +kernel

private theorem box19567_8_gram2_run : box19567_8_gram1_left.bind (run row19567Orientation.signs 13 0x5362321021535362213032102153536232102153536253616394) = box19567_8_gram2_run0 :=
  box19567_8_gram2_run0_eq

def box19567_8_gram2 : Tree 12 := .close 13 0x5362321021535362213032102153536232102153536253616394
private theorem box19567_8_gram2_checked : box19567_8_gram2.checkToFrom row19567Orientation.signs (fun _ => false) box19567_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box19567_8_gram2_run (by decide +kernel)

private def box19567_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_8_gram1_right.bind (run row19567Orientation.signs 6 0x4321213032a9a296a3949243))).map Grid.toRows)
private def box19567_8_gram3_run0 : Option (Grid 12) := box19567_8_gram3_run0Rows.map Grid.ofRows
private theorem box19567_8_gram3_run0_eq : (box19567_8_gram1_right.bind (run row19567Orientation.signs 6 0x4321213032a9a296a3949243)) = box19567_8_gram3_run0 := by decide +kernel

private theorem box19567_8_gram3_run : box19567_8_gram1_right.bind (run row19567Orientation.signs 6 0x4321213032a9a296a3949243) = box19567_8_gram3_run0 :=
  box19567_8_gram3_run0_eq

def box19567_8_gram3 : Tree 12 := .close 6 0x4321213032a9a296a3949243
private theorem box19567_8_gram3_checked : box19567_8_gram3.checkToFrom row19567Orientation.signs (fun _ => false) box19567_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box19567_8_gram3_run (by decide +kernel)

def box19567_8_gram1 : Tree 12 := .split 22 0x43212130321021536532213032106394215321303210215321303210a294215392432130321043a921533210 3 4 (87435061130256) box19567_8_gram2 box19567_8_gram3
private theorem box19567_8_gram1_checked : box19567_8_gram1.checkToFrom row19567Orientation.signs (fun _ => false) box19567_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box19567_8_gram1_run box19567_8_gram1_left_eq box19567_8_gram1_right_eq box19567_8_gram2_checked box19567_8_gram3_checked

private def box19567_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_8_gram0_right.bind (run row19567Orientation.signs 21 0x213032102153321082302130321021532130321021536052502121303210215321303210215321303210))).map Grid.toRows)
private def box19567_8_gram4_run0 : Option (Grid 12) := box19567_8_gram4_run0Rows.map Grid.ofRows
private theorem box19567_8_gram4_run0_eq : (box19567_8_gram0_right.bind (run row19567Orientation.signs 21 0x213032102153321082302130321021532130321021536052502121303210215321303210215321303210)) = box19567_8_gram4_run0 := by decide +kernel

private theorem box19567_8_gram4_run : box19567_8_gram0_right.bind (run row19567Orientation.signs 21 0x213032102153321082302130321021532130321021536052502121303210215321303210215321303210) = box19567_8_gram4_run0 :=
  box19567_8_gram4_run0_eq

private def box19567_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_8_gram4_run0 0 0 3 4 (116833522949415) false).map Grid.toRows)
private def box19567_8_gram4_left : Option (Grid 12) := box19567_8_gram4_leftRows.map Grid.ofRows
private theorem box19567_8_gram4_left_eq : splitChild? row19567Orientation.signs box19567_8_gram4_run0 0 0 3 4 (116833522949415) false = box19567_8_gram4_left := by decide +kernel

private def box19567_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_8_gram4_run0 0 0 3 4 (116833522949415) true).map Grid.toRows)
private def box19567_8_gram4_right : Option (Grid 12) := box19567_8_gram4_rightRows.map Grid.ofRows
private theorem box19567_8_gram4_right_eq : splitChild? row19567Orientation.signs box19567_8_gram4_run0 0 0 3 4 (116833522949415) true = box19567_8_gram4_right := by decide +kernel

private theorem box19567_8_gram5_run : box19567_8_gram4_left.bind (run row19567Orientation.signs 0 0x0) = box19567_8_gram4_left :=
  run_from_zero row19567Orientation.signs 0 box19567_8_gram4_left

private def box19567_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_8_gram4_left 0 0 3 9 (160892363325204) false).map Grid.toRows)
private def box19567_8_gram5_left : Option (Grid 12) := box19567_8_gram5_leftRows.map Grid.ofRows
private theorem box19567_8_gram5_left_eq : splitChild? row19567Orientation.signs box19567_8_gram4_left 0 0 3 9 (160892363325204) false = box19567_8_gram5_left := by decide +kernel

private def box19567_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_8_gram4_left 0 0 3 9 (160892363325204) true).map Grid.toRows)
private def box19567_8_gram5_right : Option (Grid 12) := box19567_8_gram5_rightRows.map Grid.ofRows
private theorem box19567_8_gram5_right_eq : splitChild? row19567Orientation.signs box19567_8_gram4_left 0 0 3 9 (160892363325204) true = box19567_8_gram5_right := by decide +kernel

private def box19567_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_8_gram5_left.bind (run row19567Orientation.signs 1 0x9031))).map Grid.toRows)
private def box19567_8_gram6_run0 : Option (Grid 12) := box19567_8_gram6_run0Rows.map Grid.ofRows
private theorem box19567_8_gram6_run0_eq : (box19567_8_gram5_left.bind (run row19567Orientation.signs 1 0x9031)) = box19567_8_gram6_run0 := by decide +kernel

private theorem box19567_8_gram6_run : box19567_8_gram5_left.bind (run row19567Orientation.signs 1 0x9031) = box19567_8_gram6_run0 :=
  box19567_8_gram6_run0_eq

private def box19567_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_8_gram6_run0 0 0 3 4 (71693881273668) false).map Grid.toRows)
private def box19567_8_gram6_left : Option (Grid 12) := box19567_8_gram6_leftRows.map Grid.ofRows
private theorem box19567_8_gram6_left_eq : splitChild? row19567Orientation.signs box19567_8_gram6_run0 0 0 3 4 (71693881273668) false = box19567_8_gram6_left := by decide +kernel

private def box19567_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_8_gram6_run0 0 0 3 4 (71693881273668) true).map Grid.toRows)
private def box19567_8_gram6_right : Option (Grid 12) := box19567_8_gram6_rightRows.map Grid.ofRows
private theorem box19567_8_gram6_right_eq : splitChild? row19567Orientation.signs box19567_8_gram6_run0 0 0 3 4 (71693881273668) true = box19567_8_gram6_right := by decide +kernel

private def box19567_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_8_gram6_left.bind (run row19567Orientation.signs 9 0x76a474a1a041a294a1949243914381435431))).map Grid.toRows)
private def box19567_8_gram7_run0 : Option (Grid 12) := box19567_8_gram7_run0Rows.map Grid.ofRows
private theorem box19567_8_gram7_run0_eq : (box19567_8_gram6_left.bind (run row19567Orientation.signs 9 0x76a474a1a041a294a1949243914381435431)) = box19567_8_gram7_run0 := by decide +kernel

private theorem box19567_8_gram7_run : box19567_8_gram6_left.bind (run row19567Orientation.signs 9 0x76a474a1a041a294a1949243914381435431) = box19567_8_gram7_run0 :=
  box19567_8_gram7_run0_eq

private def box19567_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_8_gram7_run0 0 0 3 9 (137782141837352) false).map Grid.toRows)
private def box19567_8_gram7_left : Option (Grid 12) := box19567_8_gram7_leftRows.map Grid.ofRows
private theorem box19567_8_gram7_left_eq : splitChild? row19567Orientation.signs box19567_8_gram7_run0 0 0 3 9 (137782141837352) false = box19567_8_gram7_left := by decide +kernel

private def box19567_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_8_gram7_run0 0 0 3 9 (137782141837352) true).map Grid.toRows)
private def box19567_8_gram7_right : Option (Grid 12) := box19567_8_gram7_rightRows.map Grid.ofRows
private theorem box19567_8_gram7_right_eq : splitChild? row19567Orientation.signs box19567_8_gram7_run0 0 0 3 9 (137782141837352) true = box19567_8_gram7_right := by decide +kernel

private def box19567_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_8_gram7_left.bind (run row19567Orientation.signs 32 0x90a7a097a094a084976497837483a873904387614051a3985496a8737063956276a1a39876a47483a8739243605265325031a890321087b321538043a04274a15361b3a7a296a8948694a3946394a194a09484938193924391439043))).map Grid.toRows)
private def box19567_8_gram8_run0 : Option (Grid 12) := box19567_8_gram8_run0Rows.map Grid.ofRows
private theorem box19567_8_gram8_run0_eq : (box19567_8_gram7_left.bind (run row19567Orientation.signs 32 0x90a7a097a094a084976497837483a873904387614051a3985496a8737063956276a1a39876a47483a8739243605265325031a890321087b321538043a04274a15361b3a7a296a8948694a3946394a194a09484938193924391439043)) = box19567_8_gram8_run0 := by decide +kernel

private def box19567_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_8_gram8_run0.bind (run row19567Orientation.signs 14 0x90a7a097a094a084976497837483a873904387614051a3985496a873))).map Grid.toRows)
private def box19567_8_gram8_run32 : Option (Grid 12) := box19567_8_gram8_run32Rows.map Grid.ofRows
private theorem box19567_8_gram8_run32_eq : (box19567_8_gram8_run0.bind (run row19567Orientation.signs 14 0x90a7a097a094a084976497837483a873904387614051a3985496a873)) = box19567_8_gram8_run32 := by decide +kernel

private theorem box19567_8_gram8_run : box19567_8_gram7_left.bind (run row19567Orientation.signs 46 0x90a7a097a094a084976497837483a873904387614051a3985496a8737063956276a1a39876a47483a8739243605265325031a890321087b321538043a04274a15361b3a7a296a8948694a3946394a194a09484938193924391439043) = box19567_8_gram8_run32 :=
  run_from_eq row19567Orientation.signs 32 14 0x90a7a097a094a084976497837483a873904387614051a3985496a8737063956276a1a39876a47483a8739243605265325031a890321087b321538043a04274a15361b3a7a296a8948694a3946394a194a09484938193924391439043 box19567_8_gram8_run0_eq (box19567_8_gram8_run32_eq)

def box19567_8_gram8 : Tree 12 := .close 46 0x90a7a097a094a084976497837483a873904387614051a3985496a8737063956276a1a39876a47483a8739243605265325031a890321087b321538043a04274a15361b3a7a296a8948694a3946394a194a09484938193924391439043
private theorem box19567_8_gram8_checked : box19567_8_gram8.checkToFrom row19567Orientation.signs (fun _ => false) box19567_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box19567_8_gram8_run (by decide +kernel)

private def box19567_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_8_gram7_right.bind (run row19567Orientation.signs 14 0xa197978397a187619764976376a174a186946394a194849381939143))).map Grid.toRows)
private def box19567_8_gram9_run0 : Option (Grid 12) := box19567_8_gram9_run0Rows.map Grid.ofRows
private theorem box19567_8_gram9_run0_eq : (box19567_8_gram7_right.bind (run row19567Orientation.signs 14 0xa197978397a187619764976376a174a186946394a194849381939143)) = box19567_8_gram9_run0 := by decide +kernel

private theorem box19567_8_gram9_run : box19567_8_gram7_right.bind (run row19567Orientation.signs 14 0xa197978397a187619764976376a174a186946394a194849381939143) = box19567_8_gram9_run0 :=
  box19567_8_gram9_run0_eq

def box19567_8_gram9 : Tree 12 := .close 14 0xa197978397a187619764976376a174a186946394a194849381939143
private theorem box19567_8_gram9_checked : box19567_8_gram9.checkToFrom row19567Orientation.signs (fun _ => false) box19567_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box19567_8_gram9_run (by decide +kernel)

def box19567_8_gram7 : Tree 12 := .split 9 0x76a474a1a041a294a1949243914381435431 3 9 (137782141837352) box19567_8_gram8 box19567_8_gram9
private theorem box19567_8_gram7_checked : box19567_8_gram7.checkToFrom row19567Orientation.signs (fun _ => false) box19567_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box19567_8_gram7_run box19567_8_gram7_left_eq box19567_8_gram7_right_eq box19567_8_gram8_checked box19567_8_gram9_checked

private def box19567_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_8_gram6_right.bind (run row19567Orientation.signs 17 0x605250212130a296a09492436532a0323240a8946394a29460948493924390434031))).map Grid.toRows)
private def box19567_8_gram10_run0 : Option (Grid 12) := box19567_8_gram10_run0Rows.map Grid.ofRows
private theorem box19567_8_gram10_run0_eq : (box19567_8_gram6_right.bind (run row19567Orientation.signs 17 0x605250212130a296a09492436532a0323240a8946394a29460948493924390434031)) = box19567_8_gram10_run0 := by decide +kernel

private theorem box19567_8_gram10_run : box19567_8_gram6_right.bind (run row19567Orientation.signs 17 0x605250212130a296a09492436532a0323240a8946394a29460948493924390434031) = box19567_8_gram10_run0 :=
  box19567_8_gram10_run0_eq

private def box19567_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_8_gram10_run0 0 0 3 9 (137782141837352) false).map Grid.toRows)
private def box19567_8_gram10_left : Option (Grid 12) := box19567_8_gram10_leftRows.map Grid.ofRows
private theorem box19567_8_gram10_left_eq : splitChild? row19567Orientation.signs box19567_8_gram10_run0 0 0 3 9 (137782141837352) false = box19567_8_gram10_left := by decide +kernel

private def box19567_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_8_gram10_run0 0 0 3 9 (137782141837352) true).map Grid.toRows)
private def box19567_8_gram10_right : Option (Grid 12) := box19567_8_gram10_rightRows.map Grid.ofRows
private theorem box19567_8_gram10_right_eq : splitChild? row19567Orientation.signs box19567_8_gram10_run0 0 0 3 9 (137782141837352) true = box19567_8_gram10_right := by decide +kernel

private def box19567_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_8_gram10_left.bind (run row19567Orientation.signs 15 0x105353625021213032102153536232102153536232102153536253616394))).map Grid.toRows)
private def box19567_8_gram11_run0 : Option (Grid 12) := box19567_8_gram11_run0Rows.map Grid.ofRows
private theorem box19567_8_gram11_run0_eq : (box19567_8_gram10_left.bind (run row19567Orientation.signs 15 0x105353625021213032102153536232102153536232102153536253616394)) = box19567_8_gram11_run0 := by decide +kernel

private theorem box19567_8_gram11_run : box19567_8_gram10_left.bind (run row19567Orientation.signs 15 0x105353625021213032102153536232102153536232102153536253616394) = box19567_8_gram11_run0 :=
  box19567_8_gram11_run0_eq

def box19567_8_gram11 : Tree 12 := .close 15 0x105353625021213032102153536232102153536232102153536253616394
private theorem box19567_8_gram11_checked : box19567_8_gram11.checkToFrom row19567Orientation.signs (fun _ => false) box19567_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box19567_8_gram11_run (by decide +kernel)

private def box19567_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_8_gram10_right.bind (run row19567Orientation.signs 12 0x906260949783906270818731a39463946094819391439062))).map Grid.toRows)
private def box19567_8_gram12_run0 : Option (Grid 12) := box19567_8_gram12_run0Rows.map Grid.ofRows
private theorem box19567_8_gram12_run0_eq : (box19567_8_gram10_right.bind (run row19567Orientation.signs 12 0x906260949783906270818731a39463946094819391439062)) = box19567_8_gram12_run0 := by decide +kernel

private theorem box19567_8_gram12_run : box19567_8_gram10_right.bind (run row19567Orientation.signs 12 0x906260949783906270818731a39463946094819391439062) = box19567_8_gram12_run0 :=
  box19567_8_gram12_run0_eq

private def box19567_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_8_gram12_run0 0 0 3 4 (94263702111541) false).map Grid.toRows)
private def box19567_8_gram12_left : Option (Grid 12) := box19567_8_gram12_leftRows.map Grid.ofRows
private theorem box19567_8_gram12_left_eq : splitChild? row19567Orientation.signs box19567_8_gram12_run0 0 0 3 4 (94263702111541) false = box19567_8_gram12_left := by decide +kernel

private def box19567_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_8_gram12_run0 0 0 3 4 (94263702111541) true).map Grid.toRows)
private def box19567_8_gram12_right : Option (Grid 12) := box19567_8_gram12_rightRows.map Grid.ofRows
private theorem box19567_8_gram12_right_eq : splitChild? row19567Orientation.signs box19567_8_gram12_run0 0 0 3 4 (94263702111541) true = box19567_8_gram12_right := by decide +kernel

private def box19567_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_8_gram12_left.bind (run row19567Orientation.signs 32 0x7186817687b5876586a476a471a4a873756386438543814374a2536276326532543276a17561536172a08740324074307230851070a9a296a3946394a1946194a09476a370a3849392439143814390438043a342a04240313240))).map Grid.toRows)
private def box19567_8_gram13_run0 : Option (Grid 12) := box19567_8_gram13_run0Rows.map Grid.ofRows
private theorem box19567_8_gram13_run0_eq : (box19567_8_gram12_left.bind (run row19567Orientation.signs 32 0x7186817687b5876586a476a471a4a873756386438543814374a2536276326532543276a17561536172a08740324074307230851070a9a296a3946394a1946194a09476a370a3849392439143814390438043a342a04240313240)) = box19567_8_gram13_run0 := by decide +kernel

private def box19567_8_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_8_gram13_run0.bind (run row19567Orientation.signs 13 0x7186817687b5876586a476a471a4a873756386438543814374a2))).map Grid.toRows)
private def box19567_8_gram13_run32 : Option (Grid 12) := box19567_8_gram13_run32Rows.map Grid.ofRows
private theorem box19567_8_gram13_run32_eq : (box19567_8_gram13_run0.bind (run row19567Orientation.signs 13 0x7186817687b5876586a476a471a4a873756386438543814374a2)) = box19567_8_gram13_run32 := by decide +kernel

private theorem box19567_8_gram13_run : box19567_8_gram12_left.bind (run row19567Orientation.signs 45 0x7186817687b5876586a476a471a4a873756386438543814374a2536276326532543276a17561536172a08740324074307230851070a9a296a3946394a1946194a09476a370a3849392439143814390438043a342a04240313240) = box19567_8_gram13_run32 :=
  run_from_eq row19567Orientation.signs 32 13 0x7186817687b5876586a476a471a4a873756386438543814374a2536276326532543276a17561536172a08740324074307230851070a9a296a3946394a1946194a09476a370a3849392439143814390438043a342a04240313240 box19567_8_gram13_run0_eq (box19567_8_gram13_run32_eq)

def box19567_8_gram13 : Tree 12 := .close 45 0x7186817687b5876586a476a471a4a873756386438543814374a2536276326532543276a17561536172a08740324074307230851070a9a296a3946394a1946194a09476a370a3849392439143814390438043a342a04240313240
private theorem box19567_8_gram13_checked : box19567_8_gram13.checkToFrom row19567Orientation.signs (fun _ => false) box19567_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box19567_8_gram13_run (by decide +kernel)

private def box19567_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_8_gram12_right.bind (run row19567Orientation.signs 11 0xa983a8738731a890a394a09481939143904380434031))).map Grid.toRows)
private def box19567_8_gram14_run0 : Option (Grid 12) := box19567_8_gram14_run0Rows.map Grid.ofRows
private theorem box19567_8_gram14_run0_eq : (box19567_8_gram12_right.bind (run row19567Orientation.signs 11 0xa983a8738731a890a394a09481939143904380434031)) = box19567_8_gram14_run0 := by decide +kernel

private theorem box19567_8_gram14_run : box19567_8_gram12_right.bind (run row19567Orientation.signs 11 0xa983a8738731a890a394a09481939143904380434031) = box19567_8_gram14_run0 :=
  box19567_8_gram14_run0_eq

def box19567_8_gram14 : Tree 12 := .close 11 0xa983a8738731a890a394a09481939143904380434031
private theorem box19567_8_gram14_checked : box19567_8_gram14.checkToFrom row19567Orientation.signs (fun _ => false) box19567_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box19567_8_gram14_run (by decide +kernel)

def box19567_8_gram12 : Tree 12 := .split 12 0x906260949783906270818731a39463946094819391439062 3 4 (94263702111541) box19567_8_gram13 box19567_8_gram14
private theorem box19567_8_gram12_checked : box19567_8_gram12.checkToFrom row19567Orientation.signs (fun _ => false) box19567_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box19567_8_gram12_run box19567_8_gram12_left_eq box19567_8_gram12_right_eq box19567_8_gram13_checked box19567_8_gram14_checked

def box19567_8_gram10 : Tree 12 := .split 17 0x605250212130a296a09492436532a0323240a8946394a29460948493924390434031 3 9 (137782141837352) box19567_8_gram11 box19567_8_gram12
private theorem box19567_8_gram10_checked : box19567_8_gram10.checkToFrom row19567Orientation.signs (fun _ => false) box19567_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box19567_8_gram10_run box19567_8_gram10_left_eq box19567_8_gram10_right_eq box19567_8_gram11_checked box19567_8_gram12_checked

def box19567_8_gram6 : Tree 12 := .split 1 0x9031 3 4 (71693881273668) box19567_8_gram7 box19567_8_gram10
private theorem box19567_8_gram6_checked : box19567_8_gram6.checkToFrom row19567Orientation.signs (fun _ => false) box19567_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box19567_8_gram6_run box19567_8_gram6_left_eq box19567_8_gram6_right_eq box19567_8_gram7_checked box19567_8_gram10_checked

private def box19567_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_8_gram5_right.bind (run row19567Orientation.signs 3 0x903181939143))).map Grid.toRows)
private def box19567_8_gram15_run0 : Option (Grid 12) := box19567_8_gram15_run0Rows.map Grid.ofRows
private theorem box19567_8_gram15_run0_eq : (box19567_8_gram5_right.bind (run row19567Orientation.signs 3 0x903181939143)) = box19567_8_gram15_run0 := by decide +kernel

private theorem box19567_8_gram15_run : box19567_8_gram5_right.bind (run row19567Orientation.signs 3 0x903181939143) = box19567_8_gram15_run0 :=
  box19567_8_gram15_run0_eq

private def box19567_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_8_gram15_run0 0 0 3 4 (71693881273668) false).map Grid.toRows)
private def box19567_8_gram15_left : Option (Grid 12) := box19567_8_gram15_leftRows.map Grid.ofRows
private theorem box19567_8_gram15_left_eq : splitChild? row19567Orientation.signs box19567_8_gram15_run0 0 0 3 4 (71693881273668) false = box19567_8_gram15_left := by decide +kernel

private def box19567_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_8_gram15_run0 0 0 3 4 (71693881273668) true).map Grid.toRows)
private def box19567_8_gram15_right : Option (Grid 12) := box19567_8_gram15_rightRows.map Grid.ofRows
private theorem box19567_8_gram15_right_eq : splitChild? row19567Orientation.signs box19567_8_gram15_run0 0 0 3 4 (71693881273668) true = box19567_8_gram15_right := by decide +kernel

private def box19567_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_8_gram15_left.bind (run row19567Orientation.signs 16 0x41a991a7a197978397a1876186949764978376a174a18490a194914390438431))).map Grid.toRows)
private def box19567_8_gram16_run0 : Option (Grid 12) := box19567_8_gram16_run0Rows.map Grid.ofRows
private theorem box19567_8_gram16_run0_eq : (box19567_8_gram15_left.bind (run row19567Orientation.signs 16 0x41a991a7a197978397a1876186949764978376a174a18490a194914390438431)) = box19567_8_gram16_run0 := by decide +kernel

private theorem box19567_8_gram16_run : box19567_8_gram15_left.bind (run row19567Orientation.signs 16 0x41a991a7a197978397a1876186949764978376a174a18490a194914390438431) = box19567_8_gram16_run0 :=
  box19567_8_gram16_run0_eq

def box19567_8_gram16 : Tree 12 := .close 16 0x41a991a7a197978397a1876186949764978376a174a18490a194914390438431
private theorem box19567_8_gram16_checked : box19567_8_gram16.checkToFrom row19567Orientation.signs (fun _ => false) box19567_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box19567_8_gram16_run (by decide +kernel)

private def box19567_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_8_gram15_right.bind (run row19567Orientation.signs 4 0x21303240a0414031))).map Grid.toRows)
private def box19567_8_gram17_run0 : Option (Grid 12) := box19567_8_gram17_run0Rows.map Grid.ofRows
private theorem box19567_8_gram17_run0_eq : (box19567_8_gram15_right.bind (run row19567Orientation.signs 4 0x21303240a0414031)) = box19567_8_gram17_run0 := by decide +kernel

private theorem box19567_8_gram17_run : box19567_8_gram15_right.bind (run row19567Orientation.signs 4 0x21303240a0414031) = box19567_8_gram17_run0 :=
  box19567_8_gram17_run0_eq

private def box19567_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_8_gram17_run0 0 0 3 9 (184002584813056) false).map Grid.toRows)
private def box19567_8_gram17_left : Option (Grid 12) := box19567_8_gram17_leftRows.map Grid.ofRows
private theorem box19567_8_gram17_left_eq : splitChild? row19567Orientation.signs box19567_8_gram17_run0 0 0 3 9 (184002584813056) false = box19567_8_gram17_left := by decide +kernel

private def box19567_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_8_gram17_run0 0 0 3 9 (184002584813056) true).map Grid.toRows)
private def box19567_8_gram17_right : Option (Grid 12) := box19567_8_gram17_rightRows.map Grid.ofRows
private theorem box19567_8_gram17_right_eq : splitChild? row19567Orientation.signs box19567_8_gram17_run0 0 0 3 9 (184002584813056) true = box19567_8_gram17_right := by decide +kernel

private def box19567_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_8_gram17_left.bind (run row19567Orientation.signs 2 0xa8948493))).map Grid.toRows)
private def box19567_8_gram18_run0 : Option (Grid 12) := box19567_8_gram18_run0Rows.map Grid.ofRows
private theorem box19567_8_gram18_run0_eq : (box19567_8_gram17_left.bind (run row19567Orientation.signs 2 0xa8948493)) = box19567_8_gram18_run0 := by decide +kernel

private theorem box19567_8_gram18_run : box19567_8_gram17_left.bind (run row19567Orientation.signs 2 0xa8948493) = box19567_8_gram18_run0 :=
  box19567_8_gram18_run0_eq

private def box19567_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_8_gram18_run0 0 0 3 4 (94263702111541) false).map Grid.toRows)
private def box19567_8_gram18_left : Option (Grid 12) := box19567_8_gram18_leftRows.map Grid.ofRows
private theorem box19567_8_gram18_left_eq : splitChild? row19567Orientation.signs box19567_8_gram18_run0 0 0 3 4 (94263702111541) false = box19567_8_gram18_left := by decide +kernel

private def box19567_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_8_gram18_run0 0 0 3 4 (94263702111541) true).map Grid.toRows)
private def box19567_8_gram18_right : Option (Grid 12) := box19567_8_gram18_rightRows.map Grid.ofRows
private theorem box19567_8_gram18_right_eq : splitChild? row19567Orientation.signs box19567_8_gram18_run0 0 0 3 4 (94263702111541) true = box19567_8_gram18_right := by decide +kernel

private def box19567_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_8_gram18_left.bind (run row19567Orientation.signs 31 0xa19881a7a19787b5876586949783a87397637563716385436532543276a175618731a890849032408510a3946394a1946194a09491438143904380434031))).map Grid.toRows)
private def box19567_8_gram19_run0 : Option (Grid 12) := box19567_8_gram19_run0Rows.map Grid.ofRows
private theorem box19567_8_gram19_run0_eq : (box19567_8_gram18_left.bind (run row19567Orientation.signs 31 0xa19881a7a19787b5876586949783a87397637563716385436532543276a175618731a890849032408510a3946394a1946194a09491438143904380434031)) = box19567_8_gram19_run0 := by decide +kernel

private theorem box19567_8_gram19_run : box19567_8_gram18_left.bind (run row19567Orientation.signs 31 0xa19881a7a19787b5876586949783a87397637563716385436532543276a175618731a890849032408510a3946394a1946194a09491438143904380434031) = box19567_8_gram19_run0 :=
  box19567_8_gram19_run0_eq

def box19567_8_gram19 : Tree 12 := .close 31 0xa19881a7a19787b5876586949783a87397637563716385436532543276a175618731a890849032408510a3946394a1946194a09491438143904380434031
private theorem box19567_8_gram19_checked : box19567_8_gram19.checkToFrom row19567Orientation.signs (fun _ => false) box19567_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box19567_8_gram19_run (by decide +kernel)

private def box19567_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_8_gram18_right.bind (run row19567Orientation.signs 20 0x90a7a097a08470a39783a8739753956270818731a890a394a0949264849392438143904342314031))).map Grid.toRows)
private def box19567_8_gram20_run0 : Option (Grid 12) := box19567_8_gram20_run0Rows.map Grid.ofRows
private theorem box19567_8_gram20_run0_eq : (box19567_8_gram18_right.bind (run row19567Orientation.signs 20 0x90a7a097a08470a39783a8739753956270818731a890a394a0949264849392438143904342314031)) = box19567_8_gram20_run0 := by decide +kernel

private theorem box19567_8_gram20_run : box19567_8_gram18_right.bind (run row19567Orientation.signs 20 0x90a7a097a08470a39783a8739753956270818731a890a394a0949264849392438143904342314031) = box19567_8_gram20_run0 :=
  box19567_8_gram20_run0_eq

def box19567_8_gram20 : Tree 12 := .close 20 0x90a7a097a08470a39783a8739753956270818731a890a394a0949264849392438143904342314031
private theorem box19567_8_gram20_checked : box19567_8_gram20.checkToFrom row19567Orientation.signs (fun _ => false) box19567_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box19567_8_gram20_run (by decide +kernel)

def box19567_8_gram18 : Tree 12 := .split 2 0xa8948493 3 4 (94263702111541) box19567_8_gram19 box19567_8_gram20
private theorem box19567_8_gram18_checked : box19567_8_gram18.checkToFrom row19567Orientation.signs (fun _ => false) box19567_8_gram17_left = true :=
  Tree.checkToFrom_split_eq box19567_8_gram18_run box19567_8_gram18_left_eq box19567_8_gram18_right_eq box19567_8_gram19_checked box19567_8_gram20_checked

private def box19567_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_8_gram17_right.bind (run row19567Orientation.signs 2 0xa8948493))).map Grid.toRows)
private def box19567_8_gram21_run0 : Option (Grid 12) := box19567_8_gram21_run0Rows.map Grid.ofRows
private theorem box19567_8_gram21_run0_eq : (box19567_8_gram17_right.bind (run row19567Orientation.signs 2 0xa8948493)) = box19567_8_gram21_run0 := by decide +kernel

private theorem box19567_8_gram21_run : box19567_8_gram17_right.bind (run row19567Orientation.signs 2 0xa8948493) = box19567_8_gram21_run0 :=
  box19567_8_gram21_run0_eq

private def box19567_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_8_gram21_run0 0 0 3 4 (94263702111541) false).map Grid.toRows)
private def box19567_8_gram21_left : Option (Grid 12) := box19567_8_gram21_leftRows.map Grid.ofRows
private theorem box19567_8_gram21_left_eq : splitChild? row19567Orientation.signs box19567_8_gram21_run0 0 0 3 4 (94263702111541) false = box19567_8_gram21_left := by decide +kernel

private def box19567_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_8_gram21_run0 0 0 3 4 (94263702111541) true).map Grid.toRows)
private def box19567_8_gram21_right : Option (Grid 12) := box19567_8_gram21_rightRows.map Grid.ofRows
private theorem box19567_8_gram21_right_eq : splitChild? row19567Orientation.signs box19567_8_gram21_run0 0 0 3 4 (94263702111541) true = box19567_8_gram21_right := by decide +kernel

private def box19567_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_8_gram21_left.bind (run row19567Orientation.signs 18 0x817676a471a474837681867187618694814376a174a18490a19461949143904380434031))).map Grid.toRows)
private def box19567_8_gram22_run0 : Option (Grid 12) := box19567_8_gram22_run0Rows.map Grid.ofRows
private theorem box19567_8_gram22_run0_eq : (box19567_8_gram21_left.bind (run row19567Orientation.signs 18 0x817676a471a474837681867187618694814376a174a18490a19461949143904380434031)) = box19567_8_gram22_run0 := by decide +kernel

private theorem box19567_8_gram22_run : box19567_8_gram21_left.bind (run row19567Orientation.signs 18 0x817676a471a474837681867187618694814376a174a18490a19461949143904380434031) = box19567_8_gram22_run0 :=
  box19567_8_gram22_run0_eq

def box19567_8_gram22 : Tree 12 := .close 18 0x817676a471a474837681867187618694814376a174a18490a19461949143904380434031
private theorem box19567_8_gram22_checked : box19567_8_gram22.checkToFrom row19567Orientation.signs (fun _ => false) box19567_8_gram21_left = true :=
  Tree.checkToFrom_close_eq box19567_8_gram22_run (by decide +kernel)

private def box19567_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_8_gram21_right.bind (run row19567Orientation.signs 29 0x92a8a29892a6a896a296829686a48694a2849264a873824387314231a8908490924021303210a394a294a0949243814321439043804340313240))).map Grid.toRows)
private def box19567_8_gram23_run0 : Option (Grid 12) := box19567_8_gram23_run0Rows.map Grid.ofRows
private theorem box19567_8_gram23_run0_eq : (box19567_8_gram21_right.bind (run row19567Orientation.signs 29 0x92a8a29892a6a896a296829686a48694a2849264a873824387314231a8908490924021303210a394a294a0949243814321439043804340313240)) = box19567_8_gram23_run0 := by decide +kernel

private theorem box19567_8_gram23_run : box19567_8_gram21_right.bind (run row19567Orientation.signs 29 0x92a8a29892a6a896a296829686a48694a2849264a873824387314231a8908490924021303210a394a294a0949243814321439043804340313240) = box19567_8_gram23_run0 :=
  box19567_8_gram23_run0_eq

def box19567_8_gram23 : Tree 12 := .close 29 0x92a8a29892a6a896a296829686a48694a2849264a873824387314231a8908490924021303210a394a294a0949243814321439043804340313240
private theorem box19567_8_gram23_checked : box19567_8_gram23.checkToFrom row19567Orientation.signs (fun _ => false) box19567_8_gram21_right = true :=
  Tree.checkToFrom_close_eq box19567_8_gram23_run (by decide +kernel)

def box19567_8_gram21 : Tree 12 := .split 2 0xa8948493 3 4 (94263702111541) box19567_8_gram22 box19567_8_gram23
private theorem box19567_8_gram21_checked : box19567_8_gram21.checkToFrom row19567Orientation.signs (fun _ => false) box19567_8_gram17_right = true :=
  Tree.checkToFrom_split_eq box19567_8_gram21_run box19567_8_gram21_left_eq box19567_8_gram21_right_eq box19567_8_gram22_checked box19567_8_gram23_checked

def box19567_8_gram17 : Tree 12 := .split 4 0x21303240a0414031 3 9 (184002584813056) box19567_8_gram18 box19567_8_gram21
private theorem box19567_8_gram17_checked : box19567_8_gram17.checkToFrom row19567Orientation.signs (fun _ => false) box19567_8_gram15_right = true :=
  Tree.checkToFrom_split_eq box19567_8_gram17_run box19567_8_gram17_left_eq box19567_8_gram17_right_eq box19567_8_gram18_checked box19567_8_gram21_checked

def box19567_8_gram15 : Tree 12 := .split 3 0x903181939143 3 4 (71693881273668) box19567_8_gram16 box19567_8_gram17
private theorem box19567_8_gram15_checked : box19567_8_gram15.checkToFrom row19567Orientation.signs (fun _ => false) box19567_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box19567_8_gram15_run box19567_8_gram15_left_eq box19567_8_gram15_right_eq box19567_8_gram16_checked box19567_8_gram17_checked

def box19567_8_gram5 : Tree 12 := .split 0 0x0 3 9 (160892363325204) box19567_8_gram6 box19567_8_gram15
private theorem box19567_8_gram5_checked : box19567_8_gram5.checkToFrom row19567Orientation.signs (fun _ => false) box19567_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box19567_8_gram5_run box19567_8_gram5_left_eq box19567_8_gram5_right_eq box19567_8_gram6_checked box19567_8_gram15_checked

private theorem box19567_8_gram24_run : box19567_8_gram4_right.bind (run row19567Orientation.signs 0 0x0) = box19567_8_gram4_right :=
  run_from_zero row19567Orientation.signs 0 box19567_8_gram4_right

private def box19567_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_8_gram4_right 0 0 3 9 (160892363325204) false).map Grid.toRows)
private def box19567_8_gram24_left : Option (Grid 12) := box19567_8_gram24_leftRows.map Grid.ofRows
private theorem box19567_8_gram24_left_eq : splitChild? row19567Orientation.signs box19567_8_gram4_right 0 0 3 9 (160892363325204) false = box19567_8_gram24_left := by decide +kernel

private def box19567_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_8_gram4_right 0 0 3 9 (160892363325204) true).map Grid.toRows)
private def box19567_8_gram24_right : Option (Grid 12) := box19567_8_gram24_rightRows.map Grid.ofRows
private theorem box19567_8_gram24_right_eq : splitChild? row19567Orientation.signs box19567_8_gram4_right 0 0 3 9 (160892363325204) true = box19567_8_gram24_right := by decide +kernel

private def box19567_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_8_gram24_left.bind (run row19567Orientation.signs 17 0x8490a89490626042849090a260a29562a042a296a29492649243a0434231403143a9))).map Grid.toRows)
private def box19567_8_gram25_run0 : Option (Grid 12) := box19567_8_gram25_run0Rows.map Grid.ofRows
private theorem box19567_8_gram25_run0_eq : (box19567_8_gram24_left.bind (run row19567Orientation.signs 17 0x8490a89490626042849090a260a29562a042a296a29492649243a0434231403143a9)) = box19567_8_gram25_run0 := by decide +kernel

private theorem box19567_8_gram25_run : box19567_8_gram24_left.bind (run row19567Orientation.signs 17 0x8490a89490626042849090a260a29562a042a296a29492649243a0434231403143a9) = box19567_8_gram25_run0 :=
  box19567_8_gram25_run0_eq

private def box19567_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_8_gram25_run0 0 0 3 4 (149374743512969) false).map Grid.toRows)
private def box19567_8_gram25_left : Option (Grid 12) := box19567_8_gram25_leftRows.map Grid.ofRows
private theorem box19567_8_gram25_left_eq : splitChild? row19567Orientation.signs box19567_8_gram25_run0 0 0 3 4 (149374743512969) false = box19567_8_gram25_left := by decide +kernel

private def box19567_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_8_gram25_run0 0 0 3 4 (149374743512969) true).map Grid.toRows)
private def box19567_8_gram25_right : Option (Grid 12) := box19567_8_gram25_rightRows.map Grid.ofRows
private theorem box19567_8_gram25_right_eq : splitChild? row19567Orientation.signs box19567_8_gram25_run0 0 0 3 4 (149374743512969) true = box19567_8_gram25_right := by decide +kernel

private def box19567_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_8_gram25_left.bind (run row19567Orientation.signs 32 0xa098a097976476a370a39783a8739753904390626052a3426342a0426042653232418731423140314321502174302130321021a46394a19491438143704340314321))).map Grid.toRows)
private def box19567_8_gram26_run0 : Option (Grid 12) := box19567_8_gram26_run0Rows.map Grid.ofRows
private theorem box19567_8_gram26_run0_eq : (box19567_8_gram25_left.bind (run row19567Orientation.signs 32 0xa098a097976476a370a39783a8739753904390626052a3426342a0426042653232418731423140314321502174302130321021a46394a19491438143704340314321)) = box19567_8_gram26_run0 := by decide +kernel

private def box19567_8_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_8_gram26_run0.bind (run row19567Orientation.signs 1 0xa098))).map Grid.toRows)
private def box19567_8_gram26_run32 : Option (Grid 12) := box19567_8_gram26_run32Rows.map Grid.ofRows
private theorem box19567_8_gram26_run32_eq : (box19567_8_gram26_run0.bind (run row19567Orientation.signs 1 0xa098)) = box19567_8_gram26_run32 := by decide +kernel

private theorem box19567_8_gram26_run : box19567_8_gram25_left.bind (run row19567Orientation.signs 33 0xa098a097976476a370a39783a8739753904390626052a3426342a0426042653232418731423140314321502174302130321021a46394a19491438143704340314321) = box19567_8_gram26_run32 :=
  run_from_eq row19567Orientation.signs 32 1 0xa098a097976476a370a39783a8739753904390626052a3426342a0426042653232418731423140314321502174302130321021a46394a19491438143704340314321 box19567_8_gram26_run0_eq (box19567_8_gram26_run32_eq)

def box19567_8_gram26 : Tree 12 := .close 33 0xa098a097976476a370a39783a8739753904390626052a3426342a0426042653232418731423140314321502174302130321021a46394a19491438143704340314321
private theorem box19567_8_gram26_checked : box19567_8_gram26.checkToFrom row19567Orientation.signs (fun _ => false) box19567_8_gram25_left = true :=
  Tree.checkToFrom_close_eq box19567_8_gram26_run (by decide +kernel)

private def box19567_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_8_gram25_right.bind (run row19567Orientation.signs 4 0x4032324142314321))).map Grid.toRows)
private def box19567_8_gram27_run0 : Option (Grid 12) := box19567_8_gram27_run0Rows.map Grid.ofRows
private theorem box19567_8_gram27_run0_eq : (box19567_8_gram25_right.bind (run row19567Orientation.signs 4 0x4032324142314321)) = box19567_8_gram27_run0 := by decide +kernel

private theorem box19567_8_gram27_run : box19567_8_gram25_right.bind (run row19567Orientation.signs 4 0x4032324142314321) = box19567_8_gram27_run0 :=
  box19567_8_gram27_run0_eq

def box19567_8_gram27 : Tree 12 := .close 4 0x4032324142314321
private theorem box19567_8_gram27_checked : box19567_8_gram27.checkToFrom row19567Orientation.signs (fun _ => false) box19567_8_gram25_right = true :=
  Tree.checkToFrom_close_eq box19567_8_gram27_run (by decide +kernel)

def box19567_8_gram25 : Tree 12 := .split 17 0x8490a89490626042849090a260a29562a042a296a29492649243a0434231403143a9 3 4 (149374743512969) box19567_8_gram26 box19567_8_gram27
private theorem box19567_8_gram25_checked : box19567_8_gram25.checkToFrom row19567Orientation.signs (fun _ => false) box19567_8_gram24_left = true :=
  Tree.checkToFrom_split_eq box19567_8_gram25_run box19567_8_gram25_left_eq box19567_8_gram25_right_eq box19567_8_gram26_checked box19567_8_gram27_checked

private def box19567_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_8_gram24_right.bind (run row19567Orientation.signs 1 0x43a9))).map Grid.toRows)
private def box19567_8_gram28_run0 : Option (Grid 12) := box19567_8_gram28_run0Rows.map Grid.ofRows
private theorem box19567_8_gram28_run0_eq : (box19567_8_gram24_right.bind (run row19567Orientation.signs 1 0x43a9)) = box19567_8_gram28_run0 := by decide +kernel

private theorem box19567_8_gram28_run : box19567_8_gram24_right.bind (run row19567Orientation.signs 1 0x43a9) = box19567_8_gram28_run0 :=
  box19567_8_gram28_run0_eq

private def box19567_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_8_gram28_run0 0 0 3 4 (157568630664150) false).map Grid.toRows)
private def box19567_8_gram28_left : Option (Grid 12) := box19567_8_gram28_leftRows.map Grid.ofRows
private theorem box19567_8_gram28_left_eq : splitChild? row19567Orientation.signs box19567_8_gram28_run0 0 0 3 4 (157568630664150) false = box19567_8_gram28_left := by decide +kernel

private def box19567_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_8_gram28_run0 0 0 3 4 (157568630664150) true).map Grid.toRows)
private def box19567_8_gram28_right : Option (Grid 12) := box19567_8_gram28_rightRows.map Grid.ofRows
private theorem box19567_8_gram28_right_eq : splitChild? row19567Orientation.signs box19567_8_gram28_run0 0 0 3 4 (157568630664150) true = box19567_8_gram28_right := by decide +kernel

private def box19567_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_8_gram28_left.bind (run row19567Orientation.signs 32 0x90a8a098a893a87387538543a89293629062a3426342a04260425432a032603232414231603140314321824021303210a296a8946394a2949264849392432143324142314321))).map Grid.toRows)
private def box19567_8_gram29_run0 : Option (Grid 12) := box19567_8_gram29_run0Rows.map Grid.ofRows
private theorem box19567_8_gram29_run0_eq : (box19567_8_gram28_left.bind (run row19567Orientation.signs 32 0x90a8a098a893a87387538543a89293629062a3426342a04260425432a032603232414231603140314321824021303210a296a8946394a2949264849392432143324142314321)) = box19567_8_gram29_run0 := by decide +kernel

private def box19567_8_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_8_gram29_run0.bind (run row19567Orientation.signs 3 0x90a8a098a893))).map Grid.toRows)
private def box19567_8_gram29_run32 : Option (Grid 12) := box19567_8_gram29_run32Rows.map Grid.ofRows
private theorem box19567_8_gram29_run32_eq : (box19567_8_gram29_run0.bind (run row19567Orientation.signs 3 0x90a8a098a893)) = box19567_8_gram29_run32 := by decide +kernel

private theorem box19567_8_gram29_run : box19567_8_gram28_left.bind (run row19567Orientation.signs 35 0x90a8a098a893a87387538543a89293629062a3426342a04260425432a032603232414231603140314321824021303210a296a8946394a2949264849392432143324142314321) = box19567_8_gram29_run32 :=
  run_from_eq row19567Orientation.signs 32 3 0x90a8a098a893a87387538543a89293629062a3426342a04260425432a032603232414231603140314321824021303210a296a8946394a2949264849392432143324142314321 box19567_8_gram29_run0_eq (box19567_8_gram29_run32_eq)

def box19567_8_gram29 : Tree 12 := .close 35 0x90a8a098a893a87387538543a89293629062a3426342a04260425432a032603232414231603140314321824021303210a296a8946394a2949264849392432143324142314321
private theorem box19567_8_gram29_checked : box19567_8_gram29.checkToFrom row19567Orientation.signs (fun _ => false) box19567_8_gram28_left = true :=
  Tree.checkToFrom_close_eq box19567_8_gram29_run (by decide +kernel)

private def box19567_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_8_gram28_right.bind (run row19567Orientation.signs 8 0xa294a2649264a2439243324142314321))).map Grid.toRows)
private def box19567_8_gram30_run0 : Option (Grid 12) := box19567_8_gram30_run0Rows.map Grid.ofRows
private theorem box19567_8_gram30_run0_eq : (box19567_8_gram28_right.bind (run row19567Orientation.signs 8 0xa294a2649264a2439243324142314321)) = box19567_8_gram30_run0 := by decide +kernel

private theorem box19567_8_gram30_run : box19567_8_gram28_right.bind (run row19567Orientation.signs 8 0xa294a2649264a2439243324142314321) = box19567_8_gram30_run0 :=
  box19567_8_gram30_run0_eq

def box19567_8_gram30 : Tree 12 := .close 8 0xa294a2649264a2439243324142314321
private theorem box19567_8_gram30_checked : box19567_8_gram30.checkToFrom row19567Orientation.signs (fun _ => false) box19567_8_gram28_right = true :=
  Tree.checkToFrom_close_eq box19567_8_gram30_run (by decide +kernel)

def box19567_8_gram28 : Tree 12 := .split 1 0x43a9 3 4 (157568630664150) box19567_8_gram29 box19567_8_gram30
private theorem box19567_8_gram28_checked : box19567_8_gram28.checkToFrom row19567Orientation.signs (fun _ => false) box19567_8_gram24_right = true :=
  Tree.checkToFrom_split_eq box19567_8_gram28_run box19567_8_gram28_left_eq box19567_8_gram28_right_eq box19567_8_gram29_checked box19567_8_gram30_checked

def box19567_8_gram24 : Tree 12 := .split 0 0x0 3 9 (160892363325204) box19567_8_gram25 box19567_8_gram28
private theorem box19567_8_gram24_checked : box19567_8_gram24.checkToFrom row19567Orientation.signs (fun _ => false) box19567_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box19567_8_gram24_run box19567_8_gram24_left_eq box19567_8_gram24_right_eq box19567_8_gram25_checked box19567_8_gram28_checked

def box19567_8_gram4 : Tree 12 := .split 21 0x213032102153321082302130321021532130321021536052502121303210215321303210215321303210 3 4 (116833522949415) box19567_8_gram5 box19567_8_gram24
private theorem box19567_8_gram4_checked : box19567_8_gram4.checkToFrom row19567Orientation.signs (fun _ => false) box19567_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box19567_8_gram4_run box19567_8_gram4_left_eq box19567_8_gram4_right_eq box19567_8_gram5_checked box19567_8_gram24_checked

def box19567_8_gram0 : Tree 12 := .split 10 0x2130321091a4a1742153213032102153ba716351 3 9 (114671920349500) box19567_8_gram1 box19567_8_gram4
private theorem box19567_8_gram0_checked : box19567_8_gram0.checkToFrom row19567Orientation.signs (fun _ => false) box19567_8_start = true :=
  Tree.checkToFrom_split_eq box19567_8_gram0_run box19567_8_gram0_left_eq box19567_8_gram0_right_eq box19567_8_gram1_checked box19567_8_gram4_checked

def box19567_8 : CoherenceTree 12 := .box box19567_8_gram0

theorem box19567_8_checked : box19567_8.withAngles row19567Pattern row19567Orientation.signs row19567Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19567Pattern) (s := row19567Orientation.signs) (cuts := row19567Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box19567_8_gram0)
    box19567_8_start_eq box19567_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
