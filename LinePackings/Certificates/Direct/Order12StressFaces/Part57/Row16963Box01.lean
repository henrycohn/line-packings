module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part57.Row16963Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part57.Row16963Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 16963 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box16963_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row16963Pattern row16963Cuts (205265626766245, 206743370393976)))).map Grid.toRows)
private def box16963_1_start : Option (Grid 12) := box16963_1_startRows.map Grid.ofRows
private theorem box16963_1_start_eq : (some (angleStart row16963Pattern row16963Cuts (205265626766245, 206743370393976))) = box16963_1_start := by decide +kernel

private def box16963_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_1_start.bind (run row16963Orientation.signs 6 0xa2b5b2a55142a04240213210))).map Grid.toRows)
private def box16963_1_gram0_run0 : Option (Grid 12) := box16963_1_gram0_run0Rows.map Grid.ofRows
private theorem box16963_1_gram0_run0_eq : (box16963_1_start.bind (run row16963Orientation.signs 6 0xa2b5b2a55142a04240213210)) = box16963_1_gram0_run0 := by decide +kernel

private theorem box16963_1_gram0_run : box16963_1_start.bind (run row16963Orientation.signs 6 0xa2b5b2a55142a04240213210) = box16963_1_gram0_run0 :=
  box16963_1_gram0_run0_eq

private def box16963_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_1_gram0_run0 0 0 0 4 (68533328135619) false).map Grid.toRows)
private def box16963_1_gram0_left : Option (Grid 12) := box16963_1_gram0_leftRows.map Grid.ofRows
private theorem box16963_1_gram0_left_eq : splitChild? row16963Orientation.signs box16963_1_gram0_run0 0 0 0 4 (68533328135619) false = box16963_1_gram0_left := by decide +kernel

private def box16963_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_1_gram0_run0 0 0 0 4 (68533328135619) true).map Grid.toRows)
private def box16963_1_gram0_right : Option (Grid 12) := box16963_1_gram0_rightRows.map Grid.ofRows
private theorem box16963_1_gram0_right_eq : splitChild? row16963Orientation.signs box16963_1_gram0_run0 0 0 0 4 (68533328135619) true = box16963_1_gram0_right := by decide +kernel

private def box16963_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_1_gram0_left.bind (run row16963Orientation.signs 5 0x607270429460a0967064))).map Grid.toRows)
private def box16963_1_gram1_run0 : Option (Grid 12) := box16963_1_gram1_run0Rows.map Grid.ofRows
private theorem box16963_1_gram1_run0_eq : (box16963_1_gram0_left.bind (run row16963Orientation.signs 5 0x607270429460a0967064)) = box16963_1_gram1_run0 := by decide +kernel

private theorem box16963_1_gram1_run : box16963_1_gram0_left.bind (run row16963Orientation.signs 5 0x607270429460a0967064) = box16963_1_gram1_run0 :=
  box16963_1_gram1_run0_eq

private def box16963_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_1_gram1_run0 0 0 0 4 (43219134031764) false).map Grid.toRows)
private def box16963_1_gram1_left : Option (Grid 12) := box16963_1_gram1_leftRows.map Grid.ofRows
private theorem box16963_1_gram1_left_eq : splitChild? row16963Orientation.signs box16963_1_gram1_run0 0 0 0 4 (43219134031764) false = box16963_1_gram1_left := by decide +kernel

private def box16963_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_1_gram1_run0 0 0 0 4 (43219134031764) true).map Grid.toRows)
private def box16963_1_gram1_right : Option (Grid 12) := box16963_1_gram1_rightRows.map Grid.ofRows
private theorem box16963_1_gram1_right_eq : splitChild? row16963Orientation.signs box16963_1_gram1_run0 0 0 0 4 (43219134031764) true = box16963_1_gram1_right := by decide +kernel

private def box16963_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_1_gram1_left.bind (run row16963Orientation.signs 32 0x432032a940a9a3974397738592a49764926453a25342a04294a0a940a24092405320a31053b9a2b5b2a554a2b3a250a2a042a240a310a2b5b2a5a04295a7a276a2b5b2a5a794a294a7609460a3409240a140a2b5b2a5a294a0946072734270429460924032404310))).map Grid.toRows)
private def box16963_1_gram2_run0 : Option (Grid 12) := box16963_1_gram2_run0Rows.map Grid.ofRows
private theorem box16963_1_gram2_run0_eq : (box16963_1_gram1_left.bind (run row16963Orientation.signs 32 0x432032a940a9a3974397738592a49764926453a25342a04294a0a940a24092405320a31053b9a2b5b2a554a2b3a250a2a042a240a310a2b5b2a5a04295a7a276a2b5b2a5a794a294a7609460a3409240a140a2b5b2a5a294a0946072734270429460924032404310)) = box16963_1_gram2_run0 := by decide +kernel

private def box16963_1_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_1_gram2_run0.bind (run row16963Orientation.signs 20 0x432032a940a9a3974397738592a49764926453a25342a04294a0a940a24092405320a31053b9a2b5))).map Grid.toRows)
private def box16963_1_gram2_run32 : Option (Grid 12) := box16963_1_gram2_run32Rows.map Grid.ofRows
private theorem box16963_1_gram2_run32_eq : (box16963_1_gram2_run0.bind (run row16963Orientation.signs 20 0x432032a940a9a3974397738592a49764926453a25342a04294a0a940a24092405320a31053b9a2b5)) = box16963_1_gram2_run32 := by decide +kernel

private theorem box16963_1_gram2_run : box16963_1_gram1_left.bind (run row16963Orientation.signs 52 0x432032a940a9a3974397738592a49764926453a25342a04294a0a940a24092405320a31053b9a2b5b2a554a2b3a250a2a042a240a310a2b5b2a5a04295a7a276a2b5b2a5a794a294a7609460a3409240a140a2b5b2a5a294a0946072734270429460924032404310) = box16963_1_gram2_run32 :=
  run_from_eq row16963Orientation.signs 32 20 0x432032a940a9a3974397738592a49764926453a25342a04294a0a940a24092405320a31053b9a2b5b2a554a2b3a250a2a042a240a310a2b5b2a5a04295a7a276a2b5b2a5a794a294a7609460a3409240a140a2b5b2a5a294a0946072734270429460924032404310 box16963_1_gram2_run0_eq (box16963_1_gram2_run32_eq)

def box16963_1_gram2 : Tree 12 := .close 52 0x432032a940a9a3974397738592a49764926453a25342a04294a0a940a24092405320a31053b9a2b5b2a554a2b3a250a2a042a240a310a2b5b2a5a04295a7a276a2b5b2a5a794a294a7609460a3409240a140a2b5b2a5a294a0946072734270429460924032404310
private theorem box16963_1_gram2_checked : box16963_1_gram2.checkToFrom row16963Orientation.signs (fun _ => false) box16963_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box16963_1_gram2_run (by decide +kernel)

private def box16963_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_1_gram1_right.bind (run row16963Orientation.signs 32 0x70b880b7b0968075b0838063b672b0728072b742b642b342b0425042b43282b1b78163a9b7a5b4a5b2a5b0a5b19354a2b3a2b1a2b762a342a142a042a321a1409140a276a2b5b2a5a794a0949043a0429460a340a276a2b5b2a5a794a294a09492439043a7609460b186a2b5b2a5a294a09471649243904361429460926091436172607263427042a341324021404310))).map Grid.toRows)
private def box16963_1_gram3_run0 : Option (Grid 12) := box16963_1_gram3_run0Rows.map Grid.ofRows
private theorem box16963_1_gram3_run0_eq : (box16963_1_gram1_right.bind (run row16963Orientation.signs 32 0x70b880b7b0968075b0838063b672b0728072b742b642b342b0425042b43282b1b78163a9b7a5b4a5b2a5b0a5b19354a2b3a2b1a2b762a342a142a042a321a1409140a276a2b5b2a5a794a0949043a0429460a340a276a2b5b2a5a794a294a09492439043a7609460b186a2b5b2a5a294a09471649243904361429460926091436172607263427042a341324021404310)) = box16963_1_gram3_run0 := by decide +kernel

private def box16963_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_1_gram3_run0.bind (run row16963Orientation.signs 32 0x70b880b7b0968075b0838063b672b0728072b742b642b342b0425042b43282b1b78163a9b7a5b4a5b2a5b0a5b19354a2b3a2b1a2b762a342a142a042a321a1409140a276a2b5b2a5a794a0949043a042))).map Grid.toRows)
private def box16963_1_gram3_run32 : Option (Grid 12) := box16963_1_gram3_run32Rows.map Grid.ofRows
private theorem box16963_1_gram3_run32_eq : (box16963_1_gram3_run0.bind (run row16963Orientation.signs 32 0x70b880b7b0968075b0838063b672b0728072b742b642b342b0425042b43282b1b78163a9b7a5b4a5b2a5b0a5b19354a2b3a2b1a2b762a342a142a042a321a1409140a276a2b5b2a5a794a0949043a042)) = box16963_1_gram3_run32 := by decide +kernel

private def box16963_1_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_1_gram3_run32.bind (run row16963Orientation.signs 8 0x70b880b7b0968075b0838063b672b072))).map Grid.toRows)
private def box16963_1_gram3_run64 : Option (Grid 12) := box16963_1_gram3_run64Rows.map Grid.ofRows
private theorem box16963_1_gram3_run64_eq : (box16963_1_gram3_run32.bind (run row16963Orientation.signs 8 0x70b880b7b0968075b0838063b672b072)) = box16963_1_gram3_run64 := by decide +kernel

private theorem box16963_1_gram3_run : box16963_1_gram1_right.bind (run row16963Orientation.signs 72 0x70b880b7b0968075b0838063b672b0728072b742b642b342b0425042b43282b1b78163a9b7a5b4a5b2a5b0a5b19354a2b3a2b1a2b762a342a142a042a321a1409140a276a2b5b2a5a794a0949043a0429460a340a276a2b5b2a5a794a294a09492439043a7609460b186a2b5b2a5a294a09471649243904361429460926091436172607263427042a341324021404310) = box16963_1_gram3_run64 :=
  run_from_eq row16963Orientation.signs 32 40 0x70b880b7b0968075b0838063b672b0728072b742b642b342b0425042b43282b1b78163a9b7a5b4a5b2a5b0a5b19354a2b3a2b1a2b762a342a142a042a321a1409140a276a2b5b2a5a794a0949043a0429460a340a276a2b5b2a5a794a294a09492439043a7609460b186a2b5b2a5a294a09471649243904361429460926091436172607263427042a341324021404310 box16963_1_gram3_run0_eq (run_from_eq row16963Orientation.signs 32 8 0x70b880b7b0968075b0838063b672b0728072b742b642b342b0425042b43282b1b78163a9b7a5b4a5b2a5b0a5b19354a2b3a2b1a2b762a342a142a042a321a1409140a276a2b5b2a5a794a0949043a042 box16963_1_gram3_run32_eq (box16963_1_gram3_run64_eq))

def box16963_1_gram3 : Tree 12 := .close 72 0x70b880b7b0968075b0838063b672b0728072b742b642b342b0425042b43282b1b78163a9b7a5b4a5b2a5b0a5b19354a2b3a2b1a2b762a342a142a042a321a1409140a276a2b5b2a5a794a0949043a0429460a340a276a2b5b2a5a794a294a09492439043a7609460b186a2b5b2a5a294a09471649243904361429460926091436172607263427042a341324021404310
private theorem box16963_1_gram3_checked : box16963_1_gram3.checkToFrom row16963Orientation.signs (fun _ => false) box16963_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box16963_1_gram3_run (by decide +kernel)

def box16963_1_gram1 : Tree 12 := .split 5 0x607270429460a0967064 0 4 (43219134031764) box16963_1_gram2 box16963_1_gram3
private theorem box16963_1_gram1_checked : box16963_1_gram1.checkToFrom row16963Orientation.signs (fun _ => false) box16963_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box16963_1_gram1_run box16963_1_gram1_left_eq box16963_1_gram1_right_eq box16963_1_gram2_checked box16963_1_gram3_checked

private def box16963_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_1_gram0_right.bind (run row16963Orientation.signs 15 0x402151877164706461422140914361726042402194602140402121404310))).map Grid.toRows)
private def box16963_1_gram4_run0 : Option (Grid 12) := box16963_1_gram4_run0Rows.map Grid.ofRows
private theorem box16963_1_gram4_run0_eq : (box16963_1_gram0_right.bind (run row16963Orientation.signs 15 0x402151877164706461422140914361726042402194602140402121404310)) = box16963_1_gram4_run0 := by decide +kernel

private theorem box16963_1_gram4_run : box16963_1_gram0_right.bind (run row16963Orientation.signs 15 0x402151877164706461422140914361726042402194602140402121404310) = box16963_1_gram4_run0 :=
  box16963_1_gram4_run0_eq

private def box16963_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_1_gram4_run0 0 0 0 4 (88727989578819) false).map Grid.toRows)
private def box16963_1_gram4_left : Option (Grid 12) := box16963_1_gram4_leftRows.map Grid.ofRows
private theorem box16963_1_gram4_left_eq : splitChild? row16963Orientation.signs box16963_1_gram4_run0 0 0 0 4 (88727989578819) false = box16963_1_gram4_left := by decide +kernel

private def box16963_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_1_gram4_run0 0 0 0 4 (88727989578819) true).map Grid.toRows)
private def box16963_1_gram4_right : Option (Grid 12) := box16963_1_gram4_rightRows.map Grid.ofRows
private theorem box16963_1_gram4_right_eq : splitChild? row16963Orientation.signs box16963_1_gram4_run0 0 0 0 4 (88727989578819) true = box16963_1_gram4_right := by decide +kernel

private def box16963_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_1_gram4_left.bind (run row16963Orientation.signs 32 0xb5a4b493b34254bab4a5b2a5a294a254924354bab4a554329231914054ba5387b4a55321946053205487508651826072734280427042843282713240214054204310))).map Grid.toRows)
private def box16963_1_gram5_run0 : Option (Grid 12) := box16963_1_gram5_run0Rows.map Grid.ofRows
private theorem box16963_1_gram5_run0_eq : (box16963_1_gram4_left.bind (run row16963Orientation.signs 32 0xb5a4b493b34254bab4a5b2a5a294a254924354bab4a554329231914054ba5387b4a55321946053205487508651826072734280427042843282713240214054204310)) = box16963_1_gram5_run0 := by decide +kernel

private def box16963_1_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_1_gram5_run0.bind (run row16963Orientation.signs 1 0xb5a4))).map Grid.toRows)
private def box16963_1_gram5_run32 : Option (Grid 12) := box16963_1_gram5_run32Rows.map Grid.ofRows
private theorem box16963_1_gram5_run32_eq : (box16963_1_gram5_run0.bind (run row16963Orientation.signs 1 0xb5a4)) = box16963_1_gram5_run32 := by decide +kernel

private theorem box16963_1_gram5_run : box16963_1_gram4_left.bind (run row16963Orientation.signs 33 0xb5a4b493b34254bab4a5b2a5a294a254924354bab4a554329231914054ba5387b4a55321946053205487508651826072734280427042843282713240214054204310) = box16963_1_gram5_run32 :=
  run_from_eq row16963Orientation.signs 32 1 0xb5a4b493b34254bab4a5b2a5a294a254924354bab4a554329231914054ba5387b4a55321946053205487508651826072734280427042843282713240214054204310 box16963_1_gram5_run0_eq (box16963_1_gram5_run32_eq)

def box16963_1_gram5 : Tree 12 := .close 33 0xb5a4b493b34254bab4a5b2a5a294a254924354bab4a554329231914054ba5387b4a55321946053205487508651826072734280427042843282713240214054204310
private theorem box16963_1_gram5_checked : box16963_1_gram5.checkToFrom row16963Orientation.signs (fun _ => false) box16963_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box16963_1_gram5_run (by decide +kernel)

private def box16963_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_1_gram4_right.bind (run row16963Orientation.signs 32 0x504354725372437250727052734270427532543250327385328575838253504353827342827140213240214053204310321053877364716461425042532140216340324021404310))).map Grid.toRows)
private def box16963_1_gram6_run0 : Option (Grid 12) := box16963_1_gram6_run0Rows.map Grid.ofRows
private theorem box16963_1_gram6_run0_eq : (box16963_1_gram4_right.bind (run row16963Orientation.signs 32 0x504354725372437250727052734270427532543250327385328575838253504353827342827140213240214053204310321053877364716461425042532140216340324021404310)) = box16963_1_gram6_run0 := by decide +kernel

private def box16963_1_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_1_gram6_run0.bind (run row16963Orientation.signs 4 0x5043547253724372))).map Grid.toRows)
private def box16963_1_gram6_run32 : Option (Grid 12) := box16963_1_gram6_run32Rows.map Grid.ofRows
private theorem box16963_1_gram6_run32_eq : (box16963_1_gram6_run0.bind (run row16963Orientation.signs 4 0x5043547253724372)) = box16963_1_gram6_run32 := by decide +kernel

private theorem box16963_1_gram6_run : box16963_1_gram4_right.bind (run row16963Orientation.signs 36 0x504354725372437250727052734270427532543250327385328575838253504353827342827140213240214053204310321053877364716461425042532140216340324021404310) = box16963_1_gram6_run32 :=
  run_from_eq row16963Orientation.signs 32 4 0x504354725372437250727052734270427532543250327385328575838253504353827342827140213240214053204310321053877364716461425042532140216340324021404310 box16963_1_gram6_run0_eq (box16963_1_gram6_run32_eq)

def box16963_1_gram6 : Tree 12 := .close 36 0x504354725372437250727052734270427532543250327385328575838253504353827342827140213240214053204310321053877364716461425042532140216340324021404310
private theorem box16963_1_gram6_checked : box16963_1_gram6.checkToFrom row16963Orientation.signs (fun _ => false) box16963_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box16963_1_gram6_run (by decide +kernel)

def box16963_1_gram4 : Tree 12 := .split 15 0x402151877164706461422140914361726042402194602140402121404310 0 4 (88727989578819) box16963_1_gram5 box16963_1_gram6
private theorem box16963_1_gram4_checked : box16963_1_gram4.checkToFrom row16963Orientation.signs (fun _ => false) box16963_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box16963_1_gram4_run box16963_1_gram4_left_eq box16963_1_gram4_right_eq box16963_1_gram5_checked box16963_1_gram6_checked

def box16963_1_gram0 : Tree 12 := .split 6 0xa2b5b2a55142a04240213210 0 4 (68533328135619) box16963_1_gram1 box16963_1_gram4
private theorem box16963_1_gram0_checked : box16963_1_gram0.checkToFrom row16963Orientation.signs (fun _ => false) box16963_1_start = true :=
  Tree.checkToFrom_split_eq box16963_1_gram0_run box16963_1_gram0_left_eq box16963_1_gram0_right_eq box16963_1_gram1_checked box16963_1_gram4_checked

def box16963_1 : CoherenceTree 12 := .box box16963_1_gram0

theorem box16963_1_checked : box16963_1.withAngles row16963Pattern row16963Orientation.signs row16963Cuts
    (fun _ _ => false) (205265626766245, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row16963Pattern) (s := row16963Orientation.signs) (cuts := row16963Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206743370393976)) (t := box16963_1_gram0)
    box16963_1_start_eq box16963_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
