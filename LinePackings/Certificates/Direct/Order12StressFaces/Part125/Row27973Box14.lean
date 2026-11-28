module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27973Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27973Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27973 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27973_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27973Pattern row27973Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box27973_14_start : Option (Grid 12) := box27973_14_startRows.map Grid.ofRows
private theorem box27973_14_start_eq : (some (angleStart row27973Pattern row27973Cuts (209329421742506, 209698857649439))) = box27973_14_start := by decide +kernel

private def box27973_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_14_start.bind (run row27973Orientation.signs 2 0x32645263))).map Grid.toRows)
private def box27973_14_gram0_run0 : Option (Grid 12) := box27973_14_gram0_run0Rows.map Grid.ofRows
private theorem box27973_14_gram0_run0_eq : (box27973_14_start.bind (run row27973Orientation.signs 2 0x32645263)) = box27973_14_gram0_run0 := by decide +kernel

private theorem box27973_14_gram0_run : box27973_14_start.bind (run row27973Orientation.signs 2 0x32645263) = box27973_14_gram0_run0 :=
  box27973_14_gram0_run0_eq

private def box27973_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_14_gram0_run0 0 0 1 9 (115906242516301) false).map Grid.toRows)
private def box27973_14_gram0_left : Option (Grid 12) := box27973_14_gram0_leftRows.map Grid.ofRows
private theorem box27973_14_gram0_left_eq : splitChild? row27973Orientation.signs box27973_14_gram0_run0 0 0 1 9 (115906242516301) false = box27973_14_gram0_left := by decide +kernel

private def box27973_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_14_gram0_run0 0 0 1 9 (115906242516301) true).map Grid.toRows)
private def box27973_14_gram0_right : Option (Grid 12) := box27973_14_gram0_rightRows.map Grid.ofRows
private theorem box27973_14_gram0_right_eq : splitChild? row27973Orientation.signs box27973_14_gram0_run0 0 0 1 9 (115906242516301) true = box27973_14_gram0_right := by decide +kernel

private theorem box27973_14_gram1_run : box27973_14_gram0_left.bind (run row27973Orientation.signs 0 0x0) = box27973_14_gram0_left :=
  run_from_zero row27973Orientation.signs 0 box27973_14_gram0_left

private def box27973_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_14_gram0_left 0 0 5 9 (-99615656705529) false).map Grid.toRows)
private def box27973_14_gram1_left : Option (Grid 12) := box27973_14_gram1_leftRows.map Grid.ofRows
private theorem box27973_14_gram1_left_eq : splitChild? row27973Orientation.signs box27973_14_gram0_left 0 0 5 9 (-99615656705529) false = box27973_14_gram1_left := by decide +kernel

private def box27973_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_14_gram0_left 0 0 5 9 (-99615656705529) true).map Grid.toRows)
private def box27973_14_gram1_right : Option (Grid 12) := box27973_14_gram1_rightRows.map Grid.ofRows
private theorem box27973_14_gram1_right_eq : splitChild? row27973Orientation.signs box27973_14_gram0_left 0 0 5 9 (-99615656705529) true = box27973_14_gram1_right := by decide +kernel

private theorem box27973_14_gram2_run : box27973_14_gram1_left.bind (run row27973Orientation.signs 0 0x0) = box27973_14_gram1_left :=
  run_from_zero row27973Orientation.signs 0 box27973_14_gram1_left

private def box27973_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_14_gram1_left 0 0 1 9 (74830063046596) false).map Grid.toRows)
private def box27973_14_gram2_left : Option (Grid 12) := box27973_14_gram2_leftRows.map Grid.ofRows
private theorem box27973_14_gram2_left_eq : splitChild? row27973Orientation.signs box27973_14_gram1_left 0 0 1 9 (74830063046596) false = box27973_14_gram2_left := by decide +kernel

private def box27973_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_14_gram1_left 0 0 1 9 (74830063046596) true).map Grid.toRows)
private def box27973_14_gram2_right : Option (Grid 12) := box27973_14_gram2_rightRows.map Grid.ofRows
private theorem box27973_14_gram2_right_eq : splitChild? row27973Orientation.signs box27973_14_gram1_left 0 0 1 9 (74830063046596) true = box27973_14_gram2_right := by decide +kernel

private def box27973_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_14_gram2_left.bind (run row27973Orientation.signs 32 0x8251524182508240524081302130321085b995b850a8529698b5a084a5742154849395738053a072435273427042504275327091845142515341524140314321853021309210321085b95296215450839573805343525042739142515341432121309210321085b975965296a274715421549573975343527632739142515321213092103210759652967154215497537632753273914251532121309210321052962154425150219240213032105296215442519541924021303210a297529621544091983192402130529691839083439140919451983132909240819391839083409194519831803181939183908398b18091987198319731))).map Grid.toRows)
private def box27973_14_gram3_run0 : Option (Grid 12) := box27973_14_gram3_run0Rows.map Grid.ofRows
private theorem box27973_14_gram3_run0_eq : (box27973_14_gram2_left.bind (run row27973Orientation.signs 32 0x8251524182508240524081302130321085b995b850a8529698b5a084a5742154849395738053a072435273427042504275327091845142515341524140314321853021309210321085b95296215450839573805343525042739142515341432121309210321085b975965296a274715421549573975343527632739142515321213092103210759652967154215497537632753273914251532121309210321052962154425150219240213032105296215442519541924021303210a297529621544091983192402130529691839083439140919451983132909240819391839083409194519831803181939183908398b18091987198319731)) = box27973_14_gram3_run0 := by decide +kernel

private def box27973_14_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_14_gram3_run0.bind (run row27973Orientation.signs 32 0x8251524182508240524081302130321085b995b850a8529698b5a084a5742154849395738053a072435273427042504275327091845142515341524140314321853021309210321085b95296215450839573805343525042739142515341432121309210321085b975965296a27471542154957397534352763273914251532121309210321075965296715421549753763275327391425153212130921032105296215442515021924021303210529621544251954192402130))).map Grid.toRows)
private def box27973_14_gram3_run32 : Option (Grid 12) := box27973_14_gram3_run32Rows.map Grid.ofRows
private theorem box27973_14_gram3_run32_eq : (box27973_14_gram3_run0.bind (run row27973Orientation.signs 32 0x8251524182508240524081302130321085b995b850a8529698b5a084a5742154849395738053a072435273427042504275327091845142515341524140314321853021309210321085b95296215450839573805343525042739142515341432121309210321085b975965296a27471542154957397534352763273914251532121309210321075965296715421549753763275327391425153212130921032105296215442515021924021303210529621544251954192402130)) = box27973_14_gram3_run32 := by decide +kernel

private def box27973_14_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_14_gram3_run32.bind (run row27973Orientation.signs 32 0x8251524182508240524081302130321085b995b850a8529698b5a084a5742154849395738053a072435273427042504275327091845142515341524140314321853021309210321085b95296215450839573805343525042739142515341432121309210321085b975965296a274715421549573975343527632))).map Grid.toRows)
private def box27973_14_gram3_run64 : Option (Grid 12) := box27973_14_gram3_run64Rows.map Grid.ofRows
private theorem box27973_14_gram3_run64_eq : (box27973_14_gram3_run32.bind (run row27973Orientation.signs 32 0x8251524182508240524081302130321085b995b850a8529698b5a084a5742154849395738053a072435273427042504275327091845142515341524140314321853021309210321085b95296215450839573805343525042739142515341432121309210321085b975965296a274715421549573975343527632)) = box27973_14_gram3_run64 := by decide +kernel

private def box27973_14_gram3_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_14_gram3_run64.bind (run row27973Orientation.signs 29 0x8251524182508240524081302130321085b995b850a8529698b5a084a5742154849395738053a072435273427042504275327091845142515341))).map Grid.toRows)
private def box27973_14_gram3_run96 : Option (Grid 12) := box27973_14_gram3_run96Rows.map Grid.ofRows
private theorem box27973_14_gram3_run96_eq : (box27973_14_gram3_run64.bind (run row27973Orientation.signs 29 0x8251524182508240524081302130321085b995b850a8529698b5a084a5742154849395738053a072435273427042504275327091845142515341)) = box27973_14_gram3_run96 := by decide +kernel

private theorem box27973_14_gram3_run : box27973_14_gram2_left.bind (run row27973Orientation.signs 125 0x8251524182508240524081302130321085b995b850a8529698b5a084a5742154849395738053a072435273427042504275327091845142515341524140314321853021309210321085b95296215450839573805343525042739142515341432121309210321085b975965296a274715421549573975343527632739142515321213092103210759652967154215497537632753273914251532121309210321052962154425150219240213032105296215442519541924021303210a297529621544091983192402130529691839083439140919451983132909240819391839083409194519831803181939183908398b18091987198319731) = box27973_14_gram3_run96 :=
  run_from_eq row27973Orientation.signs 32 93 0x8251524182508240524081302130321085b995b850a8529698b5a084a5742154849395738053a072435273427042504275327091845142515341524140314321853021309210321085b95296215450839573805343525042739142515341432121309210321085b975965296a274715421549573975343527632739142515321213092103210759652967154215497537632753273914251532121309210321052962154425150219240213032105296215442519541924021303210a297529621544091983192402130529691839083439140919451983132909240819391839083409194519831803181939183908398b18091987198319731 box27973_14_gram3_run0_eq (run_from_eq row27973Orientation.signs 32 61 0x8251524182508240524081302130321085b995b850a8529698b5a084a5742154849395738053a072435273427042504275327091845142515341524140314321853021309210321085b95296215450839573805343525042739142515341432121309210321085b975965296a27471542154957397534352763273914251532121309210321075965296715421549753763275327391425153212130921032105296215442515021924021303210529621544251954192402130 box27973_14_gram3_run32_eq (run_from_eq row27973Orientation.signs 32 29 0x8251524182508240524081302130321085b995b850a8529698b5a084a5742154849395738053a072435273427042504275327091845142515341524140314321853021309210321085b95296215450839573805343525042739142515341432121309210321085b975965296a274715421549573975343527632 box27973_14_gram3_run64_eq (box27973_14_gram3_run96_eq)))

def box27973_14_gram3 : Tree 12 := .close 125 0x8251524182508240524081302130321085b995b850a8529698b5a084a5742154849395738053a072435273427042504275327091845142515341524140314321853021309210321085b95296215450839573805343525042739142515341432121309210321085b975965296a274715421549573975343527632739142515321213092103210759652967154215497537632753273914251532121309210321052962154425150219240213032105296215442519541924021303210a297529621544091983192402130529691839083439140919451983132909240819391839083409194519831803181939183908398b18091987198319731
private theorem box27973_14_gram3_checked : box27973_14_gram3.checkToFrom row27973Orientation.signs (fun _ => false) box27973_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box27973_14_gram3_run (by decide +kernel)

private def box27973_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_14_gram2_right.bind (run row27973Orientation.signs 1 0xb691))).map Grid.toRows)
private def box27973_14_gram4_run0 : Option (Grid 12) := box27973_14_gram4_run0Rows.map Grid.ofRows
private theorem box27973_14_gram4_run0_eq : (box27973_14_gram2_right.bind (run row27973Orientation.signs 1 0xb691)) = box27973_14_gram4_run0 := by decide +kernel

private theorem box27973_14_gram4_run : box27973_14_gram2_right.bind (run row27973Orientation.signs 1 0xb691) = box27973_14_gram4_run0 :=
  box27973_14_gram4_run0_eq

private def box27973_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_14_gram4_run0 0 0 1 9 (95368152781448) false).map Grid.toRows)
private def box27973_14_gram4_left : Option (Grid 12) := box27973_14_gram4_leftRows.map Grid.ofRows
private theorem box27973_14_gram4_left_eq : splitChild? row27973Orientation.signs box27973_14_gram4_run0 0 0 1 9 (95368152781448) false = box27973_14_gram4_left := by decide +kernel

private def box27973_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_14_gram4_run0 0 0 1 9 (95368152781448) true).map Grid.toRows)
private def box27973_14_gram4_right : Option (Grid 12) := box27973_14_gram4_rightRows.map Grid.ofRows
private theorem box27973_14_gram4_right_eq : splitChild? row27973Orientation.signs box27973_14_gram4_run0 0 0 1 9 (95368152781448) true = box27973_14_gram4_right := by decide +kernel

private def box27973_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_14_gram4_left.bind (run row27973Orientation.signs 15 0x321032542154425352434352534221305296924032404391409194519031))).map Grid.toRows)
private def box27973_14_gram5_run0 : Option (Grid 12) := box27973_14_gram5_run0Rows.map Grid.ofRows
private theorem box27973_14_gram5_run0_eq : (box27973_14_gram4_left.bind (run row27973Orientation.signs 15 0x321032542154425352434352534221305296924032404391409194519031)) = box27973_14_gram5_run0 := by decide +kernel

private theorem box27973_14_gram5_run : box27973_14_gram4_left.bind (run row27973Orientation.signs 15 0x321032542154425352434352534221305296924032404391409194519031) = box27973_14_gram5_run0 :=
  box27973_14_gram5_run0_eq

def box27973_14_gram5 : Tree 12 := .close 15 0x321032542154425352434352534221305296924032404391409194519031
private theorem box27973_14_gram5_checked : box27973_14_gram5.checkToFrom row27973Orientation.signs (fun _ => false) box27973_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box27973_14_gram5_run (by decide +kernel)

private def box27973_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_14_gram4_right.bind (run row27973Orientation.signs 18 0x65205296509660424051924060b9b6956495b095b0656094509450914091945195419031))).map Grid.toRows)
private def box27973_14_gram6_run0 : Option (Grid 12) := box27973_14_gram6_run0Rows.map Grid.ofRows
private theorem box27973_14_gram6_run0_eq : (box27973_14_gram4_right.bind (run row27973Orientation.signs 18 0x65205296509660424051924060b9b6956495b095b0656094509450914091945195419031)) = box27973_14_gram6_run0 := by decide +kernel

private theorem box27973_14_gram6_run : box27973_14_gram4_right.bind (run row27973Orientation.signs 18 0x65205296509660424051924060b9b6956495b095b0656094509450914091945195419031) = box27973_14_gram6_run0 :=
  box27973_14_gram6_run0_eq

def box27973_14_gram6 : Tree 12 := .close 18 0x65205296509660424051924060b9b6956495b095b0656094509450914091945195419031
private theorem box27973_14_gram6_checked : box27973_14_gram6.checkToFrom row27973Orientation.signs (fun _ => false) box27973_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box27973_14_gram6_run (by decide +kernel)

def box27973_14_gram4 : Tree 12 := .split 1 0xb691 1 9 (95368152781448) box27973_14_gram5 box27973_14_gram6
private theorem box27973_14_gram4_checked : box27973_14_gram4.checkToFrom row27973Orientation.signs (fun _ => false) box27973_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box27973_14_gram4_run box27973_14_gram4_left_eq box27973_14_gram4_right_eq box27973_14_gram5_checked box27973_14_gram6_checked

def box27973_14_gram2 : Tree 12 := .split 0 0x0 1 9 (74830063046596) box27973_14_gram3 box27973_14_gram4
private theorem box27973_14_gram2_checked : box27973_14_gram2.checkToFrom row27973Orientation.signs (fun _ => false) box27973_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box27973_14_gram2_run box27973_14_gram2_left_eq box27973_14_gram2_right_eq box27973_14_gram3_checked box27973_14_gram4_checked

private theorem box27973_14_gram7_run : box27973_14_gram1_right.bind (run row27973Orientation.signs 0 0x0) = box27973_14_gram1_right :=
  run_from_zero row27973Orientation.signs 0 box27973_14_gram1_right

private def box27973_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_14_gram1_right 0 0 1 9 (74830063046596) false).map Grid.toRows)
private def box27973_14_gram7_left : Option (Grid 12) := box27973_14_gram7_leftRows.map Grid.ofRows
private theorem box27973_14_gram7_left_eq : splitChild? row27973Orientation.signs box27973_14_gram1_right 0 0 1 9 (74830063046596) false = box27973_14_gram7_left := by decide +kernel

private def box27973_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_14_gram1_right 0 0 1 9 (74830063046596) true).map Grid.toRows)
private def box27973_14_gram7_right : Option (Grid 12) := box27973_14_gram7_rightRows.map Grid.ofRows
private theorem box27973_14_gram7_right_eq : splitChild? row27973Orientation.signs box27973_14_gram1_right 0 0 1 9 (74830063046596) true = box27973_14_gram7_right := by decide +kernel

private def box27973_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_14_gram7_left.bind (run row27973Orientation.signs 6 0x983180319183819398b18091))).map Grid.toRows)
private def box27973_14_gram8_run0 : Option (Grid 12) := box27973_14_gram8_run0Rows.map Grid.ofRows
private theorem box27973_14_gram8_run0_eq : (box27973_14_gram7_left.bind (run row27973Orientation.signs 6 0x983180319183819398b18091)) = box27973_14_gram8_run0 := by decide +kernel

private theorem box27973_14_gram8_run : box27973_14_gram7_left.bind (run row27973Orientation.signs 6 0x983180319183819398b18091) = box27973_14_gram8_run0 :=
  box27973_14_gram8_run0_eq

private def box27973_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_14_gram8_run0 0 0 5 9 (-64829101598043) false).map Grid.toRows)
private def box27973_14_gram8_left : Option (Grid 12) := box27973_14_gram8_leftRows.map Grid.ofRows
private theorem box27973_14_gram8_left_eq : splitChild? row27973Orientation.signs box27973_14_gram8_run0 0 0 5 9 (-64829101598043) false = box27973_14_gram8_left := by decide +kernel

private def box27973_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_14_gram8_run0 0 0 5 9 (-64829101598043) true).map Grid.toRows)
private def box27973_14_gram8_right : Option (Grid 12) := box27973_14_gram8_rightRows.map Grid.ofRows
private theorem box27973_14_gram8_right_eq : splitChild? row27973Orientation.signs box27973_14_gram8_run0 0 0 5 9 (-64829101598043) true = box27973_14_gram8_right := by decide +kernel

private theorem box27973_14_gram9_run : box27973_14_gram8_left.bind (run row27973Orientation.signs 0 0x0) = box27973_14_gram8_left :=
  run_from_zero row27973Orientation.signs 0 box27973_14_gram8_left

private def box27973_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_14_gram8_left 0 0 5 9 (-82222379151786) false).map Grid.toRows)
private def box27973_14_gram9_left : Option (Grid 12) := box27973_14_gram9_leftRows.map Grid.ofRows
private theorem box27973_14_gram9_left_eq : splitChild? row27973Orientation.signs box27973_14_gram8_left 0 0 5 9 (-82222379151786) false = box27973_14_gram9_left := by decide +kernel

private def box27973_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_14_gram8_left 0 0 5 9 (-82222379151786) true).map Grid.toRows)
private def box27973_14_gram9_right : Option (Grid 12) := box27973_14_gram9_rightRows.map Grid.ofRows
private theorem box27973_14_gram9_right_eq : splitChild? row27973Orientation.signs box27973_14_gram8_left 0 0 5 9 (-82222379151786) true = box27973_14_gram9_right := by decide +kernel

private def box27973_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_14_gram9_left.bind (run row27973Orientation.signs 18 0xb05150b9b198b0988193908398b1b0915091b08198318031b19581939183908398b1b195))).map Grid.toRows)
private def box27973_14_gram10_run0 : Option (Grid 12) := box27973_14_gram10_run0Rows.map Grid.ofRows
private theorem box27973_14_gram10_run0_eq : (box27973_14_gram9_left.bind (run row27973Orientation.signs 18 0xb05150b9b198b0988193908398b1b0915091b08198318031b19581939183908398b1b195)) = box27973_14_gram10_run0 := by decide +kernel

private theorem box27973_14_gram10_run : box27973_14_gram9_left.bind (run row27973Orientation.signs 18 0xb05150b9b198b0988193908398b1b0915091b08198318031b19581939183908398b1b195) = box27973_14_gram10_run0 :=
  box27973_14_gram10_run0_eq

def box27973_14_gram10 : Tree 12 := .close 18 0xb05150b9b198b0988193908398b1b0915091b08198318031b19581939183908398b1b195
private theorem box27973_14_gram10_checked : box27973_14_gram10.checkToFrom row27973Orientation.signs (fun _ => false) box27973_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box27973_14_gram10_run (by decide +kernel)

private def box27973_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_14_gram9_right.bind (run row27973Orientation.signs 16 0x98b19831b16581939183618398b186b9b19561958193918398b161b9b695b195))).map Grid.toRows)
private def box27973_14_gram11_run0 : Option (Grid 12) := box27973_14_gram11_run0Rows.map Grid.ofRows
private theorem box27973_14_gram11_run0_eq : (box27973_14_gram9_right.bind (run row27973Orientation.signs 16 0x98b19831b16581939183618398b186b9b19561958193918398b161b9b695b195)) = box27973_14_gram11_run0 := by decide +kernel

private theorem box27973_14_gram11_run : box27973_14_gram9_right.bind (run row27973Orientation.signs 16 0x98b19831b16581939183618398b186b9b19561958193918398b161b9b695b195) = box27973_14_gram11_run0 :=
  box27973_14_gram11_run0_eq

def box27973_14_gram11 : Tree 12 := .close 16 0x98b19831b16581939183618398b186b9b19561958193918398b161b9b695b195
private theorem box27973_14_gram11_checked : box27973_14_gram11.checkToFrom row27973Orientation.signs (fun _ => false) box27973_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box27973_14_gram11_run (by decide +kernel)

def box27973_14_gram9 : Tree 12 := .split 0 0x0 5 9 (-82222379151786) box27973_14_gram10 box27973_14_gram11
private theorem box27973_14_gram9_checked : box27973_14_gram9.checkToFrom row27973Orientation.signs (fun _ => false) box27973_14_gram8_left = true :=
  Tree.checkToFrom_split_eq box27973_14_gram9_run box27973_14_gram9_left_eq box27973_14_gram9_right_eq box27973_14_gram10_checked box27973_14_gram11_checked

private def box27973_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_14_gram8_right.bind (run row27973Orientation.signs 1 0xb695))).map Grid.toRows)
private def box27973_14_gram12_run0 : Option (Grid 12) := box27973_14_gram12_run0Rows.map Grid.ofRows
private theorem box27973_14_gram12_run0_eq : (box27973_14_gram8_right.bind (run row27973Orientation.signs 1 0xb695)) = box27973_14_gram12_run0 := by decide +kernel

private theorem box27973_14_gram12_run : box27973_14_gram8_right.bind (run row27973Orientation.signs 1 0xb695) = box27973_14_gram12_run0 :=
  box27973_14_gram12_run0_eq

def box27973_14_gram12 : Tree 12 := .close 1 0xb695
private theorem box27973_14_gram12_checked : box27973_14_gram12.checkToFrom row27973Orientation.signs (fun _ => false) box27973_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box27973_14_gram12_run (by decide +kernel)

def box27973_14_gram8 : Tree 12 := .split 6 0x983180319183819398b18091 5 9 (-64829101598043) box27973_14_gram9 box27973_14_gram12
private theorem box27973_14_gram8_checked : box27973_14_gram8.checkToFrom row27973Orientation.signs (fun _ => false) box27973_14_gram7_left = true :=
  Tree.checkToFrom_split_eq box27973_14_gram8_run box27973_14_gram8_left_eq box27973_14_gram8_right_eq box27973_14_gram9_checked box27973_14_gram12_checked

private theorem box27973_14_gram13_run : box27973_14_gram7_right.bind (run row27973Orientation.signs 0 0x0) = box27973_14_gram7_right :=
  run_from_zero row27973Orientation.signs 0 box27973_14_gram7_right

private def box27973_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_14_gram7_right 0 0 5 9 (-64746014329566) false).map Grid.toRows)
private def box27973_14_gram13_left : Option (Grid 12) := box27973_14_gram13_leftRows.map Grid.ofRows
private theorem box27973_14_gram13_left_eq : splitChild? row27973Orientation.signs box27973_14_gram7_right 0 0 5 9 (-64746014329566) false = box27973_14_gram13_left := by decide +kernel

private def box27973_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_14_gram7_right 0 0 5 9 (-64746014329566) true).map Grid.toRows)
private def box27973_14_gram13_right : Option (Grid 12) := box27973_14_gram13_rightRows.map Grid.ofRows
private theorem box27973_14_gram13_right_eq : splitChild? row27973Orientation.signs box27973_14_gram7_right 0 0 5 9 (-64746014329566) true = box27973_14_gram13_right := by decide +kernel

private theorem box27973_14_gram14_run : box27973_14_gram13_left.bind (run row27973Orientation.signs 0 0x0) = box27973_14_gram13_left :=
  run_from_zero row27973Orientation.signs 0 box27973_14_gram13_left

private def box27973_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_14_gram13_left 0 0 1 9 (95368152781448) false).map Grid.toRows)
private def box27973_14_gram14_left : Option (Grid 12) := box27973_14_gram14_leftRows.map Grid.ofRows
private theorem box27973_14_gram14_left_eq : splitChild? row27973Orientation.signs box27973_14_gram13_left 0 0 1 9 (95368152781448) false = box27973_14_gram14_left := by decide +kernel

private def box27973_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_14_gram13_left 0 0 1 9 (95368152781448) true).map Grid.toRows)
private def box27973_14_gram14_right : Option (Grid 12) := box27973_14_gram14_rightRows.map Grid.ofRows
private theorem box27973_14_gram14_right_eq : splitChild? row27973Orientation.signs box27973_14_gram13_left 0 0 1 9 (95368152781448) true = box27973_14_gram14_right := by decide +kernel

private def box27973_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_14_gram14_left.bind (run row27973Orientation.signs 6 0xa07470914091945197319031))).map Grid.toRows)
private def box27973_14_gram15_run0 : Option (Grid 12) := box27973_14_gram15_run0Rows.map Grid.ofRows
private theorem box27973_14_gram15_run0_eq : (box27973_14_gram14_left.bind (run row27973Orientation.signs 6 0xa07470914091945197319031)) = box27973_14_gram15_run0 := by decide +kernel

private theorem box27973_14_gram15_run : box27973_14_gram14_left.bind (run row27973Orientation.signs 6 0xa07470914091945197319031) = box27973_14_gram15_run0 :=
  box27973_14_gram15_run0_eq

private def box27973_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_14_gram15_run0 0 0 5 9 (-82180835517548) false).map Grid.toRows)
private def box27973_14_gram15_left : Option (Grid 12) := box27973_14_gram15_leftRows.map Grid.ofRows
private theorem box27973_14_gram15_left_eq : splitChild? row27973Orientation.signs box27973_14_gram15_run0 0 0 5 9 (-82180835517548) false = box27973_14_gram15_left := by decide +kernel

private def box27973_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_14_gram15_run0 0 0 5 9 (-82180835517548) true).map Grid.toRows)
private def box27973_14_gram15_right : Option (Grid 12) := box27973_14_gram15_rightRows.map Grid.ofRows
private theorem box27973_14_gram15_right_eq : splitChild? row27973Orientation.signs box27973_14_gram15_run0 0 0 5 9 (-82180835517548) true = box27973_14_gram15_right := by decide +kernel

private def box27973_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_14_gram15_left.bind (run row27973Orientation.signs 9 0x5296b065509150419240b695604240919451))).map Grid.toRows)
private def box27973_14_gram16_run0 : Option (Grid 12) := box27973_14_gram16_run0Rows.map Grid.ofRows
private theorem box27973_14_gram16_run0_eq : (box27973_14_gram15_left.bind (run row27973Orientation.signs 9 0x5296b065509150419240b695604240919451)) = box27973_14_gram16_run0 := by decide +kernel

private theorem box27973_14_gram16_run : box27973_14_gram15_left.bind (run row27973Orientation.signs 9 0x5296b065509150419240b695604240919451) = box27973_14_gram16_run0 :=
  box27973_14_gram16_run0_eq

private def box27973_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_14_gram16_run0 0 0 1 9 (85099107914022) false).map Grid.toRows)
private def box27973_14_gram16_left : Option (Grid 12) := box27973_14_gram16_leftRows.map Grid.ofRows
private theorem box27973_14_gram16_left_eq : splitChild? row27973Orientation.signs box27973_14_gram16_run0 0 0 1 9 (85099107914022) false = box27973_14_gram16_left := by decide +kernel

private def box27973_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_14_gram16_run0 0 0 1 9 (85099107914022) true).map Grid.toRows)
private def box27973_14_gram16_right : Option (Grid 12) := box27973_14_gram16_rightRows.map Grid.ofRows
private theorem box27973_14_gram16_right_eq : splitChild? row27973Orientation.signs box27973_14_gram16_run0 0 0 1 9 (85099107914022) true = box27973_14_gram16_right := by decide +kernel

private def box27973_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_14_gram16_left.bind (run row27973Orientation.signs 32 0x918798b597a47154753253419431732194a0435032505240853021305310321085b980b9a0952154a07250427091983121305296a295926571948193a25398b1924052403240b195b09597a443915091409194519031))).map Grid.toRows)
private def box27973_14_gram17_run0 : Option (Grid 12) := box27973_14_gram17_run0Rows.map Grid.ofRows
private theorem box27973_14_gram17_run0_eq : (box27973_14_gram16_left.bind (run row27973Orientation.signs 32 0x918798b597a47154753253419431732194a0435032505240853021305310321085b980b9a0952154a07250427091983121305296a295926571948193a25398b1924052403240b195b09597a443915091409194519031)) = box27973_14_gram17_run0 := by decide +kernel

private def box27973_14_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_14_gram17_run0.bind (run row27973Orientation.signs 11 0x918798b597a47154753253419431732194a043503250))).map Grid.toRows)
private def box27973_14_gram17_run32 : Option (Grid 12) := box27973_14_gram17_run32Rows.map Grid.ofRows
private theorem box27973_14_gram17_run32_eq : (box27973_14_gram17_run0.bind (run row27973Orientation.signs 11 0x918798b597a47154753253419431732194a043503250)) = box27973_14_gram17_run32 := by decide +kernel

private theorem box27973_14_gram17_run : box27973_14_gram16_left.bind (run row27973Orientation.signs 43 0x918798b597a47154753253419431732194a0435032505240853021305310321085b980b9a0952154a07250427091983121305296a295926571948193a25398b1924052403240b195b09597a443915091409194519031) = box27973_14_gram17_run32 :=
  run_from_eq row27973Orientation.signs 32 11 0x918798b597a47154753253419431732194a0435032505240853021305310321085b980b9a0952154a07250427091983121305296a295926571948193a25398b1924052403240b195b09597a443915091409194519031 box27973_14_gram17_run0_eq (box27973_14_gram17_run32_eq)

def box27973_14_gram17 : Tree 12 := .close 43 0x918798b597a47154753253419431732194a0435032505240853021305310321085b980b9a0952154a07250427091983121305296a295926571948193a25398b1924052403240b195b09597a443915091409194519031
private theorem box27973_14_gram17_checked : box27973_14_gram17.checkToFrom row27973Orientation.signs (fun _ => false) box27973_14_gram16_left = true :=
  Tree.checkToFrom_close_eq box27973_14_gram17_run (by decide +kernel)

private def box27973_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_14_gram16_right.bind (run row27973Orientation.signs 19 0x4310406543525042642052965096604292405240324060b9b0954391b0915091409194519031))).map Grid.toRows)
private def box27973_14_gram18_run0 : Option (Grid 12) := box27973_14_gram18_run0Rows.map Grid.ofRows
private theorem box27973_14_gram18_run0_eq : (box27973_14_gram16_right.bind (run row27973Orientation.signs 19 0x4310406543525042642052965096604292405240324060b9b0954391b0915091409194519031)) = box27973_14_gram18_run0 := by decide +kernel

private theorem box27973_14_gram18_run : box27973_14_gram16_right.bind (run row27973Orientation.signs 19 0x4310406543525042642052965096604292405240324060b9b0954391b0915091409194519031) = box27973_14_gram18_run0 :=
  box27973_14_gram18_run0_eq

def box27973_14_gram18 : Tree 12 := .close 19 0x4310406543525042642052965096604292405240324060b9b0954391b0915091409194519031
private theorem box27973_14_gram18_checked : box27973_14_gram18.checkToFrom row27973Orientation.signs (fun _ => false) box27973_14_gram16_right = true :=
  Tree.checkToFrom_close_eq box27973_14_gram18_run (by decide +kernel)

def box27973_14_gram16 : Tree 12 := .split 9 0x5296b065509150419240b695604240919451 1 9 (85099107914022) box27973_14_gram17 box27973_14_gram18
private theorem box27973_14_gram16_checked : box27973_14_gram16.checkToFrom row27973Orientation.signs (fun _ => false) box27973_14_gram15_left = true :=
  Tree.checkToFrom_split_eq box27973_14_gram16_run box27973_14_gram16_left_eq box27973_14_gram16_right_eq box27973_14_gram17_checked box27973_14_gram18_checked

private def box27973_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_14_gram15_right.bind (run row27973Orientation.signs 14 0xa25332505296924061b9b695a395b195a09597a45391509140919451))).map Grid.toRows)
private def box27973_14_gram19_run0 : Option (Grid 12) := box27973_14_gram19_run0Rows.map Grid.ofRows
private theorem box27973_14_gram19_run0_eq : (box27973_14_gram15_right.bind (run row27973Orientation.signs 14 0xa25332505296924061b9b695a395b195a09597a45391509140919451)) = box27973_14_gram19_run0 := by decide +kernel

private theorem box27973_14_gram19_run : box27973_14_gram15_right.bind (run row27973Orientation.signs 14 0xa25332505296924061b9b695a395b195a09597a45391509140919451) = box27973_14_gram19_run0 :=
  box27973_14_gram19_run0_eq

private def box27973_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_14_gram19_run0 0 0 1 9 (85099107914022) false).map Grid.toRows)
private def box27973_14_gram19_left : Option (Grid 12) := box27973_14_gram19_leftRows.map Grid.ofRows
private theorem box27973_14_gram19_left_eq : splitChild? row27973Orientation.signs box27973_14_gram19_run0 0 0 1 9 (85099107914022) false = box27973_14_gram19_left := by decide +kernel

private def box27973_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_14_gram19_run0 0 0 1 9 (85099107914022) true).map Grid.toRows)
private def box27973_14_gram19_right : Option (Grid 12) := box27973_14_gram19_rightRows.map Grid.ofRows
private theorem box27973_14_gram19_right_eq : splitChild? row27973Orientation.signs box27973_14_gram19_run0 0 0 1 9 (85099107914022) true = box27973_14_gram19_right := by decide +kernel

private def box27973_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_14_gram19_left.bind (run row27973Orientation.signs 18 0x918797a4719498b194a0b165a0727091a240619597a47194a094a0727091409194519031))).map Grid.toRows)
private def box27973_14_gram20_run0 : Option (Grid 12) := box27973_14_gram20_run0Rows.map Grid.ofRows
private theorem box27973_14_gram20_run0_eq : (box27973_14_gram19_left.bind (run row27973Orientation.signs 18 0x918797a4719498b194a0b165a0727091a240619597a47194a094a0727091409194519031)) = box27973_14_gram20_run0 := by decide +kernel

private theorem box27973_14_gram20_run : box27973_14_gram19_left.bind (run row27973Orientation.signs 18 0x918797a4719498b194a0b165a0727091a240619597a47194a094a0727091409194519031) = box27973_14_gram20_run0 :=
  box27973_14_gram20_run0_eq

def box27973_14_gram20 : Tree 12 := .close 18 0x918797a4719498b194a0b165a0727091a240619597a47194a094a0727091409194519031
private theorem box27973_14_gram20_checked : box27973_14_gram20.checkToFrom row27973Orientation.signs (fun _ => false) box27973_14_gram19_left = true :=
  Tree.checkToFrom_close_eq box27973_14_gram20_run (by decide +kernel)

private def box27973_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_14_gram19_right.bind (run row27973Orientation.signs 18 0x9410406560424091645194a0642060b96195b065a0726042b09170915091409194519031))).map Grid.toRows)
private def box27973_14_gram21_run0 : Option (Grid 12) := box27973_14_gram21_run0Rows.map Grid.ofRows
private theorem box27973_14_gram21_run0_eq : (box27973_14_gram19_right.bind (run row27973Orientation.signs 18 0x9410406560424091645194a0642060b96195b065a0726042b09170915091409194519031)) = box27973_14_gram21_run0 := by decide +kernel

private theorem box27973_14_gram21_run : box27973_14_gram19_right.bind (run row27973Orientation.signs 18 0x9410406560424091645194a0642060b96195b065a0726042b09170915091409194519031) = box27973_14_gram21_run0 :=
  box27973_14_gram21_run0_eq

def box27973_14_gram21 : Tree 12 := .close 18 0x9410406560424091645194a0642060b96195b065a0726042b09170915091409194519031
private theorem box27973_14_gram21_checked : box27973_14_gram21.checkToFrom row27973Orientation.signs (fun _ => false) box27973_14_gram19_right = true :=
  Tree.checkToFrom_close_eq box27973_14_gram21_run (by decide +kernel)

def box27973_14_gram19 : Tree 12 := .split 14 0xa25332505296924061b9b695a395b195a09597a45391509140919451 1 9 (85099107914022) box27973_14_gram20 box27973_14_gram21
private theorem box27973_14_gram19_checked : box27973_14_gram19.checkToFrom row27973Orientation.signs (fun _ => false) box27973_14_gram15_right = true :=
  Tree.checkToFrom_split_eq box27973_14_gram19_run box27973_14_gram19_left_eq box27973_14_gram19_right_eq box27973_14_gram20_checked box27973_14_gram21_checked

def box27973_14_gram15 : Tree 12 := .split 6 0xa07470914091945197319031 5 9 (-82180835517548) box27973_14_gram16 box27973_14_gram19
private theorem box27973_14_gram15_checked : box27973_14_gram15.checkToFrom row27973Orientation.signs (fun _ => false) box27973_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box27973_14_gram15_run box27973_14_gram15_left_eq box27973_14_gram15_right_eq box27973_14_gram16_checked box27973_14_gram19_checked

private def box27973_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_14_gram14_right.bind (run row27973Orientation.signs 4 0x5041409194519031))).map Grid.toRows)
private def box27973_14_gram22_run0 : Option (Grid 12) := box27973_14_gram22_run0Rows.map Grid.ofRows
private theorem box27973_14_gram22_run0_eq : (box27973_14_gram14_right.bind (run row27973Orientation.signs 4 0x5041409194519031)) = box27973_14_gram22_run0 := by decide +kernel

private theorem box27973_14_gram22_run : box27973_14_gram14_right.bind (run row27973Orientation.signs 4 0x5041409194519031) = box27973_14_gram22_run0 :=
  box27973_14_gram22_run0_eq

private def box27973_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_14_gram22_run0 0 0 5 9 (-82180835517548) false).map Grid.toRows)
private def box27973_14_gram22_left : Option (Grid 12) := box27973_14_gram22_leftRows.map Grid.ofRows
private theorem box27973_14_gram22_left_eq : splitChild? row27973Orientation.signs box27973_14_gram22_run0 0 0 5 9 (-82180835517548) false = box27973_14_gram22_left := by decide +kernel

private def box27973_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_14_gram22_run0 0 0 5 9 (-82180835517548) true).map Grid.toRows)
private def box27973_14_gram22_right : Option (Grid 12) := box27973_14_gram22_rightRows.map Grid.ofRows
private theorem box27973_14_gram22_right_eq : splitChild? row27973Orientation.signs box27973_14_gram22_run0 0 0 5 9 (-82180835517548) true = box27973_14_gram22_right := by decide +kernel

private def box27973_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_14_gram22_left.bind (run row27973Orientation.signs 6 0x529692403240439140919451))).map Grid.toRows)
private def box27973_14_gram23_run0 : Option (Grid 12) := box27973_14_gram23_run0Rows.map Grid.ofRows
private theorem box27973_14_gram23_run0_eq : (box27973_14_gram22_left.bind (run row27973Orientation.signs 6 0x529692403240439140919451)) = box27973_14_gram23_run0 := by decide +kernel

private theorem box27973_14_gram23_run : box27973_14_gram22_left.bind (run row27973Orientation.signs 6 0x529692403240439140919451) = box27973_14_gram23_run0 :=
  box27973_14_gram23_run0_eq

private def box27973_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_14_gram23_run0 0 0 1 9 (105637197648874) false).map Grid.toRows)
private def box27973_14_gram23_left : Option (Grid 12) := box27973_14_gram23_leftRows.map Grid.ofRows
private theorem box27973_14_gram23_left_eq : splitChild? row27973Orientation.signs box27973_14_gram23_run0 0 0 1 9 (105637197648874) false = box27973_14_gram23_left := by decide +kernel

private def box27973_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_14_gram23_run0 0 0 1 9 (105637197648874) true).map Grid.toRows)
private def box27973_14_gram23_right : Option (Grid 12) := box27973_14_gram23_rightRows.map Grid.ofRows
private theorem box27973_14_gram23_right_eq : splitChild? row27973Orientation.signs box27973_14_gram23_run0 0 0 1 9 (105637197648874) true = box27973_14_gram23_right := by decide +kernel

private def box27973_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_14_gram23_left.bind (run row27973Orientation.signs 15 0x514242512190213052969265524343529240324052434391409194519031))).map Grid.toRows)
private def box27973_14_gram24_run0 : Option (Grid 12) := box27973_14_gram24_run0Rows.map Grid.ofRows
private theorem box27973_14_gram24_run0_eq : (box27973_14_gram23_left.bind (run row27973Orientation.signs 15 0x514242512190213052969265524343529240324052434391409194519031)) = box27973_14_gram24_run0 := by decide +kernel

private theorem box27973_14_gram24_run : box27973_14_gram23_left.bind (run row27973Orientation.signs 15 0x514242512190213052969265524343529240324052434391409194519031) = box27973_14_gram24_run0 :=
  box27973_14_gram24_run0_eq

def box27973_14_gram24 : Tree 12 := .close 15 0x514242512190213052969265524343529240324052434391409194519031
private theorem box27973_14_gram24_checked : box27973_14_gram24.checkToFrom row27973Orientation.signs (fun _ => false) box27973_14_gram23_left = true :=
  Tree.checkToFrom_close_eq box27973_14_gram24_run (by decide +kernel)

private def box27973_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_14_gram23_right.bind (run row27973Orientation.signs 18 0x425121905296926521545243435253429240324021954253524353424391409194519031))).map Grid.toRows)
private def box27973_14_gram25_run0 : Option (Grid 12) := box27973_14_gram25_run0Rows.map Grid.ofRows
private theorem box27973_14_gram25_run0_eq : (box27973_14_gram23_right.bind (run row27973Orientation.signs 18 0x425121905296926521545243435253429240324021954253524353424391409194519031)) = box27973_14_gram25_run0 := by decide +kernel

private theorem box27973_14_gram25_run : box27973_14_gram23_right.bind (run row27973Orientation.signs 18 0x425121905296926521545243435253429240324021954253524353424391409194519031) = box27973_14_gram25_run0 :=
  box27973_14_gram25_run0_eq

def box27973_14_gram25 : Tree 12 := .close 18 0x425121905296926521545243435253429240324021954253524353424391409194519031
private theorem box27973_14_gram25_checked : box27973_14_gram25.checkToFrom row27973Orientation.signs (fun _ => false) box27973_14_gram23_right = true :=
  Tree.checkToFrom_close_eq box27973_14_gram25_run (by decide +kernel)

def box27973_14_gram23 : Tree 12 := .split 6 0x529692403240439140919451 1 9 (105637197648874) box27973_14_gram24 box27973_14_gram25
private theorem box27973_14_gram23_checked : box27973_14_gram23.checkToFrom row27973Orientation.signs (fun _ => false) box27973_14_gram22_left = true :=
  Tree.checkToFrom_split_eq box27973_14_gram23_run box27973_14_gram23_left_eq box27973_14_gram23_right_eq box27973_14_gram24_checked box27973_14_gram25_checked

private def box27973_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_14_gram22_right.bind (run row27973Orientation.signs 1 0xb695))).map Grid.toRows)
private def box27973_14_gram26_run0 : Option (Grid 12) := box27973_14_gram26_run0Rows.map Grid.ofRows
private theorem box27973_14_gram26_run0_eq : (box27973_14_gram22_right.bind (run row27973Orientation.signs 1 0xb695)) = box27973_14_gram26_run0 := by decide +kernel

private theorem box27973_14_gram26_run : box27973_14_gram22_right.bind (run row27973Orientation.signs 1 0xb695) = box27973_14_gram26_run0 :=
  box27973_14_gram26_run0_eq

private def box27973_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_14_gram26_run0 0 0 1 9 (105637197648874) false).map Grid.toRows)
private def box27973_14_gram26_left : Option (Grid 12) := box27973_14_gram26_leftRows.map Grid.ofRows
private theorem box27973_14_gram26_left_eq : splitChild? row27973Orientation.signs box27973_14_gram26_run0 0 0 1 9 (105637197648874) false = box27973_14_gram26_left := by decide +kernel

private def box27973_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_14_gram26_run0 0 0 1 9 (105637197648874) true).map Grid.toRows)
private def box27973_14_gram26_right : Option (Grid 12) := box27973_14_gram26_rightRows.map Grid.ofRows
private theorem box27973_14_gram26_right_eq : splitChild? row27973Orientation.signs box27973_14_gram26_run0 0 0 1 9 (105637197648874) true = box27973_14_gram26_right := by decide +kernel

private def box27973_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_14_gram26_left.bind (run row27973Orientation.signs 19 0x406560546453642063b960b9b096b3956095b365b065604253914391b0915091409194519031))).map Grid.toRows)
private def box27973_14_gram27_run0 : Option (Grid 12) := box27973_14_gram27_run0Rows.map Grid.ofRows
private theorem box27973_14_gram27_run0_eq : (box27973_14_gram26_left.bind (run row27973Orientation.signs 19 0x406560546453642063b960b9b096b3956095b365b065604253914391b0915091409194519031)) = box27973_14_gram27_run0 := by decide +kernel

private theorem box27973_14_gram27_run : box27973_14_gram26_left.bind (run row27973Orientation.signs 19 0x406560546453642063b960b9b096b3956095b365b065604253914391b0915091409194519031) = box27973_14_gram27_run0 :=
  box27973_14_gram27_run0_eq

def box27973_14_gram27 : Tree 12 := .close 19 0x406560546453642063b960b9b096b3956095b365b065604253914391b0915091409194519031
private theorem box27973_14_gram27_checked : box27973_14_gram27.checkToFrom row27973Orientation.signs (fun _ => false) box27973_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box27973_14_gram27_run (by decide +kernel)

private def box27973_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_14_gram26_right.bind (run row27973Orientation.signs 5 0xb46161956042b0919031))).map Grid.toRows)
private def box27973_14_gram28_run0 : Option (Grid 12) := box27973_14_gram28_run0Rows.map Grid.ofRows
private theorem box27973_14_gram28_run0_eq : (box27973_14_gram26_right.bind (run row27973Orientation.signs 5 0xb46161956042b0919031)) = box27973_14_gram28_run0 := by decide +kernel

private theorem box27973_14_gram28_run : box27973_14_gram26_right.bind (run row27973Orientation.signs 5 0xb46161956042b0919031) = box27973_14_gram28_run0 :=
  box27973_14_gram28_run0_eq

private def box27973_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_14_gram28_run0 0 0 5 9 (-73463424923557) false).map Grid.toRows)
private def box27973_14_gram28_left : Option (Grid 12) := box27973_14_gram28_leftRows.map Grid.ofRows
private theorem box27973_14_gram28_left_eq : splitChild? row27973Orientation.signs box27973_14_gram28_run0 0 0 5 9 (-73463424923557) false = box27973_14_gram28_left := by decide +kernel

private def box27973_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_14_gram28_run0 0 0 5 9 (-73463424923557) true).map Grid.toRows)
private def box27973_14_gram28_right : Option (Grid 12) := box27973_14_gram28_rightRows.map Grid.ofRows
private theorem box27973_14_gram28_right_eq : splitChild? row27973Orientation.signs box27973_14_gram28_run0 0 0 5 9 (-73463424923557) true = box27973_14_gram28_right := by decide +kernel

private def box27973_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_14_gram28_left.bind (run row27973Orientation.signs 21 0x409694b564b5b46540626042b4614051642060b9b09650966042405160b964b5b695b495b06550919451))).map Grid.toRows)
private def box27973_14_gram29_run0 : Option (Grid 12) := box27973_14_gram29_run0Rows.map Grid.ofRows
private theorem box27973_14_gram29_run0_eq : (box27973_14_gram28_left.bind (run row27973Orientation.signs 21 0x409694b564b5b46540626042b4614051642060b9b09650966042405160b964b5b695b495b06550919451)) = box27973_14_gram29_run0 := by decide +kernel

private theorem box27973_14_gram29_run : box27973_14_gram28_left.bind (run row27973Orientation.signs 21 0x409694b564b5b46540626042b4614051642060b9b09650966042405160b964b5b695b495b06550919451) = box27973_14_gram29_run0 :=
  box27973_14_gram29_run0_eq

def box27973_14_gram29 : Tree 12 := .close 21 0x409694b564b5b46540626042b4614051642060b9b09650966042405160b964b5b695b495b06550919451
private theorem box27973_14_gram29_checked : box27973_14_gram29.checkToFrom row27973Orientation.signs (fun _ => false) box27973_14_gram28_left = true :=
  Tree.checkToFrom_close_eq box27973_14_gram29_run (by decide +kernel)

private def box27973_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_14_gram28_right.bind (run row27973Orientation.signs 2 0xb596b695))).map Grid.toRows)
private def box27973_14_gram30_run0 : Option (Grid 12) := box27973_14_gram30_run0Rows.map Grid.ofRows
private theorem box27973_14_gram30_run0_eq : (box27973_14_gram28_right.bind (run row27973Orientation.signs 2 0xb596b695)) = box27973_14_gram30_run0 := by decide +kernel

private theorem box27973_14_gram30_run : box27973_14_gram28_right.bind (run row27973Orientation.signs 2 0xb596b695) = box27973_14_gram30_run0 :=
  box27973_14_gram30_run0_eq

def box27973_14_gram30 : Tree 12 := .close 2 0xb596b695
private theorem box27973_14_gram30_checked : box27973_14_gram30.checkToFrom row27973Orientation.signs (fun _ => false) box27973_14_gram28_right = true :=
  Tree.checkToFrom_close_eq box27973_14_gram30_run (by decide +kernel)

def box27973_14_gram28 : Tree 12 := .split 5 0xb46161956042b0919031 5 9 (-73463424923557) box27973_14_gram29 box27973_14_gram30
private theorem box27973_14_gram28_checked : box27973_14_gram28.checkToFrom row27973Orientation.signs (fun _ => false) box27973_14_gram26_right = true :=
  Tree.checkToFrom_split_eq box27973_14_gram28_run box27973_14_gram28_left_eq box27973_14_gram28_right_eq box27973_14_gram29_checked box27973_14_gram30_checked

def box27973_14_gram26 : Tree 12 := .split 1 0xb695 1 9 (105637197648874) box27973_14_gram27 box27973_14_gram28
private theorem box27973_14_gram26_checked : box27973_14_gram26.checkToFrom row27973Orientation.signs (fun _ => false) box27973_14_gram22_right = true :=
  Tree.checkToFrom_split_eq box27973_14_gram26_run box27973_14_gram26_left_eq box27973_14_gram26_right_eq box27973_14_gram27_checked box27973_14_gram28_checked

def box27973_14_gram22 : Tree 12 := .split 4 0x5041409194519031 5 9 (-82180835517548) box27973_14_gram23 box27973_14_gram26
private theorem box27973_14_gram22_checked : box27973_14_gram22.checkToFrom row27973Orientation.signs (fun _ => false) box27973_14_gram14_right = true :=
  Tree.checkToFrom_split_eq box27973_14_gram22_run box27973_14_gram22_left_eq box27973_14_gram22_right_eq box27973_14_gram23_checked box27973_14_gram26_checked

def box27973_14_gram14 : Tree 12 := .split 0 0x0 1 9 (95368152781448) box27973_14_gram15 box27973_14_gram22
private theorem box27973_14_gram14_checked : box27973_14_gram14.checkToFrom row27973Orientation.signs (fun _ => false) box27973_14_gram13_left = true :=
  Tree.checkToFrom_split_eq box27973_14_gram14_run box27973_14_gram14_left_eq box27973_14_gram14_right_eq box27973_14_gram15_checked box27973_14_gram22_checked

private def box27973_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_14_gram13_right.bind (run row27973Orientation.signs 1 0xb695))).map Grid.toRows)
private def box27973_14_gram31_run0 : Option (Grid 12) := box27973_14_gram31_run0Rows.map Grid.ofRows
private theorem box27973_14_gram31_run0_eq : (box27973_14_gram13_right.bind (run row27973Orientation.signs 1 0xb695)) = box27973_14_gram31_run0 := by decide +kernel

private theorem box27973_14_gram31_run : box27973_14_gram13_right.bind (run row27973Orientation.signs 1 0xb695) = box27973_14_gram31_run0 :=
  box27973_14_gram31_run0_eq

def box27973_14_gram31 : Tree 12 := .close 1 0xb695
private theorem box27973_14_gram31_checked : box27973_14_gram31.checkToFrom row27973Orientation.signs (fun _ => false) box27973_14_gram13_right = true :=
  Tree.checkToFrom_close_eq box27973_14_gram31_run (by decide +kernel)

def box27973_14_gram13 : Tree 12 := .split 0 0x0 5 9 (-64746014329566) box27973_14_gram14 box27973_14_gram31
private theorem box27973_14_gram13_checked : box27973_14_gram13.checkToFrom row27973Orientation.signs (fun _ => false) box27973_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box27973_14_gram13_run box27973_14_gram13_left_eq box27973_14_gram13_right_eq box27973_14_gram14_checked box27973_14_gram31_checked

def box27973_14_gram7 : Tree 12 := .split 0 0x0 1 9 (74830063046596) box27973_14_gram8 box27973_14_gram13
private theorem box27973_14_gram7_checked : box27973_14_gram7.checkToFrom row27973Orientation.signs (fun _ => false) box27973_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box27973_14_gram7_run box27973_14_gram7_left_eq box27973_14_gram7_right_eq box27973_14_gram8_checked box27973_14_gram13_checked

def box27973_14_gram1 : Tree 12 := .split 0 0x0 5 9 (-99615656705529) box27973_14_gram2 box27973_14_gram7
private theorem box27973_14_gram1_checked : box27973_14_gram1.checkToFrom row27973Orientation.signs (fun _ => false) box27973_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box27973_14_gram1_run box27973_14_gram1_left_eq box27973_14_gram1_right_eq box27973_14_gram2_checked box27973_14_gram7_checked

private theorem box27973_14_gram32_run : box27973_14_gram0_right.bind (run row27973Orientation.signs 0 0x0) = box27973_14_gram0_right :=
  run_from_zero row27973Orientation.signs 0 box27973_14_gram0_right

private def box27973_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_14_gram0_right 0 0 1 9 (156982421986005) false).map Grid.toRows)
private def box27973_14_gram32_left : Option (Grid 12) := box27973_14_gram32_leftRows.map Grid.ofRows
private theorem box27973_14_gram32_left_eq : splitChild? row27973Orientation.signs box27973_14_gram0_right 0 0 1 9 (156982421986005) false = box27973_14_gram32_left := by decide +kernel

private def box27973_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_14_gram0_right 0 0 1 9 (156982421986005) true).map Grid.toRows)
private def box27973_14_gram32_right : Option (Grid 12) := box27973_14_gram32_rightRows.map Grid.ofRows
private theorem box27973_14_gram32_right_eq : splitChild? row27973Orientation.signs box27973_14_gram0_right 0 0 1 9 (156982421986005) true = box27973_14_gram32_right := by decide +kernel

private theorem box27973_14_gram33_run : box27973_14_gram32_left.bind (run row27973Orientation.signs 0 0x0) = box27973_14_gram32_left :=
  run_from_zero row27973Orientation.signs 0 box27973_14_gram32_left

private def box27973_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_14_gram32_left 0 0 5 9 (-68685452033066) false).map Grid.toRows)
private def box27973_14_gram33_left : Option (Grid 12) := box27973_14_gram33_leftRows.map Grid.ofRows
private theorem box27973_14_gram33_left_eq : splitChild? row27973Orientation.signs box27973_14_gram32_left 0 0 5 9 (-68685452033066) false = box27973_14_gram33_left := by decide +kernel

private def box27973_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_14_gram32_left 0 0 5 9 (-68685452033066) true).map Grid.toRows)
private def box27973_14_gram33_right : Option (Grid 12) := box27973_14_gram33_rightRows.map Grid.ofRows
private theorem box27973_14_gram33_right_eq : splitChild? row27973Orientation.signs box27973_14_gram32_left 0 0 5 9 (-68685452033066) true = box27973_14_gram33_right := by decide +kernel

private theorem box27973_14_gram34_run : box27973_14_gram33_left.bind (run row27973Orientation.signs 0 0x0) = box27973_14_gram33_left :=
  run_from_zero row27973Orientation.signs 0 box27973_14_gram33_left

private def box27973_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_14_gram33_left 0 0 1 9 (136444332251153) false).map Grid.toRows)
private def box27973_14_gram34_left : Option (Grid 12) := box27973_14_gram34_leftRows.map Grid.ofRows
private theorem box27973_14_gram34_left_eq : splitChild? row27973Orientation.signs box27973_14_gram33_left 0 0 1 9 (136444332251153) false = box27973_14_gram34_left := by decide +kernel

private def box27973_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_14_gram33_left 0 0 1 9 (136444332251153) true).map Grid.toRows)
private def box27973_14_gram34_right : Option (Grid 12) := box27973_14_gram34_rightRows.map Grid.ofRows
private theorem box27973_14_gram34_right_eq : splitChild? row27973Orientation.signs box27973_14_gram33_left 0 0 1 9 (136444332251153) true = box27973_14_gram34_right := by decide +kernel

private theorem box27973_14_gram35_run : box27973_14_gram34_left.bind (run row27973Orientation.signs 0 0x0) = box27973_14_gram34_left :=
  run_from_zero row27973Orientation.signs 0 box27973_14_gram34_left

private def box27973_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_14_gram34_left 0 0 5 9 (-84790165678967) false).map Grid.toRows)
private def box27973_14_gram35_left : Option (Grid 12) := box27973_14_gram35_leftRows.map Grid.ofRows
private theorem box27973_14_gram35_left_eq : splitChild? row27973Orientation.signs box27973_14_gram34_left 0 0 5 9 (-84790165678967) false = box27973_14_gram35_left := by decide +kernel

private def box27973_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_14_gram34_left 0 0 5 9 (-84790165678967) true).map Grid.toRows)
private def box27973_14_gram35_right : Option (Grid 12) := box27973_14_gram35_rightRows.map Grid.ofRows
private theorem box27973_14_gram35_right_eq : splitChild? row27973Orientation.signs box27973_14_gram34_left 0 0 5 9 (-84790165678967) true = box27973_14_gram35_right := by decide +kernel

private def box27973_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_14_gram35_left.bind (run row27973Orientation.signs 1 0x4195))).map Grid.toRows)
private def box27973_14_gram36_run0 : Option (Grid 12) := box27973_14_gram36_run0Rows.map Grid.ofRows
private theorem box27973_14_gram36_run0_eq : (box27973_14_gram35_left.bind (run row27973Orientation.signs 1 0x4195)) = box27973_14_gram36_run0 := by decide +kernel

private theorem box27973_14_gram36_run : box27973_14_gram35_left.bind (run row27973Orientation.signs 1 0x4195) = box27973_14_gram36_run0 :=
  box27973_14_gram36_run0_eq

def box27973_14_gram36 : Tree 12 := .close 1 0x4195
private theorem box27973_14_gram36_checked : box27973_14_gram36.checkToFrom row27973Orientation.signs (fun _ => false) box27973_14_gram35_left = true :=
  Tree.checkToFrom_close_eq box27973_14_gram36_run (by decide +kernel)

private def box27973_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_14_gram35_right.bind (run row27973Orientation.signs 3 0xb461b6956195))).map Grid.toRows)
private def box27973_14_gram37_run0 : Option (Grid 12) := box27973_14_gram37_run0Rows.map Grid.ofRows
private theorem box27973_14_gram37_run0_eq : (box27973_14_gram35_right.bind (run row27973Orientation.signs 3 0xb461b6956195)) = box27973_14_gram37_run0 := by decide +kernel

private theorem box27973_14_gram37_run : box27973_14_gram35_right.bind (run row27973Orientation.signs 3 0xb461b6956195) = box27973_14_gram37_run0 :=
  box27973_14_gram37_run0_eq

private def box27973_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_14_gram37_run0 0 0 1 9 (126175287383727) false).map Grid.toRows)
private def box27973_14_gram37_left : Option (Grid 12) := box27973_14_gram37_leftRows.map Grid.ofRows
private theorem box27973_14_gram37_left_eq : splitChild? row27973Orientation.signs box27973_14_gram37_run0 0 0 1 9 (126175287383727) false = box27973_14_gram37_left := by decide +kernel

private def box27973_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_14_gram37_run0 0 0 1 9 (126175287383727) true).map Grid.toRows)
private def box27973_14_gram37_right : Option (Grid 12) := box27973_14_gram37_rightRows.map Grid.ofRows
private theorem box27973_14_gram37_right_eq : splitChild? row27973Orientation.signs box27973_14_gram37_run0 0 0 1 9 (126175287383727) true = box27973_14_gram37_right := by decide +kernel

private def box27973_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_14_gram37_left.bind (run row27973Orientation.signs 13 0x5296524392403240b065604360424391b0915091409194519031))).map Grid.toRows)
private def box27973_14_gram38_run0 : Option (Grid 12) := box27973_14_gram38_run0Rows.map Grid.ofRows
private theorem box27973_14_gram38_run0_eq : (box27973_14_gram37_left.bind (run row27973Orientation.signs 13 0x5296524392403240b065604360424391b0915091409194519031)) = box27973_14_gram38_run0 := by decide +kernel

private theorem box27973_14_gram38_run : box27973_14_gram37_left.bind (run row27973Orientation.signs 13 0x5296524392403240b065604360424391b0915091409194519031) = box27973_14_gram38_run0 :=
  box27973_14_gram38_run0_eq

private def box27973_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_14_gram38_run0 0 0 5 9 (-76737808856017) false).map Grid.toRows)
private def box27973_14_gram38_left : Option (Grid 12) := box27973_14_gram38_leftRows.map Grid.ofRows
private theorem box27973_14_gram38_left_eq : splitChild? row27973Orientation.signs box27973_14_gram38_run0 0 0 5 9 (-76737808856017) false = box27973_14_gram38_left := by decide +kernel

private def box27973_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_14_gram38_run0 0 0 5 9 (-76737808856017) true).map Grid.toRows)
private def box27973_14_gram38_right : Option (Grid 12) := box27973_14_gram38_rightRows.map Grid.ofRows
private theorem box27973_14_gram38_right_eq : splitChild? row27973Orientation.signs box27973_14_gram38_run0 0 0 5 9 (-76737808856017) true = box27973_14_gram38_right := by decide +kernel

private def box27973_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_14_gram38_left.bind (run row27973Orientation.signs 16 0x50424251405121505296509650626042924060b9529664b5b495b09550919451))).map Grid.toRows)
private def box27973_14_gram39_run0 : Option (Grid 12) := box27973_14_gram39_run0Rows.map Grid.ofRows
private theorem box27973_14_gram39_run0_eq : (box27973_14_gram38_left.bind (run row27973Orientation.signs 16 0x50424251405121505296509650626042924060b9529664b5b495b09550919451)) = box27973_14_gram39_run0 := by decide +kernel

private theorem box27973_14_gram39_run : box27973_14_gram38_left.bind (run row27973Orientation.signs 16 0x50424251405121505296509650626042924060b9529664b5b495b09550919451) = box27973_14_gram39_run0 :=
  box27973_14_gram39_run0_eq

def box27973_14_gram39 : Tree 12 := .close 16 0x50424251405121505296509650626042924060b9529664b5b495b09550919451
private theorem box27973_14_gram39_checked : box27973_14_gram39.checkToFrom row27973Orientation.signs (fun _ => false) box27973_14_gram38_left = true :=
  Tree.checkToFrom_close_eq box27973_14_gram39_run (by decide +kernel)

private def box27973_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_14_gram38_right.bind (run row27973Orientation.signs 19 0x5041509640626042405160b950b9b096604260b964b5b042b461b29664b5b695b49561959265))).map Grid.toRows)
private def box27973_14_gram40_run0 : Option (Grid 12) := box27973_14_gram40_run0Rows.map Grid.ofRows
private theorem box27973_14_gram40_run0_eq : (box27973_14_gram38_right.bind (run row27973Orientation.signs 19 0x5041509640626042405160b950b9b096604260b964b5b042b461b29664b5b695b49561959265)) = box27973_14_gram40_run0 := by decide +kernel

private theorem box27973_14_gram40_run : box27973_14_gram38_right.bind (run row27973Orientation.signs 19 0x5041509640626042405160b950b9b096604260b964b5b042b461b29664b5b695b49561959265) = box27973_14_gram40_run0 :=
  box27973_14_gram40_run0_eq

def box27973_14_gram40 : Tree 12 := .close 19 0x5041509640626042405160b950b9b096604260b964b5b042b461b29664b5b695b49561959265
private theorem box27973_14_gram40_checked : box27973_14_gram40.checkToFrom row27973Orientation.signs (fun _ => false) box27973_14_gram38_right = true :=
  Tree.checkToFrom_close_eq box27973_14_gram40_run (by decide +kernel)

def box27973_14_gram38 : Tree 12 := .split 13 0x5296524392403240b065604360424391b0915091409194519031 5 9 (-76737808856017) box27973_14_gram39 box27973_14_gram40
private theorem box27973_14_gram38_checked : box27973_14_gram38.checkToFrom row27973Orientation.signs (fun _ => false) box27973_14_gram37_left = true :=
  Tree.checkToFrom_split_eq box27973_14_gram38_run box27973_14_gram38_left_eq box27973_14_gram38_right_eq box27973_14_gram39_checked box27973_14_gram40_checked

private def box27973_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_14_gram37_right.bind (run row27973Orientation.signs 18 0xb296b065926481936042924064b5b49560949874849398b14391b0915091409194519031))).map Grid.toRows)
private def box27973_14_gram41_run0 : Option (Grid 12) := box27973_14_gram41_run0Rows.map Grid.ofRows
private theorem box27973_14_gram41_run0_eq : (box27973_14_gram37_right.bind (run row27973Orientation.signs 18 0xb296b065926481936042924064b5b49560949874849398b14391b0915091409194519031)) = box27973_14_gram41_run0 := by decide +kernel

private theorem box27973_14_gram41_run : box27973_14_gram37_right.bind (run row27973Orientation.signs 18 0xb296b065926481936042924064b5b49560949874849398b14391b0915091409194519031) = box27973_14_gram41_run0 :=
  box27973_14_gram41_run0_eq

private def box27973_14_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_14_gram41_run0 0 0 5 9 (-76737808856017) false).map Grid.toRows)
private def box27973_14_gram41_left : Option (Grid 12) := box27973_14_gram41_leftRows.map Grid.ofRows
private theorem box27973_14_gram41_left_eq : splitChild? row27973Orientation.signs box27973_14_gram41_run0 0 0 5 9 (-76737808856017) false = box27973_14_gram41_left := by decide +kernel

private def box27973_14_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_14_gram41_run0 0 0 5 9 (-76737808856017) true).map Grid.toRows)
private def box27973_14_gram41_right : Option (Grid 12) := box27973_14_gram41_rightRows.map Grid.ofRows
private theorem box27973_14_gram41_right_eq : splitChild? row27973Orientation.signs box27973_14_gram41_run0 0 0 5 9 (-76737808856017) true = box27973_14_gram41_right := by decide +kernel

private def box27973_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_14_gram41_left.bind (run row27973Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27973_14_gram42_run0 : Option (Grid 12) := box27973_14_gram42_run0Rows.map Grid.ofRows
private theorem box27973_14_gram42_run0_eq : (box27973_14_gram41_left.bind (run row27973Orientation.signs 1 0x9051)) = box27973_14_gram42_run0 := by decide +kernel

private theorem box27973_14_gram42_run : box27973_14_gram41_left.bind (run row27973Orientation.signs 1 0x9051) = box27973_14_gram42_run0 :=
  box27973_14_gram42_run0_eq

def box27973_14_gram42 : Tree 12 := .close 1 0x9051
private theorem box27973_14_gram42_checked : box27973_14_gram42.checkToFrom row27973Orientation.signs (fun _ => false) box27973_14_gram41_left = true :=
  Tree.checkToFrom_close_eq box27973_14_gram42_run (by decide +kernel)

private def box27973_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_14_gram41_right.bind (run row27973Orientation.signs 26 0xb0626042b2818271b2618261405121b0b19060b950b9b296b0969264b042604286b1425121b060b9529664b5b695b4956195b042))).map Grid.toRows)
private def box27973_14_gram43_run0 : Option (Grid 12) := box27973_14_gram43_run0Rows.map Grid.ofRows
private theorem box27973_14_gram43_run0_eq : (box27973_14_gram41_right.bind (run row27973Orientation.signs 26 0xb0626042b2818271b2618261405121b0b19060b950b9b296b0969264b042604286b1425121b060b9529664b5b695b4956195b042)) = box27973_14_gram43_run0 := by decide +kernel

private theorem box27973_14_gram43_run : box27973_14_gram41_right.bind (run row27973Orientation.signs 26 0xb0626042b2818271b2618261405121b0b19060b950b9b296b0969264b042604286b1425121b060b9529664b5b695b4956195b042) = box27973_14_gram43_run0 :=
  box27973_14_gram43_run0_eq

def box27973_14_gram43 : Tree 12 := .close 26 0xb0626042b2818271b2618261405121b0b19060b950b9b296b0969264b042604286b1425121b060b9529664b5b695b4956195b042
private theorem box27973_14_gram43_checked : box27973_14_gram43.checkToFrom row27973Orientation.signs (fun _ => false) box27973_14_gram41_right = true :=
  Tree.checkToFrom_close_eq box27973_14_gram43_run (by decide +kernel)

def box27973_14_gram41 : Tree 12 := .split 18 0xb296b065926481936042924064b5b49560949874849398b14391b0915091409194519031 5 9 (-76737808856017) box27973_14_gram42 box27973_14_gram43
private theorem box27973_14_gram41_checked : box27973_14_gram41.checkToFrom row27973Orientation.signs (fun _ => false) box27973_14_gram37_right = true :=
  Tree.checkToFrom_split_eq box27973_14_gram41_run box27973_14_gram41_left_eq box27973_14_gram41_right_eq box27973_14_gram42_checked box27973_14_gram43_checked

def box27973_14_gram37 : Tree 12 := .split 3 0xb461b6956195 1 9 (126175287383727) box27973_14_gram38 box27973_14_gram41
private theorem box27973_14_gram37_checked : box27973_14_gram37.checkToFrom row27973Orientation.signs (fun _ => false) box27973_14_gram35_right = true :=
  Tree.checkToFrom_split_eq box27973_14_gram37_run box27973_14_gram37_left_eq box27973_14_gram37_right_eq box27973_14_gram38_checked box27973_14_gram41_checked

def box27973_14_gram35 : Tree 12 := .split 0 0x0 5 9 (-84790165678967) box27973_14_gram36 box27973_14_gram37
private theorem box27973_14_gram35_checked : box27973_14_gram35.checkToFrom row27973Orientation.signs (fun _ => false) box27973_14_gram34_left = true :=
  Tree.checkToFrom_split_eq box27973_14_gram35_run box27973_14_gram35_left_eq box27973_14_gram35_right_eq box27973_14_gram36_checked box27973_14_gram37_checked

private def box27973_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_14_gram34_right.bind (run row27973Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27973_14_gram44_run0 : Option (Grid 12) := box27973_14_gram44_run0Rows.map Grid.ofRows
private theorem box27973_14_gram44_run0_eq : (box27973_14_gram34_right.bind (run row27973Orientation.signs 1 0x9051)) = box27973_14_gram44_run0 := by decide +kernel

private theorem box27973_14_gram44_run : box27973_14_gram34_right.bind (run row27973Orientation.signs 1 0x9051) = box27973_14_gram44_run0 :=
  box27973_14_gram44_run0_eq

def box27973_14_gram44 : Tree 12 := .close 1 0x9051
private theorem box27973_14_gram44_checked : box27973_14_gram44.checkToFrom row27973Orientation.signs (fun _ => false) box27973_14_gram34_right = true :=
  Tree.checkToFrom_close_eq box27973_14_gram44_run (by decide +kernel)

def box27973_14_gram34 : Tree 12 := .split 0 0x0 1 9 (136444332251153) box27973_14_gram35 box27973_14_gram44
private theorem box27973_14_gram34_checked : box27973_14_gram34.checkToFrom row27973Orientation.signs (fun _ => false) box27973_14_gram33_left = true :=
  Tree.checkToFrom_split_eq box27973_14_gram34_run box27973_14_gram34_left_eq box27973_14_gram34_right_eq box27973_14_gram35_checked box27973_14_gram44_checked

private def box27973_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_14_gram33_right.bind (run row27973Orientation.signs 2 0xb596b695))).map Grid.toRows)
private def box27973_14_gram45_run0 : Option (Grid 12) := box27973_14_gram45_run0Rows.map Grid.ofRows
private theorem box27973_14_gram45_run0_eq : (box27973_14_gram33_right.bind (run row27973Orientation.signs 2 0xb596b695)) = box27973_14_gram45_run0 := by decide +kernel

private theorem box27973_14_gram45_run : box27973_14_gram33_right.bind (run row27973Orientation.signs 2 0xb596b695) = box27973_14_gram45_run0 :=
  box27973_14_gram45_run0_eq

def box27973_14_gram45 : Tree 12 := .close 2 0xb596b695
private theorem box27973_14_gram45_checked : box27973_14_gram45.checkToFrom row27973Orientation.signs (fun _ => false) box27973_14_gram33_right = true :=
  Tree.checkToFrom_close_eq box27973_14_gram45_run (by decide +kernel)

def box27973_14_gram33 : Tree 12 := .split 0 0x0 5 9 (-68685452033066) box27973_14_gram34 box27973_14_gram45
private theorem box27973_14_gram33_checked : box27973_14_gram33.checkToFrom row27973Orientation.signs (fun _ => false) box27973_14_gram32_left = true :=
  Tree.checkToFrom_split_eq box27973_14_gram33_run box27973_14_gram33_left_eq box27973_14_gram33_right_eq box27973_14_gram34_checked box27973_14_gram45_checked

private def box27973_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_14_gram32_right.bind (run row27973Orientation.signs 1 0xb691))).map Grid.toRows)
private def box27973_14_gram46_run0 : Option (Grid 12) := box27973_14_gram46_run0Rows.map Grid.ofRows
private theorem box27973_14_gram46_run0_eq : (box27973_14_gram32_right.bind (run row27973Orientation.signs 1 0xb691)) = box27973_14_gram46_run0 := by decide +kernel

private theorem box27973_14_gram46_run : box27973_14_gram32_right.bind (run row27973Orientation.signs 1 0xb691) = box27973_14_gram46_run0 :=
  box27973_14_gram46_run0_eq

def box27973_14_gram46 : Tree 12 := .close 1 0xb691
private theorem box27973_14_gram46_checked : box27973_14_gram46.checkToFrom row27973Orientation.signs (fun _ => false) box27973_14_gram32_right = true :=
  Tree.checkToFrom_close_eq box27973_14_gram46_run (by decide +kernel)

def box27973_14_gram32 : Tree 12 := .split 0 0x0 1 9 (156982421986005) box27973_14_gram33 box27973_14_gram46
private theorem box27973_14_gram32_checked : box27973_14_gram32.checkToFrom row27973Orientation.signs (fun _ => false) box27973_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box27973_14_gram32_run box27973_14_gram32_left_eq box27973_14_gram32_right_eq box27973_14_gram33_checked box27973_14_gram46_checked

def box27973_14_gram0 : Tree 12 := .split 2 0x32645263 1 9 (115906242516301) box27973_14_gram1 box27973_14_gram32
private theorem box27973_14_gram0_checked : box27973_14_gram0.checkToFrom row27973Orientation.signs (fun _ => false) box27973_14_start = true :=
  Tree.checkToFrom_split_eq box27973_14_gram0_run box27973_14_gram0_left_eq box27973_14_gram0_right_eq box27973_14_gram1_checked box27973_14_gram32_checked

def box27973_14 : CoherenceTree 12 := .box box27973_14_gram0

theorem box27973_14_checked : box27973_14.withAngles row27973Pattern row27973Orientation.signs row27973Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27973Pattern) (s := row27973Orientation.signs) (cuts := row27973Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27973_14_gram0)
    box27973_14_start_eq box27973_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
