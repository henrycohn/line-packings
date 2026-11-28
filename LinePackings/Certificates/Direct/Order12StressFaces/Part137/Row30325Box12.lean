module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30325Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30325Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30325 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30325_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30325Pattern row30325Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box30325_12_start : Option (Grid 12) := box30325_12_startRows.map Grid.ofRows
private theorem box30325_12_start_eq : (some (angleStart row30325Pattern row30325Cuts (208221114021707, 208590549928640))) = box30325_12_start := by decide +kernel

private def box30325_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_12_start.bind (run row30325Orientation.signs 6 0xb37691b46582a86260323260))).map Grid.toRows)
private def box30325_12_gram0_run0 : Option (Grid 12) := box30325_12_gram0_run0Rows.map Grid.ofRows
private theorem box30325_12_gram0_run0_eq : (box30325_12_start.bind (run row30325Orientation.signs 6 0xb37691b46582a86260323260)) = box30325_12_gram0_run0 := by decide +kernel

private theorem box30325_12_gram0_run : box30325_12_start.bind (run row30325Orientation.signs 6 0xb37691b46582a86260323260) = box30325_12_gram0_run0 :=
  box30325_12_gram0_run0_eq

private def box30325_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_12_gram0_run0 0 0 10 11 (119621583717204) false).map Grid.toRows)
private def box30325_12_gram0_left : Option (Grid 12) := box30325_12_gram0_leftRows.map Grid.ofRows
private theorem box30325_12_gram0_left_eq : splitChild? row30325Orientation.signs box30325_12_gram0_run0 0 0 10 11 (119621583717204) false = box30325_12_gram0_left := by decide +kernel

private def box30325_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_12_gram0_run0 0 0 10 11 (119621583717204) true).map Grid.toRows)
private def box30325_12_gram0_right : Option (Grid 12) := box30325_12_gram0_rightRows.map Grid.ofRows
private theorem box30325_12_gram0_right_eq : splitChild? row30325Orientation.signs box30325_12_gram0_run0 0 0 10 11 (119621583717204) true = box30325_12_gram0_right := by decide +kernel

private def box30325_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_12_gram0_left.bind (run row30325Orientation.signs 1 0xa1b5))).map Grid.toRows)
private def box30325_12_gram1_run0 : Option (Grid 12) := box30325_12_gram1_run0Rows.map Grid.ofRows
private theorem box30325_12_gram1_run0_eq : (box30325_12_gram0_left.bind (run row30325Orientation.signs 1 0xa1b5)) = box30325_12_gram1_run0 := by decide +kernel

private theorem box30325_12_gram1_run : box30325_12_gram0_left.bind (run row30325Orientation.signs 1 0xa1b5) = box30325_12_gram1_run0 :=
  box30325_12_gram1_run0_eq

private def box30325_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_12_gram1_run0 0 0 6 10 (-107318476907923) false).map Grid.toRows)
private def box30325_12_gram1_left : Option (Grid 12) := box30325_12_gram1_leftRows.map Grid.ofRows
private theorem box30325_12_gram1_left_eq : splitChild? row30325Orientation.signs box30325_12_gram1_run0 0 0 6 10 (-107318476907923) false = box30325_12_gram1_left := by decide +kernel

private def box30325_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_12_gram1_run0 0 0 6 10 (-107318476907923) true).map Grid.toRows)
private def box30325_12_gram1_right : Option (Grid 12) := box30325_12_gram1_rightRows.map Grid.ofRows
private theorem box30325_12_gram1_right_eq : splitChild? row30325Orientation.signs box30325_12_gram1_run0 0 0 6 10 (-107318476907923) true = box30325_12_gram1_right := by decide +kernel

private def box30325_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_12_gram1_left.bind (run row30325Orientation.signs 1 0xa296))).map Grid.toRows)
private def box30325_12_gram2_run0 : Option (Grid 12) := box30325_12_gram2_run0Rows.map Grid.ofRows
private theorem box30325_12_gram2_run0_eq : (box30325_12_gram1_left.bind (run row30325Orientation.signs 1 0xa296)) = box30325_12_gram2_run0 := by decide +kernel

private theorem box30325_12_gram2_run : box30325_12_gram1_left.bind (run row30325Orientation.signs 1 0xa296) = box30325_12_gram2_run0 :=
  box30325_12_gram2_run0_eq

def box30325_12_gram2 : Tree 12 := .close 1 0xa296
private theorem box30325_12_gram2_checked : box30325_12_gram2.checkToFrom row30325Orientation.signs (fun _ => false) box30325_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box30325_12_gram2_run (by decide +kernel)

private def box30325_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_12_gram1_right.bind (run row30325Orientation.signs 1 0x61a9))).map Grid.toRows)
private def box30325_12_gram3_run0 : Option (Grid 12) := box30325_12_gram3_run0Rows.map Grid.ofRows
private theorem box30325_12_gram3_run0_eq : (box30325_12_gram1_right.bind (run row30325Orientation.signs 1 0x61a9)) = box30325_12_gram3_run0 := by decide +kernel

private theorem box30325_12_gram3_run : box30325_12_gram1_right.bind (run row30325Orientation.signs 1 0x61a9) = box30325_12_gram3_run0 :=
  box30325_12_gram3_run0_eq

private def box30325_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_12_gram3_run0 0 0 10 11 (75137100611486) false).map Grid.toRows)
private def box30325_12_gram3_left : Option (Grid 12) := box30325_12_gram3_leftRows.map Grid.ofRows
private theorem box30325_12_gram3_left_eq : splitChild? row30325Orientation.signs box30325_12_gram3_run0 0 0 10 11 (75137100611486) false = box30325_12_gram3_left := by decide +kernel

private def box30325_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_12_gram3_run0 0 0 10 11 (75137100611486) true).map Grid.toRows)
private def box30325_12_gram3_right : Option (Grid 12) := box30325_12_gram3_rightRows.map Grid.ofRows
private theorem box30325_12_gram3_right_eq : splitChild? row30325Orientation.signs box30325_12_gram3_run0 0 0 10 11 (75137100611486) true = box30325_12_gram3_right := by decide +kernel

private def box30325_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_12_gram3_left.bind (run row30325Orientation.signs 3 0xa941a4b9a1b9))).map Grid.toRows)
private def box30325_12_gram4_run0 : Option (Grid 12) := box30325_12_gram4_run0Rows.map Grid.ofRows
private theorem box30325_12_gram4_run0_eq : (box30325_12_gram3_left.bind (run row30325Orientation.signs 3 0xa941a4b9a1b9)) = box30325_12_gram4_run0 := by decide +kernel

private theorem box30325_12_gram4_run : box30325_12_gram3_left.bind (run row30325Orientation.signs 3 0xa941a4b9a1b9) = box30325_12_gram4_run0 :=
  box30325_12_gram4_run0_eq

def box30325_12_gram4 : Tree 12 := .close 3 0xa941a4b9a1b9
private theorem box30325_12_gram4_checked : box30325_12_gram4.checkToFrom row30325Orientation.signs (fun _ => false) box30325_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box30325_12_gram4_run (by decide +kernel)

private theorem box30325_12_gram5_run : box30325_12_gram3_right.bind (run row30325Orientation.signs 0 0x0) = box30325_12_gram3_right :=
  run_from_zero row30325Orientation.signs 0 box30325_12_gram3_right

private def box30325_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_12_gram3_right 0 0 6 10 (-66953319196191) false).map Grid.toRows)
private def box30325_12_gram5_left : Option (Grid 12) := box30325_12_gram5_leftRows.map Grid.ofRows
private theorem box30325_12_gram5_left_eq : splitChild? row30325Orientation.signs box30325_12_gram3_right 0 0 6 10 (-66953319196191) false = box30325_12_gram5_left := by decide +kernel

private def box30325_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_12_gram3_right 0 0 6 10 (-66953319196191) true).map Grid.toRows)
private def box30325_12_gram5_right : Option (Grid 12) := box30325_12_gram5_rightRows.map Grid.ofRows
private theorem box30325_12_gram5_right_eq : splitChild? row30325Orientation.signs box30325_12_gram3_right 0 0 6 10 (-66953319196191) true = box30325_12_gram5_right := by decide +kernel

private def box30325_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_12_gram5_left.bind (run row30325Orientation.signs 2 0x97a692a6))).map Grid.toRows)
private def box30325_12_gram6_run0 : Option (Grid 12) := box30325_12_gram6_run0Rows.map Grid.ofRows
private theorem box30325_12_gram6_run0_eq : (box30325_12_gram5_left.bind (run row30325Orientation.signs 2 0x97a692a6)) = box30325_12_gram6_run0 := by decide +kernel

private theorem box30325_12_gram6_run : box30325_12_gram5_left.bind (run row30325Orientation.signs 2 0x97a692a6) = box30325_12_gram6_run0 :=
  box30325_12_gram6_run0_eq

private def box30325_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_12_gram6_run0 0 0 10 11 (97379342164345) false).map Grid.toRows)
private def box30325_12_gram6_left : Option (Grid 12) := box30325_12_gram6_leftRows.map Grid.ofRows
private theorem box30325_12_gram6_left_eq : splitChild? row30325Orientation.signs box30325_12_gram6_run0 0 0 10 11 (97379342164345) false = box30325_12_gram6_left := by decide +kernel

private def box30325_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_12_gram6_run0 0 0 10 11 (97379342164345) true).map Grid.toRows)
private def box30325_12_gram6_right : Option (Grid 12) := box30325_12_gram6_rightRows.map Grid.ofRows
private theorem box30325_12_gram6_right_eq : splitChild? row30325Orientation.signs box30325_12_gram6_run0 0 0 10 11 (97379342164345) true = box30325_12_gram6_right := by decide +kernel

private def box30325_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_12_gram6_left.bind (run row30325Orientation.signs 7 0xb68464b9b4a964a9a4b1a491a1b9))).map Grid.toRows)
private def box30325_12_gram7_run0 : Option (Grid 12) := box30325_12_gram7_run0Rows.map Grid.ofRows
private theorem box30325_12_gram7_run0_eq : (box30325_12_gram6_left.bind (run row30325Orientation.signs 7 0xb68464b9b4a964a9a4b1a491a1b9)) = box30325_12_gram7_run0 := by decide +kernel

private theorem box30325_12_gram7_run : box30325_12_gram6_left.bind (run row30325Orientation.signs 7 0xb68464b9b4a964a9a4b1a491a1b9) = box30325_12_gram7_run0 :=
  box30325_12_gram7_run0_eq

def box30325_12_gram7 : Tree 12 := .close 7 0xb68464b9b4a964a9a4b1a491a1b9
private theorem box30325_12_gram7_checked : box30325_12_gram7.checkToFrom row30325Orientation.signs (fun _ => false) box30325_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box30325_12_gram7_run (by decide +kernel)

private def box30325_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_12_gram6_right.bind (run row30325Orientation.signs 32 0x312032a8a8b7a3b731b7b3a72197a2b5b3a57285716397a287a2a3825382a872a372536287323120321053b7b2a72197a89631767263716398726172b362873297b1321071b961973176716397a2617271b961977263716397a2617232103176726371636172321071b93176716397a2617272633210317671636152312071b921b992a63176a2b572b571a5615275ba65ba21b9b2a6))).map Grid.toRows)
private def box30325_12_gram8_run0 : Option (Grid 12) := box30325_12_gram8_run0Rows.map Grid.ofRows
private theorem box30325_12_gram8_run0_eq : (box30325_12_gram6_right.bind (run row30325Orientation.signs 32 0x312032a8a8b7a3b731b7b3a72197a2b5b3a57285716397a287a2a3825382a872a372536287323120321053b7b2a72197a89631767263716398726172b362873297b1321071b961973176716397a2617271b961977263716397a2617232103176726371636172321071b93176716397a2617272633210317671636152312071b921b992a63176a2b572b571a5615275ba65ba21b9b2a6)) = box30325_12_gram8_run0 := by decide +kernel

private def box30325_12_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_12_gram8_run0.bind (run row30325Orientation.signs 32 0x312032a8a8b7a3b731b7b3a72197a2b5b3a57285716397a287a2a3825382a872a372536287323120321053b7b2a72197a89631767263716398726172b362873297b1321071b961973176716397a2617271b961977263))).map Grid.toRows)
private def box30325_12_gram8_run32 : Option (Grid 12) := box30325_12_gram8_run32Rows.map Grid.ofRows
private theorem box30325_12_gram8_run32_eq : (box30325_12_gram8_run0.bind (run row30325Orientation.signs 32 0x312032a8a8b7a3b731b7b3a72197a2b5b3a57285716397a287a2a3825382a872a372536287323120321053b7b2a72197a89631767263716398726172b362873297b1321071b961973176716397a2617271b961977263)) = box30325_12_gram8_run32 := by decide +kernel

private def box30325_12_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_12_gram8_run32.bind (run row30325Orientation.signs 11 0x312032a8a8b7a3b731b7b3a72197a2b5b3a572857163))).map Grid.toRows)
private def box30325_12_gram8_run64 : Option (Grid 12) := box30325_12_gram8_run64Rows.map Grid.ofRows
private theorem box30325_12_gram8_run64_eq : (box30325_12_gram8_run32.bind (run row30325Orientation.signs 11 0x312032a8a8b7a3b731b7b3a72197a2b5b3a572857163)) = box30325_12_gram8_run64 := by decide +kernel

private theorem box30325_12_gram8_run : box30325_12_gram6_right.bind (run row30325Orientation.signs 75 0x312032a8a8b7a3b731b7b3a72197a2b5b3a57285716397a287a2a3825382a872a372536287323120321053b7b2a72197a89631767263716398726172b362873297b1321071b961973176716397a2617271b961977263716397a2617232103176726371636172321071b93176716397a2617272633210317671636152312071b921b992a63176a2b572b571a5615275ba65ba21b9b2a6) = box30325_12_gram8_run64 :=
  run_from_eq row30325Orientation.signs 32 43 0x312032a8a8b7a3b731b7b3a72197a2b5b3a57285716397a287a2a3825382a872a372536287323120321053b7b2a72197a89631767263716398726172b362873297b1321071b961973176716397a2617271b961977263716397a2617232103176726371636172321071b93176716397a2617272633210317671636152312071b921b992a63176a2b572b571a5615275ba65ba21b9b2a6 box30325_12_gram8_run0_eq (run_from_eq row30325Orientation.signs 32 11 0x312032a8a8b7a3b731b7b3a72197a2b5b3a57285716397a287a2a3825382a872a372536287323120321053b7b2a72197a89631767263716398726172b362873297b1321071b961973176716397a2617271b961977263 box30325_12_gram8_run32_eq (box30325_12_gram8_run64_eq))

def box30325_12_gram8 : Tree 12 := .close 75 0x312032a8a8b7a3b731b7b3a72197a2b5b3a57285716397a287a2a3825382a872a372536287323120321053b7b2a72197a89631767263716398726172b362873297b1321071b961973176716397a2617271b961977263716397a2617232103176726371636172321071b93176716397a2617272633210317671636152312071b921b992a63176a2b572b571a5615275ba65ba21b9b2a6
private theorem box30325_12_gram8_checked : box30325_12_gram8.checkToFrom row30325Orientation.signs (fun _ => false) box30325_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box30325_12_gram8_run (by decide +kernel)

def box30325_12_gram6 : Tree 12 := .split 2 0x97a692a6 10 11 (97379342164345) box30325_12_gram7 box30325_12_gram8
private theorem box30325_12_gram6_checked : box30325_12_gram6.checkToFrom row30325Orientation.signs (fun _ => false) box30325_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box30325_12_gram6_run box30325_12_gram6_left_eq box30325_12_gram6_right_eq box30325_12_gram7_checked box30325_12_gram8_checked

private def box30325_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_12_gram5_right.bind (run row30325Orientation.signs 3 0x61a9b3a7a376))).map Grid.toRows)
private def box30325_12_gram9_run0 : Option (Grid 12) := box30325_12_gram9_run0Rows.map Grid.ofRows
private theorem box30325_12_gram9_run0_eq : (box30325_12_gram5_right.bind (run row30325Orientation.signs 3 0x61a9b3a7a376)) = box30325_12_gram9_run0 := by decide +kernel

private theorem box30325_12_gram9_run : box30325_12_gram5_right.bind (run row30325Orientation.signs 3 0x61a9b3a7a376) = box30325_12_gram9_run0 :=
  box30325_12_gram9_run0_eq

private def box30325_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_12_gram9_run0 0 0 10 11 (97379342164345) false).map Grid.toRows)
private def box30325_12_gram9_left : Option (Grid 12) := box30325_12_gram9_leftRows.map Grid.ofRows
private theorem box30325_12_gram9_left_eq : splitChild? row30325Orientation.signs box30325_12_gram9_run0 0 0 10 11 (97379342164345) false = box30325_12_gram9_left := by decide +kernel

private def box30325_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_12_gram9_run0 0 0 10 11 (97379342164345) true).map Grid.toRows)
private def box30325_12_gram9_right : Option (Grid 12) := box30325_12_gram9_rightRows.map Grid.ofRows
private theorem box30325_12_gram9_right_eq : splitChild? row30325Orientation.signs box30325_12_gram9_run0 0 0 10 11 (97379342164345) true = box30325_12_gram9_right := by decide +kernel

private def box30325_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_12_gram9_left.bind (run row30325Orientation.signs 13 0x64b8649898a4a894a4b964b9b4a998a6a4b1a491a1b9a8b6a8b5))).map Grid.toRows)
private def box30325_12_gram10_run0 : Option (Grid 12) := box30325_12_gram10_run0Rows.map Grid.ofRows
private theorem box30325_12_gram10_run0_eq : (box30325_12_gram9_left.bind (run row30325Orientation.signs 13 0x64b8649898a4a894a4b964b9b4a998a6a4b1a491a1b9a8b6a8b5)) = box30325_12_gram10_run0 := by decide +kernel

private theorem box30325_12_gram10_run : box30325_12_gram9_left.bind (run row30325Orientation.signs 13 0x64b8649898a4a894a4b964b9b4a998a6a4b1a491a1b9a8b6a8b5) = box30325_12_gram10_run0 :=
  box30325_12_gram10_run0_eq

def box30325_12_gram10 : Tree 12 := .close 13 0x64b8649898a4a894a4b964b9b4a998a6a4b1a491a1b9a8b6a8b5
private theorem box30325_12_gram10_checked : box30325_12_gram10.checkToFrom row30325Orientation.signs (fun _ => false) box30325_12_gram9_left = true :=
  Tree.checkToFrom_close_eq box30325_12_gram10_run (by decide +kernel)

private def box30325_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_12_gram9_right.bind (run row30325Orientation.signs 2 0x71a575ba))).map Grid.toRows)
private def box30325_12_gram11_run0 : Option (Grid 12) := box30325_12_gram11_run0Rows.map Grid.ofRows
private theorem box30325_12_gram11_run0_eq : (box30325_12_gram9_right.bind (run row30325Orientation.signs 2 0x71a575ba)) = box30325_12_gram11_run0 := by decide +kernel

private theorem box30325_12_gram11_run : box30325_12_gram9_right.bind (run row30325Orientation.signs 2 0x71a575ba) = box30325_12_gram11_run0 :=
  box30325_12_gram11_run0_eq

private def box30325_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_12_gram11_run0 0 0 6 10 (-46770740340325) false).map Grid.toRows)
private def box30325_12_gram11_left : Option (Grid 12) := box30325_12_gram11_leftRows.map Grid.ofRows
private theorem box30325_12_gram11_left_eq : splitChild? row30325Orientation.signs box30325_12_gram11_run0 0 0 6 10 (-46770740340325) false = box30325_12_gram11_left := by decide +kernel

private def box30325_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_12_gram11_run0 0 0 6 10 (-46770740340325) true).map Grid.toRows)
private def box30325_12_gram11_right : Option (Grid 12) := box30325_12_gram11_rightRows.map Grid.ofRows
private theorem box30325_12_gram11_right_eq : splitChild? row30325Orientation.signs box30325_12_gram11_run0 0 0 6 10 (-46770740340325) true = box30325_12_gram11_right := by decide +kernel

private def box30325_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_12_gram11_left.bind (run row30325Orientation.signs 32 0x321032a8a3b731b7b3a7b3a57163a382538253626152a8326532321082b6a896b2963176658298626152312065ba71b921b953b7619782b697a6b3a6b2a692a6))).map Grid.toRows)
private def box30325_12_gram12_run0 : Option (Grid 12) := box30325_12_gram12_run0Rows.map Grid.ofRows
private theorem box30325_12_gram12_run0_eq : (box30325_12_gram11_left.bind (run row30325Orientation.signs 32 0x321032a8a3b731b7b3a7b3a57163a382538253626152a8326532321082b6a896b2963176658298626152312065ba71b921b953b7619782b697a6b3a6b2a692a6)) = box30325_12_gram12_run0 := by decide +kernel

private theorem box30325_12_gram12_run : box30325_12_gram11_left.bind (run row30325Orientation.signs 32 0x321032a8a3b731b7b3a7b3a57163a382538253626152a8326532321082b6a896b2963176658298626152312065ba71b921b953b7619782b697a6b3a6b2a692a6) = box30325_12_gram12_run0 :=
  box30325_12_gram12_run0_eq

def box30325_12_gram12 : Tree 12 := .close 32 0x321032a8a3b731b7b3a7b3a57163a382538253626152a8326532321082b6a896b2963176658298626152312065ba71b921b953b7619782b697a6b3a6b2a692a6
private theorem box30325_12_gram12_checked : box30325_12_gram12.checkToFrom row30325Orientation.signs (fun _ => false) box30325_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box30325_12_gram12_run (by decide +kernel)

private def box30325_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_12_gram11_right.bind (run row30325Orientation.signs 22 0x312021b931b792a632a6a2b5b1a571a5a16371636152312076ba65ba21b9a3b765a7b3a6b2a692a632a6a376))).map Grid.toRows)
private def box30325_12_gram13_run0 : Option (Grid 12) := box30325_12_gram13_run0Rows.map Grid.ofRows
private theorem box30325_12_gram13_run0_eq : (box30325_12_gram11_right.bind (run row30325Orientation.signs 22 0x312021b931b792a632a6a2b5b1a571a5a16371636152312076ba65ba21b9a3b765a7b3a6b2a692a632a6a376)) = box30325_12_gram13_run0 := by decide +kernel

private theorem box30325_12_gram13_run : box30325_12_gram11_right.bind (run row30325Orientation.signs 22 0x312021b931b792a632a6a2b5b1a571a5a16371636152312076ba65ba21b9a3b765a7b3a6b2a692a632a6a376) = box30325_12_gram13_run0 :=
  box30325_12_gram13_run0_eq

def box30325_12_gram13 : Tree 12 := .close 22 0x312021b931b792a632a6a2b5b1a571a5a16371636152312076ba65ba21b9a3b765a7b3a6b2a692a632a6a376
private theorem box30325_12_gram13_checked : box30325_12_gram13.checkToFrom row30325Orientation.signs (fun _ => false) box30325_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box30325_12_gram13_run (by decide +kernel)

def box30325_12_gram11 : Tree 12 := .split 2 0x71a575ba 6 10 (-46770740340325) box30325_12_gram12 box30325_12_gram13
private theorem box30325_12_gram11_checked : box30325_12_gram11.checkToFrom row30325Orientation.signs (fun _ => false) box30325_12_gram9_right = true :=
  Tree.checkToFrom_split_eq box30325_12_gram11_run box30325_12_gram11_left_eq box30325_12_gram11_right_eq box30325_12_gram12_checked box30325_12_gram13_checked

def box30325_12_gram9 : Tree 12 := .split 3 0x61a9b3a7a376 10 11 (97379342164345) box30325_12_gram10 box30325_12_gram11
private theorem box30325_12_gram9_checked : box30325_12_gram9.checkToFrom row30325Orientation.signs (fun _ => false) box30325_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box30325_12_gram9_run box30325_12_gram9_left_eq box30325_12_gram9_right_eq box30325_12_gram10_checked box30325_12_gram11_checked

def box30325_12_gram5 : Tree 12 := .split 0 0x0 6 10 (-66953319196191) box30325_12_gram6 box30325_12_gram9
private theorem box30325_12_gram5_checked : box30325_12_gram5.checkToFrom row30325Orientation.signs (fun _ => false) box30325_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box30325_12_gram5_run box30325_12_gram5_left_eq box30325_12_gram5_right_eq box30325_12_gram6_checked box30325_12_gram9_checked

def box30325_12_gram3 : Tree 12 := .split 1 0x61a9 10 11 (75137100611486) box30325_12_gram4 box30325_12_gram5
private theorem box30325_12_gram3_checked : box30325_12_gram3.checkToFrom row30325Orientation.signs (fun _ => false) box30325_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box30325_12_gram3_run box30325_12_gram3_left_eq box30325_12_gram3_right_eq box30325_12_gram4_checked box30325_12_gram5_checked

def box30325_12_gram1 : Tree 12 := .split 1 0xa1b5 6 10 (-107318476907923) box30325_12_gram2 box30325_12_gram3
private theorem box30325_12_gram1_checked : box30325_12_gram1.checkToFrom row30325Orientation.signs (fun _ => false) box30325_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box30325_12_gram1_run box30325_12_gram1_left_eq box30325_12_gram1_right_eq box30325_12_gram2_checked box30325_12_gram3_checked

private def box30325_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_12_gram0_right.bind (run row30325Orientation.signs 2 0xa6b7b3a7))).map Grid.toRows)
private def box30325_12_gram14_run0 : Option (Grid 12) := box30325_12_gram14_run0Rows.map Grid.ofRows
private theorem box30325_12_gram14_run0_eq : (box30325_12_gram0_right.bind (run row30325Orientation.signs 2 0xa6b7b3a7)) = box30325_12_gram14_run0 := by decide +kernel

private theorem box30325_12_gram14_run : box30325_12_gram0_right.bind (run row30325Orientation.signs 2 0xa6b7b3a7) = box30325_12_gram14_run0 :=
  box30325_12_gram14_run0_eq

private def box30325_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_12_gram14_run0 0 0 6 10 (-77126410372596) false).map Grid.toRows)
private def box30325_12_gram14_left : Option (Grid 12) := box30325_12_gram14_leftRows.map Grid.ofRows
private theorem box30325_12_gram14_left_eq : splitChild? row30325Orientation.signs box30325_12_gram14_run0 0 0 6 10 (-77126410372596) false = box30325_12_gram14_left := by decide +kernel

private def box30325_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_12_gram14_run0 0 0 6 10 (-77126410372596) true).map Grid.toRows)
private def box30325_12_gram14_right : Option (Grid 12) := box30325_12_gram14_rightRows.map Grid.ofRows
private theorem box30325_12_gram14_right_eq : splitChild? row30325Orientation.signs box30325_12_gram14_run0 0 0 6 10 (-77126410372596) true = box30325_12_gram14_right := by decide +kernel

private def box30325_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_12_gram14_left.bind (run row30325Orientation.signs 32 0xa196a1769176a6939173617371633192936193203120321071b921b9a3b761979376317671959184718398a297a2a862815295b190b1b3919051312075ba31b921b961a992a695869376a2b572b5a1b571a5918498a297a287a2ba62a86250628152615275ba21b9a8b675a692a672a6ba86a6b5a2b572b5a1b565b26582a862b06282b675a6b2a6a296ba86a862))).map Grid.toRows)
private def box30325_12_gram15_run0 : Option (Grid 12) := box30325_12_gram15_run0Rows.map Grid.ofRows
private theorem box30325_12_gram15_run0_eq : (box30325_12_gram14_left.bind (run row30325Orientation.signs 32 0xa196a1769176a6939173617371633192936193203120321071b921b9a3b761979376317671959184718398a297a2a862815295b190b1b3919051312075ba31b921b961a992a695869376a2b572b5a1b571a5918498a297a287a2ba62a86250628152615275ba21b9a8b675a692a672a6ba86a6b5a2b572b5a1b565b26582a862b06282b675a6b2a6a296ba86a862)) = box30325_12_gram15_run0 := by decide +kernel

private def box30325_12_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_12_gram15_run0.bind (run row30325Orientation.signs 32 0xa196a1769176a6939173617371633192936193203120321071b921b9a3b761979376317671959184718398a297a2a862815295b190b1b3919051312075ba31b921b961a992a695869376a2b572b5))).map Grid.toRows)
private def box30325_12_gram15_run32 : Option (Grid 12) := box30325_12_gram15_run32Rows.map Grid.ofRows
private theorem box30325_12_gram15_run32_eq : (box30325_12_gram15_run0.bind (run row30325Orientation.signs 32 0xa196a1769176a6939173617371633192936193203120321071b921b9a3b761979376317671959184718398a297a2a862815295b190b1b3919051312075ba31b921b961a992a695869376a2b572b5)) = box30325_12_gram15_run32 := by decide +kernel

private def box30325_12_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_12_gram15_run32.bind (run row30325Orientation.signs 7 0xa196a1769176a693917361737163))).map Grid.toRows)
private def box30325_12_gram15_run64 : Option (Grid 12) := box30325_12_gram15_run64Rows.map Grid.ofRows
private theorem box30325_12_gram15_run64_eq : (box30325_12_gram15_run32.bind (run row30325Orientation.signs 7 0xa196a1769176a693917361737163)) = box30325_12_gram15_run64 := by decide +kernel

private theorem box30325_12_gram15_run : box30325_12_gram14_left.bind (run row30325Orientation.signs 71 0xa196a1769176a6939173617371633192936193203120321071b921b9a3b761979376317671959184718398a297a2a862815295b190b1b3919051312075ba31b921b961a992a695869376a2b572b5a1b571a5918498a297a287a2ba62a86250628152615275ba21b9a8b675a692a672a6ba86a6b5a2b572b5a1b565b26582a862b06282b675a6b2a6a296ba86a862) = box30325_12_gram15_run64 :=
  run_from_eq row30325Orientation.signs 32 39 0xa196a1769176a6939173617371633192936193203120321071b921b9a3b761979376317671959184718398a297a2a862815295b190b1b3919051312075ba31b921b961a992a695869376a2b572b5a1b571a5918498a297a287a2ba62a86250628152615275ba21b9a8b675a692a672a6ba86a6b5a2b572b5a1b565b26582a862b06282b675a6b2a6a296ba86a862 box30325_12_gram15_run0_eq (run_from_eq row30325Orientation.signs 32 7 0xa196a1769176a6939173617371633192936193203120321071b921b9a3b761979376317671959184718398a297a2a862815295b190b1b3919051312075ba31b921b961a992a695869376a2b572b5 box30325_12_gram15_run32_eq (box30325_12_gram15_run64_eq))

def box30325_12_gram15 : Tree 12 := .close 71 0xa196a1769176a6939173617371633192936193203120321071b921b9a3b761979376317671959184718398a297a2a862815295b190b1b3919051312075ba31b921b961a992a695869376a2b572b5a1b571a5918498a297a287a2ba62a86250628152615275ba21b9a8b675a692a672a6ba86a6b5a2b572b5a1b565b26582a862b06282b675a6b2a6a296ba86a862
private theorem box30325_12_gram15_checked : box30325_12_gram15.checkToFrom row30325Orientation.signs (fun _ => false) box30325_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box30325_12_gram15_run (by decide +kernel)

private theorem box30325_12_gram16_run : box30325_12_gram14_right.bind (run row30325Orientation.signs 0 0x0) = box30325_12_gram14_right :=
  run_from_zero row30325Orientation.signs 0 box30325_12_gram14_right

private def box30325_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_12_gram14_right 0 0 10 11 (164106066822922) false).map Grid.toRows)
private def box30325_12_gram16_left : Option (Grid 12) := box30325_12_gram16_leftRows.map Grid.ofRows
private theorem box30325_12_gram16_left_eq : splitChild? row30325Orientation.signs box30325_12_gram14_right 0 0 10 11 (164106066822922) false = box30325_12_gram16_left := by decide +kernel

private def box30325_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_12_gram14_right 0 0 10 11 (164106066822922) true).map Grid.toRows)
private def box30325_12_gram16_right : Option (Grid 12) := box30325_12_gram16_rightRows.map Grid.ofRows
private theorem box30325_12_gram16_right_eq : splitChild? row30325Orientation.signs box30325_12_gram14_right 0 0 10 11 (164106066822922) true = box30325_12_gram16_right := by decide +kernel

private theorem box30325_12_gram17_run : box30325_12_gram16_left.bind (run row30325Orientation.signs 0 0x0) = box30325_12_gram16_left :=
  run_from_zero row30325Orientation.signs 0 box30325_12_gram16_left

private def box30325_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_12_gram16_left 0 0 6 10 (-51857285928527) false).map Grid.toRows)
private def box30325_12_gram17_left : Option (Grid 12) := box30325_12_gram17_leftRows.map Grid.ofRows
private theorem box30325_12_gram17_left_eq : splitChild? row30325Orientation.signs box30325_12_gram16_left 0 0 6 10 (-51857285928527) false = box30325_12_gram17_left := by decide +kernel

private def box30325_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_12_gram16_left 0 0 6 10 (-51857285928527) true).map Grid.toRows)
private def box30325_12_gram17_right : Option (Grid 12) := box30325_12_gram17_rightRows.map Grid.ofRows
private theorem box30325_12_gram17_right_eq : splitChild? row30325Orientation.signs box30325_12_gram16_left 0 0 6 10 (-51857285928527) true = box30325_12_gram17_right := by decide +kernel

private def box30325_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_12_gram17_left.bind (run row30325Orientation.signs 30 0xa89698a2a832b391321031b993a693a2321031b993a26152321031b9a89665a293a2a86298623120321031b921b992a69376a2b597a693a6b2a6a376))).map Grid.toRows)
private def box30325_12_gram18_run0 : Option (Grid 12) := box30325_12_gram18_run0Rows.map Grid.ofRows
private theorem box30325_12_gram18_run0_eq : (box30325_12_gram17_left.bind (run row30325Orientation.signs 30 0xa89698a2a832b391321031b993a693a2321031b993a26152321031b9a89665a293a2a86298623120321031b921b992a69376a2b597a693a6b2a6a376)) = box30325_12_gram18_run0 := by decide +kernel

private theorem box30325_12_gram18_run : box30325_12_gram17_left.bind (run row30325Orientation.signs 30 0xa89698a2a832b391321031b993a693a2321031b993a26152321031b9a89665a293a2a86298623120321031b921b992a69376a2b597a693a6b2a6a376) = box30325_12_gram18_run0 :=
  box30325_12_gram18_run0_eq

private def box30325_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_12_gram18_run0 0 0 10 11 (141863825270063) false).map Grid.toRows)
private def box30325_12_gram18_left : Option (Grid 12) := box30325_12_gram18_leftRows.map Grid.ofRows
private theorem box30325_12_gram18_left_eq : splitChild? row30325Orientation.signs box30325_12_gram18_run0 0 0 10 11 (141863825270063) false = box30325_12_gram18_left := by decide +kernel

private def box30325_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_12_gram18_run0 0 0 10 11 (141863825270063) true).map Grid.toRows)
private def box30325_12_gram18_right : Option (Grid 12) := box30325_12_gram18_rightRows.map Grid.ofRows
private theorem box30325_12_gram18_right_eq : splitChild? row30325Orientation.signs box30325_12_gram18_run0 0 0 10 11 (141863825270063) true = box30325_12_gram18_right := by decide +kernel

private def box30325_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_12_gram18_left.bind (run row30325Orientation.signs 32 0x3120321031b9b3a8b3a7219792a632a6b986a2b5716397a293a23192a38293823120321021b9b2a798a693a6b9863176726398a2a382a832321061a9a1b7317671b972b571a575ba61a9a1b5))).map Grid.toRows)
private def box30325_12_gram19_run0 : Option (Grid 12) := box30325_12_gram19_run0Rows.map Grid.ofRows
private theorem box30325_12_gram19_run0_eq : (box30325_12_gram18_left.bind (run row30325Orientation.signs 32 0x3120321031b9b3a8b3a7219792a632a6b986a2b5716397a293a23192a38293823120321021b9b2a798a693a6b9863176726398a2a382a832321061a9a1b7317671b972b571a575ba61a9a1b5)) = box30325_12_gram19_run0 := by decide +kernel

private def box30325_12_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_12_gram19_run0.bind (run row30325Orientation.signs 6 0x3120321031b9b3a8b3a72197))).map Grid.toRows)
private def box30325_12_gram19_run32 : Option (Grid 12) := box30325_12_gram19_run32Rows.map Grid.ofRows
private theorem box30325_12_gram19_run32_eq : (box30325_12_gram19_run0.bind (run row30325Orientation.signs 6 0x3120321031b9b3a8b3a72197)) = box30325_12_gram19_run32 := by decide +kernel

private theorem box30325_12_gram19_run : box30325_12_gram18_left.bind (run row30325Orientation.signs 38 0x3120321031b9b3a8b3a7219792a632a6b986a2b5716397a293a23192a38293823120321021b9b2a798a693a6b9863176726398a2a382a832321061a9a1b7317671b972b571a575ba61a9a1b5) = box30325_12_gram19_run32 :=
  run_from_eq row30325Orientation.signs 32 6 0x3120321031b9b3a8b3a7219792a632a6b986a2b5716397a293a23192a38293823120321021b9b2a798a693a6b9863176726398a2a382a832321061a9a1b7317671b972b571a575ba61a9a1b5 box30325_12_gram19_run0_eq (box30325_12_gram19_run32_eq)

def box30325_12_gram19 : Tree 12 := .close 38 0x3120321031b9b3a8b3a7219792a632a6b986a2b5716397a293a23192a38293823120321021b9b2a798a693a6b9863176726398a2a382a832321061a9a1b7317671b972b571a575ba61a9a1b5
private theorem box30325_12_gram19_checked : box30325_12_gram19.checkToFrom row30325Orientation.signs (fun _ => false) box30325_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box30325_12_gram19_run (by decide +kernel)

private def box30325_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_12_gram18_right.bind (run row30325Orientation.signs 7 0x321031b932a8a3b7b3a7a8b6b9a6))).map Grid.toRows)
private def box30325_12_gram20_run0 : Option (Grid 12) := box30325_12_gram20_run0Rows.map Grid.ofRows
private theorem box30325_12_gram20_run0_eq : (box30325_12_gram18_right.bind (run row30325Orientation.signs 7 0x321031b932a8a3b7b3a7a8b6b9a6)) = box30325_12_gram20_run0 := by decide +kernel

private theorem box30325_12_gram20_run : box30325_12_gram18_right.bind (run row30325Orientation.signs 7 0x321031b932a8a3b7b3a7a8b6b9a6) = box30325_12_gram20_run0 :=
  box30325_12_gram20_run0_eq

def box30325_12_gram20 : Tree 12 := .close 7 0x321031b932a8a3b7b3a7a8b6b9a6
private theorem box30325_12_gram20_checked : box30325_12_gram20.checkToFrom row30325Orientation.signs (fun _ => false) box30325_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box30325_12_gram20_run (by decide +kernel)

def box30325_12_gram18 : Tree 12 := .split 30 0xa89698a2a832b391321031b993a693a2321031b993a26152321031b9a89665a293a2a86298623120321031b921b992a69376a2b597a693a6b2a6a376 10 11 (141863825270063) box30325_12_gram19 box30325_12_gram20
private theorem box30325_12_gram18_checked : box30325_12_gram18.checkToFrom row30325Orientation.signs (fun _ => false) box30325_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box30325_12_gram18_run box30325_12_gram18_left_eq box30325_12_gram18_right_eq box30325_12_gram19_checked box30325_12_gram20_checked

private def box30325_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_12_gram17_right.bind (run row30325Orientation.signs 9 0x312061a932a6a2b521b993a6b2a692a6a376))).map Grid.toRows)
private def box30325_12_gram21_run0 : Option (Grid 12) := box30325_12_gram21_run0Rows.map Grid.ofRows
private theorem box30325_12_gram21_run0_eq : (box30325_12_gram17_right.bind (run row30325Orientation.signs 9 0x312061a932a6a2b521b993a6b2a692a6a376)) = box30325_12_gram21_run0 := by decide +kernel

private theorem box30325_12_gram21_run : box30325_12_gram17_right.bind (run row30325Orientation.signs 9 0x312061a932a6a2b521b993a6b2a692a6a376) = box30325_12_gram21_run0 :=
  box30325_12_gram21_run0_eq

private def box30325_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_12_gram21_run0 0 0 10 11 (141863825270063) false).map Grid.toRows)
private def box30325_12_gram21_left : Option (Grid 12) := box30325_12_gram21_leftRows.map Grid.ofRows
private theorem box30325_12_gram21_left_eq : splitChild? row30325Orientation.signs box30325_12_gram21_run0 0 0 10 11 (141863825270063) false = box30325_12_gram21_left := by decide +kernel

private def box30325_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_12_gram21_run0 0 0 10 11 (141863825270063) true).map Grid.toRows)
private def box30325_12_gram21_right : Option (Grid 12) := box30325_12_gram21_rightRows.map Grid.ofRows
private theorem box30325_12_gram21_right_eq : splitChild? row30325Orientation.signs box30325_12_gram21_run0 0 0 10 11 (141863825270063) true = box30325_12_gram21_right := by decide +kernel

private def box30325_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_12_gram21_left.bind (run row30325Orientation.signs 5 0x615265a771a575baa1b5))).map Grid.toRows)
private def box30325_12_gram22_run0 : Option (Grid 12) := box30325_12_gram22_run0Rows.map Grid.ofRows
private theorem box30325_12_gram22_run0_eq : (box30325_12_gram21_left.bind (run row30325Orientation.signs 5 0x615265a771a575baa1b5)) = box30325_12_gram22_run0 := by decide +kernel

private theorem box30325_12_gram22_run : box30325_12_gram21_left.bind (run row30325Orientation.signs 5 0x615265a771a575baa1b5) = box30325_12_gram22_run0 :=
  box30325_12_gram22_run0_eq

private def box30325_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_12_gram22_run0 0 0 6 10 (-39222723706493) false).map Grid.toRows)
private def box30325_12_gram22_left : Option (Grid 12) := box30325_12_gram22_leftRows.map Grid.ofRows
private theorem box30325_12_gram22_left_eq : splitChild? row30325Orientation.signs box30325_12_gram22_run0 0 0 6 10 (-39222723706493) false = box30325_12_gram22_left := by decide +kernel

private def box30325_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_12_gram22_run0 0 0 6 10 (-39222723706493) true).map Grid.toRows)
private def box30325_12_gram22_right : Option (Grid 12) := box30325_12_gram22_rightRows.map Grid.ofRows
private theorem box30325_12_gram22_right_eq : splitChild? row30325Orientation.signs box30325_12_gram22_run0 0 0 6 10 (-39222723706493) true = box30325_12_gram22_right := by decide +kernel

private def box30325_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_12_gram22_left.bind (run row30325Orientation.signs 12 0x71636152312065ba71b931b921b993a797a6b2a692a6a376))).map Grid.toRows)
private def box30325_12_gram23_run0 : Option (Grid 12) := box30325_12_gram23_run0Rows.map Grid.ofRows
private theorem box30325_12_gram23_run0_eq : (box30325_12_gram22_left.bind (run row30325Orientation.signs 12 0x71636152312065ba71b931b921b993a797a6b2a692a6a376)) = box30325_12_gram23_run0 := by decide +kernel

private theorem box30325_12_gram23_run : box30325_12_gram22_left.bind (run row30325Orientation.signs 12 0x71636152312065ba71b931b921b993a797a6b2a692a6a376) = box30325_12_gram23_run0 :=
  box30325_12_gram23_run0_eq

def box30325_12_gram23 : Tree 12 := .close 12 0x71636152312065ba71b931b921b993a797a6b2a692a6a376
private theorem box30325_12_gram23_checked : box30325_12_gram23.checkToFrom row30325Orientation.signs (fun _ => false) box30325_12_gram22_left = true :=
  Tree.checkToFrom_close_eq box30325_12_gram23_run (by decide +kernel)

private def box30325_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_12_gram22_right.bind (run row30325Orientation.signs 19 0x716565936173716361529531312021b961a953b765a7b3a693a6b2a692a632a6a37671a5a163))).map Grid.toRows)
private def box30325_12_gram24_run0 : Option (Grid 12) := box30325_12_gram24_run0Rows.map Grid.ofRows
private theorem box30325_12_gram24_run0_eq : (box30325_12_gram22_right.bind (run row30325Orientation.signs 19 0x716565936173716361529531312021b961a953b765a7b3a693a6b2a692a632a6a37671a5a163)) = box30325_12_gram24_run0 := by decide +kernel

private theorem box30325_12_gram24_run : box30325_12_gram22_right.bind (run row30325Orientation.signs 19 0x716565936173716361529531312021b961a953b765a7b3a693a6b2a692a632a6a37671a5a163) = box30325_12_gram24_run0 :=
  box30325_12_gram24_run0_eq

def box30325_12_gram24 : Tree 12 := .close 19 0x716565936173716361529531312021b961a953b765a7b3a693a6b2a692a632a6a37671a5a163
private theorem box30325_12_gram24_checked : box30325_12_gram24.checkToFrom row30325Orientation.signs (fun _ => false) box30325_12_gram22_right = true :=
  Tree.checkToFrom_close_eq box30325_12_gram24_run (by decide +kernel)

def box30325_12_gram22 : Tree 12 := .split 5 0x615265a771a575baa1b5 6 10 (-39222723706493) box30325_12_gram23 box30325_12_gram24
private theorem box30325_12_gram22_checked : box30325_12_gram22.checkToFrom row30325Orientation.signs (fun _ => false) box30325_12_gram21_left = true :=
  Tree.checkToFrom_split_eq box30325_12_gram22_run box30325_12_gram22_left_eq box30325_12_gram22_right_eq box30325_12_gram23_checked box30325_12_gram24_checked

private def box30325_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_12_gram21_right.bind (run row30325Orientation.signs 21 0x932121303120321031b921b9b3a732a6a396a2b5b1a5a163615293b1312065ba21b9b3a7b2a632a6a2b5))).map Grid.toRows)
private def box30325_12_gram25_run0 : Option (Grid 12) := box30325_12_gram25_run0Rows.map Grid.ofRows
private theorem box30325_12_gram25_run0_eq : (box30325_12_gram21_right.bind (run row30325Orientation.signs 21 0x932121303120321031b921b9b3a732a6a396a2b5b1a5a163615293b1312065ba21b9b3a7b2a632a6a2b5)) = box30325_12_gram25_run0 := by decide +kernel

private theorem box30325_12_gram25_run : box30325_12_gram21_right.bind (run row30325Orientation.signs 21 0x932121303120321031b921b9b3a732a6a396a2b5b1a5a163615293b1312065ba21b9b3a7b2a632a6a2b5) = box30325_12_gram25_run0 :=
  box30325_12_gram25_run0_eq

def box30325_12_gram25 : Tree 12 := .close 21 0x932121303120321031b921b9b3a732a6a396a2b5b1a5a163615293b1312065ba21b9b3a7b2a632a6a2b5
private theorem box30325_12_gram25_checked : box30325_12_gram25.checkToFrom row30325Orientation.signs (fun _ => false) box30325_12_gram21_right = true :=
  Tree.checkToFrom_close_eq box30325_12_gram25_run (by decide +kernel)

def box30325_12_gram21 : Tree 12 := .split 9 0x312061a932a6a2b521b993a6b2a692a6a376 10 11 (141863825270063) box30325_12_gram22 box30325_12_gram25
private theorem box30325_12_gram21_checked : box30325_12_gram21.checkToFrom row30325Orientation.signs (fun _ => false) box30325_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box30325_12_gram21_run box30325_12_gram21_left_eq box30325_12_gram21_right_eq box30325_12_gram22_checked box30325_12_gram25_checked

def box30325_12_gram17 : Tree 12 := .split 0 0x0 6 10 (-51857285928527) box30325_12_gram18 box30325_12_gram21
private theorem box30325_12_gram17_checked : box30325_12_gram17.checkToFrom row30325Orientation.signs (fun _ => false) box30325_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box30325_12_gram17_run box30325_12_gram17_left_eq box30325_12_gram17_right_eq box30325_12_gram18_checked box30325_12_gram21_checked

private def box30325_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_12_gram16_right.bind (run row30325Orientation.signs 32 0xb1a7b1a6a17671a561b3716363b175919761b361312061baa6b9a1b921b961a932a8a1b7b3a7a8b6b9a697a6a37671a591b4a1637163a862615271303120a6b9a1b931b921b961a932a8b3a7a8b6b9a675a692a6a3769376a28591b4706365b2658297ba95ba75baa6b7a8b682b6b9a6b2a6))).map Grid.toRows)
private def box30325_12_gram26_run0 : Option (Grid 12) := box30325_12_gram26_run0Rows.map Grid.ofRows
private theorem box30325_12_gram26_run0_eq : (box30325_12_gram16_right.bind (run row30325Orientation.signs 32 0xb1a7b1a6a17671a561b3716363b175919761b361312061baa6b9a1b921b961a932a8a1b7b3a7a8b6b9a697a6a37671a591b4a1637163a862615271303120a6b9a1b931b921b961a932a8b3a7a8b6b9a675a692a6a3769376a28591b4706365b2658297ba95ba75baa6b7a8b682b6b9a6b2a6)) = box30325_12_gram26_run0 := by decide +kernel

private def box30325_12_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_12_gram26_run0.bind (run row30325Orientation.signs 25 0xb1a7b1a6a17671a561b3716363b175919761b361312061baa6b9a1b921b961a932a8a1b7b3a7a8b6b9a697a6a37671a591b4))).map Grid.toRows)
private def box30325_12_gram26_run32 : Option (Grid 12) := box30325_12_gram26_run32Rows.map Grid.ofRows
private theorem box30325_12_gram26_run32_eq : (box30325_12_gram26_run0.bind (run row30325Orientation.signs 25 0xb1a7b1a6a17671a561b3716363b175919761b361312061baa6b9a1b921b961a932a8a1b7b3a7a8b6b9a697a6a37671a591b4)) = box30325_12_gram26_run32 := by decide +kernel

private theorem box30325_12_gram26_run : box30325_12_gram16_right.bind (run row30325Orientation.signs 57 0xb1a7b1a6a17671a561b3716363b175919761b361312061baa6b9a1b921b961a932a8a1b7b3a7a8b6b9a697a6a37671a591b4a1637163a862615271303120a6b9a1b931b921b961a932a8b3a7a8b6b9a675a692a6a3769376a28591b4706365b2658297ba95ba75baa6b7a8b682b6b9a6b2a6) = box30325_12_gram26_run32 :=
  run_from_eq row30325Orientation.signs 32 25 0xb1a7b1a6a17671a561b3716363b175919761b361312061baa6b9a1b921b961a932a8a1b7b3a7a8b6b9a697a6a37671a591b4a1637163a862615271303120a6b9a1b931b921b961a932a8b3a7a8b6b9a675a692a6a3769376a28591b4706365b2658297ba95ba75baa6b7a8b682b6b9a6b2a6 box30325_12_gram26_run0_eq (box30325_12_gram26_run32_eq)

def box30325_12_gram26 : Tree 12 := .close 57 0xb1a7b1a6a17671a561b3716363b175919761b361312061baa6b9a1b921b961a932a8a1b7b3a7a8b6b9a697a6a37671a591b4a1637163a862615271303120a6b9a1b931b921b961a932a8b3a7a8b6b9a675a692a6a3769376a28591b4706365b2658297ba95ba75baa6b7a8b682b6b9a6b2a6
private theorem box30325_12_gram26_checked : box30325_12_gram26.checkToFrom row30325Orientation.signs (fun _ => false) box30325_12_gram16_right = true :=
  Tree.checkToFrom_close_eq box30325_12_gram26_run (by decide +kernel)

def box30325_12_gram16 : Tree 12 := .split 0 0x0 10 11 (164106066822922) box30325_12_gram17 box30325_12_gram26
private theorem box30325_12_gram16_checked : box30325_12_gram16.checkToFrom row30325Orientation.signs (fun _ => false) box30325_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box30325_12_gram16_run box30325_12_gram16_left_eq box30325_12_gram16_right_eq box30325_12_gram17_checked box30325_12_gram26_checked

def box30325_12_gram14 : Tree 12 := .split 2 0xa6b7b3a7 6 10 (-77126410372596) box30325_12_gram15 box30325_12_gram16
private theorem box30325_12_gram14_checked : box30325_12_gram14.checkToFrom row30325Orientation.signs (fun _ => false) box30325_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box30325_12_gram14_run box30325_12_gram14_left_eq box30325_12_gram14_right_eq box30325_12_gram15_checked box30325_12_gram16_checked

def box30325_12_gram0 : Tree 12 := .split 6 0xb37691b46582a86260323260 10 11 (119621583717204) box30325_12_gram1 box30325_12_gram14
private theorem box30325_12_gram0_checked : box30325_12_gram0.checkToFrom row30325Orientation.signs (fun _ => false) box30325_12_start = true :=
  Tree.checkToFrom_split_eq box30325_12_gram0_run box30325_12_gram0_left_eq box30325_12_gram0_right_eq box30325_12_gram1_checked box30325_12_gram14_checked

def box30325_12 : CoherenceTree 12 := .box box30325_12_gram0

theorem box30325_12_checked : box30325_12.withAngles row30325Pattern row30325Orientation.signs row30325Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30325Pattern) (s := row30325Orientation.signs) (cuts := row30325Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box30325_12_gram0)
    box30325_12_start_eq box30325_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
