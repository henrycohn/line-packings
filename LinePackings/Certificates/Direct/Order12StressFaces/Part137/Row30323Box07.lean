module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30323Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30323Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30323 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30323_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30323Pattern row30323Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box30323_7_start : Option (Grid 12) := box30323_7_startRows.map Grid.ofRows
private theorem box30323_7_start_eq : (some (angleStart row30323Pattern row30323Cuts (209329421742506, 209698857649439))) = box30323_7_start := by decide +kernel

private def box30323_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_7_start.bind (run row30323Orientation.signs 22 0x74a9b1957195917591b4a4b954b992a571a5b495b195a19595ba95b7a4b754b753a782a671b572a591b487a3))).map Grid.toRows)
private def box30323_7_gram0_run0 : Option (Grid 12) := box30323_7_gram0_run0Rows.map Grid.ofRows
private theorem box30323_7_gram0_run0_eq : (box30323_7_start.bind (run row30323Orientation.signs 22 0x74a9b1957195917591b4a4b954b992a571a5b495b195a19595ba95b7a4b754b753a782a671b572a591b487a3)) = box30323_7_gram0_run0 := by decide +kernel

private theorem box30323_7_gram0_run : box30323_7_start.bind (run row30323Orientation.signs 22 0x74a9b1957195917591b4a4b954b992a571a5b495b195a19595ba95b7a4b754b753a782a671b572a591b487a3) = box30323_7_gram0_run0 :=
  box30323_7_gram0_run0_eq

private def box30323_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30323Orientation.signs box30323_7_gram0_run0 0 0 8 9 (80320130954010) false).map Grid.toRows)
private def box30323_7_gram0_left : Option (Grid 12) := box30323_7_gram0_leftRows.map Grid.ofRows
private theorem box30323_7_gram0_left_eq : splitChild? row30323Orientation.signs box30323_7_gram0_run0 0 0 8 9 (80320130954010) false = box30323_7_gram0_left := by decide +kernel

private def box30323_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30323Orientation.signs box30323_7_gram0_run0 0 0 8 9 (80320130954010) true).map Grid.toRows)
private def box30323_7_gram0_right : Option (Grid 12) := box30323_7_gram0_rightRows.map Grid.ofRows
private theorem box30323_7_gram0_right_eq : splitChild? row30323Orientation.signs box30323_7_gram0_run0 0 0 8 9 (80320130954010) true = box30323_7_gram0_right := by decide +kernel

private def box30323_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_7_gram0_left.bind (run row30323Orientation.signs 32 0x321032a8a3b731b7b387b3958265217482a38753725371535362653231203210a8b987b985b963a853a832a8a3b793b731b7b38782a6429692a5a2859285a694659421749864725482a3b36131203210a8b987b985b963a832a8b6986498a3b731b7b38782a6429692a5a28592857285a6946174217498647254a8b987b985b9649882a6429692a57685a285928572858265a69465949864a8b987b985b965a864989864a8b985b9a4b964988795b495719591b485945471))).map Grid.toRows)
private def box30323_7_gram1_run0 : Option (Grid 12) := box30323_7_gram1_run0Rows.map Grid.ofRows
private theorem box30323_7_gram1_run0_eq : (box30323_7_gram0_left.bind (run row30323Orientation.signs 32 0x321032a8a3b731b7b387b3958265217482a38753725371535362653231203210a8b987b985b963a853a832a8a3b793b731b7b38782a6429692a5a2859285a694659421749864725482a3b36131203210a8b987b985b963a832a8b6986498a3b731b7b38782a6429692a5a28592857285a6946174217498647254a8b987b985b9649882a6429692a57685a285928572858265a69465949864a8b987b985b965a864989864a8b985b9a4b964988795b495719591b485945471)) = box30323_7_gram1_run0 := by decide +kernel

private def box30323_7_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_7_gram1_run0.bind (run row30323Orientation.signs 32 0x321032a8a3b731b7b387b3958265217482a38753725371535362653231203210a8b987b985b963a853a832a8a3b793b731b7b38782a6429692a5a2859285a694659421749864725482a3b36131203210a8b987b985b963a832a8b6986498a3b731b7b38782a6429692a5a28592857285a694617421749864))).map Grid.toRows)
private def box30323_7_gram1_run32 : Option (Grid 12) := box30323_7_gram1_run32Rows.map Grid.ofRows
private theorem box30323_7_gram1_run32_eq : (box30323_7_gram1_run0.bind (run row30323Orientation.signs 32 0x321032a8a3b731b7b387b3958265217482a38753725371535362653231203210a8b987b985b963a853a832a8a3b793b731b7b38782a6429692a5a2859285a694659421749864725482a3b36131203210a8b987b985b963a832a8b6986498a3b731b7b38782a6429692a5a28592857285a694617421749864)) = box30323_7_gram1_run32 := by decide +kernel

private def box30323_7_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_7_gram1_run32.bind (run row30323Orientation.signs 28 0x321032a8a3b731b7b387b3958265217482a38753725371535362653231203210a8b987b985b963a853a832a8a3b793b731b7b38782a64296))).map Grid.toRows)
private def box30323_7_gram1_run64 : Option (Grid 12) := box30323_7_gram1_run64Rows.map Grid.ofRows
private theorem box30323_7_gram1_run64_eq : (box30323_7_gram1_run32.bind (run row30323Orientation.signs 28 0x321032a8a3b731b7b387b3958265217482a38753725371535362653231203210a8b987b985b963a853a832a8a3b793b731b7b38782a64296)) = box30323_7_gram1_run64 := by decide +kernel

private theorem box30323_7_gram1_run : box30323_7_gram0_left.bind (run row30323Orientation.signs 92 0x321032a8a3b731b7b387b3958265217482a38753725371535362653231203210a8b987b985b963a853a832a8a3b793b731b7b38782a6429692a5a2859285a694659421749864725482a3b36131203210a8b987b985b963a832a8b6986498a3b731b7b38782a6429692a5a28592857285a6946174217498647254a8b987b985b9649882a6429692a57685a285928572858265a69465949864a8b987b985b965a864989864a8b985b9a4b964988795b495719591b485945471) = box30323_7_gram1_run64 :=
  run_from_eq row30323Orientation.signs 32 60 0x321032a8a3b731b7b387b3958265217482a38753725371535362653231203210a8b987b985b963a853a832a8a3b793b731b7b38782a6429692a5a2859285a694659421749864725482a3b36131203210a8b987b985b963a832a8b6986498a3b731b7b38782a6429692a5a28592857285a6946174217498647254a8b987b985b9649882a6429692a57685a285928572858265a69465949864a8b987b985b965a864989864a8b985b9a4b964988795b495719591b485945471 box30323_7_gram1_run0_eq (run_from_eq row30323Orientation.signs 32 28 0x321032a8a3b731b7b387b3958265217482a38753725371535362653231203210a8b987b985b963a853a832a8a3b793b731b7b38782a6429692a5a2859285a694659421749864725482a3b36131203210a8b987b985b963a832a8b6986498a3b731b7b38782a6429692a5a28592857285a694617421749864 box30323_7_gram1_run32_eq (box30323_7_gram1_run64_eq))

def box30323_7_gram1 : Tree 12 := .close 92 0x321032a8a3b731b7b387b3958265217482a38753725371535362653231203210a8b987b985b963a853a832a8a3b793b731b7b38782a6429692a5a2859285a694659421749864725482a3b36131203210a8b987b985b963a832a8b6986498a3b731b7b38782a6429692a5a28592857285a6946174217498647254a8b987b985b9649882a6429692a57685a285928572858265a69465949864a8b987b985b965a864989864a8b985b9a4b964988795b495719591b485945471
private theorem box30323_7_gram1_checked : box30323_7_gram1.checkToFrom row30323Orientation.signs (fun _ => false) box30323_7_gram0_left = true :=
  Tree.checkToFrom_close_eq box30323_7_gram1_run (by decide +kernel)

private def box30323_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_7_gram0_right.bind (run row30323Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box30323_7_gram2_run0 : Option (Grid 12) := box30323_7_gram2_run0Rows.map Grid.ofRows
private theorem box30323_7_gram2_run0_eq : (box30323_7_gram0_right.bind (run row30323Orientation.signs 1 0x93a8)) = box30323_7_gram2_run0 := by decide +kernel

private theorem box30323_7_gram2_run : box30323_7_gram0_right.bind (run row30323Orientation.signs 1 0x93a8) = box30323_7_gram2_run0 :=
  box30323_7_gram2_run0_eq

private def box30323_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30323Orientation.signs box30323_7_gram2_run0 0 0 8 9 (105542010454214) false).map Grid.toRows)
private def box30323_7_gram2_left : Option (Grid 12) := box30323_7_gram2_leftRows.map Grid.ofRows
private theorem box30323_7_gram2_left_eq : splitChild? row30323Orientation.signs box30323_7_gram2_run0 0 0 8 9 (105542010454214) false = box30323_7_gram2_left := by decide +kernel

private def box30323_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30323Orientation.signs box30323_7_gram2_run0 0 0 8 9 (105542010454214) true).map Grid.toRows)
private def box30323_7_gram2_right : Option (Grid 12) := box30323_7_gram2_rightRows.map Grid.ofRows
private theorem box30323_7_gram2_right_eq : splitChild? row30323Orientation.signs box30323_7_gram2_run0 0 0 8 9 (105542010454214) true = box30323_7_gram2_right := by decide +kernel

private def box30323_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_7_gram2_left.bind (run row30323Orientation.signs 30 0x82969285829692858296928531b7829671959285a17591b48296b195928591b48296b1957195928574a98296928591b4a8b987b985b9a4b9b498b398))).map Grid.toRows)
private def box30323_7_gram3_run0 : Option (Grid 12) := box30323_7_gram3_run0Rows.map Grid.ofRows
private theorem box30323_7_gram3_run0_eq : (box30323_7_gram2_left.bind (run row30323Orientation.signs 30 0x82969285829692858296928531b7829671959285a17591b48296b195928591b48296b1957195928574a98296928591b4a8b987b985b9a4b9b498b398)) = box30323_7_gram3_run0 := by decide +kernel

private theorem box30323_7_gram3_run : box30323_7_gram2_left.bind (run row30323Orientation.signs 30 0x82969285829692858296928531b7829671959285a17591b48296b195928591b48296b1957195928574a98296928591b4a8b987b985b9a4b9b498b398) = box30323_7_gram3_run0 :=
  box30323_7_gram3_run0_eq

private def box30323_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30323Orientation.signs box30323_7_gram3_run0 0 0 8 9 (92931070704112) false).map Grid.toRows)
private def box30323_7_gram3_left : Option (Grid 12) := box30323_7_gram3_leftRows.map Grid.ofRows
private theorem box30323_7_gram3_left_eq : splitChild? row30323Orientation.signs box30323_7_gram3_run0 0 0 8 9 (92931070704112) false = box30323_7_gram3_left := by decide +kernel

private def box30323_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30323Orientation.signs box30323_7_gram3_run0 0 0 8 9 (92931070704112) true).map Grid.toRows)
private def box30323_7_gram3_right : Option (Grid 12) := box30323_7_gram3_rightRows.map Grid.ofRows
private theorem box30323_7_gram3_right_eq : splitChild? row30323Orientation.signs box30323_7_gram3_run0 0 0 8 9 (92931070704112) true = box30323_7_gram3_right := by decide +kernel

private def box30323_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_7_gram3_left.bind (run row30323Orientation.signs 16 0x321032a8a3b731b7b387829621b57195b285a285928591b4a8b987b985b9b498))).map Grid.toRows)
private def box30323_7_gram4_run0 : Option (Grid 12) := box30323_7_gram4_run0Rows.map Grid.ofRows
private theorem box30323_7_gram4_run0_eq : (box30323_7_gram3_left.bind (run row30323Orientation.signs 16 0x321032a8a3b731b7b387829621b57195b285a285928591b4a8b987b985b9b498)) = box30323_7_gram4_run0 := by decide +kernel

private theorem box30323_7_gram4_run : box30323_7_gram3_left.bind (run row30323Orientation.signs 16 0x321032a8a3b731b7b387829621b57195b285a285928591b4a8b987b985b9b498) = box30323_7_gram4_run0 :=
  box30323_7_gram4_run0_eq

def box30323_7_gram4 : Tree 12 := .close 16 0x321032a8a3b731b7b387829621b57195b285a285928591b4a8b987b985b9b498
private theorem box30323_7_gram4_checked : box30323_7_gram4.checkToFrom row30323Orientation.signs (fun _ => false) box30323_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box30323_7_gram4_run (by decide +kernel)

private def box30323_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_7_gram3_right.bind (run row30323Orientation.signs 32 0x807480a37083875380a2a0325371a05140515341504140315021213031203210a8b987b985b954b943a953a832a8b498a3b793b7b387829621b58795b285a28592858594))).map Grid.toRows)
private def box30323_7_gram5_run0 : Option (Grid 12) := box30323_7_gram5_run0Rows.map Grid.ofRows
private theorem box30323_7_gram5_run0_eq : (box30323_7_gram3_right.bind (run row30323Orientation.signs 32 0x807480a37083875380a2a0325371a05140515341504140315021213031203210a8b987b985b954b943a953a832a8b498a3b793b7b387829621b58795b285a28592858594)) = box30323_7_gram5_run0 := by decide +kernel

private def box30323_7_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_7_gram5_run0.bind (run row30323Orientation.signs 2 0x807480a3))).map Grid.toRows)
private def box30323_7_gram5_run32 : Option (Grid 12) := box30323_7_gram5_run32Rows.map Grid.ofRows
private theorem box30323_7_gram5_run32_eq : (box30323_7_gram5_run0.bind (run row30323Orientation.signs 2 0x807480a3)) = box30323_7_gram5_run32 := by decide +kernel

private theorem box30323_7_gram5_run : box30323_7_gram3_right.bind (run row30323Orientation.signs 34 0x807480a37083875380a2a0325371a05140515341504140315021213031203210a8b987b985b954b943a953a832a8b498a3b793b7b387829621b58795b285a28592858594) = box30323_7_gram5_run32 :=
  run_from_eq row30323Orientation.signs 32 2 0x807480a37083875380a2a0325371a05140515341504140315021213031203210a8b987b985b954b943a953a832a8b498a3b793b7b387829621b58795b285a28592858594 box30323_7_gram5_run0_eq (box30323_7_gram5_run32_eq)

def box30323_7_gram5 : Tree 12 := .close 34 0x807480a37083875380a2a0325371a05140515341504140315021213031203210a8b987b985b954b943a953a832a8b498a3b793b7b387829621b58795b285a28592858594
private theorem box30323_7_gram5_checked : box30323_7_gram5.checkToFrom row30323Orientation.signs (fun _ => false) box30323_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box30323_7_gram5_run (by decide +kernel)

def box30323_7_gram3 : Tree 12 := .split 30 0x82969285829692858296928531b7829671959285a17591b48296b195928591b48296b1957195928574a98296928591b4a8b987b985b9a4b9b498b398 8 9 (92931070704112) box30323_7_gram4 box30323_7_gram5
private theorem box30323_7_gram3_checked : box30323_7_gram3.checkToFrom row30323Orientation.signs (fun _ => false) box30323_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box30323_7_gram3_run box30323_7_gram3_left_eq box30323_7_gram3_right_eq box30323_7_gram4_checked box30323_7_gram5_checked

private def box30323_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_7_gram2_right.bind (run row30323Orientation.signs 21 0x321021b932a88296928682a39253321021b5b2953195b2859375859353b993a8b398829692868594a893))).map Grid.toRows)
private def box30323_7_gram6_run0 : Option (Grid 12) := box30323_7_gram6_run0Rows.map Grid.ofRows
private theorem box30323_7_gram6_run0_eq : (box30323_7_gram2_right.bind (run row30323Orientation.signs 21 0x321021b932a88296928682a39253321021b5b2953195b2859375859353b993a8b398829692868594a893)) = box30323_7_gram6_run0 := by decide +kernel

private theorem box30323_7_gram6_run : box30323_7_gram2_right.bind (run row30323Orientation.signs 21 0x321021b932a88296928682a39253321021b5b2953195b2859375859353b993a8b398829692868594a893) = box30323_7_gram6_run0 :=
  box30323_7_gram6_run0_eq

def box30323_7_gram6 : Tree 12 := .close 21 0x321021b932a88296928682a39253321021b5b2953195b2859375859353b993a8b398829692868594a893
private theorem box30323_7_gram6_checked : box30323_7_gram6.checkToFrom row30323Orientation.signs (fun _ => false) box30323_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box30323_7_gram6_run (by decide +kernel)

def box30323_7_gram2 : Tree 12 := .split 1 0x93a8 8 9 (105542010454214) box30323_7_gram3 box30323_7_gram6
private theorem box30323_7_gram2_checked : box30323_7_gram2.checkToFrom row30323Orientation.signs (fun _ => false) box30323_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box30323_7_gram2_run box30323_7_gram2_left_eq box30323_7_gram2_right_eq box30323_7_gram3_checked box30323_7_gram6_checked

def box30323_7_gram0 : Tree 12 := .split 22 0x74a9b1957195917591b4a4b954b992a571a5b495b195a19595ba95b7a4b754b753a782a671b572a591b487a3 8 9 (80320130954010) box30323_7_gram1 box30323_7_gram2
private theorem box30323_7_gram0_checked : box30323_7_gram0.checkToFrom row30323Orientation.signs (fun _ => false) box30323_7_start = true :=
  Tree.checkToFrom_split_eq box30323_7_gram0_run box30323_7_gram0_left_eq box30323_7_gram0_right_eq box30323_7_gram1_checked box30323_7_gram2_checked

def box30323_7 : CoherenceTree 12 := .box box30323_7_gram0

theorem box30323_7_checked : box30323_7.withAngles row30323Pattern row30323Orientation.signs row30323Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30323Pattern) (s := row30323Orientation.signs) (cuts := row30323Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box30323_7_gram0)
    box30323_7_start_eq box30323_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
