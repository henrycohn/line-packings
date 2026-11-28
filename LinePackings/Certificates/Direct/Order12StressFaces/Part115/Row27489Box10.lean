module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27489Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27489Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27489 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27489_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27489Pattern row27489Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box27489_10_start : Option (Grid 12) := box27489_10_startRows.map Grid.ofRows
private theorem box27489_10_start_eq : (some (angleStart row27489Pattern row27489Cuts (207482242207841, 207851678114774))) = box27489_10_start := by decide +kernel

private theorem box27489_10_gram0_run : box27489_10_start.bind (run row27489Orientation.signs 0 0x0) = box27489_10_start :=
  run_from_zero row27489Orientation.signs 0 box27489_10_start

private def box27489_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_10_start 0 0 1 7 (-115499378659060) false).map Grid.toRows)
private def box27489_10_gram0_left : Option (Grid 12) := box27489_10_gram0_leftRows.map Grid.ofRows
private theorem box27489_10_gram0_left_eq : splitChild? row27489Orientation.signs box27489_10_start 0 0 1 7 (-115499378659060) false = box27489_10_gram0_left := by decide +kernel

private def box27489_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_10_start 0 0 1 7 (-115499378659060) true).map Grid.toRows)
private def box27489_10_gram0_right : Option (Grid 12) := box27489_10_gram0_rightRows.map Grid.ofRows
private theorem box27489_10_gram0_right_eq : splitChild? row27489Orientation.signs box27489_10_start 0 0 1 7 (-115499378659060) true = box27489_10_gram0_right := by decide +kernel

private def box27489_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_10_gram0_left.bind (run row27489Orientation.signs 13 0x5021321021303210a17571302130a287a7818271327170417621))).map Grid.toRows)
private def box27489_10_gram1_run0 : Option (Grid 12) := box27489_10_gram1_run0Rows.map Grid.ofRows
private theorem box27489_10_gram1_run0_eq : (box27489_10_gram0_left.bind (run row27489Orientation.signs 13 0x5021321021303210a17571302130a287a7818271327170417621)) = box27489_10_gram1_run0 := by decide +kernel

private theorem box27489_10_gram1_run : box27489_10_gram0_left.bind (run row27489Orientation.signs 13 0x5021321021303210a17571302130a287a7818271327170417621) = box27489_10_gram1_run0 :=
  box27489_10_gram1_run0_eq

private def box27489_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_10_gram1_run0 0 0 0 7 (81521253601486) false).map Grid.toRows)
private def box27489_10_gram1_left : Option (Grid 12) := box27489_10_gram1_leftRows.map Grid.ofRows
private theorem box27489_10_gram1_left_eq : splitChild? row27489Orientation.signs box27489_10_gram1_run0 0 0 0 7 (81521253601486) false = box27489_10_gram1_left := by decide +kernel

private def box27489_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_10_gram1_run0 0 0 0 7 (81521253601486) true).map Grid.toRows)
private def box27489_10_gram1_right : Option (Grid 12) := box27489_10_gram1_rightRows.map Grid.ofRows
private theorem box27489_10_gram1_right_eq : splitChild? row27489Orientation.signs box27489_10_gram1_run0 0 0 0 7 (81521253601486) true = box27489_10_gram1_right := by decide +kernel

private def box27489_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_10_gram1_left.bind (run row27489Orientation.signs 5 0x95419173547173217130))).map Grid.toRows)
private def box27489_10_gram2_run0 : Option (Grid 12) := box27489_10_gram2_run0Rows.map Grid.ofRows
private theorem box27489_10_gram2_run0_eq : (box27489_10_gram1_left.bind (run row27489Orientation.signs 5 0x95419173547173217130)) = box27489_10_gram2_run0 := by decide +kernel

private theorem box27489_10_gram2_run : box27489_10_gram1_left.bind (run row27489Orientation.signs 5 0x95419173547173217130) = box27489_10_gram2_run0 :=
  box27489_10_gram2_run0_eq

private def box27489_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_10_gram2_run0 0 0 0 7 (52963486232868) false).map Grid.toRows)
private def box27489_10_gram2_left : Option (Grid 12) := box27489_10_gram2_leftRows.map Grid.ofRows
private theorem box27489_10_gram2_left_eq : splitChild? row27489Orientation.signs box27489_10_gram2_run0 0 0 0 7 (52963486232868) false = box27489_10_gram2_left := by decide +kernel

private def box27489_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_10_gram2_run0 0 0 0 7 (52963486232868) true).map Grid.toRows)
private def box27489_10_gram2_right : Option (Grid 12) := box27489_10_gram2_rightRows.map Grid.ofRows
private theorem box27489_10_gram2_right_eq : splitChild? row27489Orientation.signs box27489_10_gram2_run0 0 0 0 7 (52963486232868) true = box27489_10_gram2_right := by decide +kernel

private def box27489_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_10_gram2_left.bind (run row27489Orientation.signs 32 0x96baa6b9a9b69653a952a261a621652163215321957097402130a6b9a9b6639592656174769395739273527390739653a952a62165216321532195707350321063949264957392735273907396539253a2814251423165216321502154705370437073502130732063203210507353216021502121309573954154709270327097407320))).map Grid.toRows)
private def box27489_10_gram3_run0 : Option (Grid 12) := box27489_10_gram3_run0Rows.map Grid.ofRows
private theorem box27489_10_gram3_run0_eq : (box27489_10_gram2_left.bind (run row27489Orientation.signs 32 0x96baa6b9a9b69653a952a261a621652163215321957097402130a6b9a9b6639592656174769395739273527390739653a952a62165216321532195707350321063949264957392735273907396539253a2814251423165216321502154705370437073502130732063203210507353216021502121309573954154709270327097407320)) = box27489_10_gram3_run0 := by decide +kernel

private def box27489_10_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_10_gram3_run0.bind (run row27489Orientation.signs 32 0x96baa6b9a9b69653a952a261a621652163215321957097402130a6b9a9b6639592656174769395739273527390739653a952a62165216321532195707350321063949264))).map Grid.toRows)
private def box27489_10_gram3_run32 : Option (Grid 12) := box27489_10_gram3_run32Rows.map Grid.ofRows
private theorem box27489_10_gram3_run32_eq : (box27489_10_gram3_run0.bind (run row27489Orientation.signs 32 0x96baa6b9a9b69653a952a261a621652163215321957097402130a6b9a9b6639592656174769395739273527390739653a952a62165216321532195707350321063949264)) = box27489_10_gram3_run32 := by decide +kernel

private def box27489_10_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_10_gram3_run32.bind (run row27489Orientation.signs 2 0x96baa6b9))).map Grid.toRows)
private def box27489_10_gram3_run64 : Option (Grid 12) := box27489_10_gram3_run64Rows.map Grid.ofRows
private theorem box27489_10_gram3_run64_eq : (box27489_10_gram3_run32.bind (run row27489Orientation.signs 2 0x96baa6b9)) = box27489_10_gram3_run64 := by decide +kernel

private theorem box27489_10_gram3_run : box27489_10_gram2_left.bind (run row27489Orientation.signs 66 0x96baa6b9a9b69653a952a261a621652163215321957097402130a6b9a9b6639592656174769395739273527390739653a952a62165216321532195707350321063949264957392735273907396539253a2814251423165216321502154705370437073502130732063203210507353216021502121309573954154709270327097407320) = box27489_10_gram3_run64 :=
  run_from_eq row27489Orientation.signs 32 34 0x96baa6b9a9b69653a952a261a621652163215321957097402130a6b9a9b6639592656174769395739273527390739653a952a62165216321532195707350321063949264957392735273907396539253a2814251423165216321502154705370437073502130732063203210507353216021502121309573954154709270327097407320 box27489_10_gram3_run0_eq (run_from_eq row27489Orientation.signs 32 2 0x96baa6b9a9b69653a952a261a621652163215321957097402130a6b9a9b6639592656174769395739273527390739653a952a62165216321532195707350321063949264 box27489_10_gram3_run32_eq (box27489_10_gram3_run64_eq))

def box27489_10_gram3 : Tree 12 := .close 66 0x96baa6b9a9b69653a952a261a621652163215321957097402130a6b9a9b6639592656174769395739273527390739653a952a62165216321532195707350321063949264957392735273907396539253a2814251423165216321502154705370437073502130732063203210507353216021502121309573954154709270327097407320
private theorem box27489_10_gram3_checked : box27489_10_gram3.checkToFrom row27489Orientation.signs (fun _ => false) box27489_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box27489_10_gram3_run (by decide +kernel)

private def box27489_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_10_gram2_right.bind (run row27489Orientation.signs 5 0x96709573607271307310))).map Grid.toRows)
private def box27489_10_gram4_run0 : Option (Grid 12) := box27489_10_gram4_run0Rows.map Grid.ofRows
private theorem box27489_10_gram4_run0_eq : (box27489_10_gram2_right.bind (run row27489Orientation.signs 5 0x96709573607271307310)) = box27489_10_gram4_run0 := by decide +kernel

private theorem box27489_10_gram4_run : box27489_10_gram2_right.bind (run row27489Orientation.signs 5 0x96709573607271307310) = box27489_10_gram4_run0 :=
  box27489_10_gram4_run0_eq

private def box27489_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_10_gram4_run0 0 0 1 7 (-131032014735650) false).map Grid.toRows)
private def box27489_10_gram4_left : Option (Grid 12) := box27489_10_gram4_leftRows.map Grid.ofRows
private theorem box27489_10_gram4_left_eq : splitChild? row27489Orientation.signs box27489_10_gram4_run0 0 0 1 7 (-131032014735650) false = box27489_10_gram4_left := by decide +kernel

private def box27489_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_10_gram4_run0 0 0 1 7 (-131032014735650) true).map Grid.toRows)
private def box27489_10_gram4_right : Option (Grid 12) := box27489_10_gram4_rightRows.map Grid.ofRows
private theorem box27489_10_gram4_right_eq : splitChild? row27489Orientation.signs box27489_10_gram4_run0 0 0 1 7 (-131032014735650) true = box27489_10_gram4_right := by decide +kernel

private def box27489_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_10_gram4_left.bind (run row27489Orientation.signs 29 0x96baa6b9a9b6a9759764a681a751862196709540213076203210a17560946174957321739073507386726072a781547182713271762132707310))).map Grid.toRows)
private def box27489_10_gram5_run0 : Option (Grid 12) := box27489_10_gram5_run0Rows.map Grid.ofRows
private theorem box27489_10_gram5_run0_eq : (box27489_10_gram4_left.bind (run row27489Orientation.signs 29 0x96baa6b9a9b6a9759764a681a751862196709540213076203210a17560946174957321739073507386726072a781547182713271762132707310)) = box27489_10_gram5_run0 := by decide +kernel

private theorem box27489_10_gram5_run : box27489_10_gram4_left.bind (run row27489Orientation.signs 29 0x96baa6b9a9b6a9759764a681a751862196709540213076203210a17560946174957321739073507386726072a781547182713271762132707310) = box27489_10_gram5_run0 :=
  box27489_10_gram5_run0_eq

def box27489_10_gram5 : Tree 12 := .close 29 0x96baa6b9a9b6a9759764a681a751862196709540213076203210a17560946174957321739073507386726072a781547182713271762132707310
private theorem box27489_10_gram5_checked : box27489_10_gram5.checkToFrom row27489Orientation.signs (fun _ => false) box27489_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box27489_10_gram5_run (by decide +kernel)

private def box27489_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_10_gram4_right.bind (run row27489Orientation.signs 17 0x92535341435095409265657450419670762060944031967043507620609454714371))).map Grid.toRows)
private def box27489_10_gram6_run0 : Option (Grid 12) := box27489_10_gram6_run0Rows.map Grid.ofRows
private theorem box27489_10_gram6_run0_eq : (box27489_10_gram4_right.bind (run row27489Orientation.signs 17 0x92535341435095409265657450419670762060944031967043507620609454714371)) = box27489_10_gram6_run0 := by decide +kernel

private theorem box27489_10_gram6_run : box27489_10_gram4_right.bind (run row27489Orientation.signs 17 0x92535341435095409265657450419670762060944031967043507620609454714371) = box27489_10_gram6_run0 :=
  box27489_10_gram6_run0_eq

private def box27489_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_10_gram6_run0 0 0 0 7 (67242369917177) false).map Grid.toRows)
private def box27489_10_gram6_left : Option (Grid 12) := box27489_10_gram6_leftRows.map Grid.ofRows
private theorem box27489_10_gram6_left_eq : splitChild? row27489Orientation.signs box27489_10_gram6_run0 0 0 0 7 (67242369917177) false = box27489_10_gram6_left := by decide +kernel

private def box27489_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_10_gram6_run0 0 0 0 7 (67242369917177) true).map Grid.toRows)
private def box27489_10_gram6_right : Option (Grid 12) := box27489_10_gram6_rightRows.map Grid.ofRows
private theorem box27489_10_gram6_right_eq : splitChild? row27489Orientation.signs box27489_10_gram6_run0 0 0 0 7 (67242369917177) true = box27489_10_gram6_right := by decide +kernel

private def box27489_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_10_gram6_left.bind (run row27489Orientation.signs 32 0x219391737392923191302130321091759174976492649073967290729532425153417621927042704350213076203210529760946174976492645073425153414031502196709270427043502130762032106094907350734251534140316021502143502130321097645021967021309764957350739670327076207310))).map Grid.toRows)
private def box27489_10_gram7_run0 : Option (Grid 12) := box27489_10_gram7_run0Rows.map Grid.ofRows
private theorem box27489_10_gram7_run0_eq : (box27489_10_gram6_left.bind (run row27489Orientation.signs 32 0x219391737392923191302130321091759174976492649073967290729532425153417621927042704350213076203210529760946174976492645073425153414031502196709270427043502130762032106094907350734251534140316021502143502130321097645021967021309764957350739670327076207310)) = box27489_10_gram7_run0 := by decide +kernel

private def box27489_10_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_10_gram7_run0.bind (run row27489Orientation.signs 31 0x2193917373929231913021303210917591749764926490739672907295324251534176219270427043502130762032105297609461749764926450734251))).map Grid.toRows)
private def box27489_10_gram7_run32 : Option (Grid 12) := box27489_10_gram7_run32Rows.map Grid.ofRows
private theorem box27489_10_gram7_run32_eq : (box27489_10_gram7_run0.bind (run row27489Orientation.signs 31 0x2193917373929231913021303210917591749764926490739672907295324251534176219270427043502130762032105297609461749764926450734251)) = box27489_10_gram7_run32 := by decide +kernel

private theorem box27489_10_gram7_run : box27489_10_gram6_left.bind (run row27489Orientation.signs 63 0x219391737392923191302130321091759174976492649073967290729532425153417621927042704350213076203210529760946174976492645073425153414031502196709270427043502130762032106094907350734251534140316021502143502130321097645021967021309764957350739670327076207310) = box27489_10_gram7_run32 :=
  run_from_eq row27489Orientation.signs 32 31 0x219391737392923191302130321091759174976492649073967290729532425153417621927042704350213076203210529760946174976492645073425153414031502196709270427043502130762032106094907350734251534140316021502143502130321097645021967021309764957350739670327076207310 box27489_10_gram7_run0_eq (box27489_10_gram7_run32_eq)

def box27489_10_gram7 : Tree 12 := .close 63 0x219391737392923191302130321091759174976492649073967290729532425153417621927042704350213076203210529760946174976492645073425153414031502196709270427043502130762032106094907350734251534140316021502143502130321097645021967021309764957350739670327076207310
private theorem box27489_10_gram7_checked : box27489_10_gram7.checkToFrom row27489Orientation.signs (fun _ => false) box27489_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box27489_10_gram7_run (by decide +kernel)

private def box27489_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_10_gram6_right.bind (run row27489Orientation.signs 11 0x70966094976490736072403196704370764076207310))).map Grid.toRows)
private def box27489_10_gram8_run0 : Option (Grid 12) := box27489_10_gram8_run0Rows.map Grid.ofRows
private theorem box27489_10_gram8_run0_eq : (box27489_10_gram6_right.bind (run row27489Orientation.signs 11 0x70966094976490736072403196704370764076207310)) = box27489_10_gram8_run0 := by decide +kernel

private theorem box27489_10_gram8_run : box27489_10_gram6_right.bind (run row27489Orientation.signs 11 0x70966094976490736072403196704370764076207310) = box27489_10_gram8_run0 :=
  box27489_10_gram8_run0_eq

def box27489_10_gram8 : Tree 12 := .close 11 0x70966094976490736072403196704370764076207310
private theorem box27489_10_gram8_checked : box27489_10_gram8.checkToFrom row27489Orientation.signs (fun _ => false) box27489_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box27489_10_gram8_run (by decide +kernel)

def box27489_10_gram6 : Tree 12 := .split 17 0x92535341435095409265657450419670762060944031967043507620609454714371 0 7 (67242369917177) box27489_10_gram7 box27489_10_gram8
private theorem box27489_10_gram6_checked : box27489_10_gram6.checkToFrom row27489Orientation.signs (fun _ => false) box27489_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box27489_10_gram6_run box27489_10_gram6_left_eq box27489_10_gram6_right_eq box27489_10_gram7_checked box27489_10_gram8_checked

def box27489_10_gram4 : Tree 12 := .split 5 0x96709573607271307310 1 7 (-131032014735650) box27489_10_gram5 box27489_10_gram6
private theorem box27489_10_gram4_checked : box27489_10_gram4.checkToFrom row27489Orientation.signs (fun _ => false) box27489_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box27489_10_gram4_run box27489_10_gram4_left_eq box27489_10_gram4_right_eq box27489_10_gram5_checked box27489_10_gram6_checked

def box27489_10_gram2 : Tree 12 := .split 5 0x95419173547173217130 0 7 (52963486232868) box27489_10_gram3 box27489_10_gram4
private theorem box27489_10_gram2_checked : box27489_10_gram2.checkToFrom row27489Orientation.signs (fun _ => false) box27489_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box27489_10_gram2_run box27489_10_gram2_left_eq box27489_10_gram2_right_eq box27489_10_gram3_checked box27489_10_gram4_checked

private def box27489_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_10_gram1_right.bind (run row27489Orientation.signs 13 0x9064607240317690967043506072547143715071703171307310))).map Grid.toRows)
private def box27489_10_gram9_run0 : Option (Grid 12) := box27489_10_gram9_run0Rows.map Grid.ofRows
private theorem box27489_10_gram9_run0_eq : (box27489_10_gram1_right.bind (run row27489Orientation.signs 13 0x9064607240317690967043506072547143715071703171307310)) = box27489_10_gram9_run0 := by decide +kernel

private theorem box27489_10_gram9_run : box27489_10_gram1_right.bind (run row27489Orientation.signs 13 0x9064607240317690967043506072547143715071703171307310) = box27489_10_gram9_run0 :=
  box27489_10_gram9_run0_eq

def box27489_10_gram9 : Tree 12 := .close 13 0x9064607240317690967043506072547143715071703171307310
private theorem box27489_10_gram9_checked : box27489_10_gram9.checkToFrom row27489Orientation.signs (fun _ => false) box27489_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box27489_10_gram9_run (by decide +kernel)

def box27489_10_gram1 : Tree 12 := .split 13 0x5021321021303210a17571302130a287a7818271327170417621 0 7 (81521253601486) box27489_10_gram2 box27489_10_gram9
private theorem box27489_10_gram1_checked : box27489_10_gram1.checkToFrom row27489Orientation.signs (fun _ => false) box27489_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27489_10_gram1_run box27489_10_gram1_left_eq box27489_10_gram1_right_eq box27489_10_gram2_checked box27489_10_gram9_checked

private def box27489_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_10_gram0_right.bind (run row27489Orientation.signs 4 0x6094967191747641))).map Grid.toRows)
private def box27489_10_gram10_run0 : Option (Grid 12) := box27489_10_gram10_run0Rows.map Grid.ofRows
private theorem box27489_10_gram10_run0_eq : (box27489_10_gram0_right.bind (run row27489Orientation.signs 4 0x6094967191747641)) = box27489_10_gram10_run0 := by decide +kernel

private theorem box27489_10_gram10_run : box27489_10_gram0_right.bind (run row27489Orientation.signs 4 0x6094967191747641) = box27489_10_gram10_run0 :=
  box27489_10_gram10_run0_eq

private def box27489_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_10_gram10_run0 0 0 0 7 (104006014502462) false).map Grid.toRows)
private def box27489_10_gram10_left : Option (Grid 12) := box27489_10_gram10_leftRows.map Grid.ofRows
private theorem box27489_10_gram10_left_eq : splitChild? row27489Orientation.signs box27489_10_gram10_run0 0 0 0 7 (104006014502462) false = box27489_10_gram10_left := by decide +kernel

private def box27489_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_10_gram10_run0 0 0 0 7 (104006014502462) true).map Grid.toRows)
private def box27489_10_gram10_right : Option (Grid 12) := box27489_10_gram10_rightRows.map Grid.ofRows
private theorem box27489_10_gram10_right_eq : splitChild? row27489Orientation.signs box27489_10_gram10_run0 0 0 0 7 (104006014502462) true = box27489_10_gram10_right := by decide +kernel

private theorem box27489_10_gram11_run : box27489_10_gram10_left.bind (run row27489Orientation.signs 0 0x0) = box27489_10_gram10_left :=
  run_from_zero row27489Orientation.signs 0 box27489_10_gram10_left

private def box27489_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_10_gram10_left 0 0 1 7 (-72048779529701) false).map Grid.toRows)
private def box27489_10_gram11_left : Option (Grid 12) := box27489_10_gram11_leftRows.map Grid.ofRows
private theorem box27489_10_gram11_left_eq : splitChild? row27489Orientation.signs box27489_10_gram10_left 0 0 1 7 (-72048779529701) false = box27489_10_gram11_left := by decide +kernel

private def box27489_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_10_gram10_left 0 0 1 7 (-72048779529701) true).map Grid.toRows)
private def box27489_10_gram11_right : Option (Grid 12) := box27489_10_gram11_rightRows.map Grid.ofRows
private theorem box27489_10_gram11_right_eq : splitChild? row27489Orientation.signs box27489_10_gram10_left 0 0 1 7 (-72048779529701) true = box27489_10_gram11_right := by decide +kernel

private theorem box27489_10_gram12_run : box27489_10_gram11_left.bind (run row27489Orientation.signs 0 0x0) = box27489_10_gram11_left :=
  run_from_zero row27489Orientation.signs 0 box27489_10_gram11_left

private def box27489_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_10_gram11_left 0 0 0 7 (64205866683356) false).map Grid.toRows)
private def box27489_10_gram12_left : Option (Grid 12) := box27489_10_gram12_leftRows.map Grid.ofRows
private theorem box27489_10_gram12_left_eq : splitChild? row27489Orientation.signs box27489_10_gram11_left 0 0 0 7 (64205866683356) false = box27489_10_gram12_left := by decide +kernel

private def box27489_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_10_gram11_left 0 0 0 7 (64205866683356) true).map Grid.toRows)
private def box27489_10_gram12_right : Option (Grid 12) := box27489_10_gram12_rightRows.map Grid.ofRows
private theorem box27489_10_gram12_right_eq : splitChild? row27489Orientation.signs box27489_10_gram11_left 0 0 0 7 (64205866683356) true = box27489_10_gram12_right := by decide +kernel

private def box27489_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_10_gram12_left.bind (run row27489Orientation.signs 18 0x732032105073762153216021502121307320321021303210213063203210213032707310))).map Grid.toRows)
private def box27489_10_gram13_run0 : Option (Grid 12) := box27489_10_gram13_run0Rows.map Grid.ofRows
private theorem box27489_10_gram13_run0_eq : (box27489_10_gram12_left.bind (run row27489Orientation.signs 18 0x732032105073762153216021502121307320321021303210213063203210213032707310)) = box27489_10_gram13_run0 := by decide +kernel

private theorem box27489_10_gram13_run : box27489_10_gram12_left.bind (run row27489Orientation.signs 18 0x732032105073762153216021502121307320321021303210213063203210213032707310) = box27489_10_gram13_run0 :=
  box27489_10_gram13_run0_eq

private def box27489_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_10_gram13_run0 0 0 0 7 (44305792773803) false).map Grid.toRows)
private def box27489_10_gram13_left : Option (Grid 12) := box27489_10_gram13_leftRows.map Grid.ofRows
private theorem box27489_10_gram13_left_eq : splitChild? row27489Orientation.signs box27489_10_gram13_run0 0 0 0 7 (44305792773803) false = box27489_10_gram13_left := by decide +kernel

private def box27489_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_10_gram13_run0 0 0 0 7 (44305792773803) true).map Grid.toRows)
private def box27489_10_gram13_right : Option (Grid 12) := box27489_10_gram13_rightRows.map Grid.ofRows
private theorem box27489_10_gram13_right_eq : splitChild? row27489Orientation.signs box27489_10_gram13_run0 0 0 0 7 (44305792773803) true = box27489_10_gram13_right := by decide +kernel

private def box27489_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_10_gram13_left.bind (run row27489Orientation.signs 2 0x73207310))).map Grid.toRows)
private def box27489_10_gram14_run0 : Option (Grid 12) := box27489_10_gram14_run0Rows.map Grid.ofRows
private theorem box27489_10_gram14_run0_eq : (box27489_10_gram13_left.bind (run row27489Orientation.signs 2 0x73207310)) = box27489_10_gram14_run0 := by decide +kernel

private theorem box27489_10_gram14_run : box27489_10_gram13_left.bind (run row27489Orientation.signs 2 0x73207310) = box27489_10_gram14_run0 :=
  box27489_10_gram14_run0_eq

def box27489_10_gram14 : Tree 12 := .close 2 0x73207310
private theorem box27489_10_gram14_checked : box27489_10_gram14.checkToFrom row27489Orientation.signs (fun _ => false) box27489_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box27489_10_gram14_run (by decide +kernel)

private def box27489_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_10_gram13_right.bind (run row27489Orientation.signs 32 0x6593957397639653953265717641762165216321713021307320612053103210639760946174976492649653425140519541762165216321502195707350764095402130531052106394609461745471437150714071954196706370437042703270917071307310))).map Grid.toRows)
private def box27489_10_gram15_run0 : Option (Grid 12) := box27489_10_gram15_run0Rows.map Grid.ofRows
private theorem box27489_10_gram15_run0_eq : (box27489_10_gram13_right.bind (run row27489Orientation.signs 32 0x6593957397639653953265717641762165216321713021307320612053103210639760946174976492649653425140519541762165216321502195707350764095402130531052106394609461745471437150714071954196706370437042703270917071307310)) = box27489_10_gram15_run0 := by decide +kernel

private def box27489_10_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_10_gram15_run0.bind (run row27489Orientation.signs 20 0x65939573976396539532657176417621652163217130213073206120531032106397609461749764))).map Grid.toRows)
private def box27489_10_gram15_run32 : Option (Grid 12) := box27489_10_gram15_run32Rows.map Grid.ofRows
private theorem box27489_10_gram15_run32_eq : (box27489_10_gram15_run0.bind (run row27489Orientation.signs 20 0x65939573976396539532657176417621652163217130213073206120531032106397609461749764)) = box27489_10_gram15_run32 := by decide +kernel

private theorem box27489_10_gram15_run : box27489_10_gram13_right.bind (run row27489Orientation.signs 52 0x6593957397639653953265717641762165216321713021307320612053103210639760946174976492649653425140519541762165216321502195707350764095402130531052106394609461745471437150714071954196706370437042703270917071307310) = box27489_10_gram15_run32 :=
  run_from_eq row27489Orientation.signs 32 20 0x6593957397639653953265717641762165216321713021307320612053103210639760946174976492649653425140519541762165216321502195707350764095402130531052106394609461745471437150714071954196706370437042703270917071307310 box27489_10_gram15_run0_eq (box27489_10_gram15_run32_eq)

def box27489_10_gram15 : Tree 12 := .close 52 0x6593957397639653953265717641762165216321713021307320612053103210639760946174976492649653425140519541762165216321502195707350764095402130531052106394609461745471437150714071954196706370437042703270917071307310
private theorem box27489_10_gram15_checked : box27489_10_gram15.checkToFrom row27489Orientation.signs (fun _ => false) box27489_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box27489_10_gram15_run (by decide +kernel)

def box27489_10_gram13 : Tree 12 := .split 18 0x732032105073762153216021502121307320321021303210213063203210213032707310 0 7 (44305792773803) box27489_10_gram14 box27489_10_gram15
private theorem box27489_10_gram13_checked : box27489_10_gram13.checkToFrom row27489Orientation.signs (fun _ => false) box27489_10_gram12_left = true :=
  Tree.checkToFrom_split_eq box27489_10_gram13_run box27489_10_gram13_left_eq box27489_10_gram13_right_eq box27489_10_gram14_checked box27489_10_gram15_checked

private theorem box27489_10_gram16_run : box27489_10_gram12_right.bind (run row27489Orientation.signs 0 0x0) = box27489_10_gram12_right :=
  run_from_zero row27489Orientation.signs 0 box27489_10_gram12_right

private def box27489_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_10_gram12_right 0 0 1 7 (-93774079094381) false).map Grid.toRows)
private def box27489_10_gram16_left : Option (Grid 12) := box27489_10_gram16_leftRows.map Grid.ofRows
private theorem box27489_10_gram16_left_eq : splitChild? row27489Orientation.signs box27489_10_gram12_right 0 0 1 7 (-93774079094381) false = box27489_10_gram16_left := by decide +kernel

private def box27489_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_10_gram12_right 0 0 1 7 (-93774079094381) true).map Grid.toRows)
private def box27489_10_gram16_right : Option (Grid 12) := box27489_10_gram16_rightRows.map Grid.ofRows
private theorem box27489_10_gram16_right_eq : splitChild? row27489Orientation.signs box27489_10_gram12_right 0 0 1 7 (-93774079094381) true = box27489_10_gram16_right := by decide +kernel

private def box27489_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_10_gram16_left.bind (run row27489Orientation.signs 31 0x9253954132109174976492649670216076204276607270627640954076206094607250219670216076407620609496707620609495419670607254717621))).map Grid.toRows)
private def box27489_10_gram17_run0 : Option (Grid 12) := box27489_10_gram17_run0Rows.map Grid.ofRows
private theorem box27489_10_gram17_run0_eq : (box27489_10_gram16_left.bind (run row27489Orientation.signs 31 0x9253954132109174976492649670216076204276607270627640954076206094607250219670216076407620609496707620609495419670607254717621)) = box27489_10_gram17_run0 := by decide +kernel

private theorem box27489_10_gram17_run : box27489_10_gram16_left.bind (run row27489Orientation.signs 31 0x9253954132109174976492649670216076204276607270627640954076206094607250219670216076407620609496707620609495419670607254717621) = box27489_10_gram17_run0 :=
  box27489_10_gram17_run0_eq

private def box27489_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_10_gram17_run0 0 0 0 7 (83786898516406) false).map Grid.toRows)
private def box27489_10_gram17_left : Option (Grid 12) := box27489_10_gram17_leftRows.map Grid.ofRows
private theorem box27489_10_gram17_left_eq : splitChild? row27489Orientation.signs box27489_10_gram17_run0 0 0 0 7 (83786898516406) false = box27489_10_gram17_left := by decide +kernel

private def box27489_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_10_gram17_run0 0 0 0 7 (83786898516406) true).map Grid.toRows)
private def box27489_10_gram17_right : Option (Grid 12) := box27489_10_gram17_rightRows.map Grid.ofRows
private theorem box27489_10_gram17_right_eq : splitChild? row27489Orientation.signs box27489_10_gram17_run0 0 0 0 7 (83786898516406) true = box27489_10_gram17_right := by decide +kernel

private theorem box27489_10_gram18_run : box27489_10_gram17_left.bind (run row27489Orientation.signs 0 0x0) = box27489_10_gram17_left :=
  run_from_zero row27489Orientation.signs 0 box27489_10_gram17_left

private def box27489_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_10_gram17_left 0 0 1 7 (-104636728876721) false).map Grid.toRows)
private def box27489_10_gram18_left : Option (Grid 12) := box27489_10_gram18_leftRows.map Grid.ofRows
private theorem box27489_10_gram18_left_eq : splitChild? row27489Orientation.signs box27489_10_gram17_left 0 0 1 7 (-104636728876721) false = box27489_10_gram18_left := by decide +kernel

private def box27489_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_10_gram17_left 0 0 1 7 (-104636728876721) true).map Grid.toRows)
private def box27489_10_gram18_right : Option (Grid 12) := box27489_10_gram18_rightRows.map Grid.ofRows
private theorem box27489_10_gram18_right_eq : splitChild? row27489Orientation.signs box27489_10_gram17_left 0 0 1 7 (-104636728876721) true = box27489_10_gram18_right := by decide +kernel

private def box27489_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_10_gram18_left.bind (run row27489Orientation.signs 9 0x709660727690967060727640762060944071))).map Grid.toRows)
private def box27489_10_gram19_run0 : Option (Grid 12) := box27489_10_gram19_run0Rows.map Grid.ofRows
private theorem box27489_10_gram19_run0_eq : (box27489_10_gram18_left.bind (run row27489Orientation.signs 9 0x709660727690967060727640762060944071)) = box27489_10_gram19_run0 := by decide +kernel

private theorem box27489_10_gram19_run : box27489_10_gram18_left.bind (run row27489Orientation.signs 9 0x709660727690967060727640762060944071) = box27489_10_gram19_run0 :=
  box27489_10_gram19_run0_eq

def box27489_10_gram19 : Tree 12 := .close 9 0x709660727690967060727640762060944071
private theorem box27489_10_gram19_checked : box27489_10_gram19.checkToFrom row27489Orientation.signs (fun _ => false) box27489_10_gram18_left = true :=
  Tree.checkToFrom_close_eq box27489_10_gram19_run (by decide +kernel)

private def box27489_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_10_gram18_right.bind (run row27489Orientation.signs 6 0x709660727640762060944071))).map Grid.toRows)
private def box27489_10_gram20_run0 : Option (Grid 12) := box27489_10_gram20_run0Rows.map Grid.ofRows
private theorem box27489_10_gram20_run0_eq : (box27489_10_gram18_right.bind (run row27489Orientation.signs 6 0x709660727640762060944071)) = box27489_10_gram20_run0 := by decide +kernel

private theorem box27489_10_gram20_run : box27489_10_gram18_right.bind (run row27489Orientation.signs 6 0x709660727640762060944071) = box27489_10_gram20_run0 :=
  box27489_10_gram20_run0_eq

def box27489_10_gram20 : Tree 12 := .close 6 0x709660727640762060944071
private theorem box27489_10_gram20_checked : box27489_10_gram20.checkToFrom row27489Orientation.signs (fun _ => false) box27489_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box27489_10_gram20_run (by decide +kernel)

def box27489_10_gram18 : Tree 12 := .split 0 0x0 1 7 (-104636728876721) box27489_10_gram19 box27489_10_gram20
private theorem box27489_10_gram18_checked : box27489_10_gram18.checkToFrom row27489Orientation.signs (fun _ => false) box27489_10_gram17_left = true :=
  Tree.checkToFrom_split_eq box27489_10_gram18_run box27489_10_gram18_left_eq box27489_10_gram18_right_eq box27489_10_gram19_checked box27489_10_gram20_checked

private def box27489_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_10_gram17_right.bind (run row27489Orientation.signs 6 0x967496729762927076407620))).map Grid.toRows)
private def box27489_10_gram21_run0 : Option (Grid 12) := box27489_10_gram21_run0Rows.map Grid.ofRows
private theorem box27489_10_gram21_run0_eq : (box27489_10_gram17_right.bind (run row27489Orientation.signs 6 0x967496729762927076407620)) = box27489_10_gram21_run0 := by decide +kernel

private theorem box27489_10_gram21_run : box27489_10_gram17_right.bind (run row27489Orientation.signs 6 0x967496729762927076407620) = box27489_10_gram21_run0 :=
  box27489_10_gram21_run0_eq

def box27489_10_gram21 : Tree 12 := .close 6 0x967496729762927076407620
private theorem box27489_10_gram21_checked : box27489_10_gram21.checkToFrom row27489Orientation.signs (fun _ => false) box27489_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box27489_10_gram21_run (by decide +kernel)

def box27489_10_gram17 : Tree 12 := .split 31 0x9253954132109174976492649670216076204276607270627640954076206094607250219670216076407620609496707620609495419670607254717621 0 7 (83786898516406) box27489_10_gram18 box27489_10_gram21
private theorem box27489_10_gram17_checked : box27489_10_gram17.checkToFrom row27489Orientation.signs (fun _ => false) box27489_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box27489_10_gram17_run box27489_10_gram17_left_eq box27489_10_gram17_right_eq box27489_10_gram18_checked box27489_10_gram21_checked

private def box27489_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_10_gram16_right.bind (run row27489Orientation.signs 23 0x97649264607270627641967042766174976476206072706276416174967076206094967076206094607296717641))).map Grid.toRows)
private def box27489_10_gram22_run0 : Option (Grid 12) := box27489_10_gram22_run0Rows.map Grid.ofRows
private theorem box27489_10_gram22_run0_eq : (box27489_10_gram16_right.bind (run row27489Orientation.signs 23 0x97649264607270627641967042766174976476206072706276416174967076206094967076206094607296717641)) = box27489_10_gram22_run0 := by decide +kernel

private theorem box27489_10_gram22_run : box27489_10_gram16_right.bind (run row27489Orientation.signs 23 0x97649264607270627641967042766174976476206072706276416174967076206094967076206094607296717641) = box27489_10_gram22_run0 :=
  box27489_10_gram22_run0_eq

private def box27489_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_10_gram22_run0 0 0 0 7 (81743767289501) false).map Grid.toRows)
private def box27489_10_gram22_left : Option (Grid 12) := box27489_10_gram22_leftRows.map Grid.ofRows
private theorem box27489_10_gram22_left_eq : splitChild? row27489Orientation.signs box27489_10_gram22_run0 0 0 0 7 (81743767289501) false = box27489_10_gram22_left := by decide +kernel

private def box27489_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_10_gram22_run0 0 0 0 7 (81743767289501) true).map Grid.toRows)
private def box27489_10_gram22_right : Option (Grid 12) := box27489_10_gram22_rightRows.map Grid.ofRows
private theorem box27489_10_gram22_right_eq : splitChild? row27489Orientation.signs box27489_10_gram22_run0 0 0 0 7 (81743767289501) true = box27489_10_gram22_right := by decide +kernel

private def box27489_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_10_gram22_left.bind (run row27489Orientation.signs 16 0x9762769096709270976076209076609497649264906460724071769096707620))).map Grid.toRows)
private def box27489_10_gram23_run0 : Option (Grid 12) := box27489_10_gram23_run0Rows.map Grid.ofRows
private theorem box27489_10_gram23_run0_eq : (box27489_10_gram22_left.bind (run row27489Orientation.signs 16 0x9762769096709270976076209076609497649264906460724071769096707620)) = box27489_10_gram23_run0 := by decide +kernel

private theorem box27489_10_gram23_run : box27489_10_gram22_left.bind (run row27489Orientation.signs 16 0x9762769096709270976076209076609497649264906460724071769096707620) = box27489_10_gram23_run0 :=
  box27489_10_gram23_run0_eq

def box27489_10_gram23 : Tree 12 := .close 16 0x9762769096709270976076209076609497649264906460724071769096707620
private theorem box27489_10_gram23_checked : box27489_10_gram23.checkToFrom row27489Orientation.signs (fun _ => false) box27489_10_gram22_left = true :=
  Tree.checkToFrom_close_eq box27489_10_gram23_run (by decide +kernel)

private def box27489_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_10_gram22_right.bind (run row27489Orientation.signs 5 0x97629270976076407620))).map Grid.toRows)
private def box27489_10_gram24_run0 : Option (Grid 12) := box27489_10_gram24_run0Rows.map Grid.ofRows
private theorem box27489_10_gram24_run0_eq : (box27489_10_gram22_right.bind (run row27489Orientation.signs 5 0x97629270976076407620)) = box27489_10_gram24_run0 := by decide +kernel

private theorem box27489_10_gram24_run : box27489_10_gram22_right.bind (run row27489Orientation.signs 5 0x97629270976076407620) = box27489_10_gram24_run0 :=
  box27489_10_gram24_run0_eq

def box27489_10_gram24 : Tree 12 := .close 5 0x97629270976076407620
private theorem box27489_10_gram24_checked : box27489_10_gram24.checkToFrom row27489Orientation.signs (fun _ => false) box27489_10_gram22_right = true :=
  Tree.checkToFrom_close_eq box27489_10_gram24_run (by decide +kernel)

def box27489_10_gram22 : Tree 12 := .split 23 0x97649264607270627641967042766174976476206072706276416174967076206094967076206094607296717641 0 7 (81743767289501) box27489_10_gram23 box27489_10_gram24
private theorem box27489_10_gram22_checked : box27489_10_gram22.checkToFrom row27489Orientation.signs (fun _ => false) box27489_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box27489_10_gram22_run box27489_10_gram22_left_eq box27489_10_gram22_right_eq box27489_10_gram23_checked box27489_10_gram24_checked

def box27489_10_gram16 : Tree 12 := .split 0 0x0 1 7 (-93774079094381) box27489_10_gram17 box27489_10_gram22
private theorem box27489_10_gram16_checked : box27489_10_gram16.checkToFrom row27489Orientation.signs (fun _ => false) box27489_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box27489_10_gram16_run box27489_10_gram16_left_eq box27489_10_gram16_right_eq box27489_10_gram17_checked box27489_10_gram22_checked

def box27489_10_gram12 : Tree 12 := .split 0 0x0 0 7 (64205866683356) box27489_10_gram13 box27489_10_gram16
private theorem box27489_10_gram12_checked : box27489_10_gram12.checkToFrom row27489Orientation.signs (fun _ => false) box27489_10_gram11_left = true :=
  Tree.checkToFrom_split_eq box27489_10_gram12_run box27489_10_gram12_left_eq box27489_10_gram12_right_eq box27489_10_gram13_checked box27489_10_gram16_checked

private def box27489_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_10_gram11_right.bind (run row27489Orientation.signs 17 0x32102176617476212130327073103210706276412160609471549671547176419170))).map Grid.toRows)
private def box27489_10_gram25_run0 : Option (Grid 12) := box27489_10_gram25_run0Rows.map Grid.ofRows
private theorem box27489_10_gram25_run0_eq : (box27489_10_gram11_right.bind (run row27489Orientation.signs 17 0x32102176617476212130327073103210706276412160609471549671547176419170)) = box27489_10_gram25_run0 := by decide +kernel

private theorem box27489_10_gram25_run : box27489_10_gram11_right.bind (run row27489Orientation.signs 17 0x32102176617476212130327073103210706276412160609471549671547176419170) = box27489_10_gram25_run0 :=
  box27489_10_gram25_run0_eq

def box27489_10_gram25 : Tree 12 := .close 17 0x32102176617476212130327073103210706276412160609471549671547176419170
private theorem box27489_10_gram25_checked : box27489_10_gram25.checkToFrom row27489Orientation.signs (fun _ => false) box27489_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box27489_10_gram25_run (by decide +kernel)

def box27489_10_gram11 : Tree 12 := .split 0 0x0 1 7 (-72048779529701) box27489_10_gram12 box27489_10_gram25
private theorem box27489_10_gram11_checked : box27489_10_gram11.checkToFrom row27489Orientation.signs (fun _ => false) box27489_10_gram10_left = true :=
  Tree.checkToFrom_split_eq box27489_10_gram11_run box27489_10_gram11_left_eq box27489_10_gram11_right_eq box27489_10_gram12_checked box27489_10_gram25_checked

private def box27489_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_10_gram10_right.bind (run row27489Orientation.signs 8 0x90646072769096707620607270627640))).map Grid.toRows)
private def box27489_10_gram26_run0 : Option (Grid 12) := box27489_10_gram26_run0Rows.map Grid.ofRows
private theorem box27489_10_gram26_run0_eq : (box27489_10_gram10_right.bind (run row27489Orientation.signs 8 0x90646072769096707620607270627640)) = box27489_10_gram26_run0 := by decide +kernel

private theorem box27489_10_gram26_run : box27489_10_gram10_right.bind (run row27489Orientation.signs 8 0x90646072769096707620607270627640) = box27489_10_gram26_run0 :=
  box27489_10_gram26_run0_eq

def box27489_10_gram26 : Tree 12 := .close 8 0x90646072769096707620607270627640
private theorem box27489_10_gram26_checked : box27489_10_gram26.checkToFrom row27489Orientation.signs (fun _ => false) box27489_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box27489_10_gram26_run (by decide +kernel)

def box27489_10_gram10 : Tree 12 := .split 4 0x6094967191747641 0 7 (104006014502462) box27489_10_gram11 box27489_10_gram26
private theorem box27489_10_gram10_checked : box27489_10_gram10.checkToFrom row27489Orientation.signs (fun _ => false) box27489_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27489_10_gram10_run box27489_10_gram10_left_eq box27489_10_gram10_right_eq box27489_10_gram11_checked box27489_10_gram26_checked

def box27489_10_gram0 : Tree 12 := .split 0 0x0 1 7 (-115499378659060) box27489_10_gram1 box27489_10_gram10
private theorem box27489_10_gram0_checked : box27489_10_gram0.checkToFrom row27489Orientation.signs (fun _ => false) box27489_10_start = true :=
  Tree.checkToFrom_split_eq box27489_10_gram0_run box27489_10_gram0_left_eq box27489_10_gram0_right_eq box27489_10_gram1_checked box27489_10_gram10_checked

def box27489_10 : CoherenceTree 12 := .box box27489_10_gram0

theorem box27489_10_checked : box27489_10.withAngles row27489Pattern row27489Orientation.signs row27489Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27489Pattern) (s := row27489Orientation.signs) (cuts := row27489Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27489_10_gram0)
    box27489_10_start_eq box27489_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
