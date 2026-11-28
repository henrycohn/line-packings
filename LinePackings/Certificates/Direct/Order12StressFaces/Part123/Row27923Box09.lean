module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27923 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27923_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27923Pattern row27923Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box27923_9_start : Option (Grid 12) := box27923_9_startRows.map Grid.ofRows
private theorem box27923_9_start_eq : (some (angleStart row27923Pattern row27923Cuts (207112806300908, 207482242207841))) = box27923_9_start := by decide +kernel

private def box27923_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_9_start.bind (run row27923Orientation.signs 3 0x7190b1527052))).map Grid.toRows)
private def box27923_9_gram0_run0 : Option (Grid 12) := box27923_9_gram0_run0Rows.map Grid.ofRows
private theorem box27923_9_gram0_run0_eq : (box27923_9_start.bind (run row27923Orientation.signs 3 0x7190b1527052)) = box27923_9_gram0_run0 := by decide +kernel

private theorem box27923_9_gram0_run : box27923_9_start.bind (run row27923Orientation.signs 3 0x7190b1527052) = box27923_9_gram0_run0 :=
  box27923_9_gram0_run0_eq

private def box27923_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_9_gram0_run0 0 0 1 7 (-113767168325733) false).map Grid.toRows)
private def box27923_9_gram0_left : Option (Grid 12) := box27923_9_gram0_leftRows.map Grid.ofRows
private theorem box27923_9_gram0_left_eq : splitChild? row27923Orientation.signs box27923_9_gram0_run0 0 0 1 7 (-113767168325733) false = box27923_9_gram0_left := by decide +kernel

private def box27923_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_9_gram0_run0 0 0 1 7 (-113767168325733) true).map Grid.toRows)
private def box27923_9_gram0_right : Option (Grid 12) := box27923_9_gram0_rightRows.map Grid.ofRows
private theorem box27923_9_gram0_right_eq : splitChild? row27923Orientation.signs box27923_9_gram0_run0 0 0 1 7 (-113767168325733) true = box27923_9_gram0_right := by decide +kernel

private def box27923_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_9_gram0_left.bind (run row27923Orientation.signs 23 0xb83232b1b281b231b32121303210b17521b3b283b15232b1b231b3212130321032b8b28771b521b5b175b7818271))).map Grid.toRows)
private def box27923_9_gram1_run0 : Option (Grid 12) := box27923_9_gram1_run0Rows.map Grid.ofRows
private theorem box27923_9_gram1_run0_eq : (box27923_9_gram0_left.bind (run row27923Orientation.signs 23 0xb83232b1b281b231b32121303210b17521b3b283b15232b1b231b3212130321032b8b28771b521b5b175b7818271)) = box27923_9_gram1_run0 := by decide +kernel

private theorem box27923_9_gram1_run : box27923_9_gram0_left.bind (run row27923Orientation.signs 23 0xb83232b1b281b231b32121303210b17521b3b283b15232b1b231b3212130321032b8b28771b521b5b175b7818271) = box27923_9_gram1_run0 :=
  box27923_9_gram1_run0_eq

def box27923_9_gram1 : Tree 12 := .close 23 0xb83232b1b281b231b32121303210b17521b3b283b15232b1b231b3212130321032b8b28771b521b5b175b7818271
private theorem box27923_9_gram1_checked : box27923_9_gram1.checkToFrom row27923Orientation.signs (fun _ => false) box27923_9_gram0_left = true :=
  Tree.checkToFrom_close_eq box27923_9_gram1_run (by decide +kernel)

private theorem box27923_9_gram2_run : box27923_9_gram0_right.bind (run row27923Orientation.signs 0 0x0) = box27923_9_gram0_right :=
  run_from_zero row27923Orientation.signs 0 box27923_9_gram0_right

private def box27923_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_9_gram0_right 0 0 3 7 (117528569079968) false).map Grid.toRows)
private def box27923_9_gram2_left : Option (Grid 12) := box27923_9_gram2_leftRows.map Grid.ofRows
private theorem box27923_9_gram2_left_eq : splitChild? row27923Orientation.signs box27923_9_gram0_right 0 0 3 7 (117528569079968) false = box27923_9_gram2_left := by decide +kernel

private def box27923_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_9_gram0_right 0 0 3 7 (117528569079968) true).map Grid.toRows)
private def box27923_9_gram2_right : Option (Grid 12) := box27923_9_gram2_rightRows.map Grid.ofRows
private theorem box27923_9_gram2_right_eq : splitChild? row27923Orientation.signs box27923_9_gram0_right 0 0 3 7 (117528569079968) true = box27923_9_gram2_right := by decide +kernel

private theorem box27923_9_gram3_run : box27923_9_gram2_left.bind (run row27923Orientation.signs 0 0x0) = box27923_9_gram2_left :=
  run_from_zero row27923Orientation.signs 0 box27923_9_gram2_left

private def box27923_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_9_gram2_left 0 0 1 7 (-68542287593824) false).map Grid.toRows)
private def box27923_9_gram3_left : Option (Grid 12) := box27923_9_gram3_leftRows.map Grid.ofRows
private theorem box27923_9_gram3_left_eq : splitChild? row27923Orientation.signs box27923_9_gram2_left 0 0 1 7 (-68542287593824) false = box27923_9_gram3_left := by decide +kernel

private def box27923_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_9_gram2_left 0 0 1 7 (-68542287593824) true).map Grid.toRows)
private def box27923_9_gram3_right : Option (Grid 12) := box27923_9_gram3_rightRows.map Grid.ofRows
private theorem box27923_9_gram3_right_eq : splitChild? row27923Orientation.signs box27923_9_gram2_left 0 0 1 7 (-68542287593824) true = box27923_9_gram3_right := by decide +kernel

private theorem box27923_9_gram4_run : box27923_9_gram3_left.bind (run row27923Orientation.signs 0 0x0) = box27923_9_gram3_left :=
  run_from_zero row27923Orientation.signs 0 box27923_9_gram3_left

private def box27923_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_9_gram3_left 0 0 3 7 (72551732516032) false).map Grid.toRows)
private def box27923_9_gram4_left : Option (Grid 12) := box27923_9_gram4_leftRows.map Grid.ofRows
private theorem box27923_9_gram4_left_eq : splitChild? row27923Orientation.signs box27923_9_gram3_left 0 0 3 7 (72551732516032) false = box27923_9_gram4_left := by decide +kernel

private def box27923_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_9_gram3_left 0 0 3 7 (72551732516032) true).map Grid.toRows)
private def box27923_9_gram4_right : Option (Grid 12) := box27923_9_gram4_rightRows.map Grid.ofRows
private theorem box27923_9_gram4_right_eq : splitChild? row27923Orientation.signs box27923_9_gram3_left 0 0 3 7 (72551732516032) true = box27923_9_gram4_right := by decide +kernel

private def box27923_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_9_gram4_left.bind (run row27923Orientation.signs 12 0xb783b731b38771b5b175b783b17373b8b38773b5b783b753))).map Grid.toRows)
private def box27923_9_gram5_run0 : Option (Grid 12) := box27923_9_gram5_run0Rows.map Grid.ofRows
private theorem box27923_9_gram5_run0_eq : (box27923_9_gram4_left.bind (run row27923Orientation.signs 12 0xb783b731b38771b5b175b783b17373b8b38773b5b783b753)) = box27923_9_gram5_run0 := by decide +kernel

private theorem box27923_9_gram5_run : box27923_9_gram4_left.bind (run row27923Orientation.signs 12 0xb783b731b38771b5b175b783b17373b8b38773b5b783b753) = box27923_9_gram5_run0 :=
  box27923_9_gram5_run0_eq

def box27923_9_gram5 : Tree 12 := .close 12 0xb783b731b38771b5b175b783b17373b8b38773b5b783b753
private theorem box27923_9_gram5_checked : box27923_9_gram5.checkToFrom row27923Orientation.signs (fun _ => false) box27923_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box27923_9_gram5_run (by decide +kernel)

private def box27923_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_9_gram4_right.bind (run row27923Orientation.signs 5 0x32102130321021303271))).map Grid.toRows)
private def box27923_9_gram6_run0 : Option (Grid 12) := box27923_9_gram6_run0Rows.map Grid.ofRows
private theorem box27923_9_gram6_run0_eq : (box27923_9_gram4_right.bind (run row27923Orientation.signs 5 0x32102130321021303271)) = box27923_9_gram6_run0 := by decide +kernel

private theorem box27923_9_gram6_run : box27923_9_gram4_right.bind (run row27923Orientation.signs 5 0x32102130321021303271) = box27923_9_gram6_run0 :=
  box27923_9_gram6_run0_eq

private def box27923_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_9_gram6_run0 0 0 1 7 (-91154727959779) false).map Grid.toRows)
private def box27923_9_gram6_left : Option (Grid 12) := box27923_9_gram6_leftRows.map Grid.ofRows
private theorem box27923_9_gram6_left_eq : splitChild? row27923Orientation.signs box27923_9_gram6_run0 0 0 1 7 (-91154727959779) false = box27923_9_gram6_left := by decide +kernel

private def box27923_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_9_gram6_run0 0 0 1 7 (-91154727959779) true).map Grid.toRows)
private def box27923_9_gram6_right : Option (Grid 12) := box27923_9_gram6_rightRows.map Grid.ofRows
private theorem box27923_9_gram6_right_eq : splitChild? row27923Orientation.signs box27923_9_gram6_run0 0 0 1 7 (-91154727959779) true = box27923_9_gram6_right := by decide +kernel

private def box27923_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_9_gram6_left.bind (run row27923Orientation.signs 20 0x70328521532132108273213032105021213032102130321021303210213032102173547182713271))).map Grid.toRows)
private def box27923_9_gram7_run0 : Option (Grid 12) := box27923_9_gram7_run0Rows.map Grid.ofRows
private theorem box27923_9_gram7_run0_eq : (box27923_9_gram6_left.bind (run row27923Orientation.signs 20 0x70328521532132108273213032105021213032102130321021303210213032102173547182713271)) = box27923_9_gram7_run0 := by decide +kernel

private theorem box27923_9_gram7_run : box27923_9_gram6_left.bind (run row27923Orientation.signs 20 0x70328521532132108273213032105021213032102130321021303210213032102173547182713271) = box27923_9_gram7_run0 :=
  box27923_9_gram7_run0_eq

private def box27923_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_9_gram7_run0 0 0 3 7 (95040150798000) false).map Grid.toRows)
private def box27923_9_gram7_left : Option (Grid 12) := box27923_9_gram7_leftRows.map Grid.ofRows
private theorem box27923_9_gram7_left_eq : splitChild? row27923Orientation.signs box27923_9_gram7_run0 0 0 3 7 (95040150798000) false = box27923_9_gram7_left := by decide +kernel

private def box27923_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_9_gram7_run0 0 0 3 7 (95040150798000) true).map Grid.toRows)
private def box27923_9_gram7_right : Option (Grid 12) := box27923_9_gram7_rightRows.map Grid.ofRows
private theorem box27923_9_gram7_right_eq : splitChild? row27923Orientation.signs box27923_9_gram7_run0 0 0 3 7 (95040150798000) true = box27923_9_gram7_right := by decide +kernel

private def box27923_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_9_gram7_left.bind (run row27923Orientation.signs 16 0x65b29172b152b231b398b175b783b283b9739273b398b78397839283b973b753))).map Grid.toRows)
private def box27923_9_gram8_run0 : Option (Grid 12) := box27923_9_gram8_run0Rows.map Grid.ofRows
private theorem box27923_9_gram8_run0_eq : (box27923_9_gram7_left.bind (run row27923Orientation.signs 16 0x65b29172b152b231b398b175b783b283b9739273b398b78397839283b973b753)) = box27923_9_gram8_run0 := by decide +kernel

private theorem box27923_9_gram8_run : box27923_9_gram7_left.bind (run row27923Orientation.signs 16 0x65b29172b152b231b398b175b783b283b9739273b398b78397839283b973b753) = box27923_9_gram8_run0 :=
  box27923_9_gram8_run0_eq

private def box27923_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_9_gram8_run0 0 0 1 7 (-102460948142756) false).map Grid.toRows)
private def box27923_9_gram8_left : Option (Grid 12) := box27923_9_gram8_leftRows.map Grid.ofRows
private theorem box27923_9_gram8_left_eq : splitChild? row27923Orientation.signs box27923_9_gram8_run0 0 0 1 7 (-102460948142756) false = box27923_9_gram8_left := by decide +kernel

private def box27923_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_9_gram8_run0 0 0 1 7 (-102460948142756) true).map Grid.toRows)
private def box27923_9_gram8_right : Option (Grid 12) := box27923_9_gram8_rightRows.map Grid.ofRows
private theorem box27923_9_gram8_right_eq : splitChild? row27923Orientation.signs box27923_9_gram8_run0 0 0 1 7 (-102460948142756) true = box27923_9_gram8_right := by decide +kernel

private def box27923_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_9_gram8_left.bind (run row27923Orientation.signs 32 0x906596a495b365b394b364b3b483957390739653b45395b265b263b260b2b982635270325271b051b2317031b3217321532150219470435021306320321095b8b475b175b2839283217390735043b152605270325032b78154714371827152713271b23170314350))).map Grid.toRows)
private def box27923_9_gram9_run0 : Option (Grid 12) := box27923_9_gram9_run0Rows.map Grid.ofRows
private theorem box27923_9_gram9_run0_eq : (box27923_9_gram8_left.bind (run row27923Orientation.signs 32 0x906596a495b365b394b364b3b483957390739653b45395b265b263b260b2b982635270325271b051b2317031b3217321532150219470435021306320321095b8b475b175b2839283217390735043b152605270325032b78154714371827152713271b23170314350)) = box27923_9_gram9_run0 := by decide +kernel

private def box27923_9_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_9_gram9_run0.bind (run row27923Orientation.signs 20 0x906596a495b365b394b364b3b483957390739653b45395b265b263b260b2b982635270325271b051))).map Grid.toRows)
private def box27923_9_gram9_run32 : Option (Grid 12) := box27923_9_gram9_run32Rows.map Grid.ofRows
private theorem box27923_9_gram9_run32_eq : (box27923_9_gram9_run0.bind (run row27923Orientation.signs 20 0x906596a495b365b394b364b3b483957390739653b45395b265b263b260b2b982635270325271b051)) = box27923_9_gram9_run32 := by decide +kernel

private theorem box27923_9_gram9_run : box27923_9_gram8_left.bind (run row27923Orientation.signs 52 0x906596a495b365b394b364b3b483957390739653b45395b265b263b260b2b982635270325271b051b2317031b3217321532150219470435021306320321095b8b475b175b2839283217390735043b152605270325032b78154714371827152713271b23170314350) = box27923_9_gram9_run32 :=
  run_from_eq row27923Orientation.signs 32 20 0x906596a495b365b394b364b3b483957390739653b45395b265b263b260b2b982635270325271b051b2317031b3217321532150219470435021306320321095b8b475b175b2839283217390735043b152605270325032b78154714371827152713271b23170314350 box27923_9_gram9_run0_eq (box27923_9_gram9_run32_eq)

def box27923_9_gram9 : Tree 12 := .close 52 0x906596a495b365b394b364b3b483957390739653b45395b265b263b260b2b982635270325271b051b2317031b3217321532150219470435021306320321095b8b475b175b2839283217390735043b152605270325032b78154714371827152713271b23170314350
private theorem box27923_9_gram9_checked : box27923_9_gram9.checkToFrom row27923Orientation.signs (fun _ => false) box27923_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box27923_9_gram9_run (by decide +kernel)

private def box27923_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_9_gram8_right.bind (run row27923Orientation.signs 32 0x635465b3635252715321213064a994b8329792b694a6b2966395b475926596a465b364b3b783b97396526352b23164a994a6b17565b364b396526352b15264a994b8b39892b6b47565b3b783b97396526352b2319650b39892b6b17565b3b783b9736352b152b2319650b3986095b17565b3b9736352b152b39865b3b783b9736352b39865b3b783b9736352b398509765b3b9736320b78360528471b23195b8b3985097b973957385738173b7538571534195b8b3988193b97385739173907363528571547153714371527170314350))).map Grid.toRows)
private def box27923_9_gram10_run0 : Option (Grid 12) := box27923_9_gram10_run0Rows.map Grid.ofRows
private theorem box27923_9_gram10_run0_eq : (box27923_9_gram8_right.bind (run row27923Orientation.signs 32 0x635465b3635252715321213064a994b8329792b694a6b2966395b475926596a465b364b3b783b97396526352b23164a994a6b17565b364b396526352b15264a994b8b39892b6b47565b3b783b97396526352b2319650b39892b6b17565b3b783b9736352b152b2319650b3986095b17565b3b9736352b152b39865b3b783b9736352b39865b3b783b9736352b398509765b3b9736320b78360528471b23195b8b3985097b973957385738173b7538571534195b8b3988193b97385739173907363528571547153714371527170314350)) = box27923_9_gram10_run0 := by decide +kernel

private def box27923_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_9_gram10_run0.bind (run row27923Orientation.signs 32 0x635465b3635252715321213064a994b8329792b694a6b2966395b475926596a465b364b3b783b97396526352b23164a994a6b17565b364b396526352b15264a994b8b39892b6b47565b3b783b97396526352b2319650b39892b6b17565b3b783b9736352b152b2319650b3986095b17565b3b9736352b152b39865b3b783b9736352b39865b3b783b9736352b3985097))).map Grid.toRows)
private def box27923_9_gram10_run32 : Option (Grid 12) := box27923_9_gram10_run32Rows.map Grid.ofRows
private theorem box27923_9_gram10_run32_eq : (box27923_9_gram10_run0.bind (run row27923Orientation.signs 32 0x635465b3635252715321213064a994b8329792b694a6b2966395b475926596a465b364b3b783b97396526352b23164a994a6b17565b364b396526352b15264a994b8b39892b6b47565b3b783b97396526352b2319650b39892b6b17565b3b783b9736352b152b2319650b3986095b17565b3b9736352b152b39865b3b783b9736352b39865b3b783b9736352b3985097)) = box27923_9_gram10_run32 := by decide +kernel

private def box27923_9_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_9_gram10_run32.bind (run row27923Orientation.signs 32 0x635465b3635252715321213064a994b8329792b694a6b2966395b475926596a465b364b3b783b97396526352b23164a994a6b17565b364b396526352b15264a994b8b39892b6b47565b3b783b9739652))).map Grid.toRows)
private def box27923_9_gram10_run64 : Option (Grid 12) := box27923_9_gram10_run64Rows.map Grid.ofRows
private theorem box27923_9_gram10_run64_eq : (box27923_9_gram10_run32.bind (run row27923Orientation.signs 32 0x635465b3635252715321213064a994b8329792b694a6b2966395b475926596a465b364b3b783b97396526352b23164a994a6b17565b364b396526352b15264a994b8b39892b6b47565b3b783b9739652)) = box27923_9_gram10_run64 := by decide +kernel

private def box27923_9_gram10_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_9_gram10_run64.bind (run row27923Orientation.signs 8 0x635465b3635252715321213064a994b8))).map Grid.toRows)
private def box27923_9_gram10_run96 : Option (Grid 12) := box27923_9_gram10_run96Rows.map Grid.ofRows
private theorem box27923_9_gram10_run96_eq : (box27923_9_gram10_run64.bind (run row27923Orientation.signs 8 0x635465b3635252715321213064a994b8)) = box27923_9_gram10_run96 := by decide +kernel

private theorem box27923_9_gram10_run : box27923_9_gram8_right.bind (run row27923Orientation.signs 104 0x635465b3635252715321213064a994b8329792b694a6b2966395b475926596a465b364b3b783b97396526352b23164a994a6b17565b364b396526352b15264a994b8b39892b6b47565b3b783b97396526352b2319650b39892b6b17565b3b783b9736352b152b2319650b3986095b17565b3b9736352b152b39865b3b783b9736352b39865b3b783b9736352b398509765b3b9736320b78360528471b23195b8b3985097b973957385738173b7538571534195b8b3988193b97385739173907363528571547153714371527170314350) = box27923_9_gram10_run96 :=
  run_from_eq row27923Orientation.signs 32 72 0x635465b3635252715321213064a994b8329792b694a6b2966395b475926596a465b364b3b783b97396526352b23164a994a6b17565b364b396526352b15264a994b8b39892b6b47565b3b783b97396526352b2319650b39892b6b17565b3b783b9736352b152b2319650b3986095b17565b3b9736352b152b39865b3b783b9736352b39865b3b783b9736352b398509765b3b9736320b78360528471b23195b8b3985097b973957385738173b7538571534195b8b3988193b97385739173907363528571547153714371527170314350 box27923_9_gram10_run0_eq (run_from_eq row27923Orientation.signs 32 40 0x635465b3635252715321213064a994b8329792b694a6b2966395b475926596a465b364b3b783b97396526352b23164a994a6b17565b364b396526352b15264a994b8b39892b6b47565b3b783b97396526352b2319650b39892b6b17565b3b783b9736352b152b2319650b3986095b17565b3b9736352b152b39865b3b783b9736352b39865b3b783b9736352b3985097 box27923_9_gram10_run32_eq (run_from_eq row27923Orientation.signs 32 8 0x635465b3635252715321213064a994b8329792b694a6b2966395b475926596a465b364b3b783b97396526352b23164a994a6b17565b364b396526352b15264a994b8b39892b6b47565b3b783b9739652 box27923_9_gram10_run64_eq (box27923_9_gram10_run96_eq)))

def box27923_9_gram10 : Tree 12 := .close 104 0x635465b3635252715321213064a994b8329792b694a6b2966395b475926596a465b364b3b783b97396526352b23164a994a6b17565b364b396526352b15264a994b8b39892b6b47565b3b783b97396526352b2319650b39892b6b17565b3b783b9736352b152b2319650b3986095b17565b3b9736352b152b39865b3b783b9736352b39865b3b783b9736352b398509765b3b9736320b78360528471b23195b8b3985097b973957385738173b7538571534195b8b3988193b97385739173907363528571547153714371527170314350
private theorem box27923_9_gram10_checked : box27923_9_gram10.checkToFrom row27923Orientation.signs (fun _ => false) box27923_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box27923_9_gram10_run (by decide +kernel)

def box27923_9_gram8 : Tree 12 := .split 16 0x65b29172b152b231b398b175b783b283b9739273b398b78397839283b973b753 1 7 (-102460948142756) box27923_9_gram9 box27923_9_gram10
private theorem box27923_9_gram8_checked : box27923_9_gram8.checkToFrom row27923Orientation.signs (fun _ => false) box27923_9_gram7_left = true :=
  Tree.checkToFrom_split_eq box27923_9_gram8_run box27923_9_gram8_left_eq box27923_9_gram8_right_eq box27923_9_gram9_checked box27923_9_gram10_checked

private def box27923_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_9_gram7_right.bind (run row27923Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27923_9_gram11_run0 : Option (Grid 12) := box27923_9_gram11_run0Rows.map Grid.ofRows
private theorem box27923_9_gram11_run0_eq : (box27923_9_gram7_right.bind (run row27923Orientation.signs 3 0x321021733271)) = box27923_9_gram11_run0 := by decide +kernel

private theorem box27923_9_gram11_run : box27923_9_gram7_right.bind (run row27923Orientation.signs 3 0x321021733271) = box27923_9_gram11_run0 :=
  box27923_9_gram11_run0_eq

def box27923_9_gram11 : Tree 12 := .close 3 0x321021733271
private theorem box27923_9_gram11_checked : box27923_9_gram11.checkToFrom row27923Orientation.signs (fun _ => false) box27923_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box27923_9_gram11_run (by decide +kernel)

def box27923_9_gram7 : Tree 12 := .split 20 0x70328521532132108273213032105021213032102130321021303210213032102173547182713271 3 7 (95040150798000) box27923_9_gram8 box27923_9_gram11
private theorem box27923_9_gram7_checked : box27923_9_gram7.checkToFrom row27923Orientation.signs (fun _ => false) box27923_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box27923_9_gram7_run box27923_9_gram7_left_eq box27923_9_gram7_right_eq box27923_9_gram8_checked box27923_9_gram11_checked

private theorem box27923_9_gram12_run : box27923_9_gram6_right.bind (run row27923Orientation.signs 0 0x0) = box27923_9_gram6_right :=
  run_from_zero row27923Orientation.signs 0 box27923_9_gram6_right

private def box27923_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_9_gram6_right 0 0 3 7 (95040150798000) false).map Grid.toRows)
private def box27923_9_gram12_left : Option (Grid 12) := box27923_9_gram12_leftRows.map Grid.ofRows
private theorem box27923_9_gram12_left_eq : splitChild? row27923Orientation.signs box27923_9_gram6_right 0 0 3 7 (95040150798000) false = box27923_9_gram12_left := by decide +kernel

private def box27923_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_9_gram6_right 0 0 3 7 (95040150798000) true).map Grid.toRows)
private def box27923_9_gram12_right : Option (Grid 12) := box27923_9_gram12_rightRows.map Grid.ofRows
private theorem box27923_9_gram12_right_eq : splitChild? row27923Orientation.signs box27923_9_gram6_right 0 0 3 7 (95040150798000) true = box27923_9_gram12_right := by decide +kernel

private def box27923_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_9_gram12_left.bind (run row27923Orientation.signs 6 0x85b7978392838273b7535371))).map Grid.toRows)
private def box27923_9_gram13_run0 : Option (Grid 12) := box27923_9_gram13_run0Rows.map Grid.ofRows
private theorem box27923_9_gram13_run0_eq : (box27923_9_gram12_left.bind (run row27923Orientation.signs 6 0x85b7978392838273b7535371)) = box27923_9_gram13_run0 := by decide +kernel

private theorem box27923_9_gram13_run : box27923_9_gram12_left.bind (run row27923Orientation.signs 6 0x85b7978392838273b7535371) = box27923_9_gram13_run0 :=
  box27923_9_gram13_run0_eq

private def box27923_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_9_gram13_run0 0 0 1 7 (-79848507776802) false).map Grid.toRows)
private def box27923_9_gram13_left : Option (Grid 12) := box27923_9_gram13_leftRows.map Grid.ofRows
private theorem box27923_9_gram13_left_eq : splitChild? row27923Orientation.signs box27923_9_gram13_run0 0 0 1 7 (-79848507776802) false = box27923_9_gram13_left := by decide +kernel

private def box27923_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_9_gram13_run0 0 0 1 7 (-79848507776802) true).map Grid.toRows)
private def box27923_9_gram13_right : Option (Grid 12) := box27923_9_gram13_rightRows.map Grid.ofRows
private theorem box27923_9_gram13_right_eq : splitChild? row27923Orientation.signs box27923_9_gram13_run0 0 0 1 7 (-79848507776802) true = box27923_9_gram13_right := by decide +kernel

private def box27923_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_9_gram13_left.bind (run row27923Orientation.signs 11 0xb398b97395b8b3984375b783b973b753857154715371))).map Grid.toRows)
private def box27923_9_gram14_run0 : Option (Grid 12) := box27923_9_gram14_run0Rows.map Grid.ofRows
private theorem box27923_9_gram14_run0_eq : (box27923_9_gram13_left.bind (run row27923Orientation.signs 11 0xb398b97395b8b3984375b783b973b753857154715371)) = box27923_9_gram14_run0 := by decide +kernel

private theorem box27923_9_gram14_run : box27923_9_gram13_left.bind (run row27923Orientation.signs 11 0xb398b97395b8b3984375b783b973b753857154715371) = box27923_9_gram14_run0 :=
  box27923_9_gram14_run0_eq

private def box27923_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_9_gram14_run0 0 0 3 7 (83795941657016) false).map Grid.toRows)
private def box27923_9_gram14_left : Option (Grid 12) := box27923_9_gram14_leftRows.map Grid.ofRows
private theorem box27923_9_gram14_left_eq : splitChild? row27923Orientation.signs box27923_9_gram14_run0 0 0 3 7 (83795941657016) false = box27923_9_gram14_left := by decide +kernel

private def box27923_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_9_gram14_run0 0 0 3 7 (83795941657016) true).map Grid.toRows)
private def box27923_9_gram14_right : Option (Grid 12) := box27923_9_gram14_rightRows.map Grid.ofRows
private theorem box27923_9_gram14_right_eq : splitChild? row27923Orientation.signs box27923_9_gram14_run0 0 0 3 7 (83795941657016) true = box27923_9_gram14_right := by decide +kernel

private def box27923_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_9_gram14_left.bind (run row27923Orientation.signs 11 0x71b991b7b197b975b175b783978395739173b7535371))).map Grid.toRows)
private def box27923_9_gram15_run0 : Option (Grid 12) := box27923_9_gram15_run0Rows.map Grid.ofRows
private theorem box27923_9_gram15_run0_eq : (box27923_9_gram14_left.bind (run row27923Orientation.signs 11 0x71b991b7b197b975b175b783978395739173b7535371)) = box27923_9_gram15_run0 := by decide +kernel

private theorem box27923_9_gram15_run : box27923_9_gram14_left.bind (run row27923Orientation.signs 11 0x71b991b7b197b975b175b783978395739173b7535371) = box27923_9_gram15_run0 :=
  box27923_9_gram15_run0_eq

def box27923_9_gram15 : Tree 12 := .close 11 0x71b991b7b197b975b175b783978395739173b7535371
private theorem box27923_9_gram15_checked : box27923_9_gram15.checkToFrom row27923Orientation.signs (fun _ => false) box27923_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box27923_9_gram15_run (by decide +kernel)

private def box27923_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_9_gram14_right.bind (run row27923Orientation.signs 32 0xa2b6a274b273ba43a352a7915271427121303210a395b475a394a574a174b783a79194712130321095b8b398a194a784a1849173b98185719471847142512130b175b783978391738173b753537143713271))).map Grid.toRows)
private def box27923_9_gram16_run0 : Option (Grid 12) := box27923_9_gram16_run0Rows.map Grid.ofRows
private theorem box27923_9_gram16_run0_eq : (box27923_9_gram14_right.bind (run row27923Orientation.signs 32 0xa2b6a274b273ba43a352a7915271427121303210a395b475a394a574a174b783a79194712130321095b8b398a194a784a1849173b98185719471847142512130b175b783978391738173b753537143713271)) = box27923_9_gram16_run0 := by decide +kernel

private def box27923_9_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_9_gram16_run0.bind (run row27923Orientation.signs 9 0xa2b6a274b273ba43a352a791527142712130))).map Grid.toRows)
private def box27923_9_gram16_run32 : Option (Grid 12) := box27923_9_gram16_run32Rows.map Grid.ofRows
private theorem box27923_9_gram16_run32_eq : (box27923_9_gram16_run0.bind (run row27923Orientation.signs 9 0xa2b6a274b273ba43a352a791527142712130)) = box27923_9_gram16_run32 := by decide +kernel

private theorem box27923_9_gram16_run : box27923_9_gram14_right.bind (run row27923Orientation.signs 41 0xa2b6a274b273ba43a352a7915271427121303210a395b475a394a574a174b783a79194712130321095b8b398a194a784a1849173b98185719471847142512130b175b783978391738173b753537143713271) = box27923_9_gram16_run32 :=
  run_from_eq row27923Orientation.signs 32 9 0xa2b6a274b273ba43a352a7915271427121303210a395b475a394a574a174b783a79194712130321095b8b398a194a784a1849173b98185719471847142512130b175b783978391738173b753537143713271 box27923_9_gram16_run0_eq (box27923_9_gram16_run32_eq)

def box27923_9_gram16 : Tree 12 := .close 41 0xa2b6a274b273ba43a352a7915271427121303210a395b475a394a574a174b783a79194712130321095b8b398a194a784a1849173b98185719471847142512130b175b783978391738173b753537143713271
private theorem box27923_9_gram16_checked : box27923_9_gram16.checkToFrom row27923Orientation.signs (fun _ => false) box27923_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box27923_9_gram16_run (by decide +kernel)

def box27923_9_gram14 : Tree 12 := .split 11 0xb398b97395b8b3984375b783b973b753857154715371 3 7 (83795941657016) box27923_9_gram15 box27923_9_gram16
private theorem box27923_9_gram14_checked : box27923_9_gram14.checkToFrom row27923Orientation.signs (fun _ => false) box27923_9_gram13_left = true :=
  Tree.checkToFrom_split_eq box27923_9_gram14_run box27923_9_gram14_left_eq box27923_9_gram14_right_eq box27923_9_gram15_checked box27923_9_gram16_checked

private def box27923_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_9_gram13_right.bind (run row27923Orientation.signs 32 0xa395b475a574a174b783a791a174a791b398a174b973a791a174a791b398a398a174a891a791a041a897a174b783b973a791a194b753534195b894b8b398b475a784a184b783b973857194718471437140313270437591738173b7535471537143717031))).map Grid.toRows)
private def box27923_9_gram17_run0 : Option (Grid 12) := box27923_9_gram17_run0Rows.map Grid.ofRows
private theorem box27923_9_gram17_run0_eq : (box27923_9_gram13_right.bind (run row27923Orientation.signs 32 0xa395b475a574a174b783a791a174a791b398a174b973a791a174a791b398a398a174a891a791a041a897a174b783b973a791a194b753534195b894b8b398b475a784a184b783b973857194718471437140313270437591738173b7535471537143717031)) = box27923_9_gram17_run0 := by decide +kernel

private def box27923_9_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_9_gram17_run0.bind (run row27923Orientation.signs 18 0xa395b475a574a174b783a791a174a791b398a174b973a791a174a791b398a398a174a891))).map Grid.toRows)
private def box27923_9_gram17_run32 : Option (Grid 12) := box27923_9_gram17_run32Rows.map Grid.ofRows
private theorem box27923_9_gram17_run32_eq : (box27923_9_gram17_run0.bind (run row27923Orientation.signs 18 0xa395b475a574a174b783a791a174a791b398a174b973a791a174a791b398a398a174a891)) = box27923_9_gram17_run32 := by decide +kernel

private theorem box27923_9_gram17_run : box27923_9_gram13_right.bind (run row27923Orientation.signs 50 0xa395b475a574a174b783a791a174a791b398a174b973a791a174a791b398a398a174a891a791a041a897a174b783b973a791a194b753534195b894b8b398b475a784a184b783b973857194718471437140313270437591738173b7535471537143717031) = box27923_9_gram17_run32 :=
  run_from_eq row27923Orientation.signs 32 18 0xa395b475a574a174b783a791a174a791b398a174b973a791a174a791b398a398a174a891a791a041a897a174b783b973a791a194b753534195b894b8b398b475a784a184b783b973857194718471437140313270437591738173b7535471537143717031 box27923_9_gram17_run0_eq (box27923_9_gram17_run32_eq)

private def box27923_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_9_gram17_run32 0 0 3 7 (83795941657016) false).map Grid.toRows)
private def box27923_9_gram17_left : Option (Grid 12) := box27923_9_gram17_leftRows.map Grid.ofRows
private theorem box27923_9_gram17_left_eq : splitChild? row27923Orientation.signs box27923_9_gram17_run32 0 0 3 7 (83795941657016) false = box27923_9_gram17_left := by decide +kernel

private def box27923_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_9_gram17_run32 0 0 3 7 (83795941657016) true).map Grid.toRows)
private def box27923_9_gram17_right : Option (Grid 12) := box27923_9_gram17_rightRows.map Grid.ofRows
private theorem box27923_9_gram17_right_eq : splitChild? row27923Orientation.signs box27923_9_gram17_run32 0 0 3 7 (83795941657016) true = box27923_9_gram17_right := by decide +kernel

private def box27923_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_9_gram17_left.bind (run row27923Orientation.signs 16 0x52a995b885b7a2b6a574b7839573b2739273b753a253ba43a352a79153713270))).map Grid.toRows)
private def box27923_9_gram18_run0 : Option (Grid 12) := box27923_9_gram18_run0Rows.map Grid.ofRows
private theorem box27923_9_gram18_run0_eq : (box27923_9_gram17_left.bind (run row27923Orientation.signs 16 0x52a995b885b7a2b6a574b7839573b2739273b753a253ba43a352a79153713270)) = box27923_9_gram18_run0 := by decide +kernel

private theorem box27923_9_gram18_run : box27923_9_gram17_left.bind (run row27923Orientation.signs 16 0x52a995b885b7a2b6a574b7839573b2739273b753a253ba43a352a79153713270) = box27923_9_gram18_run0 :=
  box27923_9_gram18_run0_eq

def box27923_9_gram18 : Tree 12 := .close 16 0x52a995b885b7a2b6a574b7839573b2739273b753a253ba43a352a79153713270
private theorem box27923_9_gram18_checked : box27923_9_gram18.checkToFrom row27923Orientation.signs (fun _ => false) box27923_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box27923_9_gram18_run (by decide +kernel)

private def box27923_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_9_gram17_right.bind (run row27923Orientation.signs 29 0x90a49073a072a791a781a281a08182714031218094b8a2b6b475a174b7839783b2738273917381738073b753ba43a891a7915371437132717031))).map Grid.toRows)
private def box27923_9_gram19_run0 : Option (Grid 12) := box27923_9_gram19_run0Rows.map Grid.ofRows
private theorem box27923_9_gram19_run0_eq : (box27923_9_gram17_right.bind (run row27923Orientation.signs 29 0x90a49073a072a791a781a281a08182714031218094b8a2b6b475a174b7839783b2738273917381738073b753ba43a891a7915371437132717031)) = box27923_9_gram19_run0 := by decide +kernel

private theorem box27923_9_gram19_run : box27923_9_gram17_right.bind (run row27923Orientation.signs 29 0x90a49073a072a791a781a281a08182714031218094b8a2b6b475a174b7839783b2738273917381738073b753ba43a891a7915371437132717031) = box27923_9_gram19_run0 :=
  box27923_9_gram19_run0_eq

def box27923_9_gram19 : Tree 12 := .close 29 0x90a49073a072a791a781a281a08182714031218094b8a2b6b475a174b7839783b2738273917381738073b753ba43a891a7915371437132717031
private theorem box27923_9_gram19_checked : box27923_9_gram19.checkToFrom row27923Orientation.signs (fun _ => false) box27923_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box27923_9_gram19_run (by decide +kernel)

def box27923_9_gram17 : Tree 12 := .split 50 0xa395b475a574a174b783a791a174a791b398a174b973a791a174a791b398a398a174a891a791a041a897a174b783b973a791a194b753534195b894b8b398b475a784a184b783b973857194718471437140313270437591738173b7535471537143717031 3 7 (83795941657016) box27923_9_gram18 box27923_9_gram19
private theorem box27923_9_gram17_checked : box27923_9_gram17.checkToFrom row27923Orientation.signs (fun _ => false) box27923_9_gram13_right = true :=
  Tree.checkToFrom_split_eq box27923_9_gram17_run box27923_9_gram17_left_eq box27923_9_gram17_right_eq box27923_9_gram18_checked box27923_9_gram19_checked

def box27923_9_gram13 : Tree 12 := .split 6 0x85b7978392838273b7535371 1 7 (-79848507776802) box27923_9_gram14 box27923_9_gram17
private theorem box27923_9_gram13_checked : box27923_9_gram13.checkToFrom row27923Orientation.signs (fun _ => false) box27923_9_gram12_left = true :=
  Tree.checkToFrom_split_eq box27923_9_gram13_run box27923_9_gram13_left_eq box27923_9_gram13_right_eq box27923_9_gram14_checked box27923_9_gram17_checked

private def box27923_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_9_gram12_right.bind (run row27923Orientation.signs 15 0x321095725021213032109273213032102130321097839283827321733271))).map Grid.toRows)
private def box27923_9_gram20_run0 : Option (Grid 12) := box27923_9_gram20_run0Rows.map Grid.ofRows
private theorem box27923_9_gram20_run0_eq : (box27923_9_gram12_right.bind (run row27923Orientation.signs 15 0x321095725021213032109273213032102130321097839283827321733271)) = box27923_9_gram20_run0 := by decide +kernel

private theorem box27923_9_gram20_run : box27923_9_gram12_right.bind (run row27923Orientation.signs 15 0x321095725021213032109273213032102130321097839283827321733271) = box27923_9_gram20_run0 :=
  box27923_9_gram20_run0_eq

private def box27923_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_9_gram20_run0 0 0 1 7 (-79848507776802) false).map Grid.toRows)
private def box27923_9_gram20_left : Option (Grid 12) := box27923_9_gram20_leftRows.map Grid.ofRows
private theorem box27923_9_gram20_left_eq : splitChild? row27923Orientation.signs box27923_9_gram20_run0 0 0 1 7 (-79848507776802) false = box27923_9_gram20_left := by decide +kernel

private def box27923_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_9_gram20_run0 0 0 1 7 (-79848507776802) true).map Grid.toRows)
private def box27923_9_gram20_right : Option (Grid 12) := box27923_9_gram20_rightRows.map Grid.ofRows
private theorem box27923_9_gram20_right_eq : splitChild? row27923Orientation.signs box27923_9_gram20_run0 0 0 1 7 (-79848507776802) true = box27923_9_gram20_right := by decide +kernel

private def box27923_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_9_gram20_left.bind (run row27923Orientation.signs 32 0x926596a465b364b39652635252715321948043502130321064a96395926565b3928395738273b4535043965263528032847152715321948094709650435021303210b47565b392839573827390736352653281328032703284715271405153215021213063203210605281325271213082738073504354714371827132717031))).map Grid.toRows)
private def box27923_9_gram21_run0 : Option (Grid 12) := box27923_9_gram21_run0Rows.map Grid.ofRows
private theorem box27923_9_gram21_run0_eq : (box27923_9_gram20_left.bind (run row27923Orientation.signs 32 0x926596a465b364b39652635252715321948043502130321064a96395926565b3928395738273b4535043965263528032847152715321948094709650435021303210b47565b392839573827390736352653281328032703284715271405153215021213063203210605281325271213082738073504354714371827132717031)) = box27923_9_gram21_run0 := by decide +kernel

private def box27923_9_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_9_gram21_run0.bind (run row27923Orientation.signs 32 0x926596a465b364b39652635252715321948043502130321064a96395926565b3928395738273b453504396526352803284715271532194809470965043502130))).map Grid.toRows)
private def box27923_9_gram21_run32 : Option (Grid 12) := box27923_9_gram21_run32Rows.map Grid.ofRows
private theorem box27923_9_gram21_run32_eq : (box27923_9_gram21_run0.bind (run row27923Orientation.signs 32 0x926596a465b364b39652635252715321948043502130321064a96395926565b3928395738273b453504396526352803284715271532194809470965043502130)) = box27923_9_gram21_run32 := by decide +kernel

private theorem box27923_9_gram21_run : box27923_9_gram20_left.bind (run row27923Orientation.signs 64 0x926596a465b364b39652635252715321948043502130321064a96395926565b3928395738273b4535043965263528032847152715321948094709650435021303210b47565b392839573827390736352653281328032703284715271405153215021213063203210605281325271213082738073504354714371827132717031) = box27923_9_gram21_run32 :=
  run_from_eq row27923Orientation.signs 32 32 0x926596a465b364b39652635252715321948043502130321064a96395926565b3928395738273b4535043965263528032847152715321948094709650435021303210b47565b392839573827390736352653281328032703284715271405153215021213063203210605281325271213082738073504354714371827132717031 box27923_9_gram21_run0_eq (box27923_9_gram21_run32_eq)

def box27923_9_gram21 : Tree 12 := .close 64 0x926596a465b364b39652635252715321948043502130321064a96395926565b3928395738273b4535043965263528032847152715321948094709650435021303210b47565b392839573827390736352653281328032703284715271405153215021213063203210605281325271213082738073504354714371827132717031
private theorem box27923_9_gram21_checked : box27923_9_gram21.checkToFrom row27923Orientation.signs (fun _ => false) box27923_9_gram20_left = true :=
  Tree.checkToFrom_close_eq box27923_9_gram21_run (by decide +kernel)

private def box27923_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_9_gram20_right.bind (run row27923Orientation.signs 4 0x4350504354714371))).map Grid.toRows)
private def box27923_9_gram22_run0 : Option (Grid 12) := box27923_9_gram22_run0Rows.map Grid.ofRows
private theorem box27923_9_gram22_run0_eq : (box27923_9_gram20_right.bind (run row27923Orientation.signs 4 0x4350504354714371)) = box27923_9_gram22_run0 := by decide +kernel

private theorem box27923_9_gram22_run : box27923_9_gram20_right.bind (run row27923Orientation.signs 4 0x4350504354714371) = box27923_9_gram22_run0 :=
  box27923_9_gram22_run0_eq

private def box27923_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_9_gram22_run0 0 0 3 7 (106284359938984) false).map Grid.toRows)
private def box27923_9_gram22_left : Option (Grid 12) := box27923_9_gram22_leftRows.map Grid.ofRows
private theorem box27923_9_gram22_left_eq : splitChild? row27923Orientation.signs box27923_9_gram22_run0 0 0 3 7 (106284359938984) false = box27923_9_gram22_left := by decide +kernel

private def box27923_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_9_gram22_run0 0 0 3 7 (106284359938984) true).map Grid.toRows)
private def box27923_9_gram22_right : Option (Grid 12) := box27923_9_gram22_rightRows.map Grid.ofRows
private theorem box27923_9_gram22_right_eq : splitChild? row27923Orientation.signs box27923_9_gram22_run0 0 0 3 7 (106284359938984) true = box27923_9_gram22_right := by decide +kernel

private def box27923_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_9_gram22_left.bind (run row27923Orientation.signs 32 0x21a9a2b692a5a574a174ba43a352a791b398a395a295b475a784a184a574a174b783b973a791a29195718471b398a194a784a1848193b973957392739173b753b25394719271b7839783917353714371))).map Grid.toRows)
private def box27923_9_gram23_run0 : Option (Grid 12) := box27923_9_gram23_run0Rows.map Grid.ofRows
private theorem box27923_9_gram23_run0_eq : (box27923_9_gram22_left.bind (run row27923Orientation.signs 32 0x21a9a2b692a5a574a174ba43a352a791b398a395a295b475a784a184a574a174b783b973a791a29195718471b398a194a784a1848193b973957392739173b753b25394719271b7839783917353714371)) = box27923_9_gram23_run0 := by decide +kernel

private def box27923_9_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_9_gram23_run0.bind (run row27923Orientation.signs 8 0x21a9a2b692a5a574a174ba43a352a791))).map Grid.toRows)
private def box27923_9_gram23_run32 : Option (Grid 12) := box27923_9_gram23_run32Rows.map Grid.ofRows
private theorem box27923_9_gram23_run32_eq : (box27923_9_gram23_run0.bind (run row27923Orientation.signs 8 0x21a9a2b692a5a574a174ba43a352a791)) = box27923_9_gram23_run32 := by decide +kernel

private theorem box27923_9_gram23_run : box27923_9_gram22_left.bind (run row27923Orientation.signs 40 0x21a9a2b692a5a574a174ba43a352a791b398a395a295b475a784a184a574a174b783b973a791a29195718471b398a194a784a1848193b973957392739173b753b25394719271b7839783917353714371) = box27923_9_gram23_run32 :=
  run_from_eq row27923Orientation.signs 32 8 0x21a9a2b692a5a574a174ba43a352a791b398a395a295b475a784a184a574a174b783b973a791a29195718471b398a194a784a1848193b973957392739173b753b25394719271b7839783917353714371 box27923_9_gram23_run0_eq (box27923_9_gram23_run32_eq)

def box27923_9_gram23 : Tree 12 := .close 40 0x21a9a2b692a5a574a174ba43a352a791b398a395a295b475a784a184a574a174b783b973a791a29195718471b398a194a784a1848193b973957392739173b753b25394719271b7839783917353714371
private theorem box27923_9_gram23_checked : box27923_9_gram23.checkToFrom row27923Orientation.signs (fun _ => false) box27923_9_gram22_left = true :=
  Tree.checkToFrom_close_eq box27923_9_gram23_run (by decide +kernel)

private def box27923_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_9_gram22_right.bind (run row27923Orientation.signs 32 0x96a464b3965263525271532194802130321064a96395b475947565b39573927390738073b75396526352703252715321948096502130321065b395736573927390738073703292715271405153212130632032109173605252712130978350436352437132717031))).map Grid.toRows)
private def box27923_9_gram24_run0 : Option (Grid 12) := box27923_9_gram24_run0Rows.map Grid.ofRows
private theorem box27923_9_gram24_run0_eq : (box27923_9_gram22_right.bind (run row27923Orientation.signs 32 0x96a464b3965263525271532194802130321064a96395b475947565b39573927390738073b75396526352703252715321948096502130321065b395736573927390738073703292715271405153212130632032109173605252712130978350436352437132717031)) = box27923_9_gram24_run0 := by decide +kernel

private def box27923_9_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_9_gram24_run0.bind (run row27923Orientation.signs 20 0x96a464b3965263525271532194802130321064a96395b475947565b39573927390738073b7539652))).map Grid.toRows)
private def box27923_9_gram24_run32 : Option (Grid 12) := box27923_9_gram24_run32Rows.map Grid.ofRows
private theorem box27923_9_gram24_run32_eq : (box27923_9_gram24_run0.bind (run row27923Orientation.signs 20 0x96a464b3965263525271532194802130321064a96395b475947565b39573927390738073b7539652)) = box27923_9_gram24_run32 := by decide +kernel

private theorem box27923_9_gram24_run : box27923_9_gram22_right.bind (run row27923Orientation.signs 52 0x96a464b3965263525271532194802130321064a96395b475947565b39573927390738073b75396526352703252715321948096502130321065b395736573927390738073703292715271405153212130632032109173605252712130978350436352437132717031) = box27923_9_gram24_run32 :=
  run_from_eq row27923Orientation.signs 32 20 0x96a464b3965263525271532194802130321064a96395b475947565b39573927390738073b75396526352703252715321948096502130321065b395736573927390738073703292715271405153212130632032109173605252712130978350436352437132717031 box27923_9_gram24_run0_eq (box27923_9_gram24_run32_eq)

def box27923_9_gram24 : Tree 12 := .close 52 0x96a464b3965263525271532194802130321064a96395b475947565b39573927390738073b75396526352703252715321948096502130321065b395736573927390738073703292715271405153212130632032109173605252712130978350436352437132717031
private theorem box27923_9_gram24_checked : box27923_9_gram24.checkToFrom row27923Orientation.signs (fun _ => false) box27923_9_gram22_right = true :=
  Tree.checkToFrom_close_eq box27923_9_gram24_run (by decide +kernel)

def box27923_9_gram22 : Tree 12 := .split 4 0x4350504354714371 3 7 (106284359938984) box27923_9_gram23 box27923_9_gram24
private theorem box27923_9_gram22_checked : box27923_9_gram22.checkToFrom row27923Orientation.signs (fun _ => false) box27923_9_gram20_right = true :=
  Tree.checkToFrom_split_eq box27923_9_gram22_run box27923_9_gram22_left_eq box27923_9_gram22_right_eq box27923_9_gram23_checked box27923_9_gram24_checked

def box27923_9_gram20 : Tree 12 := .split 15 0x321095725021213032109273213032102130321097839283827321733271 1 7 (-79848507776802) box27923_9_gram21 box27923_9_gram22
private theorem box27923_9_gram20_checked : box27923_9_gram20.checkToFrom row27923Orientation.signs (fun _ => false) box27923_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box27923_9_gram20_run box27923_9_gram20_left_eq box27923_9_gram20_right_eq box27923_9_gram21_checked box27923_9_gram22_checked

def box27923_9_gram12 : Tree 12 := .split 0 0x0 3 7 (95040150798000) box27923_9_gram13 box27923_9_gram20
private theorem box27923_9_gram12_checked : box27923_9_gram12.checkToFrom row27923Orientation.signs (fun _ => false) box27923_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box27923_9_gram12_run box27923_9_gram12_left_eq box27923_9_gram12_right_eq box27923_9_gram13_checked box27923_9_gram20_checked

def box27923_9_gram6 : Tree 12 := .split 5 0x32102130321021303271 1 7 (-91154727959779) box27923_9_gram7 box27923_9_gram12
private theorem box27923_9_gram6_checked : box27923_9_gram6.checkToFrom row27923Orientation.signs (fun _ => false) box27923_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box27923_9_gram6_run box27923_9_gram6_left_eq box27923_9_gram6_right_eq box27923_9_gram7_checked box27923_9_gram12_checked

def box27923_9_gram4 : Tree 12 := .split 0 0x0 3 7 (72551732516032) box27923_9_gram5 box27923_9_gram6
private theorem box27923_9_gram4_checked : box27923_9_gram4.checkToFrom row27923Orientation.signs (fun _ => false) box27923_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box27923_9_gram4_run box27923_9_gram4_left_eq box27923_9_gram4_right_eq box27923_9_gram5_checked box27923_9_gram6_checked

private def box27923_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_9_gram3_right.bind (run row27923Orientation.signs 6 0x715454717154547171545471))).map Grid.toRows)
private def box27923_9_gram25_run0 : Option (Grid 12) := box27923_9_gram25_run0Rows.map Grid.ofRows
private theorem box27923_9_gram25_run0_eq : (box27923_9_gram3_right.bind (run row27923Orientation.signs 6 0x715454717154547171545471)) = box27923_9_gram25_run0 := by decide +kernel

private theorem box27923_9_gram25_run : box27923_9_gram3_right.bind (run row27923Orientation.signs 6 0x715454717154547171545471) = box27923_9_gram25_run0 :=
  box27923_9_gram25_run0_eq

def box27923_9_gram25 : Tree 12 := .close 6 0x715454717154547171545471
private theorem box27923_9_gram25_checked : box27923_9_gram25.checkToFrom row27923Orientation.signs (fun _ => false) box27923_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box27923_9_gram25_run (by decide +kernel)

def box27923_9_gram3 : Tree 12 := .split 0 0x0 1 7 (-68542287593824) box27923_9_gram4 box27923_9_gram25
private theorem box27923_9_gram3_checked : box27923_9_gram3.checkToFrom row27923Orientation.signs (fun _ => false) box27923_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box27923_9_gram3_run box27923_9_gram3_left_eq box27923_9_gram3_right_eq box27923_9_gram4_checked box27923_9_gram25_checked

private theorem box27923_9_gram26_run : box27923_9_gram2_right.bind (run row27923Orientation.signs 0 0x0) = box27923_9_gram2_right :=
  run_from_zero row27923Orientation.signs 0 box27923_9_gram2_right

private def box27923_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_9_gram2_right 0 0 1 7 (-68542287593824) false).map Grid.toRows)
private def box27923_9_gram26_left : Option (Grid 12) := box27923_9_gram26_leftRows.map Grid.ofRows
private theorem box27923_9_gram26_left_eq : splitChild? row27923Orientation.signs box27923_9_gram2_right 0 0 1 7 (-68542287593824) false = box27923_9_gram26_left := by decide +kernel

private def box27923_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_9_gram2_right 0 0 1 7 (-68542287593824) true).map Grid.toRows)
private def box27923_9_gram26_right : Option (Grid 12) := box27923_9_gram26_rightRows.map Grid.ofRows
private theorem box27923_9_gram26_right_eq : splitChild? row27923Orientation.signs box27923_9_gram2_right 0 0 1 7 (-68542287593824) true = box27923_9_gram26_right := by decide +kernel

private def box27923_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_9_gram26_left.bind (run row27923Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27923_9_gram27_run0 : Option (Grid 12) := box27923_9_gram27_run0Rows.map Grid.ofRows
private theorem box27923_9_gram27_run0_eq : (box27923_9_gram26_left.bind (run row27923Orientation.signs 2 0x31203271)) = box27923_9_gram27_run0 := by decide +kernel

private theorem box27923_9_gram27_run : box27923_9_gram26_left.bind (run row27923Orientation.signs 2 0x31203271) = box27923_9_gram27_run0 :=
  box27923_9_gram27_run0_eq

def box27923_9_gram27 : Tree 12 := .close 2 0x31203271
private theorem box27923_9_gram27_checked : box27923_9_gram27.checkToFrom row27923Orientation.signs (fun _ => false) box27923_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box27923_9_gram27_run (by decide +kernel)

private def box27923_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_9_gram26_right.bind (run row27923Orientation.signs 6 0x715454717154547171545471))).map Grid.toRows)
private def box27923_9_gram28_run0 : Option (Grid 12) := box27923_9_gram28_run0Rows.map Grid.ofRows
private theorem box27923_9_gram28_run0_eq : (box27923_9_gram26_right.bind (run row27923Orientation.signs 6 0x715454717154547171545471)) = box27923_9_gram28_run0 := by decide +kernel

private theorem box27923_9_gram28_run : box27923_9_gram26_right.bind (run row27923Orientation.signs 6 0x715454717154547171545471) = box27923_9_gram28_run0 :=
  box27923_9_gram28_run0_eq

def box27923_9_gram28 : Tree 12 := .close 6 0x715454717154547171545471
private theorem box27923_9_gram28_checked : box27923_9_gram28.checkToFrom row27923Orientation.signs (fun _ => false) box27923_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box27923_9_gram28_run (by decide +kernel)

def box27923_9_gram26 : Tree 12 := .split 0 0x0 1 7 (-68542287593824) box27923_9_gram27 box27923_9_gram28
private theorem box27923_9_gram26_checked : box27923_9_gram26.checkToFrom row27923Orientation.signs (fun _ => false) box27923_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box27923_9_gram26_run box27923_9_gram26_left_eq box27923_9_gram26_right_eq box27923_9_gram27_checked box27923_9_gram28_checked

def box27923_9_gram2 : Tree 12 := .split 0 0x0 3 7 (117528569079968) box27923_9_gram3 box27923_9_gram26
private theorem box27923_9_gram2_checked : box27923_9_gram2.checkToFrom row27923Orientation.signs (fun _ => false) box27923_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27923_9_gram2_run box27923_9_gram2_left_eq box27923_9_gram2_right_eq box27923_9_gram3_checked box27923_9_gram26_checked

def box27923_9_gram0 : Tree 12 := .split 3 0x7190b1527052 1 7 (-113767168325733) box27923_9_gram1 box27923_9_gram2
private theorem box27923_9_gram0_checked : box27923_9_gram0.checkToFrom row27923Orientation.signs (fun _ => false) box27923_9_start = true :=
  Tree.checkToFrom_split_eq box27923_9_gram0_run box27923_9_gram0_left_eq box27923_9_gram0_right_eq box27923_9_gram1_checked box27923_9_gram2_checked

def box27923_9 : CoherenceTree 12 := .box box27923_9_gram0

theorem box27923_9_checked : box27923_9.withAngles row27923Pattern row27923Orientation.signs row27923Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27923Pattern) (s := row27923Orientation.signs) (cuts := row27923Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27923_9_gram0)
    box27923_9_start_eq box27923_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
