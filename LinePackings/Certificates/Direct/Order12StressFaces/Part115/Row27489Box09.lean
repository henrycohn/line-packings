module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27489Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27489Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27489 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27489_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27489Pattern row27489Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box27489_9_start : Option (Grid 12) := box27489_9_startRows.map Grid.ofRows
private theorem box27489_9_start_eq : (some (angleStart row27489Pattern row27489Cuts (207112806300908, 207482242207841))) = box27489_9_start := by decide +kernel

private theorem box27489_9_gram0_run : box27489_9_start.bind (run row27489Orientation.signs 0 0x0) = box27489_9_start :=
  run_from_zero row27489Orientation.signs 0 box27489_9_start

private def box27489_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_9_start 0 0 1 7 (-115930748878822) false).map Grid.toRows)
private def box27489_9_gram0_left : Option (Grid 12) := box27489_9_gram0_leftRows.map Grid.ofRows
private theorem box27489_9_gram0_left_eq : splitChild? row27489Orientation.signs box27489_9_start 0 0 1 7 (-115930748878822) false = box27489_9_gram0_left := by decide +kernel

private def box27489_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_9_start 0 0 1 7 (-115930748878822) true).map Grid.toRows)
private def box27489_9_gram0_right : Option (Grid 12) := box27489_9_gram0_rightRows.map Grid.ofRows
private theorem box27489_9_gram0_right_eq : splitChild? row27489Orientation.signs box27489_9_start 0 0 1 7 (-115930748878822) true = box27489_9_gram0_right := by decide +kernel

private def box27489_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_9_gram0_left.bind (run row27489Orientation.signs 12 0x321050212130321021303210a287a7818271327170417621))).map Grid.toRows)
private def box27489_9_gram1_run0 : Option (Grid 12) := box27489_9_gram1_run0Rows.map Grid.ofRows
private theorem box27489_9_gram1_run0_eq : (box27489_9_gram0_left.bind (run row27489Orientation.signs 12 0x321050212130321021303210a287a7818271327170417621)) = box27489_9_gram1_run0 := by decide +kernel

private theorem box27489_9_gram1_run : box27489_9_gram0_left.bind (run row27489Orientation.signs 12 0x321050212130321021303210a287a7818271327170417621) = box27489_9_gram1_run0 :=
  box27489_9_gram1_run0_eq

private def box27489_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_9_gram1_run0 0 0 0 7 (80790474496093) false).map Grid.toRows)
private def box27489_9_gram1_left : Option (Grid 12) := box27489_9_gram1_leftRows.map Grid.ofRows
private theorem box27489_9_gram1_left_eq : splitChild? row27489Orientation.signs box27489_9_gram1_run0 0 0 0 7 (80790474496093) false = box27489_9_gram1_left := by decide +kernel

private def box27489_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_9_gram1_run0 0 0 0 7 (80790474496093) true).map Grid.toRows)
private def box27489_9_gram1_right : Option (Grid 12) := box27489_9_gram1_rightRows.map Grid.ofRows
private theorem box27489_9_gram1_right_eq : splitChild? row27489Orientation.signs box27489_9_gram1_run0 0 0 0 7 (80790474496093) true = box27489_9_gram1_right := by decide +kernel

private def box27489_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_9_gram1_left.bind (run row27489Orientation.signs 6 0x9541a1759173547171307310))).map Grid.toRows)
private def box27489_9_gram2_run0 : Option (Grid 12) := box27489_9_gram2_run0Rows.map Grid.ofRows
private theorem box27489_9_gram2_run0_eq : (box27489_9_gram1_left.bind (run row27489Orientation.signs 6 0x9541a1759173547171307310)) = box27489_9_gram2_run0 := by decide +kernel

private theorem box27489_9_gram2_run : box27489_9_gram1_left.bind (run row27489Orientation.signs 6 0x9541a1759173547171307310) = box27489_9_gram2_run0 :=
  box27489_9_gram2_run0_eq

private def box27489_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_9_gram2_run0 0 0 0 7 (52053940679003) false).map Grid.toRows)
private def box27489_9_gram2_left : Option (Grid 12) := box27489_9_gram2_leftRows.map Grid.ofRows
private theorem box27489_9_gram2_left_eq : splitChild? row27489Orientation.signs box27489_9_gram2_run0 0 0 0 7 (52053940679003) false = box27489_9_gram2_left := by decide +kernel

private def box27489_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_9_gram2_run0 0 0 0 7 (52053940679003) true).map Grid.toRows)
private def box27489_9_gram2_right : Option (Grid 12) := box27489_9_gram2_rightRows.map Grid.ofRows
private theorem box27489_9_gram2_right_eq : splitChild? row27489Orientation.signs box27489_9_gram2_run0 0 0 0 7 (52053940679003) true = box27489_9_gram2_right := by decide +kernel

private def box27489_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_9_gram2_left.bind (run row27489Orientation.signs 32 0x50a9a097a9b6976476939073956396537062a952a0527632a261a62165216321532160219570974021303210a6b9a9b6639561749264769395739273527390735073965376537053a952a281425142314031a621652163215321502195705470437073509740213032104375639492649573927352739073a281425192314231502196705470537043707350213073206320321050735321602150212130954154709270327097407320))).map Grid.toRows)
private def box27489_9_gram3_run0 : Option (Grid 12) := box27489_9_gram3_run0Rows.map Grid.ofRows
private theorem box27489_9_gram3_run0_eq : (box27489_9_gram2_left.bind (run row27489Orientation.signs 32 0x50a9a097a9b6976476939073956396537062a952a0527632a261a62165216321532160219570974021303210a6b9a9b6639561749264769395739273527390735073965376537053a952a281425142314031a621652163215321502195705470437073509740213032104375639492649573927352739073a281425192314231502196705470537043707350213073206320321050735321602150212130954154709270327097407320)) = box27489_9_gram3_run0 := by decide +kernel

private def box27489_9_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_9_gram3_run0.bind (run row27489Orientation.signs 32 0x50a9a097a9b6976476939073956396537062a952a0527632a261a62165216321532160219570974021303210a6b9a9b6639561749264769395739273527390735073965376537053a952a281425142314031a62165216321532150219570547043707350974021303210))).map Grid.toRows)
private def box27489_9_gram3_run32 : Option (Grid 12) := box27489_9_gram3_run32Rows.map Grid.ofRows
private theorem box27489_9_gram3_run32_eq : (box27489_9_gram3_run0.bind (run row27489Orientation.signs 32 0x50a9a097a9b6976476939073956396537062a952a0527632a261a62165216321532160219570974021303210a6b9a9b6639561749264769395739273527390735073965376537053a952a281425142314031a62165216321532150219570547043707350974021303210)) = box27489_9_gram3_run32 := by decide +kernel

private def box27489_9_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_9_gram3_run32.bind (run row27489Orientation.signs 21 0x50a9a097a9b6976476939073956396537062a952a0527632a261a6216521632153216021957097402130))).map Grid.toRows)
private def box27489_9_gram3_run64 : Option (Grid 12) := box27489_9_gram3_run64Rows.map Grid.ofRows
private theorem box27489_9_gram3_run64_eq : (box27489_9_gram3_run32.bind (run row27489Orientation.signs 21 0x50a9a097a9b6976476939073956396537062a952a0527632a261a6216521632153216021957097402130)) = box27489_9_gram3_run64 := by decide +kernel

private theorem box27489_9_gram3_run : box27489_9_gram2_left.bind (run row27489Orientation.signs 85 0x50a9a097a9b6976476939073956396537062a952a0527632a261a62165216321532160219570974021303210a6b9a9b6639561749264769395739273527390735073965376537053a952a281425142314031a621652163215321502195705470437073509740213032104375639492649573927352739073a281425192314231502196705470537043707350213073206320321050735321602150212130954154709270327097407320) = box27489_9_gram3_run64 :=
  run_from_eq row27489Orientation.signs 32 53 0x50a9a097a9b6976476939073956396537062a952a0527632a261a62165216321532160219570974021303210a6b9a9b6639561749264769395739273527390735073965376537053a952a281425142314031a621652163215321502195705470437073509740213032104375639492649573927352739073a281425192314231502196705470537043707350213073206320321050735321602150212130954154709270327097407320 box27489_9_gram3_run0_eq (run_from_eq row27489Orientation.signs 32 21 0x50a9a097a9b6976476939073956396537062a952a0527632a261a62165216321532160219570974021303210a6b9a9b6639561749264769395739273527390735073965376537053a952a281425142314031a62165216321532150219570547043707350974021303210 box27489_9_gram3_run32_eq (box27489_9_gram3_run64_eq))

def box27489_9_gram3 : Tree 12 := .close 85 0x50a9a097a9b6976476939073956396537062a952a0527632a261a62165216321532160219570974021303210a6b9a9b6639561749264769395739273527390735073965376537053a952a281425142314031a621652163215321502195705470437073509740213032104375639492649573927352739073a281425192314231502196705470537043707350213073206320321050735321602150212130954154709270327097407320
private theorem box27489_9_gram3_checked : box27489_9_gram3.checkToFrom row27489Orientation.signs (fun _ => false) box27489_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box27489_9_gram3_run (by decide +kernel)

private def box27489_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_9_gram2_right.bind (run row27489Orientation.signs 10 0x5021967021303210213095736072327071307310))).map Grid.toRows)
private def box27489_9_gram4_run0 : Option (Grid 12) := box27489_9_gram4_run0Rows.map Grid.ofRows
private theorem box27489_9_gram4_run0_eq : (box27489_9_gram2_right.bind (run row27489Orientation.signs 10 0x5021967021303210213095736072327071307310)) = box27489_9_gram4_run0 := by decide +kernel

private theorem box27489_9_gram4_run : box27489_9_gram2_right.bind (run row27489Orientation.signs 10 0x5021967021303210213095736072327071307310) = box27489_9_gram4_run0 :=
  box27489_9_gram4_run0_eq

private def box27489_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_9_gram4_run0 0 0 1 7 (-131952650780445) false).map Grid.toRows)
private def box27489_9_gram4_left : Option (Grid 12) := box27489_9_gram4_leftRows.map Grid.ofRows
private theorem box27489_9_gram4_left_eq : splitChild? row27489Orientation.signs box27489_9_gram4_run0 0 0 1 7 (-131952650780445) false = box27489_9_gram4_left := by decide +kernel

private def box27489_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_9_gram4_run0 0 0 1 7 (-131952650780445) true).map Grid.toRows)
private def box27489_9_gram4_right : Option (Grid 12) := box27489_9_gram4_rightRows.map Grid.ofRows
private theorem box27489_9_gram4_right_eq : splitChild? row27489Orientation.signs box27489_9_gram4_run0 0 0 1 7 (-131952650780445) true = box27489_9_gram4_right := by decide +kernel

private def box27489_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_9_gram4_left.bind (run row27489Orientation.signs 24 0x96baa6b9a9b6a9759764a681a75186219670954021307620a17560946174907386726072a78154718271327176217310))).map Grid.toRows)
private def box27489_9_gram5_run0 : Option (Grid 12) := box27489_9_gram5_run0Rows.map Grid.ofRows
private theorem box27489_9_gram5_run0_eq : (box27489_9_gram4_left.bind (run row27489Orientation.signs 24 0x96baa6b9a9b6a9759764a681a75186219670954021307620a17560946174907386726072a78154718271327176217310)) = box27489_9_gram5_run0 := by decide +kernel

private theorem box27489_9_gram5_run : box27489_9_gram4_left.bind (run row27489Orientation.signs 24 0x96baa6b9a9b6a9759764a681a75186219670954021307620a17560946174907386726072a78154718271327176217310) = box27489_9_gram5_run0 :=
  box27489_9_gram5_run0_eq

def box27489_9_gram5 : Tree 12 := .close 24 0x96baa6b9a9b6a9759764a681a75186219670954021307620a17560946174907386726072a78154718271327176217310
private theorem box27489_9_gram5_checked : box27489_9_gram5.checkToFrom row27489Orientation.signs (fun _ => false) box27489_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box27489_9_gram5_run (by decide +kernel)

private def box27489_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_9_gram4_right.bind (run row27489Orientation.signs 20 0x92535341609497649264403196704350954076206094504142314031967043507620609454714371))).map Grid.toRows)
private def box27489_9_gram6_run0 : Option (Grid 12) := box27489_9_gram6_run0Rows.map Grid.ofRows
private theorem box27489_9_gram6_run0_eq : (box27489_9_gram4_right.bind (run row27489Orientation.signs 20 0x92535341609497649264403196704350954076206094504142314031967043507620609454714371)) = box27489_9_gram6_run0 := by decide +kernel

private theorem box27489_9_gram6_run : box27489_9_gram4_right.bind (run row27489Orientation.signs 20 0x92535341609497649264403196704350954076206094504142314031967043507620609454714371) = box27489_9_gram6_run0 :=
  box27489_9_gram6_run0_eq

private def box27489_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_9_gram6_run0 0 0 0 7 (66422207587548) false).map Grid.toRows)
private def box27489_9_gram6_left : Option (Grid 12) := box27489_9_gram6_leftRows.map Grid.ofRows
private theorem box27489_9_gram6_left_eq : splitChild? row27489Orientation.signs box27489_9_gram6_run0 0 0 0 7 (66422207587548) false = box27489_9_gram6_left := by decide +kernel

private def box27489_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_9_gram6_run0 0 0 0 7 (66422207587548) true).map Grid.toRows)
private def box27489_9_gram6_right : Option (Grid 12) := box27489_9_gram6_rightRows.map Grid.ofRows
private theorem box27489_9_gram6_right_eq : splitChild? row27489Orientation.signs box27489_9_gram6_run0 0 0 0 7 (66422207587548) true = box27489_9_gram6_right := by decide +kernel

private def box27489_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_9_gram6_left.bind (run row27489Orientation.signs 32 0x31929132923191302130321091759174976492649073907295324251534176219270427021303210529761749764926490734251403196709270427043502130762032106094976490735073427142515341403176216021502196704350213061749764957350739670327076207310))).map Grid.toRows)
private def box27489_9_gram7_run0 : Option (Grid 12) := box27489_9_gram7_run0Rows.map Grid.ofRows
private theorem box27489_9_gram7_run0_eq : (box27489_9_gram6_left.bind (run row27489Orientation.signs 32 0x31929132923191302130321091759174976492649073907295324251534176219270427021303210529761749764926490734251403196709270427043502130762032106094976490735073427142515341403176216021502196704350213061749764957350739670327076207310)) = box27489_9_gram7_run0 := by decide +kernel

private def box27489_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_9_gram7_run0.bind (run row27489Orientation.signs 24 0x319291329231913021303210917591749764926490739072953242515341762192704270213032105297617497649264))).map Grid.toRows)
private def box27489_9_gram7_run32 : Option (Grid 12) := box27489_9_gram7_run32Rows.map Grid.ofRows
private theorem box27489_9_gram7_run32_eq : (box27489_9_gram7_run0.bind (run row27489Orientation.signs 24 0x319291329231913021303210917591749764926490739072953242515341762192704270213032105297617497649264)) = box27489_9_gram7_run32 := by decide +kernel

private theorem box27489_9_gram7_run : box27489_9_gram6_left.bind (run row27489Orientation.signs 56 0x31929132923191302130321091759174976492649073907295324251534176219270427021303210529761749764926490734251403196709270427043502130762032106094976490735073427142515341403176216021502196704350213061749764957350739670327076207310) = box27489_9_gram7_run32 :=
  run_from_eq row27489Orientation.signs 32 24 0x31929132923191302130321091759174976492649073907295324251534176219270427021303210529761749764926490734251403196709270427043502130762032106094976490735073427142515341403176216021502196704350213061749764957350739670327076207310 box27489_9_gram7_run0_eq (box27489_9_gram7_run32_eq)

def box27489_9_gram7 : Tree 12 := .close 56 0x31929132923191302130321091759174976492649073907295324251534176219270427021303210529761749764926490734251403196709270427043502130762032106094976490735073427142515341403176216021502196704350213061749764957350739670327076207310
private theorem box27489_9_gram7_checked : box27489_9_gram7.checkToFrom row27489Orientation.signs (fun _ => false) box27489_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box27489_9_gram7_run (by decide +kernel)

private def box27489_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_9_gram6_right.bind (run row27489Orientation.signs 8 0x70969764907360729670764076207310))).map Grid.toRows)
private def box27489_9_gram8_run0 : Option (Grid 12) := box27489_9_gram8_run0Rows.map Grid.ofRows
private theorem box27489_9_gram8_run0_eq : (box27489_9_gram6_right.bind (run row27489Orientation.signs 8 0x70969764907360729670764076207310)) = box27489_9_gram8_run0 := by decide +kernel

private theorem box27489_9_gram8_run : box27489_9_gram6_right.bind (run row27489Orientation.signs 8 0x70969764907360729670764076207310) = box27489_9_gram8_run0 :=
  box27489_9_gram8_run0_eq

def box27489_9_gram8 : Tree 12 := .close 8 0x70969764907360729670764076207310
private theorem box27489_9_gram8_checked : box27489_9_gram8.checkToFrom row27489Orientation.signs (fun _ => false) box27489_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box27489_9_gram8_run (by decide +kernel)

def box27489_9_gram6 : Tree 12 := .split 20 0x92535341609497649264403196704350954076206094504142314031967043507620609454714371 0 7 (66422207587548) box27489_9_gram7 box27489_9_gram8
private theorem box27489_9_gram6_checked : box27489_9_gram6.checkToFrom row27489Orientation.signs (fun _ => false) box27489_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box27489_9_gram6_run box27489_9_gram6_left_eq box27489_9_gram6_right_eq box27489_9_gram7_checked box27489_9_gram8_checked

def box27489_9_gram4 : Tree 12 := .split 10 0x5021967021303210213095736072327071307310 1 7 (-131952650780445) box27489_9_gram5 box27489_9_gram6
private theorem box27489_9_gram4_checked : box27489_9_gram4.checkToFrom row27489Orientation.signs (fun _ => false) box27489_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box27489_9_gram4_run box27489_9_gram4_left_eq box27489_9_gram4_right_eq box27489_9_gram5_checked box27489_9_gram6_checked

def box27489_9_gram2 : Tree 12 := .split 6 0x9541a1759173547171307310 0 7 (52053940679003) box27489_9_gram3 box27489_9_gram4
private theorem box27489_9_gram2_checked : box27489_9_gram2.checkToFrom row27489Orientation.signs (fun _ => false) box27489_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box27489_9_gram2_run box27489_9_gram2_left_eq box27489_9_gram2_right_eq box27489_9_gram3_checked box27489_9_gram4_checked

private def box27489_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_9_gram1_right.bind (run row27489Orientation.signs 10 0x9064907360727690967073106072703171307310))).map Grid.toRows)
private def box27489_9_gram9_run0 : Option (Grid 12) := box27489_9_gram9_run0Rows.map Grid.ofRows
private theorem box27489_9_gram9_run0_eq : (box27489_9_gram1_right.bind (run row27489Orientation.signs 10 0x9064907360727690967073106072703171307310)) = box27489_9_gram9_run0 := by decide +kernel

private theorem box27489_9_gram9_run : box27489_9_gram1_right.bind (run row27489Orientation.signs 10 0x9064907360727690967073106072703171307310) = box27489_9_gram9_run0 :=
  box27489_9_gram9_run0_eq

def box27489_9_gram9 : Tree 12 := .close 10 0x9064907360727690967073106072703171307310
private theorem box27489_9_gram9_checked : box27489_9_gram9.checkToFrom row27489Orientation.signs (fun _ => false) box27489_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box27489_9_gram9_run (by decide +kernel)

def box27489_9_gram1 : Tree 12 := .split 12 0x321050212130321021303210a287a7818271327170417621 0 7 (80790474496093) box27489_9_gram2 box27489_9_gram9
private theorem box27489_9_gram1_checked : box27489_9_gram1.checkToFrom row27489Orientation.signs (fun _ => false) box27489_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box27489_9_gram1_run box27489_9_gram1_left_eq box27489_9_gram1_right_eq box27489_9_gram2_checked box27489_9_gram9_checked

private def box27489_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_9_gram0_right.bind (run row27489Orientation.signs 3 0x609496719174))).map Grid.toRows)
private def box27489_9_gram10_run0 : Option (Grid 12) := box27489_9_gram10_run0Rows.map Grid.ofRows
private theorem box27489_9_gram10_run0_eq : (box27489_9_gram0_right.bind (run row27489Orientation.signs 3 0x609496719174)) = box27489_9_gram10_run0 := by decide +kernel

private theorem box27489_9_gram10_run : box27489_9_gram0_right.bind (run row27489Orientation.signs 3 0x609496719174) = box27489_9_gram10_run0 :=
  box27489_9_gram10_run0_eq

private def box27489_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_9_gram10_run0 0 0 0 7 (103916351400463) false).map Grid.toRows)
private def box27489_9_gram10_left : Option (Grid 12) := box27489_9_gram10_leftRows.map Grid.ofRows
private theorem box27489_9_gram10_left_eq : splitChild? row27489Orientation.signs box27489_9_gram10_run0 0 0 0 7 (103916351400463) false = box27489_9_gram10_left := by decide +kernel

private def box27489_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_9_gram10_run0 0 0 0 7 (103916351400463) true).map Grid.toRows)
private def box27489_9_gram10_right : Option (Grid 12) := box27489_9_gram10_rightRows.map Grid.ofRows
private theorem box27489_9_gram10_right_eq : splitChild? row27489Orientation.signs box27489_9_gram10_run0 0 0 0 7 (103916351400463) true = box27489_9_gram10_right := by decide +kernel

private theorem box27489_9_gram11_run : box27489_9_gram10_left.bind (run row27489Orientation.signs 0 0x0) = box27489_9_gram10_left :=
  run_from_zero row27489Orientation.signs 0 box27489_9_gram10_left

private def box27489_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_9_gram10_left 0 0 1 7 (-71752822415459) false).map Grid.toRows)
private def box27489_9_gram11_left : Option (Grid 12) := box27489_9_gram11_leftRows.map Grid.ofRows
private theorem box27489_9_gram11_left_eq : splitChild? row27489Orientation.signs box27489_9_gram10_left 0 0 1 7 (-71752822415459) false = box27489_9_gram11_left := by decide +kernel

private def box27489_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_9_gram10_left 0 0 1 7 (-71752822415459) true).map Grid.toRows)
private def box27489_9_gram11_right : Option (Grid 12) := box27489_9_gram11_rightRows.map Grid.ofRows
private theorem box27489_9_gram11_right_eq : splitChild? row27489Orientation.signs box27489_9_gram10_left 0 0 1 7 (-71752822415459) true = box27489_9_gram11_right := by decide +kernel

private theorem box27489_9_gram12_run : box27489_9_gram11_left.bind (run row27489Orientation.signs 0 0x0) = box27489_9_gram11_left :=
  run_from_zero row27489Orientation.signs 0 box27489_9_gram11_left

private def box27489_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_9_gram11_left 0 0 0 7 (63616879131188) false).map Grid.toRows)
private def box27489_9_gram12_left : Option (Grid 12) := box27489_9_gram12_leftRows.map Grid.ofRows
private theorem box27489_9_gram12_left_eq : splitChild? row27489Orientation.signs box27489_9_gram11_left 0 0 0 7 (63616879131188) false = box27489_9_gram12_left := by decide +kernel

private def box27489_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_9_gram11_left 0 0 0 7 (63616879131188) true).map Grid.toRows)
private def box27489_9_gram12_right : Option (Grid 12) := box27489_9_gram12_rightRows.map Grid.ofRows
private theorem box27489_9_gram12_right_eq : splitChild? row27489Orientation.signs box27489_9_gram11_left 0 0 0 7 (63616879131188) true = box27489_9_gram12_right := by decide +kernel

private def box27489_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_9_gram12_left.bind (run row27489Orientation.signs 32 0x32702130731032106394507370627621532160219670327071302130732073103210617470627621602132702130731032106174706276216021327021307310321061747062762160213270213073103210617470627621602132702130731032107062762160212130321061747621713021307320321021303210609496712130327091707310))).map Grid.toRows)
private def box27489_9_gram13_run0 : Option (Grid 12) := box27489_9_gram13_run0Rows.map Grid.ofRows
private theorem box27489_9_gram13_run0_eq : (box27489_9_gram12_left.bind (run row27489Orientation.signs 32 0x32702130731032106394507370627621532160219670327071302130732073103210617470627621602132702130731032106174706276216021327021307310321061747062762160213270213073103210617470627621602132702130731032107062762160212130321061747621713021307320321021303210609496712130327091707310)) = box27489_9_gram13_run0 := by decide +kernel

private def box27489_9_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_9_gram13_run0.bind (run row27489Orientation.signs 32 0x327021307310321063945073706276215321602196703270713021307320731032106174706276216021327021307310321061747062762160213270213073103210617470627621))).map Grid.toRows)
private def box27489_9_gram13_run32 : Option (Grid 12) := box27489_9_gram13_run32Rows.map Grid.ofRows
private theorem box27489_9_gram13_run32_eq : (box27489_9_gram13_run0.bind (run row27489Orientation.signs 32 0x327021307310321063945073706276215321602196703270713021307320731032106174706276216021327021307310321061747062762160213270213073103210617470627621)) = box27489_9_gram13_run32 := by decide +kernel

private def box27489_9_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_9_gram13_run32.bind (run row27489Orientation.signs 4 0x3270213073103210))).map Grid.toRows)
private def box27489_9_gram13_run64 : Option (Grid 12) := box27489_9_gram13_run64Rows.map Grid.ofRows
private theorem box27489_9_gram13_run64_eq : (box27489_9_gram13_run32.bind (run row27489Orientation.signs 4 0x3270213073103210)) = box27489_9_gram13_run64 := by decide +kernel

private theorem box27489_9_gram13_run : box27489_9_gram12_left.bind (run row27489Orientation.signs 68 0x32702130731032106394507370627621532160219670327071302130732073103210617470627621602132702130731032106174706276216021327021307310321061747062762160213270213073103210617470627621602132702130731032107062762160212130321061747621713021307320321021303210609496712130327091707310) = box27489_9_gram13_run64 :=
  run_from_eq row27489Orientation.signs 32 36 0x32702130731032106394507370627621532160219670327071302130732073103210617470627621602132702130731032106174706276216021327021307310321061747062762160213270213073103210617470627621602132702130731032107062762160212130321061747621713021307320321021303210609496712130327091707310 box27489_9_gram13_run0_eq (run_from_eq row27489Orientation.signs 32 4 0x327021307310321063945073706276215321602196703270713021307320731032106174706276216021327021307310321061747062762160213270213073103210617470627621 box27489_9_gram13_run32_eq (box27489_9_gram13_run64_eq))

private def box27489_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_9_gram13_run64 0 0 0 7 (44039193127441) false).map Grid.toRows)
private def box27489_9_gram13_left : Option (Grid 12) := box27489_9_gram13_leftRows.map Grid.ofRows
private theorem box27489_9_gram13_left_eq : splitChild? row27489Orientation.signs box27489_9_gram13_run64 0 0 0 7 (44039193127441) false = box27489_9_gram13_left := by decide +kernel

private def box27489_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_9_gram13_run64 0 0 0 7 (44039193127441) true).map Grid.toRows)
private def box27489_9_gram13_right : Option (Grid 12) := box27489_9_gram13_rightRows.map Grid.ofRows
private theorem box27489_9_gram13_right_eq : splitChild? row27489Orientation.signs box27489_9_gram13_run64 0 0 0 7 (44039193127441) true = box27489_9_gram13_right := by decide +kernel

private def box27489_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_9_gram13_left.bind (run row27489Orientation.signs 2 0x73207310))).map Grid.toRows)
private def box27489_9_gram14_run0 : Option (Grid 12) := box27489_9_gram14_run0Rows.map Grid.ofRows
private theorem box27489_9_gram14_run0_eq : (box27489_9_gram13_left.bind (run row27489Orientation.signs 2 0x73207310)) = box27489_9_gram14_run0 := by decide +kernel

private theorem box27489_9_gram14_run : box27489_9_gram13_left.bind (run row27489Orientation.signs 2 0x73207310) = box27489_9_gram14_run0 :=
  box27489_9_gram14_run0_eq

def box27489_9_gram14 : Tree 12 := .close 2 0x73207310
private theorem box27489_9_gram14_checked : box27489_9_gram14.checkToFrom row27489Orientation.signs (fun _ => false) box27489_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box27489_9_gram14_run (by decide +kernel)

private def box27489_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_9_gram13_right.bind (run row27489Orientation.signs 32 0x956396536372953265717641954176216521913071302130732061205310321063976094617497649264906496535471427150714251405195417621652163216021502195704270917073507640954071302130732053105210321063946094617497645471437150714071954176215021967063704370327071302130732073103210))).map Grid.toRows)
private def box27489_9_gram15_run0 : Option (Grid 12) := box27489_9_gram15_run0Rows.map Grid.ofRows
private theorem box27489_9_gram15_run0_eq : (box27489_9_gram13_right.bind (run row27489Orientation.signs 32 0x956396536372953265717641954176216521913071302130732061205310321063976094617497649264906496535471427150714251405195417621652163216021502195704270917073507640954071302130732053105210321063946094617497645471437150714071954176215021967063704370327071302130732073103210)) = box27489_9_gram15_run0 := by decide +kernel

private def box27489_9_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_9_gram15_run0.bind (run row27489Orientation.signs 32 0x9563965363729532657176419541762165219130713021307320612053103210639760946174976492649064965354714271507142514051954176216521632160215021))).map Grid.toRows)
private def box27489_9_gram15_run32 : Option (Grid 12) := box27489_9_gram15_run32Rows.map Grid.ofRows
private theorem box27489_9_gram15_run32_eq : (box27489_9_gram15_run0.bind (run row27489Orientation.signs 32 0x9563965363729532657176419541762165219130713021307320612053103210639760946174976492649064965354714271507142514051954176216521632160215021)) = box27489_9_gram15_run32 := by decide +kernel

private def box27489_9_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_9_gram15_run32.bind (run row27489Orientation.signs 2 0x95639653))).map Grid.toRows)
private def box27489_9_gram15_run64 : Option (Grid 12) := box27489_9_gram15_run64Rows.map Grid.ofRows
private theorem box27489_9_gram15_run64_eq : (box27489_9_gram15_run32.bind (run row27489Orientation.signs 2 0x95639653)) = box27489_9_gram15_run64 := by decide +kernel

private theorem box27489_9_gram15_run : box27489_9_gram13_right.bind (run row27489Orientation.signs 66 0x956396536372953265717641954176216521913071302130732061205310321063976094617497649264906496535471427150714251405195417621652163216021502195704270917073507640954071302130732053105210321063946094617497645471437150714071954176215021967063704370327071302130732073103210) = box27489_9_gram15_run64 :=
  run_from_eq row27489Orientation.signs 32 34 0x956396536372953265717641954176216521913071302130732061205310321063976094617497649264906496535471427150714251405195417621652163216021502195704270917073507640954071302130732053105210321063946094617497645471437150714071954176215021967063704370327071302130732073103210 box27489_9_gram15_run0_eq (run_from_eq row27489Orientation.signs 32 2 0x9563965363729532657176419541762165219130713021307320612053103210639760946174976492649064965354714271507142514051954176216521632160215021 box27489_9_gram15_run32_eq (box27489_9_gram15_run64_eq))

def box27489_9_gram15 : Tree 12 := .close 66 0x956396536372953265717641954176216521913071302130732061205310321063976094617497649264906496535471427150714251405195417621652163216021502195704270917073507640954071302130732053105210321063946094617497645471437150714071954176215021967063704370327071302130732073103210
private theorem box27489_9_gram15_checked : box27489_9_gram15.checkToFrom row27489Orientation.signs (fun _ => false) box27489_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box27489_9_gram15_run (by decide +kernel)

def box27489_9_gram13 : Tree 12 := .split 68 0x32702130731032106394507370627621532160219670327071302130732073103210617470627621602132702130731032106174706276216021327021307310321061747062762160213270213073103210617470627621602132702130731032107062762160212130321061747621713021307320321021303210609496712130327091707310 0 7 (44039193127441) box27489_9_gram14 box27489_9_gram15
private theorem box27489_9_gram13_checked : box27489_9_gram13.checkToFrom row27489Orientation.signs (fun _ => false) box27489_9_gram12_left = true :=
  Tree.checkToFrom_split_eq box27489_9_gram13_run box27489_9_gram13_left_eq box27489_9_gram13_right_eq box27489_9_gram14_checked box27489_9_gram15_checked

private theorem box27489_9_gram16_run : box27489_9_gram12_right.bind (run row27489Orientation.signs 0 0x0) = box27489_9_gram12_right :=
  run_from_zero row27489Orientation.signs 0 box27489_9_gram12_right

private def box27489_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_9_gram12_right 0 0 1 7 (-93841785647141) false).map Grid.toRows)
private def box27489_9_gram16_left : Option (Grid 12) := box27489_9_gram16_leftRows.map Grid.ofRows
private theorem box27489_9_gram16_left_eq : splitChild? row27489Orientation.signs box27489_9_gram12_right 0 0 1 7 (-93841785647141) false = box27489_9_gram16_left := by decide +kernel

private def box27489_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_9_gram12_right 0 0 1 7 (-93841785647141) true).map Grid.toRows)
private def box27489_9_gram16_right : Option (Grid 12) := box27489_9_gram16_rightRows.map Grid.ofRows
private theorem box27489_9_gram16_right_eq : splitChild? row27489Orientation.signs box27489_9_gram12_right 0 0 1 7 (-93841785647141) true = box27489_9_gram16_right := by decide +kernel

private def box27489_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_9_gram16_left.bind (run row27489Orientation.signs 28 0x9253976492649670762032104276607270622160764095407620609460725021967076407620609496707620609495419670607254717621))).map Grid.toRows)
private def box27489_9_gram17_run0 : Option (Grid 12) := box27489_9_gram17_run0Rows.map Grid.ofRows
private theorem box27489_9_gram17_run0_eq : (box27489_9_gram16_left.bind (run row27489Orientation.signs 28 0x9253976492649670762032104276607270622160764095407620609460725021967076407620609496707620609495419670607254717621)) = box27489_9_gram17_run0 := by decide +kernel

private theorem box27489_9_gram17_run : box27489_9_gram16_left.bind (run row27489Orientation.signs 28 0x9253976492649670762032104276607270622160764095407620609460725021967076407620609496707620609495419670607254717621) = box27489_9_gram17_run0 :=
  box27489_9_gram17_run0_eq

private def box27489_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_9_gram17_run0 0 0 0 7 (82204691149923) false).map Grid.toRows)
private def box27489_9_gram17_left : Option (Grid 12) := box27489_9_gram17_leftRows.map Grid.ofRows
private theorem box27489_9_gram17_left_eq : splitChild? row27489Orientation.signs box27489_9_gram17_run0 0 0 0 7 (82204691149923) false = box27489_9_gram17_left := by decide +kernel

private def box27489_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_9_gram17_run0 0 0 0 7 (82204691149923) true).map Grid.toRows)
private def box27489_9_gram17_right : Option (Grid 12) := box27489_9_gram17_rightRows.map Grid.ofRows
private theorem box27489_9_gram17_right_eq : splitChild? row27489Orientation.signs box27489_9_gram17_run0 0 0 0 7 (82204691149923) true = box27489_9_gram17_right := by decide +kernel

private def box27489_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_9_gram17_left.bind (run row27489Orientation.signs 24 0x976076206097709690769764607276909670762090766094976460727690967090769764607296707640762060944071))).map Grid.toRows)
private def box27489_9_gram18_run0 : Option (Grid 12) := box27489_9_gram18_run0Rows.map Grid.ofRows
private theorem box27489_9_gram18_run0_eq : (box27489_9_gram17_left.bind (run row27489Orientation.signs 24 0x976076206097709690769764607276909670762090766094976460727690967090769764607296707640762060944071)) = box27489_9_gram18_run0 := by decide +kernel

private theorem box27489_9_gram18_run : box27489_9_gram17_left.bind (run row27489Orientation.signs 24 0x976076206097709690769764607276909670762090766094976460727690967090769764607296707640762060944071) = box27489_9_gram18_run0 :=
  box27489_9_gram18_run0_eq

def box27489_9_gram18 : Tree 12 := .close 24 0x976076206097709690769764607276909670762090766094976460727690967090769764607296707640762060944071
private theorem box27489_9_gram18_checked : box27489_9_gram18.checkToFrom row27489Orientation.signs (fun _ => false) box27489_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box27489_9_gram18_run (by decide +kernel)

private def box27489_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_9_gram17_right.bind (run row27489Orientation.signs 4 0x9674976292707640))).map Grid.toRows)
private def box27489_9_gram19_run0 : Option (Grid 12) := box27489_9_gram19_run0Rows.map Grid.ofRows
private theorem box27489_9_gram19_run0_eq : (box27489_9_gram17_right.bind (run row27489Orientation.signs 4 0x9674976292707640)) = box27489_9_gram19_run0 := by decide +kernel

private theorem box27489_9_gram19_run : box27489_9_gram17_right.bind (run row27489Orientation.signs 4 0x9674976292707640) = box27489_9_gram19_run0 :=
  box27489_9_gram19_run0_eq

def box27489_9_gram19 : Tree 12 := .close 4 0x9674976292707640
private theorem box27489_9_gram19_checked : box27489_9_gram19.checkToFrom row27489Orientation.signs (fun _ => false) box27489_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box27489_9_gram19_run (by decide +kernel)

def box27489_9_gram17 : Tree 12 := .split 28 0x9253976492649670762032104276607270622160764095407620609460725021967076407620609496707620609495419670607254717621 0 7 (82204691149923) box27489_9_gram18 box27489_9_gram19
private theorem box27489_9_gram17_checked : box27489_9_gram17.checkToFrom row27489Orientation.signs (fun _ => false) box27489_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box27489_9_gram17_run box27489_9_gram17_left_eq box27489_9_gram17_right_eq box27489_9_gram18_checked box27489_9_gram19_checked

private def box27489_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_9_gram16_right.bind (run row27489Orientation.signs 32 0x907660729762706276909670927097607620907660949764926460727062407176909670762042769764925360727062764195419670327076207310617497649264607270627641967076203210427660949174617496702160762060946072967154717641))).map Grid.toRows)
private def box27489_9_gram20_run0 : Option (Grid 12) := box27489_9_gram20_run0Rows.map Grid.ofRows
private theorem box27489_9_gram20_run0_eq : (box27489_9_gram16_right.bind (run row27489Orientation.signs 32 0x907660729762706276909670927097607620907660949764926460727062407176909670762042769764925360727062764195419670327076207310617497649264607270627641967076203210427660949174617496702160762060946072967154717641)) = box27489_9_gram20_run0 := by decide +kernel

private def box27489_9_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_9_gram20_run0.bind (run row27489Orientation.signs 19 0x9076607297627062769096709270976076209076609497649264607270624071769096707620))).map Grid.toRows)
private def box27489_9_gram20_run32 : Option (Grid 12) := box27489_9_gram20_run32Rows.map Grid.ofRows
private theorem box27489_9_gram20_run32_eq : (box27489_9_gram20_run0.bind (run row27489Orientation.signs 19 0x9076607297627062769096709270976076209076609497649264607270624071769096707620)) = box27489_9_gram20_run32 := by decide +kernel

private theorem box27489_9_gram20_run : box27489_9_gram16_right.bind (run row27489Orientation.signs 51 0x907660729762706276909670927097607620907660949764926460727062407176909670762042769764925360727062764195419670327076207310617497649264607270627641967076203210427660949174617496702160762060946072967154717641) = box27489_9_gram20_run32 :=
  run_from_eq row27489Orientation.signs 32 19 0x907660729762706276909670927097607620907660949764926460727062407176909670762042769764925360727062764195419670327076207310617497649264607270627641967076203210427660949174617496702160762060946072967154717641 box27489_9_gram20_run0_eq (box27489_9_gram20_run32_eq)

def box27489_9_gram20 : Tree 12 := .close 51 0x907660729762706276909670927097607620907660949764926460727062407176909670762042769764925360727062764195419670327076207310617497649264607270627641967076203210427660949174617496702160762060946072967154717641
private theorem box27489_9_gram20_checked : box27489_9_gram20.checkToFrom row27489Orientation.signs (fun _ => false) box27489_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box27489_9_gram20_run (by decide +kernel)

def box27489_9_gram16 : Tree 12 := .split 0 0x0 1 7 (-93841785647141) box27489_9_gram17 box27489_9_gram20
private theorem box27489_9_gram16_checked : box27489_9_gram16.checkToFrom row27489Orientation.signs (fun _ => false) box27489_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box27489_9_gram16_run box27489_9_gram16_left_eq box27489_9_gram16_right_eq box27489_9_gram17_checked box27489_9_gram20_checked

def box27489_9_gram12 : Tree 12 := .split 0 0x0 0 7 (63616879131188) box27489_9_gram13 box27489_9_gram16
private theorem box27489_9_gram12_checked : box27489_9_gram12.checkToFrom row27489Orientation.signs (fun _ => false) box27489_9_gram11_left = true :=
  Tree.checkToFrom_split_eq box27489_9_gram12_run box27489_9_gram12_left_eq box27489_9_gram12_right_eq box27489_9_gram13_checked box27489_9_gram16_checked

private def box27489_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_9_gram11_right.bind (run row27489Orientation.signs 12 0x716476212130321032702150731070626094967176419170))).map Grid.toRows)
private def box27489_9_gram21_run0 : Option (Grid 12) := box27489_9_gram21_run0Rows.map Grid.ofRows
private theorem box27489_9_gram21_run0_eq : (box27489_9_gram11_right.bind (run row27489Orientation.signs 12 0x716476212130321032702150731070626094967176419170)) = box27489_9_gram21_run0 := by decide +kernel

private theorem box27489_9_gram21_run : box27489_9_gram11_right.bind (run row27489Orientation.signs 12 0x716476212130321032702150731070626094967176419170) = box27489_9_gram21_run0 :=
  box27489_9_gram21_run0_eq

def box27489_9_gram21 : Tree 12 := .close 12 0x716476212130321032702150731070626094967176419170
private theorem box27489_9_gram21_checked : box27489_9_gram21.checkToFrom row27489Orientation.signs (fun _ => false) box27489_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box27489_9_gram21_run (by decide +kernel)

def box27489_9_gram11 : Tree 12 := .split 0 0x0 1 7 (-71752822415459) box27489_9_gram12 box27489_9_gram21
private theorem box27489_9_gram11_checked : box27489_9_gram11.checkToFrom row27489Orientation.signs (fun _ => false) box27489_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box27489_9_gram11_run box27489_9_gram11_left_eq box27489_9_gram11_right_eq box27489_9_gram12_checked box27489_9_gram21_checked

private def box27489_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_9_gram10_right.bind (run row27489Orientation.signs 8 0x90646072769096707620607270627640))).map Grid.toRows)
private def box27489_9_gram22_run0 : Option (Grid 12) := box27489_9_gram22_run0Rows.map Grid.ofRows
private theorem box27489_9_gram22_run0_eq : (box27489_9_gram10_right.bind (run row27489Orientation.signs 8 0x90646072769096707620607270627640)) = box27489_9_gram22_run0 := by decide +kernel

private theorem box27489_9_gram22_run : box27489_9_gram10_right.bind (run row27489Orientation.signs 8 0x90646072769096707620607270627640) = box27489_9_gram22_run0 :=
  box27489_9_gram22_run0_eq

def box27489_9_gram22 : Tree 12 := .close 8 0x90646072769096707620607270627640
private theorem box27489_9_gram22_checked : box27489_9_gram22.checkToFrom row27489Orientation.signs (fun _ => false) box27489_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box27489_9_gram22_run (by decide +kernel)

def box27489_9_gram10 : Tree 12 := .split 3 0x609496719174 0 7 (103916351400463) box27489_9_gram11 box27489_9_gram22
private theorem box27489_9_gram10_checked : box27489_9_gram10.checkToFrom row27489Orientation.signs (fun _ => false) box27489_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27489_9_gram10_run box27489_9_gram10_left_eq box27489_9_gram10_right_eq box27489_9_gram11_checked box27489_9_gram22_checked

def box27489_9_gram0 : Tree 12 := .split 0 0x0 1 7 (-115930748878822) box27489_9_gram1 box27489_9_gram10
private theorem box27489_9_gram0_checked : box27489_9_gram0.checkToFrom row27489Orientation.signs (fun _ => false) box27489_9_start = true :=
  Tree.checkToFrom_split_eq box27489_9_gram0_run box27489_9_gram0_left_eq box27489_9_gram0_right_eq box27489_9_gram1_checked box27489_9_gram10_checked

def box27489_9 : CoherenceTree 12 := .box box27489_9_gram0

theorem box27489_9_checked : box27489_9.withAngles row27489Pattern row27489Orientation.signs row27489Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27489Pattern) (s := row27489Orientation.signs) (cuts := row27489Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27489_9_gram0)
    box27489_9_start_eq box27489_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
