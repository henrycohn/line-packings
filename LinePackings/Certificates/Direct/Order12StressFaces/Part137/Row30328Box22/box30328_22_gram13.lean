module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.Bounds

/-! # Gram checks for row 30328 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_22_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram12_left.bind (run row30328Orientation.signs 3 0xb051a0512150))).map Grid.toRows)
private def box30328_22_gram13_run0 : Option (Grid 12) := box30328_22_gram13_run0Rows.map Grid.ofRows
private theorem box30328_22_gram13_run0_eq : (box30328_22_gram12_left.bind (run row30328Orientation.signs 3 0xb051a0512150)) = box30328_22_gram13_run0 := by decide +kernel

private theorem box30328_22_gram13_run : box30328_22_gram12_left.bind (run row30328Orientation.signs 3 0xb051a0512150) = box30328_22_gram13_run0 :=
  box30328_22_gram13_run0_eq

private def box30328_22_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram13_run0 0 0 0 7 (93948630028776) false).map Grid.toRows)
private def box30328_22_gram13_left : Option (Grid 12) := box30328_22_gram13_leftRows.map Grid.ofRows
private theorem box30328_22_gram13_left_eq : splitChild? row30328Orientation.signs box30328_22_gram13_run0 0 0 0 7 (93948630028776) false = box30328_22_gram13_left := by decide +kernel

private def box30328_22_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram13_run0 0 0 0 7 (93948630028776) true).map Grid.toRows)
private def box30328_22_gram13_right : Option (Grid 12) := box30328_22_gram13_rightRows.map Grid.ofRows
private theorem box30328_22_gram13_right_eq : splitChild? row30328Orientation.signs box30328_22_gram13_run0 0 0 0 7 (93948630028776) true = box30328_22_gram13_right := by decide +kernel

private def box30328_22_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram13_left.bind (run row30328Orientation.signs 4 0xa07272a0a07272a0))).map Grid.toRows)
private def box30328_22_gram14_run0 : Option (Grid 12) := box30328_22_gram14_run0Rows.map Grid.ofRows
private theorem box30328_22_gram14_run0_eq : (box30328_22_gram13_left.bind (run row30328Orientation.signs 4 0xa07272a0a07272a0)) = box30328_22_gram14_run0 := by decide +kernel

private theorem box30328_22_gram14_run : box30328_22_gram13_left.bind (run row30328Orientation.signs 4 0xa07272a0a07272a0) = box30328_22_gram14_run0 :=
  box30328_22_gram14_run0_eq

private def box30328_22_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram14_run0 0 0 5 7 (-187146056203559) false).map Grid.toRows)
private def box30328_22_gram14_left : Option (Grid 12) := box30328_22_gram14_leftRows.map Grid.ofRows
private theorem box30328_22_gram14_left_eq : splitChild? row30328Orientation.signs box30328_22_gram14_run0 0 0 5 7 (-187146056203559) false = box30328_22_gram14_left := by decide +kernel

private def box30328_22_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram14_run0 0 0 5 7 (-187146056203559) true).map Grid.toRows)
private def box30328_22_gram14_right : Option (Grid 12) := box30328_22_gram14_rightRows.map Grid.ofRows
private theorem box30328_22_gram14_right_eq : splitChild? row30328Orientation.signs box30328_22_gram14_run0 0 0 5 7 (-187146056203559) true = box30328_22_gram14_right := by decide +kernel

private def box30328_22_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram14_left.bind (run row30328Orientation.signs 32 0x82b674834283865382536372873265325320321063b843b882b6b37587a3a8538653a3726372653253203120b3107210321063b8865363723150652053203120321063b853b731b78653b3a06320532071203120a372a072605265b063707210321053b731b76072b071b3a0217071203120721072b571a5a3726372a072b052b271a05132702170a1207120721072b5b073a072b271a051b3a07120721071a5b073a120b3a2a372a07232707120721071a5b052a0517120a8b572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_22_gram15_run0 : Option (Grid 12) := box30328_22_gram15_run0Rows.map Grid.ofRows
private theorem box30328_22_gram15_run0_eq : (box30328_22_gram14_left.bind (run row30328Orientation.signs 32 0x82b674834283865382536372873265325320321063b843b882b6b37587a3a8538653a3726372653253203120b3107210321063b8865363723150652053203120321063b853b731b78653b3a06320532071203120a372a072605265b063707210321053b731b76072b071b3a0217071203120721072b571a5a3726372a072b052b271a05132702170a1207120721072b5b073a072b271a051b3a07120721071a5b073a120b3a2a372a07232707120721071a5b052a0517120a8b572b5a1b5b2a5ba75)) = box30328_22_gram15_run0 := by decide +kernel

private def box30328_22_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram15_run0.bind (run row30328Orientation.signs 32 0x82b674834283865382536372873265325320321063b843b882b6b37587a3a8538653a3726372653253203120b3107210321063b8865363723150652053203120321063b853b731b78653b3a06320532071203120a372a072605265b063707210321053b731b76072b071b3a0217071203120721072b571a5a3726372a072b052b271))).map Grid.toRows)
private def box30328_22_gram15_run32 : Option (Grid 12) := box30328_22_gram15_run32Rows.map Grid.ofRows
private theorem box30328_22_gram15_run32_eq : (box30328_22_gram15_run0.bind (run row30328Orientation.signs 32 0x82b674834283865382536372873265325320321063b843b882b6b37587a3a8538653a3726372653253203120b3107210321063b8865363723150652053203120321063b853b731b78653b3a06320532071203120a372a072605265b063707210321053b731b76072b071b3a0217071203120721072b571a5a3726372a072b052b271)) = box30328_22_gram15_run32 := by decide +kernel

private def box30328_22_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram15_run32.bind (run row30328Orientation.signs 32 0x82b674834283865382536372873265325320321063b843b882b6b37587a3a8538653a3726372653253203120b3107210321063b88653637231506520532031203210))).map Grid.toRows)
private def box30328_22_gram15_run64 : Option (Grid 12) := box30328_22_gram15_run64Rows.map Grid.ofRows
private theorem box30328_22_gram15_run64_eq : (box30328_22_gram15_run32.bind (run row30328Orientation.signs 32 0x82b674834283865382536372873265325320321063b843b882b6b37587a3a8538653a3726372653253203120b3107210321063b88653637231506520532031203210)) = box30328_22_gram15_run64 := by decide +kernel

private def box30328_22_gram15_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram15_run64.bind (run row30328Orientation.signs 1 0x82b6))).map Grid.toRows)
private def box30328_22_gram15_run96 : Option (Grid 12) := box30328_22_gram15_run96Rows.map Grid.ofRows
private theorem box30328_22_gram15_run96_eq : (box30328_22_gram15_run64.bind (run row30328Orientation.signs 1 0x82b6)) = box30328_22_gram15_run96 := by decide +kernel

private theorem box30328_22_gram15_run : box30328_22_gram14_left.bind (run row30328Orientation.signs 97 0x82b674834283865382536372873265325320321063b843b882b6b37587a3a8538653a3726372653253203120b3107210321063b8865363723150652053203120321063b853b731b78653b3a06320532071203120a372a072605265b063707210321053b731b76072b071b3a0217071203120721072b571a5a3726372a072b052b271a05132702170a1207120721072b5b073a072b271a051b3a07120721071a5b073a120b3a2a372a07232707120721071a5b052a0517120a8b572b5a1b5b2a5ba75) = box30328_22_gram15_run96 :=
  run_from_eq row30328Orientation.signs 32 65 0x82b674834283865382536372873265325320321063b843b882b6b37587a3a8538653a3726372653253203120b3107210321063b8865363723150652053203120321063b853b731b78653b3a06320532071203120a372a072605265b063707210321053b731b76072b071b3a0217071203120721072b571a5a3726372a072b052b271a05132702170a1207120721072b5b073a072b271a051b3a07120721071a5b073a120b3a2a372a07232707120721071a5b052a0517120a8b572b5a1b5b2a5ba75 box30328_22_gram15_run0_eq (run_from_eq row30328Orientation.signs 32 33 0x82b674834283865382536372873265325320321063b843b882b6b37587a3a8538653a3726372653253203120b3107210321063b8865363723150652053203120321063b853b731b78653b3a06320532071203120a372a072605265b063707210321053b731b76072b071b3a0217071203120721072b571a5a3726372a072b052b271 box30328_22_gram15_run32_eq (run_from_eq row30328Orientation.signs 32 1 0x82b674834283865382536372873265325320321063b843b882b6b37587a3a8538653a3726372653253203120b3107210321063b88653637231506520532031203210 box30328_22_gram15_run64_eq (box30328_22_gram15_run96_eq)))

private def box30328_22_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram15_run96 0 0 0 5 (82539853424829) false).map Grid.toRows)
private def box30328_22_gram15_left : Option (Grid 12) := box30328_22_gram15_leftRows.map Grid.ofRows
private theorem box30328_22_gram15_left_eq : splitChild? row30328Orientation.signs box30328_22_gram15_run96 0 0 0 5 (82539853424829) false = box30328_22_gram15_left := by decide +kernel

private def box30328_22_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram15_run96 0 0 0 5 (82539853424829) true).map Grid.toRows)
private def box30328_22_gram15_right : Option (Grid 12) := box30328_22_gram15_rightRows.map Grid.ofRows
private theorem box30328_22_gram15_right_eq : splitChild? row30328Orientation.signs box30328_22_gram15_run96 0 0 0 5 (82539853424829) true = box30328_22_gram15_right := by decide +kernel

private def box30328_22_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram15_left.bind (run row30328Orientation.signs 3 0x657076506520))).map Grid.toRows)
private def box30328_22_gram16_run0 : Option (Grid 12) := box30328_22_gram16_run0Rows.map Grid.ofRows
private theorem box30328_22_gram16_run0_eq : (box30328_22_gram15_left.bind (run row30328Orientation.signs 3 0x657076506520)) = box30328_22_gram16_run0 := by decide +kernel

private theorem box30328_22_gram16_run : box30328_22_gram15_left.bind (run row30328Orientation.signs 3 0x657076506520) = box30328_22_gram16_run0 :=
  box30328_22_gram16_run0_eq

def box30328_22_gram16 : Tree 12 := .close 3 0x657076506520
private theorem box30328_22_gram16_checked : box30328_22_gram16.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram15_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram16_run (by decide +kernel)

private def box30328_22_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram15_right.bind (run row30328Orientation.signs 31 0x634164a963b8865343a24382a37263726172a632a432427142317480713031207210321063b88765a253805343a243828052427142314031315021503120))).map Grid.toRows)
private def box30328_22_gram17_run0 : Option (Grid 12) := box30328_22_gram17_run0Rows.map Grid.ofRows
private theorem box30328_22_gram17_run0_eq : (box30328_22_gram15_right.bind (run row30328Orientation.signs 31 0x634164a963b8865343a24382a37263726172a632a432427142317480713031207210321063b88765a253805343a243828052427142314031315021503120)) = box30328_22_gram17_run0 := by decide +kernel

private theorem box30328_22_gram17_run : box30328_22_gram15_right.bind (run row30328Orientation.signs 31 0x634164a963b8865343a24382a37263726172a632a432427142317480713031207210321063b88765a253805343a243828052427142314031315021503120) = box30328_22_gram17_run0 :=
  box30328_22_gram17_run0_eq

def box30328_22_gram17 : Tree 12 := .close 31 0x634164a963b8865343a24382a37263726172a632a432427142317480713031207210321063b88765a253805343a243828052427142314031315021503120
private theorem box30328_22_gram17_checked : box30328_22_gram17.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram15_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram17_run (by decide +kernel)

def box30328_22_gram15 : Tree 12 := .split 97 0x82b674834283865382536372873265325320321063b843b882b6b37587a3a8538653a3726372653253203120b3107210321063b8865363723150652053203120321063b853b731b78653b3a06320532071203120a372a072605265b063707210321053b731b76072b071b3a0217071203120721072b571a5a3726372a072b052b271a05132702170a1207120721072b5b073a072b271a051b3a07120721071a5b073a120b3a2a372a07232707120721071a5b052a0517120a8b572b5a1b5b2a5ba75 0 5 (82539853424829) box30328_22_gram16 box30328_22_gram17
private theorem box30328_22_gram15_checked : box30328_22_gram15.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram14_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram15_run box30328_22_gram15_left_eq box30328_22_gram15_right_eq box30328_22_gram16_checked box30328_22_gram17_checked

private def box30328_22_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram14_right.bind (run row30328Orientation.signs 10 0xa075a072a05172a0a0b7b0a772b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_22_gram18_run0 : Option (Grid 12) := box30328_22_gram18_run0Rows.map Grid.ofRows
private theorem box30328_22_gram18_run0_eq : (box30328_22_gram14_right.bind (run row30328Orientation.signs 10 0xa075a072a05172a0a0b7b0a772b5a1b5b2a5ba75)) = box30328_22_gram18_run0 := by decide +kernel

private theorem box30328_22_gram18_run : box30328_22_gram14_right.bind (run row30328Orientation.signs 10 0xa075a072a05172a0a0b7b0a772b5a1b5b2a5ba75) = box30328_22_gram18_run0 :=
  box30328_22_gram18_run0_eq

def box30328_22_gram18 : Tree 12 := .close 10 0xa075a072a05172a0a0b7b0a772b5a1b5b2a5ba75
private theorem box30328_22_gram18_checked : box30328_22_gram18.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram14_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram18_run (by decide +kernel)

def box30328_22_gram14 : Tree 12 := .split 4 0xa07272a0a07272a0 5 7 (-187146056203559) box30328_22_gram15 box30328_22_gram18
private theorem box30328_22_gram14_checked : box30328_22_gram14.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram13_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram14_run box30328_22_gram14_left_eq box30328_22_gram14_right_eq box30328_22_gram15_checked box30328_22_gram18_checked

private def box30328_22_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram13_right.bind (run row30328Orientation.signs 2 0x80737230))).map Grid.toRows)
private def box30328_22_gram19_run0 : Option (Grid 12) := box30328_22_gram19_run0Rows.map Grid.ofRows
private theorem box30328_22_gram19_run0_eq : (box30328_22_gram13_right.bind (run row30328Orientation.signs 2 0x80737230)) = box30328_22_gram19_run0 := by decide +kernel

private theorem box30328_22_gram19_run : box30328_22_gram13_right.bind (run row30328Orientation.signs 2 0x80737230) = box30328_22_gram19_run0 :=
  box30328_22_gram19_run0_eq

private def box30328_22_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram19_run0 0 0 5 7 (-187146056203559) false).map Grid.toRows)
private def box30328_22_gram19_left : Option (Grid 12) := box30328_22_gram19_leftRows.map Grid.ofRows
private theorem box30328_22_gram19_left_eq : splitChild? row30328Orientation.signs box30328_22_gram19_run0 0 0 5 7 (-187146056203559) false = box30328_22_gram19_left := by decide +kernel

private def box30328_22_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram19_run0 0 0 5 7 (-187146056203559) true).map Grid.toRows)
private def box30328_22_gram19_right : Option (Grid 12) := box30328_22_gram19_rightRows.map Grid.ofRows
private theorem box30328_22_gram19_right_eq : splitChild? row30328Orientation.signs box30328_22_gram19_run0 0 0 5 7 (-187146056203559) true = box30328_22_gram19_right := by decide +kernel

private def box30328_22_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram19_left.bind (run row30328Orientation.signs 8 0x71a572b5a1b5b2a5ba75637232707250))).map Grid.toRows)
private def box30328_22_gram20_run0 : Option (Grid 12) := box30328_22_gram20_run0Rows.map Grid.ofRows
private theorem box30328_22_gram20_run0_eq : (box30328_22_gram19_left.bind (run row30328Orientation.signs 8 0x71a572b5a1b5b2a5ba75637232707250)) = box30328_22_gram20_run0 := by decide +kernel

private theorem box30328_22_gram20_run : box30328_22_gram19_left.bind (run row30328Orientation.signs 8 0x71a572b5a1b5b2a5ba75637232707250) = box30328_22_gram20_run0 :=
  box30328_22_gram20_run0_eq

private def box30328_22_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram20_run0 0 0 0 5 (82539853424829) false).map Grid.toRows)
private def box30328_22_gram20_left : Option (Grid 12) := box30328_22_gram20_leftRows.map Grid.ofRows
private theorem box30328_22_gram20_left_eq : splitChild? row30328Orientation.signs box30328_22_gram20_run0 0 0 0 5 (82539853424829) false = box30328_22_gram20_left := by decide +kernel

private def box30328_22_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram20_run0 0 0 0 5 (82539853424829) true).map Grid.toRows)
private def box30328_22_gram20_right : Option (Grid 12) := box30328_22_gram20_rightRows.map Grid.ofRows
private theorem box30328_22_gram20_right_eq : splitChild? row30328Orientation.signs box30328_22_gram20_run0 0 0 0 5 (82539853424829) true = box30328_22_gram20_right := by decide +kernel

private def box30328_22_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram20_left.bind (run row30328Orientation.signs 4 0x7120b052a0512150))).map Grid.toRows)
private def box30328_22_gram21_run0 : Option (Grid 12) := box30328_22_gram21_run0Rows.map Grid.ofRows
private theorem box30328_22_gram21_run0_eq : (box30328_22_gram20_left.bind (run row30328Orientation.signs 4 0x7120b052a0512150)) = box30328_22_gram21_run0 := by decide +kernel

private theorem box30328_22_gram21_run : box30328_22_gram20_left.bind (run row30328Orientation.signs 4 0x7120b052a0512150) = box30328_22_gram21_run0 :=
  box30328_22_gram21_run0_eq

private def box30328_22_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram21_run0 0 0 0 7 (105357406632722) false).map Grid.toRows)
private def box30328_22_gram21_left : Option (Grid 12) := box30328_22_gram21_leftRows.map Grid.ofRows
private theorem box30328_22_gram21_left_eq : splitChild? row30328Orientation.signs box30328_22_gram21_run0 0 0 0 7 (105357406632722) false = box30328_22_gram21_left := by decide +kernel

private def box30328_22_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram21_run0 0 0 0 7 (105357406632722) true).map Grid.toRows)
private def box30328_22_gram21_right : Option (Grid 12) := box30328_22_gram21_rightRows.map Grid.ofRows
private theorem box30328_22_gram21_right_eq : splitChild? row30328Orientation.signs box30328_22_gram21_run0 0 0 0 7 (105357406632722) true = box30328_22_gram21_right := by decide +kernel

private def box30328_22_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram21_left.bind (run row30328Orientation.signs 16 0x70b5b075b073b052b3505320b21053b7b073b3a0b073b3a2a372a07232707210))).map Grid.toRows)
private def box30328_22_gram22_run0 : Option (Grid 12) := box30328_22_gram22_run0Rows.map Grid.ofRows
private theorem box30328_22_gram22_run0_eq : (box30328_22_gram21_left.bind (run row30328Orientation.signs 16 0x70b5b075b073b052b3505320b21053b7b073b3a0b073b3a2a372a07232707210)) = box30328_22_gram22_run0 := by decide +kernel

private theorem box30328_22_gram22_run : box30328_22_gram21_left.bind (run row30328Orientation.signs 16 0x70b5b075b073b052b3505320b21053b7b073b3a0b073b3a2a372a07232707210) = box30328_22_gram22_run0 :=
  box30328_22_gram22_run0_eq

def box30328_22_gram22 : Tree 12 := .close 16 0x70b5b075b073b052b3505320b21053b7b073b3a0b073b3a2a372a07232707210
private theorem box30328_22_gram22_checked : box30328_22_gram22.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram21_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram22_run (by decide +kernel)

private def box30328_22_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram21_right.bind (run row30328Orientation.signs 32 0x85738563637287628732763282305320321063b853b782b672b586538053635265b0b350b250315053203120b210321053b731b771a5b073b052b3a0b2a06370a12071203120b073b3a26572a3726372a072607232707230))).map Grid.toRows)
private def box30328_22_gram23_run0 : Option (Grid 12) := box30328_22_gram23_run0Rows.map Grid.ofRows
private theorem box30328_22_gram23_run0_eq : (box30328_22_gram21_right.bind (run row30328Orientation.signs 32 0x85738563637287628732763282305320321063b853b782b672b586538053635265b0b350b250315053203120b210321053b731b771a5b073b052b3a0b2a06370a12071203120b073b3a26572a3726372a072607232707230)) = box30328_22_gram23_run0 := by decide +kernel

private def box30328_22_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram23_run0.bind (run row30328Orientation.signs 12 0x85738563637287628732763282305320321063b853b782b6))).map Grid.toRows)
private def box30328_22_gram23_run32 : Option (Grid 12) := box30328_22_gram23_run32Rows.map Grid.ofRows
private theorem box30328_22_gram23_run32_eq : (box30328_22_gram23_run0.bind (run row30328Orientation.signs 12 0x85738563637287628732763282305320321063b853b782b6)) = box30328_22_gram23_run32 := by decide +kernel

private theorem box30328_22_gram23_run : box30328_22_gram21_right.bind (run row30328Orientation.signs 44 0x85738563637287628732763282305320321063b853b782b672b586538053635265b0b350b250315053203120b210321053b731b771a5b073b052b3a0b2a06370a12071203120b073b3a26572a3726372a072607232707230) = box30328_22_gram23_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x85738563637287628732763282305320321063b853b782b672b586538053635265b0b350b250315053203120b210321053b731b771a5b073b052b3a0b2a06370a12071203120b073b3a26572a3726372a072607232707230 box30328_22_gram23_run0_eq (box30328_22_gram23_run32_eq)

def box30328_22_gram23 : Tree 12 := .close 44 0x85738563637287628732763282305320321063b853b782b672b586538053635265b0b350b250315053203120b210321053b731b771a5b073b052b3a0b2a06370a12071203120b073b3a26572a3726372a072607232707230
private theorem box30328_22_gram23_checked : box30328_22_gram23.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram21_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram23_run (by decide +kernel)

def box30328_22_gram21 : Tree 12 := .split 4 0x7120b052a0512150 0 7 (105357406632722) box30328_22_gram22 box30328_22_gram23
private theorem box30328_22_gram21_checked : box30328_22_gram21.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram20_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram21_run box30328_22_gram21_left_eq box30328_22_gram21_right_eq box30328_22_gram22_checked box30328_22_gram23_checked

private def box30328_22_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram20_right.bind (run row30328Orientation.signs 5 0x7120b0524251a0512150))).map Grid.toRows)
private def box30328_22_gram24_run0 : Option (Grid 12) := box30328_22_gram24_run0Rows.map Grid.ofRows
private theorem box30328_22_gram24_run0_eq : (box30328_22_gram20_right.bind (run row30328Orientation.signs 5 0x7120b0524251a0512150)) = box30328_22_gram24_run0 := by decide +kernel

private theorem box30328_22_gram24_run : box30328_22_gram20_right.bind (run row30328Orientation.signs 5 0x7120b0524251a0512150) = box30328_22_gram24_run0 :=
  box30328_22_gram24_run0_eq

private def box30328_22_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram24_run0 0 0 0 7 (105357406632722) false).map Grid.toRows)
private def box30328_22_gram24_left : Option (Grid 12) := box30328_22_gram24_leftRows.map Grid.ofRows
private theorem box30328_22_gram24_left_eq : splitChild? row30328Orientation.signs box30328_22_gram24_run0 0 0 0 7 (105357406632722) false = box30328_22_gram24_left := by decide +kernel

private def box30328_22_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram24_run0 0 0 0 7 (105357406632722) true).map Grid.toRows)
private def box30328_22_gram24_right : Option (Grid 12) := box30328_22_gram24_rightRows.map Grid.ofRows
private theorem box30328_22_gram24_right_eq : splitChild? row30328Orientation.signs box30328_22_gram24_run0 0 0 0 7 (105357406632722) true = box30328_22_gram24_right := by decide +kernel

private def box30328_22_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram24_left.bind (run row30328Orientation.signs 32 0x328442a34283a25343a24382a3724271423174803120321043b88276b375b483748372638653a253805343a2a3726372b3528732653242714231403171305320312074107210321063b843b882b68653403165b0b3706370315071306520632053203120321043b853b731b7b0736072b052605274b165b0b3a071203120b2107210321031b771a5b073a372a0726072b052a051b3a03270a12071203120b210721071a5b073b3a2a372a172a072327071207210))).map Grid.toRows)
private def box30328_22_gram25_run0 : Option (Grid 12) := box30328_22_gram25_run0Rows.map Grid.ofRows
private theorem box30328_22_gram25_run0_eq : (box30328_22_gram24_left.bind (run row30328Orientation.signs 32 0x328442a34283a25343a24382a3724271423174803120321043b88276b375b483748372638653a253805343a2a3726372b3528732653242714231403171305320312074107210321063b843b882b68653403165b0b3706370315071306520632053203120321043b853b731b7b0736072b052605274b165b0b3a071203120b2107210321031b771a5b073a372a0726072b052a051b3a03270a12071203120b210721071a5b073b3a2a372a172a072327071207210)) = box30328_22_gram25_run0 := by decide +kernel

private def box30328_22_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram25_run0.bind (run row30328Orientation.signs 32 0x328442a34283a25343a24382a3724271423174803120321043b88276b375b483748372638653a253805343a2a3726372b3528732653242714231403171305320312074107210321063b843b882b68653403165b0b3706370315071306520632053203120321043b853b731b7b0736072b0526052))).map Grid.toRows)
private def box30328_22_gram25_run32 : Option (Grid 12) := box30328_22_gram25_run32Rows.map Grid.ofRows
private theorem box30328_22_gram25_run32_eq : (box30328_22_gram25_run0.bind (run row30328Orientation.signs 32 0x328442a34283a25343a24382a3724271423174803120321043b88276b375b483748372638653a253805343a2a3726372b3528732653242714231403171305320312074107210321063b843b882b68653403165b0b3706370315071306520632053203120321043b853b731b7b0736072b0526052)) = box30328_22_gram25_run32 := by decide +kernel

private def box30328_22_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram25_run32.bind (run row30328Orientation.signs 26 0x328442a34283a25343a24382a3724271423174803120321043b88276b375b483748372638653a253805343a2a3726372b3528732))).map Grid.toRows)
private def box30328_22_gram25_run64 : Option (Grid 12) := box30328_22_gram25_run64Rows.map Grid.ofRows
private theorem box30328_22_gram25_run64_eq : (box30328_22_gram25_run32.bind (run row30328Orientation.signs 26 0x328442a34283a25343a24382a3724271423174803120321043b88276b375b483748372638653a253805343a2a3726372b3528732)) = box30328_22_gram25_run64 := by decide +kernel

private theorem box30328_22_gram25_run : box30328_22_gram24_left.bind (run row30328Orientation.signs 90 0x328442a34283a25343a24382a3724271423174803120321043b88276b375b483748372638653a253805343a2a3726372b3528732653242714231403171305320312074107210321063b843b882b68653403165b0b3706370315071306520632053203120321043b853b731b7b0736072b052605274b165b0b3a071203120b2107210321031b771a5b073a372a0726072b052a051b3a03270a12071203120b210721071a5b073b3a2a372a172a072327071207210) = box30328_22_gram25_run64 :=
  run_from_eq row30328Orientation.signs 32 58 0x328442a34283a25343a24382a3724271423174803120321043b88276b375b483748372638653a253805343a2a3726372b3528732653242714231403171305320312074107210321063b843b882b68653403165b0b3706370315071306520632053203120321043b853b731b7b0736072b052605274b165b0b3a071203120b2107210321031b771a5b073a372a0726072b052a051b3a03270a12071203120b210721071a5b073b3a2a372a172a072327071207210 box30328_22_gram25_run0_eq (run_from_eq row30328Orientation.signs 32 26 0x328442a34283a25343a24382a3724271423174803120321043b88276b375b483748372638653a253805343a2a3726372b3528732653242714231403171305320312074107210321063b843b882b68653403165b0b3706370315071306520632053203120321043b853b731b7b0736072b0526052 box30328_22_gram25_run32_eq (box30328_22_gram25_run64_eq))

def box30328_22_gram25 : Tree 12 := .close 90 0x328442a34283a25343a24382a3724271423174803120321043b88276b375b483748372638653a253805343a2a3726372b3528732653242714231403171305320312074107210321063b843b882b68653403165b0b3706370315071306520632053203120321043b853b731b7b0736072b052605274b165b0b3a071203120b2107210321031b771a5b073a372a0726072b052a051b3a03270a12071203120b210721071a5b073b3a2a372a172a072327071207210
private theorem box30328_22_gram25_checked : box30328_22_gram25.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram24_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram25_run (by decide +kernel)

private def box30328_22_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram24_right.bind (run row30328Orientation.signs 32 0x43616150612064a964b863b843b8b3866583b4836073a653865343a2a3726372607276326532a432427142317130532031207410321063b843b872b58653a3726352403165b074b0b370b250315053203120321053b731b772b571a5b073b052b3a06370a12071203120b210b073b3a2a3726372a072607232707230))).map Grid.toRows)
private def box30328_22_gram26_run0 : Option (Grid 12) := box30328_22_gram26_run0Rows.map Grid.ofRows
private theorem box30328_22_gram26_run0_eq : (box30328_22_gram24_right.bind (run row30328Orientation.signs 32 0x43616150612064a964b863b843b8b3866583b4836073a653865343a2a3726372607276326532a432427142317130532031207410321063b843b872b58653a3726352403165b074b0b370b250315053203120321053b731b772b571a5b073b052b3a06370a12071203120b210b073b3a2a3726372a072607232707230)) = box30328_22_gram26_run0 := by decide +kernel

private def box30328_22_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram26_run0.bind (run row30328Orientation.signs 30 0x43616150612064a964b863b843b8b3866583b4836073a653865343a2a3726372607276326532a432427142317130532031207410321063b843b872b5))).map Grid.toRows)
private def box30328_22_gram26_run32 : Option (Grid 12) := box30328_22_gram26_run32Rows.map Grid.ofRows
private theorem box30328_22_gram26_run32_eq : (box30328_22_gram26_run0.bind (run row30328Orientation.signs 30 0x43616150612064a964b863b843b8b3866583b4836073a653865343a2a3726372607276326532a432427142317130532031207410321063b843b872b5)) = box30328_22_gram26_run32 := by decide +kernel

private theorem box30328_22_gram26_run : box30328_22_gram24_right.bind (run row30328Orientation.signs 62 0x43616150612064a964b863b843b8b3866583b4836073a653865343a2a3726372607276326532a432427142317130532031207410321063b843b872b58653a3726352403165b074b0b370b250315053203120321053b731b772b571a5b073b052b3a06370a12071203120b210b073b3a2a3726372a072607232707230) = box30328_22_gram26_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x43616150612064a964b863b843b8b3866583b4836073a653865343a2a3726372607276326532a432427142317130532031207410321063b843b872b58653a3726352403165b074b0b370b250315053203120321053b731b772b571a5b073b052b3a06370a12071203120b210b073b3a2a3726372a072607232707230 box30328_22_gram26_run0_eq (box30328_22_gram26_run32_eq)

def box30328_22_gram26 : Tree 12 := .close 62 0x43616150612064a964b863b843b8b3866583b4836073a653865343a2a3726372607276326532a432427142317130532031207410321063b843b872b58653a3726352403165b074b0b370b250315053203120321053b731b772b571a5b073b052b3a06370a12071203120b210b073b3a2a3726372a072607232707230
private theorem box30328_22_gram26_checked : box30328_22_gram26.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram24_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram26_run (by decide +kernel)

def box30328_22_gram24 : Tree 12 := .split 5 0x7120b0524251a0512150 0 7 (105357406632722) box30328_22_gram25 box30328_22_gram26
private theorem box30328_22_gram24_checked : box30328_22_gram24.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram20_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram24_run box30328_22_gram24_left_eq box30328_22_gram24_right_eq box30328_22_gram25_checked box30328_22_gram26_checked

def box30328_22_gram20 : Tree 12 := .split 8 0x71a572b5a1b5b2a5ba75637232707250 0 5 (82539853424829) box30328_22_gram21 box30328_22_gram24
private theorem box30328_22_gram20_checked : box30328_22_gram20.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram19_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram20_run box30328_22_gram20_left_eq box30328_22_gram20_right_eq box30328_22_gram21_checked box30328_22_gram24_checked

private def box30328_22_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram19_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_22_gram27_run0 : Option (Grid 12) := box30328_22_gram27_run0Rows.map Grid.ofRows
private theorem box30328_22_gram27_run0_eq : (box30328_22_gram19_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_22_gram27_run0 := by decide +kernel

private theorem box30328_22_gram27_run : box30328_22_gram19_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_22_gram27_run0 :=
  box30328_22_gram27_run0_eq

private def box30328_22_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram27_run0 0 0 0 5 (82539853424829) false).map Grid.toRows)
private def box30328_22_gram27_left : Option (Grid 12) := box30328_22_gram27_leftRows.map Grid.ofRows
private theorem box30328_22_gram27_left_eq : splitChild? row30328Orientation.signs box30328_22_gram27_run0 0 0 0 5 (82539853424829) false = box30328_22_gram27_left := by decide +kernel

private def box30328_22_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram27_run0 0 0 0 5 (82539853424829) true).map Grid.toRows)
private def box30328_22_gram27_right : Option (Grid 12) := box30328_22_gram27_rightRows.map Grid.ofRows
private theorem box30328_22_gram27_right_eq : splitChild? row30328Orientation.signs box30328_22_gram27_run0 0 0 0 5 (82539853424829) true = box30328_22_gram27_right := by decide +kernel

private def box30328_22_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram27_left.bind (run row30328Orientation.signs 1 0xa051))).map Grid.toRows)
private def box30328_22_gram28_run0 : Option (Grid 12) := box30328_22_gram28_run0Rows.map Grid.ofRows
private theorem box30328_22_gram28_run0_eq : (box30328_22_gram27_left.bind (run row30328Orientation.signs 1 0xa051)) = box30328_22_gram28_run0 := by decide +kernel

private theorem box30328_22_gram28_run : box30328_22_gram27_left.bind (run row30328Orientation.signs 1 0xa051) = box30328_22_gram28_run0 :=
  box30328_22_gram28_run0_eq

private def box30328_22_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram28_run0 0 0 0 7 (105357406632722) false).map Grid.toRows)
private def box30328_22_gram28_left : Option (Grid 12) := box30328_22_gram28_leftRows.map Grid.ofRows
private theorem box30328_22_gram28_left_eq : splitChild? row30328Orientation.signs box30328_22_gram28_run0 0 0 0 7 (105357406632722) false = box30328_22_gram28_left := by decide +kernel

private def box30328_22_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram28_run0 0 0 0 7 (105357406632722) true).map Grid.toRows)
private def box30328_22_gram28_right : Option (Grid 12) := box30328_22_gram28_rightRows.map Grid.ofRows
private theorem box30328_22_gram28_right_eq : splitChild? row30328Orientation.signs box30328_22_gram28_run0 0 0 0 7 (105357406632722) true = box30328_22_gram28_right := by decide +kernel

private def box30328_22_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram28_left.bind (run row30328Orientation.signs 3 0x217072507120))).map Grid.toRows)
private def box30328_22_gram29_run0 : Option (Grid 12) := box30328_22_gram29_run0Rows.map Grid.ofRows
private theorem box30328_22_gram29_run0_eq : (box30328_22_gram28_left.bind (run row30328Orientation.signs 3 0x217072507120)) = box30328_22_gram29_run0 := by decide +kernel

private theorem box30328_22_gram29_run : box30328_22_gram28_left.bind (run row30328Orientation.signs 3 0x217072507120) = box30328_22_gram29_run0 :=
  box30328_22_gram29_run0_eq

def box30328_22_gram29 : Tree 12 := .close 3 0x217072507120
private theorem box30328_22_gram29_checked : box30328_22_gram29.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram28_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram29_run (by decide +kernel)

private def box30328_22_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram28_right.bind (run row30328Orientation.signs 4 0x70a5a075a0727230))).map Grid.toRows)
private def box30328_22_gram30_run0 : Option (Grid 12) := box30328_22_gram30_run0Rows.map Grid.ofRows
private theorem box30328_22_gram30_run0_eq : (box30328_22_gram28_right.bind (run row30328Orientation.signs 4 0x70a5a075a0727230)) = box30328_22_gram30_run0 := by decide +kernel

private theorem box30328_22_gram30_run : box30328_22_gram28_right.bind (run row30328Orientation.signs 4 0x70a5a075a0727230) = box30328_22_gram30_run0 :=
  box30328_22_gram30_run0_eq

def box30328_22_gram30 : Tree 12 := .close 4 0x70a5a075a0727230
private theorem box30328_22_gram30_checked : box30328_22_gram30.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram28_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram30_run (by decide +kernel)

def box30328_22_gram28 : Tree 12 := .split 1 0xa051 0 7 (105357406632722) box30328_22_gram29 box30328_22_gram30
private theorem box30328_22_gram28_checked : box30328_22_gram28.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram27_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram28_run box30328_22_gram28_left_eq box30328_22_gram28_right_eq box30328_22_gram29_checked box30328_22_gram30_checked

private def box30328_22_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram27_right.bind (run row30328Orientation.signs 2 0x71202150))).map Grid.toRows)
private def box30328_22_gram31_run0 : Option (Grid 12) := box30328_22_gram31_run0Rows.map Grid.ofRows
private theorem box30328_22_gram31_run0_eq : (box30328_22_gram27_right.bind (run row30328Orientation.signs 2 0x71202150)) = box30328_22_gram31_run0 := by decide +kernel

private theorem box30328_22_gram31_run : box30328_22_gram27_right.bind (run row30328Orientation.signs 2 0x71202150) = box30328_22_gram31_run0 :=
  box30328_22_gram31_run0_eq

private def box30328_22_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram31_run0 0 0 0 7 (105357406632722) false).map Grid.toRows)
private def box30328_22_gram31_left : Option (Grid 12) := box30328_22_gram31_leftRows.map Grid.ofRows
private theorem box30328_22_gram31_left_eq : splitChild? row30328Orientation.signs box30328_22_gram31_run0 0 0 0 7 (105357406632722) false = box30328_22_gram31_left := by decide +kernel

private def box30328_22_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram31_run0 0 0 0 7 (105357406632722) true).map Grid.toRows)
private def box30328_22_gram31_right : Option (Grid 12) := box30328_22_gram31_rightRows.map Grid.ofRows
private theorem box30328_22_gram31_right_eq : splitChild? row30328Orientation.signs box30328_22_gram31_run0 0 0 0 7 (105357406632722) true = box30328_22_gram31_right := by decide +kernel

private def box30328_22_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram31_left.bind (run row30328Orientation.signs 4 0x5071715071207210))).map Grid.toRows)
private def box30328_22_gram32_run0 : Option (Grid 12) := box30328_22_gram32_run0Rows.map Grid.ofRows
private theorem box30328_22_gram32_run0_eq : (box30328_22_gram31_left.bind (run row30328Orientation.signs 4 0x5071715071207210)) = box30328_22_gram32_run0 := by decide +kernel

private theorem box30328_22_gram32_run : box30328_22_gram31_left.bind (run row30328Orientation.signs 4 0x5071715071207210) = box30328_22_gram32_run0 :=
  box30328_22_gram32_run0_eq

def box30328_22_gram32 : Tree 12 := .close 4 0x5071715071207210
private theorem box30328_22_gram32_checked : box30328_22_gram32.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram31_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram32_run (by decide +kernel)

private def box30328_22_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram31_right.bind (run row30328Orientation.signs 10 0xb0a5b075b073b3a2a372a0723270725072307210))).map Grid.toRows)
private def box30328_22_gram33_run0 : Option (Grid 12) := box30328_22_gram33_run0Rows.map Grid.ofRows
private theorem box30328_22_gram33_run0_eq : (box30328_22_gram31_right.bind (run row30328Orientation.signs 10 0xb0a5b075b073b3a2a372a0723270725072307210)) = box30328_22_gram33_run0 := by decide +kernel

private theorem box30328_22_gram33_run : box30328_22_gram31_right.bind (run row30328Orientation.signs 10 0xb0a5b075b073b3a2a372a0723270725072307210) = box30328_22_gram33_run0 :=
  box30328_22_gram33_run0_eq

def box30328_22_gram33 : Tree 12 := .close 10 0xb0a5b075b073b3a2a372a0723270725072307210
private theorem box30328_22_gram33_checked : box30328_22_gram33.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram31_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram33_run (by decide +kernel)

def box30328_22_gram31 : Tree 12 := .split 2 0x71202150 0 7 (105357406632722) box30328_22_gram32 box30328_22_gram33
private theorem box30328_22_gram31_checked : box30328_22_gram31.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram27_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram31_run box30328_22_gram31_left_eq box30328_22_gram31_right_eq box30328_22_gram32_checked box30328_22_gram33_checked

def box30328_22_gram27 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (82539853424829) box30328_22_gram28 box30328_22_gram31
private theorem box30328_22_gram27_checked : box30328_22_gram27.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram19_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram27_run box30328_22_gram27_left_eq box30328_22_gram27_right_eq box30328_22_gram28_checked box30328_22_gram31_checked

def box30328_22_gram19 : Tree 12 := .split 2 0x80737230 5 7 (-187146056203559) box30328_22_gram20 box30328_22_gram27
private theorem box30328_22_gram19_checked : box30328_22_gram19.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram13_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram19_run box30328_22_gram19_left_eq box30328_22_gram19_right_eq box30328_22_gram20_checked box30328_22_gram27_checked

def box30328_22_gram13 : Tree 12 := .split 3 0xb051a0512150 0 7 (93948630028776) box30328_22_gram14 box30328_22_gram19
theorem box30328_22_gram13_checked : box30328_22_gram13.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram12_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram13_run box30328_22_gram13_left_eq box30328_22_gram13_right_eq box30328_22_gram14_checked box30328_22_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
