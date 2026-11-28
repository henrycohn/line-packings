module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9447Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9447Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9447 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9447_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9447Pattern row9447Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box9447_8_start : Option (Grid 12) := box9447_8_startRows.map Grid.ofRows
private theorem box9447_8_start_eq : (some (angleStart row9447Pattern row9447Cuts (208221114021707, 208590549928640))) = box9447_8_start := by decide +kernel

private def box9447_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_8_start.bind (run row9447Orientation.signs 29 0x2163321021632130321021632130321021633210216332402130431040313240431040314310403143104031326043104031431096b843614021))).map Grid.toRows)
private def box9447_8_gram0_run0 : Option (Grid 12) := box9447_8_gram0_run0Rows.map Grid.ofRows
private theorem box9447_8_gram0_run0_eq : (box9447_8_start.bind (run row9447Orientation.signs 29 0x2163321021632130321021632130321021633210216332402130431040313240431040314310403143104031326043104031431096b843614021)) = box9447_8_gram0_run0 := by decide +kernel

private theorem box9447_8_gram0_run : box9447_8_start.bind (run row9447Orientation.signs 29 0x2163321021632130321021632130321021633210216332402130431040313240431040314310403143104031326043104031431096b843614021) = box9447_8_gram0_run0 :=
  box9447_8_gram0_run0_eq

private def box9447_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_8_gram0_run0 0 0 7 8 (117166467163331) false).map Grid.toRows)
private def box9447_8_gram0_left : Option (Grid 12) := box9447_8_gram0_leftRows.map Grid.ofRows
private theorem box9447_8_gram0_left_eq : splitChild? row9447Orientation.signs box9447_8_gram0_run0 0 0 7 8 (117166467163331) false = box9447_8_gram0_left := by decide +kernel

private def box9447_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_8_gram0_run0 0 0 7 8 (117166467163331) true).map Grid.toRows)
private def box9447_8_gram0_right : Option (Grid 12) := box9447_8_gram0_rightRows.map Grid.ofRows
private theorem box9447_8_gram0_right_eq : splitChild? row9447Orientation.signs box9447_8_gram0_run0 0 0 7 8 (117166467163331) true = box9447_8_gram0_right := by decide +kernel

private def box9447_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_8_gram0_left.bind (run row9447Orientation.signs 23 0x21633210216321303210216321303210216321303210216321303210216381432130321021632130321021633210))).map Grid.toRows)
private def box9447_8_gram1_run0 : Option (Grid 12) := box9447_8_gram1_run0Rows.map Grid.ofRows
private theorem box9447_8_gram1_run0_eq : (box9447_8_gram0_left.bind (run row9447Orientation.signs 23 0x21633210216321303210216321303210216321303210216321303210216381432130321021632130321021633210)) = box9447_8_gram1_run0 := by decide +kernel

private theorem box9447_8_gram1_run : box9447_8_gram0_left.bind (run row9447Orientation.signs 23 0x21633210216321303210216321303210216321303210216321303210216381432130321021632130321021633210) = box9447_8_gram1_run0 :=
  box9447_8_gram1_run0_eq

private def box9447_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_8_gram1_run0 0 0 6 7 (105903685056172) false).map Grid.toRows)
private def box9447_8_gram1_left : Option (Grid 12) := box9447_8_gram1_leftRows.map Grid.ofRows
private theorem box9447_8_gram1_left_eq : splitChild? row9447Orientation.signs box9447_8_gram1_run0 0 0 6 7 (105903685056172) false = box9447_8_gram1_left := by decide +kernel

private def box9447_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_8_gram1_run0 0 0 6 7 (105903685056172) true).map Grid.toRows)
private def box9447_8_gram1_right : Option (Grid 12) := box9447_8_gram1_rightRows.map Grid.ofRows
private theorem box9447_8_gram1_right_eq : splitChild? row9447Orientation.signs box9447_8_gram1_run0 0 0 6 7 (105903685056172) true = box9447_8_gram1_right := by decide +kernel

private def box9447_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_8_gram1_left.bind (run row9447Orientation.signs 5 0x21303210216321303210))).map Grid.toRows)
private def box9447_8_gram2_run0 : Option (Grid 12) := box9447_8_gram2_run0Rows.map Grid.ofRows
private theorem box9447_8_gram2_run0_eq : (box9447_8_gram1_left.bind (run row9447Orientation.signs 5 0x21303210216321303210)) = box9447_8_gram2_run0 := by decide +kernel

private theorem box9447_8_gram2_run : box9447_8_gram1_left.bind (run row9447Orientation.signs 5 0x21303210216321303210) = box9447_8_gram2_run0 :=
  box9447_8_gram2_run0_eq

private def box9447_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_8_gram2_run0 0 0 7 8 (73909542334549) false).map Grid.toRows)
private def box9447_8_gram2_left : Option (Grid 12) := box9447_8_gram2_leftRows.map Grid.ofRows
private theorem box9447_8_gram2_left_eq : splitChild? row9447Orientation.signs box9447_8_gram2_run0 0 0 7 8 (73909542334549) false = box9447_8_gram2_left := by decide +kernel

private def box9447_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_8_gram2_run0 0 0 7 8 (73909542334549) true).map Grid.toRows)
private def box9447_8_gram2_right : Option (Grid 12) := box9447_8_gram2_rightRows.map Grid.ofRows
private theorem box9447_8_gram2_right_eq : splitChild? row9447Orientation.signs box9447_8_gram2_run0 0 0 7 8 (73909542334549) true = box9447_8_gram2_right := by decide +kernel

private def box9447_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_8_gram2_left.bind (run row9447Orientation.signs 32 0x63b7b38787a3b3627632a387b287b286827372618231632121303210216363212130321072632163632121306320321060842163613240a1a48063203210608487a340a1a183a073a480a387816487a3a073613240a1a48021303210a38787a3a183a07321634031723021303210a3878164708321636132))).map Grid.toRows)
private def box9447_8_gram3_run0 : Option (Grid 12) := box9447_8_gram3_run0Rows.map Grid.ofRows
private theorem box9447_8_gram3_run0_eq : (box9447_8_gram2_left.bind (run row9447Orientation.signs 32 0x63b7b38787a3b3627632a387b287b286827372618231632121303210216363212130321072632163632121306320321060842163613240a1a48063203210608487a340a1a183a073a480a387816487a3a073613240a1a48021303210a38787a3a183a07321634031723021303210a3878164708321636132)) = box9447_8_gram3_run0 := by decide +kernel

private def box9447_8_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_8_gram3_run0.bind (run row9447Orientation.signs 28 0x63b7b38787a3b3627632a387b287b286827372618231632121303210216363212130321072632163632121306320321060842163613240a1))).map Grid.toRows)
private def box9447_8_gram3_run32 : Option (Grid 12) := box9447_8_gram3_run32Rows.map Grid.ofRows
private theorem box9447_8_gram3_run32_eq : (box9447_8_gram3_run0.bind (run row9447Orientation.signs 28 0x63b7b38787a3b3627632a387b287b286827372618231632121303210216363212130321072632163632121306320321060842163613240a1)) = box9447_8_gram3_run32 := by decide +kernel

private theorem box9447_8_gram3_run : box9447_8_gram2_left.bind (run row9447Orientation.signs 60 0x63b7b38787a3b3627632a387b287b286827372618231632121303210216363212130321072632163632121306320321060842163613240a1a48063203210608487a340a1a183a073a480a387816487a3a073613240a1a48021303210a38787a3a183a07321634031723021303210a3878164708321636132) = box9447_8_gram3_run32 :=
  run_from_eq row9447Orientation.signs 32 28 0x63b7b38787a3b3627632a387b287b286827372618231632121303210216363212130321072632163632121306320321060842163613240a1a48063203210608487a340a1a183a073a480a387816487a3a073613240a1a48021303210a38787a3a183a07321634031723021303210a3878164708321636132 box9447_8_gram3_run0_eq (box9447_8_gram3_run32_eq)

def box9447_8_gram3 : Tree 12 := .close 60 0x63b7b38787a3b3627632a387b287b286827372618231632121303210216363212130321072632163632121306320321060842163613240a1a48063203210608487a340a1a183a073a480a387816487a3a073613240a1a48021303210a38787a3a183a07321634031723021303210a3878164708321636132
private theorem box9447_8_gram3_checked : box9447_8_gram3.checkToFrom row9447Orientation.signs (fun _ => false) box9447_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box9447_8_gram3_run (by decide +kernel)

private def box9447_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_8_gram2_right.bind (run row9447Orientation.signs 27 0x748381646132934132102163213032102163213032102163213032102163213032102163213032102163213032102163914221303210))).map Grid.toRows)
private def box9447_8_gram4_run0 : Option (Grid 12) := box9447_8_gram4_run0Rows.map Grid.ofRows
private theorem box9447_8_gram4_run0_eq : (box9447_8_gram2_right.bind (run row9447Orientation.signs 27 0x748381646132934132102163213032102163213032102163213032102163213032102163213032102163213032102163914221303210)) = box9447_8_gram4_run0 := by decide +kernel

private theorem box9447_8_gram4_run : box9447_8_gram2_right.bind (run row9447Orientation.signs 27 0x748381646132934132102163213032102163213032102163213032102163213032102163213032102163213032102163914221303210) = box9447_8_gram4_run0 :=
  box9447_8_gram4_run0_eq

private def box9447_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_8_gram4_run0 0 0 6 7 (66245923270315) false).map Grid.toRows)
private def box9447_8_gram4_left : Option (Grid 12) := box9447_8_gram4_leftRows.map Grid.ofRows
private theorem box9447_8_gram4_left_eq : splitChild? row9447Orientation.signs box9447_8_gram4_run0 0 0 6 7 (66245923270315) false = box9447_8_gram4_left := by decide +kernel

private def box9447_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_8_gram4_run0 0 0 6 7 (66245923270315) true).map Grid.toRows)
private def box9447_8_gram4_right : Option (Grid 12) := box9447_8_gram4_rightRows.map Grid.ofRows
private theorem box9447_8_gram4_right_eq : splitChild? row9447Orientation.signs box9447_8_gram4_run0 0 0 6 7 (66245923270315) true = box9447_8_gram4_right := by decide +kernel

private def box9447_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_8_gram4_left.bind (run row9447Orientation.signs 1 0x7263))).map Grid.toRows)
private def box9447_8_gram5_run0 : Option (Grid 12) := box9447_8_gram5_run0Rows.map Grid.ofRows
private theorem box9447_8_gram5_run0_eq : (box9447_8_gram4_left.bind (run row9447Orientation.signs 1 0x7263)) = box9447_8_gram5_run0 := by decide +kernel

private theorem box9447_8_gram5_run : box9447_8_gram4_left.bind (run row9447Orientation.signs 1 0x7263) = box9447_8_gram5_run0 :=
  box9447_8_gram5_run0_eq

private def box9447_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_8_gram5_run0 0 0 7 8 (95538004748940) false).map Grid.toRows)
private def box9447_8_gram5_left : Option (Grid 12) := box9447_8_gram5_leftRows.map Grid.ofRows
private theorem box9447_8_gram5_left_eq : splitChild? row9447Orientation.signs box9447_8_gram5_run0 0 0 7 8 (95538004748940) false = box9447_8_gram5_left := by decide +kernel

private def box9447_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_8_gram5_run0 0 0 7 8 (95538004748940) true).map Grid.toRows)
private def box9447_8_gram5_right : Option (Grid 12) := box9447_8_gram5_rightRows.map Grid.ofRows
private theorem box9447_8_gram5_right_eq : splitChild? row9447Orientation.signs box9447_8_gram5_run0 0 0 7 8 (95538004748940) true = box9447_8_gram5_right := by decide +kernel

private def box9447_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_8_gram5_left.bind (run row9447Orientation.signs 1 0x7486))).map Grid.toRows)
private def box9447_8_gram6_run0 : Option (Grid 12) := box9447_8_gram6_run0Rows.map Grid.ofRows
private theorem box9447_8_gram6_run0_eq : (box9447_8_gram5_left.bind (run row9447Orientation.signs 1 0x7486)) = box9447_8_gram6_run0 := by decide +kernel

private theorem box9447_8_gram6_run : box9447_8_gram5_left.bind (run row9447Orientation.signs 1 0x7486) = box9447_8_gram6_run0 :=
  box9447_8_gram6_run0_eq

private def box9447_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_8_gram6_run0 0 0 6 7 (46417042377386) false).map Grid.toRows)
private def box9447_8_gram6_left : Option (Grid 12) := box9447_8_gram6_leftRows.map Grid.ofRows
private theorem box9447_8_gram6_left_eq : splitChild? row9447Orientation.signs box9447_8_gram6_run0 0 0 6 7 (46417042377386) false = box9447_8_gram6_left := by decide +kernel

private def box9447_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_8_gram6_run0 0 0 6 7 (46417042377386) true).map Grid.toRows)
private def box9447_8_gram6_right : Option (Grid 12) := box9447_8_gram6_rightRows.map Grid.ofRows
private theorem box9447_8_gram6_right_eq : splitChild? row9447Orientation.signs box9447_8_gram6_run0 0 0 6 7 (46417042377386) true = box9447_8_gram6_right := by decide +kernel

private def box9447_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_8_gram6_left.bind (run row9447Orientation.signs 12 0x74b997b8b47697649782726192b874b67486b28682768273))).map Grid.toRows)
private def box9447_8_gram7_run0 : Option (Grid 12) := box9447_8_gram7_run0Rows.map Grid.ofRows
private theorem box9447_8_gram7_run0_eq : (box9447_8_gram6_left.bind (run row9447Orientation.signs 12 0x74b997b8b47697649782726192b874b67486b28682768273)) = box9447_8_gram7_run0 := by decide +kernel

private theorem box9447_8_gram7_run : box9447_8_gram6_left.bind (run row9447Orientation.signs 12 0x74b997b8b47697649782726192b874b67486b28682768273) = box9447_8_gram7_run0 :=
  box9447_8_gram7_run0_eq

def box9447_8_gram7 : Tree 12 := .close 12 0x74b997b8b47697649782726192b874b67486b28682768273
private theorem box9447_8_gram7_checked : box9447_8_gram7.checkToFrom row9447Orientation.signs (fun _ => false) box9447_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box9447_8_gram7_run (by decide +kernel)

private def box9447_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_8_gram6_right.bind (run row9447Orientation.signs 3 0x74b67486b476))).map Grid.toRows)
private def box9447_8_gram8_run0 : Option (Grid 12) := box9447_8_gram8_run0Rows.map Grid.ofRows
private theorem box9447_8_gram8_run0_eq : (box9447_8_gram6_right.bind (run row9447Orientation.signs 3 0x74b67486b476)) = box9447_8_gram8_run0 := by decide +kernel

private theorem box9447_8_gram8_run : box9447_8_gram6_right.bind (run row9447Orientation.signs 3 0x74b67486b476) = box9447_8_gram8_run0 :=
  box9447_8_gram8_run0_eq

def box9447_8_gram8 : Tree 12 := .close 3 0x74b67486b476
private theorem box9447_8_gram8_checked : box9447_8_gram8.checkToFrom row9447Orientation.signs (fun _ => false) box9447_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box9447_8_gram8_run (by decide +kernel)

def box9447_8_gram6 : Tree 12 := .split 1 0x7486 6 7 (46417042377386) box9447_8_gram7 box9447_8_gram8
private theorem box9447_8_gram6_checked : box9447_8_gram6.checkToFrom row9447Orientation.signs (fun _ => false) box9447_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box9447_8_gram6_run box9447_8_gram6_left_eq box9447_8_gram6_right_eq box9447_8_gram7_checked box9447_8_gram8_checked

private def box9447_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_8_gram5_right.bind (run row9447Orientation.signs 32 0xa9b893b7b3649364b164a183718342632163b432b1326132ba71436197216321432121303210b286b186b376b276b3648164a1837183926342632163b432b13261324361726182316321432121303210b286b376b2769364816471838273726342632163613243616321213032108164216391426132632121303210b173216363212130321063a821636132a6712130321063a8a183718321636132a6712130321063a88164a183718321636132a67121303210b37681642163613263a8a671a183a3877183))).map Grid.toRows)
private def box9447_8_gram9_run0 : Option (Grid 12) := box9447_8_gram9_run0Rows.map Grid.ofRows
private theorem box9447_8_gram9_run0_eq : (box9447_8_gram5_right.bind (run row9447Orientation.signs 32 0xa9b893b7b3649364b164a183718342632163b432b1326132ba71436197216321432121303210b286b186b376b276b3648164a1837183926342632163b432b13261324361726182316321432121303210b286b376b2769364816471838273726342632163613243616321213032108164216391426132632121303210b173216363212130321063a821636132a6712130321063a8a183718321636132a6712130321063a88164a183718321636132a67121303210b37681642163613263a8a671a183a3877183)) = box9447_8_gram9_run0 := by decide +kernel

private def box9447_8_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_8_gram9_run0.bind (run row9447Orientation.signs 32 0xa9b893b7b3649364b164a183718342632163b432b1326132ba71436197216321432121303210b286b186b376b276b3648164a1837183926342632163b432b13261324361726182316321432121303210b286b376b2769364816471838273726342632163613243616321213032108164216391426132632121303210b1732163632121303210))).map Grid.toRows)
private def box9447_8_gram9_run32 : Option (Grid 12) := box9447_8_gram9_run32Rows.map Grid.ofRows
private theorem box9447_8_gram9_run32_eq : (box9447_8_gram9_run0.bind (run row9447Orientation.signs 32 0xa9b893b7b3649364b164a183718342632163b432b1326132ba71436197216321432121303210b286b186b376b276b3648164a1837183926342632163b432b13261324361726182316321432121303210b286b376b2769364816471838273726342632163613243616321213032108164216391426132632121303210b1732163632121303210)) = box9447_8_gram9_run32 := by decide +kernel

private def box9447_8_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_8_gram9_run32.bind (run row9447Orientation.signs 32 0xa9b893b7b3649364b164a183718342632163b432b1326132ba71436197216321432121303210b286b186b376b276b3648164a1837183926342632163b432b132613243617261))).map Grid.toRows)
private def box9447_8_gram9_run64 : Option (Grid 12) := box9447_8_gram9_run64Rows.map Grid.ofRows
private theorem box9447_8_gram9_run64_eq : (box9447_8_gram9_run32.bind (run row9447Orientation.signs 32 0xa9b893b7b3649364b164a183718342632163b432b1326132ba71436197216321432121303210b286b186b376b276b3648164a1837183926342632163b432b132613243617261)) = box9447_8_gram9_run64 := by decide +kernel

private def box9447_8_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_8_gram9_run64.bind (run row9447Orientation.signs 3 0xa9b893b7b364))).map Grid.toRows)
private def box9447_8_gram9_run96 : Option (Grid 12) := box9447_8_gram9_run96Rows.map Grid.ofRows
private theorem box9447_8_gram9_run96_eq : (box9447_8_gram9_run64.bind (run row9447Orientation.signs 3 0xa9b893b7b364)) = box9447_8_gram9_run96 := by decide +kernel

private theorem box9447_8_gram9_run : box9447_8_gram5_right.bind (run row9447Orientation.signs 99 0xa9b893b7b3649364b164a183718342632163b432b1326132ba71436197216321432121303210b286b186b376b276b3648164a1837183926342632163b432b13261324361726182316321432121303210b286b376b2769364816471838273726342632163613243616321213032108164216391426132632121303210b173216363212130321063a821636132a6712130321063a8a183718321636132a6712130321063a88164a183718321636132a67121303210b37681642163613263a8a671a183a3877183) = box9447_8_gram9_run96 :=
  run_from_eq row9447Orientation.signs 32 67 0xa9b893b7b3649364b164a183718342632163b432b1326132ba71436197216321432121303210b286b186b376b276b3648164a1837183926342632163b432b13261324361726182316321432121303210b286b376b2769364816471838273726342632163613243616321213032108164216391426132632121303210b173216363212130321063a821636132a6712130321063a8a183718321636132a6712130321063a88164a183718321636132a67121303210b37681642163613263a8a671a183a3877183 box9447_8_gram9_run0_eq (run_from_eq row9447Orientation.signs 32 35 0xa9b893b7b3649364b164a183718342632163b432b1326132ba71436197216321432121303210b286b186b376b276b3648164a1837183926342632163b432b13261324361726182316321432121303210b286b376b2769364816471838273726342632163613243616321213032108164216391426132632121303210b1732163632121303210 box9447_8_gram9_run32_eq (run_from_eq row9447Orientation.signs 32 3 0xa9b893b7b3649364b164a183718342632163b432b1326132ba71436197216321432121303210b286b186b376b276b3648164a1837183926342632163b432b132613243617261 box9447_8_gram9_run64_eq (box9447_8_gram9_run96_eq)))

private def box9447_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_8_gram9_run96 0 0 6 7 (46417042377386) false).map Grid.toRows)
private def box9447_8_gram9_left : Option (Grid 12) := box9447_8_gram9_leftRows.map Grid.ofRows
private theorem box9447_8_gram9_left_eq : splitChild? row9447Orientation.signs box9447_8_gram9_run96 0 0 6 7 (46417042377386) false = box9447_8_gram9_left := by decide +kernel

private def box9447_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_8_gram9_run96 0 0 6 7 (46417042377386) true).map Grid.toRows)
private def box9447_8_gram9_right : Option (Grid 12) := box9447_8_gram9_rightRows.map Grid.ofRows
private theorem box9447_8_gram9_right_eq : splitChild? row9447Orientation.signs box9447_8_gram9_run96 0 0 6 7 (46417042377386) true = box9447_8_gram9_right := by decide +kernel

private def box9447_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_8_gram9_left.bind (run row9447Orientation.signs 29 0xa295a273926372639643934272616321432121303210a9b893b7b37692a5b364a273976342637163216396326132ba7143616321432121303210))).map Grid.toRows)
private def box9447_8_gram10_run0 : Option (Grid 12) := box9447_8_gram10_run0Rows.map Grid.ofRows
private theorem box9447_8_gram10_run0_eq : (box9447_8_gram9_left.bind (run row9447Orientation.signs 29 0xa295a273926372639643934272616321432121303210a9b893b7b37692a5b364a273976342637163216396326132ba7143616321432121303210)) = box9447_8_gram10_run0 := by decide +kernel

private theorem box9447_8_gram10_run : box9447_8_gram9_left.bind (run row9447Orientation.signs 29 0xa295a273926372639643934272616321432121303210a9b893b7b37692a5b364a273976342637163216396326132ba7143616321432121303210) = box9447_8_gram10_run0 :=
  box9447_8_gram10_run0_eq

def box9447_8_gram10 : Tree 12 := .close 29 0xa295a273926372639643934272616321432121303210a9b893b7b37692a5b364a273976342637163216396326132ba7143616321432121303210
private theorem box9447_8_gram10_checked : box9447_8_gram10.checkToFrom row9447Orientation.signs (fun _ => false) box9447_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box9447_8_gram10_run (by decide +kernel)

private def box9447_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_8_gram9_right.bind (run row9447Orientation.signs 3 0x31b6b376b176))).map Grid.toRows)
private def box9447_8_gram11_run0 : Option (Grid 12) := box9447_8_gram11_run0Rows.map Grid.ofRows
private theorem box9447_8_gram11_run0_eq : (box9447_8_gram9_right.bind (run row9447Orientation.signs 3 0x31b6b376b176)) = box9447_8_gram11_run0 := by decide +kernel

private theorem box9447_8_gram11_run : box9447_8_gram9_right.bind (run row9447Orientation.signs 3 0x31b6b376b176) = box9447_8_gram11_run0 :=
  box9447_8_gram11_run0_eq

def box9447_8_gram11 : Tree 12 := .close 3 0x31b6b376b176
private theorem box9447_8_gram11_checked : box9447_8_gram11.checkToFrom row9447Orientation.signs (fun _ => false) box9447_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box9447_8_gram11_run (by decide +kernel)

def box9447_8_gram9 : Tree 12 := .split 99 0xa9b893b7b3649364b164a183718342632163b432b1326132ba71436197216321432121303210b286b186b376b276b3648164a1837183926342632163b432b13261324361726182316321432121303210b286b376b2769364816471838273726342632163613243616321213032108164216391426132632121303210b173216363212130321063a821636132a6712130321063a8a183718321636132a6712130321063a88164a183718321636132a67121303210b37681642163613263a8a671a183a3877183 6 7 (46417042377386) box9447_8_gram10 box9447_8_gram11
private theorem box9447_8_gram9_checked : box9447_8_gram9.checkToFrom row9447Orientation.signs (fun _ => false) box9447_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box9447_8_gram9_run box9447_8_gram9_left_eq box9447_8_gram9_right_eq box9447_8_gram10_checked box9447_8_gram11_checked

def box9447_8_gram5 : Tree 12 := .split 1 0x7263 7 8 (95538004748940) box9447_8_gram6 box9447_8_gram9
private theorem box9447_8_gram5_checked : box9447_8_gram5.checkToFrom row9447Orientation.signs (fun _ => false) box9447_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box9447_8_gram5_run box9447_8_gram5_left_eq box9447_8_gram5_right_eq box9447_8_gram6_checked box9447_8_gram9_checked

private def box9447_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_8_gram4_right.bind (run row9447Orientation.signs 5 0x74b6b432b376b2767263))).map Grid.toRows)
private def box9447_8_gram12_run0 : Option (Grid 12) := box9447_8_gram12_run0Rows.map Grid.ofRows
private theorem box9447_8_gram12_run0_eq : (box9447_8_gram4_right.bind (run row9447Orientation.signs 5 0x74b6b432b376b2767263)) = box9447_8_gram12_run0 := by decide +kernel

private theorem box9447_8_gram12_run : box9447_8_gram4_right.bind (run row9447Orientation.signs 5 0x74b6b432b376b2767263) = box9447_8_gram12_run0 :=
  box9447_8_gram12_run0_eq

private def box9447_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_8_gram12_run0 0 0 7 8 (95538004748940) false).map Grid.toRows)
private def box9447_8_gram12_left : Option (Grid 12) := box9447_8_gram12_leftRows.map Grid.ofRows
private theorem box9447_8_gram12_left_eq : splitChild? row9447Orientation.signs box9447_8_gram12_run0 0 0 7 8 (95538004748940) false = box9447_8_gram12_left := by decide +kernel

private def box9447_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_8_gram12_run0 0 0 7 8 (95538004748940) true).map Grid.toRows)
private def box9447_8_gram12_right : Option (Grid 12) := box9447_8_gram12_rightRows.map Grid.ofRows
private theorem box9447_8_gram12_right_eq : splitChild? row9447Orientation.signs box9447_8_gram12_run0 0 0 7 8 (95538004748940) true = box9447_8_gram12_right := by decide +kernel

private def box9447_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_8_gram12_left.bind (run row9447Orientation.signs 3 0x632161848174))).map Grid.toRows)
private def box9447_8_gram13_run0 : Option (Grid 12) := box9447_8_gram13_run0Rows.map Grid.ofRows
private theorem box9447_8_gram13_run0_eq : (box9447_8_gram12_left.bind (run row9447Orientation.signs 3 0x632161848174)) = box9447_8_gram13_run0 := by decide +kernel

private theorem box9447_8_gram13_run : box9447_8_gram12_left.bind (run row9447Orientation.signs 3 0x632161848174) = box9447_8_gram13_run0 :=
  box9447_8_gram13_run0_eq

def box9447_8_gram13 : Tree 12 := .close 3 0x632161848174
private theorem box9447_8_gram13_checked : box9447_8_gram13.checkToFrom row9447Orientation.signs (fun _ => false) box9447_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box9447_8_gram13_run (by decide +kernel)

private def box9447_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_8_gram12_right.bind (run row9447Orientation.signs 7 0x632161848174748343a7a3877183))).map Grid.toRows)
private def box9447_8_gram14_run0 : Option (Grid 12) := box9447_8_gram14_run0Rows.map Grid.ofRows
private theorem box9447_8_gram14_run0_eq : (box9447_8_gram12_right.bind (run row9447Orientation.signs 7 0x632161848174748343a7a3877183)) = box9447_8_gram14_run0 := by decide +kernel

private theorem box9447_8_gram14_run : box9447_8_gram12_right.bind (run row9447Orientation.signs 7 0x632161848174748343a7a3877183) = box9447_8_gram14_run0 :=
  box9447_8_gram14_run0_eq

def box9447_8_gram14 : Tree 12 := .close 7 0x632161848174748343a7a3877183
private theorem box9447_8_gram14_checked : box9447_8_gram14.checkToFrom row9447Orientation.signs (fun _ => false) box9447_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box9447_8_gram14_run (by decide +kernel)

def box9447_8_gram12 : Tree 12 := .split 5 0x74b6b432b376b2767263 7 8 (95538004748940) box9447_8_gram13 box9447_8_gram14
private theorem box9447_8_gram12_checked : box9447_8_gram12.checkToFrom row9447Orientation.signs (fun _ => false) box9447_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box9447_8_gram12_run box9447_8_gram12_left_eq box9447_8_gram12_right_eq box9447_8_gram13_checked box9447_8_gram14_checked

def box9447_8_gram4 : Tree 12 := .split 27 0x748381646132934132102163213032102163213032102163213032102163213032102163213032102163213032102163914221303210 6 7 (66245923270315) box9447_8_gram5 box9447_8_gram12
private theorem box9447_8_gram4_checked : box9447_8_gram4.checkToFrom row9447Orientation.signs (fun _ => false) box9447_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box9447_8_gram4_run box9447_8_gram4_left_eq box9447_8_gram4_right_eq box9447_8_gram5_checked box9447_8_gram12_checked

def box9447_8_gram2 : Tree 12 := .split 5 0x21303210216321303210 7 8 (73909542334549) box9447_8_gram3 box9447_8_gram4
private theorem box9447_8_gram2_checked : box9447_8_gram2.checkToFrom row9447Orientation.signs (fun _ => false) box9447_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box9447_8_gram2_run box9447_8_gram2_left_eq box9447_8_gram2_right_eq box9447_8_gram3_checked box9447_8_gram4_checked

private def box9447_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_8_gram1_right.bind (run row9447Orientation.signs 32 0x63b7b364b43243616321432121303210b3a7b286a376b276ba6442632163a643613243617631823172316321432121303210a376816442632163613243616321432121303210216361322130321063b77263216321303210))).map Grid.toRows)
private def box9447_8_gram15_run0 : Option (Grid 12) := box9447_8_gram15_run0Rows.map Grid.ofRows
private theorem box9447_8_gram15_run0_eq : (box9447_8_gram1_right.bind (run row9447Orientation.signs 32 0x63b7b364b43243616321432121303210b3a7b286a376b276ba6442632163a643613243617631823172316321432121303210a376816442632163613243616321432121303210216361322130321063b77263216321303210)) = box9447_8_gram15_run0 := by decide +kernel

private def box9447_8_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_8_gram15_run0.bind (run row9447Orientation.signs 12 0x63b7b364b43243616321432121303210b3a7b286a376b276))).map Grid.toRows)
private def box9447_8_gram15_run32 : Option (Grid 12) := box9447_8_gram15_run32Rows.map Grid.ofRows
private theorem box9447_8_gram15_run32_eq : (box9447_8_gram15_run0.bind (run row9447Orientation.signs 12 0x63b7b364b43243616321432121303210b3a7b286a376b276)) = box9447_8_gram15_run32 := by decide +kernel

private theorem box9447_8_gram15_run : box9447_8_gram1_right.bind (run row9447Orientation.signs 44 0x63b7b364b43243616321432121303210b3a7b286a376b276ba6442632163a643613243617631823172316321432121303210a376816442632163613243616321432121303210216361322130321063b77263216321303210) = box9447_8_gram15_run32 :=
  run_from_eq row9447Orientation.signs 32 12 0x63b7b364b43243616321432121303210b3a7b286a376b276ba6442632163a643613243617631823172316321432121303210a376816442632163613243616321432121303210216361322130321063b77263216321303210 box9447_8_gram15_run0_eq (box9447_8_gram15_run32_eq)

def box9447_8_gram15 : Tree 12 := .close 44 0x63b7b364b43243616321432121303210b3a7b286a376b276ba6442632163a643613243617631823172316321432121303210a376816442632163613243616321432121303210216361322130321063b77263216321303210
private theorem box9447_8_gram15_checked : box9447_8_gram15.checkToFrom row9447Orientation.signs (fun _ => false) box9447_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box9447_8_gram15_run (by decide +kernel)

def box9447_8_gram1 : Tree 12 := .split 23 0x21633210216321303210216321303210216321303210216321303210216381432130321021632130321021633210 6 7 (105903685056172) box9447_8_gram2 box9447_8_gram15
private theorem box9447_8_gram1_checked : box9447_8_gram1.checkToFrom row9447Orientation.signs (fun _ => false) box9447_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box9447_8_gram1_run box9447_8_gram1_left_eq box9447_8_gram1_right_eq box9447_8_gram2_checked box9447_8_gram15_checked

private def box9447_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_8_gram0_right.bind (run row9447Orientation.signs 32 0x8164216361322130321021632130321021632130321021632130321021632130321021632130321021632130321021632130321021632130321021632130321021638143213032107683216321303210))).map Grid.toRows)
private def box9447_8_gram16_run0 : Option (Grid 12) := box9447_8_gram16_run0Rows.map Grid.ofRows
private theorem box9447_8_gram16_run0_eq : (box9447_8_gram0_right.bind (run row9447Orientation.signs 32 0x8164216361322130321021632130321021632130321021632130321021632130321021632130321021632130321021632130321021632130321021632130321021638143213032107683216321303210)) = box9447_8_gram16_run0 := by decide +kernel

private def box9447_8_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_8_gram16_run0.bind (run row9447Orientation.signs 8 0x81642163613221303210216321303210))).map Grid.toRows)
private def box9447_8_gram16_run32 : Option (Grid 12) := box9447_8_gram16_run32Rows.map Grid.ofRows
private theorem box9447_8_gram16_run32_eq : (box9447_8_gram16_run0.bind (run row9447Orientation.signs 8 0x81642163613221303210216321303210)) = box9447_8_gram16_run32 := by decide +kernel

private theorem box9447_8_gram16_run : box9447_8_gram0_right.bind (run row9447Orientation.signs 40 0x8164216361322130321021632130321021632130321021632130321021632130321021632130321021632130321021632130321021632130321021632130321021638143213032107683216321303210) = box9447_8_gram16_run32 :=
  run_from_eq row9447Orientation.signs 32 8 0x8164216361322130321021632130321021632130321021632130321021632130321021632130321021632130321021632130321021632130321021632130321021638143213032107683216321303210 box9447_8_gram16_run0_eq (box9447_8_gram16_run32_eq)

private def box9447_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_8_gram16_run32 0 0 6 7 (80975539748269) false).map Grid.toRows)
private def box9447_8_gram16_left : Option (Grid 12) := box9447_8_gram16_leftRows.map Grid.ofRows
private theorem box9447_8_gram16_left_eq : splitChild? row9447Orientation.signs box9447_8_gram16_run32 0 0 6 7 (80975539748269) false = box9447_8_gram16_left := by decide +kernel

private def box9447_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_8_gram16_run32 0 0 6 7 (80975539748269) true).map Grid.toRows)
private def box9447_8_gram16_right : Option (Grid 12) := box9447_8_gram16_rightRows.map Grid.ofRows
private theorem box9447_8_gram16_right_eq : splitChild? row9447Orientation.signs box9447_8_gram16_run32 0 0 6 7 (80975539748269) true = box9447_8_gram16_right := by decide +kernel

private def box9447_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_8_gram16_left.bind (run row9447Orientation.signs 2 0x74837263))).map Grid.toRows)
private def box9447_8_gram17_run0 : Option (Grid 12) := box9447_8_gram17_run0Rows.map Grid.ofRows
private theorem box9447_8_gram17_run0_eq : (box9447_8_gram16_left.bind (run row9447Orientation.signs 2 0x74837263)) = box9447_8_gram17_run0 := by decide +kernel

private theorem box9447_8_gram17_run : box9447_8_gram16_left.bind (run row9447Orientation.signs 2 0x74837263) = box9447_8_gram17_run0 :=
  box9447_8_gram17_run0_eq

private def box9447_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_8_gram17_run0 0 0 7 8 (160423391992112) false).map Grid.toRows)
private def box9447_8_gram17_left : Option (Grid 12) := box9447_8_gram17_leftRows.map Grid.ofRows
private theorem box9447_8_gram17_left_eq : splitChild? row9447Orientation.signs box9447_8_gram17_run0 0 0 7 8 (160423391992112) false = box9447_8_gram17_left := by decide +kernel

private def box9447_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_8_gram17_run0 0 0 7 8 (160423391992112) true).map Grid.toRows)
private def box9447_8_gram17_right : Option (Grid 12) := box9447_8_gram17_rightRows.map Grid.ofRows
private theorem box9447_8_gram17_right_eq : splitChild? row9447Orientation.signs box9447_8_gram17_run0 0 0 7 8 (160423391992112) true = box9447_8_gram17_right := by decide +kernel

private def box9447_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_8_gram17_left.bind (run row9447Orientation.signs 32 0x718381646132213043103210216340312130431032102163436172614031213043103210216374326132436140312130321021636132436121303210216321303210))).map Grid.toRows)
private def box9447_8_gram18_run0 : Option (Grid 12) := box9447_8_gram18_run0Rows.map Grid.ofRows
private theorem box9447_8_gram18_run0_eq : (box9447_8_gram17_left.bind (run row9447Orientation.signs 32 0x718381646132213043103210216340312130431032102163436172614031213043103210216374326132436140312130321021636132436121303210216321303210)) = box9447_8_gram18_run0 := by decide +kernel

private def box9447_8_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_8_gram18_run0.bind (run row9447Orientation.signs 1 0x7183))).map Grid.toRows)
private def box9447_8_gram18_run32 : Option (Grid 12) := box9447_8_gram18_run32Rows.map Grid.ofRows
private theorem box9447_8_gram18_run32_eq : (box9447_8_gram18_run0.bind (run row9447Orientation.signs 1 0x7183)) = box9447_8_gram18_run32 := by decide +kernel

private theorem box9447_8_gram18_run : box9447_8_gram17_left.bind (run row9447Orientation.signs 33 0x718381646132213043103210216340312130431032102163436172614031213043103210216374326132436140312130321021636132436121303210216321303210) = box9447_8_gram18_run32 :=
  run_from_eq row9447Orientation.signs 32 1 0x718381646132213043103210216340312130431032102163436172614031213043103210216374326132436140312130321021636132436121303210216321303210 box9447_8_gram18_run0_eq (box9447_8_gram18_run32_eq)

private def box9447_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_8_gram18_run32 0 0 6 7 (53781850616363) false).map Grid.toRows)
private def box9447_8_gram18_left : Option (Grid 12) := box9447_8_gram18_leftRows.map Grid.ofRows
private theorem box9447_8_gram18_left_eq : splitChild? row9447Orientation.signs box9447_8_gram18_run32 0 0 6 7 (53781850616363) false = box9447_8_gram18_left := by decide +kernel

private def box9447_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_8_gram18_run32 0 0 6 7 (53781850616363) true).map Grid.toRows)
private def box9447_8_gram18_right : Option (Grid 12) := box9447_8_gram18_rightRows.map Grid.ofRows
private theorem box9447_8_gram18_right_eq : splitChild? row9447Orientation.signs box9447_8_gram18_run32 0 0 6 7 (53781850616363) true = box9447_8_gram18_right := by decide +kernel

private def box9447_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_8_gram18_left.bind (run row9447Orientation.signs 6 0xb4327486b376b276b2637261))).map Grid.toRows)
private def box9447_8_gram19_run0 : Option (Grid 12) := box9447_8_gram19_run0Rows.map Grid.ofRows
private theorem box9447_8_gram19_run0_eq : (box9447_8_gram18_left.bind (run row9447Orientation.signs 6 0xb4327486b376b276b2637261)) = box9447_8_gram19_run0 := by decide +kernel

private theorem box9447_8_gram19_run : box9447_8_gram18_left.bind (run row9447Orientation.signs 6 0xb4327486b376b276b2637261) = box9447_8_gram19_run0 :=
  box9447_8_gram19_run0_eq

private def box9447_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_8_gram19_run0 0 0 7 8 (138794929577721) false).map Grid.toRows)
private def box9447_8_gram19_left : Option (Grid 12) := box9447_8_gram19_leftRows.map Grid.ofRows
private theorem box9447_8_gram19_left_eq : splitChild? row9447Orientation.signs box9447_8_gram19_run0 0 0 7 8 (138794929577721) false = box9447_8_gram19_left := by decide +kernel

private def box9447_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_8_gram19_run0 0 0 7 8 (138794929577721) true).map Grid.toRows)
private def box9447_8_gram19_right : Option (Grid 12) := box9447_8_gram19_rightRows.map Grid.ofRows
private theorem box9447_8_gram19_right_eq : splitChild? row9447Orientation.signs box9447_8_gram19_run0 0 0 7 8 (138794929577721) true = box9447_8_gram19_right := by decide +kernel

private def box9447_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_8_gram19_left.bind (run row9447Orientation.signs 2 0xa183a387))).map Grid.toRows)
private def box9447_8_gram20_run0 : Option (Grid 12) := box9447_8_gram20_run0Rows.map Grid.ofRows
private theorem box9447_8_gram20_run0_eq : (box9447_8_gram19_left.bind (run row9447Orientation.signs 2 0xa183a387)) = box9447_8_gram20_run0 := by decide +kernel

private theorem box9447_8_gram20_run : box9447_8_gram19_left.bind (run row9447Orientation.signs 2 0xa183a387) = box9447_8_gram20_run0 :=
  box9447_8_gram20_run0_eq

private def box9447_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_8_gram20_run0 0 0 6 7 (40185006050410) false).map Grid.toRows)
private def box9447_8_gram20_left : Option (Grid 12) := box9447_8_gram20_leftRows.map Grid.ofRows
private theorem box9447_8_gram20_left_eq : splitChild? row9447Orientation.signs box9447_8_gram20_run0 0 0 6 7 (40185006050410) false = box9447_8_gram20_left := by decide +kernel

private def box9447_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_8_gram20_run0 0 0 6 7 (40185006050410) true).map Grid.toRows)
private def box9447_8_gram20_right : Option (Grid 12) := box9447_8_gram20_rightRows.map Grid.ofRows
private theorem box9447_8_gram20_right_eq : splitChild? row9447Orientation.signs box9447_8_gram20_run0 0 0 6 7 (40185006050410) true = box9447_8_gram20_right := by decide +kernel

private def box9447_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_8_gram20_left.bind (run row9447Orientation.signs 32 0xa952a942a43243212130321092a5a29542632163a2439243a34263214321a9402130321090b893b7b3764376907696749764b364b064b4637463426321639643a243a043b062a0429042963270326032a2717261803160314031632143212130321093b7437642769764b3649364816471837463b26372632163a1429632b4326132726193416321432121303210a187b376437642768164a273a0737463726371632163613243212130321063a8a6877486427621767463a6717261))).map Grid.toRows)
private def box9447_8_gram21_run0 : Option (Grid 12) := box9447_8_gram21_run0Rows.map Grid.ofRows
private theorem box9447_8_gram21_run0_eq : (box9447_8_gram20_left.bind (run row9447Orientation.signs 32 0xa952a942a43243212130321092a5a29542632163a2439243a34263214321a9402130321090b893b7b3764376907696749764b364b064b4637463426321639643a243a043b062a0429042963270326032a2717261803160314031632143212130321093b7437642769764b3649364816471837463b26372632163a1429632b4326132726193416321432121303210a187b376437642768164a273a0737463726371632163613243212130321063a8a6877486427621767463a6717261)) = box9447_8_gram21_run0 := by decide +kernel

private def box9447_8_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_8_gram21_run0.bind (run row9447Orientation.signs 32 0xa952a942a43243212130321092a5a29542632163a2439243a34263214321a9402130321090b893b7b3764376907696749764b364b064b4637463426321639643a243a043b062a0429042963270326032a2717261803160314031632143212130321093b7437642769764b3649364816471837463b26372632163a142))).map Grid.toRows)
private def box9447_8_gram21_run32 : Option (Grid 12) := box9447_8_gram21_run32Rows.map Grid.ofRows
private theorem box9447_8_gram21_run32_eq : (box9447_8_gram21_run0.bind (run row9447Orientation.signs 32 0xa952a942a43243212130321092a5a29542632163a2439243a34263214321a9402130321090b893b7b3764376907696749764b364b064b4637463426321639643a243a043b062a0429042963270326032a2717261803160314031632143212130321093b7437642769764b3649364816471837463b26372632163a142)) = box9447_8_gram21_run32 := by decide +kernel

private def box9447_8_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_8_gram21_run32.bind (run row9447Orientation.signs 30 0xa952a942a43243212130321092a5a29542632163a2439243a34263214321a9402130321090b893b7b3764376907696749764b364b064b46374634263))).map Grid.toRows)
private def box9447_8_gram21_run64 : Option (Grid 12) := box9447_8_gram21_run64Rows.map Grid.ofRows
private theorem box9447_8_gram21_run64_eq : (box9447_8_gram21_run32.bind (run row9447Orientation.signs 30 0xa952a942a43243212130321092a5a29542632163a2439243a34263214321a9402130321090b893b7b3764376907696749764b364b064b46374634263)) = box9447_8_gram21_run64 := by decide +kernel

private theorem box9447_8_gram21_run : box9447_8_gram20_left.bind (run row9447Orientation.signs 94 0xa952a942a43243212130321092a5a29542632163a2439243a34263214321a9402130321090b893b7b3764376907696749764b364b064b4637463426321639643a243a043b062a0429042963270326032a2717261803160314031632143212130321093b7437642769764b3649364816471837463b26372632163a1429632b4326132726193416321432121303210a187b376437642768164a273a0737463726371632163613243212130321063a8a6877486427621767463a6717261) = box9447_8_gram21_run64 :=
  run_from_eq row9447Orientation.signs 32 62 0xa952a942a43243212130321092a5a29542632163a2439243a34263214321a9402130321090b893b7b3764376907696749764b364b064b4637463426321639643a243a043b062a0429042963270326032a2717261803160314031632143212130321093b7437642769764b3649364816471837463b26372632163a1429632b4326132726193416321432121303210a187b376437642768164a273a0737463726371632163613243212130321063a8a6877486427621767463a6717261 box9447_8_gram21_run0_eq (run_from_eq row9447Orientation.signs 32 30 0xa952a942a43243212130321092a5a29542632163a2439243a34263214321a9402130321090b893b7b3764376907696749764b364b064b4637463426321639643a243a043b062a0429042963270326032a2717261803160314031632143212130321093b7437642769764b3649364816471837463b26372632163a142 box9447_8_gram21_run32_eq (box9447_8_gram21_run64_eq))

def box9447_8_gram21 : Tree 12 := .close 94 0xa952a942a43243212130321092a5a29542632163a2439243a34263214321a9402130321090b893b7b3764376907696749764b364b064b4637463426321639643a243a043b062a0429042963270326032a2717261803160314031632143212130321093b7437642769764b3649364816471837463b26372632163a1429632b4326132726193416321432121303210a187b376437642768164a273a0737463726371632163613243212130321063a8a6877486427621767463a6717261
private theorem box9447_8_gram21_checked : box9447_8_gram21.checkToFrom row9447Orientation.signs (fun _ => false) box9447_8_gram20_left = true :=
  Tree.checkToFrom_close_eq box9447_8_gram21_run (by decide +kernel)

private def box9447_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_8_gram20_right.bind (run row9447Orientation.signs 18 0x10636032326163212130321021766174746343212130321074b642868276217682737263))).map Grid.toRows)
private def box9447_8_gram22_run0 : Option (Grid 12) := box9447_8_gram22_run0Rows.map Grid.ofRows
private theorem box9447_8_gram22_run0_eq : (box9447_8_gram20_right.bind (run row9447Orientation.signs 18 0x10636032326163212130321021766174746343212130321074b642868276217682737263)) = box9447_8_gram22_run0 := by decide +kernel

private theorem box9447_8_gram22_run : box9447_8_gram20_right.bind (run row9447Orientation.signs 18 0x10636032326163212130321021766174746343212130321074b642868276217682737263) = box9447_8_gram22_run0 :=
  box9447_8_gram22_run0_eq

def box9447_8_gram22 : Tree 12 := .close 18 0x10636032326163212130321021766174746343212130321074b642868276217682737263
private theorem box9447_8_gram22_checked : box9447_8_gram22.checkToFrom row9447Orientation.signs (fun _ => false) box9447_8_gram20_right = true :=
  Tree.checkToFrom_close_eq box9447_8_gram22_run (by decide +kernel)

def box9447_8_gram20 : Tree 12 := .split 2 0xa183a387 6 7 (40185006050410) box9447_8_gram21 box9447_8_gram22
private theorem box9447_8_gram20_checked : box9447_8_gram20.checkToFrom row9447Orientation.signs (fun _ => false) box9447_8_gram19_left = true :=
  Tree.checkToFrom_split_eq box9447_8_gram20_run box9447_8_gram20_left_eq box9447_8_gram20_right_eq box9447_8_gram21_checked box9447_8_gram22_checked

private def box9447_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_8_gram19_right.bind (run row9447Orientation.signs 15 0x106360323261632121303210217661747183742174864286817671838273))).map Grid.toRows)
private def box9447_8_gram23_run0 : Option (Grid 12) := box9447_8_gram23_run0Rows.map Grid.ofRows
private theorem box9447_8_gram23_run0_eq : (box9447_8_gram19_right.bind (run row9447Orientation.signs 15 0x106360323261632121303210217661747183742174864286817671838273)) = box9447_8_gram23_run0 := by decide +kernel

private theorem box9447_8_gram23_run : box9447_8_gram19_right.bind (run row9447Orientation.signs 15 0x106360323261632121303210217661747183742174864286817671838273) = box9447_8_gram23_run0 :=
  box9447_8_gram23_run0_eq

def box9447_8_gram23 : Tree 12 := .close 15 0x106360323261632121303210217661747183742174864286817671838273
private theorem box9447_8_gram23_checked : box9447_8_gram23.checkToFrom row9447Orientation.signs (fun _ => false) box9447_8_gram19_right = true :=
  Tree.checkToFrom_close_eq box9447_8_gram23_run (by decide +kernel)

def box9447_8_gram19 : Tree 12 := .split 6 0xb4327486b376b276b2637261 7 8 (138794929577721) box9447_8_gram20 box9447_8_gram23
private theorem box9447_8_gram19_checked : box9447_8_gram19.checkToFrom row9447Orientation.signs (fun _ => false) box9447_8_gram18_left = true :=
  Tree.checkToFrom_split_eq box9447_8_gram19_run box9447_8_gram19_left_eq box9447_8_gram19_right_eq box9447_8_gram20_checked box9447_8_gram23_checked

private def box9447_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_8_gram18_right.bind (run row9447Orientation.signs 14 0x6321213032106174217474b6b432743243214286b376b27682737263))).map Grid.toRows)
private def box9447_8_gram24_run0 : Option (Grid 12) := box9447_8_gram24_run0Rows.map Grid.ofRows
private theorem box9447_8_gram24_run0_eq : (box9447_8_gram18_right.bind (run row9447Orientation.signs 14 0x6321213032106174217474b6b432743243214286b376b27682737263)) = box9447_8_gram24_run0 := by decide +kernel

private theorem box9447_8_gram24_run : box9447_8_gram18_right.bind (run row9447Orientation.signs 14 0x6321213032106174217474b6b432743243214286b376b27682737263) = box9447_8_gram24_run0 :=
  box9447_8_gram24_run0_eq

def box9447_8_gram24 : Tree 12 := .close 14 0x6321213032106174217474b6b432743243214286b376b27682737263
private theorem box9447_8_gram24_checked : box9447_8_gram24.checkToFrom row9447Orientation.signs (fun _ => false) box9447_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box9447_8_gram24_run (by decide +kernel)

def box9447_8_gram18 : Tree 12 := .split 33 0x718381646132213043103210216340312130431032102163436172614031213043103210216374326132436140312130321021636132436121303210216321303210 6 7 (53781850616363) box9447_8_gram19 box9447_8_gram24
private theorem box9447_8_gram18_checked : box9447_8_gram18.checkToFrom row9447Orientation.signs (fun _ => false) box9447_8_gram17_left = true :=
  Tree.checkToFrom_split_eq box9447_8_gram18_run box9447_8_gram18_left_eq box9447_8_gram18_right_eq box9447_8_gram19_checked box9447_8_gram24_checked

private def box9447_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_8_gram17_right.bind (run row9447Orientation.signs 13 0x4310437640767684746370434372703260327241748676837432))).map Grid.toRows)
private def box9447_8_gram25_run0 : Option (Grid 12) := box9447_8_gram25_run0Rows.map Grid.ofRows
private theorem box9447_8_gram25_run0_eq : (box9447_8_gram17_right.bind (run row9447Orientation.signs 13 0x4310437640767684746370434372703260327241748676837432)) = box9447_8_gram25_run0 := by decide +kernel

private theorem box9447_8_gram25_run : box9447_8_gram17_right.bind (run row9447Orientation.signs 13 0x4310437640767684746370434372703260327241748676837432) = box9447_8_gram25_run0 :=
  box9447_8_gram25_run0_eq

def box9447_8_gram25 : Tree 12 := .close 13 0x4310437640767684746370434372703260327241748676837432
private theorem box9447_8_gram25_checked : box9447_8_gram25.checkToFrom row9447Orientation.signs (fun _ => false) box9447_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box9447_8_gram25_run (by decide +kernel)

def box9447_8_gram17 : Tree 12 := .split 2 0x74837263 7 8 (160423391992112) box9447_8_gram18 box9447_8_gram25
private theorem box9447_8_gram17_checked : box9447_8_gram17.checkToFrom row9447Orientation.signs (fun _ => false) box9447_8_gram16_left = true :=
  Tree.checkToFrom_split_eq box9447_8_gram17_run box9447_8_gram17_left_eq box9447_8_gram17_right_eq box9447_8_gram18_checked box9447_8_gram25_checked

private def box9447_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_8_gram16_right.bind (run row9447Orientation.signs 18 0x716476837432726172316321213032106187748681647183876372632163613221303210))).map Grid.toRows)
private def box9447_8_gram26_run0 : Option (Grid 12) := box9447_8_gram26_run0Rows.map Grid.ofRows
private theorem box9447_8_gram26_run0_eq : (box9447_8_gram16_right.bind (run row9447Orientation.signs 18 0x716476837432726172316321213032106187748681647183876372632163613221303210)) = box9447_8_gram26_run0 := by decide +kernel

private theorem box9447_8_gram26_run : box9447_8_gram16_right.bind (run row9447Orientation.signs 18 0x716476837432726172316321213032106187748681647183876372632163613221303210) = box9447_8_gram26_run0 :=
  box9447_8_gram26_run0_eq

def box9447_8_gram26 : Tree 12 := .close 18 0x716476837432726172316321213032106187748681647183876372632163613221303210
private theorem box9447_8_gram26_checked : box9447_8_gram26.checkToFrom row9447Orientation.signs (fun _ => false) box9447_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box9447_8_gram26_run (by decide +kernel)

def box9447_8_gram16 : Tree 12 := .split 40 0x8164216361322130321021632130321021632130321021632130321021632130321021632130321021632130321021632130321021632130321021632130321021638143213032107683216321303210 6 7 (80975539748269) box9447_8_gram17 box9447_8_gram26
private theorem box9447_8_gram16_checked : box9447_8_gram16.checkToFrom row9447Orientation.signs (fun _ => false) box9447_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box9447_8_gram16_run box9447_8_gram16_left_eq box9447_8_gram16_right_eq box9447_8_gram17_checked box9447_8_gram26_checked

def box9447_8_gram0 : Tree 12 := .split 29 0x2163321021632130321021632130321021633210216332402130431040313240431040314310403143104031326043104031431096b843614021 7 8 (117166467163331) box9447_8_gram1 box9447_8_gram16
private theorem box9447_8_gram0_checked : box9447_8_gram0.checkToFrom row9447Orientation.signs (fun _ => false) box9447_8_start = true :=
  Tree.checkToFrom_split_eq box9447_8_gram0_run box9447_8_gram0_left_eq box9447_8_gram0_right_eq box9447_8_gram1_checked box9447_8_gram16_checked

def box9447_8 : CoherenceTree 12 := .box box9447_8_gram0

theorem box9447_8_checked : box9447_8.withAngles row9447Pattern row9447Orientation.signs row9447Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9447Pattern) (s := row9447Orientation.signs) (cuts := row9447Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box9447_8_gram0)
    box9447_8_start_eq box9447_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
