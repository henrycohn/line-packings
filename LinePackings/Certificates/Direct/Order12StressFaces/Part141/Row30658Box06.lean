module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30658Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30658Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30658 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30658_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30658Pattern row30658Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box30658_6_start : Option (Grid 12) := box30658_6_startRows.map Grid.ofRows
private theorem box30658_6_start_eq : (some (angleStart row30658Pattern row30658Cuts (208590549928640, 208959985835573))) = box30658_6_start := by decide +kernel

private def box30658_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30658_6_start.bind (run row30658Orientation.signs 32 0xa287b2a652a68265b073b3a232a032b7a2875287b2a652a68265a061a287528752a6826560a27082408270626052a0618061a2875287b4758265a052605254b742b7b4a7a287528791b6b276827681a5768573856385a1856185b475a475b175a17581758265547176ba75ba52ba53b853a8b986a9867586b486b386538686b581b586a5a965))).map Grid.toRows)
private def box30658_6_gram0_run0 : Option (Grid 12) := box30658_6_gram0_run0Rows.map Grid.ofRows
private theorem box30658_6_gram0_run0_eq : (box30658_6_start.bind (run row30658Orientation.signs 32 0xa287b2a652a68265b073b3a232a032b7a2875287b2a652a68265a061a287528752a6826560a27082408270626052a0618061a2875287b4758265a052605254b742b7b4a7a287528791b6b276827681a5768573856385a1856185b475a475b175a17581758265547176ba75ba52ba53b853a8b986a9867586b486b386538686b581b586a5a965)) = box30658_6_gram0_run0 := by decide +kernel

private def box30658_6_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30658_6_gram0_run0.bind (run row30658Orientation.signs 32 0xa287b2a652a68265b073b3a232a032b7a2875287b2a652a68265a061a287528752a6826560a27082408270626052a0618061a2875287b4758265a052605254b742b7b4a7a287))).map Grid.toRows)
private def box30658_6_gram0_run32 : Option (Grid 12) := box30658_6_gram0_run32Rows.map Grid.ofRows
private theorem box30658_6_gram0_run32_eq : (box30658_6_gram0_run0.bind (run row30658Orientation.signs 32 0xa287b2a652a68265b073b3a232a032b7a2875287b2a652a68265a061a287528752a6826560a27082408270626052a0618061a2875287b4758265a052605254b742b7b4a7a287)) = box30658_6_gram0_run32 := by decide +kernel

private def box30658_6_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30658_6_gram0_run32.bind (run row30658Orientation.signs 3 0xa287b2a652a6))).map Grid.toRows)
private def box30658_6_gram0_run64 : Option (Grid 12) := box30658_6_gram0_run64Rows.map Grid.ofRows
private theorem box30658_6_gram0_run64_eq : (box30658_6_gram0_run32.bind (run row30658Orientation.signs 3 0xa287b2a652a6)) = box30658_6_gram0_run64 := by decide +kernel

private theorem box30658_6_gram0_run : box30658_6_start.bind (run row30658Orientation.signs 67 0xa287b2a652a68265b073b3a232a032b7a2875287b2a652a68265a061a287528752a6826560a27082408270626052a0618061a2875287b4758265a052605254b742b7b4a7a287528791b6b276827681a5768573856385a1856185b475a475b175a17581758265547176ba75ba52ba53b853a8b986a9867586b486b386538686b581b586a5a965) = box30658_6_gram0_run64 :=
  run_from_eq row30658Orientation.signs 32 35 0xa287b2a652a68265b073b3a232a032b7a2875287b2a652a68265a061a287528752a6826560a27082408270626052a0618061a2875287b4758265a052605254b742b7b4a7a287528791b6b276827681a5768573856385a1856185b475a475b175a17581758265547176ba75ba52ba53b853a8b986a9867586b486b386538686b581b586a5a965 box30658_6_gram0_run0_eq (run_from_eq row30658Orientation.signs 32 3 0xa287b2a652a68265b073b3a232a032b7a2875287b2a652a68265a061a287528752a6826560a27082408270626052a0618061a2875287b4758265a052605254b742b7b4a7a287 box30658_6_gram0_run32_eq (box30658_6_gram0_run64_eq))

private def box30658_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30658Orientation.signs box30658_6_gram0_run64 0 0 0 4 (98194629414409) false).map Grid.toRows)
private def box30658_6_gram0_left : Option (Grid 12) := box30658_6_gram0_leftRows.map Grid.ofRows
private theorem box30658_6_gram0_left_eq : splitChild? row30658Orientation.signs box30658_6_gram0_run64 0 0 0 4 (98194629414409) false = box30658_6_gram0_left := by decide +kernel

private def box30658_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30658Orientation.signs box30658_6_gram0_run64 0 0 0 4 (98194629414409) true).map Grid.toRows)
private def box30658_6_gram0_right : Option (Grid 12) := box30658_6_gram0_rightRows.map Grid.ofRows
private theorem box30658_6_gram0_right_eq : splitChild? row30658Orientation.signs box30658_6_gram0_run64 0 0 0 4 (98194629414409) true = box30658_6_gram0_right := by decide +kernel

private def box30658_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30658_6_gram0_left.bind (run row30658Orientation.signs 2 0x21a6a073))).map Grid.toRows)
private def box30658_6_gram1_run0 : Option (Grid 12) := box30658_6_gram1_run0Rows.map Grid.ofRows
private theorem box30658_6_gram1_run0_eq : (box30658_6_gram0_left.bind (run row30658Orientation.signs 2 0x21a6a073)) = box30658_6_gram1_run0 := by decide +kernel

private theorem box30658_6_gram1_run : box30658_6_gram0_left.bind (run row30658Orientation.signs 2 0x21a6a073) = box30658_6_gram1_run0 :=
  box30658_6_gram1_run0_eq

private def box30658_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30658Orientation.signs box30658_6_gram1_run0 0 0 1 3 (144485858393568) false).map Grid.toRows)
private def box30658_6_gram1_left : Option (Grid 12) := box30658_6_gram1_leftRows.map Grid.ofRows
private theorem box30658_6_gram1_left_eq : splitChild? row30658Orientation.signs box30658_6_gram1_run0 0 0 1 3 (144485858393568) false = box30658_6_gram1_left := by decide +kernel

private def box30658_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30658Orientation.signs box30658_6_gram1_run0 0 0 1 3 (144485858393568) true).map Grid.toRows)
private def box30658_6_gram1_right : Option (Grid 12) := box30658_6_gram1_rightRows.map Grid.ofRows
private theorem box30658_6_gram1_right_eq : splitChild? row30658Orientation.signs box30658_6_gram1_run0 0 0 1 3 (144485858393568) true = box30658_6_gram1_right := by decide +kernel

private def box30658_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30658_6_gram1_left.bind (run row30658Orientation.signs 32 0x817571949753815353815371813091b6b9a6a986958673856185b1758175317571948163985397537153638153719586918673856185817571948163985391b697865386718561858163985363815386618581636381813031866185816380a26381))).map Grid.toRows)
private def box30658_6_gram2_run0 : Option (Grid 12) := box30658_6_gram2_run0Rows.map Grid.ofRows
private theorem box30658_6_gram2_run0_eq : (box30658_6_gram1_left.bind (run row30658Orientation.signs 32 0x817571949753815353815371813091b6b9a6a986958673856185b1758175317571948163985397537153638153719586918673856185817571948163985391b697865386718561858163985363815386618581636381813031866185816380a26381)) = box30658_6_gram2_run0 := by decide +kernel

private def box30658_6_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30658_6_gram2_run0.bind (run row30658Orientation.signs 17 0x817571949753815353815371813091b6b9a6a986958673856185b175817531757194))).map Grid.toRows)
private def box30658_6_gram2_run32 : Option (Grid 12) := box30658_6_gram2_run32Rows.map Grid.ofRows
private theorem box30658_6_gram2_run32_eq : (box30658_6_gram2_run0.bind (run row30658Orientation.signs 17 0x817571949753815353815371813091b6b9a6a986958673856185b175817531757194)) = box30658_6_gram2_run32 := by decide +kernel

private theorem box30658_6_gram2_run : box30658_6_gram1_left.bind (run row30658Orientation.signs 49 0x817571949753815353815371813091b6b9a6a986958673856185b1758175317571948163985397537153638153719586918673856185817571948163985391b697865386718561858163985363815386618581636381813031866185816380a26381) = box30658_6_gram2_run32 :=
  run_from_eq row30658Orientation.signs 32 17 0x817571949753815353815371813091b6b9a6a986958673856185b1758175317571948163985397537153638153719586918673856185817571948163985391b697865386718561858163985363815386618581636381813031866185816380a26381 box30658_6_gram2_run0_eq (box30658_6_gram2_run32_eq)

def box30658_6_gram2 : Tree 12 := .close 49 0x817571949753815353815371813091b6b9a6a986958673856185b1758175317571948163985397537153638153719586918673856185817571948163985391b697865386718561858163985363815386618581636381813031866185816380a26381
private theorem box30658_6_gram2_checked : box30658_6_gram2.checkToFrom row30658Orientation.signs (fun _ => false) box30658_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box30658_6_gram2_run (by decide +kernel)

private def box30658_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30658_6_gram1_right.bind (run row30658Orientation.signs 21 0x9175719491749754975371625481213032b79586b3865386918673858175985353826372716221303210))).map Grid.toRows)
private def box30658_6_gram3_run0 : Option (Grid 12) := box30658_6_gram3_run0Rows.map Grid.ofRows
private theorem box30658_6_gram3_run0_eq : (box30658_6_gram1_right.bind (run row30658Orientation.signs 21 0x9175719491749754975371625481213032b79586b3865386918673858175985353826372716221303210)) = box30658_6_gram3_run0 := by decide +kernel

private theorem box30658_6_gram3_run : box30658_6_gram1_right.bind (run row30658Orientation.signs 21 0x9175719491749754975371625481213032b79586b3865386918673858175985353826372716221303210) = box30658_6_gram3_run0 :=
  box30658_6_gram3_run0_eq

def box30658_6_gram3 : Tree 12 := .close 21 0x9175719491749754975371625481213032b79586b3865386918673858175985353826372716221303210
private theorem box30658_6_gram3_checked : box30658_6_gram3.checkToFrom row30658Orientation.signs (fun _ => false) box30658_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box30658_6_gram3_run (by decide +kernel)

def box30658_6_gram1 : Tree 12 := .split 2 0x21a6a073 1 3 (144485858393568) box30658_6_gram2 box30658_6_gram3
private theorem box30658_6_gram1_checked : box30658_6_gram1.checkToFrom row30658Orientation.signs (fun _ => false) box30658_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box30658_6_gram1_run box30658_6_gram1_left_eq box30658_6_gram1_right_eq box30658_6_gram2_checked box30658_6_gram3_checked

private def box30658_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30658_6_gram0_right.bind (run row30658Orientation.signs 32 0x9043409190414390914091304310319490a34093a0b240b1b0419041431043a791b6b9a6a9866185b175817531757194b0739853716091b6b9a6a98697869586538673856185b1758175985363a260a232a07160a3b8958653869853a0b270b2b3a263a2b0a260a2706232a0a3b832b7a287b2a6538673858265a0b2b3a263a260a2538232a032b7a287b2a652a68265a093a073a0b2b0419041))).map Grid.toRows)
private def box30658_6_gram4_run0 : Option (Grid 12) := box30658_6_gram4_run0Rows.map Grid.ofRows
private theorem box30658_6_gram4_run0_eq : (box30658_6_gram0_right.bind (run row30658Orientation.signs 32 0x9043409190414390914091304310319490a34093a0b240b1b0419041431043a791b6b9a6a9866185b175817531757194b0739853716091b6b9a6a98697869586538673856185b1758175985363a260a232a07160a3b8958653869853a0b270b2b3a263a2b0a260a2706232a0a3b832b7a287b2a6538673858265a0b2b3a263a260a2538232a032b7a287b2a652a68265a093a073a0b2b0419041)) = box30658_6_gram4_run0 := by decide +kernel

private def box30658_6_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30658_6_gram4_run0.bind (run row30658Orientation.signs 32 0x9043409190414390914091304310319490a34093a0b240b1b0419041431043a791b6b9a6a9866185b175817531757194b0739853716091b6b9a6a98697869586538673856185b1758175985363a260a232a07160a3b895865386))).map Grid.toRows)
private def box30658_6_gram4_run32 : Option (Grid 12) := box30658_6_gram4_run32Rows.map Grid.ofRows
private theorem box30658_6_gram4_run32_eq : (box30658_6_gram4_run0.bind (run row30658Orientation.signs 32 0x9043409190414390914091304310319490a34093a0b240b1b0419041431043a791b6b9a6a9866185b175817531757194b0739853716091b6b9a6a98697869586538673856185b1758175985363a260a232a07160a3b895865386)) = box30658_6_gram4_run32 := by decide +kernel

private def box30658_6_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30658_6_gram4_run32.bind (run row30658Orientation.signs 13 0x9043409190414390914091304310319490a34093a0b240b1b041))).map Grid.toRows)
private def box30658_6_gram4_run64 : Option (Grid 12) := box30658_6_gram4_run64Rows.map Grid.ofRows
private theorem box30658_6_gram4_run64_eq : (box30658_6_gram4_run32.bind (run row30658Orientation.signs 13 0x9043409190414390914091304310319490a34093a0b240b1b041)) = box30658_6_gram4_run64 := by decide +kernel

private theorem box30658_6_gram4_run : box30658_6_gram0_right.bind (run row30658Orientation.signs 77 0x9043409190414390914091304310319490a34093a0b240b1b0419041431043a791b6b9a6a9866185b175817531757194b0739853716091b6b9a6a98697869586538673856185b1758175985363a260a232a07160a3b8958653869853a0b270b2b3a263a2b0a260a2706232a0a3b832b7a287b2a6538673858265a0b2b3a263a260a2538232a032b7a287b2a652a68265a093a073a0b2b0419041) = box30658_6_gram4_run64 :=
  run_from_eq row30658Orientation.signs 32 45 0x9043409190414390914091304310319490a34093a0b240b1b0419041431043a791b6b9a6a9866185b175817531757194b0739853716091b6b9a6a98697869586538673856185b1758175985363a260a232a07160a3b8958653869853a0b270b2b3a263a2b0a260a2706232a0a3b832b7a287b2a6538673858265a0b2b3a263a260a2538232a032b7a287b2a652a68265a093a073a0b2b0419041 box30658_6_gram4_run0_eq (run_from_eq row30658Orientation.signs 32 13 0x9043409190414390914091304310319490a34093a0b240b1b0419041431043a791b6b9a6a9866185b175817531757194b0739853716091b6b9a6a98697869586538673856185b1758175985363a260a232a07160a3b895865386 box30658_6_gram4_run32_eq (box30658_6_gram4_run64_eq))

def box30658_6_gram4 : Tree 12 := .close 77 0x9043409190414390914091304310319490a34093a0b240b1b0419041431043a791b6b9a6a9866185b175817531757194b0739853716091b6b9a6a98697869586538673856185b1758175985363a260a232a07160a3b8958653869853a0b270b2b3a263a2b0a260a2706232a0a3b832b7a287b2a6538673858265a0b2b3a263a260a2538232a032b7a287b2a652a68265a093a073a0b2b0419041
private theorem box30658_6_gram4_checked : box30658_6_gram4.checkToFrom row30658Orientation.signs (fun _ => false) box30658_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box30658_6_gram4_run (by decide +kernel)

def box30658_6_gram0 : Tree 12 := .split 67 0xa287b2a652a68265b073b3a232a032b7a2875287b2a652a68265a061a287528752a6826560a27082408270626052a0618061a2875287b4758265a052605254b742b7b4a7a287528791b6b276827681a5768573856385a1856185b475a475b175a17581758265547176ba75ba52ba53b853a8b986a9867586b486b386538686b581b586a5a965 0 4 (98194629414409) box30658_6_gram1 box30658_6_gram4
private theorem box30658_6_gram0_checked : box30658_6_gram0.checkToFrom row30658Orientation.signs (fun _ => false) box30658_6_start = true :=
  Tree.checkToFrom_split_eq box30658_6_gram0_run box30658_6_gram0_left_eq box30658_6_gram0_right_eq box30658_6_gram1_checked box30658_6_gram4_checked

def box30658_6 : CoherenceTree 12 := .box box30658_6_gram0

theorem box30658_6_checked : box30658_6.withAngles row30658Pattern row30658Orientation.signs row30658Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30658Pattern) (s := row30658Orientation.signs) (cuts := row30658Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box30658_6_gram0)
    box30658_6_start_eq box30658_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
