module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box08.Bounds

/-! # Gram checks for row 12112 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_8_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram350_right.bind (run row12112Orientation.signs 6 0x513272835162653261322130))).map Grid.toRows)
private def box12112_8_gram366_run0 : Option (Grid 12) := box12112_8_gram366_run0Rows.map Grid.ofRows
private theorem box12112_8_gram366_run0_eq : (box12112_8_gram350_right.bind (run row12112Orientation.signs 6 0x513272835162653261322130)) = box12112_8_gram366_run0 := by decide +kernel

private theorem box12112_8_gram366_run : box12112_8_gram350_right.bind (run row12112Orientation.signs 6 0x513272835162653261322130) = box12112_8_gram366_run0 :=
  box12112_8_gram366_run0_eq

private def box12112_8_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram366_run0 0 0 3 6 (36761313329966) false).map Grid.toRows)
private def box12112_8_gram366_left : Option (Grid 12) := box12112_8_gram366_leftRows.map Grid.ofRows
private theorem box12112_8_gram366_left_eq : splitChild? row12112Orientation.signs box12112_8_gram366_run0 0 0 3 6 (36761313329966) false = box12112_8_gram366_left := by decide +kernel

private def box12112_8_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram366_run0 0 0 3 6 (36761313329966) true).map Grid.toRows)
private def box12112_8_gram366_right : Option (Grid 12) := box12112_8_gram366_rightRows.map Grid.ofRows
private theorem box12112_8_gram366_right_eq : splitChild? row12112Orientation.signs box12112_8_gram366_run0 0 0 3 6 (36761313329966) true = box12112_8_gram366_right := by decide +kernel

private def box12112_8_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram366_left.bind (run row12112Orientation.signs 1 0xb263))).map Grid.toRows)
private def box12112_8_gram367_run0 : Option (Grid 12) := box12112_8_gram367_run0Rows.map Grid.ofRows
private theorem box12112_8_gram367_run0_eq : (box12112_8_gram366_left.bind (run row12112Orientation.signs 1 0xb263)) = box12112_8_gram367_run0 := by decide +kernel

private theorem box12112_8_gram367_run : box12112_8_gram366_left.bind (run row12112Orientation.signs 1 0xb263) = box12112_8_gram367_run0 :=
  box12112_8_gram367_run0_eq

private def box12112_8_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram367_run0 0 0 2 8 (-135120817922786) false).map Grid.toRows)
private def box12112_8_gram367_left : Option (Grid 12) := box12112_8_gram367_leftRows.map Grid.ofRows
private theorem box12112_8_gram367_left_eq : splitChild? row12112Orientation.signs box12112_8_gram367_run0 0 0 2 8 (-135120817922786) false = box12112_8_gram367_left := by decide +kernel

private def box12112_8_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram367_run0 0 0 2 8 (-135120817922786) true).map Grid.toRows)
private def box12112_8_gram367_right : Option (Grid 12) := box12112_8_gram367_rightRows.map Grid.ofRows
private theorem box12112_8_gram367_right_eq : splitChild? row12112Orientation.signs box12112_8_gram367_run0 0 0 2 8 (-135120817922786) true = box12112_8_gram367_right := by decide +kernel

private def box12112_8_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram367_left.bind (run row12112Orientation.signs 5 0x72857521728575217283))).map Grid.toRows)
private def box12112_8_gram368_run0 : Option (Grid 12) := box12112_8_gram368_run0Rows.map Grid.ofRows
private theorem box12112_8_gram368_run0_eq : (box12112_8_gram367_left.bind (run row12112Orientation.signs 5 0x72857521728575217283)) = box12112_8_gram368_run0 := by decide +kernel

private theorem box12112_8_gram368_run : box12112_8_gram367_left.bind (run row12112Orientation.signs 5 0x72857521728575217283) = box12112_8_gram368_run0 :=
  box12112_8_gram368_run0_eq

private def box12112_8_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram368_run0 0 0 2 3 (62641964166400) false).map Grid.toRows)
private def box12112_8_gram368_left : Option (Grid 12) := box12112_8_gram368_leftRows.map Grid.ofRows
private theorem box12112_8_gram368_left_eq : splitChild? row12112Orientation.signs box12112_8_gram368_run0 0 0 2 3 (62641964166400) false = box12112_8_gram368_left := by decide +kernel

private def box12112_8_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram368_run0 0 0 2 3 (62641964166400) true).map Grid.toRows)
private def box12112_8_gram368_right : Option (Grid 12) := box12112_8_gram368_rightRows.map Grid.ofRows
private theorem box12112_8_gram368_right_eq : splitChild? row12112Orientation.signs box12112_8_gram368_run0 0 0 2 3 (62641964166400) true = box12112_8_gram368_right := by decide +kernel

private def box12112_8_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram368_left.bind (run row12112Orientation.signs 30 0x51bab1a5b563b372b172a152a2b1b1a5b563b263b372b17271327285b263b37275327285a19472839183b2639362b162753265328132513292712130))).map Grid.toRows)
private def box12112_8_gram369_run0 : Option (Grid 12) := box12112_8_gram369_run0Rows.map Grid.ofRows
private theorem box12112_8_gram369_run0_eq : (box12112_8_gram368_left.bind (run row12112Orientation.signs 30 0x51bab1a5b563b372b172a152a2b1b1a5b563b263b372b17271327285b263b37275327285a19472839183b2639362b162753265328132513292712130)) = box12112_8_gram369_run0 := by decide +kernel

private theorem box12112_8_gram369_run : box12112_8_gram368_left.bind (run row12112Orientation.signs 30 0x51bab1a5b563b372b172a152a2b1b1a5b563b263b372b17271327285b263b37275327285a19472839183b2639362b162753265328132513292712130) = box12112_8_gram369_run0 :=
  box12112_8_gram369_run0_eq

def box12112_8_gram369 : Tree 12 := .close 30 0x51bab1a5b563b372b172a152a2b1b1a5b563b263b372b17271327285b263b37275327285a19472839183b2639362b162753265328132513292712130
private theorem box12112_8_gram369_checked : box12112_8_gram369.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram368_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram369_run (by decide +kernel)

private def box12112_8_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram368_right.bind (run row12112Orientation.signs 14 0x80328296928686929271728572837183917281528632813275212130))).map Grid.toRows)
private def box12112_8_gram370_run0 : Option (Grid 12) := box12112_8_gram370_run0Rows.map Grid.ofRows
private theorem box12112_8_gram370_run0_eq : (box12112_8_gram368_right.bind (run row12112Orientation.signs 14 0x80328296928686929271728572837183917281528632813275212130)) = box12112_8_gram370_run0 := by decide +kernel

private theorem box12112_8_gram370_run : box12112_8_gram368_right.bind (run row12112Orientation.signs 14 0x80328296928686929271728572837183917281528632813275212130) = box12112_8_gram370_run0 :=
  box12112_8_gram370_run0_eq

def box12112_8_gram370 : Tree 12 := .close 14 0x80328296928686929271728572837183917281528632813275212130
private theorem box12112_8_gram370_checked : box12112_8_gram370.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram368_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram370_run (by decide +kernel)

def box12112_8_gram368 : Tree 12 := .split 5 0x72857521728575217283 2 3 (62641964166400) box12112_8_gram369 box12112_8_gram370
private theorem box12112_8_gram368_checked : box12112_8_gram368.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram367_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram368_run box12112_8_gram368_left_eq box12112_8_gram368_right_eq box12112_8_gram369_checked box12112_8_gram370_checked

private theorem box12112_8_gram371_run : box12112_8_gram367_right.bind (run row12112Orientation.signs 0 0x0) = box12112_8_gram367_right :=
  run_from_zero row12112Orientation.signs 0 box12112_8_gram367_right

private def box12112_8_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram367_right 0 0 2 3 (62641964166400) false).map Grid.toRows)
private def box12112_8_gram371_left : Option (Grid 12) := box12112_8_gram371_leftRows.map Grid.ofRows
private theorem box12112_8_gram371_left_eq : splitChild? row12112Orientation.signs box12112_8_gram367_right 0 0 2 3 (62641964166400) false = box12112_8_gram371_left := by decide +kernel

private def box12112_8_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram367_right 0 0 2 3 (62641964166400) true).map Grid.toRows)
private def box12112_8_gram371_right : Option (Grid 12) := box12112_8_gram371_rightRows.map Grid.ofRows
private theorem box12112_8_gram371_right_eq : splitChild? row12112Orientation.signs box12112_8_gram367_right 0 0 2 3 (62641964166400) true = box12112_8_gram371_right := by decide +kernel

private def box12112_8_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram371_left.bind (run row12112Orientation.signs 8 0x927172857683b1628652653251322130))).map Grid.toRows)
private def box12112_8_gram372_run0 : Option (Grid 12) := box12112_8_gram372_run0Rows.map Grid.ofRows
private theorem box12112_8_gram372_run0_eq : (box12112_8_gram371_left.bind (run row12112Orientation.signs 8 0x927172857683b1628652653251322130)) = box12112_8_gram372_run0 := by decide +kernel

private theorem box12112_8_gram372_run : box12112_8_gram371_left.bind (run row12112Orientation.signs 8 0x927172857683b1628652653251322130) = box12112_8_gram372_run0 :=
  box12112_8_gram372_run0_eq

private def box12112_8_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram372_run0 0 0 3 6 (24712096802127) false).map Grid.toRows)
private def box12112_8_gram372_left : Option (Grid 12) := box12112_8_gram372_leftRows.map Grid.ofRows
private theorem box12112_8_gram372_left_eq : splitChild? row12112Orientation.signs box12112_8_gram372_run0 0 0 3 6 (24712096802127) false = box12112_8_gram372_left := by decide +kernel

private def box12112_8_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram372_run0 0 0 3 6 (24712096802127) true).map Grid.toRows)
private def box12112_8_gram372_right : Option (Grid 12) := box12112_8_gram372_rightRows.map Grid.ofRows
private theorem box12112_8_gram372_right_eq : splitChild? row12112Orientation.signs box12112_8_gram372_run0 0 0 3 6 (24712096802127) true = box12112_8_gram372_right := by decide +kernel

private def box12112_8_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram372_left.bind (run row12112Orientation.signs 32 0x91b6b196b986b1a591a486b3b983b873b563b372a152a2b1b321b1a5b563b263b372b17286328673b263b3727632713272837263a1947683b2639163936265326132))).map Grid.toRows)
private def box12112_8_gram373_run0 : Option (Grid 12) := box12112_8_gram373_run0Rows.map Grid.ofRows
private theorem box12112_8_gram373_run0_eq : (box12112_8_gram372_left.bind (run row12112Orientation.signs 32 0x91b6b196b986b1a591a486b3b983b873b563b372a152a2b1b321b1a5b563b263b372b17286328673b263b3727632713272837263a1947683b2639163936265326132)) = box12112_8_gram373_run0 := by decide +kernel

private def box12112_8_gram373_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram373_run0.bind (run row12112Orientation.signs 1 0x91b6))).map Grid.toRows)
private def box12112_8_gram373_run32 : Option (Grid 12) := box12112_8_gram373_run32Rows.map Grid.ofRows
private theorem box12112_8_gram373_run32_eq : (box12112_8_gram373_run0.bind (run row12112Orientation.signs 1 0x91b6)) = box12112_8_gram373_run32 := by decide +kernel

private theorem box12112_8_gram373_run : box12112_8_gram372_left.bind (run row12112Orientation.signs 33 0x91b6b196b986b1a591a486b3b983b873b563b372a152a2b1b321b1a5b563b263b372b17286328673b263b3727632713272837263a1947683b2639163936265326132) = box12112_8_gram373_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x91b6b196b986b1a591a486b3b983b873b563b372a152a2b1b321b1a5b563b263b372b17286328673b263b3727632713272837263a1947683b2639163936265326132 box12112_8_gram373_run0_eq (box12112_8_gram373_run32_eq)

def box12112_8_gram373 : Tree 12 := .close 33 0x91b6b196b986b1a591a486b3b983b873b563b372a152a2b1b321b1a5b563b263b372b17286328673b263b3727632713272837263a1947683b2639163936265326132
private theorem box12112_8_gram373_checked : box12112_8_gram373.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram372_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram373_run (by decide +kernel)

private def box12112_8_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram372_right.bind (run row12112Orientation.signs 18 0x21b7b1a5a194b563b2639163b3729362b263b37271329271728372857563b26365326132))).map Grid.toRows)
private def box12112_8_gram374_run0 : Option (Grid 12) := box12112_8_gram374_run0Rows.map Grid.ofRows
private theorem box12112_8_gram374_run0_eq : (box12112_8_gram372_right.bind (run row12112Orientation.signs 18 0x21b7b1a5a194b563b2639163b3729362b263b37271329271728372857563b26365326132)) = box12112_8_gram374_run0 := by decide +kernel

private theorem box12112_8_gram374_run : box12112_8_gram372_right.bind (run row12112Orientation.signs 18 0x21b7b1a5a194b563b2639163b3729362b263b37271329271728372857563b26365326132) = box12112_8_gram374_run0 :=
  box12112_8_gram374_run0_eq

def box12112_8_gram374 : Tree 12 := .close 18 0x21b7b1a5a194b563b2639163b3729362b263b37271329271728372857563b26365326132
private theorem box12112_8_gram374_checked : box12112_8_gram374.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram372_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram374_run (by decide +kernel)

def box12112_8_gram372 : Tree 12 := .split 8 0x927172857683b1628652653251322130 3 6 (24712096802127) box12112_8_gram373 box12112_8_gram374
private theorem box12112_8_gram372_checked : box12112_8_gram372.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram371_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram372_run box12112_8_gram372_left_eq box12112_8_gram372_right_eq box12112_8_gram373_checked box12112_8_gram374_checked

private def box12112_8_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram371_right.bind (run row12112Orientation.signs 14 0x72859271752172859183752172839362b16286528132513292712130))).map Grid.toRows)
private def box12112_8_gram375_run0 : Option (Grid 12) := box12112_8_gram375_run0Rows.map Grid.ofRows
private theorem box12112_8_gram375_run0_eq : (box12112_8_gram371_right.bind (run row12112Orientation.signs 14 0x72859271752172859183752172839362b16286528132513292712130)) = box12112_8_gram375_run0 := by decide +kernel

private theorem box12112_8_gram375_run : box12112_8_gram371_right.bind (run row12112Orientation.signs 14 0x72859271752172859183752172839362b16286528132513292712130) = box12112_8_gram375_run0 :=
  box12112_8_gram375_run0_eq

private def box12112_8_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram375_run0 0 0 3 6 (24712096802127) false).map Grid.toRows)
private def box12112_8_gram375_left : Option (Grid 12) := box12112_8_gram375_leftRows.map Grid.ofRows
private theorem box12112_8_gram375_left_eq : splitChild? row12112Orientation.signs box12112_8_gram375_run0 0 0 3 6 (24712096802127) false = box12112_8_gram375_left := by decide +kernel

private def box12112_8_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram375_run0 0 0 3 6 (24712096802127) true).map Grid.toRows)
private def box12112_8_gram375_right : Option (Grid 12) := box12112_8_gram375_rightRows.map Grid.ofRows
private theorem box12112_8_gram375_right_eq : splitChild? row12112Orientation.signs box12112_8_gram375_run0 0 0 3 6 (24712096802127) true = box12112_8_gram375_right := by decide +kernel

private def box12112_8_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram375_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a5b563b263b372b1727132b263b372b2637263b3727683b26372638690b37676838063869080639071869070639071a194768391837063936290628632763265326032))).map Grid.toRows)
private def box12112_8_gram376_run0 : Option (Grid 12) := box12112_8_gram376_run0Rows.map Grid.ofRows
private theorem box12112_8_gram376_run0_eq : (box12112_8_gram375_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a5b563b263b372b1727132b263b372b2637263b3727683b26372638690b37676838063869080639071869070639071a194768391837063936290628632763265326032)) = box12112_8_gram376_run0 := by decide +kernel

private def box12112_8_gram376_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram376_run0.bind (run row12112Orientation.signs 14 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a5b563))).map Grid.toRows)
private def box12112_8_gram376_run32 : Option (Grid 12) := box12112_8_gram376_run32Rows.map Grid.ofRows
private theorem box12112_8_gram376_run32_eq : (box12112_8_gram376_run0.bind (run row12112Orientation.signs 14 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a5b563)) = box12112_8_gram376_run32 := by decide +kernel

private theorem box12112_8_gram376_run : box12112_8_gram375_left.bind (run row12112Orientation.signs 46 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a5b563b263b372b1727132b263b372b2637263b3727683b26372638690b37676838063869080639071869070639071a194768391837063936290628632763265326032) = box12112_8_gram376_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a5b563b263b372b1727132b263b372b2637263b3727683b26372638690b37676838063869080639071869070639071a194768391837063936290628632763265326032 box12112_8_gram376_run0_eq (box12112_8_gram376_run32_eq)

def box12112_8_gram376 : Tree 12 := .close 46 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a5b563b263b372b1727132b263b372b2637263b3727683b26372638690b37676838063869080639071869070639071a194768391837063936290628632763265326032
private theorem box12112_8_gram376_checked : box12112_8_gram376.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram375_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram376_run (by decide +kernel)

private def box12112_8_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram375_right.bind (run row12112Orientation.signs 32 0x719691a476b376839183817371b2b372a1527132a2b1b3218690b1a57285b563b2638063b372b172a1527132a2b1b321869075bab1a57285b563b2638063b372b172869075ba7285b563b263b37275bab563b263b372b263b3729071a721b2637063b372a251a19476839183b26393629062653261326032))).map Grid.toRows)
private def box12112_8_gram377_run0 : Option (Grid 12) := box12112_8_gram377_run0Rows.map Grid.ofRows
private theorem box12112_8_gram377_run0_eq : (box12112_8_gram375_right.bind (run row12112Orientation.signs 32 0x719691a476b376839183817371b2b372a1527132a2b1b3218690b1a57285b563b2638063b372b172a1527132a2b1b321869075bab1a57285b563b2638063b372b172869075ba7285b563b263b37275bab563b263b372b263b3729071a721b2637063b372a251a19476839183b26393629062653261326032)) = box12112_8_gram377_run0 := by decide +kernel

private def box12112_8_gram377_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram377_run0.bind (run row12112Orientation.signs 28 0x719691a476b376839183817371b2b372a1527132a2b1b3218690b1a57285b563b2638063b372b172a1527132a2b1b321869075bab1a57285))).map Grid.toRows)
private def box12112_8_gram377_run32 : Option (Grid 12) := box12112_8_gram377_run32Rows.map Grid.ofRows
private theorem box12112_8_gram377_run32_eq : (box12112_8_gram377_run0.bind (run row12112Orientation.signs 28 0x719691a476b376839183817371b2b372a1527132a2b1b3218690b1a57285b563b2638063b372b172a1527132a2b1b321869075bab1a57285)) = box12112_8_gram377_run32 := by decide +kernel

private theorem box12112_8_gram377_run : box12112_8_gram375_right.bind (run row12112Orientation.signs 60 0x719691a476b376839183817371b2b372a1527132a2b1b3218690b1a57285b563b2638063b372b172a1527132a2b1b321869075bab1a57285b563b2638063b372b172869075ba7285b563b263b37275bab563b263b372b263b3729071a721b2637063b372a251a19476839183b26393629062653261326032) = box12112_8_gram377_run32 :=
  run_from_eq row12112Orientation.signs 32 28 0x719691a476b376839183817371b2b372a1527132a2b1b3218690b1a57285b563b2638063b372b172a1527132a2b1b321869075bab1a57285b563b2638063b372b172869075ba7285b563b263b37275bab563b263b372b263b3729071a721b2637063b372a251a19476839183b26393629062653261326032 box12112_8_gram377_run0_eq (box12112_8_gram377_run32_eq)

def box12112_8_gram377 : Tree 12 := .close 60 0x719691a476b376839183817371b2b372a1527132a2b1b3218690b1a57285b563b2638063b372b172a1527132a2b1b321869075bab1a57285b563b2638063b372b172869075ba7285b563b263b37275bab563b263b372b263b3729071a721b2637063b372a251a19476839183b26393629062653261326032
private theorem box12112_8_gram377_checked : box12112_8_gram377.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram375_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram377_run (by decide +kernel)

def box12112_8_gram375 : Tree 12 := .split 14 0x72859271752172859183752172839362b16286528132513292712130 3 6 (24712096802127) box12112_8_gram376 box12112_8_gram377
private theorem box12112_8_gram375_checked : box12112_8_gram375.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram371_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram375_run box12112_8_gram375_left_eq box12112_8_gram375_right_eq box12112_8_gram376_checked box12112_8_gram377_checked

def box12112_8_gram371 : Tree 12 := .split 0 0x0 2 3 (62641964166400) box12112_8_gram372 box12112_8_gram375
private theorem box12112_8_gram371_checked : box12112_8_gram371.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram367_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram371_run box12112_8_gram371_left_eq box12112_8_gram371_right_eq box12112_8_gram372_checked box12112_8_gram375_checked

def box12112_8_gram367 : Tree 12 := .split 1 0xb263 2 8 (-135120817922786) box12112_8_gram368 box12112_8_gram371
private theorem box12112_8_gram367_checked : box12112_8_gram367.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram366_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram367_run box12112_8_gram367_left_eq box12112_8_gram367_right_eq box12112_8_gram368_checked box12112_8_gram371_checked

private def box12112_8_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram366_right.bind (run row12112Orientation.signs 5 0x7563b1657683b2636532))).map Grid.toRows)
private def box12112_8_gram378_run0 : Option (Grid 12) := box12112_8_gram378_run0Rows.map Grid.ofRows
private theorem box12112_8_gram378_run0_eq : (box12112_8_gram366_right.bind (run row12112Orientation.signs 5 0x7563b1657683b2636532)) = box12112_8_gram378_run0 := by decide +kernel

private theorem box12112_8_gram378_run : box12112_8_gram366_right.bind (run row12112Orientation.signs 5 0x7563b1657683b2636532) = box12112_8_gram378_run0 :=
  box12112_8_gram378_run0_eq

private def box12112_8_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram378_run0 0 0 2 8 (-135120817922786) false).map Grid.toRows)
private def box12112_8_gram378_left : Option (Grid 12) := box12112_8_gram378_leftRows.map Grid.ofRows
private theorem box12112_8_gram378_left_eq : splitChild? row12112Orientation.signs box12112_8_gram378_run0 0 0 2 8 (-135120817922786) false = box12112_8_gram378_left := by decide +kernel

private def box12112_8_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram378_run0 0 0 2 8 (-135120817922786) true).map Grid.toRows)
private def box12112_8_gram378_right : Option (Grid 12) := box12112_8_gram378_rightRows.map Grid.ofRows
private theorem box12112_8_gram378_right_eq : splitChild? row12112Orientation.signs box12112_8_gram378_run0 0 0 2 8 (-135120817922786) true = box12112_8_gram378_right := by decide +kernel

private def box12112_8_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram378_left.bind (run row12112Orientation.signs 28 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263b37275217285b263b3727521728575217285752172857283))).map Grid.toRows)
private def box12112_8_gram379_run0 : Option (Grid 12) := box12112_8_gram379_run0Rows.map Grid.ofRows
private theorem box12112_8_gram379_run0_eq : (box12112_8_gram378_left.bind (run row12112Orientation.signs 28 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263b37275217285b263b3727521728575217285752172857283)) = box12112_8_gram379_run0 := by decide +kernel

private theorem box12112_8_gram379_run : box12112_8_gram378_left.bind (run row12112Orientation.signs 28 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263b37275217285b263b3727521728575217285752172857283) = box12112_8_gram379_run0 :=
  box12112_8_gram379_run0_eq

private def box12112_8_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram379_run0 0 0 2 3 (62641964166400) false).map Grid.toRows)
private def box12112_8_gram379_left : Option (Grid 12) := box12112_8_gram379_leftRows.map Grid.ofRows
private theorem box12112_8_gram379_left_eq : splitChild? row12112Orientation.signs box12112_8_gram379_run0 0 0 2 3 (62641964166400) false = box12112_8_gram379_left := by decide +kernel

private def box12112_8_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram379_run0 0 0 2 3 (62641964166400) true).map Grid.toRows)
private def box12112_8_gram379_right : Option (Grid 12) := box12112_8_gram379_rightRows.map Grid.ofRows
private theorem box12112_8_gram379_right_eq : splitChild? row12112Orientation.signs box12112_8_gram379_run0 0 0 2 3 (62641964166400) true = box12112_8_gram379_right := by decide +kernel

private def box12112_8_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram379_left.bind (run row12112Orientation.signs 31 0xb1a5a194b583b873b563b372b1729172a1527132a2b172b1b321b1a57285a194b563b263b372b17291727532713272857283b263b3727532653251322130))).map Grid.toRows)
private def box12112_8_gram380_run0 : Option (Grid 12) := box12112_8_gram380_run0Rows.map Grid.ofRows
private theorem box12112_8_gram380_run0_eq : (box12112_8_gram379_left.bind (run row12112Orientation.signs 31 0xb1a5a194b583b873b563b372b1729172a1527132a2b172b1b321b1a57285a194b563b263b372b17291727532713272857283b263b3727532653251322130)) = box12112_8_gram380_run0 := by decide +kernel

private theorem box12112_8_gram380_run : box12112_8_gram379_left.bind (run row12112Orientation.signs 31 0xb1a5a194b583b873b563b372b1729172a1527132a2b172b1b321b1a57285a194b563b263b372b17291727532713272857283b263b3727532653251322130) = box12112_8_gram380_run0 :=
  box12112_8_gram380_run0_eq

def box12112_8_gram380 : Tree 12 := .close 31 0xb1a5a194b583b873b563b372b1729172a1527132a2b172b1b321b1a57285a194b563b263b372b17291727532713272857283b263b3727532653251322130
private theorem box12112_8_gram380_checked : box12112_8_gram380.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram379_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram380_run (by decide +kernel)

private def box12112_8_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram379_right.bind (run row12112Orientation.signs 32 0xb1a5a194b563b372b172a941b321b1a572859183b563b263b372b172a17293629271a25175217285a194728391837183b263b372936281527532653281325132927175212130))).map Grid.toRows)
private def box12112_8_gram381_run0 : Option (Grid 12) := box12112_8_gram381_run0Rows.map Grid.ofRows
private theorem box12112_8_gram381_run0_eq : (box12112_8_gram379_right.bind (run row12112Orientation.signs 32 0xb1a5a194b563b372b172a941b321b1a572859183b563b263b372b172a17293629271a25175217285a194728391837183b263b372936281527532653281325132927175212130)) = box12112_8_gram381_run0 := by decide +kernel

private def box12112_8_gram381_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram381_run0.bind (run row12112Orientation.signs 3 0xb1a5a194b563))).map Grid.toRows)
private def box12112_8_gram381_run32 : Option (Grid 12) := box12112_8_gram381_run32Rows.map Grid.ofRows
private theorem box12112_8_gram381_run32_eq : (box12112_8_gram381_run0.bind (run row12112Orientation.signs 3 0xb1a5a194b563)) = box12112_8_gram381_run32 := by decide +kernel

private theorem box12112_8_gram381_run : box12112_8_gram379_right.bind (run row12112Orientation.signs 35 0xb1a5a194b563b372b172a941b321b1a572859183b563b263b372b172a17293629271a25175217285a194728391837183b263b372936281527532653281325132927175212130) = box12112_8_gram381_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb1a5a194b563b372b172a941b321b1a572859183b563b263b372b172a17293629271a25175217285a194728391837183b263b372936281527532653281325132927175212130 box12112_8_gram381_run0_eq (box12112_8_gram381_run32_eq)

def box12112_8_gram381 : Tree 12 := .close 35 0xb1a5a194b563b372b172a941b321b1a572859183b563b263b372b172a17293629271a25175217285a194728391837183b263b372936281527532653281325132927175212130
private theorem box12112_8_gram381_checked : box12112_8_gram381.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram379_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram381_run (by decide +kernel)

def box12112_8_gram379 : Tree 12 := .split 28 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263b37275217285b263b3727521728575217285752172857283 2 3 (62641964166400) box12112_8_gram380 box12112_8_gram381
private theorem box12112_8_gram379_checked : box12112_8_gram379.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram378_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram379_run box12112_8_gram379_left_eq box12112_8_gram379_right_eq box12112_8_gram380_checked box12112_8_gram381_checked

private def box12112_8_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram378_right.bind (run row12112Orientation.signs 2 0x91727285))).map Grid.toRows)
private def box12112_8_gram382_run0 : Option (Grid 12) := box12112_8_gram382_run0Rows.map Grid.ofRows
private theorem box12112_8_gram382_run0_eq : (box12112_8_gram378_right.bind (run row12112Orientation.signs 2 0x91727285)) = box12112_8_gram382_run0 := by decide +kernel

private theorem box12112_8_gram382_run : box12112_8_gram378_right.bind (run row12112Orientation.signs 2 0x91727285) = box12112_8_gram382_run0 :=
  box12112_8_gram382_run0_eq

private def box12112_8_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram382_run0 0 0 2 3 (62641964166400) false).map Grid.toRows)
private def box12112_8_gram382_left : Option (Grid 12) := box12112_8_gram382_leftRows.map Grid.ofRows
private theorem box12112_8_gram382_left_eq : splitChild? row12112Orientation.signs box12112_8_gram382_run0 0 0 2 3 (62641964166400) false = box12112_8_gram382_left := by decide +kernel

private def box12112_8_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram382_run0 0 0 2 3 (62641964166400) true).map Grid.toRows)
private def box12112_8_gram382_right : Option (Grid 12) := box12112_8_gram382_rightRows.map Grid.ofRows
private theorem box12112_8_gram382_right_eq : splitChild? row12112Orientation.signs box12112_8_gram382_run0 0 0 2 3 (62641964166400) true = box12112_8_gram382_right := by decide +kernel

private def box12112_8_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram382_left.bind (run row12112Orientation.signs 22 0xb273b263b372b321b1a5b563b263b3727283b263b3727285a19472837563b263916265326132513292712130))).map Grid.toRows)
private def box12112_8_gram383_run0 : Option (Grid 12) := box12112_8_gram383_run0Rows.map Grid.ofRows
private theorem box12112_8_gram383_run0_eq : (box12112_8_gram382_left.bind (run row12112Orientation.signs 22 0xb273b263b372b321b1a5b563b263b3727283b263b3727285a19472837563b263916265326132513292712130)) = box12112_8_gram383_run0 := by decide +kernel

private theorem box12112_8_gram383_run : box12112_8_gram382_left.bind (run row12112Orientation.signs 22 0xb273b263b372b321b1a5b563b263b3727283b263b3727285a19472837563b263916265326132513292712130) = box12112_8_gram383_run0 :=
  box12112_8_gram383_run0_eq

def box12112_8_gram383 : Tree 12 := .close 22 0xb273b263b372b321b1a5b563b263b3727283b263b3727285a19472837563b263916265326132513292712130
private theorem box12112_8_gram383_checked : box12112_8_gram383.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram382_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram383_run (by decide +kernel)

private def box12112_8_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram382_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3727285752172838132513292712130))).map Grid.toRows)
private def box12112_8_gram384_run0 : Option (Grid 12) := box12112_8_gram384_run0Rows.map Grid.ofRows
private theorem box12112_8_gram384_run0_eq : (box12112_8_gram382_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3727285752172838132513292712130)) = box12112_8_gram384_run0 := by decide +kernel

private theorem box12112_8_gram384_run : box12112_8_gram382_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3727285752172838132513292712130) = box12112_8_gram384_run0 :=
  box12112_8_gram384_run0_eq

private def box12112_8_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram384_run0 0 0 3 6 (48810529857805) false).map Grid.toRows)
private def box12112_8_gram384_left : Option (Grid 12) := box12112_8_gram384_leftRows.map Grid.ofRows
private theorem box12112_8_gram384_left_eq : splitChild? row12112Orientation.signs box12112_8_gram384_run0 0 0 3 6 (48810529857805) false = box12112_8_gram384_left := by decide +kernel

private def box12112_8_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram384_run0 0 0 3 6 (48810529857805) true).map Grid.toRows)
private def box12112_8_gram384_right : Option (Grid 12) := box12112_8_gram384_rightRows.map Grid.ofRows
private theorem box12112_8_gram384_right_eq : splitChild? row12112Orientation.signs box12112_8_gram384_run0 0 0 3 6 (48810529857805) true = box12112_8_gram384_right := by decide +kernel

private def box12112_8_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram384_left.bind (run row12112Orientation.signs 29 0x51a4a1949183a1b2b1729362a1528152a2b15461a25151bab1a5b563b263b372b172a152a2b1b321b1a5a194b563b263b372b172916265326132))).map Grid.toRows)
private def box12112_8_gram385_run0 : Option (Grid 12) := box12112_8_gram385_run0Rows.map Grid.ofRows
private theorem box12112_8_gram385_run0_eq : (box12112_8_gram384_left.bind (run row12112Orientation.signs 29 0x51a4a1949183a1b2b1729362a1528152a2b15461a25151bab1a5b563b263b372b172a152a2b1b321b1a5a194b563b263b372b172916265326132)) = box12112_8_gram385_run0 := by decide +kernel

private theorem box12112_8_gram385_run : box12112_8_gram384_left.bind (run row12112Orientation.signs 29 0x51a4a1949183a1b2b1729362a1528152a2b15461a25151bab1a5b563b263b372b172a152a2b1b321b1a5a194b563b263b372b172916265326132) = box12112_8_gram385_run0 :=
  box12112_8_gram385_run0_eq

def box12112_8_gram385 : Tree 12 := .close 29 0x51a4a1949183a1b2b1729362a1528152a2b15461a25151bab1a5b563b263b372b172a152a2b1b321b1a5a194b563b263b372b172916265326132
private theorem box12112_8_gram385_checked : box12112_8_gram385.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram384_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram385_run (by decide +kernel)

private def box12112_8_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram384_right.bind (run row12112Orientation.signs 24 0x3198819691a486b39183b873817371b2b3729362a152a2b19271b321b1a5a194b563b263b372b1729162865265326132))).map Grid.toRows)
private def box12112_8_gram386_run0 : Option (Grid 12) := box12112_8_gram386_run0Rows.map Grid.ofRows
private theorem box12112_8_gram386_run0_eq : (box12112_8_gram384_right.bind (run row12112Orientation.signs 24 0x3198819691a486b39183b873817371b2b3729362a152a2b19271b321b1a5a194b563b263b372b1729162865265326132)) = box12112_8_gram386_run0 := by decide +kernel

private theorem box12112_8_gram386_run : box12112_8_gram384_right.bind (run row12112Orientation.signs 24 0x3198819691a486b39183b873817371b2b3729362a152a2b19271b321b1a5a194b563b263b372b1729162865265326132) = box12112_8_gram386_run0 :=
  box12112_8_gram386_run0_eq

def box12112_8_gram386 : Tree 12 := .close 24 0x3198819691a486b39183b873817371b2b3729362a152a2b19271b321b1a5a194b563b263b372b1729162865265326132
private theorem box12112_8_gram386_checked : box12112_8_gram386.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram384_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram386_run (by decide +kernel)

def box12112_8_gram384 : Tree 12 := .split 21 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3727285752172838132513292712130 3 6 (48810529857805) box12112_8_gram385 box12112_8_gram386
private theorem box12112_8_gram384_checked : box12112_8_gram384.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram382_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram384_run box12112_8_gram384_left_eq box12112_8_gram384_right_eq box12112_8_gram385_checked box12112_8_gram386_checked

def box12112_8_gram382 : Tree 12 := .split 2 0x91727285 2 3 (62641964166400) box12112_8_gram383 box12112_8_gram384
private theorem box12112_8_gram382_checked : box12112_8_gram382.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram378_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram382_run box12112_8_gram382_left_eq box12112_8_gram382_right_eq box12112_8_gram383_checked box12112_8_gram384_checked

def box12112_8_gram378 : Tree 12 := .split 5 0x7563b1657683b2636532 2 8 (-135120817922786) box12112_8_gram379 box12112_8_gram382
private theorem box12112_8_gram378_checked : box12112_8_gram378.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram366_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram378_run box12112_8_gram378_left_eq box12112_8_gram378_right_eq box12112_8_gram379_checked box12112_8_gram382_checked

def box12112_8_gram366 : Tree 12 := .split 6 0x513272835162653261322130 3 6 (36761313329966) box12112_8_gram367 box12112_8_gram378
theorem box12112_8_gram366_checked : box12112_8_gram366.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram350_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram366_run box12112_8_gram366_left_eq box12112_8_gram366_right_eq box12112_8_gram367_checked box12112_8_gram378_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
