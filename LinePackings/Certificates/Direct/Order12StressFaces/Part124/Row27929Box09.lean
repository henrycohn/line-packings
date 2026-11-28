module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27929 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27929_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27929Pattern row27929Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box27929_9_start : Option (Grid 12) := box27929_9_startRows.map Grid.ofRows
private theorem box27929_9_start_eq : (some (angleStart row27929Pattern row27929Cuts (207482242207841, 207851678114774))) = box27929_9_start := by decide +kernel

private def box27929_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_9_start.bind (run row27929Orientation.signs 5 0xa784a184756370926481))).map Grid.toRows)
private def box27929_9_gram0_run0 : Option (Grid 12) := box27929_9_gram0_run0Rows.map Grid.ofRows
private theorem box27929_9_gram0_run0_eq : (box27929_9_start.bind (run row27929Orientation.signs 5 0xa784a184756370926481)) = box27929_9_gram0_run0 := by decide +kernel

private theorem box27929_9_gram0_run : box27929_9_start.bind (run row27929Orientation.signs 5 0xa784a184756370926481) = box27929_9_gram0_run0 :=
  box27929_9_gram0_run0_eq

private def box27929_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_9_gram0_run0 0 0 3 7 (118224929257558) false).map Grid.toRows)
private def box27929_9_gram0_left : Option (Grid 12) := box27929_9_gram0_leftRows.map Grid.ofRows
private theorem box27929_9_gram0_left_eq : splitChild? row27929Orientation.signs box27929_9_gram0_run0 0 0 3 7 (118224929257558) false = box27929_9_gram0_left := by decide +kernel

private def box27929_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_9_gram0_run0 0 0 3 7 (118224929257558) true).map Grid.toRows)
private def box27929_9_gram0_right : Option (Grid 12) := box27929_9_gram0_rightRows.map Grid.ofRows
private theorem box27929_9_gram0_right_eq : splitChild? row27929Orientation.signs box27929_9_gram0_run0 0 0 3 7 (118224929257558) true = box27929_9_gram0_right := by decide +kernel

private theorem box27929_9_gram1_run : box27929_9_gram0_left.bind (run row27929Orientation.signs 0 0x0) = box27929_9_gram0_left :=
  run_from_zero row27929Orientation.signs 0 box27929_9_gram0_left

private def box27929_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_9_gram0_left 0 0 0 7 (87123825202385) false).map Grid.toRows)
private def box27929_9_gram1_left : Option (Grid 12) := box27929_9_gram1_leftRows.map Grid.ofRows
private theorem box27929_9_gram1_left_eq : splitChild? row27929Orientation.signs box27929_9_gram0_left 0 0 0 7 (87123825202385) false = box27929_9_gram1_left := by decide +kernel

private def box27929_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_9_gram0_left 0 0 0 7 (87123825202385) true).map Grid.toRows)
private def box27929_9_gram1_right : Option (Grid 12) := box27929_9_gram1_rightRows.map Grid.ofRows
private theorem box27929_9_gram1_right_eq : splitChild? row27929Orientation.signs box27929_9_gram0_left 0 0 0 7 (87123825202385) true = box27929_9_gram1_right := by decide +kernel

private def box27929_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_9_gram1_left.bind (run row27929Orientation.signs 6 0x64a994a664a994a664a99470))).map Grid.toRows)
private def box27929_9_gram2_run0 : Option (Grid 12) := box27929_9_gram2_run0Rows.map Grid.ofRows
private theorem box27929_9_gram2_run0_eq : (box27929_9_gram1_left.bind (run row27929Orientation.signs 6 0x64a994a664a994a664a99470)) = box27929_9_gram2_run0 := by decide +kernel

private theorem box27929_9_gram2_run : box27929_9_gram1_left.bind (run row27929Orientation.signs 6 0x64a994a664a994a664a99470) = box27929_9_gram2_run0 :=
  box27929_9_gram2_run0_eq

private def box27929_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_9_gram2_run0 0 0 3 7 (73411554828950) false).map Grid.toRows)
private def box27929_9_gram2_left : Option (Grid 12) := box27929_9_gram2_leftRows.map Grid.ofRows
private theorem box27929_9_gram2_left_eq : splitChild? row27929Orientation.signs box27929_9_gram2_run0 0 0 3 7 (73411554828950) false = box27929_9_gram2_left := by decide +kernel

private def box27929_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_9_gram2_run0 0 0 3 7 (73411554828950) true).map Grid.toRows)
private def box27929_9_gram2_right : Option (Grid 12) := box27929_9_gram2_rightRows.map Grid.ofRows
private theorem box27929_9_gram2_right_eq : splitChild? row27929Orientation.signs box27929_9_gram2_run0 0 0 3 7 (73411554828950) true = box27929_9_gram2_right := by decide +kernel

private def box27929_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_9_gram2_left.bind (run row27929Orientation.signs 11 0x54a8a596951094a69573507364a885b775b386739073))).map Grid.toRows)
private def box27929_9_gram3_run0 : Option (Grid 12) := box27929_9_gram3_run0Rows.map Grid.ofRows
private theorem box27929_9_gram3_run0_eq : (box27929_9_gram2_left.bind (run row27929Orientation.signs 11 0x54a8a596951094a69573507364a885b775b386739073)) = box27929_9_gram3_run0 := by decide +kernel

private theorem box27929_9_gram3_run : box27929_9_gram2_left.bind (run row27929Orientation.signs 11 0x54a8a596951094a69573507364a885b775b386739073) = box27929_9_gram3_run0 :=
  box27929_9_gram3_run0_eq

private def box27929_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_9_gram3_run0 0 0 0 7 (58652829937921) false).map Grid.toRows)
private def box27929_9_gram3_left : Option (Grid 12) := box27929_9_gram3_leftRows.map Grid.ofRows
private theorem box27929_9_gram3_left_eq : splitChild? row27929Orientation.signs box27929_9_gram3_run0 0 0 0 7 (58652829937921) false = box27929_9_gram3_left := by decide +kernel

private def box27929_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_9_gram3_run0 0 0 0 7 (58652829937921) true).map Grid.toRows)
private def box27929_9_gram3_right : Option (Grid 12) := box27929_9_gram3_rightRows.map Grid.ofRows
private theorem box27929_9_gram3_right_eq : splitChild? row27929Orientation.signs box27929_9_gram3_run0 0 0 0 7 (58652829937921) true = box27929_9_gram3_right := by decide +kernel

private def box27929_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_9_gram3_left.bind (run row27929Orientation.signs 16 0xa674a764a7547654645343517541547064a954a885b754717541947043707130))).map Grid.toRows)
private def box27929_9_gram4_run0 : Option (Grid 12) := box27929_9_gram4_run0Rows.map Grid.ofRows
private theorem box27929_9_gram4_run0_eq : (box27929_9_gram3_left.bind (run row27929Orientation.signs 16 0xa674a764a7547654645343517541547064a954a885b754717541947043707130)) = box27929_9_gram4_run0 := by decide +kernel

private theorem box27929_9_gram4_run : box27929_9_gram3_left.bind (run row27929Orientation.signs 16 0xa674a764a7547654645343517541547064a954a885b754717541947043707130) = box27929_9_gram4_run0 :=
  box27929_9_gram4_run0_eq

def box27929_9_gram4 : Tree 12 := .close 16 0xa674a764a7547654645343517541547064a954a885b754717541947043707130
private theorem box27929_9_gram4_checked : box27929_9_gram4.checkToFrom row27929Orientation.signs (fun _ => false) box27929_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box27929_9_gram4_run (by decide +kernel)

private theorem box27929_9_gram5_run : box27929_9_gram3_right.bind (run row27929Orientation.signs 0 0x0) = box27929_9_gram3_right :=
  run_from_zero row27929Orientation.signs 0 box27929_9_gram3_right

private def box27929_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_9_gram3_right 0 0 3 7 (51004867614646) false).map Grid.toRows)
private def box27929_9_gram5_left : Option (Grid 12) := box27929_9_gram5_leftRows.map Grid.ofRows
private theorem box27929_9_gram5_left_eq : splitChild? row27929Orientation.signs box27929_9_gram3_right 0 0 3 7 (51004867614646) false = box27929_9_gram5_left := by decide +kernel

private def box27929_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_9_gram3_right 0 0 3 7 (51004867614646) true).map Grid.toRows)
private def box27929_9_gram5_right : Option (Grid 12) := box27929_9_gram5_rightRows.map Grid.ofRows
private theorem box27929_9_gram5_right_eq : splitChild? row27929Orientation.signs box27929_9_gram3_right 0 0 3 7 (51004867614646) true = box27929_9_gram5_right := by decide +kernel

private def box27929_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_9_gram5_left.bind (run row27929Orientation.signs 14 0xa87585a4a754a7935471754154a885b7a596a37575b3957375417130))).map Grid.toRows)
private def box27929_9_gram6_run0 : Option (Grid 12) := box27929_9_gram6_run0Rows.map Grid.ofRows
private theorem box27929_9_gram6_run0_eq : (box27929_9_gram5_left.bind (run row27929Orientation.signs 14 0xa87585a4a754a7935471754154a885b7a596a37575b3957375417130)) = box27929_9_gram6_run0 := by decide +kernel

private theorem box27929_9_gram6_run : box27929_9_gram5_left.bind (run row27929Orientation.signs 14 0xa87585a4a754a7935471754154a885b7a596a37575b3957375417130) = box27929_9_gram6_run0 :=
  box27929_9_gram6_run0_eq

def box27929_9_gram6 : Tree 12 := .close 14 0xa87585a4a754a7935471754154a885b7a596a37575b3957375417130
private theorem box27929_9_gram6_checked : box27929_9_gram6.checkToFrom row27929Orientation.signs (fun _ => false) box27929_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box27929_9_gram6_run (by decide +kernel)

private def box27929_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_9_gram5_right.bind (run row27929Orientation.signs 19 0xa87585a4a75485735471754154a885b7a59675b37541951054a8b387a5969573907385717130))).map Grid.toRows)
private def box27929_9_gram7_run0 : Option (Grid 12) := box27929_9_gram7_run0Rows.map Grid.ofRows
private theorem box27929_9_gram7_run0_eq : (box27929_9_gram5_right.bind (run row27929Orientation.signs 19 0xa87585a4a75485735471754154a885b7a59675b37541951054a8b387a5969573907385717130)) = box27929_9_gram7_run0 := by decide +kernel

private theorem box27929_9_gram7_run : box27929_9_gram5_right.bind (run row27929Orientation.signs 19 0xa87585a4a75485735471754154a885b7a59675b37541951054a8b387a5969573907385717130) = box27929_9_gram7_run0 :=
  box27929_9_gram7_run0_eq

def box27929_9_gram7 : Tree 12 := .close 19 0xa87585a4a75485735471754154a885b7a59675b37541951054a8b387a5969573907385717130
private theorem box27929_9_gram7_checked : box27929_9_gram7.checkToFrom row27929Orientation.signs (fun _ => false) box27929_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box27929_9_gram7_run (by decide +kernel)

def box27929_9_gram5 : Tree 12 := .split 0 0x0 3 7 (51004867614646) box27929_9_gram6 box27929_9_gram7
private theorem box27929_9_gram5_checked : box27929_9_gram5.checkToFrom row27929Orientation.signs (fun _ => false) box27929_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box27929_9_gram5_run box27929_9_gram5_left_eq box27929_9_gram5_right_eq box27929_9_gram6_checked box27929_9_gram7_checked

def box27929_9_gram3 : Tree 12 := .split 11 0x54a8a596951094a69573507364a885b775b386739073 0 7 (58652829937921) box27929_9_gram4 box27929_9_gram5
private theorem box27929_9_gram3_checked : box27929_9_gram3.checkToFrom row27929Orientation.signs (fun _ => false) box27929_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box27929_9_gram3_run box27929_9_gram3_left_eq box27929_9_gram3_right_eq box27929_9_gram4_checked box27929_9_gram5_checked

private def box27929_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_9_gram2_right.bind (run row27929Orientation.signs 32 0x75b352b390738073507370325321918032702130321075b352b3807370325321327021303210703232702130321052b37032213032103270213032107032327021303210703221303210213032102130b387716376533270))).map Grid.toRows)
private def box27929_9_gram8_run0 : Option (Grid 12) := box27929_9_gram8_run0Rows.map Grid.ofRows
private theorem box27929_9_gram8_run0_eq : (box27929_9_gram2_right.bind (run row27929Orientation.signs 32 0x75b352b390738073507370325321918032702130321075b352b3807370325321327021303210703232702130321052b37032213032103270213032107032327021303210703221303210213032102130b387716376533270)) = box27929_9_gram8_run0 := by decide +kernel

private def box27929_9_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_9_gram8_run0.bind (run row27929Orientation.signs 12 0x75b352b390738073507370325321918032702130321075b3))).map Grid.toRows)
private def box27929_9_gram8_run32 : Option (Grid 12) := box27929_9_gram8_run32Rows.map Grid.ofRows
private theorem box27929_9_gram8_run32_eq : (box27929_9_gram8_run0.bind (run row27929Orientation.signs 12 0x75b352b390738073507370325321918032702130321075b3)) = box27929_9_gram8_run32 := by decide +kernel

private theorem box27929_9_gram8_run : box27929_9_gram2_right.bind (run row27929Orientation.signs 44 0x75b352b390738073507370325321918032702130321075b352b3807370325321327021303210703232702130321052b37032213032103270213032107032327021303210703221303210213032102130b387716376533270) = box27929_9_gram8_run32 :=
  run_from_eq row27929Orientation.signs 32 12 0x75b352b390738073507370325321918032702130321075b352b3807370325321327021303210703232702130321052b37032213032103270213032107032327021303210703221303210213032102130b387716376533270 box27929_9_gram8_run0_eq (box27929_9_gram8_run32_eq)

private def box27929_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_9_gram8_run32 0 0 3 7 (95818242043254) false).map Grid.toRows)
private def box27929_9_gram8_left : Option (Grid 12) := box27929_9_gram8_leftRows.map Grid.ofRows
private theorem box27929_9_gram8_left_eq : splitChild? row27929Orientation.signs box27929_9_gram8_run32 0 0 3 7 (95818242043254) false = box27929_9_gram8_left := by decide +kernel

private def box27929_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_9_gram8_run32 0 0 3 7 (95818242043254) true).map Grid.toRows)
private def box27929_9_gram8_right : Option (Grid 12) := box27929_9_gram8_rightRows.map Grid.ofRows
private theorem box27929_9_gram8_right_eq : splitChild? row27929Orientation.signs box27929_9_gram8_run32 0 0 3 7 (95818242043254) true = box27929_9_gram8_right := by decide +kernel

private def box27929_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_9_gram8_left.bind (run row27929Orientation.signs 32 0x90a4a054907350737053a06260525471405152315031532175a0a790a57094705370a74071302130321060a954a885b7a596a075a08475b352b395738573b2739073807350737153a0627032a281547140515321713021309510321054a885b732976097b387a796a59675b352b3978395738573b27382739073507371537632703254715321918032707130213095103210))).map Grid.toRows)
private def box27929_9_gram9_run0 : Option (Grid 12) := box27929_9_gram9_run0Rows.map Grid.ofRows
private theorem box27929_9_gram9_run0_eq : (box27929_9_gram8_left.bind (run row27929Orientation.signs 32 0x90a4a054907350737053a06260525471405152315031532175a0a790a57094705370a74071302130321060a954a885b7a596a075a08475b352b395738573b2739073807350737153a0627032a281547140515321713021309510321054a885b732976097b387a796a59675b352b3978395738573b27382739073507371537632703254715321918032707130213095103210)) = box27929_9_gram9_run0 := by decide +kernel

private def box27929_9_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_9_gram9_run0.bind (run row27929Orientation.signs 32 0x90a4a054907350737053a06260525471405152315031532175a0a790a57094705370a74071302130321060a954a885b7a596a075a08475b352b395738573b2739073807350737153a0627032a28154714051))).map Grid.toRows)
private def box27929_9_gram9_run32 : Option (Grid 12) := box27929_9_gram9_run32Rows.map Grid.ofRows
private theorem box27929_9_gram9_run32_eq : (box27929_9_gram9_run0.bind (run row27929Orientation.signs 32 0x90a4a054907350737053a06260525471405152315031532175a0a790a57094705370a74071302130321060a954a885b7a596a075a08475b352b395738573b2739073807350737153a0627032a28154714051)) = box27929_9_gram9_run32 := by decide +kernel

private def box27929_9_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_9_gram9_run32.bind (run row27929Orientation.signs 9 0x90a4a054907350737053a062605254714051))).map Grid.toRows)
private def box27929_9_gram9_run64 : Option (Grid 12) := box27929_9_gram9_run64Rows.map Grid.ofRows
private theorem box27929_9_gram9_run64_eq : (box27929_9_gram9_run32.bind (run row27929Orientation.signs 9 0x90a4a054907350737053a062605254714051)) = box27929_9_gram9_run64 := by decide +kernel

private theorem box27929_9_gram9_run : box27929_9_gram8_left.bind (run row27929Orientation.signs 73 0x90a4a054907350737053a06260525471405152315031532175a0a790a57094705370a74071302130321060a954a885b7a596a075a08475b352b395738573b2739073807350737153a0627032a281547140515321713021309510321054a885b732976097b387a796a59675b352b3978395738573b27382739073507371537632703254715321918032707130213095103210) = box27929_9_gram9_run64 :=
  run_from_eq row27929Orientation.signs 32 41 0x90a4a054907350737053a06260525471405152315031532175a0a790a57094705370a74071302130321060a954a885b7a596a075a08475b352b395738573b2739073807350737153a0627032a281547140515321713021309510321054a885b732976097b387a796a59675b352b3978395738573b27382739073507371537632703254715321918032707130213095103210 box27929_9_gram9_run0_eq (run_from_eq row27929Orientation.signs 32 9 0x90a4a054907350737053a06260525471405152315031532175a0a790a57094705370a74071302130321060a954a885b7a596a075a08475b352b395738573b2739073807350737153a0627032a28154714051 box27929_9_gram9_run32_eq (box27929_9_gram9_run64_eq))

def box27929_9_gram9 : Tree 12 := .close 73 0x90a4a054907350737053a06260525471405152315031532175a0a790a57094705370a74071302130321060a954a885b7a596a075a08475b352b395738573b2739073807350737153a0627032a281547140515321713021309510321054a885b732976097b387a796a59675b352b3978395738573b27382739073507371537632703254715321918032707130213095103210
private theorem box27929_9_gram9_checked : box27929_9_gram9.checkToFrom row27929Orientation.signs (fun _ => false) box27929_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box27929_9_gram9_run (by decide +kernel)

private def box27929_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_9_gram8_right.bind (run row27929Orientation.signs 12 0x53b2523121303297b387b28752b382939783b27382733270))).map Grid.toRows)
private def box27929_9_gram10_run0 : Option (Grid 12) := box27929_9_gram10_run0Rows.map Grid.ofRows
private theorem box27929_9_gram10_run0_eq : (box27929_9_gram8_right.bind (run row27929Orientation.signs 12 0x53b2523121303297b387b28752b382939783b27382733270)) = box27929_9_gram10_run0 := by decide +kernel

private theorem box27929_9_gram10_run : box27929_9_gram8_right.bind (run row27929Orientation.signs 12 0x53b2523121303297b387b28752b382939783b27382733270) = box27929_9_gram10_run0 :=
  box27929_9_gram10_run0_eq

def box27929_9_gram10 : Tree 12 := .close 12 0x53b2523121303297b387b28752b382939783b27382733270
private theorem box27929_9_gram10_checked : box27929_9_gram10.checkToFrom row27929Orientation.signs (fun _ => false) box27929_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box27929_9_gram10_run (by decide +kernel)

def box27929_9_gram8 : Tree 12 := .split 44 0x75b352b390738073507370325321918032702130321075b352b3807370325321327021303210703232702130321052b37032213032103270213032107032327021303210703221303210213032102130b387716376533270 3 7 (95818242043254) box27929_9_gram9 box27929_9_gram10
private theorem box27929_9_gram8_checked : box27929_9_gram8.checkToFrom row27929Orientation.signs (fun _ => false) box27929_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box27929_9_gram8_run box27929_9_gram8_left_eq box27929_9_gram8_right_eq box27929_9_gram9_checked box27929_9_gram10_checked

def box27929_9_gram2 : Tree 12 := .split 6 0x64a994a664a994a664a99470 3 7 (73411554828950) box27929_9_gram3 box27929_9_gram8
private theorem box27929_9_gram2_checked : box27929_9_gram2.checkToFrom row27929Orientation.signs (fun _ => false) box27929_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box27929_9_gram2_run box27929_9_gram2_left_eq box27929_9_gram2_right_eq box27929_9_gram3_checked box27929_9_gram8_checked

private theorem box27929_9_gram11_run : box27929_9_gram1_right.bind (run row27929Orientation.signs 0 0x0) = box27929_9_gram1_right :=
  run_from_zero row27929Orientation.signs 0 box27929_9_gram1_right

private def box27929_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_9_gram1_right 0 0 3 7 (73411554828950) false).map Grid.toRows)
private def box27929_9_gram11_left : Option (Grid 12) := box27929_9_gram11_leftRows.map Grid.ofRows
private theorem box27929_9_gram11_left_eq : splitChild? row27929Orientation.signs box27929_9_gram1_right 0 0 3 7 (73411554828950) false = box27929_9_gram11_left := by decide +kernel

private def box27929_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_9_gram1_right 0 0 3 7 (73411554828950) true).map Grid.toRows)
private def box27929_9_gram11_right : Option (Grid 12) := box27929_9_gram11_rightRows.map Grid.ofRows
private theorem box27929_9_gram11_right_eq : splitChild? row27929Orientation.signs box27929_9_gram1_right 0 0 3 7 (73411554828950) true = box27929_9_gram11_right := by decide +kernel

private def box27929_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_9_gram11_left.bind (run row27929Orientation.signs 6 0x219091759573213075b33270))).map Grid.toRows)
private def box27929_9_gram12_run0 : Option (Grid 12) := box27929_9_gram12_run0Rows.map Grid.ofRows
private theorem box27929_9_gram12_run0_eq : (box27929_9_gram11_left.bind (run row27929Orientation.signs 6 0x219091759573213075b33270)) = box27929_9_gram12_run0 := by decide +kernel

private theorem box27929_9_gram12_run : box27929_9_gram11_left.bind (run row27929Orientation.signs 6 0x219091759573213075b33270) = box27929_9_gram12_run0 :=
  box27929_9_gram12_run0_eq

private def box27929_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_9_gram12_run0 0 0 0 7 (115594820466849) false).map Grid.toRows)
private def box27929_9_gram12_left : Option (Grid 12) := box27929_9_gram12_leftRows.map Grid.ofRows
private theorem box27929_9_gram12_left_eq : splitChild? row27929Orientation.signs box27929_9_gram12_run0 0 0 0 7 (115594820466849) false = box27929_9_gram12_left := by decide +kernel

private def box27929_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_9_gram12_run0 0 0 0 7 (115594820466849) true).map Grid.toRows)
private def box27929_9_gram12_right : Option (Grid 12) := box27929_9_gram12_rightRows.map Grid.ofRows
private theorem box27929_9_gram12_right_eq : splitChild? row27929Orientation.signs box27929_9_gram12_run0 0 0 0 7 (115594820466849) true = box27929_9_gram12_right := by decide +kernel

private def box27929_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_9_gram12_left.bind (run row27929Orientation.signs 1 0x7681))).map Grid.toRows)
private def box27929_9_gram13_run0 : Option (Grid 12) := box27929_9_gram13_run0Rows.map Grid.ofRows
private theorem box27929_9_gram13_run0_eq : (box27929_9_gram12_left.bind (run row27929Orientation.signs 1 0x7681)) = box27929_9_gram13_run0 := by decide +kernel

private theorem box27929_9_gram13_run : box27929_9_gram12_left.bind (run row27929Orientation.signs 1 0x7681) = box27929_9_gram13_run0 :=
  box27929_9_gram13_run0_eq

private def box27929_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_9_gram13_run0 0 0 3 7 (51004867614646) false).map Grid.toRows)
private def box27929_9_gram13_left : Option (Grid 12) := box27929_9_gram13_leftRows.map Grid.ofRows
private theorem box27929_9_gram13_left_eq : splitChild? row27929Orientation.signs box27929_9_gram13_run0 0 0 3 7 (51004867614646) false = box27929_9_gram13_left := by decide +kernel

private def box27929_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_9_gram13_run0 0 0 3 7 (51004867614646) true).map Grid.toRows)
private def box27929_9_gram13_right : Option (Grid 12) := box27929_9_gram13_rightRows.map Grid.ofRows
private theorem box27929_9_gram13_right_eq : splitChild? row27929Orientation.signs box27929_9_gram13_run0 0 0 3 7 (51004867614646) true = box27929_9_gram13_right := by decide +kernel

private def box27929_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_9_gram13_left.bind (run row27929Orientation.signs 16 0x64a854a8a796a596a3868673957385737653219075b3b2739073763291323270))).map Grid.toRows)
private def box27929_9_gram14_run0 : Option (Grid 12) := box27929_9_gram14_run0Rows.map Grid.ofRows
private theorem box27929_9_gram14_run0_eq : (box27929_9_gram13_left.bind (run row27929Orientation.signs 16 0x64a854a8a796a596a3868673957385737653219075b3b2739073763291323270)) = box27929_9_gram14_run0 := by decide +kernel

private theorem box27929_9_gram14_run : box27929_9_gram13_left.bind (run row27929Orientation.signs 16 0x64a854a8a796a596a3868673957385737653219075b3b2739073763291323270) = box27929_9_gram14_run0 :=
  box27929_9_gram14_run0_eq

private def box27929_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_9_gram14_run0 0 0 0 7 (101359322834617) false).map Grid.toRows)
private def box27929_9_gram14_left : Option (Grid 12) := box27929_9_gram14_leftRows.map Grid.ofRows
private theorem box27929_9_gram14_left_eq : splitChild? row27929Orientation.signs box27929_9_gram14_run0 0 0 0 7 (101359322834617) false = box27929_9_gram14_left := by decide +kernel

private def box27929_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_9_gram14_run0 0 0 0 7 (101359322834617) true).map Grid.toRows)
private def box27929_9_gram14_right : Option (Grid 12) := box27929_9_gram14_rightRows.map Grid.ofRows
private theorem box27929_9_gram14_right_eq : splitChild? row27929Orientation.signs box27929_9_gram14_run0 0 0 0 7 (101359322834617) true = box27929_9_gram14_right := by decide +kernel

private def box27929_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_9_gram14_left.bind (run row27929Orientation.signs 13 0xa19797a6a785a18585a4a174a754a79391325471754132707130))).map Grid.toRows)
private def box27929_9_gram15_run0 : Option (Grid 12) := box27929_9_gram15_run0Rows.map Grid.ofRows
private theorem box27929_9_gram15_run0_eq : (box27929_9_gram14_left.bind (run row27929Orientation.signs 13 0xa19797a6a785a18585a4a174a754a79391325471754132707130)) = box27929_9_gram15_run0 := by decide +kernel

private theorem box27929_9_gram15_run : box27929_9_gram14_left.bind (run row27929Orientation.signs 13 0xa19797a6a785a18585a4a174a754a79391325471754132707130) = box27929_9_gram15_run0 :=
  box27929_9_gram15_run0_eq

def box27929_9_gram15 : Tree 12 := .close 13 0xa19797a6a785a18585a4a174a754a79391325471754132707130
private theorem box27929_9_gram15_checked : box27929_9_gram15.checkToFrom row27929Orientation.signs (fun _ => false) box27929_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box27929_9_gram15_run (by decide +kernel)

private def box27929_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_9_gram14_right.bind (run row27929Orientation.signs 19 0xa174a1545471754154a885b7a796a596a196957661b56174b67375637632b132913232707130))).map Grid.toRows)
private def box27929_9_gram16_run0 : Option (Grid 12) := box27929_9_gram16_run0Rows.map Grid.ofRows
private theorem box27929_9_gram16_run0_eq : (box27929_9_gram14_right.bind (run row27929Orientation.signs 19 0xa174a1545471754154a885b7a796a596a196957661b56174b67375637632b132913232707130)) = box27929_9_gram16_run0 := by decide +kernel

private theorem box27929_9_gram16_run : box27929_9_gram14_right.bind (run row27929Orientation.signs 19 0xa174a1545471754154a885b7a796a596a196957661b56174b67375637632b132913232707130) = box27929_9_gram16_run0 :=
  box27929_9_gram16_run0_eq

def box27929_9_gram16 : Tree 12 := .close 19 0xa174a1545471754154a885b7a796a596a196957661b56174b67375637632b132913232707130
private theorem box27929_9_gram16_checked : box27929_9_gram16.checkToFrom row27929Orientation.signs (fun _ => false) box27929_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box27929_9_gram16_run (by decide +kernel)

def box27929_9_gram14 : Tree 12 := .split 16 0x64a854a8a796a596a3868673957385737653219075b3b2739073763291323270 0 7 (101359322834617) box27929_9_gram15 box27929_9_gram16
private theorem box27929_9_gram14_checked : box27929_9_gram14.checkToFrom row27929Orientation.signs (fun _ => false) box27929_9_gram13_left = true :=
  Tree.checkToFrom_split_eq box27929_9_gram14_run box27929_9_gram14_left_eq box27929_9_gram14_right_eq box27929_9_gram15_checked box27929_9_gram16_checked

private def box27929_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_9_gram13_right.bind (run row27929Orientation.signs 32 0x75a1a751a741a596957671a5a17575a4a17476325471a7513270713054a8a596a174957385737092a162a796a2969576617576b375b3b67392739073b6537632a28121303297b38797838273617332707130))).map Grid.toRows)
private def box27929_9_gram17_run0 : Option (Grid 12) := box27929_9_gram17_run0Rows.map Grid.ofRows
private theorem box27929_9_gram17_run0_eq : (box27929_9_gram13_right.bind (run row27929Orientation.signs 32 0x75a1a751a741a596957671a5a17575a4a17476325471a7513270713054a8a596a174957385737092a162a796a2969576617576b375b3b67392739073b6537632a28121303297b38797838273617332707130)) = box27929_9_gram17_run0 := by decide +kernel

private def box27929_9_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_9_gram17_run0.bind (run row27929Orientation.signs 9 0x75a1a751a741a596957671a5a17575a4a174))).map Grid.toRows)
private def box27929_9_gram17_run32 : Option (Grid 12) := box27929_9_gram17_run32Rows.map Grid.ofRows
private theorem box27929_9_gram17_run32_eq : (box27929_9_gram17_run0.bind (run row27929Orientation.signs 9 0x75a1a751a741a596957671a5a17575a4a174)) = box27929_9_gram17_run32 := by decide +kernel

private theorem box27929_9_gram17_run : box27929_9_gram13_right.bind (run row27929Orientation.signs 41 0x75a1a751a741a596957671a5a17575a4a17476325471a7513270713054a8a596a174957385737092a162a796a2969576617576b375b3b67392739073b6537632a28121303297b38797838273617332707130) = box27929_9_gram17_run32 :=
  run_from_eq row27929Orientation.signs 32 9 0x75a1a751a741a596957671a5a17575a4a17476325471a7513270713054a8a596a174957385737092a162a796a2969576617576b375b3b67392739073b6537632a28121303297b38797838273617332707130 box27929_9_gram17_run0_eq (box27929_9_gram17_run32_eq)

def box27929_9_gram17 : Tree 12 := .close 41 0x75a1a751a741a596957671a5a17575a4a17476325471a7513270713054a8a596a174957385737092a162a796a2969576617576b375b3b67392739073b6537632a28121303297b38797838273617332707130
private theorem box27929_9_gram17_checked : box27929_9_gram17.checkToFrom row27929Orientation.signs (fun _ => false) box27929_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box27929_9_gram17_run (by decide +kernel)

def box27929_9_gram13 : Tree 12 := .split 1 0x7681 3 7 (51004867614646) box27929_9_gram14 box27929_9_gram17
private theorem box27929_9_gram13_checked : box27929_9_gram13.checkToFrom row27929Orientation.signs (fun _ => false) box27929_9_gram12_left = true :=
  Tree.checkToFrom_split_eq box27929_9_gram13_run box27929_9_gram13_left_eq box27929_9_gram13_right_eq box27929_9_gram14_checked box27929_9_gram17_checked

private def box27929_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_9_gram12_right.bind (run row27929Orientation.signs 5 0x21909130907291323270))).map Grid.toRows)
private def box27929_9_gram18_run0 : Option (Grid 12) := box27929_9_gram18_run0Rows.map Grid.ofRows
private theorem box27929_9_gram18_run0_eq : (box27929_9_gram12_right.bind (run row27929Orientation.signs 5 0x21909130907291323270)) = box27929_9_gram18_run0 := by decide +kernel

private theorem box27929_9_gram18_run : box27929_9_gram12_right.bind (run row27929Orientation.signs 5 0x21909130907291323270) = box27929_9_gram18_run0 :=
  box27929_9_gram18_run0_eq

private def box27929_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_9_gram18_run0 0 0 3 7 (51004867614646) false).map Grid.toRows)
private def box27929_9_gram18_left : Option (Grid 12) := box27929_9_gram18_leftRows.map Grid.ofRows
private theorem box27929_9_gram18_left_eq : splitChild? row27929Orientation.signs box27929_9_gram18_run0 0 0 3 7 (51004867614646) false = box27929_9_gram18_left := by decide +kernel

private def box27929_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_9_gram18_run0 0 0 3 7 (51004867614646) true).map Grid.toRows)
private def box27929_9_gram18_right : Option (Grid 12) := box27929_9_gram18_rightRows.map Grid.ofRows
private theorem box27929_9_gram18_right_eq : splitChild? row27929Orientation.signs box27929_9_gram18_run0 0 0 3 7 (51004867614646) true = box27929_9_gram18_right := by decide +kernel

private def box27929_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_9_gram18_left.bind (run row27929Orientation.signs 17 0x64a8a7857653869185b7a596957661b575b3b67386739573b27375637632b1323270))).map Grid.toRows)
private def box27929_9_gram19_run0 : Option (Grid 12) := box27929_9_gram19_run0Rows.map Grid.ofRows
private theorem box27929_9_gram19_run0_eq : (box27929_9_gram18_left.bind (run row27929Orientation.signs 17 0x64a8a7857653869185b7a596957661b575b3b67386739573b27375637632b1323270)) = box27929_9_gram19_run0 := by decide +kernel

private theorem box27929_9_gram19_run : box27929_9_gram18_left.bind (run row27929Orientation.signs 17 0x64a8a7857653869185b7a596957661b575b3b67386739573b27375637632b1323270) = box27929_9_gram19_run0 :=
  box27929_9_gram19_run0_eq

private def box27929_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_9_gram19_run0 0 0 0 7 (129829966235594) false).map Grid.toRows)
private def box27929_9_gram19_left : Option (Grid 12) := box27929_9_gram19_leftRows.map Grid.ofRows
private theorem box27929_9_gram19_left_eq : splitChild? row27929Orientation.signs box27929_9_gram19_run0 0 0 0 7 (129829966235594) false = box27929_9_gram19_left := by decide +kernel

private def box27929_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_9_gram19_run0 0 0 0 7 (129829966235594) true).map Grid.toRows)
private def box27929_9_gram19_right : Option (Grid 12) := box27929_9_gram19_rightRows.map Grid.ofRows
private theorem box27929_9_gram19_right_eq : splitChild? row27929Orientation.signs box27929_9_gram19_run0 0 0 0 7 (129829966235594) true = box27929_9_gram19_right := by decide +kernel

private def box27929_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_9_gram19_left.bind (run row27929Orientation.signs 32 0x41a5a17571a4a174a754a15475b3756354a1534154a8b39885b7a796a596a19695765376437661b56375b965a174b6739573756397327632b13291325471927032707130))).map Grid.toRows)
private def box27929_9_gram20_run0 : Option (Grid 12) := box27929_9_gram20_run0Rows.map Grid.ofRows
private theorem box27929_9_gram20_run0_eq : (box27929_9_gram19_left.bind (run row27929Orientation.signs 32 0x41a5a17571a4a174a754a15475b3756354a1534154a8b39885b7a796a596a19695765376437661b56375b965a174b6739573756397327632b13291325471927032707130)) = box27929_9_gram20_run0 := by decide +kernel

private def box27929_9_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_9_gram20_run0.bind (run row27929Orientation.signs 2 0x41a5a175))).map Grid.toRows)
private def box27929_9_gram20_run32 : Option (Grid 12) := box27929_9_gram20_run32Rows.map Grid.ofRows
private theorem box27929_9_gram20_run32_eq : (box27929_9_gram20_run0.bind (run row27929Orientation.signs 2 0x41a5a175)) = box27929_9_gram20_run32 := by decide +kernel

private theorem box27929_9_gram20_run : box27929_9_gram19_left.bind (run row27929Orientation.signs 34 0x41a5a17571a4a174a754a15475b3756354a1534154a8b39885b7a796a596a19695765376437661b56375b965a174b6739573756397327632b13291325471927032707130) = box27929_9_gram20_run32 :=
  run_from_eq row27929Orientation.signs 32 2 0x41a5a17571a4a174a754a15475b3756354a1534154a8b39885b7a796a596a19695765376437661b56375b965a174b6739573756397327632b13291325471927032707130 box27929_9_gram20_run0_eq (box27929_9_gram20_run32_eq)

def box27929_9_gram20 : Tree 12 := .close 34 0x41a5a17571a4a174a754a15475b3756354a1534154a8b39885b7a796a596a19695765376437661b56375b965a174b6739573756397327632b13291325471927032707130
private theorem box27929_9_gram20_checked : box27929_9_gram20.checkToFrom row27929Orientation.signs (fun _ => false) box27929_9_gram19_left = true :=
  Tree.checkToFrom_close_eq box27929_9_gram20_run (by decide +kernel)

private def box27929_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_9_gram19_right.bind (run row27929Orientation.signs 23 0x7532759152919571926132617190219092709130972063979576917661b5b673526390727632b132327071309720))).map Grid.toRows)
private def box27929_9_gram21_run0 : Option (Grid 12) := box27929_9_gram21_run0Rows.map Grid.ofRows
private theorem box27929_9_gram21_run0_eq : (box27929_9_gram19_right.bind (run row27929Orientation.signs 23 0x7532759152919571926132617190219092709130972063979576917661b5b673526390727632b132327071309720)) = box27929_9_gram21_run0 := by decide +kernel

private theorem box27929_9_gram21_run : box27929_9_gram19_right.bind (run row27929Orientation.signs 23 0x7532759152919571926132617190219092709130972063979576917661b5b673526390727632b132327071309720) = box27929_9_gram21_run0 :=
  box27929_9_gram21_run0_eq

def box27929_9_gram21 : Tree 12 := .close 23 0x7532759152919571926132617190219092709130972063979576917661b5b673526390727632b132327071309720
private theorem box27929_9_gram21_checked : box27929_9_gram21.checkToFrom row27929Orientation.signs (fun _ => false) box27929_9_gram19_right = true :=
  Tree.checkToFrom_close_eq box27929_9_gram21_run (by decide +kernel)

def box27929_9_gram19 : Tree 12 := .split 17 0x64a8a7857653869185b7a596957661b575b3b67386739573b27375637632b1323270 0 7 (129829966235594) box27929_9_gram20 box27929_9_gram21
private theorem box27929_9_gram19_checked : box27929_9_gram19.checkToFrom row27929Orientation.signs (fun _ => false) box27929_9_gram18_left = true :=
  Tree.checkToFrom_split_eq box27929_9_gram19_run box27929_9_gram19_left_eq box27929_9_gram19_right_eq box27929_9_gram20_checked box27929_9_gram21_checked

private def box27929_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_9_gram18_right.bind (run row27929Orientation.signs 6 0x907370929072978390838073))).map Grid.toRows)
private def box27929_9_gram22_run0 : Option (Grid 12) := box27929_9_gram22_run0Rows.map Grid.ofRows
private theorem box27929_9_gram22_run0_eq : (box27929_9_gram18_right.bind (run row27929Orientation.signs 6 0x907370929072978390838073)) = box27929_9_gram22_run0 := by decide +kernel

private theorem box27929_9_gram22_run : box27929_9_gram18_right.bind (run row27929Orientation.signs 6 0x907370929072978390838073) = box27929_9_gram22_run0 :=
  box27929_9_gram22_run0_eq

def box27929_9_gram22 : Tree 12 := .close 6 0x907370929072978390838073
private theorem box27929_9_gram22_checked : box27929_9_gram22.checkToFrom row27929Orientation.signs (fun _ => false) box27929_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box27929_9_gram22_run (by decide +kernel)

def box27929_9_gram18 : Tree 12 := .split 5 0x21909130907291323270 3 7 (51004867614646) box27929_9_gram19 box27929_9_gram22
private theorem box27929_9_gram18_checked : box27929_9_gram18.checkToFrom row27929Orientation.signs (fun _ => false) box27929_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box27929_9_gram18_run box27929_9_gram18_left_eq box27929_9_gram18_right_eq box27929_9_gram19_checked box27929_9_gram22_checked

def box27929_9_gram12 : Tree 12 := .split 6 0x219091759573213075b33270 0 7 (115594820466849) box27929_9_gram13 box27929_9_gram18
private theorem box27929_9_gram12_checked : box27929_9_gram12.checkToFrom row27929Orientation.signs (fun _ => false) box27929_9_gram11_left = true :=
  Tree.checkToFrom_split_eq box27929_9_gram12_run box27929_9_gram12_left_eq box27929_9_gram12_right_eq box27929_9_gram13_checked box27929_9_gram18_checked

private def box27929_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_9_gram11_right.bind (run row27929Orientation.signs 15 0x90737092321052b390737092907370929073709221303297b38797837653))).map Grid.toRows)
private def box27929_9_gram23_run0 : Option (Grid 12) := box27929_9_gram23_run0Rows.map Grid.ofRows
private theorem box27929_9_gram23_run0_eq : (box27929_9_gram11_right.bind (run row27929Orientation.signs 15 0x90737092321052b390737092907370929073709221303297b38797837653)) = box27929_9_gram23_run0 := by decide +kernel

private theorem box27929_9_gram23_run : box27929_9_gram11_right.bind (run row27929Orientation.signs 15 0x90737092321052b390737092907370929073709221303297b38797837653) = box27929_9_gram23_run0 :=
  box27929_9_gram23_run0_eq

private def box27929_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_9_gram23_run0 0 0 3 7 (95818242043254) false).map Grid.toRows)
private def box27929_9_gram23_left : Option (Grid 12) := box27929_9_gram23_leftRows.map Grid.ofRows
private theorem box27929_9_gram23_left_eq : splitChild? row27929Orientation.signs box27929_9_gram23_run0 0 0 3 7 (95818242043254) false = box27929_9_gram23_left := by decide +kernel

private def box27929_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_9_gram23_run0 0 0 3 7 (95818242043254) true).map Grid.toRows)
private def box27929_9_gram23_right : Option (Grid 12) := box27929_9_gram23_rightRows.map Grid.ofRows
private theorem box27929_9_gram23_right_eq : splitChild? row27929Orientation.signs box27929_9_gram23_run0 0 0 3 7 (95818242043254) true = box27929_9_gram23_right := by decide +kernel

private def box27929_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_9_gram23_left.bind (run row27929Orientation.signs 32 0xa075a76575a4a084a574a854a75476b3b673807376927092a0625471754192707130972054a885b76097a796a596957676b375b3b673957385739073b65370929072a281762153219270713021303297b387617575b352b39783b273617390737092763232707130))).map Grid.toRows)
private def box27929_9_gram24_run0 : Option (Grid 12) := box27929_9_gram24_run0Rows.map Grid.ofRows
private theorem box27929_9_gram24_run0_eq : (box27929_9_gram23_left.bind (run row27929Orientation.signs 32 0xa075a76575a4a084a574a854a75476b3b673807376927092a0625471754192707130972054a885b76097a796a596957676b375b3b673957385739073b65370929072a281762153219270713021303297b387617575b352b39783b273617390737092763232707130)) = box27929_9_gram24_run0 := by decide +kernel

private def box27929_9_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_9_gram24_run0.bind (run row27929Orientation.signs 20 0xa075a76575a4a084a574a854a75476b3b673807376927092a0625471754192707130972054a885b7))).map Grid.toRows)
private def box27929_9_gram24_run32 : Option (Grid 12) := box27929_9_gram24_run32Rows.map Grid.ofRows
private theorem box27929_9_gram24_run32_eq : (box27929_9_gram24_run0.bind (run row27929Orientation.signs 20 0xa075a76575a4a084a574a854a75476b3b673807376927092a0625471754192707130972054a885b7)) = box27929_9_gram24_run32 := by decide +kernel

private theorem box27929_9_gram24_run : box27929_9_gram23_left.bind (run row27929Orientation.signs 52 0xa075a76575a4a084a574a854a75476b3b673807376927092a0625471754192707130972054a885b76097a796a596957676b375b3b673957385739073b65370929072a281762153219270713021303297b387617575b352b39783b273617390737092763232707130) = box27929_9_gram24_run32 :=
  run_from_eq row27929Orientation.signs 32 20 0xa075a76575a4a084a574a854a75476b3b673807376927092a0625471754192707130972054a885b76097a796a596957676b375b3b673957385739073b65370929072a281762153219270713021303297b387617575b352b39783b273617390737092763232707130 box27929_9_gram24_run0_eq (box27929_9_gram24_run32_eq)

def box27929_9_gram24 : Tree 12 := .close 52 0xa075a76575a4a084a574a854a75476b3b673807376927092a0625471754192707130972054a885b76097a796a596957676b375b3b673957385739073b65370929072a281762153219270713021303297b387617575b352b39783b273617390737092763232707130
private theorem box27929_9_gram24_checked : box27929_9_gram24.checkToFrom row27929Orientation.signs (fun _ => false) box27929_9_gram23_left = true :=
  Tree.checkToFrom_close_eq box27929_9_gram24_run (by decide +kernel)

private def box27929_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_9_gram23_right.bind (run row27929Orientation.signs 19 0x905191809570813075b38093907380735073709290725321927021303297b38775b397839073))).map Grid.toRows)
private def box27929_9_gram25_run0 : Option (Grid 12) := box27929_9_gram25_run0Rows.map Grid.ofRows
private theorem box27929_9_gram25_run0_eq : (box27929_9_gram23_right.bind (run row27929Orientation.signs 19 0x905191809570813075b38093907380735073709290725321927021303297b38775b397839073)) = box27929_9_gram25_run0 := by decide +kernel

private theorem box27929_9_gram25_run : box27929_9_gram23_right.bind (run row27929Orientation.signs 19 0x905191809570813075b38093907380735073709290725321927021303297b38775b397839073) = box27929_9_gram25_run0 :=
  box27929_9_gram25_run0_eq

def box27929_9_gram25 : Tree 12 := .close 19 0x905191809570813075b38093907380735073709290725321927021303297b38775b397839073
private theorem box27929_9_gram25_checked : box27929_9_gram25.checkToFrom row27929Orientation.signs (fun _ => false) box27929_9_gram23_right = true :=
  Tree.checkToFrom_close_eq box27929_9_gram25_run (by decide +kernel)

def box27929_9_gram23 : Tree 12 := .split 15 0x90737092321052b390737092907370929073709221303297b38797837653 3 7 (95818242043254) box27929_9_gram24 box27929_9_gram25
private theorem box27929_9_gram23_checked : box27929_9_gram23.checkToFrom row27929Orientation.signs (fun _ => false) box27929_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box27929_9_gram23_run box27929_9_gram23_left_eq box27929_9_gram23_right_eq box27929_9_gram24_checked box27929_9_gram25_checked

def box27929_9_gram11 : Tree 12 := .split 0 0x0 3 7 (73411554828950) box27929_9_gram12 box27929_9_gram23
private theorem box27929_9_gram11_checked : box27929_9_gram11.checkToFrom row27929Orientation.signs (fun _ => false) box27929_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box27929_9_gram11_run box27929_9_gram11_left_eq box27929_9_gram11_right_eq box27929_9_gram12_checked box27929_9_gram23_checked

def box27929_9_gram1 : Tree 12 := .split 0 0x0 0 7 (87123825202385) box27929_9_gram2 box27929_9_gram11
private theorem box27929_9_gram1_checked : box27929_9_gram1.checkToFrom row27929Orientation.signs (fun _ => false) box27929_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box27929_9_gram1_run box27929_9_gram1_left_eq box27929_9_gram1_right_eq box27929_9_gram2_checked box27929_9_gram11_checked

private def box27929_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_9_gram0_right.bind (run row27929Orientation.signs 5 0x32102130321021303271))).map Grid.toRows)
private def box27929_9_gram26_run0 : Option (Grid 12) := box27929_9_gram26_run0Rows.map Grid.ofRows
private theorem box27929_9_gram26_run0_eq : (box27929_9_gram0_right.bind (run row27929Orientation.signs 5 0x32102130321021303271)) = box27929_9_gram26_run0 := by decide +kernel

private theorem box27929_9_gram26_run : box27929_9_gram0_right.bind (run row27929Orientation.signs 5 0x32102130321021303271) = box27929_9_gram26_run0 :=
  box27929_9_gram26_run0_eq

private def box27929_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_9_gram26_run0 0 0 0 7 (87123825202385) false).map Grid.toRows)
private def box27929_9_gram26_left : Option (Grid 12) := box27929_9_gram26_leftRows.map Grid.ofRows
private theorem box27929_9_gram26_left_eq : splitChild? row27929Orientation.signs box27929_9_gram26_run0 0 0 0 7 (87123825202385) false = box27929_9_gram26_left := by decide +kernel

private def box27929_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_9_gram26_run0 0 0 0 7 (87123825202385) true).map Grid.toRows)
private def box27929_9_gram26_right : Option (Grid 12) := box27929_9_gram26_rightRows.map Grid.ofRows
private theorem box27929_9_gram26_right_eq : splitChild? row27929Orientation.signs box27929_9_gram26_run0 0 0 0 7 (87123825202385) true = box27929_9_gram26_right := by decide +kernel

private def box27929_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_9_gram26_left.bind (run row27929Orientation.signs 4 0x7320321021303270))).map Grid.toRows)
private def box27929_9_gram27_run0 : Option (Grid 12) := box27929_9_gram27_run0Rows.map Grid.ofRows
private theorem box27929_9_gram27_run0_eq : (box27929_9_gram26_left.bind (run row27929Orientation.signs 4 0x7320321021303270)) = box27929_9_gram27_run0 := by decide +kernel

private theorem box27929_9_gram27_run : box27929_9_gram26_left.bind (run row27929Orientation.signs 4 0x7320321021303270) = box27929_9_gram27_run0 :=
  box27929_9_gram27_run0_eq

def box27929_9_gram27 : Tree 12 := .close 4 0x7320321021303270
private theorem box27929_9_gram27_checked : box27929_9_gram27.checkToFrom row27929Orientation.signs (fun _ => false) box27929_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box27929_9_gram27_run (by decide +kernel)

private theorem box27929_9_gram28_run : box27929_9_gram26_right.bind (run row27929Orientation.signs 0 0x0) = box27929_9_gram26_right :=
  run_from_zero row27929Orientation.signs 0 box27929_9_gram26_right

private def box27929_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_9_gram26_right 0 0 3 7 (163038303686166) false).map Grid.toRows)
private def box27929_9_gram28_left : Option (Grid 12) := box27929_9_gram28_leftRows.map Grid.ofRows
private theorem box27929_9_gram28_left_eq : splitChild? row27929Orientation.signs box27929_9_gram26_right 0 0 3 7 (163038303686166) false = box27929_9_gram28_left := by decide +kernel

private def box27929_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_9_gram26_right 0 0 3 7 (163038303686166) true).map Grid.toRows)
private def box27929_9_gram28_right : Option (Grid 12) := box27929_9_gram28_rightRows.map Grid.ofRows
private theorem box27929_9_gram28_right_eq : splitChild? row27929Orientation.signs box27929_9_gram26_right 0 0 3 7 (163038303686166) true = box27929_9_gram28_right := by decide +kernel

private def box27929_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_9_gram28_left.bind (run row27929Orientation.signs 25 0x3120328782933210328782932130321032878293213032103287829321303210213032102130321021303297327070929783))).map Grid.toRows)
private def box27929_9_gram29_run0 : Option (Grid 12) := box27929_9_gram29_run0Rows.map Grid.ofRows
private theorem box27929_9_gram29_run0_eq : (box27929_9_gram28_left.bind (run row27929Orientation.signs 25 0x3120328782933210328782932130321032878293213032103287829321303210213032102130321021303297327070929783)) = box27929_9_gram29_run0 := by decide +kernel

private theorem box27929_9_gram29_run : box27929_9_gram28_left.bind (run row27929Orientation.signs 25 0x3120328782933210328782932130321032878293213032103287829321303210213032102130321021303297327070929783) = box27929_9_gram29_run0 :=
  box27929_9_gram29_run0_eq

def box27929_9_gram29 : Tree 12 := .close 25 0x3120328782933210328782932130321032878293213032103287829321303210213032102130321021303297327070929783
private theorem box27929_9_gram29_checked : box27929_9_gram29.checkToFrom row27929Orientation.signs (fun _ => false) box27929_9_gram28_left = true :=
  Tree.checkToFrom_close_eq box27929_9_gram29_run (by decide +kernel)

private def box27929_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_9_gram28_right.bind (run row27929Orientation.signs 1 0x7631))).map Grid.toRows)
private def box27929_9_gram30_run0 : Option (Grid 12) := box27929_9_gram30_run0Rows.map Grid.ofRows
private theorem box27929_9_gram30_run0_eq : (box27929_9_gram28_right.bind (run row27929Orientation.signs 1 0x7631)) = box27929_9_gram30_run0 := by decide +kernel

private theorem box27929_9_gram30_run : box27929_9_gram28_right.bind (run row27929Orientation.signs 1 0x7631) = box27929_9_gram30_run0 :=
  box27929_9_gram30_run0_eq

def box27929_9_gram30 : Tree 12 := .close 1 0x7631
private theorem box27929_9_gram30_checked : box27929_9_gram30.checkToFrom row27929Orientation.signs (fun _ => false) box27929_9_gram28_right = true :=
  Tree.checkToFrom_close_eq box27929_9_gram30_run (by decide +kernel)

def box27929_9_gram28 : Tree 12 := .split 0 0x0 3 7 (163038303686166) box27929_9_gram29 box27929_9_gram30
private theorem box27929_9_gram28_checked : box27929_9_gram28.checkToFrom row27929Orientation.signs (fun _ => false) box27929_9_gram26_right = true :=
  Tree.checkToFrom_split_eq box27929_9_gram28_run box27929_9_gram28_left_eq box27929_9_gram28_right_eq box27929_9_gram29_checked box27929_9_gram30_checked

def box27929_9_gram26 : Tree 12 := .split 5 0x32102130321021303271 0 7 (87123825202385) box27929_9_gram27 box27929_9_gram28
private theorem box27929_9_gram26_checked : box27929_9_gram26.checkToFrom row27929Orientation.signs (fun _ => false) box27929_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27929_9_gram26_run box27929_9_gram26_left_eq box27929_9_gram26_right_eq box27929_9_gram27_checked box27929_9_gram28_checked

def box27929_9_gram0 : Tree 12 := .split 5 0xa784a184756370926481 3 7 (118224929257558) box27929_9_gram1 box27929_9_gram26
private theorem box27929_9_gram0_checked : box27929_9_gram0.checkToFrom row27929Orientation.signs (fun _ => false) box27929_9_start = true :=
  Tree.checkToFrom_split_eq box27929_9_gram0_run box27929_9_gram0_left_eq box27929_9_gram0_right_eq box27929_9_gram1_checked box27929_9_gram26_checked

def box27929_9 : CoherenceTree 12 := .box box27929_9_gram0

theorem box27929_9_checked : box27929_9.withAngles row27929Pattern row27929Orientation.signs row27929Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27929Pattern) (s := row27929Orientation.signs) (cuts := row27929Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27929_9_gram0)
    box27929_9_start_eq box27929_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
