module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box21.Bounds

/-! # Gram checks for row 23860 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_21_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram89_left.bind (run row23860Orientation.signs 3 0x61b5654054b1))).map Grid.toRows)
private def box23860_21_gram90_run0 : Option (Grid 12) := box23860_21_gram90_run0Rows.map Grid.ofRows
private theorem box23860_21_gram90_run0_eq : (box23860_21_gram89_left.bind (run row23860Orientation.signs 3 0x61b5654054b1)) = box23860_21_gram90_run0 := by decide +kernel

private theorem box23860_21_gram90_run : box23860_21_gram89_left.bind (run row23860Orientation.signs 3 0x61b5654054b1) = box23860_21_gram90_run0 :=
  box23860_21_gram90_run0_eq

private def box23860_21_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram90_run0 0 0 0 5 (187367676917831) false).map Grid.toRows)
private def box23860_21_gram90_left : Option (Grid 12) := box23860_21_gram90_leftRows.map Grid.ofRows
private theorem box23860_21_gram90_left_eq : splitChild? row23860Orientation.signs box23860_21_gram90_run0 0 0 0 5 (187367676917831) false = box23860_21_gram90_left := by decide +kernel

private def box23860_21_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram90_run0 0 0 0 5 (187367676917831) true).map Grid.toRows)
private def box23860_21_gram90_right : Option (Grid 12) := box23860_21_gram90_rightRows.map Grid.ofRows
private theorem box23860_21_gram90_right_eq : splitChild? row23860Orientation.signs box23860_21_gram90_run0 0 0 0 5 (187367676917831) true = box23860_21_gram90_right := by decide +kernel

private def box23860_21_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram90_left.bind (run row23860Orientation.signs 10 0x4260213032107385605270324251405121505310))).map Grid.toRows)
private def box23860_21_gram91_run0 : Option (Grid 12) := box23860_21_gram91_run0Rows.map Grid.ofRows
private theorem box23860_21_gram91_run0_eq : (box23860_21_gram90_left.bind (run row23860Orientation.signs 10 0x4260213032107385605270324251405121505310)) = box23860_21_gram91_run0 := by decide +kernel

private theorem box23860_21_gram91_run : box23860_21_gram90_left.bind (run row23860Orientation.signs 10 0x4260213032107385605270324251405121505310) = box23860_21_gram91_run0 :=
  box23860_21_gram91_run0_eq

private def box23860_21_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram91_run0 0 0 1 11 (125817798415108) false).map Grid.toRows)
private def box23860_21_gram91_left : Option (Grid 12) := box23860_21_gram91_leftRows.map Grid.ofRows
private theorem box23860_21_gram91_left_eq : splitChild? row23860Orientation.signs box23860_21_gram91_run0 0 0 1 11 (125817798415108) false = box23860_21_gram91_left := by decide +kernel

private def box23860_21_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram91_run0 0 0 1 11 (125817798415108) true).map Grid.toRows)
private def box23860_21_gram91_right : Option (Grid 12) := box23860_21_gram91_rightRows.map Grid.ofRows
private theorem box23860_21_gram91_right_eq : splitChild? row23860Orientation.signs box23860_21_gram91_run0 0 0 1 11 (125817798415108) true = box23860_21_gram91_right := by decide +kernel

private def box23860_21_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram91_left.bind (run row23860Orientation.signs 23 0x21b02130321021b5a243a372b26164b021b0a243a3726052b261435142514051654061b554b1b051432121303210))).map Grid.toRows)
private def box23860_21_gram92_run0 : Option (Grid 12) := box23860_21_gram92_run0Rows.map Grid.ofRows
private theorem box23860_21_gram92_run0_eq : (box23860_21_gram91_left.bind (run row23860Orientation.signs 23 0x21b02130321021b5a243a372b26164b021b0a243a3726052b261435142514051654061b554b1b051432121303210)) = box23860_21_gram92_run0 := by decide +kernel

private theorem box23860_21_gram92_run : box23860_21_gram91_left.bind (run row23860Orientation.signs 23 0x21b02130321021b5a243a372b26164b021b0a243a3726052b261435142514051654061b554b1b051432121303210) = box23860_21_gram92_run0 :=
  box23860_21_gram92_run0_eq

private def box23860_21_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram92_run0 0 0 0 5 (177125676319359) false).map Grid.toRows)
private def box23860_21_gram92_left : Option (Grid 12) := box23860_21_gram92_leftRows.map Grid.ofRows
private theorem box23860_21_gram92_left_eq : splitChild? row23860Orientation.signs box23860_21_gram92_run0 0 0 0 5 (177125676319359) false = box23860_21_gram92_left := by decide +kernel

private def box23860_21_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram92_run0 0 0 0 5 (177125676319359) true).map Grid.toRows)
private def box23860_21_gram92_right : Option (Grid 12) := box23860_21_gram92_rightRows.map Grid.ofRows
private theorem box23860_21_gram92_right_eq : splitChild? row23860Orientation.signs box23860_21_gram92_run0 0 0 0 5 (177125676319359) true = box23860_21_gram92_right := by decide +kernel

private def box23860_21_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram92_left.bind (run row23860Orientation.signs 32 0x94a79785987597a498b395b385b39562b3527532b2619231b3217321532194b091b061b0b96092609160742071206120b2104210321021b590b37053b35260526042b2614261b061b351b2514251b051405161b0b960325021505310))).map Grid.toRows)
private def box23860_21_gram93_run0 : Option (Grid 12) := box23860_21_gram93_run0Rows.map Grid.ofRows
private theorem box23860_21_gram93_run0_eq : (box23860_21_gram92_left.bind (run row23860Orientation.signs 32 0x94a79785987597a498b395b385b39562b3527532b2619231b3217321532194b091b061b0b96092609160742071206120b2104210321021b590b37053b35260526042b2614261b061b351b2514251b051405161b0b960325021505310)) = box23860_21_gram93_run0 := by decide +kernel

private def box23860_21_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram93_run0.bind (run row23860Orientation.signs 14 0x94a79785987597a498b395b385b39562b3527532b2619231b3217321))).map Grid.toRows)
private def box23860_21_gram93_run32 : Option (Grid 12) := box23860_21_gram93_run32Rows.map Grid.ofRows
private theorem box23860_21_gram93_run32_eq : (box23860_21_gram93_run0.bind (run row23860Orientation.signs 14 0x94a79785987597a498b395b385b39562b3527532b2619231b3217321)) = box23860_21_gram93_run32 := by decide +kernel

private theorem box23860_21_gram93_run : box23860_21_gram92_left.bind (run row23860Orientation.signs 46 0x94a79785987597a498b395b385b39562b3527532b2619231b3217321532194b091b061b0b96092609160742071206120b2104210321021b590b37053b35260526042b2614261b061b351b2514251b051405161b0b960325021505310) = box23860_21_gram93_run32 :=
  run_from_eq row23860Orientation.signs 32 14 0x94a79785987597a498b395b385b39562b3527532b2619231b3217321532194b091b061b0b96092609160742071206120b2104210321021b590b37053b35260526042b2614261b061b351b2514251b051405161b0b960325021505310 box23860_21_gram93_run0_eq (box23860_21_gram93_run32_eq)

def box23860_21_gram93 : Tree 12 := .close 46 0x94a79785987597a498b395b385b39562b3527532b2619231b3217321532194b091b061b0b96092609160742071206120b2104210321021b590b37053b35260526042b2614261b061b351b2514251b051405161b0b960325021505310
private theorem box23860_21_gram93_checked : box23860_21_gram93.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram92_left = true :=
  Tree.checkToFrom_close_eq box23860_21_gram93_run (by decide +kernel)

private def box23860_21_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram92_right.bind (run row23860Orientation.signs 32 0xa096a07670a576a46094a0649064a693a5439043a0727632a53275324361762164b061b094a09460a640a340a3b963a973a5a37590a4a253a543a0439043a07263526052a5327532713294a0b9609460ba40a6406540a340a3b973a5a543a243a043a0726052a532ba40a24074207120a3b9a0b9a395a39495b3a0b34253a543a07294b0b96094604260ba406540321095b621b5a394a243a372a07260527032b26194b064b0b96042606540321021b57385a243a3726052b261b3514351b051a541426042502150654053103210))).map Grid.toRows)
private def box23860_21_gram94_run0 : Option (Grid 12) := box23860_21_gram94_run0Rows.map Grid.ofRows
private theorem box23860_21_gram94_run0_eq : (box23860_21_gram92_right.bind (run row23860Orientation.signs 32 0xa096a07670a576a46094a0649064a693a5439043a0727632a53275324361762164b061b094a09460a640a340a3b963a973a5a37590a4a253a543a0439043a07263526052a5327532713294a0b9609460ba40a6406540a340a3b973a5a543a243a043a0726052a532ba40a24074207120a3b9a0b9a395a39495b3a0b34253a543a07294b0b96094604260ba406540321095b621b5a394a243a372a07260527032b26194b064b0b96042606540321021b57385a243a3726052b261b3514351b051a541426042502150654053103210)) = box23860_21_gram94_run0 := by decide +kernel

private def box23860_21_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram94_run0.bind (run row23860Orientation.signs 32 0xa096a07670a576a46094a0649064a693a5439043a0727632a53275324361762164b061b094a09460a640a340a3b963a973a5a37590a4a253a543a0439043a07263526052a5327532713294a0b9609460ba40a6406540a340a3b973a5a543a243a043a0726052a532ba40a24074207120a3b9a0b9a395a39495b3a0b34253a543a07294b0b96094604260ba406540))).map Grid.toRows)
private def box23860_21_gram94_run32 : Option (Grid 12) := box23860_21_gram94_run32Rows.map Grid.ofRows
private theorem box23860_21_gram94_run32_eq : (box23860_21_gram94_run0.bind (run row23860Orientation.signs 32 0xa096a07670a576a46094a0649064a693a5439043a0727632a53275324361762164b061b094a09460a640a340a3b963a973a5a37590a4a253a543a0439043a07263526052a5327532713294a0b9609460ba40a6406540a340a3b973a5a543a243a043a0726052a532ba40a24074207120a3b9a0b9a395a39495b3a0b34253a543a07294b0b96094604260ba406540)) = box23860_21_gram94_run32 := by decide +kernel

private def box23860_21_gram94_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram94_run32.bind (run row23860Orientation.signs 32 0xa096a07670a576a46094a0649064a693a5439043a0727632a53275324361762164b061b094a09460a640a340a3b963a973a5a37590a4a253a543a0439043a07263526052a5327532713294a0b960))).map Grid.toRows)
private def box23860_21_gram94_run64 : Option (Grid 12) := box23860_21_gram94_run64Rows.map Grid.ofRows
private theorem box23860_21_gram94_run64_eq : (box23860_21_gram94_run32.bind (run row23860Orientation.signs 32 0xa096a07670a576a46094a0649064a693a5439043a0727632a53275324361762164b061b094a09460a640a340a3b963a973a5a37590a4a253a543a0439043a07263526052a5327532713294a0b960)) = box23860_21_gram94_run64 := by decide +kernel

private def box23860_21_gram94_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram94_run64.bind (run row23860Orientation.signs 7 0xa096a07670a576a46094a0649064))).map Grid.toRows)
private def box23860_21_gram94_run96 : Option (Grid 12) := box23860_21_gram94_run96Rows.map Grid.ofRows
private theorem box23860_21_gram94_run96_eq : (box23860_21_gram94_run64.bind (run row23860Orientation.signs 7 0xa096a07670a576a46094a0649064)) = box23860_21_gram94_run96 := by decide +kernel

private theorem box23860_21_gram94_run : box23860_21_gram92_right.bind (run row23860Orientation.signs 103 0xa096a07670a576a46094a0649064a693a5439043a0727632a53275324361762164b061b094a09460a640a340a3b963a973a5a37590a4a253a543a0439043a07263526052a5327532713294a0b9609460ba40a6406540a340a3b973a5a543a243a043a0726052a532ba40a24074207120a3b9a0b9a395a39495b3a0b34253a543a07294b0b96094604260ba406540321095b621b5a394a243a372a07260527032b26194b064b0b96042606540321021b57385a243a3726052b261b3514351b051a541426042502150654053103210) = box23860_21_gram94_run96 :=
  run_from_eq row23860Orientation.signs 32 71 0xa096a07670a576a46094a0649064a693a5439043a0727632a53275324361762164b061b094a09460a640a340a3b963a973a5a37590a4a253a543a0439043a07263526052a5327532713294a0b9609460ba40a6406540a340a3b973a5a543a243a043a0726052a532ba40a24074207120a3b9a0b9a395a39495b3a0b34253a543a07294b0b96094604260ba406540321095b621b5a394a243a372a07260527032b26194b064b0b96042606540321021b57385a243a3726052b261b3514351b051a541426042502150654053103210 box23860_21_gram94_run0_eq (run_from_eq row23860Orientation.signs 32 39 0xa096a07670a576a46094a0649064a693a5439043a0727632a53275324361762164b061b094a09460a640a340a3b963a973a5a37590a4a253a543a0439043a07263526052a5327532713294a0b9609460ba40a6406540a340a3b973a5a543a243a043a0726052a532ba40a24074207120a3b9a0b9a395a39495b3a0b34253a543a07294b0b96094604260ba406540 box23860_21_gram94_run32_eq (run_from_eq row23860Orientation.signs 32 7 0xa096a07670a576a46094a0649064a693a5439043a0727632a53275324361762164b061b094a09460a640a340a3b963a973a5a37590a4a253a543a0439043a07263526052a5327532713294a0b960 box23860_21_gram94_run64_eq (box23860_21_gram94_run96_eq)))

def box23860_21_gram94 : Tree 12 := .close 103 0xa096a07670a576a46094a0649064a693a5439043a0727632a53275324361762164b061b094a09460a640a340a3b963a973a5a37590a4a253a543a0439043a07263526052a5327532713294a0b9609460ba40a6406540a340a3b973a5a543a243a043a0726052a532ba40a24074207120a3b9a0b9a395a39495b3a0b34253a543a07294b0b96094604260ba406540321095b621b5a394a243a372a07260527032b26194b064b0b96042606540321021b57385a243a3726052b261b3514351b051a541426042502150654053103210
private theorem box23860_21_gram94_checked : box23860_21_gram94.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram92_right = true :=
  Tree.checkToFrom_close_eq box23860_21_gram94_run (by decide +kernel)

def box23860_21_gram92 : Tree 12 := .split 23 0x21b02130321021b5a243a372b26164b021b0a243a3726052b261435142514051654061b554b1b051432121303210 0 5 (177125676319359) box23860_21_gram93 box23860_21_gram94
private theorem box23860_21_gram92_checked : box23860_21_gram92.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram91_left = true :=
  Tree.checkToFrom_split_eq box23860_21_gram92_run box23860_21_gram92_left_eq box23860_21_gram92_right_eq box23860_21_gram93_checked box23860_21_gram94_checked

private def box23860_21_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram91_right.bind (run row23860Orientation.signs 12 0x521021b5b261502121b0612021b5b26121b061b5b261b051))).map Grid.toRows)
private def box23860_21_gram95_run0 : Option (Grid 12) := box23860_21_gram95_run0Rows.map Grid.ofRows
private theorem box23860_21_gram95_run0_eq : (box23860_21_gram91_right.bind (run row23860Orientation.signs 12 0x521021b5b261502121b0612021b5b26121b061b5b261b051)) = box23860_21_gram95_run0 := by decide +kernel

private theorem box23860_21_gram95_run : box23860_21_gram91_right.bind (run row23860Orientation.signs 12 0x521021b5b261502121b0612021b5b26121b061b5b261b051) = box23860_21_gram95_run0 :=
  box23860_21_gram95_run0_eq

def box23860_21_gram95 : Tree 12 := .close 12 0x521021b5b261502121b0612021b5b26121b061b5b261b051
private theorem box23860_21_gram95_checked : box23860_21_gram95.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram91_right = true :=
  Tree.checkToFrom_close_eq box23860_21_gram95_run (by decide +kernel)

def box23860_21_gram91 : Tree 12 := .split 10 0x4260213032107385605270324251405121505310 1 11 (125817798415108) box23860_21_gram92 box23860_21_gram95
private theorem box23860_21_gram91_checked : box23860_21_gram91.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram90_left = true :=
  Tree.checkToFrom_split_eq box23860_21_gram91_run box23860_21_gram91_left_eq box23860_21_gram91_right_eq box23860_21_gram92_checked box23860_21_gram95_checked

private def box23860_21_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram90_right.bind (run row23860Orientation.signs 2 0x73855310))).map Grid.toRows)
private def box23860_21_gram96_run0 : Option (Grid 12) := box23860_21_gram96_run0Rows.map Grid.ofRows
private theorem box23860_21_gram96_run0_eq : (box23860_21_gram90_right.bind (run row23860Orientation.signs 2 0x73855310)) = box23860_21_gram96_run0 := by decide +kernel

private theorem box23860_21_gram96_run : box23860_21_gram90_right.bind (run row23860Orientation.signs 2 0x73855310) = box23860_21_gram96_run0 :=
  box23860_21_gram96_run0_eq

private def box23860_21_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram96_run0 0 0 1 11 (125817798415108) false).map Grid.toRows)
private def box23860_21_gram96_left : Option (Grid 12) := box23860_21_gram96_leftRows.map Grid.ofRows
private theorem box23860_21_gram96_left_eq : splitChild? row23860Orientation.signs box23860_21_gram96_run0 0 0 1 11 (125817798415108) false = box23860_21_gram96_left := by decide +kernel

private def box23860_21_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram96_run0 0 0 1 11 (125817798415108) true).map Grid.toRows)
private def box23860_21_gram96_right : Option (Grid 12) := box23860_21_gram96_rightRows.map Grid.ofRows
private theorem box23860_21_gram96_right_eq : splitChild? row23860Orientation.signs box23860_21_gram96_run0 0 0 1 11 (125817798415108) true = box23860_21_gram96_right := by decide +kernel

private def box23860_21_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram96_left.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23860_21_gram97_run0 : Option (Grid 12) := box23860_21_gram97_run0Rows.map Grid.ofRows
private theorem box23860_21_gram97_run0_eq : (box23860_21_gram96_left.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_21_gram97_run0 := by decide +kernel

private theorem box23860_21_gram97_run : box23860_21_gram96_left.bind (run row23860Orientation.signs 1 0x54b1) = box23860_21_gram97_run0 :=
  box23860_21_gram97_run0_eq

private def box23860_21_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram97_run0 0 0 0 5 (197609677516302) false).map Grid.toRows)
private def box23860_21_gram97_left : Option (Grid 12) := box23860_21_gram97_leftRows.map Grid.ofRows
private theorem box23860_21_gram97_left_eq : splitChild? row23860Orientation.signs box23860_21_gram97_run0 0 0 0 5 (197609677516302) false = box23860_21_gram97_left := by decide +kernel

private def box23860_21_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram97_run0 0 0 0 5 (197609677516302) true).map Grid.toRows)
private def box23860_21_gram97_right : Option (Grid 12) := box23860_21_gram97_rightRows.map Grid.ofRows
private theorem box23860_21_gram97_right_eq : splitChild? row23860Orientation.signs box23860_21_gram97_run0 0 0 0 5 (197609677516302) true = box23860_21_gram97_right := by decide +kernel

private def box23860_21_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram97_left.bind (run row23860Orientation.signs 32 0x906490436043436194b094a064a0a690b960a6406130a0b963a960a99043a072b9a094a0ba40a640a340a243a0439043a07261b094a0a3b9a243a072ba40a240a3b9a0b9a396a072ba40a640a240a0b9a0b14260ba40a1b4a0726052ba4065406340a243a072a3944253a243a372703294b064b0b96042603210738542536052b3514351b0514051325021505310))).map Grid.toRows)
private def box23860_21_gram98_run0 : Option (Grid 12) := box23860_21_gram98_run0Rows.map Grid.ofRows
private theorem box23860_21_gram98_run0_eq : (box23860_21_gram97_left.bind (run row23860Orientation.signs 32 0x906490436043436194b094a064a0a690b960a6406130a0b963a960a99043a072b9a094a0ba40a640a340a243a0439043a07261b094a0a3b9a243a072ba40a240a3b9a0b9a396a072ba40a640a240a0b9a0b14260ba40a1b4a0726052ba4065406340a243a072a3944253a243a372703294b064b0b96042603210738542536052b3514351b0514051325021505310)) = box23860_21_gram98_run0 := by decide +kernel

private def box23860_21_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram98_run0.bind (run row23860Orientation.signs 32 0x906490436043436194b094a064a0a690b960a6406130a0b963a960a99043a072b9a094a0ba40a640a340a243a0439043a07261b094a0a3b9a243a072ba40a240a3b9a0b9a396a072ba40a640a240))).map Grid.toRows)
private def box23860_21_gram98_run32 : Option (Grid 12) := box23860_21_gram98_run32Rows.map Grid.ofRows
private theorem box23860_21_gram98_run32_eq : (box23860_21_gram98_run0.bind (run row23860Orientation.signs 32 0x906490436043436194b094a064a0a690b960a6406130a0b963a960a99043a072b9a094a0ba40a640a340a243a0439043a07261b094a0a3b9a243a072ba40a240a3b9a0b9a396a072ba40a640a240)) = box23860_21_gram98_run32 := by decide +kernel

private def box23860_21_gram98_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram98_run32.bind (run row23860Orientation.signs 7 0x906490436043436194b094a064a0))).map Grid.toRows)
private def box23860_21_gram98_run64 : Option (Grid 12) := box23860_21_gram98_run64Rows.map Grid.ofRows
private theorem box23860_21_gram98_run64_eq : (box23860_21_gram98_run32.bind (run row23860Orientation.signs 7 0x906490436043436194b094a064a0)) = box23860_21_gram98_run64 := by decide +kernel

private theorem box23860_21_gram98_run : box23860_21_gram97_left.bind (run row23860Orientation.signs 71 0x906490436043436194b094a064a0a690b960a6406130a0b963a960a99043a072b9a094a0ba40a640a340a243a0439043a07261b094a0a3b9a243a072ba40a240a3b9a0b9a396a072ba40a640a240a0b9a0b14260ba40a1b4a0726052ba4065406340a243a072a3944253a243a372703294b064b0b96042603210738542536052b3514351b0514051325021505310) = box23860_21_gram98_run64 :=
  run_from_eq row23860Orientation.signs 32 39 0x906490436043436194b094a064a0a690b960a6406130a0b963a960a99043a072b9a094a0ba40a640a340a243a0439043a07261b094a0a3b9a243a072ba40a240a3b9a0b9a396a072ba40a640a240a0b9a0b14260ba40a1b4a0726052ba4065406340a243a072a3944253a243a372703294b064b0b96042603210738542536052b3514351b0514051325021505310 box23860_21_gram98_run0_eq (run_from_eq row23860Orientation.signs 32 7 0x906490436043436194b094a064a0a690b960a6406130a0b963a960a99043a072b9a094a0ba40a640a340a243a0439043a07261b094a0a3b9a243a072ba40a240a3b9a0b9a396a072ba40a640a240 box23860_21_gram98_run32_eq (box23860_21_gram98_run64_eq))

def box23860_21_gram98 : Tree 12 := .close 71 0x906490436043436194b094a064a0a690b960a6406130a0b963a960a99043a072b9a094a0ba40a640a340a243a0439043a07261b094a0a3b9a243a072ba40a240a3b9a0b9a396a072ba40a640a240a0b9a0b14260ba40a1b4a0726052ba4065406340a243a072a3944253a243a372703294b064b0b96042603210738542536052b3514351b0514051325021505310
private theorem box23860_21_gram98_checked : box23860_21_gram98.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram97_left = true :=
  Tree.checkToFrom_close_eq box23860_21_gram98_run (by decide +kernel)

private def box23860_21_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram97_right.bind (run row23860Orientation.signs 32 0xa1b4ba40a072a243a3724253a243a37232102153a243a3727032b960321042532153a2433210ba64a37260522153a24365b2a37232107385b25342532153b261b3514351b251b0514051325021505310))).map Grid.toRows)
private def box23860_21_gram99_run0 : Option (Grid 12) := box23860_21_gram99_run0Rows.map Grid.ofRows
private theorem box23860_21_gram99_run0_eq : (box23860_21_gram97_right.bind (run row23860Orientation.signs 32 0xa1b4ba40a072a243a3724253a243a37232102153a243a3727032b960321042532153a2433210ba64a37260522153a24365b2a37232107385b25342532153b261b3514351b251b0514051325021505310)) = box23860_21_gram99_run0 := by decide +kernel

private def box23860_21_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram99_run0.bind (run row23860Orientation.signs 8 0xa1b4ba40a072a243a3724253a243a372))).map Grid.toRows)
private def box23860_21_gram99_run32 : Option (Grid 12) := box23860_21_gram99_run32Rows.map Grid.ofRows
private theorem box23860_21_gram99_run32_eq : (box23860_21_gram99_run0.bind (run row23860Orientation.signs 8 0xa1b4ba40a072a243a3724253a243a372)) = box23860_21_gram99_run32 := by decide +kernel

private theorem box23860_21_gram99_run : box23860_21_gram97_right.bind (run row23860Orientation.signs 40 0xa1b4ba40a072a243a3724253a243a37232102153a243a3727032b960321042532153a2433210ba64a37260522153a24365b2a37232107385b25342532153b261b3514351b251b0514051325021505310) = box23860_21_gram99_run32 :=
  run_from_eq row23860Orientation.signs 32 8 0xa1b4ba40a072a243a3724253a243a37232102153a243a3727032b960321042532153a2433210ba64a37260522153a24365b2a37232107385b25342532153b261b3514351b251b0514051325021505310 box23860_21_gram99_run0_eq (box23860_21_gram99_run32_eq)

private def box23860_21_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram99_run32 0 0 1 11 (120214065291622) false).map Grid.toRows)
private def box23860_21_gram99_left : Option (Grid 12) := box23860_21_gram99_leftRows.map Grid.ofRows
private theorem box23860_21_gram99_left_eq : splitChild? row23860Orientation.signs box23860_21_gram99_run32 0 0 1 11 (120214065291622) false = box23860_21_gram99_left := by decide +kernel

private def box23860_21_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram99_run32 0 0 1 11 (120214065291622) true).map Grid.toRows)
private def box23860_21_gram99_right : Option (Grid 12) := box23860_21_gram99_rightRows.map Grid.ofRows
private theorem box23860_21_gram99_right_eq : splitChild? row23860Orientation.signs box23860_21_gram99_run32 0 0 1 11 (120214065291622) true = box23860_21_gram99_right := by decide +kernel

private def box23860_21_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram99_left.bind (run row23860Orientation.signs 32 0x90646493904394b094a0b960634063a9a3b8a895a87590a498b3a54395439043a072a5327532954194b064b091b094a0b960ba40a640a3b9a3b873a5a875a543a243a0439043a0726042a53294a0ba40a2403240a3b9a0b9a3964253a543a07264b0b960ba40a6406340a2403240a0b9425360424351405194b064b0b960ba40a0b9425354b1a0b1b351b051))).map Grid.toRows)
private def box23860_21_gram100_run0 : Option (Grid 12) := box23860_21_gram100_run0Rows.map Grid.ofRows
private theorem box23860_21_gram100_run0_eq : (box23860_21_gram99_left.bind (run row23860Orientation.signs 32 0x90646493904394b094a0b960634063a9a3b8a895a87590a498b3a54395439043a072a5327532954194b064b091b094a0b960ba40a640a3b9a3b873a5a875a543a243a0439043a0726042a53294a0ba40a2403240a3b9a0b9a3964253a543a07264b0b960ba40a6406340a2403240a0b9425360424351405194b064b0b960ba40a0b9425354b1a0b1b351b051)) = box23860_21_gram100_run0 := by decide +kernel

private def box23860_21_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram100_run0.bind (run row23860Orientation.signs 32 0x90646493904394b094a0b960634063a9a3b8a895a87590a498b3a54395439043a072a5327532954194b064b091b094a0b960ba40a640a3b9a3b873a5a875a543a243a0439043a0726042a532))).map Grid.toRows)
private def box23860_21_gram100_run32 : Option (Grid 12) := box23860_21_gram100_run32Rows.map Grid.ofRows
private theorem box23860_21_gram100_run32_eq : (box23860_21_gram100_run0.bind (run row23860Orientation.signs 32 0x90646493904394b094a0b960634063a9a3b8a895a87590a498b3a54395439043a072a5327532954194b064b091b094a0b960ba40a640a3b9a3b873a5a875a543a243a0439043a0726042a532)) = box23860_21_gram100_run32 := by decide +kernel

private def box23860_21_gram100_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram100_run32.bind (run row23860Orientation.signs 6 0x90646493904394b094a0b960))).map Grid.toRows)
private def box23860_21_gram100_run64 : Option (Grid 12) := box23860_21_gram100_run64Rows.map Grid.ofRows
private theorem box23860_21_gram100_run64_eq : (box23860_21_gram100_run32.bind (run row23860Orientation.signs 6 0x90646493904394b094a0b960)) = box23860_21_gram100_run64 := by decide +kernel

private theorem box23860_21_gram100_run : box23860_21_gram99_left.bind (run row23860Orientation.signs 70 0x90646493904394b094a0b960634063a9a3b8a895a87590a498b3a54395439043a072a5327532954194b064b091b094a0b960ba40a640a3b9a3b873a5a875a543a243a0439043a0726042a53294a0ba40a2403240a3b9a0b9a3964253a543a07264b0b960ba40a6406340a2403240a0b9425360424351405194b064b0b960ba40a0b9425354b1a0b1b351b051) = box23860_21_gram100_run64 :=
  run_from_eq row23860Orientation.signs 32 38 0x90646493904394b094a0b960634063a9a3b8a895a87590a498b3a54395439043a072a5327532954194b064b091b094a0b960ba40a640a3b9a3b873a5a875a543a243a0439043a0726042a53294a0ba40a2403240a3b9a0b9a3964253a543a07264b0b960ba40a6406340a2403240a0b9425360424351405194b064b0b960ba40a0b9425354b1a0b1b351b051 box23860_21_gram100_run0_eq (run_from_eq row23860Orientation.signs 32 6 0x90646493904394b094a0b960634063a9a3b8a895a87590a498b3a54395439043a072a5327532954194b064b091b094a0b960ba40a640a3b9a3b873a5a875a543a243a0439043a0726042a532 box23860_21_gram100_run32_eq (box23860_21_gram100_run64_eq))

def box23860_21_gram100 : Tree 12 := .close 70 0x90646493904394b094a0b960634063a9a3b8a895a87590a498b3a54395439043a072a5327532954194b064b091b094a0b960ba40a640a3b9a3b873a5a875a543a243a0439043a0726042a53294a0ba40a2403240a3b9a0b9a3964253a543a07264b0b960ba40a6406340a2403240a0b9425360424351405194b064b0b960ba40a0b9425354b1a0b1b351b051
private theorem box23860_21_gram100_checked : box23860_21_gram100.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram99_left = true :=
  Tree.checkToFrom_close_eq box23860_21_gram100_run (by decide +kernel)

private def box23860_21_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram99_right.bind (run row23860Orientation.signs 32 0xba90b960ba40a0b960a990a49043a07294b094a0b960ba40a640a243a0439043a0726042a2b094a0ba40a3b9a0b94253a07294b064b0a2b0ba40a0b943514051b960ba40a0b9b25354b1a0b1b351b051))).map Grid.toRows)
private def box23860_21_gram101_run0 : Option (Grid 12) := box23860_21_gram101_run0Rows.map Grid.ofRows
private theorem box23860_21_gram101_run0_eq : (box23860_21_gram99_right.bind (run row23860Orientation.signs 32 0xba90b960ba40a0b960a990a49043a07294b094a0b960ba40a640a243a0439043a0726042a2b094a0ba40a3b9a0b94253a07294b064b0a2b0ba40a0b943514051b960ba40a0b9b25354b1a0b1b351b051)) = box23860_21_gram101_run0 := by decide +kernel

private def box23860_21_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram101_run0.bind (run row23860Orientation.signs 8 0xba90b960ba40a0b960a990a49043a072))).map Grid.toRows)
private def box23860_21_gram101_run32 : Option (Grid 12) := box23860_21_gram101_run32Rows.map Grid.ofRows
private theorem box23860_21_gram101_run32_eq : (box23860_21_gram101_run0.bind (run row23860Orientation.signs 8 0xba90b960ba40a0b960a990a49043a072)) = box23860_21_gram101_run32 := by decide +kernel

private theorem box23860_21_gram101_run : box23860_21_gram99_right.bind (run row23860Orientation.signs 40 0xba90b960ba40a0b960a990a49043a07294b094a0b960ba40a640a243a0439043a0726042a2b094a0ba40a3b9a0b94253a07294b064b0a2b0ba40a0b943514051b960ba40a0b9b25354b1a0b1b351b051) = box23860_21_gram101_run32 :=
  run_from_eq row23860Orientation.signs 32 8 0xba90b960ba40a0b960a990a49043a07294b094a0b960ba40a640a243a0439043a0726042a2b094a0ba40a3b9a0b94253a07294b064b0a2b0ba40a0b943514051b960ba40a0b9b25354b1a0b1b351b051 box23860_21_gram101_run0_eq (box23860_21_gram101_run32_eq)

def box23860_21_gram101 : Tree 12 := .close 40 0xba90b960ba40a0b960a990a49043a07294b094a0b960ba40a640a243a0439043a0726042a2b094a0ba40a3b9a0b94253a07294b064b0a2b0ba40a0b943514051b960ba40a0b9b25354b1a0b1b351b051
private theorem box23860_21_gram101_checked : box23860_21_gram101.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram99_right = true :=
  Tree.checkToFrom_close_eq box23860_21_gram101_run (by decide +kernel)

def box23860_21_gram99 : Tree 12 := .split 40 0xa1b4ba40a072a243a3724253a243a37232102153a243a3727032b960321042532153a2433210ba64a37260522153a24365b2a37232107385b25342532153b261b3514351b251b0514051325021505310 1 11 (120214065291622) box23860_21_gram100 box23860_21_gram101
private theorem box23860_21_gram99_checked : box23860_21_gram99.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram97_right = true :=
  Tree.checkToFrom_split_eq box23860_21_gram99_run box23860_21_gram99_left_eq box23860_21_gram99_right_eq box23860_21_gram100_checked box23860_21_gram101_checked

def box23860_21_gram97 : Tree 12 := .split 1 0x54b1 0 5 (197609677516302) box23860_21_gram98 box23860_21_gram99
private theorem box23860_21_gram97_checked : box23860_21_gram97.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram96_left = true :=
  Tree.checkToFrom_split_eq box23860_21_gram97_run box23860_21_gram97_left_eq box23860_21_gram97_right_eq box23860_21_gram98_checked box23860_21_gram99_checked

private def box23860_21_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram96_right.bind (run row23860Orientation.signs 14 0xa243a372426161b0321021b542532153b2614351405161b554b1b051))).map Grid.toRows)
private def box23860_21_gram102_run0 : Option (Grid 12) := box23860_21_gram102_run0Rows.map Grid.ofRows
private theorem box23860_21_gram102_run0_eq : (box23860_21_gram96_right.bind (run row23860Orientation.signs 14 0xa243a372426161b0321021b542532153b2614351405161b554b1b051)) = box23860_21_gram102_run0 := by decide +kernel

private theorem box23860_21_gram102_run : box23860_21_gram96_right.bind (run row23860Orientation.signs 14 0xa243a372426161b0321021b542532153b2614351405161b554b1b051) = box23860_21_gram102_run0 :=
  box23860_21_gram102_run0_eq

private def box23860_21_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram102_run0 0 0 0 5 (197609677516302) false).map Grid.toRows)
private def box23860_21_gram102_left : Option (Grid 12) := box23860_21_gram102_leftRows.map Grid.ofRows
private theorem box23860_21_gram102_left_eq : splitChild? row23860Orientation.signs box23860_21_gram102_run0 0 0 0 5 (197609677516302) false = box23860_21_gram102_left := by decide +kernel

private def box23860_21_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram102_run0 0 0 0 5 (197609677516302) true).map Grid.toRows)
private def box23860_21_gram102_right : Option (Grid 12) := box23860_21_gram102_rightRows.map Grid.ofRows
private theorem box23860_21_gram102_right_eq : splitChild? row23860Orientation.signs box23860_21_gram102_run0 0 0 0 5 (197609677516302) true = box23860_21_gram102_right := by decide +kernel

private def box23860_21_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram102_left.bind (run row23860Orientation.signs 32 0x613063a96097709697a576a5a693a54395439043a5626352753294b094a0a690b960a640a340a3b963a9957697a576a573a590a4a253a5439543a0439043a07295626052a5327532762194b0a2b092b061b094a0a690ba40a640a5406540a34071203210a3b9a0b921b5a07260527132b261a2b0b960ba4065403210a0b921b590b3a0726052b960ba4090b3a24365b2a372a0727032b261425164b0b9604260321021b57385b253a243a37260527681b2614261b3514351b0514051425032502150654071205310))).map Grid.toRows)
private def box23860_21_gram103_run0 : Option (Grid 12) := box23860_21_gram103_run0Rows.map Grid.ofRows
private theorem box23860_21_gram103_run0_eq : (box23860_21_gram102_left.bind (run row23860Orientation.signs 32 0x613063a96097709697a576a5a693a54395439043a5626352753294b094a0a690b960a640a340a3b963a9957697a576a573a590a4a253a5439543a0439043a07295626052a5327532762194b0a2b092b061b094a0a690ba40a640a5406540a34071203210a3b9a0b921b5a07260527132b261a2b0b960ba4065403210a0b921b590b3a0726052b960ba4090b3a24365b2a372a0727032b261425164b0b9604260321021b57385b253a243a37260527681b2614261b3514351b0514051425032502150654071205310)) = box23860_21_gram103_run0 := by decide +kernel

private def box23860_21_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram103_run0.bind (run row23860Orientation.signs 32 0x613063a96097709697a576a5a693a54395439043a5626352753294b094a0a690b960a640a340a3b963a9957697a576a573a590a4a253a5439543a0439043a07295626052a5327532762194b0a2b092b061b094a0a690ba40a640a5406540a34071203210a3b9a0b921b5a07260527132b261a2b0b960ba4065403210a0b921b590b3a0726052b960))).map Grid.toRows)
private def box23860_21_gram103_run32 : Option (Grid 12) := box23860_21_gram103_run32Rows.map Grid.ofRows
private theorem box23860_21_gram103_run32_eq : (box23860_21_gram103_run0.bind (run row23860Orientation.signs 32 0x613063a96097709697a576a5a693a54395439043a5626352753294b094a0a690b960a640a340a3b963a9957697a576a573a590a4a253a5439543a0439043a07295626052a5327532762194b0a2b092b061b094a0a690ba40a640a5406540a34071203210a3b9a0b921b5a07260527132b261a2b0b960ba4065403210a0b921b590b3a0726052b960)) = box23860_21_gram103_run32 := by decide +kernel

private def box23860_21_gram103_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram103_run32.bind (run row23860Orientation.signs 32 0x613063a96097709697a576a5a693a54395439043a5626352753294b094a0a690b960a640a340a3b963a9957697a576a573a590a4a253a5439543a0439043a07295626052a5327532))).map Grid.toRows)
private def box23860_21_gram103_run64 : Option (Grid 12) := box23860_21_gram103_run64Rows.map Grid.ofRows
private theorem box23860_21_gram103_run64_eq : (box23860_21_gram103_run32.bind (run row23860Orientation.signs 32 0x613063a96097709697a576a5a693a54395439043a5626352753294b094a0a690b960a640a340a3b963a9957697a576a573a590a4a253a5439543a0439043a07295626052a5327532)) = box23860_21_gram103_run64 := by decide +kernel

private def box23860_21_gram103_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram103_run64.bind (run row23860Orientation.signs 4 0x613063a960977096))).map Grid.toRows)
private def box23860_21_gram103_run96 : Option (Grid 12) := box23860_21_gram103_run96Rows.map Grid.ofRows
private theorem box23860_21_gram103_run96_eq : (box23860_21_gram103_run64.bind (run row23860Orientation.signs 4 0x613063a960977096)) = box23860_21_gram103_run96 := by decide +kernel

private theorem box23860_21_gram103_run : box23860_21_gram102_left.bind (run row23860Orientation.signs 100 0x613063a96097709697a576a5a693a54395439043a5626352753294b094a0a690b960a640a340a3b963a9957697a576a573a590a4a253a5439543a0439043a07295626052a5327532762194b0a2b092b061b094a0a690ba40a640a5406540a34071203210a3b9a0b921b5a07260527132b261a2b0b960ba4065403210a0b921b590b3a0726052b960ba4090b3a24365b2a372a0727032b261425164b0b9604260321021b57385b253a243a37260527681b2614261b3514351b0514051425032502150654071205310) = box23860_21_gram103_run96 :=
  run_from_eq row23860Orientation.signs 32 68 0x613063a96097709697a576a5a693a54395439043a5626352753294b094a0a690b960a640a340a3b963a9957697a576a573a590a4a253a5439543a0439043a07295626052a5327532762194b0a2b092b061b094a0a690ba40a640a5406540a34071203210a3b9a0b921b5a07260527132b261a2b0b960ba4065403210a0b921b590b3a0726052b960ba4090b3a24365b2a372a0727032b261425164b0b9604260321021b57385b253a243a37260527681b2614261b3514351b0514051425032502150654071205310 box23860_21_gram103_run0_eq (run_from_eq row23860Orientation.signs 32 36 0x613063a96097709697a576a5a693a54395439043a5626352753294b094a0a690b960a640a340a3b963a9957697a576a573a590a4a253a5439543a0439043a07295626052a5327532762194b0a2b092b061b094a0a690ba40a640a5406540a34071203210a3b9a0b921b5a07260527132b261a2b0b960ba4065403210a0b921b590b3a0726052b960 box23860_21_gram103_run32_eq (run_from_eq row23860Orientation.signs 32 4 0x613063a96097709697a576a5a693a54395439043a5626352753294b094a0a690b960a640a340a3b963a9957697a576a573a590a4a253a5439543a0439043a07295626052a5327532 box23860_21_gram103_run64_eq (box23860_21_gram103_run96_eq)))

def box23860_21_gram103 : Tree 12 := .close 100 0x613063a96097709697a576a5a693a54395439043a5626352753294b094a0a690b960a640a340a3b963a9957697a576a573a590a4a253a5439543a0439043a07295626052a5327532762194b0a2b092b061b094a0a690ba40a640a5406540a34071203210a3b9a0b921b5a07260527132b261a2b0b960ba4065403210a0b921b590b3a0726052b960ba4090b3a24365b2a372a0727032b261425164b0b9604260321021b57385b253a243a37260527681b2614261b3514351b0514051425032502150654071205310
private theorem box23860_21_gram103_checked : box23860_21_gram103.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram102_left = true :=
  Tree.checkToFrom_close_eq box23860_21_gram103_run (by decide +kernel)

private def box23860_21_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram102_right.bind (run row23860Orientation.signs 32 0x9630631063a961a9609770969176a1b597a576a5a1b4609490647153a543954391439043a56294a0ba90a690b9609460ba40a640a340957697a576a5a5439543a243a043904376a2a0726052a532753294a0a690a640a34071203210a3b973a5a543a243a043904365b2a072a53264b0a2b094a0ba40a3b9a0b9a072956294b0a2b092b0ba40a0b9a072b960ba40a243a372a07260527032b261426142532153a543a24365b2a372321042532153a243a37232107385b25342532153a243a372b2614261b3514351b0514051425021505310))).map Grid.toRows)
private def box23860_21_gram104_run0 : Option (Grid 12) := box23860_21_gram104_run0Rows.map Grid.ofRows
private theorem box23860_21_gram104_run0_eq : (box23860_21_gram102_right.bind (run row23860Orientation.signs 32 0x9630631063a961a9609770969176a1b597a576a5a1b4609490647153a543954391439043a56294a0ba90a690b9609460ba40a640a340957697a576a5a5439543a243a043904376a2a0726052a532753294a0a690a640a34071203210a3b973a5a543a243a043904365b2a072a53264b0a2b094a0ba40a3b9a0b9a072956294b0a2b092b0ba40a0b9a072b960ba40a243a372a07260527032b261426142532153a543a24365b2a372321042532153a243a37232107385b25342532153a243a372b2614261b3514351b0514051425021505310)) = box23860_21_gram104_run0 := by decide +kernel

private def box23860_21_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram104_run0.bind (run row23860Orientation.signs 32 0x9630631063a961a9609770969176a1b597a576a5a1b4609490647153a543954391439043a56294a0ba90a690b9609460ba40a640a340957697a576a5a5439543a243a043904376a2a0726052a532753294a0a690a640a34071203210a3b973a5a543a243a043904365b2a072a53264b0a2b094a0ba40a3b9a0b9a072956294b0a2b092b0ba40a0b9a072b960ba40a243a372))).map Grid.toRows)
private def box23860_21_gram104_run32 : Option (Grid 12) := box23860_21_gram104_run32Rows.map Grid.ofRows
private theorem box23860_21_gram104_run32_eq : (box23860_21_gram104_run0.bind (run row23860Orientation.signs 32 0x9630631063a961a9609770969176a1b597a576a5a1b4609490647153a543954391439043a56294a0ba90a690b9609460ba40a640a340957697a576a5a5439543a243a043904376a2a0726052a532753294a0a690a640a34071203210a3b973a5a543a243a043904365b2a072a53264b0a2b094a0ba40a3b9a0b9a072956294b0a2b092b0ba40a0b9a072b960ba40a243a372)) = box23860_21_gram104_run32 := by decide +kernel

private def box23860_21_gram104_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram104_run32.bind (run row23860Orientation.signs 32 0x9630631063a961a9609770969176a1b597a576a5a1b4609490647153a543954391439043a56294a0ba90a690b9609460ba40a640a340957697a576a5a5439543a243a043904376a2a0726052a532753294a0))).map Grid.toRows)
private def box23860_21_gram104_run64 : Option (Grid 12) := box23860_21_gram104_run64Rows.map Grid.ofRows
private theorem box23860_21_gram104_run64_eq : (box23860_21_gram104_run32.bind (run row23860Orientation.signs 32 0x9630631063a961a9609770969176a1b597a576a5a1b4609490647153a543954391439043a56294a0ba90a690b9609460ba40a640a340957697a576a5a5439543a243a043904376a2a0726052a532753294a0)) = box23860_21_gram104_run64 := by decide +kernel

private def box23860_21_gram104_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram104_run64.bind (run row23860Orientation.signs 9 0x9630631063a961a9609770969176a1b597a5))).map Grid.toRows)
private def box23860_21_gram104_run96 : Option (Grid 12) := box23860_21_gram104_run96Rows.map Grid.ofRows
private theorem box23860_21_gram104_run96_eq : (box23860_21_gram104_run64.bind (run row23860Orientation.signs 9 0x9630631063a961a9609770969176a1b597a5)) = box23860_21_gram104_run96 := by decide +kernel

private theorem box23860_21_gram104_run : box23860_21_gram102_right.bind (run row23860Orientation.signs 105 0x9630631063a961a9609770969176a1b597a576a5a1b4609490647153a543954391439043a56294a0ba90a690b9609460ba40a640a340957697a576a5a5439543a243a043904376a2a0726052a532753294a0a690a640a34071203210a3b973a5a543a243a043904365b2a072a53264b0a2b094a0ba40a3b9a0b9a072956294b0a2b092b0ba40a0b9a072b960ba40a243a372a07260527032b261426142532153a543a24365b2a372321042532153a243a37232107385b25342532153a243a372b2614261b3514351b0514051425021505310) = box23860_21_gram104_run96 :=
  run_from_eq row23860Orientation.signs 32 73 0x9630631063a961a9609770969176a1b597a576a5a1b4609490647153a543954391439043a56294a0ba90a690b9609460ba40a640a340957697a576a5a5439543a243a043904376a2a0726052a532753294a0a690a640a34071203210a3b973a5a543a243a043904365b2a072a53264b0a2b094a0ba40a3b9a0b9a072956294b0a2b092b0ba40a0b9a072b960ba40a243a372a07260527032b261426142532153a543a24365b2a372321042532153a243a37232107385b25342532153a243a372b2614261b3514351b0514051425021505310 box23860_21_gram104_run0_eq (run_from_eq row23860Orientation.signs 32 41 0x9630631063a961a9609770969176a1b597a576a5a1b4609490647153a543954391439043a56294a0ba90a690b9609460ba40a640a340957697a576a5a5439543a243a043904376a2a0726052a532753294a0a690a640a34071203210a3b973a5a543a243a043904365b2a072a53264b0a2b094a0ba40a3b9a0b9a072956294b0a2b092b0ba40a0b9a072b960ba40a243a372 box23860_21_gram104_run32_eq (run_from_eq row23860Orientation.signs 32 9 0x9630631063a961a9609770969176a1b597a576a5a1b4609490647153a543954391439043a56294a0ba90a690b9609460ba40a640a340957697a576a5a5439543a243a043904376a2a0726052a532753294a0 box23860_21_gram104_run64_eq (box23860_21_gram104_run96_eq)))

def box23860_21_gram104 : Tree 12 := .close 105 0x9630631063a961a9609770969176a1b597a576a5a1b4609490647153a543954391439043a56294a0ba90a690b9609460ba40a640a340957697a576a5a5439543a243a043904376a2a0726052a532753294a0a690a640a34071203210a3b973a5a543a243a043904365b2a072a53264b0a2b094a0ba40a3b9a0b9a072956294b0a2b092b0ba40a0b9a072b960ba40a243a372a07260527032b261426142532153a543a24365b2a372321042532153a243a37232107385b25342532153a243a372b2614261b3514351b0514051425021505310
private theorem box23860_21_gram104_checked : box23860_21_gram104.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram102_right = true :=
  Tree.checkToFrom_close_eq box23860_21_gram104_run (by decide +kernel)

def box23860_21_gram102 : Tree 12 := .split 14 0xa243a372426161b0321021b542532153b2614351405161b554b1b051 0 5 (197609677516302) box23860_21_gram103 box23860_21_gram104
private theorem box23860_21_gram102_checked : box23860_21_gram102.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram96_right = true :=
  Tree.checkToFrom_split_eq box23860_21_gram102_run box23860_21_gram102_left_eq box23860_21_gram102_right_eq box23860_21_gram103_checked box23860_21_gram104_checked

def box23860_21_gram96 : Tree 12 := .split 2 0x73855310 1 11 (125817798415108) box23860_21_gram97 box23860_21_gram102
private theorem box23860_21_gram96_checked : box23860_21_gram96.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram90_right = true :=
  Tree.checkToFrom_split_eq box23860_21_gram96_run box23860_21_gram96_left_eq box23860_21_gram96_right_eq box23860_21_gram97_checked box23860_21_gram102_checked

def box23860_21_gram90 : Tree 12 := .split 3 0x61b5654054b1 0 5 (187367676917831) box23860_21_gram91 box23860_21_gram96
theorem box23860_21_gram90_checked : box23860_21_gram90.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram89_left = true :=
  Tree.checkToFrom_split_eq box23860_21_gram90_run box23860_21_gram90_left_eq box23860_21_gram90_right_eq box23860_21_gram91_checked box23860_21_gram96_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
