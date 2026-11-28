module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19.Bounds

/-! # Gram checks for row 19941 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_19_gram116_run : box19941_19_gram115_left.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram115_left :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram115_left

private def box19941_19_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram115_left 0 0 3 11 (-133608413145817) false).map Grid.toRows)
private def box19941_19_gram116_left : Option (Grid 12) := box19941_19_gram116_leftRows.map Grid.ofRows
private theorem box19941_19_gram116_left_eq : splitChild? row19941Orientation.signs box19941_19_gram115_left 0 0 3 11 (-133608413145817) false = box19941_19_gram116_left := by decide +kernel

private def box19941_19_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram115_left 0 0 3 11 (-133608413145817) true).map Grid.toRows)
private def box19941_19_gram116_right : Option (Grid 12) := box19941_19_gram116_rightRows.map Grid.ofRows
private theorem box19941_19_gram116_right_eq : splitChild? row19941Orientation.signs box19941_19_gram115_left 0 0 3 11 (-133608413145817) true = box19941_19_gram116_right := by decide +kernel

private def box19941_19_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram116_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_19_gram117_run0 : Option (Grid 12) := box19941_19_gram117_run0Rows.map Grid.ofRows
private theorem box19941_19_gram117_run0_eq : (box19941_19_gram116_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_19_gram117_run0 := by decide +kernel

private theorem box19941_19_gram117_run : box19941_19_gram116_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_19_gram117_run0 :=
  box19941_19_gram117_run0_eq

def box19941_19_gram117 : Tree 12 := .close 1 0xb031
private theorem box19941_19_gram117_checked : box19941_19_gram117.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram116_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram117_run (by decide +kernel)

private def box19941_19_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram116_right.bind (run row19941Orientation.signs 4 0x7081817387b381b3))).map Grid.toRows)
private def box19941_19_gram118_run0 : Option (Grid 12) := box19941_19_gram118_run0Rows.map Grid.ofRows
private theorem box19941_19_gram118_run0_eq : (box19941_19_gram116_right.bind (run row19941Orientation.signs 4 0x7081817387b381b3)) = box19941_19_gram118_run0 := by decide +kernel

private theorem box19941_19_gram118_run : box19941_19_gram116_right.bind (run row19941Orientation.signs 4 0x7081817387b381b3) = box19941_19_gram118_run0 :=
  box19941_19_gram118_run0_eq

private def box19941_19_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram118_run0 0 0 1 11 (81242858479228) false).map Grid.toRows)
private def box19941_19_gram118_left : Option (Grid 12) := box19941_19_gram118_leftRows.map Grid.ofRows
private theorem box19941_19_gram118_left_eq : splitChild? row19941Orientation.signs box19941_19_gram118_run0 0 0 1 11 (81242858479228) false = box19941_19_gram118_left := by decide +kernel

private def box19941_19_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram118_run0 0 0 1 11 (81242858479228) true).map Grid.toRows)
private def box19941_19_gram118_right : Option (Grid 12) := box19941_19_gram118_rightRows.map Grid.ofRows
private theorem box19941_19_gram118_right_eq : splitChild? row19941Orientation.signs box19941_19_gram118_run0 0 0 1 11 (81242858479228) true = box19941_19_gram118_right := by decide +kernel

private def box19941_19_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram118_left.bind (run row19941Orientation.signs 15 0x63206052653250b16320b073605270b150b14351b07354b1b251b051b731))).map Grid.toRows)
private def box19941_19_gram119_run0 : Option (Grid 12) := box19941_19_gram119_run0Rows.map Grid.ofRows
private theorem box19941_19_gram119_run0_eq : (box19941_19_gram118_left.bind (run row19941Orientation.signs 15 0x63206052653250b16320b073605270b150b14351b07354b1b251b051b731)) = box19941_19_gram119_run0 := by decide +kernel

private theorem box19941_19_gram119_run : box19941_19_gram118_left.bind (run row19941Orientation.signs 15 0x63206052653250b16320b073605270b150b14351b07354b1b251b051b731) = box19941_19_gram119_run0 :=
  box19941_19_gram119_run0_eq

private def box19941_19_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram119_run0 0 0 4 11 (35337628032460) false).map Grid.toRows)
private def box19941_19_gram119_left : Option (Grid 12) := box19941_19_gram119_leftRows.map Grid.ofRows
private theorem box19941_19_gram119_left_eq : splitChild? row19941Orientation.signs box19941_19_gram119_run0 0 0 4 11 (35337628032460) false = box19941_19_gram119_left := by decide +kernel

private def box19941_19_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram119_run0 0 0 4 11 (35337628032460) true).map Grid.toRows)
private def box19941_19_gram119_right : Option (Grid 12) := box19941_19_gram119_rightRows.map Grid.ofRows
private theorem box19941_19_gram119_right_eq : splitChild? row19941Orientation.signs box19941_19_gram119_run0 0 0 4 11 (35337628032460) true = box19941_19_gram119_right := by decide +kernel

private def box19941_19_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram119_left.bind (run row19941Orientation.signs 32 0x809480a3906292b140b1b251b051a05184b0b980b94021303210b26560b491849084b054215390625062b680928660b4869482a3a253903184b064b0b6803210b6a786949384918480a3b0736052653250b1a671403184b064b0213063206120321043bab6a770b460b4a8b3b7a374a380a3b0732153a043605270b1b671a34153415041403164b043bab6a7a8b3b7a3b671a6714351a051a3414031612043baa2b5a5b4a1b454b1))).map Grid.toRows)
private def box19941_19_gram120_run0 : Option (Grid 12) := box19941_19_gram120_run0Rows.map Grid.ofRows
private theorem box19941_19_gram120_run0_eq : (box19941_19_gram119_left.bind (run row19941Orientation.signs 32 0x809480a3906292b140b1b251b051a05184b0b980b94021303210b26560b491849084b054215390625062b680928660b4869482a3a253903184b064b0b6803210b6a786949384918480a3b0736052653250b1a671403184b064b0213063206120321043bab6a770b460b4a8b3b7a374a380a3b0732153a043605270b1b671a34153415041403164b043bab6a7a8b3b7a3b671a6714351a051a3414031612043baa2b5a5b4a1b454b1)) = box19941_19_gram120_run0 := by decide +kernel

private def box19941_19_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram120_run0.bind (run row19941Orientation.signs 32 0x809480a3906292b140b1b251b051a05184b0b980b94021303210b26560b491849084b054215390625062b680928660b4869482a3a253903184b064b0b6803210b6a786949384918480a3b0736052653250b1a671403184b064b0213063206120321043bab6a770b4))).map Grid.toRows)
private def box19941_19_gram120_run32 : Option (Grid 12) := box19941_19_gram120_run32Rows.map Grid.ofRows
private theorem box19941_19_gram120_run32_eq : (box19941_19_gram120_run0.bind (run row19941Orientation.signs 32 0x809480a3906292b140b1b251b051a05184b0b980b94021303210b26560b491849084b054215390625062b680928660b4869482a3a253903184b064b0b6803210b6a786949384918480a3b0736052653250b1a671403184b064b0213063206120321043bab6a770b4)) = box19941_19_gram120_run32 := by decide +kernel

private def box19941_19_gram120_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram120_run32.bind (run row19941Orientation.signs 20 0x809480a3906292b140b1b251b051a05184b0b980b94021303210b26560b491849084b05421539062))).map Grid.toRows)
private def box19941_19_gram120_run64 : Option (Grid 12) := box19941_19_gram120_run64Rows.map Grid.ofRows
private theorem box19941_19_gram120_run64_eq : (box19941_19_gram120_run32.bind (run row19941Orientation.signs 20 0x809480a3906292b140b1b251b051a05184b0b980b94021303210b26560b491849084b05421539062)) = box19941_19_gram120_run64 := by decide +kernel

private theorem box19941_19_gram120_run : box19941_19_gram119_left.bind (run row19941Orientation.signs 84 0x809480a3906292b140b1b251b051a05184b0b980b94021303210b26560b491849084b054215390625062b680928660b4869482a3a253903184b064b0b6803210b6a786949384918480a3b0736052653250b1a671403184b064b0213063206120321043bab6a770b460b4a8b3b7a374a380a3b0732153a043605270b1b671a34153415041403164b043bab6a7a8b3b7a3b671a6714351a051a3414031612043baa2b5a5b4a1b454b1) = box19941_19_gram120_run64 :=
  run_from_eq row19941Orientation.signs 32 52 0x809480a3906292b140b1b251b051a05184b0b980b94021303210b26560b491849084b054215390625062b680928660b4869482a3a253903184b064b0b6803210b6a786949384918480a3b0736052653250b1a671403184b064b0213063206120321043bab6a770b460b4a8b3b7a374a380a3b0732153a043605270b1b671a34153415041403164b043bab6a7a8b3b7a3b671a6714351a051a3414031612043baa2b5a5b4a1b454b1 box19941_19_gram120_run0_eq (run_from_eq row19941Orientation.signs 32 20 0x809480a3906292b140b1b251b051a05184b0b980b94021303210b26560b491849084b054215390625062b680928660b4869482a3a253903184b064b0b6803210b6a786949384918480a3b0736052653250b1a671403184b064b0213063206120321043bab6a770b4 box19941_19_gram120_run32_eq (box19941_19_gram120_run64_eq))

def box19941_19_gram120 : Tree 12 := .close 84 0x809480a3906292b140b1b251b051a05184b0b980b94021303210b26560b491849084b054215390625062b680928660b4869482a3a253903184b064b0b6803210b6a786949384918480a3b0736052653250b1a671403184b064b0213063206120321043bab6a770b460b4a8b3b7a374a380a3b0732153a043605270b1b671a34153415041403164b043bab6a7a8b3b7a3b671a6714351a051a3414031612043baa2b5a5b4a1b454b1
private theorem box19941_19_gram120_checked : box19941_19_gram120.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram119_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram120_run (by decide +kernel)

private def box19941_19_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram119_right.bind (run row19941Orientation.signs 13 0x64b0b6a7b671a3416120a6534351a051a341a5b4a1b454b140b1))).map Grid.toRows)
private def box19941_19_gram121_run0 : Option (Grid 12) := box19941_19_gram121_run0Rows.map Grid.ofRows
private theorem box19941_19_gram121_run0_eq : (box19941_19_gram119_right.bind (run row19941Orientation.signs 13 0x64b0b6a7b671a3416120a6534351a051a341a5b4a1b454b140b1)) = box19941_19_gram121_run0 := by decide +kernel

private theorem box19941_19_gram121_run : box19941_19_gram119_right.bind (run row19941Orientation.signs 13 0x64b0b6a7b671a3416120a6534351a051a341a5b4a1b454b140b1) = box19941_19_gram121_run0 :=
  box19941_19_gram121_run0_eq

private def box19941_19_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram121_run0 0 0 3 11 (-124640097230061) false).map Grid.toRows)
private def box19941_19_gram121_left : Option (Grid 12) := box19941_19_gram121_leftRows.map Grid.ofRows
private theorem box19941_19_gram121_left_eq : splitChild? row19941Orientation.signs box19941_19_gram121_run0 0 0 3 11 (-124640097230061) false = box19941_19_gram121_left := by decide +kernel

private def box19941_19_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram121_run0 0 0 3 11 (-124640097230061) true).map Grid.toRows)
private def box19941_19_gram121_right : Option (Grid 12) := box19941_19_gram121_rightRows.map Grid.ofRows
private theorem box19941_19_gram121_right_eq : splitChild? row19941Orientation.signs box19941_19_gram121_run0 0 0 3 11 (-124640097230061) true = box19941_19_gram121_right := by decide +kernel

private def box19941_19_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram121_left.bind (run row19941Orientation.signs 32 0x8094906292719761726184b0618061b460b48694918480a39781b671a051903184b064b06120b6a7a0b49184a8b380a371838173605250b140b1a34184b0a630a0b460b4a8b387b381b3b07343b170b1b671b731b031))).map Grid.toRows)
private def box19941_19_gram122_run0 : Option (Grid 12) := box19941_19_gram122_run0Rows.map Grid.ofRows
private theorem box19941_19_gram122_run0_eq : (box19941_19_gram121_left.bind (run row19941Orientation.signs 32 0x8094906292719761726184b0618061b460b48694918480a39781b671a051903184b064b06120b6a7a0b49184a8b380a371838173605250b140b1a34184b0a630a0b460b4a8b387b381b3b07343b170b1b671b731b031)) = box19941_19_gram122_run0 := by decide +kernel

private def box19941_19_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram122_run0.bind (run row19941Orientation.signs 11 0x8094906292719761726184b0618061b460b486949184))).map Grid.toRows)
private def box19941_19_gram122_run32 : Option (Grid 12) := box19941_19_gram122_run32Rows.map Grid.ofRows
private theorem box19941_19_gram122_run32_eq : (box19941_19_gram122_run0.bind (run row19941Orientation.signs 11 0x8094906292719761726184b0618061b460b486949184)) = box19941_19_gram122_run32 := by decide +kernel

private theorem box19941_19_gram122_run : box19941_19_gram121_left.bind (run row19941Orientation.signs 43 0x8094906292719761726184b0618061b460b48694918480a39781b671a051903184b064b06120b6a7a0b49184a8b380a371838173605250b140b1a34184b0a630a0b460b4a8b387b381b3b07343b170b1b671b731b031) = box19941_19_gram122_run32 :=
  run_from_eq row19941Orientation.signs 32 11 0x8094906292719761726184b0618061b460b48694918480a39781b671a051903184b064b06120b6a7a0b49184a8b380a371838173605250b140b1a34184b0a630a0b460b4a8b387b381b3b07343b170b1b671b731b031 box19941_19_gram122_run0_eq (box19941_19_gram122_run32_eq)

def box19941_19_gram122 : Tree 12 := .close 43 0x8094906292719761726184b0618061b460b48694918480a39781b671a051903184b064b06120b6a7a0b49184a8b380a371838173605250b140b1a34184b0a630a0b460b4a8b387b381b3b07343b170b1b671b731b031
private theorem box19941_19_gram122_checked : box19941_19_gram122.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram121_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram122_run (by decide +kernel)

private def box19941_19_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram121_right.bind (run row19941Orientation.signs 32 0x809480a3a0639062a3414031a8b084b063b043b0928660b4869482a380a3a263a253a6b1b051a05184b064b063b061b0b630b6a761b460b4b054506260526351b680a6306520612060b4869484b064b0b680b6a7869480a3a05184b064b0a6306320b6a7a0b460b480a36052653250b140b1a6306320a0b460b4b073605250b1b671403164b0612043ba60b4a8b370b3b073))).map Grid.toRows)
private def box19941_19_gram123_run0 : Option (Grid 12) := box19941_19_gram123_run0Rows.map Grid.ofRows
private theorem box19941_19_gram123_run0_eq : (box19941_19_gram121_right.bind (run row19941Orientation.signs 32 0x809480a3a0639062a3414031a8b084b063b043b0928660b4869482a380a3a263a253a6b1b051a05184b064b063b061b0b630b6a761b460b4b054506260526351b680a6306520612060b4869484b064b0b680b6a7869480a3a05184b064b0a6306320b6a7a0b460b480a36052653250b140b1a6306320a0b460b4b073605250b1b671403164b0612043ba60b4a8b370b3b073)) = box19941_19_gram123_run0 := by decide +kernel

private def box19941_19_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram123_run0.bind (run row19941Orientation.signs 32 0x809480a3a0639062a3414031a8b084b063b043b0928660b4869482a380a3a263a253a6b1b051a05184b064b063b061b0b630b6a761b460b4b054506260526351b680a6306520612060b4869484b064b0b680))).map Grid.toRows)
private def box19941_19_gram123_run32 : Option (Grid 12) := box19941_19_gram123_run32Rows.map Grid.ofRows
private theorem box19941_19_gram123_run32_eq : (box19941_19_gram123_run0.bind (run row19941Orientation.signs 32 0x809480a3a0639062a3414031a8b084b063b043b0928660b4869482a380a3a263a253a6b1b051a05184b064b063b061b0b630b6a761b460b4b054506260526351b680a6306520612060b4869484b064b0b680)) = box19941_19_gram123_run32 := by decide +kernel

private def box19941_19_gram123_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram123_run32.bind (run row19941Orientation.signs 9 0x809480a3a0639062a3414031a8b084b063b0))).map Grid.toRows)
private def box19941_19_gram123_run64 : Option (Grid 12) := box19941_19_gram123_run64Rows.map Grid.ofRows
private theorem box19941_19_gram123_run64_eq : (box19941_19_gram123_run32.bind (run row19941Orientation.signs 9 0x809480a3a0639062a3414031a8b084b063b0)) = box19941_19_gram123_run64 := by decide +kernel

private theorem box19941_19_gram123_run : box19941_19_gram121_right.bind (run row19941Orientation.signs 73 0x809480a3a0639062a3414031a8b084b063b043b0928660b4869482a380a3a263a253a6b1b051a05184b064b063b061b0b630b6a761b460b4b054506260526351b680a6306520612060b4869484b064b0b680b6a7869480a3a05184b064b0a6306320b6a7a0b460b480a36052653250b140b1a6306320a0b460b4b073605250b1b671403164b0612043ba60b4a8b370b3b073) = box19941_19_gram123_run64 :=
  run_from_eq row19941Orientation.signs 32 41 0x809480a3a0639062a3414031a8b084b063b043b0928660b4869482a380a3a263a253a6b1b051a05184b064b063b061b0b630b6a761b460b4b054506260526351b680a6306520612060b4869484b064b0b680b6a7869480a3a05184b064b0a6306320b6a7a0b460b480a36052653250b140b1a6306320a0b460b4b073605250b1b671403164b0612043ba60b4a8b370b3b073 box19941_19_gram123_run0_eq (run_from_eq row19941Orientation.signs 32 9 0x809480a3a0639062a3414031a8b084b063b043b0928660b4869482a380a3a263a253a6b1b051a05184b064b063b061b0b630b6a761b460b4b054506260526351b680a6306520612060b4869484b064b0b680 box19941_19_gram123_run32_eq (box19941_19_gram123_run64_eq))

def box19941_19_gram123 : Tree 12 := .close 73 0x809480a3a0639062a3414031a8b084b063b043b0928660b4869482a380a3a263a253a6b1b051a05184b064b063b061b0b630b6a761b460b4b054506260526351b680a6306520612060b4869484b064b0b680b6a7869480a3a05184b064b0a6306320b6a7a0b460b480a36052653250b140b1a6306320a0b460b4b073605250b1b671403164b0612043ba60b4a8b370b3b073
private theorem box19941_19_gram123_checked : box19941_19_gram123.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram121_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram123_run (by decide +kernel)

def box19941_19_gram121 : Tree 12 := .split 13 0x64b0b6a7b671a3416120a6534351a051a341a5b4a1b454b140b1 3 11 (-124640097230061) box19941_19_gram122 box19941_19_gram123
private theorem box19941_19_gram121_checked : box19941_19_gram121.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram119_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram121_run box19941_19_gram121_left_eq box19941_19_gram121_right_eq box19941_19_gram122_checked box19941_19_gram123_checked

def box19941_19_gram119 : Tree 12 := .split 15 0x63206052653250b16320b073605270b150b14351b07354b1b251b051b731 4 11 (35337628032460) box19941_19_gram120 box19941_19_gram121
private theorem box19941_19_gram119_checked : box19941_19_gram119.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram118_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram119_run box19941_19_gram119_left_eq box19941_19_gram119_right_eq box19941_19_gram120_checked box19941_19_gram121_checked

private def box19941_19_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram118_right.bind (run row19941Orientation.signs 18 0x63206052653250b16320a8b3a1b3b073605250b17081a341a1b481b3b07343b1b051b731))).map Grid.toRows)
private def box19941_19_gram124_run0 : Option (Grid 12) := box19941_19_gram124_run0Rows.map Grid.ofRows
private theorem box19941_19_gram124_run0_eq : (box19941_19_gram118_right.bind (run row19941Orientation.signs 18 0x63206052653250b16320a8b3a1b3b073605250b17081a341a1b481b3b07343b1b051b731)) = box19941_19_gram124_run0 := by decide +kernel

private theorem box19941_19_gram124_run : box19941_19_gram118_right.bind (run row19941Orientation.signs 18 0x63206052653250b16320a8b3a1b3b073605250b17081a341a1b481b3b07343b1b051b731) = box19941_19_gram124_run0 :=
  box19941_19_gram124_run0_eq

private def box19941_19_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram124_run0 0 0 4 11 (35337628032460) false).map Grid.toRows)
private def box19941_19_gram124_left : Option (Grid 12) := box19941_19_gram124_leftRows.map Grid.ofRows
private theorem box19941_19_gram124_left_eq : splitChild? row19941Orientation.signs box19941_19_gram124_run0 0 0 4 11 (35337628032460) false = box19941_19_gram124_left := by decide +kernel

private def box19941_19_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram124_run0 0 0 4 11 (35337628032460) true).map Grid.toRows)
private def box19941_19_gram124_right : Option (Grid 12) := box19941_19_gram124_rightRows.map Grid.ofRows
private theorem box19941_19_gram124_right_eq : splitChild? row19941Orientation.signs box19941_19_gram124_run0 0 0 4 11 (35337628032460) true = box19941_19_gram124_right := by decide +kernel

private def box19941_19_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram124_left.bind (run row19941Orientation.signs 32 0x906260529081927197619041504165314031618043ba86a763a761b460b491a4a974b674a1b381b3b7a397a387a374a381a371a3b0a380a3a0436052b341a3415041a031403164b074ba43bab6a7a9b4a3b4a1b454b143b1b671a6716120))).map Grid.toRows)
private def box19941_19_gram125_run0 : Option (Grid 12) := box19941_19_gram125_run0Rows.map Grid.ofRows
private theorem box19941_19_gram125_run0_eq : (box19941_19_gram124_left.bind (run row19941Orientation.signs 32 0x906260529081927197619041504165314031618043ba86a763a761b460b491a4a974b674a1b381b3b7a397a387a374a381a371a3b0a380a3a0436052b341a3415041a031403164b074ba43bab6a7a9b4a3b4a1b454b143b1b671a6716120)) = box19941_19_gram125_run0 := by decide +kernel

private def box19941_19_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram125_run0.bind (run row19941Orientation.signs 15 0x906260529081927197619041504165314031618043ba86a763a761b460b4))).map Grid.toRows)
private def box19941_19_gram125_run32 : Option (Grid 12) := box19941_19_gram125_run32Rows.map Grid.ofRows
private theorem box19941_19_gram125_run32_eq : (box19941_19_gram125_run0.bind (run row19941Orientation.signs 15 0x906260529081927197619041504165314031618043ba86a763a761b460b4)) = box19941_19_gram125_run32 := by decide +kernel

private theorem box19941_19_gram125_run : box19941_19_gram124_left.bind (run row19941Orientation.signs 47 0x906260529081927197619041504165314031618043ba86a763a761b460b491a4a974b674a1b381b3b7a397a387a374a381a371a3b0a380a3a0436052b341a3415041a031403164b074ba43bab6a7a9b4a3b4a1b454b143b1b671a6716120) = box19941_19_gram125_run32 :=
  run_from_eq row19941Orientation.signs 32 15 0x906260529081927197619041504165314031618043ba86a763a761b460b491a4a974b674a1b381b3b7a397a387a374a381a371a3b0a380a3a0436052b341a3415041a031403164b074ba43bab6a7a9b4a3b4a1b454b143b1b671a6716120 box19941_19_gram125_run0_eq (box19941_19_gram125_run32_eq)

def box19941_19_gram125 : Tree 12 := .close 47 0x906260529081927197619041504165314031618043ba86a763a761b460b491a4a974b674a1b381b3b7a397a387a374a381a371a3b0a380a3a0436052b341a3415041a031403164b074ba43bab6a7a9b4a3b4a1b454b143b1b671a6716120
private theorem box19941_19_gram125_checked : box19941_19_gram125.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram124_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram125_run (by decide +kernel)

private def box19941_19_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram124_right.bind (run row19941Orientation.signs 32 0x8094906292719761618061b460b48694918481b380a38173605250b19781b341904184b064b043bab6a7a0b49184a8b387b381b380a3b073a653b671a051b341a3414031612043baa5b4a1b454b184b0))).map Grid.toRows)
private def box19941_19_gram126_run0 : Option (Grid 12) := box19941_19_gram126_run0Rows.map Grid.ofRows
private theorem box19941_19_gram126_run0_eq : (box19941_19_gram124_right.bind (run row19941Orientation.signs 32 0x8094906292719761618061b460b48694918481b380a38173605250b19781b341904184b064b043bab6a7a0b49184a8b387b381b380a3b073a653b671a051b341a3414031612043baa5b4a1b454b184b0)) = box19941_19_gram126_run0 := by decide +kernel

private def box19941_19_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram126_run0.bind (run row19941Orientation.signs 8 0x8094906292719761618061b460b48694))).map Grid.toRows)
private def box19941_19_gram126_run32 : Option (Grid 12) := box19941_19_gram126_run32Rows.map Grid.ofRows
private theorem box19941_19_gram126_run32_eq : (box19941_19_gram126_run0.bind (run row19941Orientation.signs 8 0x8094906292719761618061b460b48694)) = box19941_19_gram126_run32 := by decide +kernel

private theorem box19941_19_gram126_run : box19941_19_gram124_right.bind (run row19941Orientation.signs 40 0x8094906292719761618061b460b48694918481b380a38173605250b19781b341904184b064b043bab6a7a0b49184a8b387b381b380a3b073a653b671a051b341a3414031612043baa5b4a1b454b184b0) = box19941_19_gram126_run32 :=
  run_from_eq row19941Orientation.signs 32 8 0x8094906292719761618061b460b48694918481b380a38173605250b19781b341904184b064b043bab6a7a0b49184a8b387b381b380a3b073a653b671a051b341a3414031612043baa5b4a1b454b184b0 box19941_19_gram126_run0_eq (box19941_19_gram126_run32_eq)

def box19941_19_gram126 : Tree 12 := .close 40 0x8094906292719761618061b460b48694918481b380a38173605250b19781b341904184b064b043bab6a7a0b49184a8b387b381b380a3b073a653b671a051b341a3414031612043baa5b4a1b454b184b0
private theorem box19941_19_gram126_checked : box19941_19_gram126.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram124_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram126_run (by decide +kernel)

def box19941_19_gram124 : Tree 12 := .split 18 0x63206052653250b16320a8b3a1b3b073605250b17081a341a1b481b3b07343b1b051b731 4 11 (35337628032460) box19941_19_gram125 box19941_19_gram126
private theorem box19941_19_gram124_checked : box19941_19_gram124.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram118_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram124_run box19941_19_gram124_left_eq box19941_19_gram124_right_eq box19941_19_gram125_checked box19941_19_gram126_checked

def box19941_19_gram118 : Tree 12 := .split 4 0x7081817387b381b3 1 11 (81242858479228) box19941_19_gram119 box19941_19_gram124
private theorem box19941_19_gram118_checked : box19941_19_gram118.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram116_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram118_run box19941_19_gram118_left_eq box19941_19_gram118_right_eq box19941_19_gram119_checked box19941_19_gram124_checked

def box19941_19_gram116 : Tree 12 := .split 0 0x0 3 11 (-133608413145817) box19941_19_gram117 box19941_19_gram118
theorem box19941_19_gram116_checked : box19941_19_gram116.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram115_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram116_run box19941_19_gram116_left_eq box19941_19_gram116_right_eq box19941_19_gram117_checked box19941_19_gram118_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
