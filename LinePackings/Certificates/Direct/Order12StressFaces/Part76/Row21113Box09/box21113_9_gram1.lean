module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21113Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21113Box09.Bounds

/-! # Gram checks for row 21113 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21113_9_gram1_run : box21113_9_gram0_left.bind (run row21113Orientation.signs 0 0x0) = box21113_9_gram0_left :=
  run_from_zero row21113Orientation.signs 0 box21113_9_gram0_left

private def box21113_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21113Orientation.signs box21113_9_gram0_left 0 0 1 2 (72483440194336) false).map Grid.toRows)
private def box21113_9_gram1_left : Option (Grid 12) := box21113_9_gram1_leftRows.map Grid.ofRows
private theorem box21113_9_gram1_left_eq : splitChild? row21113Orientation.signs box21113_9_gram0_left 0 0 1 2 (72483440194336) false = box21113_9_gram1_left := by decide +kernel

private def box21113_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21113Orientation.signs box21113_9_gram0_left 0 0 1 2 (72483440194336) true).map Grid.toRows)
private def box21113_9_gram1_right : Option (Grid 12) := box21113_9_gram1_rightRows.map Grid.ofRows
private theorem box21113_9_gram1_right_eq : splitChild? row21113Orientation.signs box21113_9_gram0_left 0 0 1 2 (72483440194336) true = box21113_9_gram1_right := by decide +kernel

private def box21113_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_9_gram1_left.bind (run row21113Orientation.signs 2 0x10323251))).map Grid.toRows)
private def box21113_9_gram2_run0 : Option (Grid 12) := box21113_9_gram2_run0Rows.map Grid.ofRows
private theorem box21113_9_gram2_run0_eq : (box21113_9_gram1_left.bind (run row21113Orientation.signs 2 0x10323251)) = box21113_9_gram2_run0 := by decide +kernel

private theorem box21113_9_gram2_run : box21113_9_gram1_left.bind (run row21113Orientation.signs 2 0x10323251) = box21113_9_gram2_run0 :=
  box21113_9_gram2_run0_eq

def box21113_9_gram2 : Tree 12 := .close 2 0x10323251
private theorem box21113_9_gram2_checked : box21113_9_gram2.checkToFrom row21113Orientation.signs (fun _ => false) box21113_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box21113_9_gram2_run (by decide +kernel)

private def box21113_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_9_gram1_right.bind (run row21113Orientation.signs 22 0xb1a5a152605265216140a2b56052b261b2516543634061406052652165437032614054105321502163403210))).map Grid.toRows)
private def box21113_9_gram3_run0 : Option (Grid 12) := box21113_9_gram3_run0Rows.map Grid.ofRows
private theorem box21113_9_gram3_run0_eq : (box21113_9_gram1_right.bind (run row21113Orientation.signs 22 0xb1a5a152605265216140a2b56052b261b2516543634061406052652165437032614054105321502163403210)) = box21113_9_gram3_run0 := by decide +kernel

private theorem box21113_9_gram3_run : box21113_9_gram1_right.bind (run row21113Orientation.signs 22 0xb1a5a152605265216140a2b56052b261b2516543634061406052652165437032614054105321502163403210) = box21113_9_gram3_run0 :=
  box21113_9_gram3_run0_eq

private def box21113_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21113Orientation.signs box21113_9_gram3_run0 0 0 1 2 (79948744112818) false).map Grid.toRows)
private def box21113_9_gram3_left : Option (Grid 12) := box21113_9_gram3_leftRows.map Grid.ofRows
private theorem box21113_9_gram3_left_eq : splitChild? row21113Orientation.signs box21113_9_gram3_run0 0 0 1 2 (79948744112818) false = box21113_9_gram3_left := by decide +kernel

private def box21113_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21113Orientation.signs box21113_9_gram3_run0 0 0 1 2 (79948744112818) true).map Grid.toRows)
private def box21113_9_gram3_right : Option (Grid 12) := box21113_9_gram3_rightRows.map Grid.ofRows
private theorem box21113_9_gram3_right_eq : splitChild? row21113Orientation.signs box21113_9_gram3_run0 0 0 1 2 (79948744112818) true = box21113_9_gram3_right := by decide +kernel

private def box21113_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_9_gram3_left.bind (run row21113Orientation.signs 32 0x21b88297985495a392a3a3b2b3828462813286b182b1b261b2519540614082979087a2b585b480b4807498549354705495a392a384538043b1526052754284328132b261b251b041a321b460614074a98297a4b5a2b5a1b585b49854935495a392a38453654363a2b152b0526052a732b261b251b041a321b46063406140a6b5a2b5a1b585b4935495a384536543a3b263a2b352b152b0526052b261b251b460634061405410a6b5a2b5935495a36543a3b2b3526352b152b05260526542b261b2515431423165217421a32173215321502163406140712042103210))).map Grid.toRows)
private def box21113_9_gram4_run0 : Option (Grid 12) := box21113_9_gram4_run0Rows.map Grid.ofRows
private theorem box21113_9_gram4_run0_eq : (box21113_9_gram3_left.bind (run row21113Orientation.signs 32 0x21b88297985495a392a3a3b2b3828462813286b182b1b261b2519540614082979087a2b585b480b4807498549354705495a392a384538043b1526052754284328132b261b251b041a321b460614074a98297a4b5a2b5a1b585b49854935495a392a38453654363a2b152b0526052a732b261b251b041a321b46063406140a6b5a2b5a1b585b4935495a384536543a3b263a2b352b152b0526052b261b251b460634061405410a6b5a2b5935495a36543a3b2b3526352b152b05260526542b261b2515431423165217421a32173215321502163406140712042103210)) = box21113_9_gram4_run0 := by decide +kernel

private def box21113_9_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_9_gram4_run0.bind (run row21113Orientation.signs 32 0x21b88297985495a392a3a3b2b3828462813286b182b1b261b2519540614082979087a2b585b480b4807498549354705495a392a384538043b1526052754284328132b261b251b041a321b460614074a98297a4b5a2b5a1b585b49854935495a392a38453654363a2b152b0526052a732b261b251b041a321b46063406140a6b5a2b5a1b585b4935495a384536543a3b263a2b352b152b0526052b261))).map Grid.toRows)
private def box21113_9_gram4_run32 : Option (Grid 12) := box21113_9_gram4_run32Rows.map Grid.ofRows
private theorem box21113_9_gram4_run32_eq : (box21113_9_gram4_run0.bind (run row21113Orientation.signs 32 0x21b88297985495a392a3a3b2b3828462813286b182b1b261b2519540614082979087a2b585b480b4807498549354705495a392a384538043b1526052754284328132b261b251b041a321b460614074a98297a4b5a2b5a1b585b49854935495a392a38453654363a2b152b0526052a732b261b251b041a321b46063406140a6b5a2b5a1b585b4935495a384536543a3b263a2b352b152b0526052b261)) = box21113_9_gram4_run32 := by decide +kernel

private def box21113_9_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_9_gram4_run32.bind (run row21113Orientation.signs 32 0x21b88297985495a392a3a3b2b3828462813286b182b1b261b2519540614082979087a2b585b480b4807498549354705495a392a384538043b1526052754284328132b261b251b041a321b460614074a98297a4b5a2b5a1b585b49854))).map Grid.toRows)
private def box21113_9_gram4_run64 : Option (Grid 12) := box21113_9_gram4_run64Rows.map Grid.ofRows
private theorem box21113_9_gram4_run64_eq : (box21113_9_gram4_run32.bind (run row21113Orientation.signs 32 0x21b88297985495a392a3a3b2b3828462813286b182b1b261b2519540614082979087a2b585b480b4807498549354705495a392a384538043b1526052754284328132b261b251b041a321b460614074a98297a4b5a2b5a1b585b49854)) = box21113_9_gram4_run64 := by decide +kernel

private def box21113_9_gram4_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_9_gram4_run64.bind (run row21113Orientation.signs 14 0x21b88297985495a392a3a3b2b3828462813286b182b1b261b2519540))).map Grid.toRows)
private def box21113_9_gram4_run96 : Option (Grid 12) := box21113_9_gram4_run96Rows.map Grid.ofRows
private theorem box21113_9_gram4_run96_eq : (box21113_9_gram4_run64.bind (run row21113Orientation.signs 14 0x21b88297985495a392a3a3b2b3828462813286b182b1b261b2519540)) = box21113_9_gram4_run96 := by decide +kernel

private theorem box21113_9_gram4_run : box21113_9_gram3_left.bind (run row21113Orientation.signs 110 0x21b88297985495a392a3a3b2b3828462813286b182b1b261b2519540614082979087a2b585b480b4807498549354705495a392a384538043b1526052754284328132b261b251b041a321b460614074a98297a4b5a2b5a1b585b49854935495a392a38453654363a2b152b0526052a732b261b251b041a321b46063406140a6b5a2b5a1b585b4935495a384536543a3b263a2b352b152b0526052b261b251b460634061405410a6b5a2b5935495a36543a3b2b3526352b152b05260526542b261b2515431423165217421a32173215321502163406140712042103210) = box21113_9_gram4_run96 :=
  run_from_eq row21113Orientation.signs 32 78 0x21b88297985495a392a3a3b2b3828462813286b182b1b261b2519540614082979087a2b585b480b4807498549354705495a392a384538043b1526052754284328132b261b251b041a321b460614074a98297a4b5a2b5a1b585b49854935495a392a38453654363a2b152b0526052a732b261b251b041a321b46063406140a6b5a2b5a1b585b4935495a384536543a3b263a2b352b152b0526052b261b251b460634061405410a6b5a2b5935495a36543a3b2b3526352b152b05260526542b261b2515431423165217421a32173215321502163406140712042103210 box21113_9_gram4_run0_eq (run_from_eq row21113Orientation.signs 32 46 0x21b88297985495a392a3a3b2b3828462813286b182b1b261b2519540614082979087a2b585b480b4807498549354705495a392a384538043b1526052754284328132b261b251b041a321b460614074a98297a4b5a2b5a1b585b49854935495a392a38453654363a2b152b0526052a732b261b251b041a321b46063406140a6b5a2b5a1b585b4935495a384536543a3b263a2b352b152b0526052b261 box21113_9_gram4_run32_eq (run_from_eq row21113Orientation.signs 32 14 0x21b88297985495a392a3a3b2b3828462813286b182b1b261b2519540614082979087a2b585b480b4807498549354705495a392a384538043b1526052754284328132b261b251b041a321b460614074a98297a4b5a2b5a1b585b49854 box21113_9_gram4_run64_eq (box21113_9_gram4_run96_eq)))

def box21113_9_gram4 : Tree 12 := .close 110 0x21b88297985495a392a3a3b2b3828462813286b182b1b261b2519540614082979087a2b585b480b4807498549354705495a392a384538043b1526052754284328132b261b251b041a321b460614074a98297a4b5a2b5a1b585b49854935495a392a38453654363a2b152b0526052a732b261b251b041a321b46063406140a6b5a2b5a1b585b4935495a384536543a3b263a2b352b152b0526052b261b251b460634061405410a6b5a2b5935495a36543a3b2b3526352b152b05260526542b261b2515431423165217421a32173215321502163406140712042103210
private theorem box21113_9_gram4_checked : box21113_9_gram4.checkToFrom row21113Orientation.signs (fun _ => false) box21113_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box21113_9_gram4_run (by decide +kernel)

private def box21113_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_9_gram3_right.bind (run row21113Orientation.signs 20 0x7453a3b2b352b1527032b261b2516140a6b57385605265426521a321732153215021712042103210))).map Grid.toRows)
private def box21113_9_gram5_run0 : Option (Grid 12) := box21113_9_gram5_run0Rows.map Grid.ofRows
private theorem box21113_9_gram5_run0_eq : (box21113_9_gram3_right.bind (run row21113Orientation.signs 20 0x7453a3b2b352b1527032b261b2516140a6b57385605265426521a321732153215021712042103210)) = box21113_9_gram5_run0 := by decide +kernel

private theorem box21113_9_gram5_run : box21113_9_gram3_right.bind (run row21113Orientation.signs 20 0x7453a3b2b352b1527032b261b2516140a6b57385605265426521a321732153215021712042103210) = box21113_9_gram5_run0 :=
  box21113_9_gram5_run0_eq

private def box21113_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21113Orientation.signs box21113_9_gram5_run0 0 0 1 2 (83681396072059) false).map Grid.toRows)
private def box21113_9_gram5_left : Option (Grid 12) := box21113_9_gram5_leftRows.map Grid.ofRows
private theorem box21113_9_gram5_left_eq : splitChild? row21113Orientation.signs box21113_9_gram5_run0 0 0 1 2 (83681396072059) false = box21113_9_gram5_left := by decide +kernel

private def box21113_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21113Orientation.signs box21113_9_gram5_run0 0 0 1 2 (83681396072059) true).map Grid.toRows)
private def box21113_9_gram5_right : Option (Grid 12) := box21113_9_gram5_rightRows.map Grid.ofRows
private theorem box21113_9_gram5_right_eq : splitChild? row21113Orientation.signs box21113_9_gram5_run0 0 0 1 2 (83681396072059) true = box21113_9_gram5_right := by decide +kernel

private def box21113_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_9_gram5_left.bind (run row21113Orientation.signs 32 0x73b873647453b761b32176407540614074a9a4b56052a7327132b2616521b460634061405410a2b5b05260526542b261b251423176216521a321732153215021712042103210))).map Grid.toRows)
private def box21113_9_gram6_run0 : Option (Grid 12) := box21113_9_gram6_run0Rows.map Grid.ofRows
private theorem box21113_9_gram6_run0_eq : (box21113_9_gram5_left.bind (run row21113Orientation.signs 32 0x73b873647453b761b32176407540614074a9a4b56052a7327132b2616521b460634061405410a2b5b05260526542b261b251423176216521a321732153215021712042103210)) = box21113_9_gram6_run0 := by decide +kernel

private def box21113_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_9_gram6_run0.bind (run row21113Orientation.signs 3 0x73b873647453))).map Grid.toRows)
private def box21113_9_gram6_run32 : Option (Grid 12) := box21113_9_gram6_run32Rows.map Grid.ofRows
private theorem box21113_9_gram6_run32_eq : (box21113_9_gram6_run0.bind (run row21113Orientation.signs 3 0x73b873647453)) = box21113_9_gram6_run32 := by decide +kernel

private theorem box21113_9_gram6_run : box21113_9_gram5_left.bind (run row21113Orientation.signs 35 0x73b873647453b761b32176407540614074a9a4b56052a7327132b2616521b460634061405410a2b5b05260526542b261b251423176216521a321732153215021712042103210) = box21113_9_gram6_run32 :=
  run_from_eq row21113Orientation.signs 32 3 0x73b873647453b761b32176407540614074a9a4b56052a7327132b2616521b460634061405410a2b5b05260526542b261b251423176216521a321732153215021712042103210 box21113_9_gram6_run0_eq (box21113_9_gram6_run32_eq)

def box21113_9_gram6 : Tree 12 := .close 35 0x73b873647453b761b32176407540614074a9a4b56052a7327132b2616521b460634061405410a2b5b05260526542b261b251423176216521a321732153215021712042103210
private theorem box21113_9_gram6_checked : box21113_9_gram6.checkToFrom row21113Orientation.signs (fun _ => false) box21113_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box21113_9_gram6_run (by decide +kernel)

private def box21113_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_9_gram5_right.bind (run row21113Orientation.signs 32 0xb09696b5b9a5b0849674957490748074905495a37453b02176407540734074a9a4b5935495a38453a3b29072b352b15260527042a732b261b25176216521b4606140541074a9a2b5935495a3a3b2a462b352b152b05260526542a732b251543142316521a321732153215021712042103210))).map Grid.toRows)
private def box21113_9_gram7_run0 : Option (Grid 12) := box21113_9_gram7_run0Rows.map Grid.ofRows
private theorem box21113_9_gram7_run0_eq : (box21113_9_gram5_right.bind (run row21113Orientation.signs 32 0xb09696b5b9a5b0849674957490748074905495a37453b02176407540734074a9a4b5935495a38453a3b29072b352b15260527042a732b261b25176216521b4606140541074a9a2b5935495a3a3b2a462b352b152b05260526542a732b251543142316521a321732153215021712042103210)) = box21113_9_gram7_run0 := by decide +kernel

private def box21113_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_9_gram7_run0.bind (run row21113Orientation.signs 25 0xb09696b5b9a5b0849674957490748074905495a37453b02176407540734074a9a4b5935495a38453a3b29072b352b1526052))).map Grid.toRows)
private def box21113_9_gram7_run32 : Option (Grid 12) := box21113_9_gram7_run32Rows.map Grid.ofRows
private theorem box21113_9_gram7_run32_eq : (box21113_9_gram7_run0.bind (run row21113Orientation.signs 25 0xb09696b5b9a5b0849674957490748074905495a37453b02176407540734074a9a4b5935495a38453a3b29072b352b1526052)) = box21113_9_gram7_run32 := by decide +kernel

private theorem box21113_9_gram7_run : box21113_9_gram5_right.bind (run row21113Orientation.signs 57 0xb09696b5b9a5b0849674957490748074905495a37453b02176407540734074a9a4b5935495a38453a3b29072b352b15260527042a732b261b25176216521b4606140541074a9a2b5935495a3a3b2a462b352b152b05260526542a732b251543142316521a321732153215021712042103210) = box21113_9_gram7_run32 :=
  run_from_eq row21113Orientation.signs 32 25 0xb09696b5b9a5b0849674957490748074905495a37453b02176407540734074a9a4b5935495a38453a3b29072b352b15260527042a732b261b25176216521b4606140541074a9a2b5935495a3a3b2a462b352b152b05260526542a732b251543142316521a321732153215021712042103210 box21113_9_gram7_run0_eq (box21113_9_gram7_run32_eq)

def box21113_9_gram7 : Tree 12 := .close 57 0xb09696b5b9a5b0849674957490748074905495a37453b02176407540734074a9a4b5935495a38453a3b29072b352b15260527042a732b261b25176216521b4606140541074a9a2b5935495a3a3b2a462b352b152b05260526542a732b251543142316521a321732153215021712042103210
private theorem box21113_9_gram7_checked : box21113_9_gram7.checkToFrom row21113Orientation.signs (fun _ => false) box21113_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box21113_9_gram7_run (by decide +kernel)

def box21113_9_gram5 : Tree 12 := .split 20 0x7453a3b2b352b1527032b261b2516140a6b57385605265426521a321732153215021712042103210 1 2 (83681396072059) box21113_9_gram6 box21113_9_gram7
private theorem box21113_9_gram5_checked : box21113_9_gram5.checkToFrom row21113Orientation.signs (fun _ => false) box21113_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box21113_9_gram5_run box21113_9_gram5_left_eq box21113_9_gram5_right_eq box21113_9_gram6_checked box21113_9_gram7_checked

def box21113_9_gram3 : Tree 12 := .split 22 0xb1a5a152605265216140a2b56052b261b2516543634061406052652165437032614054105321502163403210 1 2 (79948744112818) box21113_9_gram4 box21113_9_gram5
private theorem box21113_9_gram3_checked : box21113_9_gram3.checkToFrom row21113Orientation.signs (fun _ => false) box21113_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box21113_9_gram3_run box21113_9_gram3_left_eq box21113_9_gram3_right_eq box21113_9_gram4_checked box21113_9_gram5_checked

def box21113_9_gram1 : Tree 12 := .split 0 0x0 1 2 (72483440194336) box21113_9_gram2 box21113_9_gram3
theorem box21113_9_gram1_checked : box21113_9_gram1.checkToFrom row21113Orientation.signs (fun _ => false) box21113_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box21113_9_gram1_run box21113_9_gram1_left_eq box21113_9_gram1_right_eq box21113_9_gram2_checked box21113_9_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
