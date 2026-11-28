module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box15.Bounds

/-! # Gram checks for row 23072 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box23072_15_gram4_run : box23072_15_gram3_left.bind (run row23072Orientation.signs 0 0x0) = box23072_15_gram3_left :=
  run_from_zero row23072Orientation.signs 0 box23072_15_gram3_left

private def box23072_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram3_left 0 0 0 5 (188211218515153) false).map Grid.toRows)
private def box23072_15_gram4_left : Option (Grid 12) := box23072_15_gram4_leftRows.map Grid.ofRows
private theorem box23072_15_gram4_left_eq : splitChild? row23072Orientation.signs box23072_15_gram3_left 0 0 0 5 (188211218515153) false = box23072_15_gram4_left := by decide +kernel

private def box23072_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram3_left 0 0 0 5 (188211218515153) true).map Grid.toRows)
private def box23072_15_gram4_right : Option (Grid 12) := box23072_15_gram4_rightRows.map Grid.ofRows
private theorem box23072_15_gram4_right_eq : splitChild? row23072Orientation.signs box23072_15_gram3_left 0 0 0 5 (188211218515153) true = box23072_15_gram4_right := by decide +kernel

private def box23072_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram4_left.bind (run row23072Orientation.signs 13 0x61522130321065722130321021303210213076a2325021505310))).map Grid.toRows)
private def box23072_15_gram5_run0 : Option (Grid 12) := box23072_15_gram5_run0Rows.map Grid.ofRows
private theorem box23072_15_gram5_run0_eq : (box23072_15_gram4_left.bind (run row23072Orientation.signs 13 0x61522130321065722130321021303210213076a2325021505310)) = box23072_15_gram5_run0 := by decide +kernel

private theorem box23072_15_gram5_run : box23072_15_gram4_left.bind (run row23072Orientation.signs 13 0x61522130321065722130321021303210213076a2325021505310) = box23072_15_gram5_run0 :=
  box23072_15_gram5_run0_eq

private def box23072_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram5_run0 0 0 1 11 (51243314361844) false).map Grid.toRows)
private def box23072_15_gram5_left : Option (Grid 12) := box23072_15_gram5_leftRows.map Grid.ofRows
private theorem box23072_15_gram5_left_eq : splitChild? row23072Orientation.signs box23072_15_gram5_run0 0 0 1 11 (51243314361844) false = box23072_15_gram5_left := by decide +kernel

private def box23072_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram5_run0 0 0 1 11 (51243314361844) true).map Grid.toRows)
private def box23072_15_gram5_right : Option (Grid 12) := box23072_15_gram5_rightRows.map Grid.ofRows
private theorem box23072_15_gram5_right_eq : splitChild? row23072Orientation.signs box23072_15_gram5_run0 0 0 1 11 (51243314361844) true = box23072_15_gram5_right := by decide +kernel

private def box23072_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram5_left.bind (run row23072Orientation.signs 13 0x312021b661a46490605265a2a5b1a2b14051a1b8a8b254b1b251))).map Grid.toRows)
private def box23072_15_gram6_run0 : Option (Grid 12) := box23072_15_gram6_run0Rows.map Grid.ofRows
private theorem box23072_15_gram6_run0_eq : (box23072_15_gram5_left.bind (run row23072Orientation.signs 13 0x312021b661a46490605265a2a5b1a2b14051a1b8a8b254b1b251)) = box23072_15_gram6_run0 := by decide +kernel

private theorem box23072_15_gram6_run : box23072_15_gram5_left.bind (run row23072Orientation.signs 13 0x312021b661a46490605265a2a5b1a2b14051a1b8a8b254b1b251) = box23072_15_gram6_run0 :=
  box23072_15_gram6_run0_eq

def box23072_15_gram6 : Tree 12 := .close 13 0x312021b661a46490605265a2a5b1a2b14051a1b8a8b254b1b251
private theorem box23072_15_gram6_checked : box23072_15_gram6.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box23072_15_gram6_run (by decide +kernel)

private theorem box23072_15_gram7_run : box23072_15_gram5_right.bind (run row23072Orientation.signs 0 0x0) = box23072_15_gram5_right :=
  run_from_zero row23072Orientation.signs 0 box23072_15_gram5_right

private def box23072_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram5_right 0 0 0 5 (177467398948010) false).map Grid.toRows)
private def box23072_15_gram7_left : Option (Grid 12) := box23072_15_gram7_leftRows.map Grid.ofRows
private theorem box23072_15_gram7_left_eq : splitChild? row23072Orientation.signs box23072_15_gram5_right 0 0 0 5 (177467398948010) false = box23072_15_gram7_left := by decide +kernel

private def box23072_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram5_right 0 0 0 5 (177467398948010) true).map Grid.toRows)
private def box23072_15_gram7_right : Option (Grid 12) := box23072_15_gram7_rightRows.map Grid.ofRows
private theorem box23072_15_gram7_right_eq : splitChild? row23072Orientation.signs box23072_15_gram5_right 0 0 0 5 (177467398948010) true = box23072_15_gram7_right := by decide +kernel

private def box23072_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram7_left.bind (run row23072Orientation.signs 32 0x8241823184ba81baa1b842b6a1b481b442b1b481b261b2516490b46084ba81bab4a140516490b46061a4a16484b154b154818461405161b0b4906490b9602130321084ba6052a8b186b154b1b4a140516510a1b861a4a164a8b254b1b25161b0b4906490b96021303210a1b8a1b5a8b26052a532a2b1b25165b0a3b02130b3103210b05121505310))).map Grid.toRows)
private def box23072_15_gram8_run0 : Option (Grid 12) := box23072_15_gram8_run0Rows.map Grid.ofRows
private theorem box23072_15_gram8_run0_eq : (box23072_15_gram7_left.bind (run row23072Orientation.signs 32 0x8241823184ba81baa1b842b6a1b481b442b1b481b261b2516490b46084ba81bab4a140516490b46061a4a16484b154b154818461405161b0b4906490b9602130321084ba6052a8b186b154b1b4a140516510a1b861a4a164a8b254b1b25161b0b4906490b96021303210a1b8a1b5a8b26052a532a2b1b25165b0a3b02130b3103210b05121505310)) = box23072_15_gram8_run0 := by decide +kernel

private def box23072_15_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram8_run0.bind (run row23072Orientation.signs 32 0x8241823184ba81baa1b842b6a1b481b442b1b481b261b2516490b46084ba81bab4a140516490b46061a4a16484b154b154818461405161b0b4906490b9602130321084ba6052a8b1))).map Grid.toRows)
private def box23072_15_gram8_run32 : Option (Grid 12) := box23072_15_gram8_run32Rows.map Grid.ofRows
private theorem box23072_15_gram8_run32_eq : (box23072_15_gram8_run0.bind (run row23072Orientation.signs 32 0x8241823184ba81baa1b842b6a1b481b442b1b481b261b2516490b46084ba81bab4a140516490b46061a4a16484b154b154818461405161b0b4906490b9602130321084ba6052a8b1)) = box23072_15_gram8_run32 := by decide +kernel

private def box23072_15_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram8_run32.bind (run row23072Orientation.signs 4 0x8241823184ba81ba))).map Grid.toRows)
private def box23072_15_gram8_run64 : Option (Grid 12) := box23072_15_gram8_run64Rows.map Grid.ofRows
private theorem box23072_15_gram8_run64_eq : (box23072_15_gram8_run32.bind (run row23072Orientation.signs 4 0x8241823184ba81ba)) = box23072_15_gram8_run64 := by decide +kernel

private theorem box23072_15_gram8_run : box23072_15_gram7_left.bind (run row23072Orientation.signs 68 0x8241823184ba81baa1b842b6a1b481b442b1b481b261b2516490b46084ba81bab4a140516490b46061a4a16484b154b154818461405161b0b4906490b9602130321084ba6052a8b186b154b1b4a140516510a1b861a4a164a8b254b1b25161b0b4906490b96021303210a1b8a1b5a8b26052a532a2b1b25165b0a3b02130b3103210b05121505310) = box23072_15_gram8_run64 :=
  run_from_eq row23072Orientation.signs 32 36 0x8241823184ba81baa1b842b6a1b481b442b1b481b261b2516490b46084ba81bab4a140516490b46061a4a16484b154b154818461405161b0b4906490b9602130321084ba6052a8b186b154b1b4a140516510a1b861a4a164a8b254b1b25161b0b4906490b96021303210a1b8a1b5a8b26052a532a2b1b25165b0a3b02130b3103210b05121505310 box23072_15_gram8_run0_eq (run_from_eq row23072Orientation.signs 32 4 0x8241823184ba81baa1b842b6a1b481b442b1b481b261b2516490b46084ba81bab4a140516490b46061a4a16484b154b154818461405161b0b4906490b9602130321084ba6052a8b1 box23072_15_gram8_run32_eq (box23072_15_gram8_run64_eq))

def box23072_15_gram8 : Tree 12 := .close 68 0x8241823184ba81baa1b842b6a1b481b442b1b481b261b2516490b46084ba81bab4a140516490b46061a4a16484b154b154818461405161b0b4906490b9602130321084ba6052a8b186b154b1b4a140516510a1b861a4a164a8b254b1b25161b0b4906490b96021303210a1b8a1b5a8b26052a532a2b1b25165b0a3b02130b3103210b05121505310
private theorem box23072_15_gram8_checked : box23072_15_gram8.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box23072_15_gram8_run (by decide +kernel)

private def box23072_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram7_right.bind (run row23072Orientation.signs 9 0xa3b0213032102130b3103210b05121505310))).map Grid.toRows)
private def box23072_15_gram9_run0 : Option (Grid 12) := box23072_15_gram9_run0Rows.map Grid.ofRows
private theorem box23072_15_gram9_run0_eq : (box23072_15_gram7_right.bind (run row23072Orientation.signs 9 0xa3b0213032102130b3103210b05121505310)) = box23072_15_gram9_run0 := by decide +kernel

private theorem box23072_15_gram9_run : box23072_15_gram7_right.bind (run row23072Orientation.signs 9 0xa3b0213032102130b3103210b05121505310) = box23072_15_gram9_run0 :=
  box23072_15_gram9_run0_eq

private def box23072_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram9_run0 0 0 1 11 (61926785565965) false).map Grid.toRows)
private def box23072_15_gram9_left : Option (Grid 12) := box23072_15_gram9_leftRows.map Grid.ofRows
private theorem box23072_15_gram9_left_eq : splitChild? row23072Orientation.signs box23072_15_gram9_run0 0 0 1 11 (61926785565965) false = box23072_15_gram9_left := by decide +kernel

private def box23072_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram9_run0 0 0 1 11 (61926785565965) true).map Grid.toRows)
private def box23072_15_gram9_right : Option (Grid 12) := box23072_15_gram9_rightRows.map Grid.ofRows
private theorem box23072_15_gram9_right_eq : splitChild? row23072Orientation.signs box23072_15_gram9_run0 0 0 1 11 (61926785565965) true = box23072_15_gram9_right := by decide +kernel

private def box23072_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram9_left.bind (run row23072Orientation.signs 32 0xb064605265b164b140b1b48161b06490651084ba61a4605265b140b1b4a1846161b0b4906490b96084ba61a4a16465a26052a8b186b1a5b1a2b165b061b0a1b8a1b5a8b2a532a2b1b251b051))).map Grid.toRows)
private def box23072_15_gram10_run0 : Option (Grid 12) := box23072_15_gram10_run0Rows.map Grid.ofRows
private theorem box23072_15_gram10_run0_eq : (box23072_15_gram9_left.bind (run row23072Orientation.signs 32 0xb064605265b164b140b1b48161b06490651084ba61a4605265b140b1b4a1846161b0b4906490b96084ba61a4a16465a26052a8b186b1a5b1a2b165b061b0a1b8a1b5a8b2a532a2b1b251b051)) = box23072_15_gram10_run0 := by decide +kernel

private def box23072_15_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram10_run0.bind (run row23072Orientation.signs 6 0xb064605265b164b140b1b481))).map Grid.toRows)
private def box23072_15_gram10_run32 : Option (Grid 12) := box23072_15_gram10_run32Rows.map Grid.ofRows
private theorem box23072_15_gram10_run32_eq : (box23072_15_gram10_run0.bind (run row23072Orientation.signs 6 0xb064605265b164b140b1b481)) = box23072_15_gram10_run32 := by decide +kernel

private theorem box23072_15_gram10_run : box23072_15_gram9_left.bind (run row23072Orientation.signs 38 0xb064605265b164b140b1b48161b06490651084ba61a4605265b140b1b4a1846161b0b4906490b96084ba61a4a16465a26052a8b186b1a5b1a2b165b061b0a1b8a1b5a8b2a532a2b1b251b051) = box23072_15_gram10_run32 :=
  run_from_eq row23072Orientation.signs 32 6 0xb064605265b164b140b1b48161b06490651084ba61a4605265b140b1b4a1846161b0b4906490b96084ba61a4a16465a26052a8b186b1a5b1a2b165b061b0a1b8a1b5a8b2a532a2b1b251b051 box23072_15_gram10_run0_eq (box23072_15_gram10_run32_eq)

def box23072_15_gram10 : Tree 12 := .close 38 0xb064605265b164b140b1b48161b06490651084ba61a4605265b140b1b4a1846161b0b4906490b96084ba61a4a16465a26052a8b186b1a5b1a2b165b061b0a1b8a1b5a8b2a532a2b1b251b051
private theorem box23072_15_gram10_checked : box23072_15_gram10.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram9_left = true :=
  Tree.checkToFrom_close_eq box23072_15_gram10_run (by decide +kernel)

private def box23072_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram9_right.bind (run row23072Orientation.signs 32 0xb06464b140b1b481649084ba40b1b4a18461b490a1b861a4a164a8b186b1405161b06490b960a1b584756052a53254b1a2b165b0b490b960b460a1b8a8b2a3b2b351b251b051))).map Grid.toRows)
private def box23072_15_gram11_run0 : Option (Grid 12) := box23072_15_gram11_run0Rows.map Grid.ofRows
private theorem box23072_15_gram11_run0_eq : (box23072_15_gram9_right.bind (run row23072Orientation.signs 32 0xb06464b140b1b481649084ba40b1b4a18461b490a1b861a4a164a8b186b1405161b06490b960a1b584756052a53254b1a2b165b0b490b960b460a1b8a8b2a3b2b351b251b051)) = box23072_15_gram11_run0 := by decide +kernel

private def box23072_15_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram11_run0.bind (run row23072Orientation.signs 3 0xb06464b140b1))).map Grid.toRows)
private def box23072_15_gram11_run32 : Option (Grid 12) := box23072_15_gram11_run32Rows.map Grid.ofRows
private theorem box23072_15_gram11_run32_eq : (box23072_15_gram11_run0.bind (run row23072Orientation.signs 3 0xb06464b140b1)) = box23072_15_gram11_run32 := by decide +kernel

private theorem box23072_15_gram11_run : box23072_15_gram9_right.bind (run row23072Orientation.signs 35 0xb06464b140b1b481649084ba40b1b4a18461b490a1b861a4a164a8b186b1405161b06490b960a1b584756052a53254b1a2b165b0b490b960b460a1b8a8b2a3b2b351b251b051) = box23072_15_gram11_run32 :=
  run_from_eq row23072Orientation.signs 32 3 0xb06464b140b1b481649084ba40b1b4a18461b490a1b861a4a164a8b186b1405161b06490b960a1b584756052a53254b1a2b165b0b490b960b460a1b8a8b2a3b2b351b251b051 box23072_15_gram11_run0_eq (box23072_15_gram11_run32_eq)

def box23072_15_gram11 : Tree 12 := .close 35 0xb06464b140b1b481649084ba40b1b4a18461b490a1b861a4a164a8b186b1405161b06490b960a1b584756052a53254b1a2b165b0b490b960b460a1b8a8b2a3b2b351b251b051
private theorem box23072_15_gram11_checked : box23072_15_gram11.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram9_right = true :=
  Tree.checkToFrom_close_eq box23072_15_gram11_run (by decide +kernel)

def box23072_15_gram9 : Tree 12 := .split 9 0xa3b0213032102130b3103210b05121505310 1 11 (61926785565965) box23072_15_gram10 box23072_15_gram11
private theorem box23072_15_gram9_checked : box23072_15_gram9.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box23072_15_gram9_run box23072_15_gram9_left_eq box23072_15_gram9_right_eq box23072_15_gram10_checked box23072_15_gram11_checked

def box23072_15_gram7 : Tree 12 := .split 0 0x0 0 5 (177467398948010) box23072_15_gram8 box23072_15_gram9
private theorem box23072_15_gram7_checked : box23072_15_gram7.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box23072_15_gram7_run box23072_15_gram7_left_eq box23072_15_gram7_right_eq box23072_15_gram8_checked box23072_15_gram9_checked

def box23072_15_gram5 : Tree 12 := .split 13 0x61522130321065722130321021303210213076a2325021505310 1 11 (51243314361844) box23072_15_gram6 box23072_15_gram7
private theorem box23072_15_gram5_checked : box23072_15_gram5.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box23072_15_gram5_run box23072_15_gram5_left_eq box23072_15_gram5_right_eq box23072_15_gram6_checked box23072_15_gram7_checked

private def box23072_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram4_right.bind (run row23072Orientation.signs 10 0x7120321082532153321021537032321021505310))).map Grid.toRows)
private def box23072_15_gram12_run0 : Option (Grid 12) := box23072_15_gram12_run0Rows.map Grid.ofRows
private theorem box23072_15_gram12_run0_eq : (box23072_15_gram4_right.bind (run row23072Orientation.signs 10 0x7120321082532153321021537032321021505310)) = box23072_15_gram12_run0 := by decide +kernel

private theorem box23072_15_gram12_run : box23072_15_gram4_right.bind (run row23072Orientation.signs 10 0x7120321082532153321021537032321021505310) = box23072_15_gram12_run0 :=
  box23072_15_gram12_run0_eq

private def box23072_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram12_run0 0 0 1 11 (51243314361844) false).map Grid.toRows)
private def box23072_15_gram12_left : Option (Grid 12) := box23072_15_gram12_leftRows.map Grid.ofRows
private theorem box23072_15_gram12_left_eq : splitChild? row23072Orientation.signs box23072_15_gram12_run0 0 0 1 11 (51243314361844) false = box23072_15_gram12_left := by decide +kernel

private def box23072_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram12_run0 0 0 1 11 (51243314361844) true).map Grid.toRows)
private def box23072_15_gram12_right : Option (Grid 12) := box23072_15_gram12_rightRows.map Grid.ofRows
private theorem box23072_15_gram12_right_eq : splitChild? row23072Orientation.signs box23072_15_gram12_run0 0 0 1 11 (51243314361844) true = box23072_15_gram12_right := by decide +kernel

private def box23072_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram12_left.bind (run row23072Orientation.signs 32 0x84ba54b140516490b4605481405184ba54b1b4a15481b46084ba40516490b46054a14051a1b565a2a53284b1b4a154a18451a32184a7a2b5a1b5a532a8b1a5b174b1b4a1a321a2b5a1b5a532a5b1a321a2b5a1b5a532a5b1a3217120a2b5a1b5a532a5b17051a321a3b8a8b7a2b5a1b4a5b154b1b781b460a1b8a1b571b5a8b2b052b751b451b251b051))).map Grid.toRows)
private def box23072_15_gram13_run0 : Option (Grid 12) := box23072_15_gram13_run0Rows.map Grid.ofRows
private theorem box23072_15_gram13_run0_eq : (box23072_15_gram12_left.bind (run row23072Orientation.signs 32 0x84ba54b140516490b4605481405184ba54b1b4a15481b46084ba40516490b46054a14051a1b565a2a53284b1b4a154a18451a32184a7a2b5a1b5a532a8b1a5b174b1b4a1a321a2b5a1b5a532a5b1a321a2b5a1b5a532a5b1a3217120a2b5a1b5a532a5b17051a321a3b8a8b7a2b5a1b4a5b154b1b781b460a1b8a1b571b5a8b2b052b751b451b251b051)) = box23072_15_gram13_run0 := by decide +kernel

private def box23072_15_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram13_run0.bind (run row23072Orientation.signs 32 0x84ba54b140516490b4605481405184ba54b1b4a15481b46084ba40516490b46054a14051a1b565a2a53284b1b4a154a18451a32184a7a2b5a1b5a532a8b1a5b174b1b4a1a321a2b5a1b5))).map Grid.toRows)
private def box23072_15_gram13_run32 : Option (Grid 12) := box23072_15_gram13_run32Rows.map Grid.ofRows
private theorem box23072_15_gram13_run32_eq : (box23072_15_gram13_run0.bind (run row23072Orientation.signs 32 0x84ba54b140516490b4605481405184ba54b1b4a15481b46084ba40516490b46054a14051a1b565a2a53284b1b4a154a18451a32184a7a2b5a1b5a532a8b1a5b174b1b4a1a321a2b5a1b5)) = box23072_15_gram13_run32 := by decide +kernel

private def box23072_15_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram13_run32.bind (run row23072Orientation.signs 5 0x84ba54b140516490b460))).map Grid.toRows)
private def box23072_15_gram13_run64 : Option (Grid 12) := box23072_15_gram13_run64Rows.map Grid.ofRows
private theorem box23072_15_gram13_run64_eq : (box23072_15_gram13_run32.bind (run row23072Orientation.signs 5 0x84ba54b140516490b460)) = box23072_15_gram13_run64 := by decide +kernel

private theorem box23072_15_gram13_run : box23072_15_gram12_left.bind (run row23072Orientation.signs 69 0x84ba54b140516490b4605481405184ba54b1b4a15481b46084ba40516490b46054a14051a1b565a2a53284b1b4a154a18451a32184a7a2b5a1b5a532a8b1a5b174b1b4a1a321a2b5a1b5a532a5b1a321a2b5a1b5a532a5b1a3217120a2b5a1b5a532a5b17051a321a3b8a8b7a2b5a1b4a5b154b1b781b460a1b8a1b571b5a8b2b052b751b451b251b051) = box23072_15_gram13_run64 :=
  run_from_eq row23072Orientation.signs 32 37 0x84ba54b140516490b4605481405184ba54b1b4a15481b46084ba40516490b46054a14051a1b565a2a53284b1b4a154a18451a32184a7a2b5a1b5a532a8b1a5b174b1b4a1a321a2b5a1b5a532a5b1a321a2b5a1b5a532a5b1a3217120a2b5a1b5a532a5b17051a321a3b8a8b7a2b5a1b4a5b154b1b781b460a1b8a1b571b5a8b2b052b751b451b251b051 box23072_15_gram13_run0_eq (run_from_eq row23072Orientation.signs 32 5 0x84ba54b140516490b4605481405184ba54b1b4a15481b46084ba40516490b46054a14051a1b565a2a53284b1b4a154a18451a32184a7a2b5a1b5a532a8b1a5b174b1b4a1a321a2b5a1b5 box23072_15_gram13_run32_eq (box23072_15_gram13_run64_eq))

private def box23072_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram13_run64 0 0 0 5 (198955038082296) false).map Grid.toRows)
private def box23072_15_gram13_left : Option (Grid 12) := box23072_15_gram13_leftRows.map Grid.ofRows
private theorem box23072_15_gram13_left_eq : splitChild? row23072Orientation.signs box23072_15_gram13_run64 0 0 0 5 (198955038082296) false = box23072_15_gram13_left := by decide +kernel

private def box23072_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram13_run64 0 0 0 5 (198955038082296) true).map Grid.toRows)
private def box23072_15_gram13_right : Option (Grid 12) := box23072_15_gram13_rightRows.map Grid.ofRows
private theorem box23072_15_gram13_right_eq : splitChild? row23072Orientation.signs box23072_15_gram13_run64 0 0 0 5 (198955038082296) true = box23072_15_gram13_right := by decide +kernel

private def box23072_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram13_left.bind (run row23072Orientation.signs 12 0x521021b661a4b26161b0649061a461526052b25140512150))).map Grid.toRows)
private def box23072_15_gram14_run0 : Option (Grid 12) := box23072_15_gram14_run0Rows.map Grid.ofRows
private theorem box23072_15_gram14_run0_eq : (box23072_15_gram13_left.bind (run row23072Orientation.signs 12 0x521021b661a4b26161b0649061a461526052b25140512150)) = box23072_15_gram14_run0 := by decide +kernel

private theorem box23072_15_gram14_run : box23072_15_gram13_left.bind (run row23072Orientation.signs 12 0x521021b661a4b26161b0649061a461526052b25140512150) = box23072_15_gram14_run0 :=
  box23072_15_gram14_run0_eq

def box23072_15_gram14 : Tree 12 := .close 12 0x521021b661a4b26161b0649061a461526052b25140512150
private theorem box23072_15_gram14_checked : box23072_15_gram14.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box23072_15_gram14_run (by decide +kernel)

private def box23072_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram13_right.bind (run row23072Orientation.signs 32 0xa283a382a34242b1b2614351b25161b0b460321082ba21b6a2b561a4b2a342a3a8b2a382b3526152b052a342a8b1a5b154b1a2b182b142b142814351b251b05140516490b4604350325021505310))).map Grid.toRows)
private def box23072_15_gram15_run0 : Option (Grid 12) := box23072_15_gram15_run0Rows.map Grid.ofRows
private theorem box23072_15_gram15_run0_eq : (box23072_15_gram13_right.bind (run row23072Orientation.signs 32 0xa283a382a34242b1b2614351b25161b0b460321082ba21b6a2b561a4b2a342a3a8b2a382b3526152b052a342a8b1a5b154b1a2b182b142b142814351b251b05140516490b4604350325021505310)) = box23072_15_gram15_run0 := by decide +kernel

private def box23072_15_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram15_run0.bind (run row23072Orientation.signs 7 0xa283a382a34242b1b2614351b251))).map Grid.toRows)
private def box23072_15_gram15_run32 : Option (Grid 12) := box23072_15_gram15_run32Rows.map Grid.ofRows
private theorem box23072_15_gram15_run32_eq : (box23072_15_gram15_run0.bind (run row23072Orientation.signs 7 0xa283a382a34242b1b2614351b251)) = box23072_15_gram15_run32 := by decide +kernel

private theorem box23072_15_gram15_run : box23072_15_gram13_right.bind (run row23072Orientation.signs 39 0xa283a382a34242b1b2614351b25161b0b460321082ba21b6a2b561a4b2a342a3a8b2a382b3526152b052a342a8b1a5b154b1a2b182b142b142814351b251b05140516490b4604350325021505310) = box23072_15_gram15_run32 :=
  run_from_eq row23072Orientation.signs 32 7 0xa283a382a34242b1b2614351b25161b0b460321082ba21b6a2b561a4b2a342a3a8b2a382b3526152b052a342a8b1a5b154b1a2b182b142b142814351b251b05140516490b4604350325021505310 box23072_15_gram15_run0_eq (box23072_15_gram15_run32_eq)

def box23072_15_gram15 : Tree 12 := .close 39 0xa283a382a34242b1b2614351b25161b0b460321082ba21b6a2b561a4b2a342a3a8b2a382b3526152b052a342a8b1a5b154b1a2b182b142b142814351b251b05140516490b4604350325021505310
private theorem box23072_15_gram15_checked : box23072_15_gram15.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box23072_15_gram15_run (by decide +kernel)

def box23072_15_gram13 : Tree 12 := .split 69 0x84ba54b140516490b4605481405184ba54b1b4a15481b46084ba40516490b46054a14051a1b565a2a53284b1b4a154a18451a32184a7a2b5a1b5a532a8b1a5b174b1b4a1a321a2b5a1b5a532a5b1a321a2b5a1b5a532a5b1a3217120a2b5a1b5a532a5b17051a321a3b8a8b7a2b5a1b4a5b154b1b781b460a1b8a1b571b5a8b2b052b751b451b251b051 0 5 (198955038082296) box23072_15_gram14 box23072_15_gram15
private theorem box23072_15_gram13_checked : box23072_15_gram13.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram12_left = true :=
  Tree.checkToFrom_split_eq box23072_15_gram13_run box23072_15_gram13_left_eq box23072_15_gram13_right_eq box23072_15_gram14_checked box23072_15_gram15_checked

private def box23072_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram12_right.bind (run row23072Orientation.signs 4 0xb940b31061b5b051))).map Grid.toRows)
private def box23072_15_gram16_run0 : Option (Grid 12) := box23072_15_gram16_run0Rows.map Grid.ofRows
private theorem box23072_15_gram16_run0_eq : (box23072_15_gram12_right.bind (run row23072Orientation.signs 4 0xb940b31061b5b051)) = box23072_15_gram16_run0 := by decide +kernel

private theorem box23072_15_gram16_run : box23072_15_gram12_right.bind (run row23072Orientation.signs 4 0xb940b31061b5b051) = box23072_15_gram16_run0 :=
  box23072_15_gram16_run0_eq

private def box23072_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram16_run0 0 0 0 5 (198955038082296) false).map Grid.toRows)
private def box23072_15_gram16_left : Option (Grid 12) := box23072_15_gram16_leftRows.map Grid.ofRows
private theorem box23072_15_gram16_left_eq : splitChild? row23072Orientation.signs box23072_15_gram16_run0 0 0 0 5 (198955038082296) false = box23072_15_gram16_left := by decide +kernel

private def box23072_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram16_run0 0 0 0 5 (198955038082296) true).map Grid.toRows)
private def box23072_15_gram16_right : Option (Grid 12) := box23072_15_gram16_rightRows.map Grid.ofRows
private theorem box23072_15_gram16_right_eq : splitChild? row23072Orientation.signs box23072_15_gram16_run0 0 0 0 5 (198955038082296) true = box23072_15_gram16_right := by decide +kernel

private def box23072_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram16_left.bind (run row23072Orientation.signs 9 0x61a4a3b03210a1b8a8b2b351b25121505310))).map Grid.toRows)
private def box23072_15_gram17_run0 : Option (Grid 12) := box23072_15_gram17_run0Rows.map Grid.ofRows
private theorem box23072_15_gram17_run0_eq : (box23072_15_gram16_left.bind (run row23072Orientation.signs 9 0x61a4a3b03210a1b8a8b2b351b25121505310)) = box23072_15_gram17_run0 := by decide +kernel

private theorem box23072_15_gram17_run : box23072_15_gram16_left.bind (run row23072Orientation.signs 9 0x61a4a3b03210a1b8a8b2b351b25121505310) = box23072_15_gram17_run0 :=
  box23072_15_gram17_run0_eq

private def box23072_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram17_run0 0 0 1 11 (61926785565965) false).map Grid.toRows)
private def box23072_15_gram17_left : Option (Grid 12) := box23072_15_gram17_leftRows.map Grid.ofRows
private theorem box23072_15_gram17_left_eq : splitChild? row23072Orientation.signs box23072_15_gram17_run0 0 0 1 11 (61926785565965) false = box23072_15_gram17_left := by decide +kernel

private def box23072_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram17_run0 0 0 1 11 (61926785565965) true).map Grid.toRows)
private def box23072_15_gram17_right : Option (Grid 12) := box23072_15_gram17_rightRows.map Grid.ofRows
private theorem box23072_15_gram17_right_eq : splitChild? row23072Orientation.signs box23072_15_gram17_run0 0 0 1 11 (61926785565965) true = box23072_15_gram17_right := by decide +kernel

private def box23072_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram17_left.bind (run row23072Orientation.signs 31 0xb064605240b1b481649084ba65a26052a5b165b184b140b1b4a1846184baa2b561a4a16465a2a8b1a5b161b0b490b960a1b8a1b5a8b2a532a2b1b251b051))).map Grid.toRows)
private def box23072_15_gram18_run0 : Option (Grid 12) := box23072_15_gram18_run0Rows.map Grid.ofRows
private theorem box23072_15_gram18_run0_eq : (box23072_15_gram17_left.bind (run row23072Orientation.signs 31 0xb064605240b1b481649084ba65a26052a5b165b184b140b1b4a1846184baa2b561a4a16465a2a8b1a5b161b0b490b960a1b8a1b5a8b2a532a2b1b251b051)) = box23072_15_gram18_run0 := by decide +kernel

private theorem box23072_15_gram18_run : box23072_15_gram17_left.bind (run row23072Orientation.signs 31 0xb064605240b1b481649084ba65a26052a5b165b184b140b1b4a1846184baa2b561a4a16465a2a8b1a5b161b0b490b960a1b8a1b5a8b2a532a2b1b251b051) = box23072_15_gram18_run0 :=
  box23072_15_gram18_run0_eq

def box23072_15_gram18 : Tree 12 := .close 31 0xb064605240b1b481649084ba65a26052a5b165b184b140b1b4a1846184baa2b561a4a16465a2a8b1a5b161b0b490b960a1b8a1b5a8b2a532a2b1b251b051
private theorem box23072_15_gram18_checked : box23072_15_gram18.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram17_left = true :=
  Tree.checkToFrom_close_eq box23072_15_gram18_run (by decide +kernel)

private def box23072_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram17_right.bind (run row23072Orientation.signs 32 0x4381439084ba81baa1b8a1b481b490b4b064605284b140b1b4814351b4906490654084ba54b140b1b481b490649084ba84b140b1b4a18461b490b96084baa1646052a8b1405165b061b0649061a4a194605286b154b165b091b061b0b490b960b460a1b8a8b2b251b051))).map Grid.toRows)
private def box23072_15_gram19_run0 : Option (Grid 12) := box23072_15_gram19_run0Rows.map Grid.ofRows
private theorem box23072_15_gram19_run0_eq : (box23072_15_gram17_right.bind (run row23072Orientation.signs 32 0x4381439084ba81baa1b8a1b481b490b4b064605284b140b1b4814351b4906490654084ba54b140b1b481b490649084ba84b140b1b4a18461b490b96084baa1646052a8b1405165b061b0649061a4a194605286b154b165b091b061b0b490b960b460a1b8a8b2b251b051)) = box23072_15_gram19_run0 := by decide +kernel

private def box23072_15_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram19_run0.bind (run row23072Orientation.signs 21 0x4381439084ba81baa1b8a1b481b490b4b064605284b140b1b4814351b4906490654084ba54b140b1b481))).map Grid.toRows)
private def box23072_15_gram19_run32 : Option (Grid 12) := box23072_15_gram19_run32Rows.map Grid.ofRows
private theorem box23072_15_gram19_run32_eq : (box23072_15_gram19_run0.bind (run row23072Orientation.signs 21 0x4381439084ba81baa1b8a1b481b490b4b064605284b140b1b4814351b4906490654084ba54b140b1b481)) = box23072_15_gram19_run32 := by decide +kernel

private theorem box23072_15_gram19_run : box23072_15_gram17_right.bind (run row23072Orientation.signs 53 0x4381439084ba81baa1b8a1b481b490b4b064605284b140b1b4814351b4906490654084ba54b140b1b481b490649084ba84b140b1b4a18461b490b96084baa1646052a8b1405165b061b0649061a4a194605286b154b165b091b061b0b490b960b460a1b8a8b2b251b051) = box23072_15_gram19_run32 :=
  run_from_eq row23072Orientation.signs 32 21 0x4381439084ba81baa1b8a1b481b490b4b064605284b140b1b4814351b4906490654084ba54b140b1b481b490649084ba84b140b1b4a18461b490b96084baa1646052a8b1405165b061b0649061a4a194605286b154b165b091b061b0b490b960b460a1b8a8b2b251b051 box23072_15_gram19_run0_eq (box23072_15_gram19_run32_eq)

def box23072_15_gram19 : Tree 12 := .close 53 0x4381439084ba81baa1b8a1b481b490b4b064605284b140b1b4814351b4906490654084ba54b140b1b481b490649084ba84b140b1b4a18461b490b96084baa1646052a8b1405165b061b0649061a4a194605286b154b165b091b061b0b490b960b460a1b8a8b2b251b051
private theorem box23072_15_gram19_checked : box23072_15_gram19.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram17_right = true :=
  Tree.checkToFrom_close_eq box23072_15_gram19_run (by decide +kernel)

def box23072_15_gram17 : Tree 12 := .split 9 0x61a4a3b03210a1b8a8b2b351b25121505310 1 11 (61926785565965) box23072_15_gram18 box23072_15_gram19
private theorem box23072_15_gram17_checked : box23072_15_gram17.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram16_left = true :=
  Tree.checkToFrom_split_eq box23072_15_gram17_run box23072_15_gram17_left_eq box23072_15_gram17_right_eq box23072_15_gram18_checked box23072_15_gram19_checked

private def box23072_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram16_right.bind (run row23072Orientation.signs 8 0x61a4b960a1b8a8b2b251b05121505310))).map Grid.toRows)
private def box23072_15_gram20_run0 : Option (Grid 12) := box23072_15_gram20_run0Rows.map Grid.ofRows
private theorem box23072_15_gram20_run0_eq : (box23072_15_gram16_right.bind (run row23072Orientation.signs 8 0x61a4b960a1b8a8b2b251b05121505310)) = box23072_15_gram20_run0 := by decide +kernel

private theorem box23072_15_gram20_run : box23072_15_gram16_right.bind (run row23072Orientation.signs 8 0x61a4b960a1b8a8b2b251b05121505310) = box23072_15_gram20_run0 :=
  box23072_15_gram20_run0_eq

private def box23072_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram20_run0 0 0 1 11 (61926785565965) false).map Grid.toRows)
private def box23072_15_gram20_left : Option (Grid 12) := box23072_15_gram20_leftRows.map Grid.ofRows
private theorem box23072_15_gram20_left_eq : splitChild? row23072Orientation.signs box23072_15_gram20_run0 0 0 1 11 (61926785565965) false = box23072_15_gram20_left := by decide +kernel

private def box23072_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram20_run0 0 0 1 11 (61926785565965) true).map Grid.toRows)
private def box23072_15_gram20_right : Option (Grid 12) := box23072_15_gram20_rightRows.map Grid.ofRows
private theorem box23072_15_gram20_right_eq : splitChild? row23072Orientation.signs box23072_15_gram20_run0 0 0 1 11 (61926785565965) true = box23072_15_gram20_right := by decide +kernel

private def box23072_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram20_left.bind (run row23072Orientation.signs 32 0xb4a0b490b960b0a460a4a04343a26052a342a6b165b142b1a0b140b1b4a14351b49064903210a3b8a2b521b561a4a164b2a3a3b265a2a5b154b1a2b140b1439191b061b0b4a0b490b960b310a3b8a1b8a194a0b1b351b251b05191b0))).map Grid.toRows)
private def box23072_15_gram21_run0 : Option (Grid 12) := box23072_15_gram21_run0Rows.map Grid.ofRows
private theorem box23072_15_gram21_run0_eq : (box23072_15_gram20_left.bind (run row23072Orientation.signs 32 0xb4a0b490b960b0a460a4a04343a26052a342a6b165b142b1a0b140b1b4a14351b49064903210a3b8a2b521b561a4a164b2a3a3b265a2a5b154b1a2b140b1439191b061b0b4a0b490b960b310a3b8a1b8a194a0b1b351b251b05191b0)) = box23072_15_gram21_run0 := by decide +kernel

private def box23072_15_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram21_run0.bind (run row23072Orientation.signs 14 0xb4a0b490b960b0a460a4a04343a26052a342a6b165b142b1a0b140b1))).map Grid.toRows)
private def box23072_15_gram21_run32 : Option (Grid 12) := box23072_15_gram21_run32Rows.map Grid.ofRows
private theorem box23072_15_gram21_run32_eq : (box23072_15_gram21_run0.bind (run row23072Orientation.signs 14 0xb4a0b490b960b0a460a4a04343a26052a342a6b165b142b1a0b140b1)) = box23072_15_gram21_run32 := by decide +kernel

private theorem box23072_15_gram21_run : box23072_15_gram20_left.bind (run row23072Orientation.signs 46 0xb4a0b490b960b0a460a4a04343a26052a342a6b165b142b1a0b140b1b4a14351b49064903210a3b8a2b521b561a4a164b2a3a3b265a2a5b154b1a2b140b1439191b061b0b4a0b490b960b310a3b8a1b8a194a0b1b351b251b05191b0) = box23072_15_gram21_run32 :=
  run_from_eq row23072Orientation.signs 32 14 0xb4a0b490b960b0a460a4a04343a26052a342a6b165b142b1a0b140b1b4a14351b49064903210a3b8a2b521b561a4a164b2a3a3b265a2a5b154b1a2b140b1439191b061b0b4a0b490b960b310a3b8a1b8a194a0b1b351b251b05191b0 box23072_15_gram21_run0_eq (box23072_15_gram21_run32_eq)

def box23072_15_gram21 : Tree 12 := .close 46 0xb4a0b490b960b0a460a4a04343a26052a342a6b165b142b1a0b140b1b4a14351b49064903210a3b8a2b521b561a4a164b2a3a3b265a2a5b154b1a2b140b1439191b061b0b4a0b490b960b310a3b8a1b8a194a0b1b351b251b05191b0
private theorem box23072_15_gram21_checked : box23072_15_gram21.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box23072_15_gram21_run (by decide +kernel)

private def box23072_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram20_right.bind (run row23072Orientation.signs 23 0x853181baa1b8a1b481b4b481b49084ba84b140b1b4a1846184baa164a8b186b1a19491b061b0b490b960a1b8b051))).map Grid.toRows)
private def box23072_15_gram22_run0 : Option (Grid 12) := box23072_15_gram22_run0Rows.map Grid.ofRows
private theorem box23072_15_gram22_run0_eq : (box23072_15_gram20_right.bind (run row23072Orientation.signs 23 0x853181baa1b8a1b481b4b481b49084ba84b140b1b4a1846184baa164a8b186b1a19491b061b0b490b960a1b8b051)) = box23072_15_gram22_run0 := by decide +kernel

private theorem box23072_15_gram22_run : box23072_15_gram20_right.bind (run row23072Orientation.signs 23 0x853181baa1b8a1b481b4b481b49084ba84b140b1b4a1846184baa164a8b186b1a19491b061b0b490b960a1b8b051) = box23072_15_gram22_run0 :=
  box23072_15_gram22_run0_eq

def box23072_15_gram22 : Tree 12 := .close 23 0x853181baa1b8a1b481b4b481b49084ba84b140b1b4a1846184baa164a8b186b1a19491b061b0b490b960a1b8b051
private theorem box23072_15_gram22_checked : box23072_15_gram22.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram20_right = true :=
  Tree.checkToFrom_close_eq box23072_15_gram22_run (by decide +kernel)

def box23072_15_gram20 : Tree 12 := .split 8 0x61a4b960a1b8a8b2b251b05121505310 1 11 (61926785565965) box23072_15_gram21 box23072_15_gram22
private theorem box23072_15_gram20_checked : box23072_15_gram20.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box23072_15_gram20_run box23072_15_gram20_left_eq box23072_15_gram20_right_eq box23072_15_gram21_checked box23072_15_gram22_checked

def box23072_15_gram16 : Tree 12 := .split 4 0xb940b31061b5b051 0 5 (198955038082296) box23072_15_gram17 box23072_15_gram20
private theorem box23072_15_gram16_checked : box23072_15_gram16.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box23072_15_gram16_run box23072_15_gram16_left_eq box23072_15_gram16_right_eq box23072_15_gram17_checked box23072_15_gram20_checked

def box23072_15_gram12 : Tree 12 := .split 10 0x7120321082532153321021537032321021505310 1 11 (51243314361844) box23072_15_gram13 box23072_15_gram16
private theorem box23072_15_gram12_checked : box23072_15_gram12.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box23072_15_gram12_run box23072_15_gram12_left_eq box23072_15_gram12_right_eq box23072_15_gram13_checked box23072_15_gram16_checked

def box23072_15_gram4 : Tree 12 := .split 0 0x0 0 5 (188211218515153) box23072_15_gram5 box23072_15_gram12
theorem box23072_15_gram4_checked : box23072_15_gram4.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box23072_15_gram4_run box23072_15_gram4_left_eq box23072_15_gram4_right_eq box23072_15_gram5_checked box23072_15_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
