module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28252Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28252Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28252 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28252_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28252Pattern row28252Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box28252_8_start : Option (Grid 12) := box28252_8_startRows.map Grid.ofRows
private theorem box28252_8_start_eq : (some (angleStart row28252Pattern row28252Cuts (208959985835573, 209329421742506))) = box28252_8_start := by decide +kernel

private def box28252_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_8_start.bind (run row28252Orientation.signs 24 0xba908290a480a380218021306198b098a098b784978486b36193b0936093b483b183b96381438043a091953190318230))).map Grid.toRows)
private def box28252_8_gram0_run0 : Option (Grid 12) := box28252_8_gram0_run0Rows.map Grid.ofRows
private theorem box28252_8_gram0_run0_eq : (box28252_8_start.bind (run row28252Orientation.signs 24 0xba908290a480a380218021306198b098a098b784978486b36193b0936093b483b183b96381438043a091953190318230)) = box28252_8_gram0_run0 := by decide +kernel

private theorem box28252_8_gram0_run : box28252_8_start.bind (run row28252Orientation.signs 24 0xba908290a480a380218021306198b098a098b784978486b36193b0936093b483b183b96381438043a091953190318230) = box28252_8_gram0_run0 :=
  box28252_8_gram0_run0_eq

private def box28252_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_8_gram0_run0 0 0 5 6 (148299555087141) false).map Grid.toRows)
private def box28252_8_gram0_left : Option (Grid 12) := box28252_8_gram0_leftRows.map Grid.ofRows
private theorem box28252_8_gram0_left_eq : splitChild? row28252Orientation.signs box28252_8_gram0_run0 0 0 5 6 (148299555087141) false = box28252_8_gram0_left := by decide +kernel

private def box28252_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_8_gram0_run0 0 0 5 6 (148299555087141) true).map Grid.toRows)
private def box28252_8_gram0_right : Option (Grid 12) := box28252_8_gram0_rightRows.map Grid.ofRows
private theorem box28252_8_gram0_right_eq : splitChild? row28252Orientation.signs box28252_8_gram0_run0 0 0 5 6 (148299555087141) true = box28252_8_gram0_right := by decide +kernel

private def box28252_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_8_gram0_left.bind (run row28252Orientation.signs 3 0x7653a6b565b3))).map Grid.toRows)
private def box28252_8_gram1_run0 : Option (Grid 12) := box28252_8_gram1_run0Rows.map Grid.ofRows
private theorem box28252_8_gram1_run0_eq : (box28252_8_gram0_left.bind (run row28252Orientation.signs 3 0x7653a6b565b3)) = box28252_8_gram1_run0 := by decide +kernel

private theorem box28252_8_gram1_run : box28252_8_gram0_left.bind (run row28252Orientation.signs 3 0x7653a6b565b3) = box28252_8_gram1_run0 :=
  box28252_8_gram1_run0_eq

private def box28252_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_8_gram1_run0 0 0 6 10 (7272939592500) false).map Grid.toRows)
private def box28252_8_gram1_left : Option (Grid 12) := box28252_8_gram1_leftRows.map Grid.ofRows
private theorem box28252_8_gram1_left_eq : splitChild? row28252Orientation.signs box28252_8_gram1_run0 0 0 6 10 (7272939592500) false = box28252_8_gram1_left := by decide +kernel

private def box28252_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_8_gram1_run0 0 0 6 10 (7272939592500) true).map Grid.toRows)
private def box28252_8_gram1_right : Option (Grid 12) := box28252_8_gram1_rightRows.map Grid.ofRows
private theorem box28252_8_gram1_right_eq : splitChild? row28252Orientation.signs box28252_8_gram1_run0 0 0 6 10 (7272939592500) true = box28252_8_gram1_right := by decide +kernel

private def box28252_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_8_gram1_left.bind (run row28252Orientation.signs 1 0x5261))).map Grid.toRows)
private def box28252_8_gram2_run0 : Option (Grid 12) := box28252_8_gram2_run0Rows.map Grid.ofRows
private theorem box28252_8_gram2_run0_eq : (box28252_8_gram1_left.bind (run row28252Orientation.signs 1 0x5261)) = box28252_8_gram2_run0 := by decide +kernel

private theorem box28252_8_gram2_run : box28252_8_gram1_left.bind (run row28252Orientation.signs 1 0x5261) = box28252_8_gram2_run0 :=
  box28252_8_gram2_run0_eq

private def box28252_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_8_gram2_run0 0 0 2 5 (-29607750226576) false).map Grid.toRows)
private def box28252_8_gram2_left : Option (Grid 12) := box28252_8_gram2_leftRows.map Grid.ofRows
private theorem box28252_8_gram2_left_eq : splitChild? row28252Orientation.signs box28252_8_gram2_run0 0 0 2 5 (-29607750226576) false = box28252_8_gram2_left := by decide +kernel

private def box28252_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_8_gram2_run0 0 0 2 5 (-29607750226576) true).map Grid.toRows)
private def box28252_8_gram2_right : Option (Grid 12) := box28252_8_gram2_rightRows.map Grid.ofRows
private theorem box28252_8_gram2_right_eq : splitChild? row28252Orientation.signs box28252_8_gram2_run0 0 0 2 5 (-29607750226576) true = box28252_8_gram2_right := by decide +kernel

private def box28252_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_8_gram2_left.bind (run row28252Orientation.signs 1 0x5021))).map Grid.toRows)
private def box28252_8_gram3_run0 : Option (Grid 12) := box28252_8_gram3_run0Rows.map Grid.ofRows
private theorem box28252_8_gram3_run0_eq : (box28252_8_gram2_left.bind (run row28252Orientation.signs 1 0x5021)) = box28252_8_gram3_run0 := by decide +kernel

private theorem box28252_8_gram3_run : box28252_8_gram2_left.bind (run row28252Orientation.signs 1 0x5021) = box28252_8_gram3_run0 :=
  box28252_8_gram3_run0_eq

private def box28252_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_8_gram3_run0 0 0 7 11 (-47473670331547) false).map Grid.toRows)
private def box28252_8_gram3_left : Option (Grid 12) := box28252_8_gram3_leftRows.map Grid.ofRows
private theorem box28252_8_gram3_left_eq : splitChild? row28252Orientation.signs box28252_8_gram3_run0 0 0 7 11 (-47473670331547) false = box28252_8_gram3_left := by decide +kernel

private def box28252_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_8_gram3_run0 0 0 7 11 (-47473670331547) true).map Grid.toRows)
private def box28252_8_gram3_right : Option (Grid 12) := box28252_8_gram3_rightRows.map Grid.ofRows
private theorem box28252_8_gram3_right_eq : splitChild? row28252Orientation.signs box28252_8_gram3_run0 0 0 7 11 (-47473670331547) true = box28252_8_gram3_right := by decide +kernel

private def box28252_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_8_gram3_left.bind (run row28252Orientation.signs 32 0x8074706287a176a1a68186212180827061a982b7a1b5609570949784718497a187a15091ba81a9819541b19854a787a5a19571a47184a98195418541a480b95054a7a195a095b05350919541a480a180b0a854a7a09575b3b7539541504154a775b3b7a5756376b3))).map Grid.toRows)
private def box28252_8_gram4_run0 : Option (Grid 12) := box28252_8_gram4_run0Rows.map Grid.ofRows
private theorem box28252_8_gram4_run0_eq : (box28252_8_gram3_left.bind (run row28252Orientation.signs 32 0x8074706287a176a1a68186212180827061a982b7a1b5609570949784718497a187a15091ba81a9819541b19854a787a5a19571a47184a98195418541a480b95054a7a195a095b05350919541a480a180b0a854a7a09575b3b7539541504154a775b3b7a5756376b3)) = box28252_8_gram4_run0 := by decide +kernel

private def box28252_8_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_8_gram4_run0.bind (run row28252Orientation.signs 20 0x8074706287a176a1a68186212180827061a982b7a1b5609570949784718497a187a15091ba81a981))).map Grid.toRows)
private def box28252_8_gram4_run32 : Option (Grid 12) := box28252_8_gram4_run32Rows.map Grid.ofRows
private theorem box28252_8_gram4_run32_eq : (box28252_8_gram4_run0.bind (run row28252Orientation.signs 20 0x8074706287a176a1a68186212180827061a982b7a1b5609570949784718497a187a15091ba81a981)) = box28252_8_gram4_run32 := by decide +kernel

private theorem box28252_8_gram4_run : box28252_8_gram3_left.bind (run row28252Orientation.signs 52 0x8074706287a176a1a68186212180827061a982b7a1b5609570949784718497a187a15091ba81a9819541b19854a787a5a19571a47184a98195418541a480b95054a7a195a095b05350919541a480a180b0a854a7a09575b3b7539541504154a775b3b7a5756376b3) = box28252_8_gram4_run32 :=
  run_from_eq row28252Orientation.signs 32 20 0x8074706287a176a1a68186212180827061a982b7a1b5609570949784718497a187a15091ba81a9819541b19854a787a5a19571a47184a98195418541a480b95054a7a195a095b05350919541a480a180b0a854a7a09575b3b7539541504154a775b3b7a5756376b3 box28252_8_gram4_run0_eq (box28252_8_gram4_run32_eq)

def box28252_8_gram4 : Tree 12 := .close 52 0x8074706287a176a1a68186212180827061a982b7a1b5609570949784718497a187a15091ba81a9819541b19854a787a5a19571a47184a98195418541a480b95054a7a195a095b05350919541a480a180b0a854a7a09575b3b7539541504154a775b3b7a5756376b3
private theorem box28252_8_gram4_checked : box28252_8_gram4.checkToFrom row28252Orientation.signs (fun _ => false) box28252_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box28252_8_gram4_run (by decide +kernel)

private def box28252_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_8_gram3_right.bind (run row28252Orientation.signs 25 0x60536072763250919521928032802180827070949784706297a187a171a47194a480a091a981a1b5ba81b19887b376b3b973))).map Grid.toRows)
private def box28252_8_gram5_run0 : Option (Grid 12) := box28252_8_gram5_run0Rows.map Grid.ofRows
private theorem box28252_8_gram5_run0_eq : (box28252_8_gram3_right.bind (run row28252Orientation.signs 25 0x60536072763250919521928032802180827070949784706297a187a171a47194a480a091a981a1b5ba81b19887b376b3b973)) = box28252_8_gram5_run0 := by decide +kernel

private theorem box28252_8_gram5_run : box28252_8_gram3_right.bind (run row28252Orientation.signs 25 0x60536072763250919521928032802180827070949784706297a187a171a47194a480a091a981a1b5ba81b19887b376b3b973) = box28252_8_gram5_run0 :=
  box28252_8_gram5_run0_eq

def box28252_8_gram5 : Tree 12 := .close 25 0x60536072763250919521928032802180827070949784706297a187a171a47194a480a091a981a1b5ba81b19887b376b3b973
private theorem box28252_8_gram5_checked : box28252_8_gram5.checkToFrom row28252Orientation.signs (fun _ => false) box28252_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box28252_8_gram5_run (by decide +kernel)

def box28252_8_gram3 : Tree 12 := .split 1 0x5021 7 11 (-47473670331547) box28252_8_gram4 box28252_8_gram5
private theorem box28252_8_gram3_checked : box28252_8_gram3.checkToFrom row28252Orientation.signs (fun _ => false) box28252_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box28252_8_gram3_run box28252_8_gram3_left_eq box28252_8_gram3_right_eq box28252_8_gram4_checked box28252_8_gram5_checked

private def box28252_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_8_gram2_right.bind (run row28252Orientation.signs 18 0xb251b2902190b198b098b986b28486918291926161525261928042802180823032656152))).map Grid.toRows)
private def box28252_8_gram6_run0 : Option (Grid 12) := box28252_8_gram6_run0Rows.map Grid.ofRows
private theorem box28252_8_gram6_run0_eq : (box28252_8_gram2_right.bind (run row28252Orientation.signs 18 0xb251b2902190b198b098b986b28486918291926161525261928042802180823032656152)) = box28252_8_gram6_run0 := by decide +kernel

private theorem box28252_8_gram6_run : box28252_8_gram2_right.bind (run row28252Orientation.signs 18 0xb251b2902190b198b098b986b28486918291926161525261928042802180823032656152) = box28252_8_gram6_run0 :=
  box28252_8_gram6_run0_eq

def box28252_8_gram6 : Tree 12 := .close 18 0xb251b2902190b198b098b986b28486918291926161525261928042802180823032656152
private theorem box28252_8_gram6_checked : box28252_8_gram6.checkToFrom row28252Orientation.signs (fun _ => false) box28252_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box28252_8_gram6_run (by decide +kernel)

def box28252_8_gram2 : Tree 12 := .split 1 0x5261 2 5 (-29607750226576) box28252_8_gram3 box28252_8_gram6
private theorem box28252_8_gram2_checked : box28252_8_gram2.checkToFrom row28252Orientation.signs (fun _ => false) box28252_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box28252_8_gram2_run box28252_8_gram2_left_eq box28252_8_gram2_right_eq box28252_8_gram3_checked box28252_8_gram6_checked

private def box28252_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_8_gram1_right.bind (run row28252Orientation.signs 32 0x71a57184a17475637182763287a1a48032808270a1b57394709497847184ba6397a187a1a391a091a981a65161a9b198a1b57184ba6387a1a981a381b980a380b0a8b198a1b571a4ba63a0818741b980a480a380b0a8b198a1b5ba63a091b980b0a8b198a1b5a384ba63b980a480a380b0a8b198a091b980b0a8a1b5ba63))).map Grid.toRows)
private def box28252_8_gram7_run0 : Option (Grid 12) := box28252_8_gram7_run0Rows.map Grid.ofRows
private theorem box28252_8_gram7_run0_eq : (box28252_8_gram1_right.bind (run row28252Orientation.signs 32 0x71a57184a17475637182763287a1a48032808270a1b57394709497847184ba6397a187a1a391a091a981a65161a9b198a1b57184ba6387a1a981a381b980a380b0a8b198a1b571a4ba63a0818741b980a480a380b0a8b198a1b5ba63a091b980b0a8b198a1b5a384ba63b980a480a380b0a8b198a091b980b0a8a1b5ba63)) = box28252_8_gram7_run0 := by decide +kernel

private def box28252_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_8_gram7_run0.bind (run row28252Orientation.signs 31 0x71a57184a17475637182763287a1a48032808270a1b57394709497847184ba6397a187a1a391a091a981a65161a9b198a1b57184ba6387a1a981a381b980))).map Grid.toRows)
private def box28252_8_gram7_run32 : Option (Grid 12) := box28252_8_gram7_run32Rows.map Grid.ofRows
private theorem box28252_8_gram7_run32_eq : (box28252_8_gram7_run0.bind (run row28252Orientation.signs 31 0x71a57184a17475637182763287a1a48032808270a1b57394709497847184ba6397a187a1a391a091a981a65161a9b198a1b57184ba6387a1a981a381b980)) = box28252_8_gram7_run32 := by decide +kernel

private theorem box28252_8_gram7_run : box28252_8_gram1_right.bind (run row28252Orientation.signs 63 0x71a57184a17475637182763287a1a48032808270a1b57394709497847184ba6397a187a1a391a091a981a65161a9b198a1b57184ba6387a1a981a381b980a380b0a8b198a1b571a4ba63a0818741b980a480a380b0a8b198a1b5ba63a091b980b0a8b198a1b5a384ba63b980a480a380b0a8b198a091b980b0a8a1b5ba63) = box28252_8_gram7_run32 :=
  run_from_eq row28252Orientation.signs 32 31 0x71a57184a17475637182763287a1a48032808270a1b57394709497847184ba6397a187a1a391a091a981a65161a9b198a1b57184ba6387a1a981a381b980a380b0a8b198a1b571a4ba63a0818741b980a480a380b0a8b198a1b5ba63a091b980b0a8b198a1b5a384ba63b980a480a380b0a8b198a091b980b0a8a1b5ba63 box28252_8_gram7_run0_eq (box28252_8_gram7_run32_eq)

def box28252_8_gram7 : Tree 12 := .close 63 0x71a57184a17475637182763287a1a48032808270a1b57394709497847184ba6397a187a1a391a091a981a65161a9b198a1b57184ba6387a1a981a381b980a380b0a8b198a1b571a4ba63a0818741b980a480a380b0a8b198a1b5ba63a091b980b0a8b198a1b5a384ba63b980a480a380b0a8b198a091b980b0a8a1b5ba63
private theorem box28252_8_gram7_checked : box28252_8_gram7.checkToFrom row28252Orientation.signs (fun _ => false) box28252_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box28252_8_gram7_run (by decide +kernel)

def box28252_8_gram1 : Tree 12 := .split 3 0x7653a6b565b3 6 10 (7272939592500) box28252_8_gram2 box28252_8_gram7
private theorem box28252_8_gram1_checked : box28252_8_gram1.checkToFrom row28252Orientation.signs (fun _ => false) box28252_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box28252_8_gram1_run box28252_8_gram1_left_eq box28252_8_gram1_right_eq box28252_8_gram2_checked box28252_8_gram7_checked

private def box28252_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_8_gram0_right.bind (run row28252Orientation.signs 2 0x61b565b3))).map Grid.toRows)
private def box28252_8_gram8_run0 : Option (Grid 12) := box28252_8_gram8_run0Rows.map Grid.ofRows
private theorem box28252_8_gram8_run0_eq : (box28252_8_gram0_right.bind (run row28252Orientation.signs 2 0x61b565b3)) = box28252_8_gram8_run0 := by decide +kernel

private theorem box28252_8_gram8_run : box28252_8_gram0_right.bind (run row28252Orientation.signs 2 0x61b565b3) = box28252_8_gram8_run0 :=
  box28252_8_gram8_run0_eq

def box28252_8_gram8 : Tree 12 := .close 2 0x61b565b3
private theorem box28252_8_gram8_checked : box28252_8_gram8.checkToFrom row28252Orientation.signs (fun _ => false) box28252_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box28252_8_gram8_run (by decide +kernel)

def box28252_8_gram0 : Tree 12 := .split 24 0xba908290a480a380218021306198b098a098b784978486b36193b0936093b483b183b96381438043a091953190318230 5 6 (148299555087141) box28252_8_gram1 box28252_8_gram8
private theorem box28252_8_gram0_checked : box28252_8_gram0.checkToFrom row28252Orientation.signs (fun _ => false) box28252_8_start = true :=
  Tree.checkToFrom_split_eq box28252_8_gram0_run box28252_8_gram0_left_eq box28252_8_gram0_right_eq box28252_8_gram1_checked box28252_8_gram8_checked

def box28252_8 : CoherenceTree 12 := .box box28252_8_gram0

theorem box28252_8_checked : box28252_8.withAngles row28252Pattern row28252Orientation.signs row28252Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28252Pattern) (s := row28252Orientation.signs) (cuts := row28252Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box28252_8_gram0)
    box28252_8_start_eq box28252_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
