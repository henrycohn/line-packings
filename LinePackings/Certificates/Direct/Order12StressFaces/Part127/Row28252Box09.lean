module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28252Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28252Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28252 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28252_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28252Pattern row28252Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box28252_9_start : Option (Grid 12) := box28252_9_startRows.map Grid.ofRows
private theorem box28252_9_start_eq : (some (angleStart row28252Pattern row28252Cuts (209329421742506, 209698857649439))) = box28252_9_start := by decide +kernel

private def box28252_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_9_start.bind (run row28252Orientation.signs 25 0xba908290a480a38021806198b098a09897847184218486b3a1936193b093b783b183b963814390438043a091953190318230))).map Grid.toRows)
private def box28252_9_gram0_run0 : Option (Grid 12) := box28252_9_gram0_run0Rows.map Grid.ofRows
private theorem box28252_9_gram0_run0_eq : (box28252_9_start.bind (run row28252Orientation.signs 25 0xba908290a480a38021806198b098a09897847184218486b3a1936193b093b783b183b963814390438043a091953190318230)) = box28252_9_gram0_run0 := by decide +kernel

private theorem box28252_9_gram0_run : box28252_9_start.bind (run row28252Orientation.signs 25 0xba908290a480a38021806198b098a09897847184218486b3a1936193b093b783b183b963814390438043a091953190318230) = box28252_9_gram0_run0 :=
  box28252_9_gram0_run0_eq

private def box28252_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_9_gram0_run0 0 0 5 6 (148739047920308) false).map Grid.toRows)
private def box28252_9_gram0_left : Option (Grid 12) := box28252_9_gram0_leftRows.map Grid.ofRows
private theorem box28252_9_gram0_left_eq : splitChild? row28252Orientation.signs box28252_9_gram0_run0 0 0 5 6 (148739047920308) false = box28252_9_gram0_left := by decide +kernel

private def box28252_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_9_gram0_run0 0 0 5 6 (148739047920308) true).map Grid.toRows)
private def box28252_9_gram0_right : Option (Grid 12) := box28252_9_gram0_rightRows.map Grid.ofRows
private theorem box28252_9_gram0_right_eq : splitChild? row28252Orientation.signs box28252_9_gram0_run0 0 0 5 6 (148739047920308) true = box28252_9_gram0_right := by decide +kernel

private def box28252_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_9_gram0_left.bind (run row28252Orientation.signs 3 0xb763a6b565b3))).map Grid.toRows)
private def box28252_9_gram1_run0 : Option (Grid 12) := box28252_9_gram1_run0Rows.map Grid.ofRows
private theorem box28252_9_gram1_run0_eq : (box28252_9_gram0_left.bind (run row28252Orientation.signs 3 0xb763a6b565b3)) = box28252_9_gram1_run0 := by decide +kernel

private theorem box28252_9_gram1_run : box28252_9_gram0_left.bind (run row28252Orientation.signs 3 0xb763a6b565b3) = box28252_9_gram1_run0 :=
  box28252_9_gram1_run0_eq

private def box28252_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_9_gram1_run0 0 0 6 10 (9100489502696) false).map Grid.toRows)
private def box28252_9_gram1_left : Option (Grid 12) := box28252_9_gram1_leftRows.map Grid.ofRows
private theorem box28252_9_gram1_left_eq : splitChild? row28252Orientation.signs box28252_9_gram1_run0 0 0 6 10 (9100489502696) false = box28252_9_gram1_left := by decide +kernel

private def box28252_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_9_gram1_run0 0 0 6 10 (9100489502696) true).map Grid.toRows)
private def box28252_9_gram1_right : Option (Grid 12) := box28252_9_gram1_rightRows.map Grid.ofRows
private theorem box28252_9_gram1_right_eq : splitChild? row28252Orientation.signs box28252_9_gram1_run0 0 0 6 10 (9100489502696) true = box28252_9_gram1_right := by decide +kernel

private def box28252_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_9_gram1_left.bind (run row28252Orientation.signs 1 0x5261))).map Grid.toRows)
private def box28252_9_gram2_run0 : Option (Grid 12) := box28252_9_gram2_run0Rows.map Grid.ofRows
private theorem box28252_9_gram2_run0_eq : (box28252_9_gram1_left.bind (run row28252Orientation.signs 1 0x5261)) = box28252_9_gram2_run0 := by decide +kernel

private theorem box28252_9_gram2_run : box28252_9_gram1_left.bind (run row28252Orientation.signs 1 0x5261) = box28252_9_gram2_run0 :=
  box28252_9_gram2_run0_eq

private def box28252_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_9_gram2_run0 0 0 2 5 (-23812536133303) false).map Grid.toRows)
private def box28252_9_gram2_left : Option (Grid 12) := box28252_9_gram2_leftRows.map Grid.ofRows
private theorem box28252_9_gram2_left_eq : splitChild? row28252Orientation.signs box28252_9_gram2_run0 0 0 2 5 (-23812536133303) false = box28252_9_gram2_left := by decide +kernel

private def box28252_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_9_gram2_run0 0 0 2 5 (-23812536133303) true).map Grid.toRows)
private def box28252_9_gram2_right : Option (Grid 12) := box28252_9_gram2_rightRows.map Grid.ofRows
private theorem box28252_9_gram2_right_eq : splitChild? row28252Orientation.signs box28252_9_gram2_run0 0 0 2 5 (-23812536133303) true = box28252_9_gram2_right := by decide +kernel

private def box28252_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_9_gram2_left.bind (run row28252Orientation.signs 1 0x5021))).map Grid.toRows)
private def box28252_9_gram3_run0 : Option (Grid 12) := box28252_9_gram3_run0Rows.map Grid.ofRows
private theorem box28252_9_gram3_run0_eq : (box28252_9_gram2_left.bind (run row28252Orientation.signs 1 0x5021)) = box28252_9_gram3_run0 := by decide +kernel

private theorem box28252_9_gram3_run : box28252_9_gram2_left.bind (run row28252Orientation.signs 1 0x5021) = box28252_9_gram3_run0 :=
  box28252_9_gram3_run0_eq

private def box28252_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_9_gram3_run0 0 0 7 11 (-49611492047277) false).map Grid.toRows)
private def box28252_9_gram3_left : Option (Grid 12) := box28252_9_gram3_leftRows.map Grid.ofRows
private theorem box28252_9_gram3_left_eq : splitChild? row28252Orientation.signs box28252_9_gram3_run0 0 0 7 11 (-49611492047277) false = box28252_9_gram3_left := by decide +kernel

private def box28252_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_9_gram3_run0 0 0 7 11 (-49611492047277) true).map Grid.toRows)
private def box28252_9_gram3_right : Option (Grid 12) := box28252_9_gram3_rightRows.map Grid.ofRows
private theorem box28252_9_gram3_right_eq : splitChild? row28252Orientation.signs box28252_9_gram3_run0 0 0 7 11 (-49611492047277) true = box28252_9_gram3_right := by decide +kernel

private def box28252_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_9_gram3_left.bind (run row28252Orientation.signs 32 0xa671762061a96197a1b560957694709497847184a6b376b365b3607287a170915091a9819781ba719541534164a954a7a1b57384718476b375b387a1ba81a9815341a480b19854a7a1b5b7a5a095ba8571a45091ba81a98195418541a480b950b19854a787a5a195a095b05350919541a480b9509540b0a854a7a09575b3b753954185415041a48054a7a09575b3b7539541504154a7b7a575b3b7a5756376b3))).map Grid.toRows)
private def box28252_9_gram4_run0 : Option (Grid 12) := box28252_9_gram4_run0Rows.map Grid.ofRows
private theorem box28252_9_gram4_run0_eq : (box28252_9_gram3_left.bind (run row28252Orientation.signs 32 0xa671762061a96197a1b560957694709497847184a6b376b365b3607287a170915091a9819781ba719541534164a954a7a1b57384718476b375b387a1ba81a9815341a480b19854a7a1b5b7a5a095ba8571a45091ba81a98195418541a480b950b19854a787a5a195a095b05350919541a480b9509540b0a854a7a09575b3b753954185415041a48054a7a09575b3b7539541504154a7b7a575b3b7a5756376b3)) = box28252_9_gram4_run0 := by decide +kernel

private def box28252_9_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_9_gram4_run0.bind (run row28252Orientation.signs 32 0xa671762061a96197a1b560957694709497847184a6b376b365b3607287a170915091a9819781ba719541534164a954a7a1b57384718476b375b387a1ba81a9815341a480b19854a7a1b5b7a5a095ba8571a45091ba81a98195418541a480b950))).map Grid.toRows)
private def box28252_9_gram4_run32 : Option (Grid 12) := box28252_9_gram4_run32Rows.map Grid.ofRows
private theorem box28252_9_gram4_run32_eq : (box28252_9_gram4_run0.bind (run row28252Orientation.signs 32 0xa671762061a96197a1b560957694709497847184a6b376b365b3607287a170915091a9819781ba719541534164a954a7a1b57384718476b375b387a1ba81a9815341a480b19854a7a1b5b7a5a095ba8571a45091ba81a98195418541a480b950)) = box28252_9_gram4_run32 := by decide +kernel

private def box28252_9_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_9_gram4_run32.bind (run row28252Orientation.signs 16 0xa671762061a96197a1b560957694709497847184a6b376b365b3607287a17091))).map Grid.toRows)
private def box28252_9_gram4_run64 : Option (Grid 12) := box28252_9_gram4_run64Rows.map Grid.ofRows
private theorem box28252_9_gram4_run64_eq : (box28252_9_gram4_run32.bind (run row28252Orientation.signs 16 0xa671762061a96197a1b560957694709497847184a6b376b365b3607287a17091)) = box28252_9_gram4_run64 := by decide +kernel

private theorem box28252_9_gram4_run : box28252_9_gram3_left.bind (run row28252Orientation.signs 80 0xa671762061a96197a1b560957694709497847184a6b376b365b3607287a170915091a9819781ba719541534164a954a7a1b57384718476b375b387a1ba81a9815341a480b19854a7a1b5b7a5a095ba8571a45091ba81a98195418541a480b950b19854a787a5a195a095b05350919541a480b9509540b0a854a7a09575b3b753954185415041a48054a7a09575b3b7539541504154a7b7a575b3b7a5756376b3) = box28252_9_gram4_run64 :=
  run_from_eq row28252Orientation.signs 32 48 0xa671762061a96197a1b560957694709497847184a6b376b365b3607287a170915091a9819781ba719541534164a954a7a1b57384718476b375b387a1ba81a9815341a480b19854a7a1b5b7a5a095ba8571a45091ba81a98195418541a480b950b19854a787a5a195a095b05350919541a480b9509540b0a854a7a09575b3b753954185415041a48054a7a09575b3b7539541504154a7b7a575b3b7a5756376b3 box28252_9_gram4_run0_eq (run_from_eq row28252Orientation.signs 32 16 0xa671762061a96197a1b560957694709497847184a6b376b365b3607287a170915091a9819781ba719541534164a954a7a1b57384718476b375b387a1ba81a9815341a480b19854a7a1b5b7a5a095ba8571a45091ba81a98195418541a480b950 box28252_9_gram4_run32_eq (box28252_9_gram4_run64_eq))

def box28252_9_gram4 : Tree 12 := .close 80 0xa671762061a96197a1b560957694709497847184a6b376b365b3607287a170915091a9819781ba719541534164a954a7a1b57384718476b375b387a1ba81a9815341a480b19854a7a1b5b7a5a095ba8571a45091ba81a98195418541a480b950b19854a787a5a195a095b05350919541a480b9509540b0a854a7a09575b3b753954185415041a48054a7a09575b3b7539541504154a7b7a575b3b7a5756376b3
private theorem box28252_9_gram4_checked : box28252_9_gram4.checkToFrom row28252Orientation.signs (fun _ => false) box28252_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box28252_9_gram4_run (by decide +kernel)

private def box28252_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_9_gram3_right.bind (run row28252Orientation.signs 24 0xa690a670762070949784607287a170919781a6816094718487a164a971a4a480a981a081a1b5ba81b19887b376b3b973))).map Grid.toRows)
private def box28252_9_gram5_run0 : Option (Grid 12) := box28252_9_gram5_run0Rows.map Grid.ofRows
private theorem box28252_9_gram5_run0_eq : (box28252_9_gram3_right.bind (run row28252Orientation.signs 24 0xa690a670762070949784607287a170919781a6816094718487a164a971a4a480a981a081a1b5ba81b19887b376b3b973)) = box28252_9_gram5_run0 := by decide +kernel

private theorem box28252_9_gram5_run : box28252_9_gram3_right.bind (run row28252Orientation.signs 24 0xa690a670762070949784607287a170919781a6816094718487a164a971a4a480a981a081a1b5ba81b19887b376b3b973) = box28252_9_gram5_run0 :=
  box28252_9_gram5_run0_eq

def box28252_9_gram5 : Tree 12 := .close 24 0xa690a670762070949784607287a170919781a6816094718487a164a971a4a480a981a081a1b5ba81b19887b376b3b973
private theorem box28252_9_gram5_checked : box28252_9_gram5.checkToFrom row28252Orientation.signs (fun _ => false) box28252_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box28252_9_gram5_run (by decide +kernel)

def box28252_9_gram3 : Tree 12 := .split 1 0x5021 7 11 (-49611492047277) box28252_9_gram4 box28252_9_gram5
private theorem box28252_9_gram3_checked : box28252_9_gram3.checkToFrom row28252Orientation.signs (fun _ => false) box28252_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box28252_9_gram3_run box28252_9_gram3_left_eq box28252_9_gram3_right_eq box28252_9_gram4_checked box28252_9_gram5_checked

private def box28252_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_9_gram2_right.bind (run row28252Orientation.signs 17 0xb15252b1b2818261219061b8b198b986869192616152526192802180823032656152))).map Grid.toRows)
private def box28252_9_gram6_run0 : Option (Grid 12) := box28252_9_gram6_run0Rows.map Grid.ofRows
private theorem box28252_9_gram6_run0_eq : (box28252_9_gram2_right.bind (run row28252Orientation.signs 17 0xb15252b1b2818261219061b8b198b986869192616152526192802180823032656152)) = box28252_9_gram6_run0 := by decide +kernel

private theorem box28252_9_gram6_run : box28252_9_gram2_right.bind (run row28252Orientation.signs 17 0xb15252b1b2818261219061b8b198b986869192616152526192802180823032656152) = box28252_9_gram6_run0 :=
  box28252_9_gram6_run0_eq

def box28252_9_gram6 : Tree 12 := .close 17 0xb15252b1b2818261219061b8b198b986869192616152526192802180823032656152
private theorem box28252_9_gram6_checked : box28252_9_gram6.checkToFrom row28252Orientation.signs (fun _ => false) box28252_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box28252_9_gram6_run (by decide +kernel)

def box28252_9_gram2 : Tree 12 := .split 1 0x5261 2 5 (-23812536133303) box28252_9_gram3 box28252_9_gram6
private theorem box28252_9_gram2_checked : box28252_9_gram2.checkToFrom row28252Orientation.signs (fun _ => false) box28252_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box28252_9_gram2_run box28252_9_gram2_left_eq box28252_9_gram2_right_eq box28252_9_gram3_checked box28252_9_gram6_checked

private def box28252_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_9_gram1_right.bind (run row28252Orientation.signs 32 0x926565b352b352737563b382763275a19281528195413280218082708720732054a7b296a1b57094978471847563763287a1a48092703270b198a1b57394709497847184ba6397a187a1a981a381a081b980a380b0a8b198a1b571a4ba63a381a0818741b980a480a380b0a8b198a1b5ba63a081b980a380b0a8b198a1b5ba63a091b980a380b0a8b198a1b5ba63a091b980a380b0a8b198a1b5a091b980b0a8b198a1b5ba63b980a380b0a8b198a091b980b0a8a1b5ba63))).map Grid.toRows)
private def box28252_9_gram7_run0 : Option (Grid 12) := box28252_9_gram7_run0Rows.map Grid.ofRows
private theorem box28252_9_gram7_run0_eq : (box28252_9_gram1_right.bind (run row28252Orientation.signs 32 0x926565b352b352737563b382763275a19281528195413280218082708720732054a7b296a1b57094978471847563763287a1a48092703270b198a1b57394709497847184ba6397a187a1a981a381a081b980a380b0a8b198a1b571a4ba63a381a0818741b980a480a380b0a8b198a1b5ba63a081b980a380b0a8b198a1b5ba63a091b980a380b0a8b198a1b5ba63a091b980a380b0a8b198a1b5a091b980b0a8b198a1b5ba63b980a380b0a8b198a091b980b0a8a1b5ba63)) = box28252_9_gram7_run0 := by decide +kernel

private def box28252_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_9_gram7_run0.bind (run row28252Orientation.signs 32 0x926565b352b352737563b382763275a19281528195413280218082708720732054a7b296a1b57094978471847563763287a1a48092703270b198a1b57394709497847184ba6397a187a1a981a381a081b980a380b0a8b198a1b571a4ba63a381a0818741b980a480a380b0a8b198a1b5ba63a081b980a380))).map Grid.toRows)
private def box28252_9_gram7_run32 : Option (Grid 12) := box28252_9_gram7_run32Rows.map Grid.ofRows
private theorem box28252_9_gram7_run32_eq : (box28252_9_gram7_run0.bind (run row28252Orientation.signs 32 0x926565b352b352737563b382763275a19281528195413280218082708720732054a7b296a1b57094978471847563763287a1a48092703270b198a1b57394709497847184ba6397a187a1a981a381a081b980a380b0a8b198a1b571a4ba63a381a0818741b980a480a380b0a8b198a1b5ba63a081b980a380)) = box28252_9_gram7_run32 := by decide +kernel

private def box28252_9_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_9_gram7_run32.bind (run row28252Orientation.signs 28 0x926565b352b352737563b382763275a19281528195413280218082708720732054a7b296a1b57094978471847563763287a1a48092703270))).map Grid.toRows)
private def box28252_9_gram7_run64 : Option (Grid 12) := box28252_9_gram7_run64Rows.map Grid.ofRows
private theorem box28252_9_gram7_run64_eq : (box28252_9_gram7_run32.bind (run row28252Orientation.signs 28 0x926565b352b352737563b382763275a19281528195413280218082708720732054a7b296a1b57094978471847563763287a1a48092703270)) = box28252_9_gram7_run64 := by decide +kernel

private theorem box28252_9_gram7_run : box28252_9_gram1_right.bind (run row28252Orientation.signs 92 0x926565b352b352737563b382763275a19281528195413280218082708720732054a7b296a1b57094978471847563763287a1a48092703270b198a1b57394709497847184ba6397a187a1a981a381a081b980a380b0a8b198a1b571a4ba63a381a0818741b980a480a380b0a8b198a1b5ba63a081b980a380b0a8b198a1b5ba63a091b980a380b0a8b198a1b5ba63a091b980a380b0a8b198a1b5a091b980b0a8b198a1b5ba63b980a380b0a8b198a091b980b0a8a1b5ba63) = box28252_9_gram7_run64 :=
  run_from_eq row28252Orientation.signs 32 60 0x926565b352b352737563b382763275a19281528195413280218082708720732054a7b296a1b57094978471847563763287a1a48092703270b198a1b57394709497847184ba6397a187a1a981a381a081b980a380b0a8b198a1b571a4ba63a381a0818741b980a480a380b0a8b198a1b5ba63a081b980a380b0a8b198a1b5ba63a091b980a380b0a8b198a1b5ba63a091b980a380b0a8b198a1b5a091b980b0a8b198a1b5ba63b980a380b0a8b198a091b980b0a8a1b5ba63 box28252_9_gram7_run0_eq (run_from_eq row28252Orientation.signs 32 28 0x926565b352b352737563b382763275a19281528195413280218082708720732054a7b296a1b57094978471847563763287a1a48092703270b198a1b57394709497847184ba6397a187a1a981a381a081b980a380b0a8b198a1b571a4ba63a381a0818741b980a480a380b0a8b198a1b5ba63a081b980a380 box28252_9_gram7_run32_eq (box28252_9_gram7_run64_eq))

def box28252_9_gram7 : Tree 12 := .close 92 0x926565b352b352737563b382763275a19281528195413280218082708720732054a7b296a1b57094978471847563763287a1a48092703270b198a1b57394709497847184ba6397a187a1a981a381a081b980a380b0a8b198a1b571a4ba63a381a0818741b980a480a380b0a8b198a1b5ba63a081b980a380b0a8b198a1b5ba63a091b980a380b0a8b198a1b5ba63a091b980a380b0a8b198a1b5a091b980b0a8b198a1b5ba63b980a380b0a8b198a091b980b0a8a1b5ba63
private theorem box28252_9_gram7_checked : box28252_9_gram7.checkToFrom row28252Orientation.signs (fun _ => false) box28252_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box28252_9_gram7_run (by decide +kernel)

def box28252_9_gram1 : Tree 12 := .split 3 0xb763a6b565b3 6 10 (9100489502696) box28252_9_gram2 box28252_9_gram7
private theorem box28252_9_gram1_checked : box28252_9_gram1.checkToFrom row28252Orientation.signs (fun _ => false) box28252_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box28252_9_gram1_run box28252_9_gram1_left_eq box28252_9_gram1_right_eq box28252_9_gram2_checked box28252_9_gram7_checked

private def box28252_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_9_gram0_right.bind (run row28252Orientation.signs 2 0x61b565b3))).map Grid.toRows)
private def box28252_9_gram8_run0 : Option (Grid 12) := box28252_9_gram8_run0Rows.map Grid.ofRows
private theorem box28252_9_gram8_run0_eq : (box28252_9_gram0_right.bind (run row28252Orientation.signs 2 0x61b565b3)) = box28252_9_gram8_run0 := by decide +kernel

private theorem box28252_9_gram8_run : box28252_9_gram0_right.bind (run row28252Orientation.signs 2 0x61b565b3) = box28252_9_gram8_run0 :=
  box28252_9_gram8_run0_eq

def box28252_9_gram8 : Tree 12 := .close 2 0x61b565b3
private theorem box28252_9_gram8_checked : box28252_9_gram8.checkToFrom row28252Orientation.signs (fun _ => false) box28252_9_gram0_right = true :=
  Tree.checkToFrom_close_eq box28252_9_gram8_run (by decide +kernel)

def box28252_9_gram0 : Tree 12 := .split 25 0xba908290a480a38021806198b098a09897847184218486b3a1936193b093b783b183b963814390438043a091953190318230 5 6 (148739047920308) box28252_9_gram1 box28252_9_gram8
private theorem box28252_9_gram0_checked : box28252_9_gram0.checkToFrom row28252Orientation.signs (fun _ => false) box28252_9_start = true :=
  Tree.checkToFrom_split_eq box28252_9_gram0_run box28252_9_gram0_left_eq box28252_9_gram0_right_eq box28252_9_gram1_checked box28252_9_gram8_checked

def box28252_9 : CoherenceTree 12 := .box box28252_9_gram0

theorem box28252_9_checked : box28252_9.withAngles row28252Pattern row28252Orientation.signs row28252Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28252Pattern) (s := row28252Orientation.signs) (cuts := row28252Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box28252_9_gram0)
    box28252_9_start_eq box28252_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
