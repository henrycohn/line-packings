module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.Bounds

/-! # Gram checks for row 30328 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_11_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram299_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_11_gram300_run0 : Option (Grid 12) := box30328_11_gram300_run0Rows.map Grid.ofRows
private theorem box30328_11_gram300_run0_eq : (box30328_11_gram299_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_11_gram300_run0 := by decide +kernel

private theorem box30328_11_gram300_run : box30328_11_gram299_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_11_gram300_run0 :=
  box30328_11_gram300_run0_eq

private def box30328_11_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram300_run0 0 0 0 7 (136074157382387) false).map Grid.toRows)
private def box30328_11_gram300_left : Option (Grid 12) := box30328_11_gram300_leftRows.map Grid.ofRows
private theorem box30328_11_gram300_left_eq : splitChild? row30328Orientation.signs box30328_11_gram300_run0 0 0 0 7 (136074157382387) false = box30328_11_gram300_left := by decide +kernel

private def box30328_11_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram300_run0 0 0 0 7 (136074157382387) true).map Grid.toRows)
private def box30328_11_gram300_right : Option (Grid 12) := box30328_11_gram300_rightRows.map Grid.ofRows
private theorem box30328_11_gram300_right_eq : splitChild? row30328Orientation.signs box30328_11_gram300_run0 0 0 0 7 (136074157382387) true = box30328_11_gram300_right := by decide +kernel

private theorem box30328_11_gram301_run : box30328_11_gram300_left.bind (run row30328Orientation.signs 0 0x0) = box30328_11_gram300_left :=
  run_from_zero row30328Orientation.signs 0 box30328_11_gram300_left

private def box30328_11_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram300_left 0 0 5 7 (-139553239845029) false).map Grid.toRows)
private def box30328_11_gram301_left : Option (Grid 12) := box30328_11_gram301_leftRows.map Grid.ofRows
private theorem box30328_11_gram301_left_eq : splitChild? row30328Orientation.signs box30328_11_gram300_left 0 0 5 7 (-139553239845029) false = box30328_11_gram301_left := by decide +kernel

private def box30328_11_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram300_left 0 0 5 7 (-139553239845029) true).map Grid.toRows)
private def box30328_11_gram301_right : Option (Grid 12) := box30328_11_gram301_rightRows.map Grid.ofRows
private theorem box30328_11_gram301_right_eq : splitChild? row30328Orientation.signs box30328_11_gram300_left 0 0 5 7 (-139553239845029) true = box30328_11_gram301_right := by decide +kernel

private def box30328_11_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram301_left.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
private def box30328_11_gram302_run0 : Option (Grid 12) := box30328_11_gram302_run0Rows.map Grid.ofRows
private theorem box30328_11_gram302_run0_eq : (box30328_11_gram301_left.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_11_gram302_run0 := by decide +kernel

private theorem box30328_11_gram302_run : box30328_11_gram301_left.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_11_gram302_run0 :=
  box30328_11_gram302_run0_eq

private def box30328_11_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram302_run0 0 0 0 5 (124419100516100) false).map Grid.toRows)
private def box30328_11_gram302_left : Option (Grid 12) := box30328_11_gram302_leftRows.map Grid.ofRows
private theorem box30328_11_gram302_left_eq : splitChild? row30328Orientation.signs box30328_11_gram302_run0 0 0 0 5 (124419100516100) false = box30328_11_gram302_left := by decide +kernel

private def box30328_11_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram302_run0 0 0 0 5 (124419100516100) true).map Grid.toRows)
private def box30328_11_gram302_right : Option (Grid 12) := box30328_11_gram302_rightRows.map Grid.ofRows
private theorem box30328_11_gram302_right_eq : splitChild? row30328Orientation.signs box30328_11_gram302_run0 0 0 0 5 (124419100516100) true = box30328_11_gram302_right := by decide +kernel

private def box30328_11_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram302_left.bind (run row30328Orientation.signs 32 0x82b682768753825386505320b2107210321071a5a175b073805331508230713053b7b3a56572a3723172607253107210321071a5a17231727210321053a771a5a372a17231723270721071a5a172721071a5a172721071a5a1b771a5712031202150))).map Grid.toRows)
private def box30328_11_gram303_run0 : Option (Grid 12) := box30328_11_gram303_run0Rows.map Grid.ofRows
private theorem box30328_11_gram303_run0_eq : (box30328_11_gram302_left.bind (run row30328Orientation.signs 32 0x82b682768753825386505320b2107210321071a5a175b073805331508230713053b7b3a56572a3723172607253107210321071a5a17231727210321053a771a5a372a17231723270721071a5a172721071a5a172721071a5a1b771a5712031202150)) = box30328_11_gram303_run0 := by decide +kernel

private def box30328_11_gram303_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram303_run0.bind (run row30328Orientation.signs 17 0x82b682768753825386505320b2107210321071a5a175b073805331508230713053b7))).map Grid.toRows)
private def box30328_11_gram303_run32 : Option (Grid 12) := box30328_11_gram303_run32Rows.map Grid.ofRows
private theorem box30328_11_gram303_run32_eq : (box30328_11_gram303_run0.bind (run row30328Orientation.signs 17 0x82b682768753825386505320b2107210321071a5a175b073805331508230713053b7)) = box30328_11_gram303_run32 := by decide +kernel

private theorem box30328_11_gram303_run : box30328_11_gram302_left.bind (run row30328Orientation.signs 49 0x82b682768753825386505320b2107210321071a5a175b073805331508230713053b7b3a56572a3723172607253107210321071a5a17231727210321053a771a5a372a17231723270721071a5a172721071a5a172721071a5a1b771a5712031202150) = box30328_11_gram303_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x82b682768753825386505320b2107210321071a5a175b073805331508230713053b7b3a56572a3723172607253107210321071a5a17231727210321053a771a5a372a17231723270721071a5a172721071a5a172721071a5a1b771a5712031202150 box30328_11_gram303_run0_eq (box30328_11_gram303_run32_eq)

def box30328_11_gram303 : Tree 12 := .close 49 0x82b682768753825386505320b2107210321071a5a175b073805331508230713053b7b3a56572a3723172607253107210321071a5a17231727210321053a771a5a372a17231723270721071a5a172721071a5a172721071a5a1b771a5712031202150
private theorem box30328_11_gram303_checked : box30328_11_gram303.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram302_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram303_run (by decide +kernel)

private def box30328_11_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram302_right.bind (run row30328Orientation.signs 10 0x72a0a0b571a5b05271203120b210b0a5b0522150))).map Grid.toRows)
private def box30328_11_gram304_run0 : Option (Grid 12) := box30328_11_gram304_run0Rows.map Grid.ofRows
private theorem box30328_11_gram304_run0_eq : (box30328_11_gram302_right.bind (run row30328Orientation.signs 10 0x72a0a0b571a5b05271203120b210b0a5b0522150)) = box30328_11_gram304_run0 := by decide +kernel

private theorem box30328_11_gram304_run : box30328_11_gram302_right.bind (run row30328Orientation.signs 10 0x72a0a0b571a5b05271203120b210b0a5b0522150) = box30328_11_gram304_run0 :=
  box30328_11_gram304_run0_eq

private def box30328_11_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram304_run0 0 0 0 7 (124419100516100) false).map Grid.toRows)
private def box30328_11_gram304_left : Option (Grid 12) := box30328_11_gram304_leftRows.map Grid.ofRows
private theorem box30328_11_gram304_left_eq : splitChild? row30328Orientation.signs box30328_11_gram304_run0 0 0 0 7 (124419100516100) false = box30328_11_gram304_left := by decide +kernel

private def box30328_11_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram304_run0 0 0 0 7 (124419100516100) true).map Grid.toRows)
private def box30328_11_gram304_right : Option (Grid 12) := box30328_11_gram304_rightRows.map Grid.ofRows
private theorem box30328_11_gram304_right_eq : splitChild? row30328Orientation.signs box30328_11_gram304_run0 0 0 0 7 (124419100516100) true = box30328_11_gram304_right := by decide +kernel

private def box30328_11_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram304_left.bind (run row30328Orientation.signs 32 0x762060b880b67286867582a365838673a85387538253805363a2a372637265b072a053203210a8b753b787b3b073a25365a0b37031705310321053b7b073a3723172a0726072b052b271a051b3a032708230721071a5a372a172a072b052b27172a032707120))).map Grid.toRows)
private def box30328_11_gram305_run0 : Option (Grid 12) := box30328_11_gram305_run0Rows.map Grid.ofRows
private theorem box30328_11_gram305_run0_eq : (box30328_11_gram304_left.bind (run row30328Orientation.signs 32 0x762060b880b67286867582a365838673a85387538253805363a2a372637265b072a053203210a8b753b787b3b073a25365a0b37031705310321053b7b073a3723172a0726072b052b271a051b3a032708230721071a5a372a172a072b052b27172a032707120)) = box30328_11_gram305_run0 := by decide +kernel

private def box30328_11_gram305_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram305_run0.bind (run row30328Orientation.signs 19 0x762060b880b67286867582a365838673a85387538253805363a2a372637265b072a053203210))).map Grid.toRows)
private def box30328_11_gram305_run32 : Option (Grid 12) := box30328_11_gram305_run32Rows.map Grid.ofRows
private theorem box30328_11_gram305_run32_eq : (box30328_11_gram305_run0.bind (run row30328Orientation.signs 19 0x762060b880b67286867582a365838673a85387538253805363a2a372637265b072a053203210)) = box30328_11_gram305_run32 := by decide +kernel

private theorem box30328_11_gram305_run : box30328_11_gram304_left.bind (run row30328Orientation.signs 51 0x762060b880b67286867582a365838673a85387538253805363a2a372637265b072a053203210a8b753b787b3b073a25365a0b37031705310321053b7b073a3723172a0726072b052b271a051b3a032708230721071a5a372a172a072b052b27172a032707120) = box30328_11_gram305_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x762060b880b67286867582a365838673a85387538253805363a2a372637265b072a053203210a8b753b787b3b073a25365a0b37031705310321053b7b073a3723172a0726072b052b271a051b3a032708230721071a5a372a172a072b052b27172a032707120 box30328_11_gram305_run0_eq (box30328_11_gram305_run32_eq)

def box30328_11_gram305 : Tree 12 := .close 51 0x762060b880b67286867582a365838673a85387538253805363a2a372637265b072a053203210a8b753b787b3b073a25365a0b37031705310321053b7b073a3723172a0726072b052b271a051b3a032708230721071a5a372a172a072b052b27172a032707120
private theorem box30328_11_gram305_checked : box30328_11_gram305.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram304_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram305_run (by decide +kernel)

private def box30328_11_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram304_right.bind (run row30328Orientation.signs 32 0x6583856386536372653265b065a05310321063b853b7b07331708650b31071a5b073a1723172a0726072b052b271b3a072a0712071a5a07380736572a372a172a07232707230))).map Grid.toRows)
private def box30328_11_gram306_run0 : Option (Grid 12) := box30328_11_gram306_run0Rows.map Grid.ofRows
private theorem box30328_11_gram306_run0_eq : (box30328_11_gram304_right.bind (run row30328Orientation.signs 32 0x6583856386536372653265b065a05310321063b853b7b07331708650b31071a5b073a1723172a0726072b052b271b3a072a0712071a5a07380736572a372a172a07232707230)) = box30328_11_gram306_run0 := by decide +kernel

private def box30328_11_gram306_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram306_run0.bind (run row30328Orientation.signs 3 0x658385638653))).map Grid.toRows)
private def box30328_11_gram306_run32 : Option (Grid 12) := box30328_11_gram306_run32Rows.map Grid.ofRows
private theorem box30328_11_gram306_run32_eq : (box30328_11_gram306_run0.bind (run row30328Orientation.signs 3 0x658385638653)) = box30328_11_gram306_run32 := by decide +kernel

private theorem box30328_11_gram306_run : box30328_11_gram304_right.bind (run row30328Orientation.signs 35 0x6583856386536372653265b065a05310321063b853b7b07331708650b31071a5b073a1723172a0726072b052b271b3a072a0712071a5a07380736572a372a172a07232707230) = box30328_11_gram306_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x6583856386536372653265b065a05310321063b853b7b07331708650b31071a5b073a1723172a0726072b052b271b3a072a0712071a5a07380736572a372a172a07232707230 box30328_11_gram306_run0_eq (box30328_11_gram306_run32_eq)

def box30328_11_gram306 : Tree 12 := .close 35 0x6583856386536372653265b065a05310321063b853b7b07331708650b31071a5b073a1723172a0726072b052b271b3a072a0712071a5a07380736572a372a172a07232707230
private theorem box30328_11_gram306_checked : box30328_11_gram306.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram304_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram306_run (by decide +kernel)

def box30328_11_gram304 : Tree 12 := .split 10 0x72a0a0b571a5b05271203120b210b0a5b0522150 0 7 (124419100516100) box30328_11_gram305 box30328_11_gram306
private theorem box30328_11_gram304_checked : box30328_11_gram304.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram302_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram304_run box30328_11_gram304_left_eq box30328_11_gram304_right_eq box30328_11_gram305_checked box30328_11_gram306_checked

def box30328_11_gram302 : Tree 12 := .split 2 0xa1b5ba75 0 5 (124419100516100) box30328_11_gram303 box30328_11_gram304
private theorem box30328_11_gram302_checked : box30328_11_gram302.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram301_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram302_run box30328_11_gram302_left_eq box30328_11_gram302_right_eq box30328_11_gram303_checked box30328_11_gram304_checked

private def box30328_11_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram301_right.bind (run row30328Orientation.signs 11 0x71a58073b21065b7a1b765a7b3a7b0a787b5ba757120))).map Grid.toRows)
private def box30328_11_gram307_run0 : Option (Grid 12) := box30328_11_gram307_run0Rows.map Grid.ofRows
private theorem box30328_11_gram307_run0_eq : (box30328_11_gram301_right.bind (run row30328Orientation.signs 11 0x71a58073b21065b7a1b765a7b3a7b0a787b5ba757120)) = box30328_11_gram307_run0 := by decide +kernel

private theorem box30328_11_gram307_run : box30328_11_gram301_right.bind (run row30328Orientation.signs 11 0x71a58073b21065b7a1b765a7b3a7b0a787b5ba757120) = box30328_11_gram307_run0 :=
  box30328_11_gram307_run0_eq

private def box30328_11_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram307_run0 0 0 0 5 (124419100516100) false).map Grid.toRows)
private def box30328_11_gram307_left : Option (Grid 12) := box30328_11_gram307_leftRows.map Grid.ofRows
private theorem box30328_11_gram307_left_eq : splitChild? row30328Orientation.signs box30328_11_gram307_run0 0 0 0 5 (124419100516100) false = box30328_11_gram307_left := by decide +kernel

private def box30328_11_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram307_run0 0 0 0 5 (124419100516100) true).map Grid.toRows)
private def box30328_11_gram307_right : Option (Grid 12) := box30328_11_gram307_rightRows.map Grid.ofRows
private theorem box30328_11_gram307_right_eq : splitChild? row30328Orientation.signs box30328_11_gram307_run0 0 0 0 5 (124419100516100) true = box30328_11_gram307_right := by decide +kernel

private def box30328_11_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram307_left.bind (run row30328Orientation.signs 17 0x50a7a0b570b5b075b073b3a0a0b7a372b052a0513270a120b2107210a0b7b0522150))).map Grid.toRows)
private def box30328_11_gram308_run0 : Option (Grid 12) := box30328_11_gram308_run0Rows.map Grid.ofRows
private theorem box30328_11_gram308_run0_eq : (box30328_11_gram307_left.bind (run row30328Orientation.signs 17 0x50a7a0b570b5b075b073b3a0a0b7a372b052a0513270a120b2107210a0b7b0522150)) = box30328_11_gram308_run0 := by decide +kernel

private theorem box30328_11_gram308_run : box30328_11_gram307_left.bind (run row30328Orientation.signs 17 0x50a7a0b570b5b075b073b3a0a0b7a372b052a0513270a120b2107210a0b7b0522150) = box30328_11_gram308_run0 :=
  box30328_11_gram308_run0_eq

def box30328_11_gram308 : Tree 12 := .close 17 0x50a7a0b570b5b075b073b3a0a0b7a372b052a0513270a120b2107210a0b7b0522150
private theorem box30328_11_gram308_checked : box30328_11_gram308.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram307_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram308_run (by decide +kernel)

private def box30328_11_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram307_right.bind (run row30328Orientation.signs 32 0x856386536372653272515370713053107210321063b853b731b7b3a5b1a571a5a175a37272a032a086507130a1205310a0b753a7a2b5a37231726072b05272a032a0b210b0a771a5a372a0513270a1b7a0b7b05272a071203120b210a0b7b0522150))).map Grid.toRows)
private def box30328_11_gram309_run0 : Option (Grid 12) := box30328_11_gram309_run0Rows.map Grid.ofRows
private theorem box30328_11_gram309_run0_eq : (box30328_11_gram307_right.bind (run row30328Orientation.signs 32 0x856386536372653272515370713053107210321063b853b731b7b3a5b1a571a5a175a37272a032a086507130a1205310a0b753a7a2b5a37231726072b05272a032a0b210b0a771a5a372a0513270a1b7a0b7b05272a071203120b210a0b7b0522150)) = box30328_11_gram309_run0 := by decide +kernel

private def box30328_11_gram309_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram309_run0.bind (run row30328Orientation.signs 17 0x856386536372653272515370713053107210321063b853b731b7b3a5b1a571a5a175))).map Grid.toRows)
private def box30328_11_gram309_run32 : Option (Grid 12) := box30328_11_gram309_run32Rows.map Grid.ofRows
private theorem box30328_11_gram309_run32_eq : (box30328_11_gram309_run0.bind (run row30328Orientation.signs 17 0x856386536372653272515370713053107210321063b853b731b7b3a5b1a571a5a175)) = box30328_11_gram309_run32 := by decide +kernel

private theorem box30328_11_gram309_run : box30328_11_gram307_right.bind (run row30328Orientation.signs 49 0x856386536372653272515370713053107210321063b853b731b7b3a5b1a571a5a175a37272a032a086507130a1205310a0b753a7a2b5a37231726072b05272a032a0b210b0a771a5a372a0513270a1b7a0b7b05272a071203120b210a0b7b0522150) = box30328_11_gram309_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x856386536372653272515370713053107210321063b853b731b7b3a5b1a571a5a175a37272a032a086507130a1205310a0b753a7a2b5a37231726072b05272a032a0b210b0a771a5a372a0513270a1b7a0b7b05272a071203120b210a0b7b0522150 box30328_11_gram309_run0_eq (box30328_11_gram309_run32_eq)

def box30328_11_gram309 : Tree 12 := .close 49 0x856386536372653272515370713053107210321063b853b731b7b3a5b1a571a5a175a37272a032a086507130a1205310a0b753a7a2b5a37231726072b05272a032a0b210b0a771a5a372a0513270a1b7a0b7b05272a071203120b210a0b7b0522150
private theorem box30328_11_gram309_checked : box30328_11_gram309.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram307_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram309_run (by decide +kernel)

def box30328_11_gram307 : Tree 12 := .split 11 0x71a58073b21065b7a1b765a7b3a7b0a787b5ba757120 0 5 (124419100516100) box30328_11_gram308 box30328_11_gram309
private theorem box30328_11_gram307_checked : box30328_11_gram307.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram301_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram307_run box30328_11_gram307_left_eq box30328_11_gram307_right_eq box30328_11_gram308_checked box30328_11_gram309_checked

def box30328_11_gram301 : Tree 12 := .split 0 0x0 5 7 (-139553239845029) box30328_11_gram302 box30328_11_gram307
private theorem box30328_11_gram301_checked : box30328_11_gram301.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram300_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram301_run box30328_11_gram301_left_eq box30328_11_gram301_right_eq box30328_11_gram302_checked box30328_11_gram307_checked

private def box30328_11_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram300_right.bind (run row30328Orientation.signs 24 0x53a76572a372a072327072a0a072607272a0a07272a0a07272a0a07272a0a07272a06372a07272a0a073807332707230))).map Grid.toRows)
private def box30328_11_gram310_run0 : Option (Grid 12) := box30328_11_gram310_run0Rows.map Grid.ofRows
private theorem box30328_11_gram310_run0_eq : (box30328_11_gram300_right.bind (run row30328Orientation.signs 24 0x53a76572a372a072327072a0a072607272a0a07272a0a07272a0a07272a0a07272a06372a07272a0a073807332707230)) = box30328_11_gram310_run0 := by decide +kernel

private theorem box30328_11_gram310_run : box30328_11_gram300_right.bind (run row30328Orientation.signs 24 0x53a76572a372a072327072a0a072607272a0a07272a0a07272a0a07272a0a07272a06372a07272a0a073807332707230) = box30328_11_gram310_run0 :=
  box30328_11_gram310_run0_eq

private def box30328_11_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram310_run0 0 0 5 7 (-139553239845029) false).map Grid.toRows)
private def box30328_11_gram310_left : Option (Grid 12) := box30328_11_gram310_leftRows.map Grid.ofRows
private theorem box30328_11_gram310_left_eq : splitChild? row30328Orientation.signs box30328_11_gram310_run0 0 0 5 7 (-139553239845029) false = box30328_11_gram310_left := by decide +kernel

private def box30328_11_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram310_run0 0 0 5 7 (-139553239845029) true).map Grid.toRows)
private def box30328_11_gram310_right : Option (Grid 12) := box30328_11_gram310_rightRows.map Grid.ofRows
private theorem box30328_11_gram310_right_eq : splitChild? row30328Orientation.signs box30328_11_gram310_run0 0 0 5 7 (-139553239845029) true = box30328_11_gram310_right := by decide +kernel

private def box30328_11_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram310_left.bind (run row30328Orientation.signs 32 0x763063b860738653b3a063706520532063b853b76073a072b0526052b3a086506520b21063b8b07360736572a372b052b3a0b2a072a063703270865063b8b073b3a2a372a072b052605272a08650b2a7b2a5ba756572))).map Grid.toRows)
private def box30328_11_gram311_run0 : Option (Grid 12) := box30328_11_gram311_run0Rows.map Grid.ofRows
private theorem box30328_11_gram311_run0_eq : (box30328_11_gram310_left.bind (run row30328Orientation.signs 32 0x763063b860738653b3a063706520532063b853b76073a072b0526052b3a086506520b21063b8b07360736572a372b052b3a0b2a072a063703270865063b8b073b3a2a372a072b052605272a08650b2a7b2a5ba756572)) = box30328_11_gram311_run0 := by decide +kernel

private def box30328_11_gram311_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram311_run0.bind (run row30328Orientation.signs 11 0x763063b860738653b3a063706520532063b853b76073))).map Grid.toRows)
private def box30328_11_gram311_run32 : Option (Grid 12) := box30328_11_gram311_run32Rows.map Grid.ofRows
private theorem box30328_11_gram311_run32_eq : (box30328_11_gram311_run0.bind (run row30328Orientation.signs 11 0x763063b860738653b3a063706520532063b853b76073)) = box30328_11_gram311_run32 := by decide +kernel

private theorem box30328_11_gram311_run : box30328_11_gram310_left.bind (run row30328Orientation.signs 43 0x763063b860738653b3a063706520532063b853b76073a072b0526052b3a086506520b21063b8b07360736572a372b052b3a0b2a072a063703270865063b8b073b3a2a372a072b052605272a08650b2a7b2a5ba756572) = box30328_11_gram311_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x763063b860738653b3a063706520532063b853b76073a072b0526052b3a086506520b21063b8b07360736572a372b052b3a0b2a072a063703270865063b8b073b3a2a372a072b052605272a08650b2a7b2a5ba756572 box30328_11_gram311_run0_eq (box30328_11_gram311_run32_eq)

def box30328_11_gram311 : Tree 12 := .close 43 0x763063b860738653b3a063706520532063b853b76073a072b0526052b3a086506520b21063b8b07360736572a372b052b3a0b2a072a063703270865063b8b073b3a2a372a072b052605272a08650b2a7b2a5ba756572
private theorem box30328_11_gram311_checked : box30328_11_gram311.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram310_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram311_run (by decide +kernel)

private def box30328_11_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram310_right.bind (run row30328Orientation.signs 28 0x706360727260763063b8b3a5607386536370652063b8a3b753b7b3a56073865063b8a3b765a7b3a7b3a5ba75a372607272a0637086505320))).map Grid.toRows)
private def box30328_11_gram312_run0 : Option (Grid 12) := box30328_11_gram312_run0Rows.map Grid.ofRows
private theorem box30328_11_gram312_run0_eq : (box30328_11_gram310_right.bind (run row30328Orientation.signs 28 0x706360727260763063b8b3a5607386536370652063b8a3b753b7b3a56073865063b8a3b765a7b3a7b3a5ba75a372607272a0637086505320)) = box30328_11_gram312_run0 := by decide +kernel

private theorem box30328_11_gram312_run : box30328_11_gram310_right.bind (run row30328Orientation.signs 28 0x706360727260763063b8b3a5607386536370652063b8a3b753b7b3a56073865063b8a3b765a7b3a7b3a5ba75a372607272a0637086505320) = box30328_11_gram312_run0 :=
  box30328_11_gram312_run0_eq

def box30328_11_gram312 : Tree 12 := .close 28 0x706360727260763063b8b3a5607386536370652063b8a3b753b7b3a56073865063b8a3b765a7b3a7b3a5ba75a372607272a0637086505320
private theorem box30328_11_gram312_checked : box30328_11_gram312.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram310_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram312_run (by decide +kernel)

def box30328_11_gram310 : Tree 12 := .split 24 0x53a76572a372a072327072a0a072607272a0a07272a0a07272a0a07272a0a07272a06372a07272a0a073807332707230 5 7 (-139553239845029) box30328_11_gram311 box30328_11_gram312
private theorem box30328_11_gram310_checked : box30328_11_gram310.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram300_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram310_run box30328_11_gram310_left_eq box30328_11_gram310_right_eq box30328_11_gram311_checked box30328_11_gram312_checked

def box30328_11_gram300 : Tree 12 := .split 1 0x2150 0 7 (136074157382387) box30328_11_gram301 box30328_11_gram310
theorem box30328_11_gram300_checked : box30328_11_gram300.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram299_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram300_run box30328_11_gram300_left_eq box30328_11_gram300_right_eq box30328_11_gram301_checked box30328_11_gram310_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
