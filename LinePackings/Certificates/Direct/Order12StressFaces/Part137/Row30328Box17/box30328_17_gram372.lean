module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.Bounds

/-! # Gram checks for row 30328 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_17_gram372_run : box30328_17_gram371_left.bind (run row30328Orientation.signs 0 0x0) = box30328_17_gram371_left :=
  run_from_zero row30328Orientation.signs 0 box30328_17_gram371_left

private def box30328_17_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram371_left 0 0 0 7 (137985745758451) false).map Grid.toRows)
private def box30328_17_gram372_left : Option (Grid 12) := box30328_17_gram372_leftRows.map Grid.ofRows
private theorem box30328_17_gram372_left_eq : splitChild? row30328Orientation.signs box30328_17_gram371_left 0 0 0 7 (137985745758451) false = box30328_17_gram372_left := by decide +kernel

private def box30328_17_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram371_left 0 0 0 7 (137985745758451) true).map Grid.toRows)
private def box30328_17_gram372_right : Option (Grid 12) := box30328_17_gram372_rightRows.map Grid.ofRows
private theorem box30328_17_gram372_right_eq : splitChild? row30328Orientation.signs box30328_17_gram371_left 0 0 0 7 (137985745758451) true = box30328_17_gram372_right := by decide +kernel

private def box30328_17_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram372_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_17_gram373_run0 : Option (Grid 12) := box30328_17_gram373_run0Rows.map Grid.ofRows
private theorem box30328_17_gram373_run0_eq : (box30328_17_gram372_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_17_gram373_run0 := by decide +kernel

private theorem box30328_17_gram373_run : box30328_17_gram372_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_17_gram373_run0 :=
  box30328_17_gram373_run0_eq

private def box30328_17_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram373_run0 0 0 5 7 (-142641634079700) false).map Grid.toRows)
private def box30328_17_gram373_left : Option (Grid 12) := box30328_17_gram373_leftRows.map Grid.ofRows
private theorem box30328_17_gram373_left_eq : splitChild? row30328Orientation.signs box30328_17_gram373_run0 0 0 5 7 (-142641634079700) false = box30328_17_gram373_left := by decide +kernel

private def box30328_17_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram373_run0 0 0 5 7 (-142641634079700) true).map Grid.toRows)
private def box30328_17_gram373_right : Option (Grid 12) := box30328_17_gram373_rightRows.map Grid.ofRows
private theorem box30328_17_gram373_right_eq : splitChild? row30328Orientation.signs box30328_17_gram373_run0 0 0 5 7 (-142641634079700) true = box30328_17_gram373_right := by decide +kernel

private def box30328_17_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram373_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_17_gram374_run0 : Option (Grid 12) := box30328_17_gram374_run0Rows.map Grid.ofRows
private theorem box30328_17_gram374_run0_eq : (box30328_17_gram373_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75)) = box30328_17_gram374_run0 := by decide +kernel

private theorem box30328_17_gram374_run : box30328_17_gram373_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75) = box30328_17_gram374_run0 :=
  box30328_17_gram374_run0_eq

private def box30328_17_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram374_run0 0 0 0 5 (126464569001375) false).map Grid.toRows)
private def box30328_17_gram374_left : Option (Grid 12) := box30328_17_gram374_leftRows.map Grid.ofRows
private theorem box30328_17_gram374_left_eq : splitChild? row30328Orientation.signs box30328_17_gram374_run0 0 0 0 5 (126464569001375) false = box30328_17_gram374_left := by decide +kernel

private def box30328_17_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram374_run0 0 0 0 5 (126464569001375) true).map Grid.toRows)
private def box30328_17_gram374_right : Option (Grid 12) := box30328_17_gram374_rightRows.map Grid.ofRows
private theorem box30328_17_gram374_right_eq : splitChild? row30328Orientation.signs box30328_17_gram374_run0 0 0 0 5 (126464569001375) true = box30328_17_gram374_right := by decide +kernel

private def box30328_17_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram374_left.bind (run row30328Orientation.signs 5 0x72a03120a0b5b0522150))).map Grid.toRows)
private def box30328_17_gram375_run0 : Option (Grid 12) := box30328_17_gram375_run0Rows.map Grid.ofRows
private theorem box30328_17_gram375_run0_eq : (box30328_17_gram374_left.bind (run row30328Orientation.signs 5 0x72a03120a0b5b0522150)) = box30328_17_gram375_run0 := by decide +kernel

private theorem box30328_17_gram375_run : box30328_17_gram374_left.bind (run row30328Orientation.signs 5 0x72a03120a0b5b0522150) = box30328_17_gram375_run0 :=
  box30328_17_gram375_run0_eq

private def box30328_17_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram375_run0 0 0 0 7 (126464569001375) false).map Grid.toRows)
private def box30328_17_gram375_left : Option (Grid 12) := box30328_17_gram375_leftRows.map Grid.ofRows
private theorem box30328_17_gram375_left_eq : splitChild? row30328Orientation.signs box30328_17_gram375_run0 0 0 0 7 (126464569001375) false = box30328_17_gram375_left := by decide +kernel

private def box30328_17_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram375_run0 0 0 0 7 (126464569001375) true).map Grid.toRows)
private def box30328_17_gram375_right : Option (Grid 12) := box30328_17_gram375_rightRows.map Grid.ofRows
private theorem box30328_17_gram375_right_eq : splitChild? row30328Orientation.signs box30328_17_gram375_run0 0 0 0 7 (126464569001375) true = box30328_17_gram375_right := by decide +kernel

private def box30328_17_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram375_left.bind (run row30328Orientation.signs 29 0x8265658386538253637265b05320321063b853b782b6b073317086508230b310657231726072b052b271b07132707210b0a771a5a17272a07120))).map Grid.toRows)
private def box30328_17_gram376_run0 : Option (Grid 12) := box30328_17_gram376_run0Rows.map Grid.ofRows
private theorem box30328_17_gram376_run0_eq : (box30328_17_gram375_left.bind (run row30328Orientation.signs 29 0x8265658386538253637265b05320321063b853b782b6b073317086508230b310657231726072b052b271b07132707210b0a771a5a17272a07120)) = box30328_17_gram376_run0 := by decide +kernel

private theorem box30328_17_gram376_run : box30328_17_gram375_left.bind (run row30328Orientation.signs 29 0x8265658386538253637265b05320321063b853b782b6b073317086508230b310657231726072b052b271b07132707210b0a771a5a17272a07120) = box30328_17_gram376_run0 :=
  box30328_17_gram376_run0_eq

def box30328_17_gram376 : Tree 12 := .close 29 0x8265658386538253637265b05320321063b853b782b6b073317086508230b310657231726072b052b271b07132707210b0a771a5a17272a07120
private theorem box30328_17_gram376_checked : box30328_17_gram376.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram375_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram376_run (by decide +kernel)

private def box30328_17_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram375_right.bind (run row30328Orientation.signs 32 0x327676b572b56385b26565838653637265b05320b210321063b853b7b07331726072b052b271b3a072a032a071a5b073a372a172a072b052b271b3a072a086507120b073a0738073b3a26572a372a072607232707230))).map Grid.toRows)
private def box30328_17_gram377_run0 : Option (Grid 12) := box30328_17_gram377_run0Rows.map Grid.ofRows
private theorem box30328_17_gram377_run0_eq : (box30328_17_gram375_right.bind (run row30328Orientation.signs 32 0x327676b572b56385b26565838653637265b05320b210321063b853b7b07331726072b052b271b3a072a032a071a5b073a372a172a072b052b271b3a072a086507120b073a0738073b3a26572a372a072607232707230)) = box30328_17_gram377_run0 := by decide +kernel

private def box30328_17_gram377_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram377_run0.bind (run row30328Orientation.signs 11 0x327676b572b56385b26565838653637265b05320b210))).map Grid.toRows)
private def box30328_17_gram377_run32 : Option (Grid 12) := box30328_17_gram377_run32Rows.map Grid.ofRows
private theorem box30328_17_gram377_run32_eq : (box30328_17_gram377_run0.bind (run row30328Orientation.signs 11 0x327676b572b56385b26565838653637265b05320b210)) = box30328_17_gram377_run32 := by decide +kernel

private theorem box30328_17_gram377_run : box30328_17_gram375_right.bind (run row30328Orientation.signs 43 0x327676b572b56385b26565838653637265b05320b210321063b853b7b07331726072b052b271b3a072a032a071a5b073a372a172a072b052b271b3a072a086507120b073a0738073b3a26572a372a072607232707230) = box30328_17_gram377_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x327676b572b56385b26565838653637265b05320b210321063b853b7b07331726072b052b271b3a072a032a071a5b073a372a172a072b052b271b3a072a086507120b073a0738073b3a26572a372a072607232707230 box30328_17_gram377_run0_eq (box30328_17_gram377_run32_eq)

def box30328_17_gram377 : Tree 12 := .close 43 0x327676b572b56385b26565838653637265b05320b210321063b853b7b07331726072b052b271b3a072a032a071a5b073a372a172a072b052b271b3a072a086507120b073a0738073b3a26572a372a072607232707230
private theorem box30328_17_gram377_checked : box30328_17_gram377.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram375_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram377_run (by decide +kernel)

def box30328_17_gram375 : Tree 12 := .split 5 0x72a03120a0b5b0522150 0 7 (126464569001375) box30328_17_gram376 box30328_17_gram377
private theorem box30328_17_gram375_checked : box30328_17_gram375.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram374_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram375_run box30328_17_gram375_left_eq box30328_17_gram375_right_eq box30328_17_gram376_checked box30328_17_gram377_checked

private def box30328_17_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram374_right.bind (run row30328Orientation.signs 4 0x3120a0b5b0522150))).map Grid.toRows)
private def box30328_17_gram378_run0 : Option (Grid 12) := box30328_17_gram378_run0Rows.map Grid.ofRows
private theorem box30328_17_gram378_run0_eq : (box30328_17_gram374_right.bind (run row30328Orientation.signs 4 0x3120a0b5b0522150)) = box30328_17_gram378_run0 := by decide +kernel

private theorem box30328_17_gram378_run : box30328_17_gram374_right.bind (run row30328Orientation.signs 4 0x3120a0b5b0522150) = box30328_17_gram378_run0 :=
  box30328_17_gram378_run0_eq

private def box30328_17_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram378_run0 0 0 0 7 (126464569001375) false).map Grid.toRows)
private def box30328_17_gram378_left : Option (Grid 12) := box30328_17_gram378_leftRows.map Grid.ofRows
private theorem box30328_17_gram378_left_eq : splitChild? row30328Orientation.signs box30328_17_gram378_run0 0 0 0 7 (126464569001375) false = box30328_17_gram378_left := by decide +kernel

private def box30328_17_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram378_run0 0 0 0 7 (126464569001375) true).map Grid.toRows)
private def box30328_17_gram378_right : Option (Grid 12) := box30328_17_gram378_rightRows.map Grid.ofRows
private theorem box30328_17_gram378_right_eq : splitChild? row30328Orientation.signs box30328_17_gram378_run0 0 0 0 7 (126464569001375) true = box30328_17_gram378_right := by decide +kernel

private def box30328_17_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram378_left.bind (run row30328Orientation.signs 32 0x652060b880b6658386738073876272a0865063b882b665a3867380738753a25382536572a372637260725310321053b7b073b3a072a031708230a3723172a072b052b271a0513270721071a5a17272a07120))).map Grid.toRows)
private def box30328_17_gram379_run0 : Option (Grid 12) := box30328_17_gram379_run0Rows.map Grid.ofRows
private theorem box30328_17_gram379_run0_eq : (box30328_17_gram378_left.bind (run row30328Orientation.signs 32 0x652060b880b6658386738073876272a0865063b882b665a3867380738753a25382536572a372637260725310321053b7b073b3a072a031708230a3723172a072b052b271a0513270721071a5a17272a07120)) = box30328_17_gram379_run0 := by decide +kernel

private def box30328_17_gram379_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram379_run0.bind (run row30328Orientation.signs 9 0x652060b880b6658386738073876272a08650))).map Grid.toRows)
private def box30328_17_gram379_run32 : Option (Grid 12) := box30328_17_gram379_run32Rows.map Grid.ofRows
private theorem box30328_17_gram379_run32_eq : (box30328_17_gram379_run0.bind (run row30328Orientation.signs 9 0x652060b880b6658386738073876272a08650)) = box30328_17_gram379_run32 := by decide +kernel

private theorem box30328_17_gram379_run : box30328_17_gram378_left.bind (run row30328Orientation.signs 41 0x652060b880b6658386738073876272a0865063b882b665a3867380738753a25382536572a372637260725310321053b7b073b3a072a031708230a3723172a072b052b271a0513270721071a5a17272a07120) = box30328_17_gram379_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x652060b880b6658386738073876272a0865063b882b665a3867380738753a25382536572a372637260725310321053b7b073b3a072a031708230a3723172a072b052b271a0513270721071a5a17272a07120 box30328_17_gram379_run0_eq (box30328_17_gram379_run32_eq)

def box30328_17_gram379 : Tree 12 := .close 41 0x652060b880b6658386738073876272a0865063b882b665a3867380738753a25382536572a372637260725310321053b7b073b3a072a031708230a3723172a072b052b271a0513270721071a5a17272a07120
private theorem box30328_17_gram379_checked : box30328_17_gram379.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram378_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram379_run (by decide +kernel)

private def box30328_17_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram378_right.bind (run row30328Orientation.signs 32 0x6532321063b865838653637265b031505310321063b853b7b0733172b05265a0b3a0b2a072a032a0865071a56572a372a172a0726072b05272a07120b210b2a7b0a5a073807332707230))).map Grid.toRows)
private def box30328_17_gram380_run0 : Option (Grid 12) := box30328_17_gram380_run0Rows.map Grid.ofRows
private theorem box30328_17_gram380_run0_eq : (box30328_17_gram378_right.bind (run row30328Orientation.signs 32 0x6532321063b865838653637265b031505310321063b853b7b0733172b05265a0b3a0b2a072a032a0865071a56572a372a172a0726072b05272a07120b210b2a7b0a5a073807332707230)) = box30328_17_gram380_run0 := by decide +kernel

private def box30328_17_gram380_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram380_run0.bind (run row30328Orientation.signs 5 0x6532321063b865838653))).map Grid.toRows)
private def box30328_17_gram380_run32 : Option (Grid 12) := box30328_17_gram380_run32Rows.map Grid.ofRows
private theorem box30328_17_gram380_run32_eq : (box30328_17_gram380_run0.bind (run row30328Orientation.signs 5 0x6532321063b865838653)) = box30328_17_gram380_run32 := by decide +kernel

private theorem box30328_17_gram380_run : box30328_17_gram378_right.bind (run row30328Orientation.signs 37 0x6532321063b865838653637265b031505310321063b853b7b0733172b05265a0b3a0b2a072a032a0865071a56572a372a172a0726072b05272a07120b210b2a7b0a5a073807332707230) = box30328_17_gram380_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x6532321063b865838653637265b031505310321063b853b7b0733172b05265a0b3a0b2a072a032a0865071a56572a372a172a0726072b05272a07120b210b2a7b0a5a073807332707230 box30328_17_gram380_run0_eq (box30328_17_gram380_run32_eq)

def box30328_17_gram380 : Tree 12 := .close 37 0x6532321063b865838653637265b031505310321063b853b7b0733172b05265a0b3a0b2a072a032a0865071a56572a372a172a0726072b05272a07120b210b2a7b0a5a073807332707230
private theorem box30328_17_gram380_checked : box30328_17_gram380.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram378_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram380_run (by decide +kernel)

def box30328_17_gram378 : Tree 12 := .split 4 0x3120a0b5b0522150 0 7 (126464569001375) box30328_17_gram379 box30328_17_gram380
private theorem box30328_17_gram378_checked : box30328_17_gram378.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram374_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram378_run box30328_17_gram378_left_eq box30328_17_gram378_right_eq box30328_17_gram379_checked box30328_17_gram380_checked

def box30328_17_gram374 : Tree 12 := .split 4 0x71a5a1b5b2a5ba75 0 5 (126464569001375) box30328_17_gram375 box30328_17_gram378
private theorem box30328_17_gram374_checked : box30328_17_gram374.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram373_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram374_run box30328_17_gram374_left_eq box30328_17_gram374_right_eq box30328_17_gram375_checked box30328_17_gram378_checked

private def box30328_17_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram373_right.bind (run row30328Orientation.signs 5 0x65a7b3a7b0a787b5ba75))).map Grid.toRows)
private def box30328_17_gram381_run0 : Option (Grid 12) := box30328_17_gram381_run0Rows.map Grid.ofRows
private theorem box30328_17_gram381_run0_eq : (box30328_17_gram373_right.bind (run row30328Orientation.signs 5 0x65a7b3a7b0a787b5ba75)) = box30328_17_gram381_run0 := by decide +kernel

private theorem box30328_17_gram381_run : box30328_17_gram373_right.bind (run row30328Orientation.signs 5 0x65a7b3a7b0a787b5ba75) = box30328_17_gram381_run0 :=
  box30328_17_gram381_run0_eq

private def box30328_17_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram381_run0 0 0 0 5 (126464569001375) false).map Grid.toRows)
private def box30328_17_gram381_left : Option (Grid 12) := box30328_17_gram381_leftRows.map Grid.ofRows
private theorem box30328_17_gram381_left_eq : splitChild? row30328Orientation.signs box30328_17_gram381_run0 0 0 0 5 (126464569001375) false = box30328_17_gram381_left := by decide +kernel

private def box30328_17_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram381_run0 0 0 0 5 (126464569001375) true).map Grid.toRows)
private def box30328_17_gram381_right : Option (Grid 12) := box30328_17_gram381_rightRows.map Grid.ofRows
private theorem box30328_17_gram381_right_eq : splitChild? row30328Orientation.signs box30328_17_gram381_run0 0 0 0 5 (126464569001375) true = box30328_17_gram381_right := by decide +kernel

private def box30328_17_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram381_left.bind (run row30328Orientation.signs 20 0x6532321063b853b731b76587b3a586758753531053a7a37231723270721071a5a1b7712031202150))).map Grid.toRows)
private def box30328_17_gram382_run0 : Option (Grid 12) := box30328_17_gram382_run0Rows.map Grid.ofRows
private theorem box30328_17_gram382_run0_eq : (box30328_17_gram381_left.bind (run row30328Orientation.signs 20 0x6532321063b853b731b76587b3a586758753531053a7a37231723270721071a5a1b7712031202150)) = box30328_17_gram382_run0 := by decide +kernel

private theorem box30328_17_gram382_run : box30328_17_gram381_left.bind (run row30328Orientation.signs 20 0x6532321063b853b731b76587b3a586758753531053a7a37231723270721071a5a1b7712031202150) = box30328_17_gram382_run0 :=
  box30328_17_gram382_run0_eq

def box30328_17_gram382 : Tree 12 := .close 20 0x6532321063b853b731b76587b3a586758753531053a7a37231723270721071a5a1b7712031202150
private theorem box30328_17_gram382_checked : box30328_17_gram382.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram381_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram382_run (by decide +kernel)

private def box30328_17_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram381_right.bind (run row30328Orientation.signs 9 0x71a572a0a1b7a0b5b05271203120b2102150))).map Grid.toRows)
private def box30328_17_gram383_run0 : Option (Grid 12) := box30328_17_gram383_run0Rows.map Grid.ofRows
private theorem box30328_17_gram383_run0_eq : (box30328_17_gram381_right.bind (run row30328Orientation.signs 9 0x71a572a0a1b7a0b5b05271203120b2102150)) = box30328_17_gram383_run0 := by decide +kernel

private theorem box30328_17_gram383_run : box30328_17_gram381_right.bind (run row30328Orientation.signs 9 0x71a572a0a1b7a0b5b05271203120b2102150) = box30328_17_gram383_run0 :=
  box30328_17_gram383_run0_eq

private def box30328_17_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram383_run0 0 0 0 7 (126464569001375) false).map Grid.toRows)
private def box30328_17_gram383_left : Option (Grid 12) := box30328_17_gram383_leftRows.map Grid.ofRows
private theorem box30328_17_gram383_left_eq : splitChild? row30328Orientation.signs box30328_17_gram383_run0 0 0 0 7 (126464569001375) false = box30328_17_gram383_left := by decide +kernel

private def box30328_17_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram383_run0 0 0 0 7 (126464569001375) true).map Grid.toRows)
private def box30328_17_gram383_right : Option (Grid 12) := box30328_17_gram383_rightRows.map Grid.ofRows
private theorem box30328_17_gram383_right_eq : splitChild? row30328Orientation.signs box30328_17_gram383_run0 0 0 0 7 (126464569001375) true = box30328_17_gram383_right := by decide +kernel

private def box30328_17_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram383_left.bind (run row30328Orientation.signs 10 0x5170715071303172721071a5a172327071207210))).map Grid.toRows)
private def box30328_17_gram384_run0 : Option (Grid 12) := box30328_17_gram384_run0Rows.map Grid.ofRows
private theorem box30328_17_gram384_run0_eq : (box30328_17_gram383_left.bind (run row30328Orientation.signs 10 0x5170715071303172721071a5a172327071207210)) = box30328_17_gram384_run0 := by decide +kernel

private theorem box30328_17_gram384_run : box30328_17_gram383_left.bind (run row30328Orientation.signs 10 0x5170715071303172721071a5a172327071207210) = box30328_17_gram384_run0 :=
  box30328_17_gram384_run0_eq

def box30328_17_gram384 : Tree 12 := .close 10 0x5170715071303172721071a5a172327071207210
private theorem box30328_17_gram384_checked : box30328_17_gram384.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram383_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram384_run (by decide +kernel)

private def box30328_17_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram383_right.bind (run row30328Orientation.signs 32 0x728682767685876587638753865382536372653272a05310321063b853b731b7a2b5b3a5b1a571a5a175a372a172a07272a086508230a12071205310b21053a7b0a7a07380736572a3723172a072607232707230))).map Grid.toRows)
private def box30328_17_gram385_run0 : Option (Grid 12) := box30328_17_gram385_run0Rows.map Grid.ofRows
private theorem box30328_17_gram385_run0_eq : (box30328_17_gram383_right.bind (run row30328Orientation.signs 32 0x728682767685876587638753865382536372653272a05310321063b853b731b7a2b5b3a5b1a571a5a175a372a172a07272a086508230a12071205310b21053a7b0a7a07380736572a3723172a072607232707230)) = box30328_17_gram385_run0 := by decide +kernel

private def box30328_17_gram385_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram385_run0.bind (run row30328Orientation.signs 10 0x7286827676858765876387538653825363726532))).map Grid.toRows)
private def box30328_17_gram385_run32 : Option (Grid 12) := box30328_17_gram385_run32Rows.map Grid.ofRows
private theorem box30328_17_gram385_run32_eq : (box30328_17_gram385_run0.bind (run row30328Orientation.signs 10 0x7286827676858765876387538653825363726532)) = box30328_17_gram385_run32 := by decide +kernel

private theorem box30328_17_gram385_run : box30328_17_gram383_right.bind (run row30328Orientation.signs 42 0x728682767685876587638753865382536372653272a05310321063b853b731b7a2b5b3a5b1a571a5a175a372a172a07272a086508230a12071205310b21053a7b0a7a07380736572a3723172a072607232707230) = box30328_17_gram385_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x728682767685876587638753865382536372653272a05310321063b853b731b7a2b5b3a5b1a571a5a175a372a172a07272a086508230a12071205310b21053a7b0a7a07380736572a3723172a072607232707230 box30328_17_gram385_run0_eq (box30328_17_gram385_run32_eq)

def box30328_17_gram385 : Tree 12 := .close 42 0x728682767685876587638753865382536372653272a05310321063b853b731b7a2b5b3a5b1a571a5a175a372a172a07272a086508230a12071205310b21053a7b0a7a07380736572a3723172a072607232707230
private theorem box30328_17_gram385_checked : box30328_17_gram385.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram383_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram385_run (by decide +kernel)

def box30328_17_gram383 : Tree 12 := .split 9 0x71a572a0a1b7a0b5b05271203120b2102150 0 7 (126464569001375) box30328_17_gram384 box30328_17_gram385
private theorem box30328_17_gram383_checked : box30328_17_gram383.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram381_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram383_run box30328_17_gram383_left_eq box30328_17_gram383_right_eq box30328_17_gram384_checked box30328_17_gram385_checked

def box30328_17_gram381 : Tree 12 := .split 5 0x65a7b3a7b0a787b5ba75 0 5 (126464569001375) box30328_17_gram382 box30328_17_gram383
private theorem box30328_17_gram381_checked : box30328_17_gram381.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram373_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram381_run box30328_17_gram381_left_eq box30328_17_gram381_right_eq box30328_17_gram382_checked box30328_17_gram383_checked

def box30328_17_gram373 : Tree 12 := .split 2 0x63723270 5 7 (-142641634079700) box30328_17_gram374 box30328_17_gram381
private theorem box30328_17_gram373_checked : box30328_17_gram373.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram372_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram373_run box30328_17_gram373_left_eq box30328_17_gram373_right_eq box30328_17_gram374_checked box30328_17_gram381_checked

private def box30328_17_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram372_right.bind (run row30328Orientation.signs 16 0xa07272a0a07272a0a07272a0a07272a0a07272a0a07380736372a07232707230))).map Grid.toRows)
private def box30328_17_gram386_run0 : Option (Grid 12) := box30328_17_gram386_run0Rows.map Grid.ofRows
private theorem box30328_17_gram386_run0_eq : (box30328_17_gram372_right.bind (run row30328Orientation.signs 16 0xa07272a0a07272a0a07272a0a07272a0a07272a0a07380736372a07232707230)) = box30328_17_gram386_run0 := by decide +kernel

private theorem box30328_17_gram386_run : box30328_17_gram372_right.bind (run row30328Orientation.signs 16 0xa07272a0a07272a0a07272a0a07272a0a07272a0a07380736372a07232707230) = box30328_17_gram386_run0 :=
  box30328_17_gram386_run0_eq

private def box30328_17_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram386_run0 0 0 5 7 (-142641634079700) false).map Grid.toRows)
private def box30328_17_gram386_left : Option (Grid 12) := box30328_17_gram386_leftRows.map Grid.ofRows
private theorem box30328_17_gram386_left_eq : splitChild? row30328Orientation.signs box30328_17_gram386_run0 0 0 5 7 (-142641634079700) false = box30328_17_gram386_left := by decide +kernel

private def box30328_17_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram386_run0 0 0 5 7 (-142641634079700) true).map Grid.toRows)
private def box30328_17_gram386_right : Option (Grid 12) := box30328_17_gram386_rightRows.map Grid.ofRows
private theorem box30328_17_gram386_right_eq : splitChild? row30328Orientation.signs box30328_17_gram386_run0 0 0 5 7 (-142641634079700) true = box30328_17_gram386_right := by decide +kernel

private def box30328_17_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram386_left.bind (run row30328Orientation.signs 32 0x70636372607270623270726076306320607363b88653637086506520532063b853b760736052b3a063b8b052b3a0b2a06370327086506572a372a072b052605272a03270b2a7b2a5b0a5ba756572a07272a0))).map Grid.toRows)
private def box30328_17_gram387_run0 : Option (Grid 12) := box30328_17_gram387_run0Rows.map Grid.ofRows
private theorem box30328_17_gram387_run0_eq : (box30328_17_gram386_left.bind (run row30328Orientation.signs 32 0x70636372607270623270726076306320607363b88653637086506520532063b853b760736052b3a063b8b052b3a0b2a06370327086506572a372a072b052605272a03270b2a7b2a5b0a5ba756572a07272a0)) = box30328_17_gram387_run0 := by decide +kernel

private def box30328_17_gram387_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram387_run0.bind (run row30328Orientation.signs 9 0x706363726072706232707260763063206073))).map Grid.toRows)
private def box30328_17_gram387_run32 : Option (Grid 12) := box30328_17_gram387_run32Rows.map Grid.ofRows
private theorem box30328_17_gram387_run32_eq : (box30328_17_gram387_run0.bind (run row30328Orientation.signs 9 0x706363726072706232707260763063206073)) = box30328_17_gram387_run32 := by decide +kernel

private theorem box30328_17_gram387_run : box30328_17_gram386_left.bind (run row30328Orientation.signs 41 0x70636372607270623270726076306320607363b88653637086506520532063b853b760736052b3a063b8b052b3a0b2a06370327086506572a372a072b052605272a03270b2a7b2a5b0a5ba756572a07272a0) = box30328_17_gram387_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x70636372607270623270726076306320607363b88653637086506520532063b853b760736052b3a063b8b052b3a0b2a06370327086506572a372a072b052605272a03270b2a7b2a5b0a5ba756572a07272a0 box30328_17_gram387_run0_eq (box30328_17_gram387_run32_eq)

def box30328_17_gram387 : Tree 12 := .close 41 0x70636372607270623270726076306320607363b88653637086506520532063b853b760736052b3a063b8b052b3a0b2a06370327086506572a372a072b052605272a03270b2a7b2a5b0a5ba756572a07272a0
private theorem box30328_17_gram387_checked : box30328_17_gram387.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram386_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram387_run (by decide +kernel)

private def box30328_17_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram386_right.bind (run row30328Orientation.signs 32 0x7063605263b86587b38786758765873065206073805263b882b6b3a063708650825082308073a372b0526052327065a7b3a7b2a7b0a7b2a687b5ba75a6726572))).map Grid.toRows)
private def box30328_17_gram388_run0 : Option (Grid 12) := box30328_17_gram388_run0Rows.map Grid.ofRows
private theorem box30328_17_gram388_run0_eq : (box30328_17_gram386_right.bind (run row30328Orientation.signs 32 0x7063605263b86587b38786758765873065206073805263b882b6b3a063708650825082308073a372b0526052327065a7b3a7b2a7b0a7b2a687b5ba75a6726572)) = box30328_17_gram388_run0 := by decide +kernel

private theorem box30328_17_gram388_run : box30328_17_gram386_right.bind (run row30328Orientation.signs 32 0x7063605263b86587b38786758765873065206073805263b882b6b3a063708650825082308073a372b0526052327065a7b3a7b2a7b0a7b2a687b5ba75a6726572) = box30328_17_gram388_run0 :=
  box30328_17_gram388_run0_eq

def box30328_17_gram388 : Tree 12 := .close 32 0x7063605263b86587b38786758765873065206073805263b882b6b3a063708650825082308073a372b0526052327065a7b3a7b2a7b0a7b2a687b5ba75a6726572
private theorem box30328_17_gram388_checked : box30328_17_gram388.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram386_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram388_run (by decide +kernel)

def box30328_17_gram386 : Tree 12 := .split 16 0xa07272a0a07272a0a07272a0a07272a0a07272a0a07380736372a07232707230 5 7 (-142641634079700) box30328_17_gram387 box30328_17_gram388
private theorem box30328_17_gram386_checked : box30328_17_gram386.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram372_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram386_run box30328_17_gram386_left_eq box30328_17_gram386_right_eq box30328_17_gram387_checked box30328_17_gram388_checked

def box30328_17_gram372 : Tree 12 := .split 0 0x0 0 7 (137985745758451) box30328_17_gram373 box30328_17_gram386
theorem box30328_17_gram372_checked : box30328_17_gram372.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram371_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram372_run box30328_17_gram372_left_eq box30328_17_gram372_right_eq box30328_17_gram373_checked box30328_17_gram386_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
