module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box01.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box01.Bounds

/-! # Gram checks for row 36647 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_1_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram149_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_1_gram150_run0 : Option (Grid 11) := box36647_1_gram150_run0Rows.map Grid.ofRows
private theorem box36647_1_gram150_run0_eq : (box36647_1_gram149_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_1_gram150_run0 := by decide +kernel

private theorem box36647_1_gram150_run : box36647_1_gram149_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_1_gram150_run0 :=
  box36647_1_gram150_run0_eq

private def box36647_1_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram150_run0 0 0 4 5 (65487321938682) false).map Grid.toRows)
private def box36647_1_gram150_left : Option (Grid 11) := box36647_1_gram150_leftRows.map Grid.ofRows
private theorem box36647_1_gram150_left_eq : splitChild? row36647Orientation.signs box36647_1_gram150_run0 0 0 4 5 (65487321938682) false = box36647_1_gram150_left := by decide +kernel

private def box36647_1_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram150_run0 0 0 4 5 (65487321938682) true).map Grid.toRows)
private def box36647_1_gram150_right : Option (Grid 11) := box36647_1_gram150_rightRows.map Grid.ofRows
private theorem box36647_1_gram150_right_eq : splitChild? row36647Orientation.signs box36647_1_gram150_run0 0 0 4 5 (65487321938682) true = box36647_1_gram150_right := by decide +kernel

private theorem box36647_1_gram151_run : box36647_1_gram150_left.bind (run row36647Orientation.signs 0 0x0) = box36647_1_gram150_left :=
  run_from_zero row36647Orientation.signs 0 box36647_1_gram150_left

private def box36647_1_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram150_left 0 0 4 6 (-169159435637610) false).map Grid.toRows)
private def box36647_1_gram151_left : Option (Grid 11) := box36647_1_gram151_leftRows.map Grid.ofRows
private theorem box36647_1_gram151_left_eq : splitChild? row36647Orientation.signs box36647_1_gram150_left 0 0 4 6 (-169159435637610) false = box36647_1_gram151_left := by decide +kernel

private def box36647_1_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram150_left 0 0 4 6 (-169159435637610) true).map Grid.toRows)
private def box36647_1_gram151_right : Option (Grid 11) := box36647_1_gram151_rightRows.map Grid.ofRows
private theorem box36647_1_gram151_right_eq : splitChild? row36647Orientation.signs box36647_1_gram150_left 0 0 4 6 (-169159435637610) true = box36647_1_gram151_right := by decide +kernel

private def box36647_1_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram151_left.bind (run row36647Orientation.signs 4 0xa9649864a4968694))).map Grid.toRows)
private def box36647_1_gram152_run0 : Option (Grid 11) := box36647_1_gram152_run0Rows.map Grid.ofRows
private theorem box36647_1_gram152_run0_eq : (box36647_1_gram151_left.bind (run row36647Orientation.signs 4 0xa9649864a4968694)) = box36647_1_gram152_run0 := by decide +kernel

private theorem box36647_1_gram152_run : box36647_1_gram151_left.bind (run row36647Orientation.signs 4 0xa9649864a4968694) = box36647_1_gram152_run0 :=
  box36647_1_gram152_run0_eq

private def box36647_1_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram152_run0 0 0 5 6 (117323378788146) false).map Grid.toRows)
private def box36647_1_gram152_left : Option (Grid 11) := box36647_1_gram152_leftRows.map Grid.ofRows
private theorem box36647_1_gram152_left_eq : splitChild? row36647Orientation.signs box36647_1_gram152_run0 0 0 5 6 (117323378788146) false = box36647_1_gram152_left := by decide +kernel

private def box36647_1_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram152_run0 0 0 5 6 (117323378788146) true).map Grid.toRows)
private def box36647_1_gram152_right : Option (Grid 11) := box36647_1_gram152_rightRows.map Grid.ofRows
private theorem box36647_1_gram152_right_eq : splitChild? row36647Orientation.signs box36647_1_gram152_run0 0 0 5 6 (117323378788146) true = box36647_1_gram152_right := by decide +kernel

private def box36647_1_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram152_left.bind (run row36647Orientation.signs 8 0x42a6a4652154a4526452425121a66194915442a6a465a2659564))).map Grid.toRows)
private def box36647_1_gram153_run0 : Option (Grid 11) := box36647_1_gram153_run0Rows.map Grid.ofRows
private theorem box36647_1_gram153_run0_eq : (box36647_1_gram152_left.bind (run row36647Orientation.signs 8 0x42a6a4652154a4526452425121a66194915442a6a465a2659564)) = box36647_1_gram153_run0 := by decide +kernel

private def box36647_1_gram153_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram153_run0.bind (run row36647Orientation.signs 5 0x42a6a4652154a4526452))).map Grid.toRows)
private def box36647_1_gram153_run8 : Option (Grid 11) := box36647_1_gram153_run8Rows.map Grid.ofRows
private theorem box36647_1_gram153_run8_eq : (box36647_1_gram153_run0.bind (run row36647Orientation.signs 5 0x42a6a4652154a4526452)) = box36647_1_gram153_run8 := by decide +kernel

private theorem box36647_1_gram153_run : box36647_1_gram152_left.bind (run row36647Orientation.signs 13 0x42a6a4652154a4526452425121a66194915442a6a465a2659564) = box36647_1_gram153_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x42a6a4652154a4526452425121a66194915442a6a465a2659564 box36647_1_gram153_run0_eq (box36647_1_gram153_run8_eq)

private def box36647_1_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram153_run8 0 0 4 5 (52528307726316) false).map Grid.toRows)
private def box36647_1_gram153_left : Option (Grid 11) := box36647_1_gram153_leftRows.map Grid.ofRows
private theorem box36647_1_gram153_left_eq : splitChild? row36647Orientation.signs box36647_1_gram153_run8 0 0 4 5 (52528307726316) false = box36647_1_gram153_left := by decide +kernel

private def box36647_1_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram153_run8 0 0 4 5 (52528307726316) true).map Grid.toRows)
private def box36647_1_gram153_right : Option (Grid 11) := box36647_1_gram153_rightRows.map Grid.ofRows
private theorem box36647_1_gram153_right_eq : splitChild? row36647Orientation.signs box36647_1_gram153_run8 0 0 4 5 (52528307726316) true = box36647_1_gram153_right := by decide +kernel

private def box36647_1_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram153_left.bind (run row36647Orientation.signs 5 0x61545462615265424251))).map Grid.toRows)
private def box36647_1_gram154_run0 : Option (Grid 11) := box36647_1_gram154_run0Rows.map Grid.ofRows
private theorem box36647_1_gram154_run0_eq : (box36647_1_gram153_left.bind (run row36647Orientation.signs 5 0x61545462615265424251)) = box36647_1_gram154_run0 := by decide +kernel

private theorem box36647_1_gram154_run : box36647_1_gram153_left.bind (run row36647Orientation.signs 5 0x61545462615265424251) = box36647_1_gram154_run0 :=
  box36647_1_gram154_run0_eq

def box36647_1_gram154 : Tree 11 := .close 5 0x61545462615265424251
private theorem box36647_1_gram154_checked : box36647_1_gram154.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram153_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram154_run (by decide +kernel)

private def box36647_1_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram153_right.bind (run row36647Orientation.signs 6 0x615454626452615265424251))).map Grid.toRows)
private def box36647_1_gram155_run0 : Option (Grid 11) := box36647_1_gram155_run0Rows.map Grid.ofRows
private theorem box36647_1_gram155_run0_eq : (box36647_1_gram153_right.bind (run row36647Orientation.signs 6 0x615454626452615265424251)) = box36647_1_gram155_run0 := by decide +kernel

private theorem box36647_1_gram155_run : box36647_1_gram153_right.bind (run row36647Orientation.signs 6 0x615454626452615265424251) = box36647_1_gram155_run0 :=
  box36647_1_gram155_run0_eq

def box36647_1_gram155 : Tree 11 := .close 6 0x615454626452615265424251
private theorem box36647_1_gram155_checked : box36647_1_gram155.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram153_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram155_run (by decide +kernel)

def box36647_1_gram153 : Tree 11 := .split 13 0x42a6a4652154a4526452425121a66194915442a6a465a2659564 4 5 (52528307726316) box36647_1_gram154 box36647_1_gram155
private theorem box36647_1_gram153_checked : box36647_1_gram153.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram152_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram153_run box36647_1_gram153_left_eq box36647_1_gram153_right_eq box36647_1_gram154_checked box36647_1_gram155_checked

private def box36647_1_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram152_right.bind (run row36647Orientation.signs 6 0x615285a6927621a5a2657652))).map Grid.toRows)
private def box36647_1_gram156_run0 : Option (Grid 11) := box36647_1_gram156_run0Rows.map Grid.ofRows
private theorem box36647_1_gram156_run0_eq : (box36647_1_gram152_right.bind (run row36647Orientation.signs 6 0x615285a6927621a5a2657652)) = box36647_1_gram156_run0 := by decide +kernel

private theorem box36647_1_gram156_run : box36647_1_gram152_right.bind (run row36647Orientation.signs 6 0x615285a6927621a5a2657652) = box36647_1_gram156_run0 :=
  box36647_1_gram156_run0_eq

private def box36647_1_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram156_run0 0 0 4 5 (52528307726316) false).map Grid.toRows)
private def box36647_1_gram156_left : Option (Grid 11) := box36647_1_gram156_leftRows.map Grid.ofRows
private theorem box36647_1_gram156_left_eq : splitChild? row36647Orientation.signs box36647_1_gram156_run0 0 0 4 5 (52528307726316) false = box36647_1_gram156_left := by decide +kernel

private def box36647_1_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram156_run0 0 0 4 5 (52528307726316) true).map Grid.toRows)
private def box36647_1_gram156_right : Option (Grid 11) := box36647_1_gram156_rightRows.map Grid.ofRows
private theorem box36647_1_gram156_right_eq : splitChild? row36647Orientation.signs box36647_1_gram156_run0 0 0 4 5 (52528307726316) true = box36647_1_gram156_right := by decide +kernel

private def box36647_1_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram156_left.bind (run row36647Orientation.signs 8 0x429692a6a961615221a6619491549564))).map Grid.toRows)
private def box36647_1_gram157_run0 : Option (Grid 11) := box36647_1_gram157_run0Rows.map Grid.ofRows
private theorem box36647_1_gram157_run0_eq : (box36647_1_gram156_left.bind (run row36647Orientation.signs 8 0x429692a6a961615221a6619491549564)) = box36647_1_gram157_run0 := by decide +kernel

private theorem box36647_1_gram157_run : box36647_1_gram156_left.bind (run row36647Orientation.signs 8 0x429692a6a961615221a6619491549564) = box36647_1_gram157_run0 :=
  box36647_1_gram157_run0_eq

private def box36647_1_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram157_run0 0 0 4 6 (-182118449849976) false).map Grid.toRows)
private def box36647_1_gram157_left : Option (Grid 11) := box36647_1_gram157_leftRows.map Grid.ofRows
private theorem box36647_1_gram157_left_eq : splitChild? row36647Orientation.signs box36647_1_gram157_run0 0 0 4 6 (-182118449849976) false = box36647_1_gram157_left := by decide +kernel

private def box36647_1_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram157_run0 0 0 4 6 (-182118449849976) true).map Grid.toRows)
private def box36647_1_gram157_right : Option (Grid 11) := box36647_1_gram157_rightRows.map Grid.ofRows
private theorem box36647_1_gram157_right_eq : splitChild? row36647Orientation.signs box36647_1_gram157_run0 0 0 4 6 (-182118449849976) true = box36647_1_gram157_right := by decide +kernel

private def box36647_1_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram157_left.bind (run row36647Orientation.signs 8 0x5042504140a840854081a0618041a49881546052a961506185a686a5a16561546152a05140518541502185a681a6a4656194915421544251a496426586949564))).map Grid.toRows)
private def box36647_1_gram158_run0 : Option (Grid 11) := box36647_1_gram158_run0Rows.map Grid.ofRows
private theorem box36647_1_gram158_run0_eq : (box36647_1_gram157_left.bind (run row36647Orientation.signs 8 0x5042504140a840854081a0618041a49881546052a961506185a686a5a16561546152a05140518541502185a681a6a4656194915421544251a496426586949564)) = box36647_1_gram158_run0 := by decide +kernel

private def box36647_1_gram158_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram158_run0.bind (run row36647Orientation.signs 8 0x5042504140a840854081a0618041a49881546052a961506185a686a5a16561546152a05140518541502185a681a6a465))).map Grid.toRows)
private def box36647_1_gram158_run8 : Option (Grid 11) := box36647_1_gram158_run8Rows.map Grid.ofRows
private theorem box36647_1_gram158_run8_eq : (box36647_1_gram158_run0.bind (run row36647Orientation.signs 8 0x5042504140a840854081a0618041a49881546052a961506185a686a5a16561546152a05140518541502185a681a6a465)) = box36647_1_gram158_run8 := by decide +kernel

private def box36647_1_gram158_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram158_run8.bind (run row36647Orientation.signs 8 0x5042504140a840854081a0618041a49881546052a961506185a686a5a1656154))).map Grid.toRows)
private def box36647_1_gram158_run16 : Option (Grid 11) := box36647_1_gram158_run16Rows.map Grid.ofRows
private theorem box36647_1_gram158_run16_eq : (box36647_1_gram158_run8.bind (run row36647Orientation.signs 8 0x5042504140a840854081a0618041a49881546052a961506185a686a5a1656154)) = box36647_1_gram158_run16 := by decide +kernel

private def box36647_1_gram158_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram158_run16.bind (run row36647Orientation.signs 8 0x5042504140a840854081a0618041a498))).map Grid.toRows)
private def box36647_1_gram158_run24 : Option (Grid 11) := box36647_1_gram158_run24Rows.map Grid.ofRows
private theorem box36647_1_gram158_run24_eq : (box36647_1_gram158_run16.bind (run row36647Orientation.signs 8 0x5042504140a840854081a0618041a498)) = box36647_1_gram158_run24 := by decide +kernel

private theorem box36647_1_gram158_run : box36647_1_gram157_left.bind (run row36647Orientation.signs 32 0x5042504140a840854081a0618041a49881546052a961506185a686a5a16561546152a05140518541502185a681a6a4656194915421544251a496426586949564) = box36647_1_gram158_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x5042504140a840854081a0618041a49881546052a961506185a686a5a16561546152a05140518541502185a681a6a4656194915421544251a496426586949564 box36647_1_gram158_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x5042504140a840854081a0618041a49881546052a961506185a686a5a16561546152a05140518541502185a681a6a465 box36647_1_gram158_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x5042504140a840854081a0618041a49881546052a961506185a686a5a1656154 box36647_1_gram158_run16_eq (box36647_1_gram158_run24_eq)))

def box36647_1_gram158 : Tree 11 := .close 32 0x5042504140a840854081a0618041a49881546052a961506185a686a5a16561546152a05140518541502185a681a6a4656194915421544251a496426586949564
private theorem box36647_1_gram158_checked : box36647_1_gram158.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram157_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram158_run (by decide +kernel)

private def box36647_1_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram157_right.bind (run row36647Orientation.signs 3 0x654242514265))).map Grid.toRows)
private def box36647_1_gram159_run0 : Option (Grid 11) := box36647_1_gram159_run0Rows.map Grid.ofRows
private theorem box36647_1_gram159_run0_eq : (box36647_1_gram157_right.bind (run row36647Orientation.signs 3 0x654242514265)) = box36647_1_gram159_run0 := by decide +kernel

private theorem box36647_1_gram159_run : box36647_1_gram157_right.bind (run row36647Orientation.signs 3 0x654242514265) = box36647_1_gram159_run0 :=
  box36647_1_gram159_run0_eq

def box36647_1_gram159 : Tree 11 := .close 3 0x654242514265
private theorem box36647_1_gram159_checked : box36647_1_gram159.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram157_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram159_run (by decide +kernel)

def box36647_1_gram157 : Tree 11 := .split 8 0x429692a6a961615221a6619491549564 4 6 (-182118449849976) box36647_1_gram158 box36647_1_gram159
private theorem box36647_1_gram157_checked : box36647_1_gram157.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram156_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram157_run box36647_1_gram157_left_eq box36647_1_gram157_right_eq box36647_1_gram158_checked box36647_1_gram159_checked

private def box36647_1_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram156_right.bind (run row36647Orientation.signs 8 0x85a6429686a56184915481542154956292a1a9613120321085a6429686a5618491548154956292a1a96185a686a5618491548154956292a1a9613120321085a686a5618491548154956292a1a96185413120321085a686a5915481549562615292a1a961854181a985a686a561949864915421546152a0529542a9614251502185a686a54265215461524251854181a921a9429692a1a961615221a9a961619491549564))).map Grid.toRows)
private def box36647_1_gram160_run0 : Option (Grid 11) := box36647_1_gram160_run0Rows.map Grid.ofRows
private theorem box36647_1_gram160_run0_eq : (box36647_1_gram156_right.bind (run row36647Orientation.signs 8 0x85a6429686a56184915481542154956292a1a9613120321085a6429686a5618491548154956292a1a96185a686a5618491548154956292a1a9613120321085a686a5618491548154956292a1a96185413120321085a686a5915481549562615292a1a961854181a985a686a561949864915421546152a0529542a9614251502185a686a54265215461524251854181a921a9429692a1a961615221a9a961619491549564)) = box36647_1_gram160_run0 := by decide +kernel

private def box36647_1_gram160_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram160_run0.bind (run row36647Orientation.signs 8 0x85a6429686a56184915481542154956292a1a9613120321085a6429686a5618491548154956292a1a96185a686a5618491548154956292a1a9613120321085a686a5618491548154956292a1a96185413120321085a686a5915481549562615292a1a961854181a985a686a561949864915421546152a0529542a9614251502185a686a54265215461524251854181a921a94296))).map Grid.toRows)
private def box36647_1_gram160_run8 : Option (Grid 11) := box36647_1_gram160_run8Rows.map Grid.ofRows
private theorem box36647_1_gram160_run8_eq : (box36647_1_gram160_run0.bind (run row36647Orientation.signs 8 0x85a6429686a56184915481542154956292a1a9613120321085a6429686a5618491548154956292a1a96185a686a5618491548154956292a1a9613120321085a686a5618491548154956292a1a96185413120321085a686a5915481549562615292a1a961854181a985a686a561949864915421546152a0529542a9614251502185a686a54265215461524251854181a921a94296)) = box36647_1_gram160_run8 := by decide +kernel

private def box36647_1_gram160_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram160_run8.bind (run row36647Orientation.signs 8 0x85a6429686a56184915481542154956292a1a9613120321085a6429686a5618491548154956292a1a96185a686a5618491548154956292a1a9613120321085a686a5618491548154956292a1a96185413120321085a686a5915481549562615292a1a961854181a985a686a561949864915421546152a0529542a9614251502185a686a5))).map Grid.toRows)
private def box36647_1_gram160_run16 : Option (Grid 11) := box36647_1_gram160_run16Rows.map Grid.ofRows
private theorem box36647_1_gram160_run16_eq : (box36647_1_gram160_run8.bind (run row36647Orientation.signs 8 0x85a6429686a56184915481542154956292a1a9613120321085a6429686a5618491548154956292a1a96185a686a5618491548154956292a1a9613120321085a686a5618491548154956292a1a96185413120321085a686a5915481549562615292a1a961854181a985a686a561949864915421546152a0529542a9614251502185a686a5)) = box36647_1_gram160_run16 := by decide +kernel

private def box36647_1_gram160_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram160_run16.bind (run row36647Orientation.signs 8 0x85a6429686a56184915481542154956292a1a9613120321085a6429686a5618491548154956292a1a96185a686a5618491548154956292a1a9613120321085a686a5618491548154956292a1a96185413120321085a686a5915481549562615292a1a961854181a985a686a56194986491542154))).map Grid.toRows)
private def box36647_1_gram160_run24 : Option (Grid 11) := box36647_1_gram160_run24Rows.map Grid.ofRows
private theorem box36647_1_gram160_run24_eq : (box36647_1_gram160_run16.bind (run row36647Orientation.signs 8 0x85a6429686a56184915481542154956292a1a9613120321085a6429686a5618491548154956292a1a96185a686a5618491548154956292a1a9613120321085a686a5618491548154956292a1a96185413120321085a686a5915481549562615292a1a961854181a985a686a56194986491542154)) = box36647_1_gram160_run24 := by decide +kernel

private def box36647_1_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram160_run24.bind (run row36647Orientation.signs 8 0x85a6429686a56184915481542154956292a1a9613120321085a6429686a5618491548154956292a1a96185a686a5618491548154956292a1a9613120321085a686a5618491548154956292a1a96185413120321085a686a5915481549562615292a1a961))).map Grid.toRows)
private def box36647_1_gram160_run32 : Option (Grid 11) := box36647_1_gram160_run32Rows.map Grid.ofRows
private theorem box36647_1_gram160_run32_eq : (box36647_1_gram160_run24.bind (run row36647Orientation.signs 8 0x85a6429686a56184915481542154956292a1a9613120321085a6429686a5618491548154956292a1a96185a686a5618491548154956292a1a9613120321085a686a5618491548154956292a1a96185413120321085a686a5915481549562615292a1a961)) = box36647_1_gram160_run32 := by decide +kernel

private def box36647_1_gram160_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram160_run32.bind (run row36647Orientation.signs 8 0x85a6429686a56184915481542154956292a1a9613120321085a6429686a5618491548154956292a1a96185a686a5618491548154956292a1a9613120321085a686a5618491548154956292a1a961854131203210))).map Grid.toRows)
private def box36647_1_gram160_run40 : Option (Grid 11) := box36647_1_gram160_run40Rows.map Grid.ofRows
private theorem box36647_1_gram160_run40_eq : (box36647_1_gram160_run32.bind (run row36647Orientation.signs 8 0x85a6429686a56184915481542154956292a1a9613120321085a6429686a5618491548154956292a1a96185a686a5618491548154956292a1a9613120321085a686a5618491548154956292a1a961854131203210)) = box36647_1_gram160_run40 := by decide +kernel

private def box36647_1_gram160_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram160_run40.bind (run row36647Orientation.signs 8 0x85a6429686a56184915481542154956292a1a9613120321085a6429686a5618491548154956292a1a96185a686a5618491548154956292a1a9613120321085a686a56184))).map Grid.toRows)
private def box36647_1_gram160_run48 : Option (Grid 11) := box36647_1_gram160_run48Rows.map Grid.ofRows
private theorem box36647_1_gram160_run48_eq : (box36647_1_gram160_run40.bind (run row36647Orientation.signs 8 0x85a6429686a56184915481542154956292a1a9613120321085a6429686a5618491548154956292a1a96185a686a5618491548154956292a1a9613120321085a686a56184)) = box36647_1_gram160_run48 := by decide +kernel

private def box36647_1_gram160_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram160_run48.bind (run row36647Orientation.signs 8 0x85a6429686a56184915481542154956292a1a9613120321085a6429686a5618491548154956292a1a96185a686a5618491548154))).map Grid.toRows)
private def box36647_1_gram160_run56 : Option (Grid 11) := box36647_1_gram160_run56Rows.map Grid.ofRows
private theorem box36647_1_gram160_run56_eq : (box36647_1_gram160_run48.bind (run row36647Orientation.signs 8 0x85a6429686a56184915481542154956292a1a9613120321085a6429686a5618491548154956292a1a96185a686a5618491548154)) = box36647_1_gram160_run56 := by decide +kernel

private def box36647_1_gram160_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram160_run56.bind (run row36647Orientation.signs 8 0x85a6429686a56184915481542154956292a1a9613120321085a6429686a5618491548154))).map Grid.toRows)
private def box36647_1_gram160_run64 : Option (Grid 11) := box36647_1_gram160_run64Rows.map Grid.ofRows
private theorem box36647_1_gram160_run64_eq : (box36647_1_gram160_run56.bind (run row36647Orientation.signs 8 0x85a6429686a56184915481542154956292a1a9613120321085a6429686a5618491548154)) = box36647_1_gram160_run64 := by decide +kernel

private def box36647_1_gram160_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram160_run64.bind (run row36647Orientation.signs 8 0x85a6429686a56184915481542154956292a1a961))).map Grid.toRows)
private def box36647_1_gram160_run72 : Option (Grid 11) := box36647_1_gram160_run72Rows.map Grid.ofRows
private theorem box36647_1_gram160_run72_eq : (box36647_1_gram160_run64.bind (run row36647Orientation.signs 8 0x85a6429686a56184915481542154956292a1a961)) = box36647_1_gram160_run72 := by decide +kernel

private def box36647_1_gram160_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram160_run72.bind (run row36647Orientation.signs 2 0x85a64296))).map Grid.toRows)
private def box36647_1_gram160_run80 : Option (Grid 11) := box36647_1_gram160_run80Rows.map Grid.ofRows
private theorem box36647_1_gram160_run80_eq : (box36647_1_gram160_run72.bind (run row36647Orientation.signs 2 0x85a64296)) = box36647_1_gram160_run80 := by decide +kernel

private theorem box36647_1_gram160_run : box36647_1_gram156_right.bind (run row36647Orientation.signs 82 0x85a6429686a56184915481542154956292a1a9613120321085a6429686a5618491548154956292a1a96185a686a5618491548154956292a1a9613120321085a686a5618491548154956292a1a96185413120321085a686a5915481549562615292a1a961854181a985a686a561949864915421546152a0529542a9614251502185a686a54265215461524251854181a921a9429692a1a961615221a9a961619491549564) = box36647_1_gram160_run80 :=
  run_from_eq row36647Orientation.signs 8 74 0x85a6429686a56184915481542154956292a1a9613120321085a6429686a5618491548154956292a1a96185a686a5618491548154956292a1a9613120321085a686a5618491548154956292a1a96185413120321085a686a5915481549562615292a1a961854181a985a686a561949864915421546152a0529542a9614251502185a686a54265215461524251854181a921a9429692a1a961615221a9a961619491549564 box36647_1_gram160_run0_eq (run_from_eq row36647Orientation.signs 8 66 0x85a6429686a56184915481542154956292a1a9613120321085a6429686a5618491548154956292a1a96185a686a5618491548154956292a1a9613120321085a686a5618491548154956292a1a96185413120321085a686a5915481549562615292a1a961854181a985a686a561949864915421546152a0529542a9614251502185a686a54265215461524251854181a921a94296 box36647_1_gram160_run8_eq (run_from_eq row36647Orientation.signs 8 58 0x85a6429686a56184915481542154956292a1a9613120321085a6429686a5618491548154956292a1a96185a686a5618491548154956292a1a9613120321085a686a5618491548154956292a1a96185413120321085a686a5915481549562615292a1a961854181a985a686a561949864915421546152a0529542a9614251502185a686a5 box36647_1_gram160_run16_eq (run_from_eq row36647Orientation.signs 8 50 0x85a6429686a56184915481542154956292a1a9613120321085a6429686a5618491548154956292a1a96185a686a5618491548154956292a1a9613120321085a686a5618491548154956292a1a96185413120321085a686a5915481549562615292a1a961854181a985a686a56194986491542154 box36647_1_gram160_run24_eq (run_from_eq row36647Orientation.signs 8 42 0x85a6429686a56184915481542154956292a1a9613120321085a6429686a5618491548154956292a1a96185a686a5618491548154956292a1a9613120321085a686a5618491548154956292a1a96185413120321085a686a5915481549562615292a1a961 box36647_1_gram160_run32_eq (run_from_eq row36647Orientation.signs 8 34 0x85a6429686a56184915481542154956292a1a9613120321085a6429686a5618491548154956292a1a96185a686a5618491548154956292a1a9613120321085a686a5618491548154956292a1a961854131203210 box36647_1_gram160_run40_eq (run_from_eq row36647Orientation.signs 8 26 0x85a6429686a56184915481542154956292a1a9613120321085a6429686a5618491548154956292a1a96185a686a5618491548154956292a1a9613120321085a686a56184 box36647_1_gram160_run48_eq (run_from_eq row36647Orientation.signs 8 18 0x85a6429686a56184915481542154956292a1a9613120321085a6429686a5618491548154956292a1a96185a686a5618491548154 box36647_1_gram160_run56_eq (run_from_eq row36647Orientation.signs 8 10 0x85a6429686a56184915481542154956292a1a9613120321085a6429686a5618491548154 box36647_1_gram160_run64_eq (run_from_eq row36647Orientation.signs 8 2 0x85a6429686a56184915481542154956292a1a961 box36647_1_gram160_run72_eq (box36647_1_gram160_run80_eq))))))))))

private def box36647_1_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram160_run80 0 0 4 6 (-182118449849976) false).map Grid.toRows)
private def box36647_1_gram160_left : Option (Grid 11) := box36647_1_gram160_leftRows.map Grid.ofRows
private theorem box36647_1_gram160_left_eq : splitChild? row36647Orientation.signs box36647_1_gram160_run80 0 0 4 6 (-182118449849976) false = box36647_1_gram160_left := by decide +kernel

private def box36647_1_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram160_run80 0 0 4 6 (-182118449849976) true).map Grid.toRows)
private def box36647_1_gram160_right : Option (Grid 11) := box36647_1_gram160_rightRows.map Grid.ofRows
private theorem box36647_1_gram160_right_eq : splitChild? row36647Orientation.signs box36647_1_gram160_run80 0 0 4 6 (-182118449849976) true = box36647_1_gram160_right := by decide +kernel

private def box36647_1_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram160_left.bind (run row36647Orientation.signs 8 0xa120a210a16561842154a083a3428061a321a021321043a8429686a5a46561843184925481542154a3929382a45292a1a9618210321081a985a682a6a496429686a58065869461849864956486549154815495626152605293a192a1a9615061502131203210))).map Grid.toRows)
private def box36647_1_gram161_run0 : Option (Grid 11) := box36647_1_gram161_run0Rows.map Grid.ofRows
private theorem box36647_1_gram161_run0_eq : (box36647_1_gram160_left.bind (run row36647Orientation.signs 8 0xa120a210a16561842154a083a3428061a321a021321043a8429686a5a46561843184925481542154a3929382a45292a1a9618210321081a985a682a6a496429686a58065869461849864956486549154815495626152605293a192a1a9615061502131203210)) = box36647_1_gram161_run0 := by decide +kernel

private def box36647_1_gram161_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram161_run0.bind (run row36647Orientation.signs 8 0xa120a210a16561842154a083a3428061a321a021321043a8429686a5a46561843184925481542154a3929382a45292a1a9618210321081a985a682a6a496429686a58065869461849864956486549154815495626152))).map Grid.toRows)
private def box36647_1_gram161_run8 : Option (Grid 11) := box36647_1_gram161_run8Rows.map Grid.ofRows
private theorem box36647_1_gram161_run8_eq : (box36647_1_gram161_run0.bind (run row36647Orientation.signs 8 0xa120a210a16561842154a083a3428061a321a021321043a8429686a5a46561843184925481542154a3929382a45292a1a9618210321081a985a682a6a496429686a58065869461849864956486549154815495626152)) = box36647_1_gram161_run8 := by decide +kernel

private def box36647_1_gram161_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram161_run8.bind (run row36647Orientation.signs 8 0xa120a210a16561842154a083a3428061a321a021321043a8429686a5a46561843184925481542154a3929382a45292a1a9618210321081a985a682a6a496429686a580658694))).map Grid.toRows)
private def box36647_1_gram161_run16 : Option (Grid 11) := box36647_1_gram161_run16Rows.map Grid.ofRows
private theorem box36647_1_gram161_run16_eq : (box36647_1_gram161_run8.bind (run row36647Orientation.signs 8 0xa120a210a16561842154a083a3428061a321a021321043a8429686a5a46561843184925481542154a3929382a45292a1a9618210321081a985a682a6a496429686a580658694)) = box36647_1_gram161_run16 := by decide +kernel

private def box36647_1_gram161_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram161_run16.bind (run row36647Orientation.signs 8 0xa120a210a16561842154a083a3428061a321a021321043a8429686a5a46561843184925481542154a3929382a45292a1a96182103210))).map Grid.toRows)
private def box36647_1_gram161_run24 : Option (Grid 11) := box36647_1_gram161_run24Rows.map Grid.ofRows
private theorem box36647_1_gram161_run24_eq : (box36647_1_gram161_run16.bind (run row36647Orientation.signs 8 0xa120a210a16561842154a083a3428061a321a021321043a8429686a5a46561843184925481542154a3929382a45292a1a96182103210)) = box36647_1_gram161_run24 := by decide +kernel

private def box36647_1_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram161_run24.bind (run row36647Orientation.signs 8 0xa120a210a16561842154a083a3428061a321a021321043a8429686a5a4656184318492548154))).map Grid.toRows)
private def box36647_1_gram161_run32 : Option (Grid 11) := box36647_1_gram161_run32Rows.map Grid.ofRows
private theorem box36647_1_gram161_run32_eq : (box36647_1_gram161_run24.bind (run row36647Orientation.signs 8 0xa120a210a16561842154a083a3428061a321a021321043a8429686a5a4656184318492548154)) = box36647_1_gram161_run32 := by decide +kernel

private def box36647_1_gram161_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram161_run32.bind (run row36647Orientation.signs 8 0xa120a210a16561842154a083a3428061a321a0213210))).map Grid.toRows)
private def box36647_1_gram161_run40 : Option (Grid 11) := box36647_1_gram161_run40Rows.map Grid.ofRows
private theorem box36647_1_gram161_run40_eq : (box36647_1_gram161_run32.bind (run row36647Orientation.signs 8 0xa120a210a16561842154a083a3428061a321a0213210)) = box36647_1_gram161_run40 := by decide +kernel

private def box36647_1_gram161_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram161_run40.bind (run row36647Orientation.signs 3 0xa120a210a165))).map Grid.toRows)
private def box36647_1_gram161_run48 : Option (Grid 11) := box36647_1_gram161_run48Rows.map Grid.ofRows
private theorem box36647_1_gram161_run48_eq : (box36647_1_gram161_run40.bind (run row36647Orientation.signs 3 0xa120a210a165)) = box36647_1_gram161_run48 := by decide +kernel

private theorem box36647_1_gram161_run : box36647_1_gram160_left.bind (run row36647Orientation.signs 51 0xa120a210a16561842154a083a3428061a321a021321043a8429686a5a46561843184925481542154a3929382a45292a1a9618210321081a985a682a6a496429686a58065869461849864956486549154815495626152605293a192a1a9615061502131203210) = box36647_1_gram161_run48 :=
  run_from_eq row36647Orientation.signs 8 43 0xa120a210a16561842154a083a3428061a321a021321043a8429686a5a46561843184925481542154a3929382a45292a1a9618210321081a985a682a6a496429686a58065869461849864956486549154815495626152605293a192a1a9615061502131203210 box36647_1_gram161_run0_eq (run_from_eq row36647Orientation.signs 8 35 0xa120a210a16561842154a083a3428061a321a021321043a8429686a5a46561843184925481542154a3929382a45292a1a9618210321081a985a682a6a496429686a58065869461849864956486549154815495626152 box36647_1_gram161_run8_eq (run_from_eq row36647Orientation.signs 8 27 0xa120a210a16561842154a083a3428061a321a021321043a8429686a5a46561843184925481542154a3929382a45292a1a9618210321081a985a682a6a496429686a580658694 box36647_1_gram161_run16_eq (run_from_eq row36647Orientation.signs 8 19 0xa120a210a16561842154a083a3428061a321a021321043a8429686a5a46561843184925481542154a3929382a45292a1a96182103210 box36647_1_gram161_run24_eq (run_from_eq row36647Orientation.signs 8 11 0xa120a210a16561842154a083a3428061a321a021321043a8429686a5a4656184318492548154 box36647_1_gram161_run32_eq (run_from_eq row36647Orientation.signs 8 3 0xa120a210a16561842154a083a3428061a321a0213210 box36647_1_gram161_run40_eq (box36647_1_gram161_run48_eq))))))

def box36647_1_gram161 : Tree 11 := .close 51 0xa120a210a16561842154a083a3428061a321a021321043a8429686a5a46561843184925481542154a3929382a45292a1a9618210321081a985a682a6a496429686a58065869461849864956486549154815495626152605293a192a1a9615061502131203210
private theorem box36647_1_gram161_checked : box36647_1_gram161.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram160_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram161_run (by decide +kernel)

private def box36647_1_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram160_right.bind (run row36647Orientation.signs 8 0x42969264925495626452654292a1a961))).map Grid.toRows)
private def box36647_1_gram162_run0 : Option (Grid 11) := box36647_1_gram162_run0Rows.map Grid.ofRows
private theorem box36647_1_gram162_run0_eq : (box36647_1_gram160_right.bind (run row36647Orientation.signs 8 0x42969264925495626452654292a1a961)) = box36647_1_gram162_run0 := by decide +kernel

private theorem box36647_1_gram162_run : box36647_1_gram160_right.bind (run row36647Orientation.signs 8 0x42969264925495626452654292a1a961) = box36647_1_gram162_run0 :=
  box36647_1_gram162_run0_eq

def box36647_1_gram162 : Tree 11 := .close 8 0x42969264925495626452654292a1a961
private theorem box36647_1_gram162_checked : box36647_1_gram162.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram160_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram162_run (by decide +kernel)

def box36647_1_gram160 : Tree 11 := .split 82 0x85a6429686a56184915481542154956292a1a9613120321085a6429686a5618491548154956292a1a96185a686a5618491548154956292a1a9613120321085a686a5618491548154956292a1a96185413120321085a686a5915481549562615292a1a961854181a985a686a561949864915421546152a0529542a9614251502185a686a54265215461524251854181a921a9429692a1a961615221a9a961619491549564 4 6 (-182118449849976) box36647_1_gram161 box36647_1_gram162
private theorem box36647_1_gram160_checked : box36647_1_gram160.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram156_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram160_run box36647_1_gram160_left_eq box36647_1_gram160_right_eq box36647_1_gram161_checked box36647_1_gram162_checked

def box36647_1_gram156 : Tree 11 := .split 6 0x615285a6927621a5a2657652 4 5 (52528307726316) box36647_1_gram157 box36647_1_gram160
private theorem box36647_1_gram156_checked : box36647_1_gram156.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram152_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram156_run box36647_1_gram156_left_eq box36647_1_gram156_right_eq box36647_1_gram157_checked box36647_1_gram160_checked

def box36647_1_gram152 : Tree 11 := .split 4 0xa9649864a4968694 5 6 (117323378788146) box36647_1_gram153 box36647_1_gram156
private theorem box36647_1_gram152_checked : box36647_1_gram152.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram151_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram152_run box36647_1_gram152_left_eq box36647_1_gram152_right_eq box36647_1_gram153_checked box36647_1_gram156_checked

private def box36647_1_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram151_right.bind (run row36647Orientation.signs 4 0x6194915442a69564))).map Grid.toRows)
private def box36647_1_gram163_run0 : Option (Grid 11) := box36647_1_gram163_run0Rows.map Grid.ofRows
private theorem box36647_1_gram163_run0_eq : (box36647_1_gram151_right.bind (run row36647Orientation.signs 4 0x6194915442a69564)) = box36647_1_gram163_run0 := by decide +kernel

private theorem box36647_1_gram163_run : box36647_1_gram151_right.bind (run row36647Orientation.signs 4 0x6194915442a69564) = box36647_1_gram163_run0 :=
  box36647_1_gram163_run0_eq

private def box36647_1_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram163_run0 0 0 5 6 (117323378788146) false).map Grid.toRows)
private def box36647_1_gram163_left : Option (Grid 11) := box36647_1_gram163_leftRows.map Grid.ofRows
private theorem box36647_1_gram163_left_eq : splitChild? row36647Orientation.signs box36647_1_gram163_run0 0 0 5 6 (117323378788146) false = box36647_1_gram163_left := by decide +kernel

private def box36647_1_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram163_run0 0 0 5 6 (117323378788146) true).map Grid.toRows)
private def box36647_1_gram163_right : Option (Grid 11) := box36647_1_gram163_rightRows.map Grid.ofRows
private theorem box36647_1_gram163_right_eq : splitChild? row36647Orientation.signs box36647_1_gram163_run0 0 0 5 6 (117323378788146) true = box36647_1_gram163_right := by decide +kernel

private def box36647_1_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram163_left.bind (run row36647Orientation.signs 5 0x6542425121a6a2654265))).map Grid.toRows)
private def box36647_1_gram164_run0 : Option (Grid 11) := box36647_1_gram164_run0Rows.map Grid.ofRows
private theorem box36647_1_gram164_run0_eq : (box36647_1_gram163_left.bind (run row36647Orientation.signs 5 0x6542425121a6a2654265)) = box36647_1_gram164_run0 := by decide +kernel

private theorem box36647_1_gram164_run : box36647_1_gram163_left.bind (run row36647Orientation.signs 5 0x6542425121a6a2654265) = box36647_1_gram164_run0 :=
  box36647_1_gram164_run0_eq

def box36647_1_gram164 : Tree 11 := .close 5 0x6542425121a6a2654265
private theorem box36647_1_gram164_checked : box36647_1_gram164.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram163_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram164_run (by decide +kernel)

private def box36647_1_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram163_right.bind (run row36647Orientation.signs 7 0x6542425121a64265615242a6a265))).map Grid.toRows)
private def box36647_1_gram165_run0 : Option (Grid 11) := box36647_1_gram165_run0Rows.map Grid.ofRows
private theorem box36647_1_gram165_run0_eq : (box36647_1_gram163_right.bind (run row36647Orientation.signs 7 0x6542425121a64265615242a6a265)) = box36647_1_gram165_run0 := by decide +kernel

private theorem box36647_1_gram165_run : box36647_1_gram163_right.bind (run row36647Orientation.signs 7 0x6542425121a64265615242a6a265) = box36647_1_gram165_run0 :=
  box36647_1_gram165_run0_eq

def box36647_1_gram165 : Tree 11 := .close 7 0x6542425121a64265615242a6a265
private theorem box36647_1_gram165_checked : box36647_1_gram165.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram163_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram165_run (by decide +kernel)

def box36647_1_gram163 : Tree 11 := .split 4 0x6194915442a69564 5 6 (117323378788146) box36647_1_gram164 box36647_1_gram165
private theorem box36647_1_gram163_checked : box36647_1_gram163.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram151_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram163_run box36647_1_gram163_left_eq box36647_1_gram163_right_eq box36647_1_gram164_checked box36647_1_gram165_checked

def box36647_1_gram151 : Tree 11 := .split 0 0x0 4 6 (-169159435637610) box36647_1_gram152 box36647_1_gram163
private theorem box36647_1_gram151_checked : box36647_1_gram151.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram150_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram151_run box36647_1_gram151_left_eq box36647_1_gram151_right_eq box36647_1_gram152_checked box36647_1_gram163_checked

private theorem box36647_1_gram166_run : box36647_1_gram150_right.bind (run row36647Orientation.signs 0 0x0) = box36647_1_gram150_right :=
  run_from_zero row36647Orientation.signs 0 box36647_1_gram150_right

private def box36647_1_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram150_right 0 0 4 6 (-169159435637610) false).map Grid.toRows)
private def box36647_1_gram166_left : Option (Grid 11) := box36647_1_gram166_leftRows.map Grid.ofRows
private theorem box36647_1_gram166_left_eq : splitChild? row36647Orientation.signs box36647_1_gram150_right 0 0 4 6 (-169159435637610) false = box36647_1_gram166_left := by decide +kernel

private def box36647_1_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram150_right 0 0 4 6 (-169159435637610) true).map Grid.toRows)
private def box36647_1_gram166_right : Option (Grid 11) := box36647_1_gram166_rightRows.map Grid.ofRows
private theorem box36647_1_gram166_right_eq : splitChild? row36647Orientation.signs box36647_1_gram150_right 0 0 4 6 (-169159435637610) true = box36647_1_gram166_right := by decide +kernel

private def box36647_1_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram166_left.bind (run row36647Orientation.signs 3 0x9864a4968694))).map Grid.toRows)
private def box36647_1_gram167_run0 : Option (Grid 11) := box36647_1_gram167_run0Rows.map Grid.ofRows
private theorem box36647_1_gram167_run0_eq : (box36647_1_gram166_left.bind (run row36647Orientation.signs 3 0x9864a4968694)) = box36647_1_gram167_run0 := by decide +kernel

private theorem box36647_1_gram167_run : box36647_1_gram166_left.bind (run row36647Orientation.signs 3 0x9864a4968694) = box36647_1_gram167_run0 :=
  box36647_1_gram167_run0_eq

private def box36647_1_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram167_run0 0 0 5 6 (117323378788146) false).map Grid.toRows)
private def box36647_1_gram167_left : Option (Grid 11) := box36647_1_gram167_leftRows.map Grid.ofRows
private theorem box36647_1_gram167_left_eq : splitChild? row36647Orientation.signs box36647_1_gram167_run0 0 0 5 6 (117323378788146) false = box36647_1_gram167_left := by decide +kernel

private def box36647_1_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram167_run0 0 0 5 6 (117323378788146) true).map Grid.toRows)
private def box36647_1_gram167_right : Option (Grid 11) := box36647_1_gram167_rightRows.map Grid.ofRows
private theorem box36647_1_gram167_right_eq : splitChild? row36647Orientation.signs box36647_1_gram167_run0 0 0 5 6 (117323378788146) true = box36647_1_gram167_right := by decide +kernel

private def box36647_1_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram167_left.bind (run row36647Orientation.signs 3 0x42a6a2659564))).map Grid.toRows)
private def box36647_1_gram168_run0 : Option (Grid 11) := box36647_1_gram168_run0Rows.map Grid.ofRows
private theorem box36647_1_gram168_run0_eq : (box36647_1_gram167_left.bind (run row36647Orientation.signs 3 0x42a6a2659564)) = box36647_1_gram168_run0 := by decide +kernel

private theorem box36647_1_gram168_run : box36647_1_gram167_left.bind (run row36647Orientation.signs 3 0x42a6a2659564) = box36647_1_gram168_run0 :=
  box36647_1_gram168_run0_eq

private def box36647_1_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram168_run0 0 0 4 5 (78446336151048) false).map Grid.toRows)
private def box36647_1_gram168_left : Option (Grid 11) := box36647_1_gram168_leftRows.map Grid.ofRows
private theorem box36647_1_gram168_left_eq : splitChild? row36647Orientation.signs box36647_1_gram168_run0 0 0 4 5 (78446336151048) false = box36647_1_gram168_left := by decide +kernel

private def box36647_1_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram168_run0 0 0 4 5 (78446336151048) true).map Grid.toRows)
private def box36647_1_gram168_right : Option (Grid 11) := box36647_1_gram168_rightRows.map Grid.ofRows
private theorem box36647_1_gram168_right_eq : splitChild? row36647Orientation.signs box36647_1_gram168_run0 0 0 4 5 (78446336151048) true = box36647_1_gram168_right := by decide +kernel

private def box36647_1_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram168_left.bind (run row36647Orientation.signs 8 0x5461615461526542425142a62154a452425121a6a465426561949154))).map Grid.toRows)
private def box36647_1_gram169_run0 : Option (Grid 11) := box36647_1_gram169_run0Rows.map Grid.ofRows
private theorem box36647_1_gram169_run0_eq : (box36647_1_gram168_left.bind (run row36647Orientation.signs 8 0x5461615461526542425142a62154a452425121a6a465426561949154)) = box36647_1_gram169_run0 := by decide +kernel

private def box36647_1_gram169_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram169_run0.bind (run row36647Orientation.signs 6 0x5461615461526542425142a6))).map Grid.toRows)
private def box36647_1_gram169_run8 : Option (Grid 11) := box36647_1_gram169_run8Rows.map Grid.ofRows
private theorem box36647_1_gram169_run8_eq : (box36647_1_gram169_run0.bind (run row36647Orientation.signs 6 0x5461615461526542425142a6)) = box36647_1_gram169_run8 := by decide +kernel

private theorem box36647_1_gram169_run : box36647_1_gram168_left.bind (run row36647Orientation.signs 14 0x5461615461526542425142a62154a452425121a6a465426561949154) = box36647_1_gram169_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x5461615461526542425142a62154a452425121a6a465426561949154 box36647_1_gram169_run0_eq (box36647_1_gram169_run8_eq)

def box36647_1_gram169 : Tree 11 := .close 14 0x5461615461526542425142a62154a452425121a6a465426561949154
private theorem box36647_1_gram169_checked : box36647_1_gram169.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram168_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram169_run (by decide +kernel)

private def box36647_1_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram168_right.bind (run row36647Orientation.signs 8 0x81a94296927686a5986491649154854292a1a9619561765182a5a1652165915461549561618491548154a052854250429561405150213120321082a52165618491548154854282a686a58542956185413120321082a686a561848154615285424251854181a982a686a52154a961425185a621a66184854181a9a961615221a66194a96491549564))).map Grid.toRows)
private def box36647_1_gram170_run0 : Option (Grid 11) := box36647_1_gram170_run0Rows.map Grid.ofRows
private theorem box36647_1_gram170_run0_eq : (box36647_1_gram168_right.bind (run row36647Orientation.signs 8 0x81a94296927686a5986491649154854292a1a9619561765182a5a1652165915461549561618491548154a052854250429561405150213120321082a52165618491548154854282a686a58542956185413120321082a686a561848154615285424251854181a982a686a52154a961425185a621a66184854181a9a961615221a66194a96491549564)) = box36647_1_gram170_run0 := by decide +kernel

private def box36647_1_gram170_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram170_run0.bind (run row36647Orientation.signs 8 0x81a94296927686a5986491649154854292a1a9619561765182a5a1652165915461549561618491548154a052854250429561405150213120321082a52165618491548154854282a686a58542956185413120321082a686a561848154615285424251854181a982a686a52154a961425185a621a661848541))).map Grid.toRows)
private def box36647_1_gram170_run8 : Option (Grid 11) := box36647_1_gram170_run8Rows.map Grid.ofRows
private theorem box36647_1_gram170_run8_eq : (box36647_1_gram170_run0.bind (run row36647Orientation.signs 8 0x81a94296927686a5986491649154854292a1a9619561765182a5a1652165915461549561618491548154a052854250429561405150213120321082a52165618491548154854282a686a58542956185413120321082a686a561848154615285424251854181a982a686a52154a961425185a621a661848541)) = box36647_1_gram170_run8 := by decide +kernel

private def box36647_1_gram170_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram170_run8.bind (run row36647Orientation.signs 8 0x81a94296927686a5986491649154854292a1a9619561765182a5a1652165915461549561618491548154a052854250429561405150213120321082a52165618491548154854282a686a58542956185413120321082a686a561848154615285424251854181a982a6))).map Grid.toRows)
private def box36647_1_gram170_run16 : Option (Grid 11) := box36647_1_gram170_run16Rows.map Grid.ofRows
private theorem box36647_1_gram170_run16_eq : (box36647_1_gram170_run8.bind (run row36647Orientation.signs 8 0x81a94296927686a5986491649154854292a1a9619561765182a5a1652165915461549561618491548154a052854250429561405150213120321082a52165618491548154854282a686a58542956185413120321082a686a561848154615285424251854181a982a6)) = box36647_1_gram170_run16 := by decide +kernel

private def box36647_1_gram170_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram170_run16.bind (run row36647Orientation.signs 8 0x81a94296927686a5986491649154854292a1a9619561765182a5a1652165915461549561618491548154a052854250429561405150213120321082a52165618491548154854282a686a58542956185413120321082a686a5))).map Grid.toRows)
private def box36647_1_gram170_run24 : Option (Grid 11) := box36647_1_gram170_run24Rows.map Grid.ofRows
private theorem box36647_1_gram170_run24_eq : (box36647_1_gram170_run16.bind (run row36647Orientation.signs 8 0x81a94296927686a5986491649154854292a1a9619561765182a5a1652165915461549561618491548154a052854250429561405150213120321082a52165618491548154854282a686a58542956185413120321082a686a5)) = box36647_1_gram170_run24 := by decide +kernel

private def box36647_1_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram170_run24.bind (run row36647Orientation.signs 8 0x81a94296927686a5986491649154854292a1a9619561765182a5a1652165915461549561618491548154a052854250429561405150213120321082a52165618491548154854282a6))).map Grid.toRows)
private def box36647_1_gram170_run32 : Option (Grid 11) := box36647_1_gram170_run32Rows.map Grid.ofRows
private theorem box36647_1_gram170_run32_eq : (box36647_1_gram170_run24.bind (run row36647Orientation.signs 8 0x81a94296927686a5986491649154854292a1a9619561765182a5a1652165915461549561618491548154a052854250429561405150213120321082a52165618491548154854282a6)) = box36647_1_gram170_run32 := by decide +kernel

private def box36647_1_gram170_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram170_run32.bind (run row36647Orientation.signs 8 0x81a94296927686a5986491649154854292a1a9619561765182a5a1652165915461549561618491548154a052854250429561405150213120))).map Grid.toRows)
private def box36647_1_gram170_run40 : Option (Grid 11) := box36647_1_gram170_run40Rows.map Grid.ofRows
private theorem box36647_1_gram170_run40_eq : (box36647_1_gram170_run32.bind (run row36647Orientation.signs 8 0x81a94296927686a5986491649154854292a1a9619561765182a5a1652165915461549561618491548154a052854250429561405150213120)) = box36647_1_gram170_run40 := by decide +kernel

private def box36647_1_gram170_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram170_run40.bind (run row36647Orientation.signs 8 0x81a94296927686a5986491649154854292a1a9619561765182a5a165216591546154956161849154))).map Grid.toRows)
private def box36647_1_gram170_run48 : Option (Grid 11) := box36647_1_gram170_run48Rows.map Grid.ofRows
private theorem box36647_1_gram170_run48_eq : (box36647_1_gram170_run40.bind (run row36647Orientation.signs 8 0x81a94296927686a5986491649154854292a1a9619561765182a5a165216591546154956161849154)) = box36647_1_gram170_run48 := by decide +kernel

private def box36647_1_gram170_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram170_run48.bind (run row36647Orientation.signs 8 0x81a94296927686a5986491649154854292a1a96195617651))).map Grid.toRows)
private def box36647_1_gram170_run56 : Option (Grid 11) := box36647_1_gram170_run56Rows.map Grid.ofRows
private theorem box36647_1_gram170_run56_eq : (box36647_1_gram170_run48.bind (run row36647Orientation.signs 8 0x81a94296927686a5986491649154854292a1a96195617651)) = box36647_1_gram170_run56 := by decide +kernel

private def box36647_1_gram170_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram170_run56.bind (run row36647Orientation.signs 4 0x81a94296927686a5))).map Grid.toRows)
private def box36647_1_gram170_run64 : Option (Grid 11) := box36647_1_gram170_run64Rows.map Grid.ofRows
private theorem box36647_1_gram170_run64_eq : (box36647_1_gram170_run56.bind (run row36647Orientation.signs 4 0x81a94296927686a5)) = box36647_1_gram170_run64 := by decide +kernel

private theorem box36647_1_gram170_run : box36647_1_gram168_right.bind (run row36647Orientation.signs 68 0x81a94296927686a5986491649154854292a1a9619561765182a5a1652165915461549561618491548154a052854250429561405150213120321082a52165618491548154854282a686a58542956185413120321082a686a561848154615285424251854181a982a686a52154a961425185a621a66184854181a9a961615221a66194a96491549564) = box36647_1_gram170_run64 :=
  run_from_eq row36647Orientation.signs 8 60 0x81a94296927686a5986491649154854292a1a9619561765182a5a1652165915461549561618491548154a052854250429561405150213120321082a52165618491548154854282a686a58542956185413120321082a686a561848154615285424251854181a982a686a52154a961425185a621a66184854181a9a961615221a66194a96491549564 box36647_1_gram170_run0_eq (run_from_eq row36647Orientation.signs 8 52 0x81a94296927686a5986491649154854292a1a9619561765182a5a1652165915461549561618491548154a052854250429561405150213120321082a52165618491548154854282a686a58542956185413120321082a686a561848154615285424251854181a982a686a52154a961425185a621a661848541 box36647_1_gram170_run8_eq (run_from_eq row36647Orientation.signs 8 44 0x81a94296927686a5986491649154854292a1a9619561765182a5a1652165915461549561618491548154a052854250429561405150213120321082a52165618491548154854282a686a58542956185413120321082a686a561848154615285424251854181a982a6 box36647_1_gram170_run16_eq (run_from_eq row36647Orientation.signs 8 36 0x81a94296927686a5986491649154854292a1a9619561765182a5a1652165915461549561618491548154a052854250429561405150213120321082a52165618491548154854282a686a58542956185413120321082a686a5 box36647_1_gram170_run24_eq (run_from_eq row36647Orientation.signs 8 28 0x81a94296927686a5986491649154854292a1a9619561765182a5a1652165915461549561618491548154a052854250429561405150213120321082a52165618491548154854282a6 box36647_1_gram170_run32_eq (run_from_eq row36647Orientation.signs 8 20 0x81a94296927686a5986491649154854292a1a9619561765182a5a1652165915461549561618491548154a052854250429561405150213120 box36647_1_gram170_run40_eq (run_from_eq row36647Orientation.signs 8 12 0x81a94296927686a5986491649154854292a1a9619561765182a5a165216591546154956161849154 box36647_1_gram170_run48_eq (run_from_eq row36647Orientation.signs 8 4 0x81a94296927686a5986491649154854292a1a96195617651 box36647_1_gram170_run56_eq (box36647_1_gram170_run64_eq))))))))

private def box36647_1_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram170_run64 0 0 4 6 (-182118449849976) false).map Grid.toRows)
private def box36647_1_gram170_left : Option (Grid 11) := box36647_1_gram170_leftRows.map Grid.ofRows
private theorem box36647_1_gram170_left_eq : splitChild? row36647Orientation.signs box36647_1_gram170_run64 0 0 4 6 (-182118449849976) false = box36647_1_gram170_left := by decide +kernel

private def box36647_1_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram170_run64 0 0 4 6 (-182118449849976) true).map Grid.toRows)
private def box36647_1_gram170_right : Option (Grid 11) := box36647_1_gram170_rightRows.map Grid.ofRows
private theorem box36647_1_gram170_right_eq : splitChild? row36647Orientation.signs box36647_1_gram170_run64 0 0 4 6 (-182118449849976) true = box36647_1_gram170_right := by decide +kernel

private def box36647_1_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram170_left.bind (run row36647Orientation.signs 8 0x438243528210321081a980a95397829642969276a165618431849864926491648164a0837692956293a192a18691a391a96198618041a02131203210))).map Grid.toRows)
private def box36647_1_gram171_run0 : Option (Grid 11) := box36647_1_gram171_run0Rows.map Grid.ofRows
private theorem box36647_1_gram171_run0_eq : (box36647_1_gram170_left.bind (run row36647Orientation.signs 8 0x438243528210321081a980a95397829642969276a165618431849864926491648164a0837692956293a192a18691a391a96198618041a02131203210)) = box36647_1_gram171_run0 := by decide +kernel

private def box36647_1_gram171_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram171_run0.bind (run row36647Orientation.signs 8 0x438243528210321081a980a95397829642969276a165618431849864926491648164a0837692956293a192a1))).map Grid.toRows)
private def box36647_1_gram171_run8 : Option (Grid 11) := box36647_1_gram171_run8Rows.map Grid.ofRows
private theorem box36647_1_gram171_run8_eq : (box36647_1_gram171_run0.bind (run row36647Orientation.signs 8 0x438243528210321081a980a95397829642969276a165618431849864926491648164a0837692956293a192a1)) = box36647_1_gram171_run8 := by decide +kernel

private def box36647_1_gram171_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram171_run8.bind (run row36647Orientation.signs 8 0x438243528210321081a980a95397829642969276a165618431849864))).map Grid.toRows)
private def box36647_1_gram171_run16 : Option (Grid 11) := box36647_1_gram171_run16Rows.map Grid.ofRows
private theorem box36647_1_gram171_run16_eq : (box36647_1_gram171_run8.bind (run row36647Orientation.signs 8 0x438243528210321081a980a95397829642969276a165618431849864)) = box36647_1_gram171_run16 := by decide +kernel

private def box36647_1_gram171_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram171_run16.bind (run row36647Orientation.signs 6 0x438243528210321081a980a9))).map Grid.toRows)
private def box36647_1_gram171_run24 : Option (Grid 11) := box36647_1_gram171_run24Rows.map Grid.ofRows
private theorem box36647_1_gram171_run24_eq : (box36647_1_gram171_run16.bind (run row36647Orientation.signs 6 0x438243528210321081a980a9)) = box36647_1_gram171_run24 := by decide +kernel

private theorem box36647_1_gram171_run : box36647_1_gram170_left.bind (run row36647Orientation.signs 30 0x438243528210321081a980a95397829642969276a165618431849864926491648164a0837692956293a192a18691a391a96198618041a02131203210) = box36647_1_gram171_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x438243528210321081a980a95397829642969276a165618431849864926491648164a0837692956293a192a18691a391a96198618041a02131203210 box36647_1_gram171_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x438243528210321081a980a95397829642969276a165618431849864926491648164a0837692956293a192a1 box36647_1_gram171_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x438243528210321081a980a95397829642969276a165618431849864 box36647_1_gram171_run16_eq (box36647_1_gram171_run24_eq)))

def box36647_1_gram171 : Tree 11 := .close 30 0x438243528210321081a980a95397829642969276a165618431849864926491648164a0837692956293a192a18691a391a96198618041a02131203210
private theorem box36647_1_gram171_checked : box36647_1_gram171.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram170_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram171_run (by decide +kernel)

private def box36647_1_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram170_right.bind (run row36647Orientation.signs 3 0x615465425461))).map Grid.toRows)
private def box36647_1_gram172_run0 : Option (Grid 11) := box36647_1_gram172_run0Rows.map Grid.ofRows
private theorem box36647_1_gram172_run0_eq : (box36647_1_gram170_right.bind (run row36647Orientation.signs 3 0x615465425461)) = box36647_1_gram172_run0 := by decide +kernel

private theorem box36647_1_gram172_run : box36647_1_gram170_right.bind (run row36647Orientation.signs 3 0x615465425461) = box36647_1_gram172_run0 :=
  box36647_1_gram172_run0_eq

def box36647_1_gram172 : Tree 11 := .close 3 0x615465425461
private theorem box36647_1_gram172_checked : box36647_1_gram172.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram170_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram172_run (by decide +kernel)

def box36647_1_gram170 : Tree 11 := .split 68 0x81a94296927686a5986491649154854292a1a9619561765182a5a1652165915461549561618491548154a052854250429561405150213120321082a52165618491548154854282a686a58542956185413120321082a686a561848154615285424251854181a982a686a52154a961425185a621a66184854181a9a961615221a66194a96491549564 4 6 (-182118449849976) box36647_1_gram171 box36647_1_gram172
private theorem box36647_1_gram170_checked : box36647_1_gram170.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram168_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram170_run box36647_1_gram170_left_eq box36647_1_gram170_right_eq box36647_1_gram171_checked box36647_1_gram172_checked

def box36647_1_gram168 : Tree 11 := .split 3 0x42a6a2659564 4 5 (78446336151048) box36647_1_gram169 box36647_1_gram170
private theorem box36647_1_gram168_checked : box36647_1_gram168.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram167_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram168_run box36647_1_gram168_left_eq box36647_1_gram168_right_eq box36647_1_gram169_checked box36647_1_gram170_checked

private def box36647_1_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram167_right.bind (run row36647Orientation.signs 8 0x21a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a9a964a452429692a14251a964915471a2927621a5a26595647652))).map Grid.toRows)
private def box36647_1_gram173_run0 : Option (Grid 11) := box36647_1_gram173_run0Rows.map Grid.ofRows
private theorem box36647_1_gram173_run0_eq : (box36647_1_gram167_right.bind (run row36647Orientation.signs 8 0x21a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a9a964a452429692a14251a964915471a2927621a5a26595647652)) = box36647_1_gram173_run0 := by decide +kernel

private def box36647_1_gram173_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram173_run0.bind (run row36647Orientation.signs 8 0x21a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a9a964a452429692a14251))).map Grid.toRows)
private def box36647_1_gram173_run8 : Option (Grid 11) := box36647_1_gram173_run8Rows.map Grid.ofRows
private theorem box36647_1_gram173_run8_eq : (box36647_1_gram173_run0.bind (run row36647Orientation.signs 8 0x21a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a9a964a452429692a14251)) = box36647_1_gram173_run8 := by decide +kernel

private def box36647_1_gram173_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram173_run8.bind (run row36647Orientation.signs 8 0x21a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a452))).map Grid.toRows)
private def box36647_1_gram173_run16 : Option (Grid 11) := box36647_1_gram173_run16Rows.map Grid.ofRows
private theorem box36647_1_gram173_run16_eq : (box36647_1_gram173_run8.bind (run row36647Orientation.signs 8 0x21a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a452)) = box36647_1_gram173_run16 := by decide +kernel

private def box36647_1_gram173_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram173_run16.bind (run row36647Orientation.signs 8 0x21a94296a964a45292a1425121a94296))).map Grid.toRows)
private def box36647_1_gram173_run24 : Option (Grid 11) := box36647_1_gram173_run24Rows.map Grid.ofRows
private theorem box36647_1_gram173_run24_eq : (box36647_1_gram173_run16.bind (run row36647Orientation.signs 8 0x21a94296a964a45292a1425121a94296)) = box36647_1_gram173_run24 := by decide +kernel

private theorem box36647_1_gram173_run : box36647_1_gram167_right.bind (run row36647Orientation.signs 32 0x21a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a9a964a452429692a14251a964915471a2927621a5a26595647652) = box36647_1_gram173_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x21a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a9a964a452429692a14251a964915471a2927621a5a26595647652 box36647_1_gram173_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x21a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a9a964a452429692a14251 box36647_1_gram173_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x21a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a452 box36647_1_gram173_run16_eq (box36647_1_gram173_run24_eq)))

private def box36647_1_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram173_run24 0 0 4 5 (78446336151048) false).map Grid.toRows)
private def box36647_1_gram173_left : Option (Grid 11) := box36647_1_gram173_leftRows.map Grid.ofRows
private theorem box36647_1_gram173_left_eq : splitChild? row36647Orientation.signs box36647_1_gram173_run24 0 0 4 5 (78446336151048) false = box36647_1_gram173_left := by decide +kernel

private def box36647_1_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram173_run24 0 0 4 5 (78446336151048) true).map Grid.toRows)
private def box36647_1_gram173_right : Option (Grid 11) := box36647_1_gram173_rightRows.map Grid.ofRows
private theorem box36647_1_gram173_right_eq : splitChild? row36647Orientation.signs box36647_1_gram173_run24 0 0 4 5 (78446336151048) true = box36647_1_gram173_right := by decide +kernel

private def box36647_1_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram173_left.bind (run row36647Orientation.signs 8 0x631063a83197918686a560a571957165618493549154a08343825082637295628652645261526052a34250424051802150218210321085a981a943a8539782964296927686a5806592649854915421547692a492a3929562a452645260529542504293a192a18691a961405150213120321085a9429686a59854915421549562615292a1a96185413120321081a985a6429686a59154215495626152854292a1a961425185413120321081a982a642966184915421549562615292a1a961425181a921a942966194a9649154a452615292a1425121a9a96495649154a4524251))).map Grid.toRows)
private def box36647_1_gram174_run0 : Option (Grid 11) := box36647_1_gram174_run0Rows.map Grid.ofRows
private theorem box36647_1_gram174_run0_eq : (box36647_1_gram173_left.bind (run row36647Orientation.signs 8 0x631063a83197918686a560a571957165618493549154a08343825082637295628652645261526052a34250424051802150218210321085a981a943a8539782964296927686a5806592649854915421547692a492a3929562a452645260529542504293a192a18691a961405150213120321085a9429686a59854915421549562615292a1a96185413120321081a985a6429686a59154215495626152854292a1a961425185413120321081a982a642966184915421549562615292a1a961425181a921a942966194a9649154a452615292a1425121a9a96495649154a4524251)) = box36647_1_gram174_run0 := by decide +kernel

private def box36647_1_gram174_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram174_run0.bind (run row36647Orientation.signs 8 0x631063a83197918686a560a571957165618493549154a08343825082637295628652645261526052a34250424051802150218210321085a981a943a8539782964296927686a5806592649854915421547692a492a3929562a452645260529542504293a192a18691a961405150213120321085a9429686a59854915421549562615292a1a96185413120321081a985a6429686a59154215495626152854292a1a961425185413120321081a982a642966184915421549562615292a1a961425181a921a942966194a9649154a4526152))).map Grid.toRows)
private def box36647_1_gram174_run8 : Option (Grid 11) := box36647_1_gram174_run8Rows.map Grid.ofRows
private theorem box36647_1_gram174_run8_eq : (box36647_1_gram174_run0.bind (run row36647Orientation.signs 8 0x631063a83197918686a560a571957165618493549154a08343825082637295628652645261526052a34250424051802150218210321085a981a943a8539782964296927686a5806592649854915421547692a492a3929562a452645260529542504293a192a18691a961405150213120321085a9429686a59854915421549562615292a1a96185413120321081a985a6429686a59154215495626152854292a1a961425185413120321081a982a642966184915421549562615292a1a961425181a921a942966194a9649154a4526152)) = box36647_1_gram174_run8 := by decide +kernel

private def box36647_1_gram174_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram174_run8.bind (run row36647Orientation.signs 8 0x631063a83197918686a560a571957165618493549154a08343825082637295628652645261526052a34250424051802150218210321085a981a943a8539782964296927686a5806592649854915421547692a492a3929562a452645260529542504293a192a18691a961405150213120321085a9429686a59854915421549562615292a1a96185413120321081a985a6429686a59154215495626152854292a1a961425185413120321081a982a642966184915421549562615292a1a9614251))).map Grid.toRows)
private def box36647_1_gram174_run16 : Option (Grid 11) := box36647_1_gram174_run16Rows.map Grid.ofRows
private theorem box36647_1_gram174_run16_eq : (box36647_1_gram174_run8.bind (run row36647Orientation.signs 8 0x631063a83197918686a560a571957165618493549154a08343825082637295628652645261526052a34250424051802150218210321085a981a943a8539782964296927686a5806592649854915421547692a492a3929562a452645260529542504293a192a18691a961405150213120321085a9429686a59854915421549562615292a1a96185413120321081a985a6429686a59154215495626152854292a1a961425185413120321081a982a642966184915421549562615292a1a9614251)) = box36647_1_gram174_run16 := by decide +kernel

private def box36647_1_gram174_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram174_run16.bind (run row36647Orientation.signs 8 0x631063a83197918686a560a571957165618493549154a08343825082637295628652645261526052a34250424051802150218210321085a981a943a8539782964296927686a5806592649854915421547692a492a3929562a452645260529542504293a192a18691a961405150213120321085a9429686a59854915421549562615292a1a96185413120321081a985a6429686a59154215495626152854292a1a961425185413120321081a982a64296))).map Grid.toRows)
private def box36647_1_gram174_run24 : Option (Grid 11) := box36647_1_gram174_run24Rows.map Grid.ofRows
private theorem box36647_1_gram174_run24_eq : (box36647_1_gram174_run16.bind (run row36647Orientation.signs 8 0x631063a83197918686a560a571957165618493549154a08343825082637295628652645261526052a34250424051802150218210321085a981a943a8539782964296927686a5806592649854915421547692a492a3929562a452645260529542504293a192a18691a961405150213120321085a9429686a59854915421549562615292a1a96185413120321081a985a6429686a59154215495626152854292a1a961425185413120321081a982a64296)) = box36647_1_gram174_run24 := by decide +kernel

private def box36647_1_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram174_run24.bind (run row36647Orientation.signs 8 0x631063a83197918686a560a571957165618493549154a08343825082637295628652645261526052a34250424051802150218210321085a981a943a8539782964296927686a5806592649854915421547692a492a3929562a452645260529542504293a192a18691a961405150213120321085a9429686a59854915421549562615292a1a96185413120321081a985a6429686a59154215495626152854292a1))).map Grid.toRows)
private def box36647_1_gram174_run32 : Option (Grid 11) := box36647_1_gram174_run32Rows.map Grid.ofRows
private theorem box36647_1_gram174_run32_eq : (box36647_1_gram174_run24.bind (run row36647Orientation.signs 8 0x631063a83197918686a560a571957165618493549154a08343825082637295628652645261526052a34250424051802150218210321085a981a943a8539782964296927686a5806592649854915421547692a492a3929562a452645260529542504293a192a18691a961405150213120321085a9429686a59854915421549562615292a1a96185413120321081a985a6429686a59154215495626152854292a1)) = box36647_1_gram174_run32 := by decide +kernel

private def box36647_1_gram174_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram174_run32.bind (run row36647Orientation.signs 8 0x631063a83197918686a560a571957165618493549154a08343825082637295628652645261526052a34250424051802150218210321085a981a943a8539782964296927686a5806592649854915421547692a492a3929562a452645260529542504293a192a18691a961405150213120321085a9429686a59854915421549562615292a1a96185413120321081a985a6))).map Grid.toRows)
private def box36647_1_gram174_run40 : Option (Grid 11) := box36647_1_gram174_run40Rows.map Grid.ofRows
private theorem box36647_1_gram174_run40_eq : (box36647_1_gram174_run32.bind (run row36647Orientation.signs 8 0x631063a83197918686a560a571957165618493549154a08343825082637295628652645261526052a34250424051802150218210321085a981a943a8539782964296927686a5806592649854915421547692a492a3929562a452645260529542504293a192a18691a961405150213120321085a9429686a59854915421549562615292a1a96185413120321081a985a6)) = box36647_1_gram174_run40 := by decide +kernel

private def box36647_1_gram174_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram174_run40.bind (run row36647Orientation.signs 8 0x631063a83197918686a560a571957165618493549154a08343825082637295628652645261526052a34250424051802150218210321085a981a943a8539782964296927686a5806592649854915421547692a492a3929562a452645260529542504293a192a18691a961405150213120321085a9429686a59854915421549562))).map Grid.toRows)
private def box36647_1_gram174_run48 : Option (Grid 11) := box36647_1_gram174_run48Rows.map Grid.ofRows
private theorem box36647_1_gram174_run48_eq : (box36647_1_gram174_run40.bind (run row36647Orientation.signs 8 0x631063a83197918686a560a571957165618493549154a08343825082637295628652645261526052a34250424051802150218210321085a981a943a8539782964296927686a5806592649854915421547692a492a3929562a452645260529542504293a192a18691a961405150213120321085a9429686a59854915421549562)) = box36647_1_gram174_run48 := by decide +kernel

private def box36647_1_gram174_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram174_run48.bind (run row36647Orientation.signs 8 0x631063a83197918686a560a571957165618493549154a08343825082637295628652645261526052a34250424051802150218210321085a981a943a8539782964296927686a5806592649854915421547692a492a3929562a452645260529542504293a192a18691a961405150213120))).map Grid.toRows)
private def box36647_1_gram174_run56 : Option (Grid 11) := box36647_1_gram174_run56Rows.map Grid.ofRows
private theorem box36647_1_gram174_run56_eq : (box36647_1_gram174_run48.bind (run row36647Orientation.signs 8 0x631063a83197918686a560a571957165618493549154a08343825082637295628652645261526052a34250424051802150218210321085a981a943a8539782964296927686a5806592649854915421547692a492a3929562a452645260529542504293a192a18691a961405150213120)) = box36647_1_gram174_run56 := by decide +kernel

private def box36647_1_gram174_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram174_run56.bind (run row36647Orientation.signs 8 0x631063a83197918686a560a571957165618493549154a08343825082637295628652645261526052a34250424051802150218210321085a981a943a8539782964296927686a5806592649854915421547692a492a3929562a452645260529542))).map Grid.toRows)
private def box36647_1_gram174_run64 : Option (Grid 11) := box36647_1_gram174_run64Rows.map Grid.ofRows
private theorem box36647_1_gram174_run64_eq : (box36647_1_gram174_run56.bind (run row36647Orientation.signs 8 0x631063a83197918686a560a571957165618493549154a08343825082637295628652645261526052a34250424051802150218210321085a981a943a8539782964296927686a5806592649854915421547692a492a3929562a452645260529542)) = box36647_1_gram174_run64 := by decide +kernel

private def box36647_1_gram174_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram174_run64.bind (run row36647Orientation.signs 8 0x631063a83197918686a560a571957165618493549154a08343825082637295628652645261526052a34250424051802150218210321085a981a943a8539782964296927686a580659264985491542154))).map Grid.toRows)
private def box36647_1_gram174_run72 : Option (Grid 11) := box36647_1_gram174_run72Rows.map Grid.ofRows
private theorem box36647_1_gram174_run72_eq : (box36647_1_gram174_run64.bind (run row36647Orientation.signs 8 0x631063a83197918686a560a571957165618493549154a08343825082637295628652645261526052a34250424051802150218210321085a981a943a8539782964296927686a580659264985491542154)) = box36647_1_gram174_run72 := by decide +kernel

private def box36647_1_gram174_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram174_run72.bind (run row36647Orientation.signs 8 0x631063a83197918686a560a571957165618493549154a08343825082637295628652645261526052a34250424051802150218210321085a981a943a853978296))).map Grid.toRows)
private def box36647_1_gram174_run80 : Option (Grid 11) := box36647_1_gram174_run80Rows.map Grid.ofRows
private theorem box36647_1_gram174_run80_eq : (box36647_1_gram174_run72.bind (run row36647Orientation.signs 8 0x631063a83197918686a560a571957165618493549154a08343825082637295628652645261526052a34250424051802150218210321085a981a943a853978296)) = box36647_1_gram174_run80 := by decide +kernel

private def box36647_1_gram174_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram174_run80.bind (run row36647Orientation.signs 8 0x631063a83197918686a560a571957165618493549154a08343825082637295628652645261526052a342504240518021))).map Grid.toRows)
private def box36647_1_gram174_run88 : Option (Grid 11) := box36647_1_gram174_run88Rows.map Grid.ofRows
private theorem box36647_1_gram174_run88_eq : (box36647_1_gram174_run80.bind (run row36647Orientation.signs 8 0x631063a83197918686a560a571957165618493549154a08343825082637295628652645261526052a342504240518021)) = box36647_1_gram174_run88 := by decide +kernel

private def box36647_1_gram174_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram174_run88.bind (run row36647Orientation.signs 8 0x631063a83197918686a560a571957165618493549154a0834382508263729562))).map Grid.toRows)
private def box36647_1_gram174_run96 : Option (Grid 11) := box36647_1_gram174_run96Rows.map Grid.ofRows
private theorem box36647_1_gram174_run96_eq : (box36647_1_gram174_run88.bind (run row36647Orientation.signs 8 0x631063a83197918686a560a571957165618493549154a0834382508263729562)) = box36647_1_gram174_run96 := by decide +kernel

private def box36647_1_gram174_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram174_run96.bind (run row36647Orientation.signs 8 0x631063a83197918686a560a571957165))).map Grid.toRows)
private def box36647_1_gram174_run104 : Option (Grid 11) := box36647_1_gram174_run104Rows.map Grid.ofRows
private theorem box36647_1_gram174_run104_eq : (box36647_1_gram174_run96.bind (run row36647Orientation.signs 8 0x631063a83197918686a560a571957165)) = box36647_1_gram174_run104 := by decide +kernel

private theorem box36647_1_gram174_run : box36647_1_gram173_left.bind (run row36647Orientation.signs 112 0x631063a83197918686a560a571957165618493549154a08343825082637295628652645261526052a34250424051802150218210321085a981a943a8539782964296927686a5806592649854915421547692a492a3929562a452645260529542504293a192a18691a961405150213120321085a9429686a59854915421549562615292a1a96185413120321081a985a6429686a59154215495626152854292a1a961425185413120321081a982a642966184915421549562615292a1a961425181a921a942966194a9649154a452615292a1425121a9a96495649154a4524251) = box36647_1_gram174_run104 :=
  run_from_eq row36647Orientation.signs 8 104 0x631063a83197918686a560a571957165618493549154a08343825082637295628652645261526052a34250424051802150218210321085a981a943a8539782964296927686a5806592649854915421547692a492a3929562a452645260529542504293a192a18691a961405150213120321085a9429686a59854915421549562615292a1a96185413120321081a985a6429686a59154215495626152854292a1a961425185413120321081a982a642966184915421549562615292a1a961425181a921a942966194a9649154a452615292a1425121a9a96495649154a4524251 box36647_1_gram174_run0_eq (run_from_eq row36647Orientation.signs 8 96 0x631063a83197918686a560a571957165618493549154a08343825082637295628652645261526052a34250424051802150218210321085a981a943a8539782964296927686a5806592649854915421547692a492a3929562a452645260529542504293a192a18691a961405150213120321085a9429686a59854915421549562615292a1a96185413120321081a985a6429686a59154215495626152854292a1a961425185413120321081a982a642966184915421549562615292a1a961425181a921a942966194a9649154a4526152 box36647_1_gram174_run8_eq (run_from_eq row36647Orientation.signs 8 88 0x631063a83197918686a560a571957165618493549154a08343825082637295628652645261526052a34250424051802150218210321085a981a943a8539782964296927686a5806592649854915421547692a492a3929562a452645260529542504293a192a18691a961405150213120321085a9429686a59854915421549562615292a1a96185413120321081a985a6429686a59154215495626152854292a1a961425185413120321081a982a642966184915421549562615292a1a9614251 box36647_1_gram174_run16_eq (run_from_eq row36647Orientation.signs 8 80 0x631063a83197918686a560a571957165618493549154a08343825082637295628652645261526052a34250424051802150218210321085a981a943a8539782964296927686a5806592649854915421547692a492a3929562a452645260529542504293a192a18691a961405150213120321085a9429686a59854915421549562615292a1a96185413120321081a985a6429686a59154215495626152854292a1a961425185413120321081a982a64296 box36647_1_gram174_run24_eq (run_from_eq row36647Orientation.signs 8 72 0x631063a83197918686a560a571957165618493549154a08343825082637295628652645261526052a34250424051802150218210321085a981a943a8539782964296927686a5806592649854915421547692a492a3929562a452645260529542504293a192a18691a961405150213120321085a9429686a59854915421549562615292a1a96185413120321081a985a6429686a59154215495626152854292a1 box36647_1_gram174_run32_eq (run_from_eq row36647Orientation.signs 8 64 0x631063a83197918686a560a571957165618493549154a08343825082637295628652645261526052a34250424051802150218210321085a981a943a8539782964296927686a5806592649854915421547692a492a3929562a452645260529542504293a192a18691a961405150213120321085a9429686a59854915421549562615292a1a96185413120321081a985a6 box36647_1_gram174_run40_eq (run_from_eq row36647Orientation.signs 8 56 0x631063a83197918686a560a571957165618493549154a08343825082637295628652645261526052a34250424051802150218210321085a981a943a8539782964296927686a5806592649854915421547692a492a3929562a452645260529542504293a192a18691a961405150213120321085a9429686a59854915421549562 box36647_1_gram174_run48_eq (run_from_eq row36647Orientation.signs 8 48 0x631063a83197918686a560a571957165618493549154a08343825082637295628652645261526052a34250424051802150218210321085a981a943a8539782964296927686a5806592649854915421547692a492a3929562a452645260529542504293a192a18691a961405150213120 box36647_1_gram174_run56_eq (run_from_eq row36647Orientation.signs 8 40 0x631063a83197918686a560a571957165618493549154a08343825082637295628652645261526052a34250424051802150218210321085a981a943a8539782964296927686a5806592649854915421547692a492a3929562a452645260529542 box36647_1_gram174_run64_eq (run_from_eq row36647Orientation.signs 8 32 0x631063a83197918686a560a571957165618493549154a08343825082637295628652645261526052a34250424051802150218210321085a981a943a8539782964296927686a580659264985491542154 box36647_1_gram174_run72_eq (run_from_eq row36647Orientation.signs 8 24 0x631063a83197918686a560a571957165618493549154a08343825082637295628652645261526052a34250424051802150218210321085a981a943a853978296 box36647_1_gram174_run80_eq (run_from_eq row36647Orientation.signs 8 16 0x631063a83197918686a560a571957165618493549154a08343825082637295628652645261526052a342504240518021 box36647_1_gram174_run88_eq (run_from_eq row36647Orientation.signs 8 8 0x631063a83197918686a560a571957165618493549154a0834382508263729562 box36647_1_gram174_run96_eq (box36647_1_gram174_run104_eq)))))))))))))

def box36647_1_gram174 : Tree 11 := .close 112 0x631063a83197918686a560a571957165618493549154a08343825082637295628652645261526052a34250424051802150218210321085a981a943a8539782964296927686a5806592649854915421547692a492a3929562a452645260529542504293a192a18691a961405150213120321085a9429686a59854915421549562615292a1a96185413120321081a985a6429686a59154215495626152854292a1a961425185413120321081a982a642966184915421549562615292a1a961425181a921a942966194a9649154a452615292a1425121a9a96495649154a4524251
private theorem box36647_1_gram174_checked : box36647_1_gram174.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram173_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram174_run (by decide +kernel)

private def box36647_1_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram173_right.bind (run row36647Orientation.signs 8 0x8742873232a131608210321063a8319782964296819621969286918686a5749571956085a1658065618492649154a3926372956286526152605295428542504293a192a17691a961405150213120321082a6429681969186927686a571956184865482549154815421547692956261529542854292a1a961425185413120321081a982a6429686a592a46184a9648654915421549562a4526152854292a14251854181a921a982a64296a9649154a45292a14251))).map Grid.toRows)
private def box36647_1_gram175_run0 : Option (Grid 11) := box36647_1_gram175_run0Rows.map Grid.ofRows
private theorem box36647_1_gram175_run0_eq : (box36647_1_gram173_right.bind (run row36647Orientation.signs 8 0x8742873232a131608210321063a8319782964296819621969286918686a5749571956085a1658065618492649154a3926372956286526152605295428542504293a192a17691a961405150213120321082a6429681969186927686a571956184865482549154815421547692956261529542854292a1a961425185413120321081a982a6429686a592a46184a9648654915421549562a4526152854292a14251854181a921a982a64296a9649154a45292a14251)) = box36647_1_gram175_run0 := by decide +kernel

private def box36647_1_gram175_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram175_run0.bind (run row36647Orientation.signs 8 0x8742873232a131608210321063a8319782964296819621969286918686a5749571956085a1658065618492649154a3926372956286526152605295428542504293a192a17691a961405150213120321082a6429681969186927686a571956184865482549154815421547692956261529542854292a1a961425185413120321081a982a6429686a592a46184a9648654915421549562a4526152854292a14251854181a9))).map Grid.toRows)
private def box36647_1_gram175_run8 : Option (Grid 11) := box36647_1_gram175_run8Rows.map Grid.ofRows
private theorem box36647_1_gram175_run8_eq : (box36647_1_gram175_run0.bind (run row36647Orientation.signs 8 0x8742873232a131608210321063a8319782964296819621969286918686a5749571956085a1658065618492649154a3926372956286526152605295428542504293a192a17691a961405150213120321082a6429681969186927686a571956184865482549154815421547692956261529542854292a1a961425185413120321081a982a6429686a592a46184a9648654915421549562a4526152854292a14251854181a9)) = box36647_1_gram175_run8 := by decide +kernel

private def box36647_1_gram175_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram175_run8.bind (run row36647Orientation.signs 8 0x8742873232a131608210321063a8319782964296819621969286918686a5749571956085a1658065618492649154a3926372956286526152605295428542504293a192a17691a961405150213120321082a6429681969186927686a571956184865482549154815421547692956261529542854292a1a961425185413120321081a982a6429686a592a46184a964865491542154))).map Grid.toRows)
private def box36647_1_gram175_run16 : Option (Grid 11) := box36647_1_gram175_run16Rows.map Grid.ofRows
private theorem box36647_1_gram175_run16_eq : (box36647_1_gram175_run8.bind (run row36647Orientation.signs 8 0x8742873232a131608210321063a8319782964296819621969286918686a5749571956085a1658065618492649154a3926372956286526152605295428542504293a192a17691a961405150213120321082a6429681969186927686a571956184865482549154815421547692956261529542854292a1a961425185413120321081a982a6429686a592a46184a964865491542154)) = box36647_1_gram175_run16 := by decide +kernel

private def box36647_1_gram175_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram175_run16.bind (run row36647Orientation.signs 8 0x8742873232a131608210321063a8319782964296819621969286918686a5749571956085a1658065618492649154a3926372956286526152605295428542504293a192a17691a961405150213120321082a6429681969186927686a571956184865482549154815421547692956261529542854292a1a961425185413120321081a982a6))).map Grid.toRows)
private def box36647_1_gram175_run24 : Option (Grid 11) := box36647_1_gram175_run24Rows.map Grid.ofRows
private theorem box36647_1_gram175_run24_eq : (box36647_1_gram175_run16.bind (run row36647Orientation.signs 8 0x8742873232a131608210321063a8319782964296819621969286918686a5749571956085a1658065618492649154a3926372956286526152605295428542504293a192a17691a961405150213120321082a6429681969186927686a571956184865482549154815421547692956261529542854292a1a961425185413120321081a982a6)) = box36647_1_gram175_run24 := by decide +kernel

private def box36647_1_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram175_run24.bind (run row36647Orientation.signs 8 0x8742873232a131608210321063a8319782964296819621969286918686a5749571956085a1658065618492649154a3926372956286526152605295428542504293a192a17691a961405150213120321082a6429681969186927686a5719561848654825491548154215476929562615295428542))).map Grid.toRows)
private def box36647_1_gram175_run32 : Option (Grid 11) := box36647_1_gram175_run32Rows.map Grid.ofRows
private theorem box36647_1_gram175_run32_eq : (box36647_1_gram175_run24.bind (run row36647Orientation.signs 8 0x8742873232a131608210321063a8319782964296819621969286918686a5749571956085a1658065618492649154a3926372956286526152605295428542504293a192a17691a961405150213120321082a6429681969186927686a5719561848654825491548154215476929562615295428542)) = box36647_1_gram175_run32 := by decide +kernel

private def box36647_1_gram175_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram175_run32.bind (run row36647Orientation.signs 8 0x8742873232a131608210321063a8319782964296819621969286918686a5749571956085a1658065618492649154a3926372956286526152605295428542504293a192a17691a961405150213120321082a6429681969186927686a57195618486548254))).map Grid.toRows)
private def box36647_1_gram175_run40 : Option (Grid 11) := box36647_1_gram175_run40Rows.map Grid.ofRows
private theorem box36647_1_gram175_run40_eq : (box36647_1_gram175_run32.bind (run row36647Orientation.signs 8 0x8742873232a131608210321063a8319782964296819621969286918686a5749571956085a1658065618492649154a3926372956286526152605295428542504293a192a17691a961405150213120321082a6429681969186927686a57195618486548254)) = box36647_1_gram175_run40 := by decide +kernel

private def box36647_1_gram175_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram175_run40.bind (run row36647Orientation.signs 8 0x8742873232a131608210321063a8319782964296819621969286918686a5749571956085a1658065618492649154a3926372956286526152605295428542504293a192a17691a961405150213120321082a64296))).map Grid.toRows)
private def box36647_1_gram175_run48 : Option (Grid 11) := box36647_1_gram175_run48Rows.map Grid.ofRows
private theorem box36647_1_gram175_run48_eq : (box36647_1_gram175_run40.bind (run row36647Orientation.signs 8 0x8742873232a131608210321063a8319782964296819621969286918686a5749571956085a1658065618492649154a3926372956286526152605295428542504293a192a17691a961405150213120321082a64296)) = box36647_1_gram175_run48 := by decide +kernel

private def box36647_1_gram175_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram175_run48.bind (run row36647Orientation.signs 8 0x8742873232a131608210321063a8319782964296819621969286918686a5749571956085a1658065618492649154a3926372956286526152605295428542504293a192a1))).map Grid.toRows)
private def box36647_1_gram175_run56 : Option (Grid 11) := box36647_1_gram175_run56Rows.map Grid.ofRows
private theorem box36647_1_gram175_run56_eq : (box36647_1_gram175_run48.bind (run row36647Orientation.signs 8 0x8742873232a131608210321063a8319782964296819621969286918686a5749571956085a1658065618492649154a3926372956286526152605295428542504293a192a1)) = box36647_1_gram175_run56 := by decide +kernel

private def box36647_1_gram175_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram175_run56.bind (run row36647Orientation.signs 8 0x8742873232a131608210321063a8319782964296819621969286918686a5749571956085a1658065618492649154a39263729562))).map Grid.toRows)
private def box36647_1_gram175_run64 : Option (Grid 11) := box36647_1_gram175_run64Rows.map Grid.ofRows
private theorem box36647_1_gram175_run64_eq : (box36647_1_gram175_run56.bind (run row36647Orientation.signs 8 0x8742873232a131608210321063a8319782964296819621969286918686a5749571956085a1658065618492649154a39263729562)) = box36647_1_gram175_run64 := by decide +kernel

private def box36647_1_gram175_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram175_run64.bind (run row36647Orientation.signs 8 0x8742873232a131608210321063a8319782964296819621969286918686a5749571956085))).map Grid.toRows)
private def box36647_1_gram175_run72 : Option (Grid 11) := box36647_1_gram175_run72Rows.map Grid.ofRows
private theorem box36647_1_gram175_run72_eq : (box36647_1_gram175_run64.bind (run row36647Orientation.signs 8 0x8742873232a131608210321063a8319782964296819621969286918686a5749571956085)) = box36647_1_gram175_run72 := by decide +kernel

private def box36647_1_gram175_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram175_run72.bind (run row36647Orientation.signs 8 0x8742873232a131608210321063a8319782964296))).map Grid.toRows)
private def box36647_1_gram175_run80 : Option (Grid 11) := box36647_1_gram175_run80Rows.map Grid.ofRows
private theorem box36647_1_gram175_run80_eq : (box36647_1_gram175_run72.bind (run row36647Orientation.signs 8 0x8742873232a131608210321063a8319782964296)) = box36647_1_gram175_run80 := by decide +kernel

private def box36647_1_gram175_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram175_run80.bind (run row36647Orientation.signs 2 0x87428732))).map Grid.toRows)
private def box36647_1_gram175_run88 : Option (Grid 11) := box36647_1_gram175_run88Rows.map Grid.ofRows
private theorem box36647_1_gram175_run88_eq : (box36647_1_gram175_run80.bind (run row36647Orientation.signs 2 0x87428732)) = box36647_1_gram175_run88 := by decide +kernel

private theorem box36647_1_gram175_run : box36647_1_gram173_right.bind (run row36647Orientation.signs 90 0x8742873232a131608210321063a8319782964296819621969286918686a5749571956085a1658065618492649154a3926372956286526152605295428542504293a192a17691a961405150213120321082a6429681969186927686a571956184865482549154815421547692956261529542854292a1a961425185413120321081a982a6429686a592a46184a9648654915421549562a4526152854292a14251854181a921a982a64296a9649154a45292a14251) = box36647_1_gram175_run88 :=
  run_from_eq row36647Orientation.signs 8 82 0x8742873232a131608210321063a8319782964296819621969286918686a5749571956085a1658065618492649154a3926372956286526152605295428542504293a192a17691a961405150213120321082a6429681969186927686a571956184865482549154815421547692956261529542854292a1a961425185413120321081a982a6429686a592a46184a9648654915421549562a4526152854292a14251854181a921a982a64296a9649154a45292a14251 box36647_1_gram175_run0_eq (run_from_eq row36647Orientation.signs 8 74 0x8742873232a131608210321063a8319782964296819621969286918686a5749571956085a1658065618492649154a3926372956286526152605295428542504293a192a17691a961405150213120321082a6429681969186927686a571956184865482549154815421547692956261529542854292a1a961425185413120321081a982a6429686a592a46184a9648654915421549562a4526152854292a14251854181a9 box36647_1_gram175_run8_eq (run_from_eq row36647Orientation.signs 8 66 0x8742873232a131608210321063a8319782964296819621969286918686a5749571956085a1658065618492649154a3926372956286526152605295428542504293a192a17691a961405150213120321082a6429681969186927686a571956184865482549154815421547692956261529542854292a1a961425185413120321081a982a6429686a592a46184a964865491542154 box36647_1_gram175_run16_eq (run_from_eq row36647Orientation.signs 8 58 0x8742873232a131608210321063a8319782964296819621969286918686a5749571956085a1658065618492649154a3926372956286526152605295428542504293a192a17691a961405150213120321082a6429681969186927686a571956184865482549154815421547692956261529542854292a1a961425185413120321081a982a6 box36647_1_gram175_run24_eq (run_from_eq row36647Orientation.signs 8 50 0x8742873232a131608210321063a8319782964296819621969286918686a5749571956085a1658065618492649154a3926372956286526152605295428542504293a192a17691a961405150213120321082a6429681969186927686a5719561848654825491548154215476929562615295428542 box36647_1_gram175_run32_eq (run_from_eq row36647Orientation.signs 8 42 0x8742873232a131608210321063a8319782964296819621969286918686a5749571956085a1658065618492649154a3926372956286526152605295428542504293a192a17691a961405150213120321082a6429681969186927686a57195618486548254 box36647_1_gram175_run40_eq (run_from_eq row36647Orientation.signs 8 34 0x8742873232a131608210321063a8319782964296819621969286918686a5749571956085a1658065618492649154a3926372956286526152605295428542504293a192a17691a961405150213120321082a64296 box36647_1_gram175_run48_eq (run_from_eq row36647Orientation.signs 8 26 0x8742873232a131608210321063a8319782964296819621969286918686a5749571956085a1658065618492649154a3926372956286526152605295428542504293a192a1 box36647_1_gram175_run56_eq (run_from_eq row36647Orientation.signs 8 18 0x8742873232a131608210321063a8319782964296819621969286918686a5749571956085a1658065618492649154a39263729562 box36647_1_gram175_run64_eq (run_from_eq row36647Orientation.signs 8 10 0x8742873232a131608210321063a8319782964296819621969286918686a5749571956085 box36647_1_gram175_run72_eq (run_from_eq row36647Orientation.signs 8 2 0x8742873232a131608210321063a8319782964296 box36647_1_gram175_run80_eq (box36647_1_gram175_run88_eq)))))))))))

def box36647_1_gram175 : Tree 11 := .close 90 0x8742873232a131608210321063a8319782964296819621969286918686a5749571956085a1658065618492649154a3926372956286526152605295428542504293a192a17691a961405150213120321082a6429681969186927686a571956184865482549154815421547692956261529542854292a1a961425185413120321081a982a6429686a592a46184a9648654915421549562a4526152854292a14251854181a921a982a64296a9649154a45292a14251
private theorem box36647_1_gram175_checked : box36647_1_gram175.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram173_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram175_run (by decide +kernel)

def box36647_1_gram173 : Tree 11 := .split 32 0x21a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a9a964a452429692a14251a964915471a2927621a5a26595647652 4 5 (78446336151048) box36647_1_gram174 box36647_1_gram175
private theorem box36647_1_gram173_checked : box36647_1_gram173.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram167_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram173_run box36647_1_gram173_left_eq box36647_1_gram173_right_eq box36647_1_gram174_checked box36647_1_gram175_checked

def box36647_1_gram167 : Tree 11 := .split 3 0x9864a4968694 5 6 (117323378788146) box36647_1_gram168 box36647_1_gram173
private theorem box36647_1_gram167_checked : box36647_1_gram167.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram166_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram167_run box36647_1_gram167_left_eq box36647_1_gram167_right_eq box36647_1_gram168_checked box36647_1_gram173_checked

private theorem box36647_1_gram176_run : box36647_1_gram166_right.bind (run row36647Orientation.signs 0 0x0) = box36647_1_gram166_right :=
  run_from_zero row36647Orientation.signs 0 box36647_1_gram166_right

private def box36647_1_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram166_right 0 0 5 6 (117323378788146) false).map Grid.toRows)
private def box36647_1_gram176_left : Option (Grid 11) := box36647_1_gram176_leftRows.map Grid.ofRows
private theorem box36647_1_gram176_left_eq : splitChild? row36647Orientation.signs box36647_1_gram166_right 0 0 5 6 (117323378788146) false = box36647_1_gram176_left := by decide +kernel

private def box36647_1_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram166_right 0 0 5 6 (117323378788146) true).map Grid.toRows)
private def box36647_1_gram176_right : Option (Grid 11) := box36647_1_gram176_rightRows.map Grid.ofRows
private theorem box36647_1_gram176_right_eq : splitChild? row36647Orientation.signs box36647_1_gram166_right 0 0 5 6 (117323378788146) true = box36647_1_gram176_right := by decide +kernel

private def box36647_1_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram176_left.bind (run row36647Orientation.signs 8 0x6542425121a642656194915442a6a2659564))).map Grid.toRows)
private def box36647_1_gram177_run0 : Option (Grid 11) := box36647_1_gram177_run0Rows.map Grid.ofRows
private theorem box36647_1_gram177_run0_eq : (box36647_1_gram176_left.bind (run row36647Orientation.signs 8 0x6542425121a642656194915442a6a2659564)) = box36647_1_gram177_run0 := by decide +kernel

private def box36647_1_gram177_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram177_run0.bind (run row36647Orientation.signs 1 0x6542))).map Grid.toRows)
private def box36647_1_gram177_run8 : Option (Grid 11) := box36647_1_gram177_run8Rows.map Grid.ofRows
private theorem box36647_1_gram177_run8_eq : (box36647_1_gram177_run0.bind (run row36647Orientation.signs 1 0x6542)) = box36647_1_gram177_run8 := by decide +kernel

private theorem box36647_1_gram177_run : box36647_1_gram176_left.bind (run row36647Orientation.signs 9 0x6542425121a642656194915442a6a2659564) = box36647_1_gram177_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x6542425121a642656194915442a6a2659564 box36647_1_gram177_run0_eq (box36647_1_gram177_run8_eq)

def box36647_1_gram177 : Tree 11 := .close 9 0x6542425121a642656194915442a6a2659564
private theorem box36647_1_gram177_checked : box36647_1_gram177.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram176_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram177_run (by decide +kernel)

private def box36647_1_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram176_right.bind (run row36647Orientation.signs 8 0xa964a452429692a1a964915461524251927621a5a26595647652))).map Grid.toRows)
private def box36647_1_gram178_run0 : Option (Grid 11) := box36647_1_gram178_run0Rows.map Grid.ofRows
private theorem box36647_1_gram178_run0_eq : (box36647_1_gram176_right.bind (run row36647Orientation.signs 8 0xa964a452429692a1a964915461524251927621a5a26595647652)) = box36647_1_gram178_run0 := by decide +kernel

private def box36647_1_gram178_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram178_run0.bind (run row36647Orientation.signs 5 0xa964a452429692a1a964))).map Grid.toRows)
private def box36647_1_gram178_run8 : Option (Grid 11) := box36647_1_gram178_run8Rows.map Grid.ofRows
private theorem box36647_1_gram178_run8_eq : (box36647_1_gram178_run0.bind (run row36647Orientation.signs 5 0xa964a452429692a1a964)) = box36647_1_gram178_run8 := by decide +kernel

private theorem box36647_1_gram178_run : box36647_1_gram176_right.bind (run row36647Orientation.signs 13 0xa964a452429692a1a964915461524251927621a5a26595647652) = box36647_1_gram178_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0xa964a452429692a1a964915461524251927621a5a26595647652 box36647_1_gram178_run0_eq (box36647_1_gram178_run8_eq)

private def box36647_1_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram178_run8 0 0 4 5 (78446336151048) false).map Grid.toRows)
private def box36647_1_gram178_left : Option (Grid 11) := box36647_1_gram178_leftRows.map Grid.ofRows
private theorem box36647_1_gram178_left_eq : splitChild? row36647Orientation.signs box36647_1_gram178_run8 0 0 4 5 (78446336151048) false = box36647_1_gram178_left := by decide +kernel

private def box36647_1_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram178_run8 0 0 4 5 (78446336151048) true).map Grid.toRows)
private def box36647_1_gram178_right : Option (Grid 11) := box36647_1_gram178_rightRows.map Grid.ofRows
private theorem box36647_1_gram178_right_eq : splitChild? row36647Orientation.signs box36647_1_gram178_run8 0 0 4 5 (78446336151048) true = box36647_1_gram178_right := by decide +kernel

private def box36647_1_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram178_left.bind (run row36647Orientation.signs 6 0x6542425121a6426561949154))).map Grid.toRows)
private def box36647_1_gram179_run0 : Option (Grid 11) := box36647_1_gram179_run0Rows.map Grid.ofRows
private theorem box36647_1_gram179_run0_eq : (box36647_1_gram178_left.bind (run row36647Orientation.signs 6 0x6542425121a6426561949154)) = box36647_1_gram179_run0 := by decide +kernel

private theorem box36647_1_gram179_run : box36647_1_gram178_left.bind (run row36647Orientation.signs 6 0x6542425121a6426561949154) = box36647_1_gram179_run0 :=
  box36647_1_gram179_run0_eq

def box36647_1_gram179 : Tree 11 := .close 6 0x6542425121a6426561949154
private theorem box36647_1_gram179_checked : box36647_1_gram179.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram178_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram179_run (by decide +kernel)

private def box36647_1_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram178_right.bind (run row36647Orientation.signs 8 0x4251429692a4a9642154a462a452425121a94296a9649154a45292a1))).map Grid.toRows)
private def box36647_1_gram180_run0 : Option (Grid 11) := box36647_1_gram180_run0Rows.map Grid.ofRows
private theorem box36647_1_gram180_run0_eq : (box36647_1_gram178_right.bind (run row36647Orientation.signs 8 0x4251429692a4a9642154a462a452425121a94296a9649154a45292a1)) = box36647_1_gram180_run0 := by decide +kernel

private def box36647_1_gram180_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram180_run0.bind (run row36647Orientation.signs 6 0x4251429692a4a9642154a462))).map Grid.toRows)
private def box36647_1_gram180_run8 : Option (Grid 11) := box36647_1_gram180_run8Rows.map Grid.ofRows
private theorem box36647_1_gram180_run8_eq : (box36647_1_gram180_run0.bind (run row36647Orientation.signs 6 0x4251429692a4a9642154a462)) = box36647_1_gram180_run8 := by decide +kernel

private theorem box36647_1_gram180_run : box36647_1_gram178_right.bind (run row36647Orientation.signs 14 0x4251429692a4a9642154a462a452425121a94296a9649154a45292a1) = box36647_1_gram180_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x4251429692a4a9642154a462a452425121a94296a9649154a45292a1 box36647_1_gram180_run0_eq (box36647_1_gram180_run8_eq)

def box36647_1_gram180 : Tree 11 := .close 14 0x4251429692a4a9642154a462a452425121a94296a9649154a45292a1
private theorem box36647_1_gram180_checked : box36647_1_gram180.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram178_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram180_run (by decide +kernel)

def box36647_1_gram178 : Tree 11 := .split 13 0xa964a452429692a1a964915461524251927621a5a26595647652 4 5 (78446336151048) box36647_1_gram179 box36647_1_gram180
private theorem box36647_1_gram178_checked : box36647_1_gram178.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram176_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram178_run box36647_1_gram178_left_eq box36647_1_gram178_right_eq box36647_1_gram179_checked box36647_1_gram180_checked

def box36647_1_gram176 : Tree 11 := .split 0 0x0 5 6 (117323378788146) box36647_1_gram177 box36647_1_gram178
private theorem box36647_1_gram176_checked : box36647_1_gram176.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram166_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram176_run box36647_1_gram176_left_eq box36647_1_gram176_right_eq box36647_1_gram177_checked box36647_1_gram178_checked

def box36647_1_gram166 : Tree 11 := .split 0 0x0 4 6 (-169159435637610) box36647_1_gram167 box36647_1_gram176
private theorem box36647_1_gram166_checked : box36647_1_gram166.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram150_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram166_run box36647_1_gram166_left_eq box36647_1_gram166_right_eq box36647_1_gram167_checked box36647_1_gram176_checked

def box36647_1_gram150 : Tree 11 := .split 1 0xa265 4 5 (65487321938682) box36647_1_gram151 box36647_1_gram166
theorem box36647_1_gram150_checked : box36647_1_gram150.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram149_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram150_run box36647_1_gram150_left_eq box36647_1_gram150_right_eq box36647_1_gram151_checked box36647_1_gram166_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
