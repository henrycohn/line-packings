module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box03.Bounds

/-! # Gram checks for row 36647 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_3_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram152_left.bind (run row36647Orientation.signs 3 0x615221a5a265))).map Grid.toRows)
private def box36647_3_gram153_run0 : Option (Grid 11) := box36647_3_gram153_run0Rows.map Grid.ofRows
private theorem box36647_3_gram153_run0_eq : (box36647_3_gram152_left.bind (run row36647Orientation.signs 3 0x615221a5a265)) = box36647_3_gram153_run0 := by decide +kernel

private theorem box36647_3_gram153_run : box36647_3_gram152_left.bind (run row36647Orientation.signs 3 0x615221a5a265) = box36647_3_gram153_run0 :=
  box36647_3_gram153_run0_eq

private def box36647_3_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram153_run0 0 0 4 5 (15844170408247) false).map Grid.toRows)
private def box36647_3_gram153_left : Option (Grid 11) := box36647_3_gram153_leftRows.map Grid.ofRows
private theorem box36647_3_gram153_left_eq : splitChild? row36647Orientation.signs box36647_3_gram153_run0 0 0 4 5 (15844170408247) false = box36647_3_gram153_left := by decide +kernel

private def box36647_3_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram153_run0 0 0 4 5 (15844170408247) true).map Grid.toRows)
private def box36647_3_gram153_right : Option (Grid 11) := box36647_3_gram153_rightRows.map Grid.ofRows
private theorem box36647_3_gram153_right_eq : splitChild? row36647Orientation.signs box36647_3_gram153_run0 0 0 4 5 (15844170408247) true = box36647_3_gram153_right := by decide +kernel

private def box36647_3_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram153_left.bind (run row36647Orientation.signs 4 0x42a6a45142515041))).map Grid.toRows)
private def box36647_3_gram154_run0 : Option (Grid 11) := box36647_3_gram154_run0Rows.map Grid.ofRows
private theorem box36647_3_gram154_run0_eq : (box36647_3_gram153_left.bind (run row36647Orientation.signs 4 0x42a6a45142515041)) = box36647_3_gram154_run0 := by decide +kernel

private theorem box36647_3_gram154_run : box36647_3_gram153_left.bind (run row36647Orientation.signs 4 0x42a6a45142515041) = box36647_3_gram154_run0 :=
  box36647_3_gram154_run0_eq

private def box36647_3_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram154_run0 0 0 4 6 (-170209619367750) false).map Grid.toRows)
private def box36647_3_gram154_left : Option (Grid 11) := box36647_3_gram154_leftRows.map Grid.ofRows
private theorem box36647_3_gram154_left_eq : splitChild? row36647Orientation.signs box36647_3_gram154_run0 0 0 4 6 (-170209619367750) false = box36647_3_gram154_left := by decide +kernel

private def box36647_3_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram154_run0 0 0 4 6 (-170209619367750) true).map Grid.toRows)
private def box36647_3_gram154_right : Option (Grid 11) := box36647_3_gram154_rightRows.map Grid.ofRows
private theorem box36647_3_gram154_right_eq : splitChild? row36647Orientation.signs box36647_3_gram154_run0 0 0 4 6 (-170209619367750) true = box36647_3_gram154_right := by decide +kernel

private def box36647_3_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram154_left.bind (run row36647Orientation.signs 4 0x82a642a686949864))).map Grid.toRows)
private def box36647_3_gram155_run0 : Option (Grid 11) := box36647_3_gram155_run0Rows.map Grid.ofRows
private theorem box36647_3_gram155_run0_eq : (box36647_3_gram154_left.bind (run row36647Orientation.signs 4 0x82a642a686949864)) = box36647_3_gram155_run0 := by decide +kernel

private theorem box36647_3_gram155_run : box36647_3_gram154_left.bind (run row36647Orientation.signs 4 0x82a642a686949864) = box36647_3_gram155_run0 :=
  box36647_3_gram155_run0_eq

private def box36647_3_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram155_run0 0 0 5 6 (157345831954457) false).map Grid.toRows)
private def box36647_3_gram155_left : Option (Grid 11) := box36647_3_gram155_leftRows.map Grid.ofRows
private theorem box36647_3_gram155_left_eq : splitChild? row36647Orientation.signs box36647_3_gram155_run0 0 0 5 6 (157345831954457) false = box36647_3_gram155_left := by decide +kernel

private def box36647_3_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram155_run0 0 0 5 6 (157345831954457) true).map Grid.toRows)
private def box36647_3_gram155_right : Option (Grid 11) := box36647_3_gram155_rightRows.map Grid.ofRows
private theorem box36647_3_gram155_right_eq : splitChild? row36647Orientation.signs box36647_3_gram155_run0 0 0 5 6 (157345831954457) true = box36647_3_gram155_right := by decide +kernel

private def box36647_3_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram155_left.bind (run row36647Orientation.signs 8 0x85a6865485a695869854865485a6865485a6865485a6865485a6865485a6865485a68065865485a68654615285a621a686a461949154a465a2654265956450626052))).map Grid.toRows)
private def box36647_3_gram156_run0 : Option (Grid 11) := box36647_3_gram156_run0Rows.map Grid.ofRows
private theorem box36647_3_gram156_run0_eq : (box36647_3_gram155_left.bind (run row36647Orientation.signs 8 0x85a6865485a695869854865485a6865485a6865485a6865485a6865485a6865485a68065865485a68654615285a621a686a461949154a465a2654265956450626052)) = box36647_3_gram156_run0 := by decide +kernel

private def box36647_3_gram156_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram156_run0.bind (run row36647Orientation.signs 8 0x85a6865485a695869854865485a6865485a6865485a6865485a6865485a6865485a68065865485a68654615285a621a686a4))).map Grid.toRows)
private def box36647_3_gram156_run8 : Option (Grid 11) := box36647_3_gram156_run8Rows.map Grid.ofRows
private theorem box36647_3_gram156_run8_eq : (box36647_3_gram156_run0.bind (run row36647Orientation.signs 8 0x85a6865485a695869854865485a6865485a6865485a6865485a6865485a6865485a68065865485a68654615285a621a686a4)) = box36647_3_gram156_run8 := by decide +kernel

private def box36647_3_gram156_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram156_run8.bind (run row36647Orientation.signs 8 0x85a6865485a695869854865485a6865485a6865485a6865485a6865485a6865485a6))).map Grid.toRows)
private def box36647_3_gram156_run16 : Option (Grid 11) := box36647_3_gram156_run16Rows.map Grid.ofRows
private theorem box36647_3_gram156_run16_eq : (box36647_3_gram156_run8.bind (run row36647Orientation.signs 8 0x85a6865485a695869854865485a6865485a6865485a6865485a6865485a6865485a6)) = box36647_3_gram156_run16 := by decide +kernel

private def box36647_3_gram156_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram156_run16.bind (run row36647Orientation.signs 8 0x85a6865485a695869854865485a6865485a6))).map Grid.toRows)
private def box36647_3_gram156_run24 : Option (Grid 11) := box36647_3_gram156_run24Rows.map Grid.ofRows
private theorem box36647_3_gram156_run24_eq : (box36647_3_gram156_run16.bind (run row36647Orientation.signs 8 0x85a6865485a695869854865485a6865485a6)) = box36647_3_gram156_run24 := by decide +kernel

private def box36647_3_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram156_run24.bind (run row36647Orientation.signs 1 0x85a6))).map Grid.toRows)
private def box36647_3_gram156_run32 : Option (Grid 11) := box36647_3_gram156_run32Rows.map Grid.ofRows
private theorem box36647_3_gram156_run32_eq : (box36647_3_gram156_run24.bind (run row36647Orientation.signs 1 0x85a6)) = box36647_3_gram156_run32 := by decide +kernel

private theorem box36647_3_gram156_run : box36647_3_gram155_left.bind (run row36647Orientation.signs 33 0x85a6865485a695869854865485a6865485a6865485a6865485a6865485a6865485a68065865485a68654615285a621a686a461949154a465a2654265956450626052) = box36647_3_gram156_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x85a6865485a695869854865485a6865485a6865485a6865485a6865485a6865485a68065865485a68654615285a621a686a461949154a465a2654265956450626052 box36647_3_gram156_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x85a6865485a695869854865485a6865485a6865485a6865485a6865485a6865485a68065865485a68654615285a621a686a4 box36647_3_gram156_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x85a6865485a695869854865485a6865485a6865485a6865485a6865485a6865485a6 box36647_3_gram156_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x85a6865485a695869854865485a6865485a6 box36647_3_gram156_run24_eq (box36647_3_gram156_run32_eq))))

private def box36647_3_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram156_run32 0 0 4 5 (2980382994955) false).map Grid.toRows)
private def box36647_3_gram156_left : Option (Grid 11) := box36647_3_gram156_leftRows.map Grid.ofRows
private theorem box36647_3_gram156_left_eq : splitChild? row36647Orientation.signs box36647_3_gram156_run32 0 0 4 5 (2980382994955) false = box36647_3_gram156_left := by decide +kernel

private def box36647_3_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram156_run32 0 0 4 5 (2980382994955) true).map Grid.toRows)
private def box36647_3_gram156_right : Option (Grid 11) := box36647_3_gram156_rightRows.map Grid.ofRows
private theorem box36647_3_gram156_right_eq : splitChild? row36647Orientation.signs box36647_3_gram156_run32 0 0 4 5 (2980382994955) true = box36647_3_gram156_right := by decide +kernel

private def box36647_3_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram156_left.bind (run row36647Orientation.signs 8 0x821082a621a68065859481946194956486549154815460525041))).map Grid.toRows)
private def box36647_3_gram157_run0 : Option (Grid 11) := box36647_3_gram157_run0Rows.map Grid.ofRows
private theorem box36647_3_gram157_run0_eq : (box36647_3_gram156_left.bind (run row36647Orientation.signs 8 0x821082a621a68065859481946194956486549154815460525041)) = box36647_3_gram157_run0 := by decide +kernel

private def box36647_3_gram157_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram157_run0.bind (run row36647Orientation.signs 5 0x821082a621a680658594))).map Grid.toRows)
private def box36647_3_gram157_run8 : Option (Grid 11) := box36647_3_gram157_run8Rows.map Grid.ofRows
private theorem box36647_3_gram157_run8_eq : (box36647_3_gram157_run0.bind (run row36647Orientation.signs 5 0x821082a621a680658594)) = box36647_3_gram157_run8 := by decide +kernel

private theorem box36647_3_gram157_run : box36647_3_gram156_left.bind (run row36647Orientation.signs 13 0x821082a621a68065859481946194956486549154815460525041) = box36647_3_gram157_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x821082a621a68065859481946194956486549154815460525041 box36647_3_gram157_run0_eq (box36647_3_gram157_run8_eq)

def box36647_3_gram157 : Tree 11 := .close 13 0x821082a621a68065859481946194956486549154815460525041
private theorem box36647_3_gram157_checked : box36647_3_gram157.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram156_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram157_run (by decide +kernel)

private def box36647_3_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram156_right.bind (run row36647Orientation.signs 8 0x1054504240818120821081a62165806561945084865482549154805450626052425140515041))).map Grid.toRows)
private def box36647_3_gram158_run0 : Option (Grid 11) := box36647_3_gram158_run0Rows.map Grid.ofRows
private theorem box36647_3_gram158_run0_eq : (box36647_3_gram156_right.bind (run row36647Orientation.signs 8 0x1054504240818120821081a62165806561945084865482549154805450626052425140515041)) = box36647_3_gram158_run0 := by decide +kernel

private def box36647_3_gram158_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram158_run0.bind (run row36647Orientation.signs 8 0x1054504240818120821081a621658065619450848654))).map Grid.toRows)
private def box36647_3_gram158_run8 : Option (Grid 11) := box36647_3_gram158_run8Rows.map Grid.ofRows
private theorem box36647_3_gram158_run8_eq : (box36647_3_gram158_run0.bind (run row36647Orientation.signs 8 0x1054504240818120821081a621658065619450848654)) = box36647_3_gram158_run8 := by decide +kernel

private def box36647_3_gram158_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram158_run8.bind (run row36647Orientation.signs 3 0x105450424081))).map Grid.toRows)
private def box36647_3_gram158_run16 : Option (Grid 11) := box36647_3_gram158_run16Rows.map Grid.ofRows
private theorem box36647_3_gram158_run16_eq : (box36647_3_gram158_run8.bind (run row36647Orientation.signs 3 0x105450424081)) = box36647_3_gram158_run16 := by decide +kernel

private theorem box36647_3_gram158_run : box36647_3_gram156_right.bind (run row36647Orientation.signs 19 0x1054504240818120821081a62165806561945084865482549154805450626052425140515041) = box36647_3_gram158_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x1054504240818120821081a62165806561945084865482549154805450626052425140515041 box36647_3_gram158_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x1054504240818120821081a621658065619450848654 box36647_3_gram158_run8_eq (box36647_3_gram158_run16_eq))

def box36647_3_gram158 : Tree 11 := .close 19 0x1054504240818120821081a62165806561945084865482549154805450626052425140515041
private theorem box36647_3_gram158_checked : box36647_3_gram158.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram156_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram158_run (by decide +kernel)

def box36647_3_gram156 : Tree 11 := .split 33 0x85a6865485a695869854865485a6865485a6865485a6865485a6865485a6865485a68065865485a68654615285a621a686a461949154a465a2654265956450626052 4 5 (2980382994955) box36647_3_gram157 box36647_3_gram158
private theorem box36647_3_gram156_checked : box36647_3_gram156.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram155_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram156_run box36647_3_gram156_left_eq box36647_3_gram156_right_eq box36647_3_gram157_checked box36647_3_gram158_checked

private def box36647_3_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram155_right.bind (run row36647Orientation.signs 3 0x85a621a5a265))).map Grid.toRows)
private def box36647_3_gram159_run0 : Option (Grid 11) := box36647_3_gram159_run0Rows.map Grid.ofRows
private theorem box36647_3_gram159_run0_eq : (box36647_3_gram155_right.bind (run row36647Orientation.signs 3 0x85a621a5a265)) = box36647_3_gram159_run0 := by decide +kernel

private theorem box36647_3_gram159_run : box36647_3_gram155_right.bind (run row36647Orientation.signs 3 0x85a621a5a265) = box36647_3_gram159_run0 :=
  box36647_3_gram159_run0_eq

private def box36647_3_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram159_run0 0 0 4 5 (2980382994955) false).map Grid.toRows)
private def box36647_3_gram159_left : Option (Grid 11) := box36647_3_gram159_leftRows.map Grid.ofRows
private theorem box36647_3_gram159_left_eq : splitChild? row36647Orientation.signs box36647_3_gram159_run0 0 0 4 5 (2980382994955) false = box36647_3_gram159_left := by decide +kernel

private def box36647_3_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram159_run0 0 0 4 5 (2980382994955) true).map Grid.toRows)
private def box36647_3_gram159_right : Option (Grid 11) := box36647_3_gram159_rightRows.map Grid.ofRows
private theorem box36647_3_gram159_right_eq : splitChild? row36647Orientation.signs box36647_3_gram159_run0 0 0 4 5 (2980382994955) true = box36647_3_gram159_right := by decide +kernel

private def box36647_3_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram159_left.bind (run row36647Orientation.signs 8 0x84a2a4828210421040a8a065a08450848254815480546052405185a6806586a42154a4654265a062506260525041))).map Grid.toRows)
private def box36647_3_gram160_run0 : Option (Grid 11) := box36647_3_gram160_run0Rows.map Grid.ofRows
private theorem box36647_3_gram160_run0_eq : (box36647_3_gram159_left.bind (run row36647Orientation.signs 8 0x84a2a4828210421040a8a065a08450848254815480546052405185a6806586a42154a4654265a062506260525041)) = box36647_3_gram160_run0 := by decide +kernel

private def box36647_3_gram160_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram160_run0.bind (run row36647Orientation.signs 8 0x84a2a4828210421040a8a065a08450848254815480546052405185a68065))).map Grid.toRows)
private def box36647_3_gram160_run8 : Option (Grid 11) := box36647_3_gram160_run8Rows.map Grid.ofRows
private theorem box36647_3_gram160_run8_eq : (box36647_3_gram160_run0.bind (run row36647Orientation.signs 8 0x84a2a4828210421040a8a065a08450848254815480546052405185a68065)) = box36647_3_gram160_run8 := by decide +kernel

private def box36647_3_gram160_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram160_run8.bind (run row36647Orientation.signs 7 0x84a2a4828210421040a8a065a084))).map Grid.toRows)
private def box36647_3_gram160_run16 : Option (Grid 11) := box36647_3_gram160_run16Rows.map Grid.ofRows
private theorem box36647_3_gram160_run16_eq : (box36647_3_gram160_run8.bind (run row36647Orientation.signs 7 0x84a2a4828210421040a8a065a084)) = box36647_3_gram160_run16 := by decide +kernel

private theorem box36647_3_gram160_run : box36647_3_gram159_left.bind (run row36647Orientation.signs 23 0x84a2a4828210421040a8a065a08450848254815480546052405185a6806586a42154a4654265a062506260525041) = box36647_3_gram160_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x84a2a4828210421040a8a065a08450848254815480546052405185a6806586a42154a4654265a062506260525041 box36647_3_gram160_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x84a2a4828210421040a8a065a08450848254815480546052405185a68065 box36647_3_gram160_run8_eq (box36647_3_gram160_run16_eq))

def box36647_3_gram160 : Tree 11 := .close 23 0x84a2a4828210421040a8a065a08450848254815480546052405185a6806586a42154a4654265a062506260525041
private theorem box36647_3_gram160_checked : box36647_3_gram160.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram159_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram160_run (by decide +kernel)

private def box36647_3_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram159_right.bind (run row36647Orientation.signs 8 0x405185a686a49154a46542659564506260525041))).map Grid.toRows)
private def box36647_3_gram161_run0 : Option (Grid 11) := box36647_3_gram161_run0Rows.map Grid.ofRows
private theorem box36647_3_gram161_run0_eq : (box36647_3_gram159_right.bind (run row36647Orientation.signs 8 0x405185a686a49154a46542659564506260525041)) = box36647_3_gram161_run0 := by decide +kernel

private def box36647_3_gram161_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram161_run0.bind (run row36647Orientation.signs 2 0x405185a6))).map Grid.toRows)
private def box36647_3_gram161_run8 : Option (Grid 11) := box36647_3_gram161_run8Rows.map Grid.ofRows
private theorem box36647_3_gram161_run8_eq : (box36647_3_gram161_run0.bind (run row36647Orientation.signs 2 0x405185a6)) = box36647_3_gram161_run8 := by decide +kernel

private theorem box36647_3_gram161_run : box36647_3_gram159_right.bind (run row36647Orientation.signs 10 0x405185a686a49154a46542659564506260525041) = box36647_3_gram161_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x405185a686a49154a46542659564506260525041 box36647_3_gram161_run0_eq (box36647_3_gram161_run8_eq)

private def box36647_3_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram161_run8 0 0 4 6 (-183073406781042) false).map Grid.toRows)
private def box36647_3_gram161_left : Option (Grid 11) := box36647_3_gram161_leftRows.map Grid.ofRows
private theorem box36647_3_gram161_left_eq : splitChild? row36647Orientation.signs box36647_3_gram161_run8 0 0 4 6 (-183073406781042) false = box36647_3_gram161_left := by decide +kernel

private def box36647_3_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram161_run8 0 0 4 6 (-183073406781042) true).map Grid.toRows)
private def box36647_3_gram161_right : Option (Grid 11) := box36647_3_gram161_rightRows.map Grid.ofRows
private theorem box36647_3_gram161_right_eq : splitChild? row36647Orientation.signs box36647_3_gram161_run8 0 0 4 6 (-183073406781042) true = box36647_3_gram161_right := by decide +kernel

private def box36647_3_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram161_left.bind (run row36647Orientation.signs 8 0x80545042408142518120821082a985a621656194a9649854865491548054804185a681a6a46586a48694619495646154))).map Grid.toRows)
private def box36647_3_gram162_run0 : Option (Grid 11) := box36647_3_gram162_run0Rows.map Grid.ofRows
private theorem box36647_3_gram162_run0_eq : (box36647_3_gram161_left.bind (run row36647Orientation.signs 8 0x80545042408142518120821082a985a621656194a9649854865491548054804185a681a6a46586a48694619495646154)) = box36647_3_gram162_run0 := by decide +kernel

private def box36647_3_gram162_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram162_run0.bind (run row36647Orientation.signs 8 0x80545042408142518120821082a985a621656194a96498548654915480548041))).map Grid.toRows)
private def box36647_3_gram162_run8 : Option (Grid 11) := box36647_3_gram162_run8Rows.map Grid.ofRows
private theorem box36647_3_gram162_run8_eq : (box36647_3_gram162_run0.bind (run row36647Orientation.signs 8 0x80545042408142518120821082a985a621656194a96498548654915480548041)) = box36647_3_gram162_run8 := by decide +kernel

private def box36647_3_gram162_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram162_run8.bind (run row36647Orientation.signs 8 0x80545042408142518120821082a985a6))).map Grid.toRows)
private def box36647_3_gram162_run16 : Option (Grid 11) := box36647_3_gram162_run16Rows.map Grid.ofRows
private theorem box36647_3_gram162_run16_eq : (box36647_3_gram162_run8.bind (run row36647Orientation.signs 8 0x80545042408142518120821082a985a6)) = box36647_3_gram162_run16 := by decide +kernel

private theorem box36647_3_gram162_run : box36647_3_gram161_left.bind (run row36647Orientation.signs 24 0x80545042408142518120821082a985a621656194a9649854865491548054804185a681a6a46586a48694619495646154) = box36647_3_gram162_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x80545042408142518120821082a985a621656194a9649854865491548054804185a681a6a46586a48694619495646154 box36647_3_gram162_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x80545042408142518120821082a985a621656194a96498548654915480548041 box36647_3_gram162_run8_eq (box36647_3_gram162_run16_eq))

def box36647_3_gram162 : Tree 11 := .close 24 0x80545042408142518120821082a985a621656194a9649854865491548054804185a681a6a46586a48694619495646154
private theorem box36647_3_gram162_checked : box36647_3_gram162.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram161_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram162_run (by decide +kernel)

private def box36647_3_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram161_right.bind (run row36647Orientation.signs 8 0x1052504240818120821081a6825480546152425185a621a64265806561948654))).map Grid.toRows)
private def box36647_3_gram163_run0 : Option (Grid 11) := box36647_3_gram163_run0Rows.map Grid.ofRows
private theorem box36647_3_gram163_run0_eq : (box36647_3_gram161_right.bind (run row36647Orientation.signs 8 0x1052504240818120821081a6825480546152425185a621a64265806561948654)) = box36647_3_gram163_run0 := by decide +kernel

private def box36647_3_gram163_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram163_run0.bind (run row36647Orientation.signs 8 0x1052504240818120821081a682548054))).map Grid.toRows)
private def box36647_3_gram163_run8 : Option (Grid 11) := box36647_3_gram163_run8Rows.map Grid.ofRows
private theorem box36647_3_gram163_run8_eq : (box36647_3_gram163_run0.bind (run row36647Orientation.signs 8 0x1052504240818120821081a682548054)) = box36647_3_gram163_run8 := by decide +kernel

private theorem box36647_3_gram163_run : box36647_3_gram161_right.bind (run row36647Orientation.signs 16 0x1052504240818120821081a6825480546152425185a621a64265806561948654) = box36647_3_gram163_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x1052504240818120821081a6825480546152425185a621a64265806561948654 box36647_3_gram163_run0_eq (box36647_3_gram163_run8_eq)

def box36647_3_gram163 : Tree 11 := .close 16 0x1052504240818120821081a6825480546152425185a621a64265806561948654
private theorem box36647_3_gram163_checked : box36647_3_gram163.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram161_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram163_run (by decide +kernel)

def box36647_3_gram161 : Tree 11 := .split 10 0x405185a686a49154a46542659564506260525041 4 6 (-183073406781042) box36647_3_gram162 box36647_3_gram163
private theorem box36647_3_gram161_checked : box36647_3_gram161.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram159_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram161_run box36647_3_gram161_left_eq box36647_3_gram161_right_eq box36647_3_gram162_checked box36647_3_gram163_checked

def box36647_3_gram159 : Tree 11 := .split 3 0x85a621a5a265 4 5 (2980382994955) box36647_3_gram160 box36647_3_gram161
private theorem box36647_3_gram159_checked : box36647_3_gram159.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram155_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram159_run box36647_3_gram159_left_eq box36647_3_gram159_right_eq box36647_3_gram160_checked box36647_3_gram161_checked

def box36647_3_gram155 : Tree 11 := .split 4 0x82a642a686949864 5 6 (157345831954457) box36647_3_gram156 box36647_3_gram159
private theorem box36647_3_gram155_checked : box36647_3_gram155.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram154_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram155_run box36647_3_gram155_left_eq box36647_3_gram155_right_eq box36647_3_gram156_checked box36647_3_gram159_checked

private def box36647_3_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram154_right.bind (run row36647Orientation.signs 3 0x915443a8a465))).map Grid.toRows)
private def box36647_3_gram164_run0 : Option (Grid 11) := box36647_3_gram164_run0Rows.map Grid.ofRows
private theorem box36647_3_gram164_run0_eq : (box36647_3_gram154_right.bind (run row36647Orientation.signs 3 0x915443a8a465)) = box36647_3_gram164_run0 := by decide +kernel

private theorem box36647_3_gram164_run : box36647_3_gram154_right.bind (run row36647Orientation.signs 3 0x915443a8a465) = box36647_3_gram164_run0 :=
  box36647_3_gram164_run0_eq

private def box36647_3_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram164_run0 0 0 4 6 (-157345831954458) false).map Grid.toRows)
private def box36647_3_gram164_left : Option (Grid 11) := box36647_3_gram164_leftRows.map Grid.ofRows
private theorem box36647_3_gram164_left_eq : splitChild? row36647Orientation.signs box36647_3_gram164_run0 0 0 4 6 (-157345831954458) false = box36647_3_gram164_left := by decide +kernel

private def box36647_3_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram164_run0 0 0 4 6 (-157345831954458) true).map Grid.toRows)
private def box36647_3_gram164_right : Option (Grid 11) := box36647_3_gram164_rightRows.map Grid.ofRows
private theorem box36647_3_gram164_right_eq : splitChild? row36647Orientation.signs box36647_3_gram164_run0 0 0 4 6 (-157345831954458) true = box36647_3_gram164_right := by decide +kernel

private def box36647_3_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram164_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a621a6619486549154615285a621a686a4869461949564))).map Grid.toRows)
private def box36647_3_gram165_run0 : Option (Grid 11) := box36647_3_gram165_run0Rows.map Grid.ofRows
private theorem box36647_3_gram165_run0_eq : (box36647_3_gram164_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a621a6619486549154615285a621a686a4869461949564)) = box36647_3_gram165_run0 := by decide +kernel

private def box36647_3_gram165_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram165_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a621a661948654))).map Grid.toRows)
private def box36647_3_gram165_run8 : Option (Grid 11) := box36647_3_gram165_run8Rows.map Grid.ofRows
private theorem box36647_3_gram165_run8_eq : (box36647_3_gram165_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a621a661948654)) = box36647_3_gram165_run8 := by decide +kernel

private def box36647_3_gram165_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram165_run8.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a68654))).map Grid.toRows)
private def box36647_3_gram165_run16 : Option (Grid 11) := box36647_3_gram165_run16Rows.map Grid.ofRows
private theorem box36647_3_gram165_run16_eq : (box36647_3_gram165_run8.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a68654)) = box36647_3_gram165_run16 := by decide +kernel

private def box36647_3_gram165_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram165_run16.bind (run row36647Orientation.signs 2 0x85a68654))).map Grid.toRows)
private def box36647_3_gram165_run24 : Option (Grid 11) := box36647_3_gram165_run24Rows.map Grid.ofRows
private theorem box36647_3_gram165_run24_eq : (box36647_3_gram165_run16.bind (run row36647Orientation.signs 2 0x85a68654)) = box36647_3_gram165_run24 := by decide +kernel

private theorem box36647_3_gram165_run : box36647_3_gram164_left.bind (run row36647Orientation.signs 26 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a621a6619486549154615285a621a686a4869461949564) = box36647_3_gram165_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a621a6619486549154615285a621a686a4869461949564 box36647_3_gram165_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a621a661948654 box36647_3_gram165_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x85a6865485a6865485a6865485a6865485a68654 box36647_3_gram165_run16_eq (box36647_3_gram165_run24_eq)))

private def box36647_3_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram165_run24 0 0 5 6 (157345831954457) false).map Grid.toRows)
private def box36647_3_gram165_left : Option (Grid 11) := box36647_3_gram165_leftRows.map Grid.ofRows
private theorem box36647_3_gram165_left_eq : splitChild? row36647Orientation.signs box36647_3_gram165_run24 0 0 5 6 (157345831954457) false = box36647_3_gram165_left := by decide +kernel

private def box36647_3_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram165_run24 0 0 5 6 (157345831954457) true).map Grid.toRows)
private def box36647_3_gram165_right : Option (Grid 11) := box36647_3_gram165_rightRows.map Grid.ofRows
private theorem box36647_3_gram165_right_eq : splitChild? row36647Orientation.signs box36647_3_gram165_run24 0 0 5 6 (157345831954457) true = box36647_3_gram165_right := by decide +kernel

private def box36647_3_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram165_left.bind (run row36647Orientation.signs 8 0x821082a681a6a16580658194916498548654615260525061502185a6a265216561948564916486546152))).map Grid.toRows)
private def box36647_3_gram166_run0 : Option (Grid 11) := box36647_3_gram166_run0Rows.map Grid.ofRows
private theorem box36647_3_gram166_run0_eq : (box36647_3_gram165_left.bind (run row36647Orientation.signs 8 0x821082a681a6a16580658194916498548654615260525061502185a6a265216561948564916486546152)) = box36647_3_gram166_run0 := by decide +kernel

private def box36647_3_gram166_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram166_run0.bind (run row36647Orientation.signs 8 0x821082a681a6a165806581949164985486546152605250615021))).map Grid.toRows)
private def box36647_3_gram166_run8 : Option (Grid 11) := box36647_3_gram166_run8Rows.map Grid.ofRows
private theorem box36647_3_gram166_run8_eq : (box36647_3_gram166_run0.bind (run row36647Orientation.signs 8 0x821082a681a6a165806581949164985486546152605250615021)) = box36647_3_gram166_run8 := by decide +kernel

private def box36647_3_gram166_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram166_run8.bind (run row36647Orientation.signs 5 0x821082a681a6a1658065))).map Grid.toRows)
private def box36647_3_gram166_run16 : Option (Grid 11) := box36647_3_gram166_run16Rows.map Grid.ofRows
private theorem box36647_3_gram166_run16_eq : (box36647_3_gram166_run8.bind (run row36647Orientation.signs 5 0x821082a681a6a1658065)) = box36647_3_gram166_run16 := by decide +kernel

private theorem box36647_3_gram166_run : box36647_3_gram165_left.bind (run row36647Orientation.signs 21 0x821082a681a6a16580658194916498548654615260525061502185a6a265216561948564916486546152) = box36647_3_gram166_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x821082a681a6a16580658194916498548654615260525061502185a6a265216561948564916486546152 box36647_3_gram166_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x821082a681a6a165806581949164985486546152605250615021 box36647_3_gram166_run8_eq (box36647_3_gram166_run16_eq))

def box36647_3_gram166 : Tree 11 := .close 21 0x821082a681a6a16580658194916498548654615260525061502185a6a265216561948564916486546152
private theorem box36647_3_gram166_checked : box36647_3_gram166.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram165_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram166_run (by decide +kernel)

private def box36647_3_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram165_right.bind (run row36647Orientation.signs 8 0xa984a982a482821082a992a842858065a984a96498548654a482506260528542821082a985a681a680659854865450626052506185a692a682a6a984a9648654925450626152605285a6a465a2654265216595648654))).map Grid.toRows)
private def box36647_3_gram167_run0 : Option (Grid 11) := box36647_3_gram167_run0Rows.map Grid.ofRows
private theorem box36647_3_gram167_run0_eq : (box36647_3_gram165_right.bind (run row36647Orientation.signs 8 0xa984a982a482821082a992a842858065a984a96498548654a482506260528542821082a985a681a680659854865450626052506185a692a682a6a984a9648654925450626152605285a6a465a2654265216595648654)) = box36647_3_gram167_run0 := by decide +kernel

private def box36647_3_gram167_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram167_run0.bind (run row36647Orientation.signs 8 0xa984a982a482821082a992a842858065a984a96498548654a482506260528542821082a985a681a680659854865450626052506185a692a682a6a984a9648654925450626152))).map Grid.toRows)
private def box36647_3_gram167_run8 : Option (Grid 11) := box36647_3_gram167_run8Rows.map Grid.ofRows
private theorem box36647_3_gram167_run8_eq : (box36647_3_gram167_run0.bind (run row36647Orientation.signs 8 0xa984a982a482821082a992a842858065a984a96498548654a482506260528542821082a985a681a680659854865450626052506185a692a682a6a984a9648654925450626152)) = box36647_3_gram167_run8 := by decide +kernel

private def box36647_3_gram167_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram167_run8.bind (run row36647Orientation.signs 8 0xa984a982a482821082a992a842858065a984a96498548654a482506260528542821082a985a681a680659854865450626052506185a6))).map Grid.toRows)
private def box36647_3_gram167_run16 : Option (Grid 11) := box36647_3_gram167_run16Rows.map Grid.ofRows
private theorem box36647_3_gram167_run16_eq : (box36647_3_gram167_run8.bind (run row36647Orientation.signs 8 0xa984a982a482821082a992a842858065a984a96498548654a482506260528542821082a985a681a680659854865450626052506185a6)) = box36647_3_gram167_run16 := by decide +kernel

private def box36647_3_gram167_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram167_run16.bind (run row36647Orientation.signs 8 0xa984a982a482821082a992a842858065a984a96498548654a482506260528542821082a985a6))).map Grid.toRows)
private def box36647_3_gram167_run24 : Option (Grid 11) := box36647_3_gram167_run24Rows.map Grid.ofRows
private theorem box36647_3_gram167_run24_eq : (box36647_3_gram167_run16.bind (run row36647Orientation.signs 8 0xa984a982a482821082a992a842858065a984a96498548654a482506260528542821082a985a6)) = box36647_3_gram167_run24 := by decide +kernel

private def box36647_3_gram167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram167_run24.bind (run row36647Orientation.signs 8 0xa984a982a482821082a992a842858065a984a9649854))).map Grid.toRows)
private def box36647_3_gram167_run32 : Option (Grid 11) := box36647_3_gram167_run32Rows.map Grid.ofRows
private theorem box36647_3_gram167_run32_eq : (box36647_3_gram167_run24.bind (run row36647Orientation.signs 8 0xa984a982a482821082a992a842858065a984a9649854)) = box36647_3_gram167_run32 := by decide +kernel

private def box36647_3_gram167_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram167_run32.bind (run row36647Orientation.signs 3 0xa984a982a482))).map Grid.toRows)
private def box36647_3_gram167_run40 : Option (Grid 11) := box36647_3_gram167_run40Rows.map Grid.ofRows
private theorem box36647_3_gram167_run40_eq : (box36647_3_gram167_run32.bind (run row36647Orientation.signs 3 0xa984a982a482)) = box36647_3_gram167_run40 := by decide +kernel

private theorem box36647_3_gram167_run : box36647_3_gram165_right.bind (run row36647Orientation.signs 43 0xa984a982a482821082a992a842858065a984a96498548654a482506260528542821082a985a681a680659854865450626052506185a692a682a6a984a9648654925450626152605285a6a465a2654265216595648654) = box36647_3_gram167_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0xa984a982a482821082a992a842858065a984a96498548654a482506260528542821082a985a681a680659854865450626052506185a692a682a6a984a9648654925450626152605285a6a465a2654265216595648654 box36647_3_gram167_run0_eq (run_from_eq row36647Orientation.signs 8 27 0xa984a982a482821082a992a842858065a984a96498548654a482506260528542821082a985a681a680659854865450626052506185a692a682a6a984a9648654925450626152 box36647_3_gram167_run8_eq (run_from_eq row36647Orientation.signs 8 19 0xa984a982a482821082a992a842858065a984a96498548654a482506260528542821082a985a681a680659854865450626052506185a6 box36647_3_gram167_run16_eq (run_from_eq row36647Orientation.signs 8 11 0xa984a982a482821082a992a842858065a984a96498548654a482506260528542821082a985a6 box36647_3_gram167_run24_eq (run_from_eq row36647Orientation.signs 8 3 0xa984a982a482821082a992a842858065a984a9649854 box36647_3_gram167_run32_eq (box36647_3_gram167_run40_eq)))))

def box36647_3_gram167 : Tree 11 := .close 43 0xa984a982a482821082a992a842858065a984a96498548654a482506260528542821082a985a681a680659854865450626052506185a692a682a6a984a9648654925450626152605285a6a465a2654265216595648654
private theorem box36647_3_gram167_checked : box36647_3_gram167.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram165_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram167_run (by decide +kernel)

def box36647_3_gram165 : Tree 11 := .split 26 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a621a6619486549154615285a621a686a4869461949564 5 6 (157345831954457) box36647_3_gram166 box36647_3_gram167
private theorem box36647_3_gram165_checked : box36647_3_gram165.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram164_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram165_run box36647_3_gram165_left_eq box36647_3_gram165_right_eq box36647_3_gram166_checked box36647_3_gram167_checked

private def box36647_3_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram164_right.bind (run row36647Orientation.signs 8 0x8061806563849864605286a150613210819491646152312081a985a6216586a46194a964986491649154615221a6a46561949564))).map Grid.toRows)
private def box36647_3_gram168_run0 : Option (Grid 11) := box36647_3_gram168_run0Rows.map Grid.ofRows
private theorem box36647_3_gram168_run0_eq : (box36647_3_gram164_right.bind (run row36647Orientation.signs 8 0x8061806563849864605286a150613210819491646152312081a985a6216586a46194a964986491649154615221a6a46561949564)) = box36647_3_gram168_run0 := by decide +kernel

private def box36647_3_gram168_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram168_run0.bind (run row36647Orientation.signs 8 0x8061806563849864605286a150613210819491646152312081a985a6216586a46194a964))).map Grid.toRows)
private def box36647_3_gram168_run8 : Option (Grid 11) := box36647_3_gram168_run8Rows.map Grid.ofRows
private theorem box36647_3_gram168_run8_eq : (box36647_3_gram168_run0.bind (run row36647Orientation.signs 8 0x8061806563849864605286a150613210819491646152312081a985a6216586a46194a964)) = box36647_3_gram168_run8 := by decide +kernel

private def box36647_3_gram168_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram168_run8.bind (run row36647Orientation.signs 8 0x8061806563849864605286a15061321081949164))).map Grid.toRows)
private def box36647_3_gram168_run16 : Option (Grid 11) := box36647_3_gram168_run16Rows.map Grid.ofRows
private theorem box36647_3_gram168_run16_eq : (box36647_3_gram168_run8.bind (run row36647Orientation.signs 8 0x8061806563849864605286a15061321081949164)) = box36647_3_gram168_run16 := by decide +kernel

private def box36647_3_gram168_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram168_run16.bind (run row36647Orientation.signs 2 0x80618065))).map Grid.toRows)
private def box36647_3_gram168_run24 : Option (Grid 11) := box36647_3_gram168_run24Rows.map Grid.ofRows
private theorem box36647_3_gram168_run24_eq : (box36647_3_gram168_run16.bind (run row36647Orientation.signs 2 0x80618065)) = box36647_3_gram168_run24 := by decide +kernel

private theorem box36647_3_gram168_run : box36647_3_gram164_right.bind (run row36647Orientation.signs 26 0x8061806563849864605286a150613210819491646152312081a985a6216586a46194a964986491649154615221a6a46561949564) = box36647_3_gram168_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x8061806563849864605286a150613210819491646152312081a985a6216586a46194a964986491649154615221a6a46561949564 box36647_3_gram168_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x8061806563849864605286a150613210819491646152312081a985a6216586a46194a964 box36647_3_gram168_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x8061806563849864605286a15061321081949164 box36647_3_gram168_run16_eq (box36647_3_gram168_run24_eq)))

private def box36647_3_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram168_run24 0 0 5 6 (157345831954457) false).map Grid.toRows)
private def box36647_3_gram168_left : Option (Grid 11) := box36647_3_gram168_leftRows.map Grid.ofRows
private theorem box36647_3_gram168_left_eq : splitChild? row36647Orientation.signs box36647_3_gram168_run24 0 0 5 6 (157345831954457) false = box36647_3_gram168_left := by decide +kernel

private def box36647_3_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram168_run24 0 0 5 6 (157345831954457) true).map Grid.toRows)
private def box36647_3_gram168_right : Option (Grid 11) := box36647_3_gram168_rightRows.map Grid.ofRows
private theorem box36647_3_gram168_right_eq : splitChild? row36647Orientation.signs box36647_3_gram168_run24 0 0 5 6 (157345831954457) true = box36647_3_gram168_right := by decide +kernel

private def box36647_3_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram168_left.bind (run row36647Orientation.signs 8 0x92a892a6928682a5a984a964986486a1821081a9a465a265a165819491646152))).map Grid.toRows)
private def box36647_3_gram169_run0 : Option (Grid 11) := box36647_3_gram169_run0Rows.map Grid.ofRows
private theorem box36647_3_gram169_run0_eq : (box36647_3_gram168_left.bind (run row36647Orientation.signs 8 0x92a892a6928682a5a984a964986486a1821081a9a465a265a165819491646152)) = box36647_3_gram169_run0 := by decide +kernel

private def box36647_3_gram169_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram169_run0.bind (run row36647Orientation.signs 8 0x92a892a6928682a5a984a964986486a1))).map Grid.toRows)
private def box36647_3_gram169_run8 : Option (Grid 11) := box36647_3_gram169_run8Rows.map Grid.ofRows
private theorem box36647_3_gram169_run8_eq : (box36647_3_gram169_run0.bind (run row36647Orientation.signs 8 0x92a892a6928682a5a984a964986486a1)) = box36647_3_gram169_run8 := by decide +kernel

private theorem box36647_3_gram169_run : box36647_3_gram168_left.bind (run row36647Orientation.signs 16 0x92a892a6928682a5a984a964986486a1821081a9a465a265a165819491646152) = box36647_3_gram169_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x92a892a6928682a5a984a964986486a1821081a9a465a265a165819491646152 box36647_3_gram169_run0_eq (box36647_3_gram169_run8_eq)

def box36647_3_gram169 : Tree 11 := .close 16 0x92a892a6928682a5a984a964986486a1821081a9a465a265a165819491646152
private theorem box36647_3_gram169_checked : box36647_3_gram169.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram168_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram169_run (by decide +kernel)

private def box36647_3_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram168_right.bind (run row36647Orientation.signs 8 0xa210a098806586a4a964a083a05260525042806190519041a3213160321085a6a465a265426521654065956463725062765260525061))).map Grid.toRows)
private def box36647_3_gram170_run0 : Option (Grid 11) := box36647_3_gram170_run0Rows.map Grid.ofRows
private theorem box36647_3_gram170_run0_eq : (box36647_3_gram168_right.bind (run row36647Orientation.signs 8 0xa210a098806586a4a964a083a05260525042806190519041a3213160321085a6a465a265426521654065956463725062765260525061)) = box36647_3_gram170_run0 := by decide +kernel

private def box36647_3_gram170_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram170_run0.bind (run row36647Orientation.signs 8 0xa210a098806586a4a964a083a05260525042806190519041a3213160321085a6a465a2654265))).map Grid.toRows)
private def box36647_3_gram170_run8 : Option (Grid 11) := box36647_3_gram170_run8Rows.map Grid.ofRows
private theorem box36647_3_gram170_run8_eq : (box36647_3_gram170_run0.bind (run row36647Orientation.signs 8 0xa210a098806586a4a964a083a05260525042806190519041a3213160321085a6a465a2654265)) = box36647_3_gram170_run8 := by decide +kernel

private def box36647_3_gram170_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram170_run8.bind (run row36647Orientation.signs 8 0xa210a098806586a4a964a083a0526052504280619051))).map Grid.toRows)
private def box36647_3_gram170_run16 : Option (Grid 11) := box36647_3_gram170_run16Rows.map Grid.ofRows
private theorem box36647_3_gram170_run16_eq : (box36647_3_gram170_run8.bind (run row36647Orientation.signs 8 0xa210a098806586a4a964a083a0526052504280619051)) = box36647_3_gram170_run16 := by decide +kernel

private def box36647_3_gram170_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram170_run16.bind (run row36647Orientation.signs 3 0xa210a0988065))).map Grid.toRows)
private def box36647_3_gram170_run24 : Option (Grid 11) := box36647_3_gram170_run24Rows.map Grid.ofRows
private theorem box36647_3_gram170_run24_eq : (box36647_3_gram170_run16.bind (run row36647Orientation.signs 3 0xa210a0988065)) = box36647_3_gram170_run24 := by decide +kernel

private theorem box36647_3_gram170_run : box36647_3_gram168_right.bind (run row36647Orientation.signs 27 0xa210a098806586a4a964a083a05260525042806190519041a3213160321085a6a465a265426521654065956463725062765260525061) = box36647_3_gram170_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0xa210a098806586a4a964a083a05260525042806190519041a3213160321085a6a465a265426521654065956463725062765260525061 box36647_3_gram170_run0_eq (run_from_eq row36647Orientation.signs 8 11 0xa210a098806586a4a964a083a05260525042806190519041a3213160321085a6a465a2654265 box36647_3_gram170_run8_eq (run_from_eq row36647Orientation.signs 8 3 0xa210a098806586a4a964a083a0526052504280619051 box36647_3_gram170_run16_eq (box36647_3_gram170_run24_eq)))

def box36647_3_gram170 : Tree 11 := .close 27 0xa210a098806586a4a964a083a05260525042806190519041a3213160321085a6a465a265426521654065956463725062765260525061
private theorem box36647_3_gram170_checked : box36647_3_gram170.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram168_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram170_run (by decide +kernel)

def box36647_3_gram168 : Tree 11 := .split 26 0x8061806563849864605286a150613210819491646152312081a985a6216586a46194a964986491649154615221a6a46561949564 5 6 (157345831954457) box36647_3_gram169 box36647_3_gram170
private theorem box36647_3_gram168_checked : box36647_3_gram168.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram164_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram168_run box36647_3_gram168_left_eq box36647_3_gram168_right_eq box36647_3_gram169_checked box36647_3_gram170_checked

def box36647_3_gram164 : Tree 11 := .split 3 0x915443a8a465 4 6 (-157345831954458) box36647_3_gram165 box36647_3_gram168
private theorem box36647_3_gram164_checked : box36647_3_gram164.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram154_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram164_run box36647_3_gram164_left_eq box36647_3_gram164_right_eq box36647_3_gram165_checked box36647_3_gram168_checked

def box36647_3_gram154 : Tree 11 := .split 4 0x42a6a45142515041 4 6 (-170209619367750) box36647_3_gram155 box36647_3_gram164
private theorem box36647_3_gram154_checked : box36647_3_gram154.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram153_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram154_run box36647_3_gram154_left_eq box36647_3_gram154_right_eq box36647_3_gram155_checked box36647_3_gram164_checked

private theorem box36647_3_gram171_run : box36647_3_gram153_right.bind (run row36647Orientation.signs 0 0x0) = box36647_3_gram153_right :=
  run_from_zero row36647Orientation.signs 0 box36647_3_gram153_right

private def box36647_3_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram153_right 0 0 4 6 (-170209619367750) false).map Grid.toRows)
private def box36647_3_gram171_left : Option (Grid 11) := box36647_3_gram171_leftRows.map Grid.ofRows
private theorem box36647_3_gram171_left_eq : splitChild? row36647Orientation.signs box36647_3_gram153_right 0 0 4 6 (-170209619367750) false = box36647_3_gram171_left := by decide +kernel

private def box36647_3_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram153_right 0 0 4 6 (-170209619367750) true).map Grid.toRows)
private def box36647_3_gram171_right : Option (Grid 11) := box36647_3_gram171_rightRows.map Grid.ofRows
private theorem box36647_3_gram171_right_eq : splitChild? row36647Orientation.signs box36647_3_gram153_right 0 0 4 6 (-170209619367750) true = box36647_3_gram171_right := by decide +kernel

private def box36647_3_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram171_left.bind (run row36647Orientation.signs 5 0xa96482a6a49686949864))).map Grid.toRows)
private def box36647_3_gram172_run0 : Option (Grid 11) := box36647_3_gram172_run0Rows.map Grid.ofRows
private theorem box36647_3_gram172_run0_eq : (box36647_3_gram171_left.bind (run row36647Orientation.signs 5 0xa96482a6a49686949864)) = box36647_3_gram172_run0 := by decide +kernel

private theorem box36647_3_gram172_run : box36647_3_gram171_left.bind (run row36647Orientation.signs 5 0xa96482a6a49686949864) = box36647_3_gram172_run0 :=
  box36647_3_gram172_run0_eq

private def box36647_3_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram172_run0 0 0 4 5 (28707957821539) false).map Grid.toRows)
private def box36647_3_gram172_left : Option (Grid 11) := box36647_3_gram172_leftRows.map Grid.ofRows
private theorem box36647_3_gram172_left_eq : splitChild? row36647Orientation.signs box36647_3_gram172_run0 0 0 4 5 (28707957821539) false = box36647_3_gram172_left := by decide +kernel

private def box36647_3_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram172_run0 0 0 4 5 (28707957821539) true).map Grid.toRows)
private def box36647_3_gram172_right : Option (Grid 11) := box36647_3_gram172_rightRows.map Grid.ofRows
private theorem box36647_3_gram172_right_eq : splitChild? row36647Orientation.signs box36647_3_gram172_run0 0 0 4 5 (28707957821539) true = box36647_3_gram172_right := by decide +kernel

private def box36647_3_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram172_left.bind (run row36647Orientation.signs 5 0x90416194915495644051))).map Grid.toRows)
private def box36647_3_gram173_run0 : Option (Grid 11) := box36647_3_gram173_run0Rows.map Grid.ofRows
private theorem box36647_3_gram173_run0_eq : (box36647_3_gram172_left.bind (run row36647Orientation.signs 5 0x90416194915495644051)) = box36647_3_gram173_run0 := by decide +kernel

private theorem box36647_3_gram173_run : box36647_3_gram172_left.bind (run row36647Orientation.signs 5 0x90416194915495644051) = box36647_3_gram173_run0 :=
  box36647_3_gram173_run0_eq

private def box36647_3_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram173_run0 0 0 5 6 (157345831954457) false).map Grid.toRows)
private def box36647_3_gram173_left : Option (Grid 11) := box36647_3_gram173_leftRows.map Grid.ofRows
private theorem box36647_3_gram173_left_eq : splitChild? row36647Orientation.signs box36647_3_gram173_run0 0 0 5 6 (157345831954457) false = box36647_3_gram173_left := by decide +kernel

private def box36647_3_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram173_run0 0 0 5 6 (157345831954457) true).map Grid.toRows)
private def box36647_3_gram173_right : Option (Grid 11) := box36647_3_gram173_rightRows.map Grid.ofRows
private theorem box36647_3_gram173_right_eq : splitChild? row36647Orientation.signs box36647_3_gram173_run0 0 0 5 6 (157345831954457) true = box36647_3_gram173_right := by decide +kernel

private def box36647_3_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram173_left.bind (run row36647Orientation.signs 8 0xa210a083a34243a880548041a3213120321085a681a661524051a021502131202154a06242514265216561949154615221a642a5a465a2659564))).map Grid.toRows)
private def box36647_3_gram174_run0 : Option (Grid 11) := box36647_3_gram174_run0Rows.map Grid.ofRows
private theorem box36647_3_gram174_run0_eq : (box36647_3_gram173_left.bind (run row36647Orientation.signs 8 0xa210a083a34243a880548041a3213120321085a681a661524051a021502131202154a06242514265216561949154615221a642a5a465a2659564)) = box36647_3_gram174_run0 := by decide +kernel

private def box36647_3_gram174_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram174_run0.bind (run row36647Orientation.signs 8 0xa210a083a34243a880548041a3213120321085a681a661524051a021502131202154a062425142652165))).map Grid.toRows)
private def box36647_3_gram174_run8 : Option (Grid 11) := box36647_3_gram174_run8Rows.map Grid.ofRows
private theorem box36647_3_gram174_run8_eq : (box36647_3_gram174_run0.bind (run row36647Orientation.signs 8 0xa210a083a34243a880548041a3213120321085a681a661524051a021502131202154a062425142652165)) = box36647_3_gram174_run8 := by decide +kernel

private def box36647_3_gram174_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram174_run8.bind (run row36647Orientation.signs 8 0xa210a083a34243a880548041a3213120321085a681a661524051))).map Grid.toRows)
private def box36647_3_gram174_run16 : Option (Grid 11) := box36647_3_gram174_run16Rows.map Grid.ofRows
private theorem box36647_3_gram174_run16_eq : (box36647_3_gram174_run8.bind (run row36647Orientation.signs 8 0xa210a083a34243a880548041a3213120321085a681a661524051)) = box36647_3_gram174_run16 := by decide +kernel

private def box36647_3_gram174_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram174_run16.bind (run row36647Orientation.signs 5 0xa210a083a34243a88054))).map Grid.toRows)
private def box36647_3_gram174_run24 : Option (Grid 11) := box36647_3_gram174_run24Rows.map Grid.ofRows
private theorem box36647_3_gram174_run24_eq : (box36647_3_gram174_run16.bind (run row36647Orientation.signs 5 0xa210a083a34243a88054)) = box36647_3_gram174_run24 := by decide +kernel

private theorem box36647_3_gram174_run : box36647_3_gram173_left.bind (run row36647Orientation.signs 29 0xa210a083a34243a880548041a3213120321085a681a661524051a021502131202154a06242514265216561949154615221a642a5a465a2659564) = box36647_3_gram174_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0xa210a083a34243a880548041a3213120321085a681a661524051a021502131202154a06242514265216561949154615221a642a5a465a2659564 box36647_3_gram174_run0_eq (run_from_eq row36647Orientation.signs 8 13 0xa210a083a34243a880548041a3213120321085a681a661524051a021502131202154a062425142652165 box36647_3_gram174_run8_eq (run_from_eq row36647Orientation.signs 8 5 0xa210a083a34243a880548041a3213120321085a681a661524051 box36647_3_gram174_run16_eq (box36647_3_gram174_run24_eq)))

def box36647_3_gram174 : Tree 11 := .close 29 0xa210a083a34243a880548041a3213120321085a681a661524051a021502131202154a06242514265216561949154615221a642a5a465a2659564
private theorem box36647_3_gram174_checked : box36647_3_gram174.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram173_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram174_run (by decide +kernel)

private def box36647_3_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram173_right.bind (run row36647Orientation.signs 8 0x92549562925495629254956292544265a452429692a1a961927676a561949154a7526152a052425121a5a2659564))).map Grid.toRows)
private def box36647_3_gram175_run0 : Option (Grid 11) := box36647_3_gram175_run0Rows.map Grid.ofRows
private theorem box36647_3_gram175_run0_eq : (box36647_3_gram173_right.bind (run row36647Orientation.signs 8 0x92549562925495629254956292544265a452429692a1a961927676a561949154a7526152a052425121a5a2659564)) = box36647_3_gram175_run0 := by decide +kernel

private def box36647_3_gram175_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram175_run0.bind (run row36647Orientation.signs 8 0x92549562925495629254956292544265a452429692a1a961927676a56194))).map Grid.toRows)
private def box36647_3_gram175_run8 : Option (Grid 11) := box36647_3_gram175_run8Rows.map Grid.ofRows
private theorem box36647_3_gram175_run8_eq : (box36647_3_gram175_run0.bind (run row36647Orientation.signs 8 0x92549562925495629254956292544265a452429692a1a961927676a56194)) = box36647_3_gram175_run8 := by decide +kernel

private def box36647_3_gram175_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram175_run8.bind (run row36647Orientation.signs 7 0x9254956292549562925495629254))).map Grid.toRows)
private def box36647_3_gram175_run16 : Option (Grid 11) := box36647_3_gram175_run16Rows.map Grid.ofRows
private theorem box36647_3_gram175_run16_eq : (box36647_3_gram175_run8.bind (run row36647Orientation.signs 7 0x9254956292549562925495629254)) = box36647_3_gram175_run16 := by decide +kernel

private theorem box36647_3_gram175_run : box36647_3_gram173_right.bind (run row36647Orientation.signs 23 0x92549562925495629254956292544265a452429692a1a961927676a561949154a7526152a052425121a5a2659564) = box36647_3_gram175_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x92549562925495629254956292544265a452429692a1a961927676a561949154a7526152a052425121a5a2659564 box36647_3_gram175_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x92549562925495629254956292544265a452429692a1a961927676a56194 box36647_3_gram175_run8_eq (box36647_3_gram175_run16_eq))

private def box36647_3_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram175_run16 0 0 4 6 (-183073406781042) false).map Grid.toRows)
private def box36647_3_gram175_left : Option (Grid 11) := box36647_3_gram175_leftRows.map Grid.ofRows
private theorem box36647_3_gram175_left_eq : splitChild? row36647Orientation.signs box36647_3_gram175_run16 0 0 4 6 (-183073406781042) false = box36647_3_gram175_left := by decide +kernel

private def box36647_3_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram175_run16 0 0 4 6 (-183073406781042) true).map Grid.toRows)
private def box36647_3_gram175_right : Option (Grid 11) := box36647_3_gram175_rightRows.map Grid.ofRows
private theorem box36647_3_gram175_right_eq : splitChild? row36647Orientation.signs box36647_3_gram175_run16 0 0 4 6 (-183073406781042) true = box36647_3_gram175_right := by decide +kernel

private def box36647_3_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram175_left.bind (run row36647Orientation.signs 8 0x804343a2a48243824082437240818041328081208210321082a942969854925481548054405180415021312085a981a998542154a961425121a985a642966194a96492549154615221a67496a4656194956491549562))).map Grid.toRows)
private def box36647_3_gram176_run0 : Option (Grid 11) := box36647_3_gram176_run0Rows.map Grid.ofRows
private theorem box36647_3_gram176_run0_eq : (box36647_3_gram175_left.bind (run row36647Orientation.signs 8 0x804343a2a48243824082437240818041328081208210321082a942969854925481548054405180415021312085a981a998542154a961425121a985a642966194a96492549154615221a67496a4656194956491549562)) = box36647_3_gram176_run0 := by decide +kernel

private def box36647_3_gram176_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram176_run0.bind (run row36647Orientation.signs 8 0x804343a2a48243824082437240818041328081208210321082a942969854925481548054405180415021312085a981a998542154a961425121a985a642966194a96492549154))).map Grid.toRows)
private def box36647_3_gram176_run8 : Option (Grid 11) := box36647_3_gram176_run8Rows.map Grid.ofRows
private theorem box36647_3_gram176_run8_eq : (box36647_3_gram176_run0.bind (run row36647Orientation.signs 8 0x804343a2a48243824082437240818041328081208210321082a942969854925481548054405180415021312085a981a998542154a961425121a985a642966194a96492549154)) = box36647_3_gram176_run8 := by decide +kernel

private def box36647_3_gram176_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram176_run8.bind (run row36647Orientation.signs 8 0x804343a2a48243824082437240818041328081208210321082a942969854925481548054405180415021312085a981a998542154a961))).map Grid.toRows)
private def box36647_3_gram176_run16 : Option (Grid 11) := box36647_3_gram176_run16Rows.map Grid.ofRows
private theorem box36647_3_gram176_run16_eq : (box36647_3_gram176_run8.bind (run row36647Orientation.signs 8 0x804343a2a48243824082437240818041328081208210321082a942969854925481548054405180415021312085a981a998542154a961)) = box36647_3_gram176_run16 := by decide +kernel

private def box36647_3_gram176_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram176_run16.bind (run row36647Orientation.signs 8 0x804343a2a48243824082437240818041328081208210321082a9429698549254815480544051))).map Grid.toRows)
private def box36647_3_gram176_run24 : Option (Grid 11) := box36647_3_gram176_run24Rows.map Grid.ofRows
private theorem box36647_3_gram176_run24_eq : (box36647_3_gram176_run16.bind (run row36647Orientation.signs 8 0x804343a2a48243824082437240818041328081208210321082a9429698549254815480544051)) = box36647_3_gram176_run24 := by decide +kernel

private def box36647_3_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram176_run24.bind (run row36647Orientation.signs 8 0x804343a2a48243824082437240818041328081208210))).map Grid.toRows)
private def box36647_3_gram176_run32 : Option (Grid 11) := box36647_3_gram176_run32Rows.map Grid.ofRows
private theorem box36647_3_gram176_run32_eq : (box36647_3_gram176_run24.bind (run row36647Orientation.signs 8 0x804343a2a48243824082437240818041328081208210)) = box36647_3_gram176_run32 := by decide +kernel

private def box36647_3_gram176_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram176_run32.bind (run row36647Orientation.signs 3 0x804343a2a482))).map Grid.toRows)
private def box36647_3_gram176_run40 : Option (Grid 11) := box36647_3_gram176_run40Rows.map Grid.ofRows
private theorem box36647_3_gram176_run40_eq : (box36647_3_gram176_run32.bind (run row36647Orientation.signs 3 0x804343a2a482)) = box36647_3_gram176_run40 := by decide +kernel

private theorem box36647_3_gram176_run : box36647_3_gram175_left.bind (run row36647Orientation.signs 43 0x804343a2a48243824082437240818041328081208210321082a942969854925481548054405180415021312085a981a998542154a961425121a985a642966194a96492549154615221a67496a4656194956491549562) = box36647_3_gram176_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x804343a2a48243824082437240818041328081208210321082a942969854925481548054405180415021312085a981a998542154a961425121a985a642966194a96492549154615221a67496a4656194956491549562 box36647_3_gram176_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x804343a2a48243824082437240818041328081208210321082a942969854925481548054405180415021312085a981a998542154a961425121a985a642966194a96492549154 box36647_3_gram176_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x804343a2a48243824082437240818041328081208210321082a942969854925481548054405180415021312085a981a998542154a961 box36647_3_gram176_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x804343a2a48243824082437240818041328081208210321082a9429698549254815480544051 box36647_3_gram176_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x804343a2a48243824082437240818041328081208210 box36647_3_gram176_run32_eq (box36647_3_gram176_run40_eq)))))

def box36647_3_gram176 : Tree 11 := .close 43 0x804343a2a48243824082437240818041328081208210321082a942969854925481548054405180415021312085a981a998542154a961425121a985a642966194a96492549154615221a67496a4656194956491549562
private theorem box36647_3_gram176_checked : box36647_3_gram176.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram175_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram176_run (by decide +kernel)

private def box36647_3_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram175_right.bind (run row36647Orientation.signs 8 0x941090a840a8a084985490548054a96140518041a021502181a985a686a46194a964985491542154a452615285a6a4654265216561949564))).map Grid.toRows)
private def box36647_3_gram177_run0 : Option (Grid 11) := box36647_3_gram177_run0Rows.map Grid.ofRows
private theorem box36647_3_gram177_run0_eq : (box36647_3_gram175_right.bind (run row36647Orientation.signs 8 0x941090a840a8a084985490548054a96140518041a021502181a985a686a46194a964985491542154a452615285a6a4654265216561949564)) = box36647_3_gram177_run0 := by decide +kernel

private def box36647_3_gram177_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram177_run0.bind (run row36647Orientation.signs 8 0x941090a840a8a084985490548054a96140518041a021502181a985a686a46194a964985491542154))).map Grid.toRows)
private def box36647_3_gram177_run8 : Option (Grid 11) := box36647_3_gram177_run8Rows.map Grid.ofRows
private theorem box36647_3_gram177_run8_eq : (box36647_3_gram177_run0.bind (run row36647Orientation.signs 8 0x941090a840a8a084985490548054a96140518041a021502181a985a686a46194a964985491542154)) = box36647_3_gram177_run8 := by decide +kernel

private def box36647_3_gram177_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram177_run8.bind (run row36647Orientation.signs 8 0x941090a840a8a084985490548054a96140518041a0215021))).map Grid.toRows)
private def box36647_3_gram177_run16 : Option (Grid 11) := box36647_3_gram177_run16Rows.map Grid.ofRows
private theorem box36647_3_gram177_run16_eq : (box36647_3_gram177_run8.bind (run row36647Orientation.signs 8 0x941090a840a8a084985490548054a96140518041a0215021)) = box36647_3_gram177_run16 := by decide +kernel

private def box36647_3_gram177_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram177_run16.bind (run row36647Orientation.signs 4 0x941090a840a8a084))).map Grid.toRows)
private def box36647_3_gram177_run24 : Option (Grid 11) := box36647_3_gram177_run24Rows.map Grid.ofRows
private theorem box36647_3_gram177_run24_eq : (box36647_3_gram177_run16.bind (run row36647Orientation.signs 4 0x941090a840a8a084)) = box36647_3_gram177_run24 := by decide +kernel

private theorem box36647_3_gram177_run : box36647_3_gram175_right.bind (run row36647Orientation.signs 28 0x941090a840a8a084985490548054a96140518041a021502181a985a686a46194a964985491542154a452615285a6a4654265216561949564) = box36647_3_gram177_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x941090a840a8a084985490548054a96140518041a021502181a985a686a46194a964985491542154a452615285a6a4654265216561949564 box36647_3_gram177_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x941090a840a8a084985490548054a96140518041a021502181a985a686a46194a964985491542154 box36647_3_gram177_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x941090a840a8a084985490548054a96140518041a0215021 box36647_3_gram177_run16_eq (box36647_3_gram177_run24_eq)))

def box36647_3_gram177 : Tree 11 := .close 28 0x941090a840a8a084985490548054a96140518041a021502181a985a686a46194a964985491542154a452615285a6a4654265216561949564
private theorem box36647_3_gram177_checked : box36647_3_gram177.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram175_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram177_run (by decide +kernel)

def box36647_3_gram175 : Tree 11 := .split 23 0x92549562925495629254956292544265a452429692a1a961927676a561949154a7526152a052425121a5a2659564 4 6 (-183073406781042) box36647_3_gram176 box36647_3_gram177
private theorem box36647_3_gram175_checked : box36647_3_gram175.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram173_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram175_run box36647_3_gram175_left_eq box36647_3_gram175_right_eq box36647_3_gram176_checked box36647_3_gram177_checked

def box36647_3_gram173 : Tree 11 := .split 5 0x90416194915495644051 5 6 (157345831954457) box36647_3_gram174 box36647_3_gram175
private theorem box36647_3_gram173_checked : box36647_3_gram173.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram172_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram173_run box36647_3_gram173_left_eq box36647_3_gram173_right_eq box36647_3_gram174_checked box36647_3_gram175_checked

private def box36647_3_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram172_right.bind (run row36647Orientation.signs 8 0x925442969254429692544296925442969254429692544296925442969254429692a16194915495644251))).map Grid.toRows)
private def box36647_3_gram178_run0 : Option (Grid 11) := box36647_3_gram178_run0Rows.map Grid.ofRows
private theorem box36647_3_gram178_run0_eq : (box36647_3_gram172_right.bind (run row36647Orientation.signs 8 0x925442969254429692544296925442969254429692544296925442969254429692a16194915495644251)) = box36647_3_gram178_run0 := by decide +kernel

private def box36647_3_gram178_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram178_run0.bind (run row36647Orientation.signs 8 0x9254429692544296925442969254429692544296925442969254))).map Grid.toRows)
private def box36647_3_gram178_run8 : Option (Grid 11) := box36647_3_gram178_run8Rows.map Grid.ofRows
private theorem box36647_3_gram178_run8_eq : (box36647_3_gram178_run0.bind (run row36647Orientation.signs 8 0x9254429692544296925442969254429692544296925442969254)) = box36647_3_gram178_run8 := by decide +kernel

private def box36647_3_gram178_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram178_run8.bind (run row36647Orientation.signs 5 0x92544296925442969254))).map Grid.toRows)
private def box36647_3_gram178_run16 : Option (Grid 11) := box36647_3_gram178_run16Rows.map Grid.ofRows
private theorem box36647_3_gram178_run16_eq : (box36647_3_gram178_run8.bind (run row36647Orientation.signs 5 0x92544296925442969254)) = box36647_3_gram178_run16 := by decide +kernel

private theorem box36647_3_gram178_run : box36647_3_gram172_right.bind (run row36647Orientation.signs 21 0x925442969254429692544296925442969254429692544296925442969254429692a16194915495644251) = box36647_3_gram178_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x925442969254429692544296925442969254429692544296925442969254429692a16194915495644251 box36647_3_gram178_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x9254429692544296925442969254429692544296925442969254 box36647_3_gram178_run8_eq (box36647_3_gram178_run16_eq))

private def box36647_3_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram178_run16 0 0 5 6 (157345831954457) false).map Grid.toRows)
private def box36647_3_gram178_left : Option (Grid 11) := box36647_3_gram178_leftRows.map Grid.ofRows
private theorem box36647_3_gram178_left_eq : splitChild? row36647Orientation.signs box36647_3_gram178_run16 0 0 5 6 (157345831954457) false = box36647_3_gram178_left := by decide +kernel

private def box36647_3_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram178_run16 0 0 5 6 (157345831954457) true).map Grid.toRows)
private def box36647_3_gram178_right : Option (Grid 11) := box36647_3_gram178_rightRows.map Grid.ofRows
private theorem box36647_3_gram178_right_eq : splitChild? row36647Orientation.signs box36647_3_gram178_run16 0 0 5 6 (157345831954457) true = box36647_3_gram178_right := by decide +kernel

private def box36647_3_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram178_left.bind (run row36647Orientation.signs 8 0xa210a083a3428041321081a943a8985491549562a9614051a321a0215021312032109254425131202154a4526152a052425185a621a6a465a2654265))).map Grid.toRows)
private def box36647_3_gram179_run0 : Option (Grid 11) := box36647_3_gram179_run0Rows.map Grid.ofRows
private theorem box36647_3_gram179_run0_eq : (box36647_3_gram178_left.bind (run row36647Orientation.signs 8 0xa210a083a3428041321081a943a8985491549562a9614051a321a0215021312032109254425131202154a4526152a052425185a621a6a465a2654265)) = box36647_3_gram179_run0 := by decide +kernel

private def box36647_3_gram179_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram179_run0.bind (run row36647Orientation.signs 8 0xa210a083a3428041321081a943a8985491549562a9614051a321a0215021312032109254425131202154a452))).map Grid.toRows)
private def box36647_3_gram179_run8 : Option (Grid 11) := box36647_3_gram179_run8Rows.map Grid.ofRows
private theorem box36647_3_gram179_run8_eq : (box36647_3_gram179_run0.bind (run row36647Orientation.signs 8 0xa210a083a3428041321081a943a8985491549562a9614051a321a0215021312032109254425131202154a452)) = box36647_3_gram179_run8 := by decide +kernel

private def box36647_3_gram179_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram179_run8.bind (run row36647Orientation.signs 8 0xa210a083a3428041321081a943a8985491549562a9614051a321a021))).map Grid.toRows)
private def box36647_3_gram179_run16 : Option (Grid 11) := box36647_3_gram179_run16Rows.map Grid.ofRows
private theorem box36647_3_gram179_run16_eq : (box36647_3_gram179_run8.bind (run row36647Orientation.signs 8 0xa210a083a3428041321081a943a8985491549562a9614051a321a021)) = box36647_3_gram179_run16 := by decide +kernel

private def box36647_3_gram179_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram179_run16.bind (run row36647Orientation.signs 6 0xa210a083a3428041321081a9))).map Grid.toRows)
private def box36647_3_gram179_run24 : Option (Grid 11) := box36647_3_gram179_run24Rows.map Grid.ofRows
private theorem box36647_3_gram179_run24_eq : (box36647_3_gram179_run16.bind (run row36647Orientation.signs 6 0xa210a083a3428041321081a9)) = box36647_3_gram179_run24 := by decide +kernel

private theorem box36647_3_gram179_run : box36647_3_gram178_left.bind (run row36647Orientation.signs 30 0xa210a083a3428041321081a943a8985491549562a9614051a321a0215021312032109254425131202154a4526152a052425185a621a6a465a2654265) = box36647_3_gram179_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0xa210a083a3428041321081a943a8985491549562a9614051a321a0215021312032109254425131202154a4526152a052425185a621a6a465a2654265 box36647_3_gram179_run0_eq (run_from_eq row36647Orientation.signs 8 14 0xa210a083a3428041321081a943a8985491549562a9614051a321a0215021312032109254425131202154a452 box36647_3_gram179_run8_eq (run_from_eq row36647Orientation.signs 8 6 0xa210a083a3428041321081a943a8985491549562a9614051a321a021 box36647_3_gram179_run16_eq (box36647_3_gram179_run24_eq)))

def box36647_3_gram179 : Tree 11 := .close 30 0xa210a083a3428041321081a943a8985491549562a9614051a321a0215021312032109254425131202154a4526152a052425185a621a6a465a2654265
private theorem box36647_3_gram179_checked : box36647_3_gram179.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram178_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram179_run (by decide +kernel)

private def box36647_3_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram178_right.bind (run row36647Orientation.signs 8 0x504240818120821082a942965084985492548054956295424081a96140518041502185a942969854925491548154215495626152a9614251405185a981a942966194985492549154215495626152954292a1a961425121a985a64296927686a576a5619492549154a7526152a961425185a64296927621a5a265619495649254915495627652))).map Grid.toRows)
private def box36647_3_gram180_run0 : Option (Grid 11) := box36647_3_gram180_run0Rows.map Grid.ofRows
private theorem box36647_3_gram180_run0_eq : (box36647_3_gram178_right.bind (run row36647Orientation.signs 8 0x504240818120821082a942965084985492548054956295424081a96140518041502185a942969854925491548154215495626152a9614251405185a981a942966194985492549154215495626152954292a1a961425121a985a64296927686a576a5619492549154a7526152a961425185a64296927621a5a265619495649254915495627652)) = box36647_3_gram180_run0 := by decide +kernel

private def box36647_3_gram180_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram180_run0.bind (run row36647Orientation.signs 8 0x504240818120821082a942965084985492548054956295424081a96140518041502185a942969854925491548154215495626152a9614251405185a981a942966194985492549154215495626152954292a1a961425121a985a64296927686a576a5619492549154a7526152a961425185a642969276))).map Grid.toRows)
private def box36647_3_gram180_run8 : Option (Grid 11) := box36647_3_gram180_run8Rows.map Grid.ofRows
private theorem box36647_3_gram180_run8_eq : (box36647_3_gram180_run0.bind (run row36647Orientation.signs 8 0x504240818120821082a942965084985492548054956295424081a96140518041502185a942969854925491548154215495626152a9614251405185a981a942966194985492549154215495626152954292a1a961425121a985a64296927686a576a5619492549154a7526152a961425185a642969276)) = box36647_3_gram180_run8 := by decide +kernel

private def box36647_3_gram180_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram180_run8.bind (run row36647Orientation.signs 8 0x504240818120821082a942965084985492548054956295424081a96140518041502185a942969854925491548154215495626152a9614251405185a981a942966194985492549154215495626152954292a1a961425121a985a64296927686a576a561949254))).map Grid.toRows)
private def box36647_3_gram180_run16 : Option (Grid 11) := box36647_3_gram180_run16Rows.map Grid.ofRows
private theorem box36647_3_gram180_run16_eq : (box36647_3_gram180_run8.bind (run row36647Orientation.signs 8 0x504240818120821082a942965084985492548054956295424081a96140518041502185a942969854925491548154215495626152a9614251405185a981a942966194985492549154215495626152954292a1a961425121a985a64296927686a576a561949254)) = box36647_3_gram180_run16 := by decide +kernel

private def box36647_3_gram180_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram180_run16.bind (run row36647Orientation.signs 8 0x504240818120821082a942965084985492548054956295424081a96140518041502185a942969854925491548154215495626152a9614251405185a981a942966194985492549154215495626152954292a1a9614251))).map Grid.toRows)
private def box36647_3_gram180_run24 : Option (Grid 11) := box36647_3_gram180_run24Rows.map Grid.ofRows
private theorem box36647_3_gram180_run24_eq : (box36647_3_gram180_run16.bind (run row36647Orientation.signs 8 0x504240818120821082a942965084985492548054956295424081a96140518041502185a942969854925491548154215495626152a9614251405185a981a942966194985492549154215495626152954292a1a9614251)) = box36647_3_gram180_run24 := by decide +kernel

private def box36647_3_gram180_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram180_run24.bind (run row36647Orientation.signs 8 0x504240818120821082a942965084985492548054956295424081a96140518041502185a942969854925491548154215495626152a9614251405185a981a94296619498549254))).map Grid.toRows)
private def box36647_3_gram180_run32 : Option (Grid 11) := box36647_3_gram180_run32Rows.map Grid.ofRows
private theorem box36647_3_gram180_run32_eq : (box36647_3_gram180_run24.bind (run row36647Orientation.signs 8 0x504240818120821082a942965084985492548054956295424081a96140518041502185a942969854925491548154215495626152a9614251405185a981a94296619498549254)) = box36647_3_gram180_run32 := by decide +kernel

private def box36647_3_gram180_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram180_run32.bind (run row36647Orientation.signs 8 0x504240818120821082a942965084985492548054956295424081a96140518041502185a942969854925491548154215495626152a961))).map Grid.toRows)
private def box36647_3_gram180_run40 : Option (Grid 11) := box36647_3_gram180_run40Rows.map Grid.ofRows
private theorem box36647_3_gram180_run40_eq : (box36647_3_gram180_run32.bind (run row36647Orientation.signs 8 0x504240818120821082a942965084985492548054956295424081a96140518041502185a942969854925491548154215495626152a961)) = box36647_3_gram180_run40 := by decide +kernel

private def box36647_3_gram180_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram180_run40.bind (run row36647Orientation.signs 8 0x504240818120821082a942965084985492548054956295424081a96140518041502185a94296))).map Grid.toRows)
private def box36647_3_gram180_run48 : Option (Grid 11) := box36647_3_gram180_run48Rows.map Grid.ofRows
private theorem box36647_3_gram180_run48_eq : (box36647_3_gram180_run40.bind (run row36647Orientation.signs 8 0x504240818120821082a942965084985492548054956295424081a96140518041502185a94296)) = box36647_3_gram180_run48 := by decide +kernel

private def box36647_3_gram180_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram180_run48.bind (run row36647Orientation.signs 8 0x504240818120821082a9429650849854925480549562))).map Grid.toRows)
private def box36647_3_gram180_run56 : Option (Grid 11) := box36647_3_gram180_run56Rows.map Grid.ofRows
private theorem box36647_3_gram180_run56_eq : (box36647_3_gram180_run48.bind (run row36647Orientation.signs 8 0x504240818120821082a9429650849854925480549562)) = box36647_3_gram180_run56 := by decide +kernel

private def box36647_3_gram180_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram180_run56.bind (run row36647Orientation.signs 3 0x504240818120))).map Grid.toRows)
private def box36647_3_gram180_run64 : Option (Grid 11) := box36647_3_gram180_run64Rows.map Grid.ofRows
private theorem box36647_3_gram180_run64_eq : (box36647_3_gram180_run56.bind (run row36647Orientation.signs 3 0x504240818120)) = box36647_3_gram180_run64 := by decide +kernel

private theorem box36647_3_gram180_run : box36647_3_gram178_right.bind (run row36647Orientation.signs 67 0x504240818120821082a942965084985492548054956295424081a96140518041502185a942969854925491548154215495626152a9614251405185a981a942966194985492549154215495626152954292a1a961425121a985a64296927686a576a5619492549154a7526152a961425185a64296927621a5a265619495649254915495627652) = box36647_3_gram180_run64 :=
  run_from_eq row36647Orientation.signs 8 59 0x504240818120821082a942965084985492548054956295424081a96140518041502185a942969854925491548154215495626152a9614251405185a981a942966194985492549154215495626152954292a1a961425121a985a64296927686a576a5619492549154a7526152a961425185a64296927621a5a265619495649254915495627652 box36647_3_gram180_run0_eq (run_from_eq row36647Orientation.signs 8 51 0x504240818120821082a942965084985492548054956295424081a96140518041502185a942969854925491548154215495626152a9614251405185a981a942966194985492549154215495626152954292a1a961425121a985a64296927686a576a5619492549154a7526152a961425185a642969276 box36647_3_gram180_run8_eq (run_from_eq row36647Orientation.signs 8 43 0x504240818120821082a942965084985492548054956295424081a96140518041502185a942969854925491548154215495626152a9614251405185a981a942966194985492549154215495626152954292a1a961425121a985a64296927686a576a561949254 box36647_3_gram180_run16_eq (run_from_eq row36647Orientation.signs 8 35 0x504240818120821082a942965084985492548054956295424081a96140518041502185a942969854925491548154215495626152a9614251405185a981a942966194985492549154215495626152954292a1a9614251 box36647_3_gram180_run24_eq (run_from_eq row36647Orientation.signs 8 27 0x504240818120821082a942965084985492548054956295424081a96140518041502185a942969854925491548154215495626152a9614251405185a981a94296619498549254 box36647_3_gram180_run32_eq (run_from_eq row36647Orientation.signs 8 19 0x504240818120821082a942965084985492548054956295424081a96140518041502185a942969854925491548154215495626152a961 box36647_3_gram180_run40_eq (run_from_eq row36647Orientation.signs 8 11 0x504240818120821082a942965084985492548054956295424081a96140518041502185a94296 box36647_3_gram180_run48_eq (run_from_eq row36647Orientation.signs 8 3 0x504240818120821082a9429650849854925480549562 box36647_3_gram180_run56_eq (box36647_3_gram180_run64_eq))))))))

def box36647_3_gram180 : Tree 11 := .close 67 0x504240818120821082a942965084985492548054956295424081a96140518041502185a942969854925491548154215495626152a9614251405185a981a942966194985492549154215495626152954292a1a961425121a985a64296927686a576a5619492549154a7526152a961425185a64296927621a5a265619495649254915495627652
private theorem box36647_3_gram180_checked : box36647_3_gram180.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram178_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram180_run (by decide +kernel)

def box36647_3_gram178 : Tree 11 := .split 21 0x925442969254429692544296925442969254429692544296925442969254429692a16194915495644251 5 6 (157345831954457) box36647_3_gram179 box36647_3_gram180
private theorem box36647_3_gram178_checked : box36647_3_gram178.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram172_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram178_run box36647_3_gram178_left_eq box36647_3_gram178_right_eq box36647_3_gram179_checked box36647_3_gram180_checked

def box36647_3_gram172 : Tree 11 := .split 5 0xa96482a6a49686949864 4 5 (28707957821539) box36647_3_gram173 box36647_3_gram178
private theorem box36647_3_gram172_checked : box36647_3_gram172.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram171_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram172_run box36647_3_gram172_left_eq box36647_3_gram172_right_eq box36647_3_gram173_checked box36647_3_gram178_checked

private def box36647_3_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram171_right.bind (run row36647Orientation.signs 2 0xa9649564))).map Grid.toRows)
private def box36647_3_gram181_run0 : Option (Grid 11) := box36647_3_gram181_run0Rows.map Grid.ofRows
private theorem box36647_3_gram181_run0_eq : (box36647_3_gram171_right.bind (run row36647Orientation.signs 2 0xa9649564)) = box36647_3_gram181_run0 := by decide +kernel

private theorem box36647_3_gram181_run : box36647_3_gram171_right.bind (run row36647Orientation.signs 2 0xa9649564) = box36647_3_gram181_run0 :=
  box36647_3_gram181_run0_eq

private def box36647_3_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram181_run0 0 0 4 5 (28707957821539) false).map Grid.toRows)
private def box36647_3_gram181_left : Option (Grid 11) := box36647_3_gram181_leftRows.map Grid.ofRows
private theorem box36647_3_gram181_left_eq : splitChild? row36647Orientation.signs box36647_3_gram181_run0 0 0 4 5 (28707957821539) false = box36647_3_gram181_left := by decide +kernel

private def box36647_3_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram181_run0 0 0 4 5 (28707957821539) true).map Grid.toRows)
private def box36647_3_gram181_right : Option (Grid 11) := box36647_3_gram181_rightRows.map Grid.ofRows
private theorem box36647_3_gram181_right_eq : splitChild? row36647Orientation.signs box36647_3_gram181_run0 0 0 4 5 (28707957821539) true = box36647_3_gram181_right := by decide +kernel

private def box36647_3_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram181_left.bind (run row36647Orientation.signs 8 0x526464526542425142a621a6a46561949154a451))).map Grid.toRows)
private def box36647_3_gram182_run0 : Option (Grid 11) := box36647_3_gram182_run0Rows.map Grid.ofRows
private theorem box36647_3_gram182_run0_eq : (box36647_3_gram181_left.bind (run row36647Orientation.signs 8 0x526464526542425142a621a6a46561949154a451)) = box36647_3_gram182_run0 := by decide +kernel

private def box36647_3_gram182_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram182_run0.bind (run row36647Orientation.signs 2 0x52646452))).map Grid.toRows)
private def box36647_3_gram182_run8 : Option (Grid 11) := box36647_3_gram182_run8Rows.map Grid.ofRows
private theorem box36647_3_gram182_run8_eq : (box36647_3_gram182_run0.bind (run row36647Orientation.signs 2 0x52646452)) = box36647_3_gram182_run8 := by decide +kernel

private theorem box36647_3_gram182_run : box36647_3_gram181_left.bind (run row36647Orientation.signs 10 0x526464526542425142a621a6a46561949154a451) = box36647_3_gram182_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x526464526542425142a621a6a46561949154a451 box36647_3_gram182_run0_eq (box36647_3_gram182_run8_eq)

def box36647_3_gram182 : Tree 11 := .close 10 0x526464526542425142a621a6a46561949154a451
private theorem box36647_3_gram182_checked : box36647_3_gram182.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram181_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram182_run (by decide +kernel)

private def box36647_3_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram181_right.bind (run row36647Orientation.signs 8 0x5264645265424251429692a1a96121a661949154615221a6619495649154))).map Grid.toRows)
private def box36647_3_gram183_run0 : Option (Grid 11) := box36647_3_gram183_run0Rows.map Grid.ofRows
private theorem box36647_3_gram183_run0_eq : (box36647_3_gram181_right.bind (run row36647Orientation.signs 8 0x5264645265424251429692a1a96121a661949154615221a6619495649154)) = box36647_3_gram183_run0 := by decide +kernel

private def box36647_3_gram183_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram183_run0.bind (run row36647Orientation.signs 7 0x5264645265424251429692a1a961))).map Grid.toRows)
private def box36647_3_gram183_run8 : Option (Grid 11) := box36647_3_gram183_run8Rows.map Grid.ofRows
private theorem box36647_3_gram183_run8_eq : (box36647_3_gram183_run0.bind (run row36647Orientation.signs 7 0x5264645265424251429692a1a961)) = box36647_3_gram183_run8 := by decide +kernel

private theorem box36647_3_gram183_run : box36647_3_gram181_right.bind (run row36647Orientation.signs 15 0x5264645265424251429692a1a96121a661949154615221a6619495649154) = box36647_3_gram183_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x5264645265424251429692a1a96121a661949154615221a6619495649154 box36647_3_gram183_run0_eq (box36647_3_gram183_run8_eq)

def box36647_3_gram183 : Tree 11 := .close 15 0x5264645265424251429692a1a96121a661949154615221a6619495649154
private theorem box36647_3_gram183_checked : box36647_3_gram183.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram181_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram183_run (by decide +kernel)

def box36647_3_gram181 : Tree 11 := .split 2 0xa9649564 4 5 (28707957821539) box36647_3_gram182 box36647_3_gram183
private theorem box36647_3_gram181_checked : box36647_3_gram181.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram171_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram181_run box36647_3_gram181_left_eq box36647_3_gram181_right_eq box36647_3_gram182_checked box36647_3_gram183_checked

def box36647_3_gram171 : Tree 11 := .split 0 0x0 4 6 (-170209619367750) box36647_3_gram172 box36647_3_gram181
private theorem box36647_3_gram171_checked : box36647_3_gram171.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram153_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram171_run box36647_3_gram171_left_eq box36647_3_gram171_right_eq box36647_3_gram172_checked box36647_3_gram181_checked

def box36647_3_gram153 : Tree 11 := .split 3 0x615221a5a265 4 5 (15844170408247) box36647_3_gram154 box36647_3_gram171
theorem box36647_3_gram153_checked : box36647_3_gram153.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram152_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram153_run box36647_3_gram153_left_eq box36647_3_gram153_right_eq box36647_3_gram154_checked box36647_3_gram171_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
