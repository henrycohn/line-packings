module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box09.Bounds

/-! # Gram checks for row 27785 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram0_left.bind (run row27785Orientation.signs 3 0x4287b1846481))).map Grid.toRows)
private def box27785_9_gram1_run0 : Option (Grid 12) := box27785_9_gram1_run0Rows.map Grid.ofRows
private theorem box27785_9_gram1_run0_eq : (box27785_9_gram0_left.bind (run row27785Orientation.signs 3 0x4287b1846481)) = box27785_9_gram1_run0 := by decide +kernel

private theorem box27785_9_gram1_run : box27785_9_gram0_left.bind (run row27785Orientation.signs 3 0x4287b1846481) = box27785_9_gram1_run0 :=
  box27785_9_gram1_run0_eq

private def box27785_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram1_run0 0 0 3 4 (93523981183415) false).map Grid.toRows)
private def box27785_9_gram1_left : Option (Grid 12) := box27785_9_gram1_leftRows.map Grid.ofRows
private theorem box27785_9_gram1_left_eq : splitChild? row27785Orientation.signs box27785_9_gram1_run0 0 0 3 4 (93523981183415) false = box27785_9_gram1_left := by decide +kernel

private def box27785_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram1_run0 0 0 3 4 (93523981183415) true).map Grid.toRows)
private def box27785_9_gram1_right : Option (Grid 12) := box27785_9_gram1_rightRows.map Grid.ofRows
private theorem box27785_9_gram1_right_eq : splitChild? row27785Orientation.signs box27785_9_gram1_run0 0 0 3 4 (93523981183415) true = box27785_9_gram1_right := by decide +kernel

private def box27785_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram1_left.bind (run row27785Orientation.signs 15 0xb4814390a095b193b38440519043504395415341439054a3914354314031))).map Grid.toRows)
private def box27785_9_gram2_run0 : Option (Grid 12) := box27785_9_gram2_run0Rows.map Grid.ofRows
private theorem box27785_9_gram2_run0_eq : (box27785_9_gram1_left.bind (run row27785Orientation.signs 15 0xb4814390a095b193b38440519043504395415341439054a3914354314031)) = box27785_9_gram2_run0 := by decide +kernel

private theorem box27785_9_gram2_run : box27785_9_gram1_left.bind (run row27785Orientation.signs 15 0xb4814390a095b193b38440519043504395415341439054a3914354314031) = box27785_9_gram2_run0 :=
  box27785_9_gram2_run0_eq

private def box27785_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram2_run0 0 0 4 8 (-136448327562004) false).map Grid.toRows)
private def box27785_9_gram2_left : Option (Grid 12) := box27785_9_gram2_leftRows.map Grid.ofRows
private theorem box27785_9_gram2_left_eq : splitChild? row27785Orientation.signs box27785_9_gram2_run0 0 0 4 8 (-136448327562004) false = box27785_9_gram2_left := by decide +kernel

private def box27785_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram2_run0 0 0 4 8 (-136448327562004) true).map Grid.toRows)
private def box27785_9_gram2_right : Option (Grid 12) := box27785_9_gram2_rightRows.map Grid.ofRows
private theorem box27785_9_gram2_right_eq : splitChild? row27785Orientation.signs box27785_9_gram2_run0 0 0 4 8 (-136448327562004) true = box27785_9_gram2_right := by decide +kernel

private def box27785_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram2_left.bind (run row27785Orientation.signs 3 0x93b1b384b184))).map Grid.toRows)
private def box27785_9_gram3_run0 : Option (Grid 12) := box27785_9_gram3_run0Rows.map Grid.ofRows
private theorem box27785_9_gram3_run0_eq : (box27785_9_gram2_left.bind (run row27785Orientation.signs 3 0x93b1b384b184)) = box27785_9_gram3_run0 := by decide +kernel

private theorem box27785_9_gram3_run : box27785_9_gram2_left.bind (run row27785Orientation.signs 3 0x93b1b384b184) = box27785_9_gram3_run0 :=
  box27785_9_gram3_run0_eq

def box27785_9_gram3 : Tree 12 := .close 3 0x93b1b384b184
private theorem box27785_9_gram3_checked : box27785_9_gram3.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box27785_9_gram3_run (by decide +kernel)

private def box27785_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram2_right.bind (run row27785Orientation.signs 2 0xba74a784))).map Grid.toRows)
private def box27785_9_gram4_run0 : Option (Grid 12) := box27785_9_gram4_run0Rows.map Grid.ofRows
private theorem box27785_9_gram4_run0_eq : (box27785_9_gram2_right.bind (run row27785Orientation.signs 2 0xba74a784)) = box27785_9_gram4_run0 := by decide +kernel

private theorem box27785_9_gram4_run : box27785_9_gram2_right.bind (run row27785Orientation.signs 2 0xba74a784) = box27785_9_gram4_run0 :=
  box27785_9_gram4_run0_eq

private def box27785_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram4_run0 0 0 3 4 (71695647084313) false).map Grid.toRows)
private def box27785_9_gram4_left : Option (Grid 12) := box27785_9_gram4_leftRows.map Grid.ofRows
private theorem box27785_9_gram4_left_eq : splitChild? row27785Orientation.signs box27785_9_gram4_run0 0 0 3 4 (71695647084313) false = box27785_9_gram4_left := by decide +kernel

private def box27785_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram4_run0 0 0 3 4 (71695647084313) true).map Grid.toRows)
private def box27785_9_gram4_right : Option (Grid 12) := box27785_9_gram4_rightRows.map Grid.ofRows
private theorem box27785_9_gram4_right_eq : splitChild? row27785Orientation.signs box27785_9_gram4_run0 0 0 3 4 (71695647084313) true = box27785_9_gram4_right := by decide +kernel

private def box27785_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram4_left.bind (run row27785Orientation.signs 32 0x7521215052b675a471a4a15454a3b5935273b24350434351954153413240a3b8ba85b485738575b485a475a473a454a3b593409395439143b541954153415431))).map Grid.toRows)
private def box27785_9_gram5_run0 : Option (Grid 12) := box27785_9_gram5_run0Rows.map Grid.ofRows
private theorem box27785_9_gram5_run0_eq : (box27785_9_gram4_left.bind (run row27785Orientation.signs 32 0x7521215052b675a471a4a15454a3b5935273b24350434351954153413240a3b8ba85b485738575b485a475a473a454a3b593409395439143b541954153415431)) = box27785_9_gram5_run0 := by decide +kernel

private theorem box27785_9_gram5_run : box27785_9_gram4_left.bind (run row27785Orientation.signs 32 0x7521215052b675a471a4a15454a3b5935273b24350434351954153413240a3b8ba85b485738575b485a475a473a454a3b593409395439143b541954153415431) = box27785_9_gram5_run0 :=
  box27785_9_gram5_run0_eq

def box27785_9_gram5 : Tree 12 := .close 32 0x7521215052b675a471a4a15454a3b5935273b24350434351954153413240a3b8ba85b485738575b485a475a473a454a3b593409395439143b541954153415431
private theorem box27785_9_gram5_checked : box27785_9_gram5.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box27785_9_gram5_run (by decide +kernel)

private def box27785_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram4_right.bind (run row27785Orientation.signs 32 0x42b0a3b852b6b276ba74a04376b2b541b490ba40b240a3b8b7a8ba74b043a04342b0b490ba40b240a3b8b7a8b276ba74b04376b242b0b490ba40b240b04342b0b490b193b043b490b384b084b0839143a043904380434031))).map Grid.toRows)
private def box27785_9_gram6_run0 : Option (Grid 12) := box27785_9_gram6_run0Rows.map Grid.ofRows
private theorem box27785_9_gram6_run0_eq : (box27785_9_gram4_right.bind (run row27785Orientation.signs 32 0x42b0a3b852b6b276ba74a04376b2b541b490ba40b240a3b8b7a8ba74b043a04342b0b490ba40b240a3b8b7a8b276ba74b04376b242b0b490ba40b240b04342b0b490b193b043b490b384b084b0839143a043904380434031)) = box27785_9_gram6_run0 := by decide +kernel

private def box27785_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram6_run0.bind (run row27785Orientation.signs 12 0x42b0a3b852b6b276ba74a04376b2b541b490ba40b240a3b8))).map Grid.toRows)
private def box27785_9_gram6_run32 : Option (Grid 12) := box27785_9_gram6_run32Rows.map Grid.ofRows
private theorem box27785_9_gram6_run32_eq : (box27785_9_gram6_run0.bind (run row27785Orientation.signs 12 0x42b0a3b852b6b276ba74a04376b2b541b490ba40b240a3b8)) = box27785_9_gram6_run32 := by decide +kernel

private theorem box27785_9_gram6_run : box27785_9_gram4_right.bind (run row27785Orientation.signs 44 0x42b0a3b852b6b276ba74a04376b2b541b490ba40b240a3b8b7a8ba74b043a04342b0b490ba40b240a3b8b7a8b276ba74b04376b242b0b490ba40b240b04342b0b490b193b043b490b384b084b0839143a043904380434031) = box27785_9_gram6_run32 :=
  run_from_eq row27785Orientation.signs 32 12 0x42b0a3b852b6b276ba74a04376b2b541b490ba40b240a3b8b7a8ba74b043a04342b0b490ba40b240a3b8b7a8b276ba74b04376b242b0b490ba40b240b04342b0b490b193b043b490b384b084b0839143a043904380434031 box27785_9_gram6_run0_eq (box27785_9_gram6_run32_eq)

private def box27785_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram6_run32 0 0 4 8 (-122314218741921) false).map Grid.toRows)
private def box27785_9_gram6_left : Option (Grid 12) := box27785_9_gram6_leftRows.map Grid.ofRows
private theorem box27785_9_gram6_left_eq : splitChild? row27785Orientation.signs box27785_9_gram6_run32 0 0 4 8 (-122314218741921) false = box27785_9_gram6_left := by decide +kernel

private def box27785_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram6_run32 0 0 4 8 (-122314218741921) true).map Grid.toRows)
private def box27785_9_gram6_right : Option (Grid 12) := box27785_9_gram6_rightRows.map Grid.ofRows
private theorem box27785_9_gram6_right_eq : splitChild? row27785Orientation.signs box27785_9_gram6_run32 0 0 4 8 (-122314218741921) true = box27785_9_gram6_right := by decide +kernel

private def box27785_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram6_left.bind (run row27785Orientation.signs 14 0x52b65273b5437531b240324073a8428775a473a4a784b384b084b483))).map Grid.toRows)
private def box27785_9_gram7_run0 : Option (Grid 12) := box27785_9_gram7_run0Rows.map Grid.ofRows
private theorem box27785_9_gram7_run0_eq : (box27785_9_gram6_left.bind (run row27785Orientation.signs 14 0x52b65273b5437531b240324073a8428775a473a4a784b384b084b483)) = box27785_9_gram7_run0 := by decide +kernel

private theorem box27785_9_gram7_run : box27785_9_gram6_left.bind (run row27785Orientation.signs 14 0x52b65273b5437531b240324073a8428775a473a4a784b384b084b483) = box27785_9_gram7_run0 :=
  box27785_9_gram7_run0_eq

def box27785_9_gram7 : Tree 12 := .close 14 0x52b65273b5437531b240324073a8428775a473a4a784b384b084b483
private theorem box27785_9_gram7_checked : box27785_9_gram7.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box27785_9_gram7_run (by decide +kernel)

private def box27785_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram6_right.bind (run row27785Orientation.signs 32 0xb16061b7b076617560b475a471a470a4b06454a3a143a04360727562706276b17620a3b8b7a852b66485617560b485a475a471a470a4ba7454a3b5935273a1436072753286b176b1867164517351a05195415341ba40a3b8b7a8617575a471a470a454a35273a143a0437532a051ba403240a3b861b773b4ba745273a1437351a05153413270b7a873a875a473a470a4a784a18454a3a193a043ba40))).map Grid.toRows)
private def box27785_9_gram8_run0 : Option (Grid 12) := box27785_9_gram8_run0Rows.map Grid.ofRows
private theorem box27785_9_gram8_run0_eq : (box27785_9_gram6_right.bind (run row27785Orientation.signs 32 0xb16061b7b076617560b475a471a470a4b06454a3a143a04360727562706276b17620a3b8b7a852b66485617560b485a475a471a470a4ba7454a3b5935273a1436072753286b176b1867164517351a05195415341ba40a3b8b7a8617575a471a470a454a35273a143a0437532a051ba403240a3b861b773b4ba745273a1437351a05153413270b7a873a875a473a470a4a784a18454a3a193a043ba40)) = box27785_9_gram8_run0 := by decide +kernel

private def box27785_9_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram8_run0.bind (run row27785Orientation.signs 32 0xb16061b7b076617560b475a471a470a4b06454a3a143a04360727562706276b17620a3b8b7a852b66485617560b485a475a471a470a4ba7454a3b5935273a1436072753286b176b1867164517351a05195415341ba40a3b8b7a86175))).map Grid.toRows)
private def box27785_9_gram8_run32 : Option (Grid 12) := box27785_9_gram8_run32Rows.map Grid.ofRows
private theorem box27785_9_gram8_run32_eq : (box27785_9_gram8_run0.bind (run row27785Orientation.signs 32 0xb16061b7b076617560b475a471a470a4b06454a3a143a04360727562706276b17620a3b8b7a852b66485617560b485a475a471a470a4ba7454a3b5935273a1436072753286b176b1867164517351a05195415341ba40a3b8b7a86175)) = box27785_9_gram8_run32 := by decide +kernel

private def box27785_9_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram8_run32.bind (run row27785Orientation.signs 14 0xb16061b7b076617560b475a471a470a4b06454a3a143a04360727562))).map Grid.toRows)
private def box27785_9_gram8_run64 : Option (Grid 12) := box27785_9_gram8_run64Rows.map Grid.ofRows
private theorem box27785_9_gram8_run64_eq : (box27785_9_gram8_run32.bind (run row27785Orientation.signs 14 0xb16061b7b076617560b475a471a470a4b06454a3a143a04360727562)) = box27785_9_gram8_run64 := by decide +kernel

private theorem box27785_9_gram8_run : box27785_9_gram6_right.bind (run row27785Orientation.signs 78 0xb16061b7b076617560b475a471a470a4b06454a3a143a04360727562706276b17620a3b8b7a852b66485617560b485a475a471a470a4ba7454a3b5935273a1436072753286b176b1867164517351a05195415341ba40a3b8b7a8617575a471a470a454a35273a143a0437532a051ba403240a3b861b773b4ba745273a1437351a05153413270b7a873a875a473a470a4a784a18454a3a193a043ba40) = box27785_9_gram8_run64 :=
  run_from_eq row27785Orientation.signs 32 46 0xb16061b7b076617560b475a471a470a4b06454a3a143a04360727562706276b17620a3b8b7a852b66485617560b485a475a471a470a4ba7454a3b5935273a1436072753286b176b1867164517351a05195415341ba40a3b8b7a8617575a471a470a454a35273a143a0437532a051ba403240a3b861b773b4ba745273a1437351a05153413270b7a873a875a473a470a4a784a18454a3a193a043ba40 box27785_9_gram8_run0_eq (run_from_eq row27785Orientation.signs 32 14 0xb16061b7b076617560b475a471a470a4b06454a3a143a04360727562706276b17620a3b8b7a852b66485617560b485a475a471a470a4ba7454a3b5935273a1436072753286b176b1867164517351a05195415341ba40a3b8b7a86175 box27785_9_gram8_run32_eq (box27785_9_gram8_run64_eq))

def box27785_9_gram8 : Tree 12 := .close 78 0xb16061b7b076617560b475a471a470a4b06454a3a143a04360727562706276b17620a3b8b7a852b66485617560b485a475a471a470a4ba7454a3b5935273a1436072753286b176b1867164517351a05195415341ba40a3b8b7a8617575a471a470a454a35273a143a0437532a051ba403240a3b861b773b4ba745273a1437351a05153413270b7a873a875a473a470a4a784a18454a3a193a043ba40
private theorem box27785_9_gram8_checked : box27785_9_gram8.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box27785_9_gram8_run (by decide +kernel)

def box27785_9_gram6 : Tree 12 := .split 44 0x42b0a3b852b6b276ba74a04376b2b541b490ba40b240a3b8b7a8ba74b043a04342b0b490ba40b240a3b8b7a8b276ba74b04376b242b0b490ba40b240b04342b0b490b193b043b490b384b084b0839143a043904380434031 4 8 (-122314218741921) box27785_9_gram7 box27785_9_gram8
private theorem box27785_9_gram6_checked : box27785_9_gram6.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box27785_9_gram6_run box27785_9_gram6_left_eq box27785_9_gram6_right_eq box27785_9_gram7_checked box27785_9_gram8_checked

def box27785_9_gram4 : Tree 12 := .split 2 0xba74a784 3 4 (71695647084313) box27785_9_gram5 box27785_9_gram6
private theorem box27785_9_gram4_checked : box27785_9_gram4.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box27785_9_gram4_run box27785_9_gram4_left_eq box27785_9_gram4_right_eq box27785_9_gram5_checked box27785_9_gram6_checked

def box27785_9_gram2 : Tree 12 := .split 15 0xb4814390a095b193b38440519043504395415341439054a3914354314031 4 8 (-136448327562004) box27785_9_gram3 box27785_9_gram4
private theorem box27785_9_gram2_checked : box27785_9_gram2.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box27785_9_gram2_run box27785_9_gram2_left_eq box27785_9_gram2_right_eq box27785_9_gram3_checked box27785_9_gram4_checked

private def box27785_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram1_right.bind (run row27785Orientation.signs 1 0xb384))).map Grid.toRows)
private def box27785_9_gram9_run0 : Option (Grid 12) := box27785_9_gram9_run0Rows.map Grid.ofRows
private theorem box27785_9_gram9_run0_eq : (box27785_9_gram1_right.bind (run row27785Orientation.signs 1 0xb384)) = box27785_9_gram9_run0 := by decide +kernel

private theorem box27785_9_gram9_run : box27785_9_gram1_right.bind (run row27785Orientation.signs 1 0xb384) = box27785_9_gram9_run0 :=
  box27785_9_gram9_run0_eq

def box27785_9_gram9 : Tree 12 := .close 1 0xb384
private theorem box27785_9_gram9_checked : box27785_9_gram9.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box27785_9_gram9_run (by decide +kernel)

def box27785_9_gram1 : Tree 12 := .split 3 0x4287b1846481 3 4 (93523981183415) box27785_9_gram2 box27785_9_gram9
theorem box27785_9_gram1_checked : box27785_9_gram1.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box27785_9_gram1_run box27785_9_gram1_left_eq box27785_9_gram1_right_eq box27785_9_gram2_checked box27785_9_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
