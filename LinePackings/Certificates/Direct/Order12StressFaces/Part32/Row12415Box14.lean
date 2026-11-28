module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12415Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12415Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12415 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12415_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12415Pattern row12415Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box12415_14_start : Option (Grid 12) := box12415_14_startRows.map Grid.ofRows
private theorem box12415_14_start_eq : (some (angleStart row12415Pattern row12415Cuts (208959985835573, 209329421742506))) = box12415_14_start := by decide +kernel

private def box12415_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_14_start.bind (run row12415Orientation.signs 4 0x327061a4a3726372))).map Grid.toRows)
private def box12415_14_gram0_run0 : Option (Grid 12) := box12415_14_gram0_run0Rows.map Grid.ofRows
private theorem box12415_14_gram0_run0_eq : (box12415_14_start.bind (run row12415Orientation.signs 4 0x327061a4a3726372)) = box12415_14_gram0_run0 := by decide +kernel

private theorem box12415_14_gram0_run : box12415_14_start.bind (run row12415Orientation.signs 4 0x327061a4a3726372) = box12415_14_gram0_run0 :=
  box12415_14_gram0_run0_eq

private def box12415_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_14_gram0_run0 0 0 3 5 (-112236058003914) false).map Grid.toRows)
private def box12415_14_gram0_left : Option (Grid 12) := box12415_14_gram0_leftRows.map Grid.ofRows
private theorem box12415_14_gram0_left_eq : splitChild? row12415Orientation.signs box12415_14_gram0_run0 0 0 3 5 (-112236058003914) false = box12415_14_gram0_left := by decide +kernel

private def box12415_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_14_gram0_run0 0 0 3 5 (-112236058003914) true).map Grid.toRows)
private def box12415_14_gram0_right : Option (Grid 12) := box12415_14_gram0_rightRows.map Grid.ofRows
private theorem box12415_14_gram0_right_eq : splitChild? row12415Orientation.signs box12415_14_gram0_run0 0 0 3 5 (-112236058003914) true = box12415_14_gram0_right := by decide +kernel

private def box12415_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_14_gram0_left.bind (run row12415Orientation.signs 13 0xa375a573a543a372a3212130321053a721a4a2544253a5432130))).map Grid.toRows)
private def box12415_14_gram1_run0 : Option (Grid 12) := box12415_14_gram1_run0Rows.map Grid.ofRows
private theorem box12415_14_gram1_run0_eq : (box12415_14_gram0_left.bind (run row12415Orientation.signs 13 0xa375a573a543a372a3212130321053a721a4a2544253a5432130)) = box12415_14_gram1_run0 := by decide +kernel

private theorem box12415_14_gram1_run : box12415_14_gram0_left.bind (run row12415Orientation.signs 13 0xa375a573a543a372a3212130321053a721a4a2544253a5432130) = box12415_14_gram1_run0 :=
  box12415_14_gram1_run0_eq

def box12415_14_gram1 : Tree 12 := .close 13 0xa375a573a543a372a3212130321053a721a4a2544253a5432130
private theorem box12415_14_gram1_checked : box12415_14_gram1.checkToFrom row12415Orientation.signs (fun _ => false) box12415_14_gram0_left = true :=
  Tree.checkToFrom_close_eq box12415_14_gram1_run (by decide +kernel)

private def box12415_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_14_gram0_right.bind (run row12415Orientation.signs 27 0xb4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba64b4a9))).map Grid.toRows)
private def box12415_14_gram2_run0 : Option (Grid 12) := box12415_14_gram2_run0Rows.map Grid.ofRows
private theorem box12415_14_gram2_run0_eq : (box12415_14_gram0_right.bind (run row12415Orientation.signs 27 0xb4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba64b4a9)) = box12415_14_gram2_run0 := by decide +kernel

private theorem box12415_14_gram2_run : box12415_14_gram0_right.bind (run row12415Orientation.signs 27 0xb4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba64b4a9) = box12415_14_gram2_run0 :=
  box12415_14_gram2_run0_eq

private def box12415_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_14_gram2_run0 0 0 1 5 (115860414218537) false).map Grid.toRows)
private def box12415_14_gram2_left : Option (Grid 12) := box12415_14_gram2_leftRows.map Grid.ofRows
private theorem box12415_14_gram2_left_eq : splitChild? row12415Orientation.signs box12415_14_gram2_run0 0 0 1 5 (115860414218537) false = box12415_14_gram2_left := by decide +kernel

private def box12415_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_14_gram2_run0 0 0 1 5 (115860414218537) true).map Grid.toRows)
private def box12415_14_gram2_right : Option (Grid 12) := box12415_14_gram2_rightRows.map Grid.ofRows
private theorem box12415_14_gram2_right_eq : splitChild? row12415Orientation.signs box12415_14_gram2_run0 0 0 1 5 (115860414218537) true = box12415_14_gram2_right := by decide +kernel

private def box12415_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_14_gram2_left.bind (run row12415Orientation.signs 8 0x96bab4a9ba94b4a9ba64b4a9ba94ba64))).map Grid.toRows)
private def box12415_14_gram3_run0 : Option (Grid 12) := box12415_14_gram3_run0Rows.map Grid.ofRows
private theorem box12415_14_gram3_run0_eq : (box12415_14_gram2_left.bind (run row12415Orientation.signs 8 0x96bab4a9ba94b4a9ba64b4a9ba94ba64)) = box12415_14_gram3_run0 := by decide +kernel

private theorem box12415_14_gram3_run : box12415_14_gram2_left.bind (run row12415Orientation.signs 8 0x96bab4a9ba94b4a9ba64b4a9ba94ba64) = box12415_14_gram3_run0 :=
  box12415_14_gram3_run0_eq

private def box12415_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_14_gram3_run0 0 0 3 5 (-70507210131312) false).map Grid.toRows)
private def box12415_14_gram3_left : Option (Grid 12) := box12415_14_gram3_leftRows.map Grid.ofRows
private theorem box12415_14_gram3_left_eq : splitChild? row12415Orientation.signs box12415_14_gram3_run0 0 0 3 5 (-70507210131312) false = box12415_14_gram3_left := by decide +kernel

private def box12415_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_14_gram3_run0 0 0 3 5 (-70507210131312) true).map Grid.toRows)
private def box12415_14_gram3_right : Option (Grid 12) := box12415_14_gram3_rightRows.map Grid.ofRows
private theorem box12415_14_gram3_right_eq : splitChild? row12415Orientation.signs box12415_14_gram3_run0 0 0 3 5 (-70507210131312) true = box12415_14_gram3_right := by decide +kernel

private def box12415_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_14_gram3_left.bind (run row12415Orientation.signs 3 0x65a94253a543))).map Grid.toRows)
private def box12415_14_gram4_run0 : Option (Grid 12) := box12415_14_gram4_run0Rows.map Grid.ofRows
private theorem box12415_14_gram4_run0_eq : (box12415_14_gram3_left.bind (run row12415Orientation.signs 3 0x65a94253a543)) = box12415_14_gram4_run0 := by decide +kernel

private theorem box12415_14_gram4_run : box12415_14_gram3_left.bind (run row12415Orientation.signs 3 0x65a94253a543) = box12415_14_gram4_run0 :=
  box12415_14_gram4_run0_eq

private def box12415_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_14_gram4_run0 0 0 1 5 (74288966524605) false).map Grid.toRows)
private def box12415_14_gram4_left : Option (Grid 12) := box12415_14_gram4_leftRows.map Grid.ofRows
private theorem box12415_14_gram4_left_eq : splitChild? row12415Orientation.signs box12415_14_gram4_run0 0 0 1 5 (74288966524605) false = box12415_14_gram4_left := by decide +kernel

private def box12415_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_14_gram4_run0 0 0 1 5 (74288966524605) true).map Grid.toRows)
private def box12415_14_gram4_right : Option (Grid 12) := box12415_14_gram4_rightRows.map Grid.ofRows
private theorem box12415_14_gram4_right_eq : splitChild? row12415Orientation.signs box12415_14_gram4_run0 0 0 1 5 (74288966524605) true = box12415_14_gram4_right := by decide +kernel

private def box12415_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_14_gram4_left.bind (run row12415Orientation.signs 17 0x403143104031431040314310a5414031431095a451a4a1544051a54151a4a154a571))).map Grid.toRows)
private def box12415_14_gram5_run0 : Option (Grid 12) := box12415_14_gram5_run0Rows.map Grid.ofRows
private theorem box12415_14_gram5_run0_eq : (box12415_14_gram4_left.bind (run row12415Orientation.signs 17 0x403143104031431040314310a5414031431095a451a4a1544051a54151a4a154a571)) = box12415_14_gram5_run0 := by decide +kernel

private theorem box12415_14_gram5_run : box12415_14_gram4_left.bind (run row12415Orientation.signs 17 0x403143104031431040314310a5414031431095a451a4a1544051a54151a4a154a571) = box12415_14_gram5_run0 :=
  box12415_14_gram5_run0_eq

private def box12415_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_14_gram5_run0 0 0 3 5 (-91371634067613) false).map Grid.toRows)
private def box12415_14_gram5_left : Option (Grid 12) := box12415_14_gram5_leftRows.map Grid.ofRows
private theorem box12415_14_gram5_left_eq : splitChild? row12415Orientation.signs box12415_14_gram5_run0 0 0 3 5 (-91371634067613) false = box12415_14_gram5_left := by decide +kernel

private def box12415_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_14_gram5_run0 0 0 3 5 (-91371634067613) true).map Grid.toRows)
private def box12415_14_gram5_right : Option (Grid 12) := box12415_14_gram5_rightRows.map Grid.ofRows
private theorem box12415_14_gram5_right_eq : splitChild? row12415Orientation.signs box12415_14_gram5_run0 0 0 3 5 (-91371634067613) true = box12415_14_gram5_right := by decide +kernel

private def box12415_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_14_gram5_left.bind (run row12415Orientation.signs 13 0x84b998a4a89484b9a875987598b495a4a57184b9987587537153))).map Grid.toRows)
private def box12415_14_gram6_run0 : Option (Grid 12) := box12415_14_gram6_run0Rows.map Grid.ofRows
private theorem box12415_14_gram6_run0_eq : (box12415_14_gram5_left.bind (run row12415Orientation.signs 13 0x84b998a4a89484b9a875987598b495a4a57184b9987587537153)) = box12415_14_gram6_run0 := by decide +kernel

private theorem box12415_14_gram6_run : box12415_14_gram5_left.bind (run row12415Orientation.signs 13 0x84b998a4a89484b9a875987598b495a4a57184b9987587537153) = box12415_14_gram6_run0 :=
  box12415_14_gram6_run0_eq

def box12415_14_gram6 : Tree 12 := .close 13 0x84b998a4a89484b9a875987598b495a4a57184b9987587537153
private theorem box12415_14_gram6_checked : box12415_14_gram6.checkToFrom row12415Orientation.signs (fun _ => false) box12415_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box12415_14_gram6_run (by decide +kernel)

private def box12415_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_14_gram5_right.bind (run row12415Orientation.signs 11 0x51a77183815381434310817587534051503140314310))).map Grid.toRows)
private def box12415_14_gram7_run0 : Option (Grid 12) := box12415_14_gram7_run0Rows.map Grid.ofRows
private theorem box12415_14_gram7_run0_eq : (box12415_14_gram5_right.bind (run row12415Orientation.signs 11 0x51a77183815381434310817587534051503140314310)) = box12415_14_gram7_run0 := by decide +kernel

private theorem box12415_14_gram7_run : box12415_14_gram5_right.bind (run row12415Orientation.signs 11 0x51a77183815381434310817587534051503140314310) = box12415_14_gram7_run0 :=
  box12415_14_gram7_run0_eq

def box12415_14_gram7 : Tree 12 := .close 11 0x51a77183815381434310817587534051503140314310
private theorem box12415_14_gram7_checked : box12415_14_gram7.checkToFrom row12415Orientation.signs (fun _ => false) box12415_14_gram5_right = true :=
  Tree.checkToFrom_close_eq box12415_14_gram7_run (by decide +kernel)

def box12415_14_gram5 : Tree 12 := .split 17 0x403143104031431040314310a5414031431095a451a4a1544051a54151a4a154a571 3 5 (-91371634067613) box12415_14_gram6 box12415_14_gram7
private theorem box12415_14_gram5_checked : box12415_14_gram5.checkToFrom row12415Orientation.signs (fun _ => false) box12415_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box12415_14_gram5_run box12415_14_gram5_left_eq box12415_14_gram5_right_eq box12415_14_gram6_checked box12415_14_gram7_checked

private def box12415_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_14_gram4_right.bind (run row12415Orientation.signs 4 0x2130321021302153))).map Grid.toRows)
private def box12415_14_gram8_run0 : Option (Grid 12) := box12415_14_gram8_run0Rows.map Grid.ofRows
private theorem box12415_14_gram8_run0_eq : (box12415_14_gram4_right.bind (run row12415Orientation.signs 4 0x2130321021302153)) = box12415_14_gram8_run0 := by decide +kernel

private theorem box12415_14_gram8_run : box12415_14_gram4_right.bind (run row12415Orientation.signs 4 0x2130321021302153) = box12415_14_gram8_run0 :=
  box12415_14_gram8_run0_eq

private def box12415_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_14_gram8_run0 0 0 3 5 (-91371634067613) false).map Grid.toRows)
private def box12415_14_gram8_left : Option (Grid 12) := box12415_14_gram8_leftRows.map Grid.ofRows
private theorem box12415_14_gram8_left_eq : splitChild? row12415Orientation.signs box12415_14_gram8_run0 0 0 3 5 (-91371634067613) false = box12415_14_gram8_left := by decide +kernel

private def box12415_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_14_gram8_run0 0 0 3 5 (-91371634067613) true).map Grid.toRows)
private def box12415_14_gram8_right : Option (Grid 12) := box12415_14_gram8_rightRows.map Grid.ofRows
private theorem box12415_14_gram8_right_eq : splitChild? row12415Orientation.signs box12415_14_gram8_run0 0 0 3 5 (-91371634067613) true = box12415_14_gram8_right := by decide +kernel

private def box12415_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_14_gram8_left.bind (run row12415Orientation.signs 32 0x81a7a187a8b6718681767685a87586b4ba94ba848673a5438143637261726532713276a17681a8618761a321432181702130321084b9b4a961a8a2b67285a875987586b463b495a4ba94ba84b384b3648273a543b24363726172713276a17081a571a861a32184b9b4a97285a875987586b495a4ba84b3848273a543617271325132703276a1a571a8614251a241a32143212130321084b97285a875987586b495a4b364a15482738253a5438143637261727132513276a1a5714251a241a321432121306120321084b97285987595a4a1548273a54371325132a57142516051a24150316521a321502181702130321072858273825386437132513270326321213061203210728563b4b384827382536051a241503165214321213061203210728582535132827142512130321065a9875342532153a543814343523251))).map Grid.toRows)
private def box12415_14_gram9_run0 : Option (Grid 12) := box12415_14_gram9_run0Rows.map Grid.ofRows
private theorem box12415_14_gram9_run0_eq : (box12415_14_gram8_left.bind (run row12415Orientation.signs 32 0x81a7a187a8b6718681767685a87586b4ba94ba848673a5438143637261726532713276a17681a8618761a321432181702130321084b9b4a961a8a2b67285a875987586b463b495a4ba94ba84b384b3648273a543b24363726172713276a17081a571a861a32184b9b4a97285a875987586b495a4ba84b3848273a543617271325132703276a1a571a8614251a241a32143212130321084b97285a875987586b495a4b364a15482738253a5438143637261727132513276a1a5714251a241a321432121306120321084b97285987595a4a1548273a54371325132a57142516051a24150316521a321502181702130321072858273825386437132513270326321213061203210728563b4b384827382536051a241503165214321213061203210728582535132827142512130321065a9875342532153a543814343523251)) = box12415_14_gram9_run0 := by decide +kernel

private def box12415_14_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_14_gram9_run0.bind (run row12415Orientation.signs 32 0x81a7a187a8b6718681767685a87586b4ba94ba848673a5438143637261726532713276a17681a8618761a321432181702130321084b9b4a961a8a2b67285a875987586b463b495a4ba94ba84b384b3648273a543b24363726172713276a17081a571a861a32184b9b4a97285a875987586b495a4ba84b3848273a543617271325132703276a1a571a8614251a241a32143212130321084b97285a875987586b495a4b364a15482738253a5438143637261727132513276a1a5714251a241a321432121306120321084b97285987595a4a1548273a54371325132a57142516051a24150316521a32150218170213032107285827382538643713251327032))).map Grid.toRows)
private def box12415_14_gram9_run32 : Option (Grid 12) := box12415_14_gram9_run32Rows.map Grid.ofRows
private theorem box12415_14_gram9_run32_eq : (box12415_14_gram9_run0.bind (run row12415Orientation.signs 32 0x81a7a187a8b6718681767685a87586b4ba94ba848673a5438143637261726532713276a17681a8618761a321432181702130321084b9b4a961a8a2b67285a875987586b463b495a4ba94ba84b384b3648273a543b24363726172713276a17081a571a861a32184b9b4a97285a875987586b495a4ba84b3848273a543617271325132703276a1a571a8614251a241a32143212130321084b97285a875987586b495a4b364a15482738253a5438143637261727132513276a1a5714251a241a321432121306120321084b97285987595a4a1548273a54371325132a57142516051a24150316521a32150218170213032107285827382538643713251327032)) = box12415_14_gram9_run32 := by decide +kernel

private def box12415_14_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_14_gram9_run32.bind (run row12415Orientation.signs 32 0x81a7a187a8b6718681767685a87586b4ba94ba848673a5438143637261726532713276a17681a8618761a321432181702130321084b9b4a961a8a2b67285a875987586b463b495a4ba94ba84b384b3648273a543b24363726172713276a17081a571a861a32184b9b4a97285a875987586b495a4ba84b3848273a543617271325132703276a1a571a8614251a241a32143212130321084b97285a875987586b495a4b364a15482738253a5438143637261727132513276a1a5714251a241))).map Grid.toRows)
private def box12415_14_gram9_run64 : Option (Grid 12) := box12415_14_gram9_run64Rows.map Grid.ofRows
private theorem box12415_14_gram9_run64_eq : (box12415_14_gram9_run32.bind (run row12415Orientation.signs 32 0x81a7a187a8b6718681767685a87586b4ba94ba848673a5438143637261726532713276a17681a8618761a321432181702130321084b9b4a961a8a2b67285a875987586b463b495a4ba94ba84b384b3648273a543b24363726172713276a17081a571a861a32184b9b4a97285a875987586b495a4ba84b3848273a543617271325132703276a1a571a8614251a241a32143212130321084b97285a875987586b495a4b364a15482738253a5438143637261727132513276a1a5714251a241)) = box12415_14_gram9_run64 := by decide +kernel

private def box12415_14_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_14_gram9_run64.bind (run row12415Orientation.signs 32 0x81a7a187a8b6718681767685a87586b4ba94ba848673a5438143637261726532713276a17681a8618761a321432181702130321084b9b4a961a8a2b67285a875987586b463b495a4ba94ba84b384b3648273a543b24363726172713276a17081a571a861a32184b9b4a97285a875987586b495a4ba84b3848273a5436172))).map Grid.toRows)
private def box12415_14_gram9_run96 : Option (Grid 12) := box12415_14_gram9_run96Rows.map Grid.ofRows
private theorem box12415_14_gram9_run96_eq : (box12415_14_gram9_run64.bind (run row12415Orientation.signs 32 0x81a7a187a8b6718681767685a87586b4ba94ba848673a5438143637261726532713276a17681a8618761a321432181702130321084b9b4a961a8a2b67285a875987586b463b495a4ba94ba84b384b3648273a543b24363726172713276a17081a571a861a32184b9b4a97285a875987586b495a4ba84b3848273a5436172)) = box12415_14_gram9_run96 := by decide +kernel

private def box12415_14_gram9_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_14_gram9_run96.bind (run row12415Orientation.signs 31 0x81a7a187a8b6718681767685a87586b4ba94ba848673a5438143637261726532713276a17681a8618761a321432181702130321084b9b4a961a8a2b67285))).map Grid.toRows)
private def box12415_14_gram9_run128 : Option (Grid 12) := box12415_14_gram9_run128Rows.map Grid.ofRows
private theorem box12415_14_gram9_run128_eq : (box12415_14_gram9_run96.bind (run row12415Orientation.signs 31 0x81a7a187a8b6718681767685a87586b4ba94ba848673a5438143637261726532713276a17681a8618761a321432181702130321084b9b4a961a8a2b67285)) = box12415_14_gram9_run128 := by decide +kernel

private theorem box12415_14_gram9_run : box12415_14_gram8_left.bind (run row12415Orientation.signs 159 0x81a7a187a8b6718681767685a87586b4ba94ba848673a5438143637261726532713276a17681a8618761a321432181702130321084b9b4a961a8a2b67285a875987586b463b495a4ba94ba84b384b3648273a543b24363726172713276a17081a571a861a32184b9b4a97285a875987586b495a4ba84b3848273a543617271325132703276a1a571a8614251a241a32143212130321084b97285a875987586b495a4b364a15482738253a5438143637261727132513276a1a5714251a241a321432121306120321084b97285987595a4a1548273a54371325132a57142516051a24150316521a321502181702130321072858273825386437132513270326321213061203210728563b4b384827382536051a241503165214321213061203210728582535132827142512130321065a9875342532153a543814343523251) = box12415_14_gram9_run128 :=
  run_from_eq row12415Orientation.signs 32 127 0x81a7a187a8b6718681767685a87586b4ba94ba848673a5438143637261726532713276a17681a8618761a321432181702130321084b9b4a961a8a2b67285a875987586b463b495a4ba94ba84b384b3648273a543b24363726172713276a17081a571a861a32184b9b4a97285a875987586b495a4ba84b3848273a543617271325132703276a1a571a8614251a241a32143212130321084b97285a875987586b495a4b364a15482738253a5438143637261727132513276a1a5714251a241a321432121306120321084b97285987595a4a1548273a54371325132a57142516051a24150316521a321502181702130321072858273825386437132513270326321213061203210728563b4b384827382536051a241503165214321213061203210728582535132827142512130321065a9875342532153a543814343523251 box12415_14_gram9_run0_eq (run_from_eq row12415Orientation.signs 32 95 0x81a7a187a8b6718681767685a87586b4ba94ba848673a5438143637261726532713276a17681a8618761a321432181702130321084b9b4a961a8a2b67285a875987586b463b495a4ba94ba84b384b3648273a543b24363726172713276a17081a571a861a32184b9b4a97285a875987586b495a4ba84b3848273a543617271325132703276a1a571a8614251a241a32143212130321084b97285a875987586b495a4b364a15482738253a5438143637261727132513276a1a5714251a241a321432121306120321084b97285987595a4a1548273a54371325132a57142516051a24150316521a32150218170213032107285827382538643713251327032 box12415_14_gram9_run32_eq (run_from_eq row12415Orientation.signs 32 63 0x81a7a187a8b6718681767685a87586b4ba94ba848673a5438143637261726532713276a17681a8618761a321432181702130321084b9b4a961a8a2b67285a875987586b463b495a4ba94ba84b384b3648273a543b24363726172713276a17081a571a861a32184b9b4a97285a875987586b495a4ba84b3848273a543617271325132703276a1a571a8614251a241a32143212130321084b97285a875987586b495a4b364a15482738253a5438143637261727132513276a1a5714251a241 box12415_14_gram9_run64_eq (run_from_eq row12415Orientation.signs 32 31 0x81a7a187a8b6718681767685a87586b4ba94ba848673a5438143637261726532713276a17681a8618761a321432181702130321084b9b4a961a8a2b67285a875987586b463b495a4ba94ba84b384b3648273a543b24363726172713276a17081a571a861a32184b9b4a97285a875987586b495a4ba84b3848273a5436172 box12415_14_gram9_run96_eq (box12415_14_gram9_run128_eq))))

def box12415_14_gram9 : Tree 12 := .close 159 0x81a7a187a8b6718681767685a87586b4ba94ba848673a5438143637261726532713276a17681a8618761a321432181702130321084b9b4a961a8a2b67285a875987586b463b495a4ba94ba84b384b3648273a543b24363726172713276a17081a571a861a32184b9b4a97285a875987586b495a4ba84b3848273a543617271325132703276a1a571a8614251a241a32143212130321084b97285a875987586b495a4b364a15482738253a5438143637261727132513276a1a5714251a241a321432121306120321084b97285987595a4a1548273a54371325132a57142516051a24150316521a321502181702130321072858273825386437132513270326321213061203210728563b4b384827382536051a241503165214321213061203210728582535132827142512130321065a9875342532153a543814343523251
private theorem box12415_14_gram9_checked : box12415_14_gram9.checkToFrom row12415Orientation.signs (fun _ => false) box12415_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box12415_14_gram9_run (by decide +kernel)

private def box12415_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_14_gram8_right.bind (run row12415Orientation.signs 1 0x8753))).map Grid.toRows)
private def box12415_14_gram10_run0 : Option (Grid 12) := box12415_14_gram10_run0Rows.map Grid.ofRows
private theorem box12415_14_gram10_run0_eq : (box12415_14_gram8_right.bind (run row12415Orientation.signs 1 0x8753)) = box12415_14_gram10_run0 := by decide +kernel

private theorem box12415_14_gram10_run : box12415_14_gram8_right.bind (run row12415Orientation.signs 1 0x8753) = box12415_14_gram10_run0 :=
  box12415_14_gram10_run0_eq

private def box12415_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_14_gram10_run0 0 0 1 5 (95074690371571) false).map Grid.toRows)
private def box12415_14_gram10_left : Option (Grid 12) := box12415_14_gram10_leftRows.map Grid.ofRows
private theorem box12415_14_gram10_left_eq : splitChild? row12415Orientation.signs box12415_14_gram10_run0 0 0 1 5 (95074690371571) false = box12415_14_gram10_left := by decide +kernel

private def box12415_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_14_gram10_run0 0 0 1 5 (95074690371571) true).map Grid.toRows)
private def box12415_14_gram10_right : Option (Grid 12) := box12415_14_gram10_rightRows.map Grid.ofRows
private theorem box12415_14_gram10_right_eq : splitChild? row12415Orientation.signs box12415_14_gram10_run0 0 0 1 5 (95074690371571) true = box12415_14_gram10_right := by decide +kernel

private def box12415_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_14_gram10_left.bind (run row12415Orientation.signs 8 0x749595a4a571915471534051a5415031))).map Grid.toRows)
private def box12415_14_gram11_run0 : Option (Grid 12) := box12415_14_gram11_run0Rows.map Grid.ofRows
private theorem box12415_14_gram11_run0_eq : (box12415_14_gram10_left.bind (run row12415Orientation.signs 8 0x749595a4a571915471534051a5415031)) = box12415_14_gram11_run0 := by decide +kernel

private theorem box12415_14_gram11_run : box12415_14_gram10_left.bind (run row12415Orientation.signs 8 0x749595a4a571915471534051a5415031) = box12415_14_gram11_run0 :=
  box12415_14_gram11_run0_eq

private def box12415_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_14_gram11_run0 0 0 3 5 (-80939422099463) false).map Grid.toRows)
private def box12415_14_gram11_left : Option (Grid 12) := box12415_14_gram11_leftRows.map Grid.ofRows
private theorem box12415_14_gram11_left_eq : splitChild? row12415Orientation.signs box12415_14_gram11_run0 0 0 3 5 (-80939422099463) false = box12415_14_gram11_left := by decide +kernel

private def box12415_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_14_gram11_run0 0 0 3 5 (-80939422099463) true).map Grid.toRows)
private def box12415_14_gram11_right : Option (Grid 12) := box12415_14_gram11_rightRows.map Grid.ofRows
private theorem box12415_14_gram11_right_eq : splitChild? row12415Orientation.signs box12415_14_gram11_run0 0 0 3 5 (-80939422099463) true = box12415_14_gram11_right := by decide +kernel

private def box12415_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_14_gram11_left.bind (run row12415Orientation.signs 32 0x2130321086b972859875937598b495a491a4718382538143a54143212130321084b9987595a4a1548153a5718271425121303210817587537153215381434310))).map Grid.toRows)
private def box12415_14_gram12_run0 : Option (Grid 12) := box12415_14_gram12_run0Rows.map Grid.ofRows
private theorem box12415_14_gram12_run0_eq : (box12415_14_gram11_left.bind (run row12415Orientation.signs 32 0x2130321086b972859875937598b495a491a4718382538143a54143212130321084b9987595a4a1548153a5718271425121303210817587537153215381434310)) = box12415_14_gram12_run0 := by decide +kernel

private theorem box12415_14_gram12_run : box12415_14_gram11_left.bind (run row12415Orientation.signs 32 0x2130321086b972859875937598b495a491a4718382538143a54143212130321084b9987595a4a1548153a5718271425121303210817587537153215381434310) = box12415_14_gram12_run0 :=
  box12415_14_gram12_run0_eq

private def box12415_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_14_gram12_run0 0 0 1 5 (84681828448088) false).map Grid.toRows)
private def box12415_14_gram12_left : Option (Grid 12) := box12415_14_gram12_leftRows.map Grid.ofRows
private theorem box12415_14_gram12_left_eq : splitChild? row12415Orientation.signs box12415_14_gram12_run0 0 0 1 5 (84681828448088) false = box12415_14_gram12_left := by decide +kernel

private def box12415_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_14_gram12_run0 0 0 1 5 (84681828448088) true).map Grid.toRows)
private def box12415_14_gram12_right : Option (Grid 12) := box12415_14_gram12_rightRows.map Grid.ofRows
private theorem box12415_14_gram12_right_eq : splitChild? row12415Orientation.signs box12415_14_gram12_run0 0 0 1 5 (84681828448088) true = box12415_14_gram12_right := by decide +kernel

private def box12415_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_14_gram12_left.bind (run row12415Orientation.signs 32 0x312021bab1a8ba98a2b6b2a632a6a895a8759875a37598b463b497a495a4ba94ba84b3846384b184a154b493b243a571a2717451a54184b9b398a8759875937598b497a495a4a394b384a15471838453745381538143a571935143514251a541))).map Grid.toRows)
private def box12415_14_gram13_run0 : Option (Grid 12) := box12415_14_gram13_run0Rows.map Grid.ofRows
private theorem box12415_14_gram13_run0_eq : (box12415_14_gram12_left.bind (run row12415Orientation.signs 32 0x312021bab1a8ba98a2b6b2a632a6a895a8759875a37598b463b497a495a4ba94ba84b3846384b184a154b493b243a571a2717451a54184b9b398a8759875937598b497a495a4a394b384a15471838453745381538143a571935143514251a541)) = box12415_14_gram13_run0 := by decide +kernel

private def box12415_14_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_14_gram13_run0.bind (run row12415Orientation.signs 16 0x312021bab1a8ba98a2b6b2a632a6a895a8759875a37598b463b497a495a4ba94))).map Grid.toRows)
private def box12415_14_gram13_run32 : Option (Grid 12) := box12415_14_gram13_run32Rows.map Grid.ofRows
private theorem box12415_14_gram13_run32_eq : (box12415_14_gram13_run0.bind (run row12415Orientation.signs 16 0x312021bab1a8ba98a2b6b2a632a6a895a8759875a37598b463b497a495a4ba94)) = box12415_14_gram13_run32 := by decide +kernel

private theorem box12415_14_gram13_run : box12415_14_gram12_left.bind (run row12415Orientation.signs 48 0x312021bab1a8ba98a2b6b2a632a6a895a8759875a37598b463b497a495a4ba94ba84b3846384b184a154b493b243a571a2717451a54184b9b398a8759875937598b497a495a4a394b384a15471838453745381538143a571935143514251a541) = box12415_14_gram13_run32 :=
  run_from_eq row12415Orientation.signs 32 16 0x312021bab1a8ba98a2b6b2a632a6a895a8759875a37598b463b497a495a4ba94ba84b3846384b184a154b493b243a571a2717451a54184b9b398a8759875937598b497a495a4a394b384a15471838453745381538143a571935143514251a541 box12415_14_gram13_run0_eq (box12415_14_gram13_run32_eq)

def box12415_14_gram13 : Tree 12 := .close 48 0x312021bab1a8ba98a2b6b2a632a6a895a8759875a37598b463b497a495a4ba94ba84b3846384b184a154b493b243a571a2717451a54184b9b398a8759875937598b497a495a4a394b384a15471838453745381538143a571935143514251a541
private theorem box12415_14_gram13_checked : box12415_14_gram13.checkToFrom row12415Orientation.signs (fun _ => false) box12415_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box12415_14_gram13_run (by decide +kernel)

private def box12415_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_14_gram12_right.bind (run row12415Orientation.signs 32 0x82b992b8b2a698b4ba848253b243a86192514251b4a9a875987595a4ba84b3646372617276a1a271a861a54121306120321092b67285a87586b491a4b3846084a1548253b243a57121303210847586b497a4b3848453745381537153215343514051a541))).map Grid.toRows)
private def box12415_14_gram14_run0 : Option (Grid 12) := box12415_14_gram14_run0Rows.map Grid.ofRows
private theorem box12415_14_gram14_run0_eq : (box12415_14_gram12_right.bind (run row12415Orientation.signs 32 0x82b992b8b2a698b4ba848253b243a86192514251b4a9a875987595a4ba84b3646372617276a1a271a861a54121306120321092b67285a87586b491a4b3846084a1548253b243a57121303210847586b497a4b3848453745381537153215343514051a541)) = box12415_14_gram14_run0 := by decide +kernel

private def box12415_14_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_14_gram14_run0.bind (run row12415Orientation.signs 18 0x82b992b8b2a698b4ba848253b243a86192514251b4a9a875987595a4ba84b36463726172))).map Grid.toRows)
private def box12415_14_gram14_run32 : Option (Grid 12) := box12415_14_gram14_run32Rows.map Grid.ofRows
private theorem box12415_14_gram14_run32_eq : (box12415_14_gram14_run0.bind (run row12415Orientation.signs 18 0x82b992b8b2a698b4ba848253b243a86192514251b4a9a875987595a4ba84b36463726172)) = box12415_14_gram14_run32 := by decide +kernel

private theorem box12415_14_gram14_run : box12415_14_gram12_right.bind (run row12415Orientation.signs 50 0x82b992b8b2a698b4ba848253b243a86192514251b4a9a875987595a4ba84b3646372617276a1a271a861a54121306120321092b67285a87586b491a4b3846084a1548253b243a57121303210847586b497a4b3848453745381537153215343514051a541) = box12415_14_gram14_run32 :=
  run_from_eq row12415Orientation.signs 32 18 0x82b992b8b2a698b4ba848253b243a86192514251b4a9a875987595a4ba84b3646372617276a1a271a861a54121306120321092b67285a87586b491a4b3846084a1548253b243a57121303210847586b497a4b3848453745381537153215343514051a541 box12415_14_gram14_run0_eq (box12415_14_gram14_run32_eq)

def box12415_14_gram14 : Tree 12 := .close 50 0x82b992b8b2a698b4ba848253b243a86192514251b4a9a875987595a4ba84b3646372617276a1a271a861a54121306120321092b67285a87586b491a4b3846084a1548253b243a57121303210847586b497a4b3848453745381537153215343514051a541
private theorem box12415_14_gram14_checked : box12415_14_gram14.checkToFrom row12415Orientation.signs (fun _ => false) box12415_14_gram12_right = true :=
  Tree.checkToFrom_close_eq box12415_14_gram14_run (by decide +kernel)

def box12415_14_gram12 : Tree 12 := .split 32 0x2130321086b972859875937598b495a491a4718382538143a54143212130321084b9987595a4a1548153a5718271425121303210817587537153215381434310 1 5 (84681828448088) box12415_14_gram13 box12415_14_gram14
private theorem box12415_14_gram12_checked : box12415_14_gram12.checkToFrom row12415Orientation.signs (fun _ => false) box12415_14_gram11_left = true :=
  Tree.checkToFrom_split_eq box12415_14_gram12_run box12415_14_gram12_left_eq box12415_14_gram12_right_eq box12415_14_gram13_checked box12415_14_gram14_checked

private def box12415_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_14_gram11_right.bind (run row12415Orientation.signs 32 0xa587a8b4ba94b4a9ba94ba84b4a9a8b4ba94ba84b4a9ba94ba84a871b4a9ba84a154a871a5718475a1547183745381538143a57143514310a8758175875371534051503140314310))).map Grid.toRows)
private def box12415_14_gram15_run0 : Option (Grid 12) := box12415_14_gram15_run0Rows.map Grid.ofRows
private theorem box12415_14_gram15_run0_eq : (box12415_14_gram11_right.bind (run row12415Orientation.signs 32 0xa587a8b4ba94b4a9ba94ba84b4a9a8b4ba94ba84b4a9ba94ba84a871b4a9ba84a154a871a5718475a1547183745381538143a57143514310a8758175875371534051503140314310)) = box12415_14_gram15_run0 := by decide +kernel

private def box12415_14_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_14_gram15_run0.bind (run row12415Orientation.signs 4 0xa587a8b4ba94b4a9))).map Grid.toRows)
private def box12415_14_gram15_run32 : Option (Grid 12) := box12415_14_gram15_run32Rows.map Grid.ofRows
private theorem box12415_14_gram15_run32_eq : (box12415_14_gram15_run0.bind (run row12415Orientation.signs 4 0xa587a8b4ba94b4a9)) = box12415_14_gram15_run32 := by decide +kernel

private theorem box12415_14_gram15_run : box12415_14_gram11_right.bind (run row12415Orientation.signs 36 0xa587a8b4ba94b4a9ba94ba84b4a9a8b4ba94ba84b4a9ba94ba84a871b4a9ba84a154a871a5718475a1547183745381538143a57143514310a8758175875371534051503140314310) = box12415_14_gram15_run32 :=
  run_from_eq row12415Orientation.signs 32 4 0xa587a8b4ba94b4a9ba94ba84b4a9a8b4ba94ba84b4a9ba94ba84a871b4a9ba84a154a871a5718475a1547183745381538143a57143514310a8758175875371534051503140314310 box12415_14_gram15_run0_eq (box12415_14_gram15_run32_eq)

def box12415_14_gram15 : Tree 12 := .close 36 0xa587a8b4ba94b4a9ba94ba84b4a9a8b4ba94ba84b4a9ba94ba84a871b4a9ba84a154a871a5718475a1547183745381538143a57143514310a8758175875371534051503140314310
private theorem box12415_14_gram15_checked : box12415_14_gram15.checkToFrom row12415Orientation.signs (fun _ => false) box12415_14_gram11_right = true :=
  Tree.checkToFrom_close_eq box12415_14_gram15_run (by decide +kernel)

def box12415_14_gram11 : Tree 12 := .split 8 0x749595a4a571915471534051a5415031 3 5 (-80939422099463) box12415_14_gram12 box12415_14_gram15
private theorem box12415_14_gram11_checked : box12415_14_gram11.checkToFrom row12415Orientation.signs (fun _ => false) box12415_14_gram10_left = true :=
  Tree.checkToFrom_split_eq box12415_14_gram11_run box12415_14_gram11_left_eq box12415_14_gram11_right_eq box12415_14_gram12_checked box12415_14_gram15_checked

private def box12415_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_14_gram10_right.bind (run row12415Orientation.signs 32 0x21303210728582536342a26142514321213061203210608442512130321086b421303210847521303210213032107453864363214321213061203210a27663b4b38474328271425160514031432150212130321065a9815321536152a57142515031))).map Grid.toRows)
private def box12415_14_gram16_run0 : Option (Grid 12) := box12415_14_gram16_run0Rows.map Grid.ofRows
private theorem box12415_14_gram16_run0_eq : (box12415_14_gram10_right.bind (run row12415Orientation.signs 32 0x21303210728582536342a26142514321213061203210608442512130321086b421303210847521303210213032107453864363214321213061203210a27663b4b38474328271425160514031432150212130321065a9815321536152a57142515031)) = box12415_14_gram16_run0 := by decide +kernel

private def box12415_14_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_14_gram16_run0.bind (run row12415Orientation.signs 17 0x21303210728582536342a26142514321213061203210608442512130321086b42130))).map Grid.toRows)
private def box12415_14_gram16_run32 : Option (Grid 12) := box12415_14_gram16_run32Rows.map Grid.ofRows
private theorem box12415_14_gram16_run32_eq : (box12415_14_gram16_run0.bind (run row12415Orientation.signs 17 0x21303210728582536342a26142514321213061203210608442512130321086b42130)) = box12415_14_gram16_run32 := by decide +kernel

private theorem box12415_14_gram16_run : box12415_14_gram10_right.bind (run row12415Orientation.signs 49 0x21303210728582536342a26142514321213061203210608442512130321086b421303210847521303210213032107453864363214321213061203210a27663b4b38474328271425160514031432150212130321065a9815321536152a57142515031) = box12415_14_gram16_run32 :=
  run_from_eq row12415Orientation.signs 32 17 0x21303210728582536342a26142514321213061203210608442512130321086b421303210847521303210213032107453864363214321213061203210a27663b4b38474328271425160514031432150212130321065a9815321536152a57142515031 box12415_14_gram16_run0_eq (box12415_14_gram16_run32_eq)

private def box12415_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_14_gram16_run32 0 0 3 5 (-80939422099463) false).map Grid.toRows)
private def box12415_14_gram16_left : Option (Grid 12) := box12415_14_gram16_leftRows.map Grid.ofRows
private theorem box12415_14_gram16_left_eq : splitChild? row12415Orientation.signs box12415_14_gram16_run32 0 0 3 5 (-80939422099463) false = box12415_14_gram16_left := by decide +kernel

private def box12415_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_14_gram16_run32 0 0 3 5 (-80939422099463) true).map Grid.toRows)
private def box12415_14_gram16_right : Option (Grid 12) := box12415_14_gram16_rightRows.map Grid.ofRows
private theorem box12415_14_gram16_right_eq : splitChild? row12415Orientation.signs box12415_14_gram16_run32 0 0 3 5 (-80939422099463) true = box12415_14_gram16_right := by decide +kernel

private def box12415_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_14_gram16_left.bind (run row12415Orientation.signs 32 0x516261424251654121306120321064a996b898b6987586b497a496a495a48673426376537453a543a37263726542634261426432513276a1a261635142516521a3214321213061203210728584756154875374538253425321536532713263513251))).map Grid.toRows)
private def box12415_14_gram17_run0 : Option (Grid 12) := box12415_14_gram17_run0Rows.map Grid.ofRows
private theorem box12415_14_gram17_run0_eq : (box12415_14_gram16_left.bind (run row12415Orientation.signs 32 0x516261424251654121306120321064a996b898b6987586b497a496a495a48673426376537453a543a37263726542634261426432513276a1a261635142516521a3214321213061203210728584756154875374538253425321536532713263513251)) = box12415_14_gram17_run0 := by decide +kernel

private def box12415_14_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_14_gram17_run0.bind (run row12415Orientation.signs 17 0x516261424251654121306120321064a996b898b6987586b497a496a495a486734263))).map Grid.toRows)
private def box12415_14_gram17_run32 : Option (Grid 12) := box12415_14_gram17_run32Rows.map Grid.ofRows
private theorem box12415_14_gram17_run32_eq : (box12415_14_gram17_run0.bind (run row12415Orientation.signs 17 0x516261424251654121306120321064a996b898b6987586b497a496a495a486734263)) = box12415_14_gram17_run32 := by decide +kernel

private theorem box12415_14_gram17_run : box12415_14_gram16_left.bind (run row12415Orientation.signs 49 0x516261424251654121306120321064a996b898b6987586b497a496a495a48673426376537453a543a37263726542634261426432513276a1a261635142516521a3214321213061203210728584756154875374538253425321536532713263513251) = box12415_14_gram17_run32 :=
  run_from_eq row12415Orientation.signs 32 17 0x516261424251654121306120321064a996b898b6987586b497a496a495a48673426376537453a543a37263726542634261426432513276a1a261635142516521a3214321213061203210728584756154875374538253425321536532713263513251 box12415_14_gram17_run0_eq (box12415_14_gram17_run32_eq)

def box12415_14_gram17 : Tree 12 := .close 49 0x516261424251654121306120321064a996b898b6987586b497a496a495a48673426376537453a543a37263726542634261426432513276a1a261635142516521a3214321213061203210728584756154875374538253425321536532713263513251
private theorem box12415_14_gram17_checked : box12415_14_gram17.checkToFrom row12415Orientation.signs (fun _ => false) box12415_14_gram16_left = true :=
  Tree.checkToFrom_close_eq box12415_14_gram17_run (by decide +kernel)

private def box12415_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_14_gram16_right.bind (run row12415Orientation.signs 15 0x9641b2436372917276a1817092b6b384713270327285847574538253b243))).map Grid.toRows)
private def box12415_14_gram18_run0 : Option (Grid 12) := box12415_14_gram18_run0Rows.map Grid.ofRows
private theorem box12415_14_gram18_run0_eq : (box12415_14_gram16_right.bind (run row12415Orientation.signs 15 0x9641b2436372917276a1817092b6b384713270327285847574538253b243)) = box12415_14_gram18_run0 := by decide +kernel

private theorem box12415_14_gram18_run : box12415_14_gram16_right.bind (run row12415Orientation.signs 15 0x9641b2436372917276a1817092b6b384713270327285847574538253b243) = box12415_14_gram18_run0 :=
  box12415_14_gram18_run0_eq

private def box12415_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_14_gram18_run0 0 0 1 5 (105467552295054) false).map Grid.toRows)
private def box12415_14_gram18_left : Option (Grid 12) := box12415_14_gram18_leftRows.map Grid.ofRows
private theorem box12415_14_gram18_left_eq : splitChild? row12415Orientation.signs box12415_14_gram18_run0 0 0 1 5 (105467552295054) false = box12415_14_gram18_left := by decide +kernel

private def box12415_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_14_gram18_run0 0 0 1 5 (105467552295054) true).map Grid.toRows)
private def box12415_14_gram18_right : Option (Grid 12) := box12415_14_gram18_rightRows.map Grid.ofRows
private theorem box12415_14_gram18_right_eq : splitChild? row12415Orientation.signs box12415_14_gram18_run0 0 0 1 5 (105467552295054) true = box12415_14_gram18_right := by decide +kernel

private def box12415_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_14_gram18_left.bind (run row12415Orientation.signs 32 0x21a7a2b6b2a672a6768586b4ba84b264a8738673a3726372a3626532643276a1a861a261b4a986b4ba84a1546154a843b24363726172a362653276a1a871a571a271a861b4a98475ba64a15474538153715363426432a57143514251))).map Grid.toRows)
private def box12415_14_gram19_run0 : Option (Grid 12) := box12415_14_gram19_run0Rows.map Grid.ofRows
private theorem box12415_14_gram19_run0_eq : (box12415_14_gram18_left.bind (run row12415Orientation.signs 32 0x21a7a2b6b2a672a6768586b4ba84b264a8738673a3726372a3626532643276a1a861a261b4a986b4ba84a1546154a843b24363726172a362653276a1a871a571a271a861b4a98475ba64a15474538153715363426432a57143514251)) = box12415_14_gram19_run0 := by decide +kernel

private def box12415_14_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_14_gram19_run0.bind (run row12415Orientation.signs 14 0x21a7a2b6b2a672a6768586b4ba84b264a8738673a3726372a3626532))).map Grid.toRows)
private def box12415_14_gram19_run32 : Option (Grid 12) := box12415_14_gram19_run32Rows.map Grid.ofRows
private theorem box12415_14_gram19_run32_eq : (box12415_14_gram19_run0.bind (run row12415Orientation.signs 14 0x21a7a2b6b2a672a6768586b4ba84b264a8738673a3726372a3626532)) = box12415_14_gram19_run32 := by decide +kernel

private theorem box12415_14_gram19_run : box12415_14_gram18_left.bind (run row12415Orientation.signs 46 0x21a7a2b6b2a672a6768586b4ba84b264a8738673a3726372a3626532643276a1a861a261b4a986b4ba84a1546154a843b24363726172a362653276a1a871a571a271a861b4a98475ba64a15474538153715363426432a57143514251) = box12415_14_gram19_run32 :=
  run_from_eq row12415Orientation.signs 32 14 0x21a7a2b6b2a672a6768586b4ba84b264a8738673a3726372a3626532643276a1a861a261b4a986b4ba84a1546154a843b24363726172a362653276a1a871a571a271a861b4a98475ba64a15474538153715363426432a57143514251 box12415_14_gram19_run0_eq (box12415_14_gram19_run32_eq)

def box12415_14_gram19 : Tree 12 := .close 46 0x21a7a2b6b2a672a6768586b4ba84b264a8738673a3726372a3626532643276a1a861a261b4a986b4ba84a1546154a843b24363726172a362653276a1a871a571a271a861b4a98475ba64a15474538153715363426432a57143514251
private theorem box12415_14_gram19_checked : box12415_14_gram19.checkToFrom row12415Orientation.signs (fun _ => false) box12415_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box12415_14_gram19_run (by decide +kernel)

private def box12415_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_14_gram18_right.bind (run row12415Orientation.signs 23 0x6052604242516541502121306120321064b9b4a996a4ba94ba6461542153b4626542653264324251405150315021))).map Grid.toRows)
private def box12415_14_gram20_run0 : Option (Grid 12) := box12415_14_gram20_run0Rows.map Grid.ofRows
private theorem box12415_14_gram20_run0_eq : (box12415_14_gram18_right.bind (run row12415Orientation.signs 23 0x6052604242516541502121306120321064b9b4a996a4ba94ba6461542153b4626542653264324251405150315021)) = box12415_14_gram20_run0 := by decide +kernel

private theorem box12415_14_gram20_run : box12415_14_gram18_right.bind (run row12415Orientation.signs 23 0x6052604242516541502121306120321064b9b4a996a4ba94ba6461542153b4626542653264324251405150315021) = box12415_14_gram20_run0 :=
  box12415_14_gram20_run0_eq

def box12415_14_gram20 : Tree 12 := .close 23 0x6052604242516541502121306120321064b9b4a996a4ba94ba6461542153b4626542653264324251405150315021
private theorem box12415_14_gram20_checked : box12415_14_gram20.checkToFrom row12415Orientation.signs (fun _ => false) box12415_14_gram18_right = true :=
  Tree.checkToFrom_close_eq box12415_14_gram20_run (by decide +kernel)

def box12415_14_gram18 : Tree 12 := .split 15 0x9641b2436372917276a1817092b6b384713270327285847574538253b243 1 5 (105467552295054) box12415_14_gram19 box12415_14_gram20
private theorem box12415_14_gram18_checked : box12415_14_gram18.checkToFrom row12415Orientation.signs (fun _ => false) box12415_14_gram16_right = true :=
  Tree.checkToFrom_split_eq box12415_14_gram18_run box12415_14_gram18_left_eq box12415_14_gram18_right_eq box12415_14_gram19_checked box12415_14_gram20_checked

def box12415_14_gram16 : Tree 12 := .split 49 0x21303210728582536342a26142514321213061203210608442512130321086b421303210847521303210213032107453864363214321213061203210a27663b4b38474328271425160514031432150212130321065a9815321536152a57142515031 3 5 (-80939422099463) box12415_14_gram17 box12415_14_gram18
private theorem box12415_14_gram16_checked : box12415_14_gram16.checkToFrom row12415Orientation.signs (fun _ => false) box12415_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box12415_14_gram16_run box12415_14_gram16_left_eq box12415_14_gram16_right_eq box12415_14_gram17_checked box12415_14_gram18_checked

def box12415_14_gram10 : Tree 12 := .split 1 0x8753 1 5 (95074690371571) box12415_14_gram11 box12415_14_gram16
private theorem box12415_14_gram10_checked : box12415_14_gram10.checkToFrom row12415Orientation.signs (fun _ => false) box12415_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box12415_14_gram10_run box12415_14_gram10_left_eq box12415_14_gram10_right_eq box12415_14_gram11_checked box12415_14_gram16_checked

def box12415_14_gram8 : Tree 12 := .split 4 0x2130321021302153 3 5 (-91371634067613) box12415_14_gram9 box12415_14_gram10
private theorem box12415_14_gram8_checked : box12415_14_gram8.checkToFrom row12415Orientation.signs (fun _ => false) box12415_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box12415_14_gram8_run box12415_14_gram8_left_eq box12415_14_gram8_right_eq box12415_14_gram9_checked box12415_14_gram10_checked

def box12415_14_gram4 : Tree 12 := .split 3 0x65a94253a543 1 5 (74288966524605) box12415_14_gram5 box12415_14_gram8
private theorem box12415_14_gram4_checked : box12415_14_gram4.checkToFrom row12415Orientation.signs (fun _ => false) box12415_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box12415_14_gram4_run box12415_14_gram4_left_eq box12415_14_gram4_right_eq box12415_14_gram5_checked box12415_14_gram8_checked

private def box12415_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_14_gram3_right.bind (run row12415Orientation.signs 3 0x875353878753))).map Grid.toRows)
private def box12415_14_gram21_run0 : Option (Grid 12) := box12415_14_gram21_run0Rows.map Grid.ofRows
private theorem box12415_14_gram21_run0_eq : (box12415_14_gram3_right.bind (run row12415Orientation.signs 3 0x875353878753)) = box12415_14_gram21_run0 := by decide +kernel

private theorem box12415_14_gram21_run : box12415_14_gram3_right.bind (run row12415Orientation.signs 3 0x875353878753) = box12415_14_gram21_run0 :=
  box12415_14_gram21_run0_eq

def box12415_14_gram21 : Tree 12 := .close 3 0x875353878753
private theorem box12415_14_gram21_checked : box12415_14_gram21.checkToFrom row12415Orientation.signs (fun _ => false) box12415_14_gram3_right = true :=
  Tree.checkToFrom_close_eq box12415_14_gram21_run (by decide +kernel)

def box12415_14_gram3 : Tree 12 := .split 8 0x96bab4a9ba94b4a9ba64b4a9ba94ba64 3 5 (-70507210131312) box12415_14_gram4 box12415_14_gram21
private theorem box12415_14_gram3_checked : box12415_14_gram3.checkToFrom row12415Orientation.signs (fun _ => false) box12415_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box12415_14_gram3_run box12415_14_gram3_left_eq box12415_14_gram3_right_eq box12415_14_gram4_checked box12415_14_gram21_checked

private theorem box12415_14_gram22_run : box12415_14_gram2_right.bind (run row12415Orientation.signs 0 0x0) = box12415_14_gram2_right :=
  run_from_zero row12415Orientation.signs 0 box12415_14_gram2_right

private def box12415_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_14_gram2_right 0 0 3 5 (-68179961503912) false).map Grid.toRows)
private def box12415_14_gram22_left : Option (Grid 12) := box12415_14_gram22_leftRows.map Grid.ofRows
private theorem box12415_14_gram22_left_eq : splitChild? row12415Orientation.signs box12415_14_gram2_right 0 0 3 5 (-68179961503912) false = box12415_14_gram22_left := by decide +kernel

private def box12415_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_14_gram2_right 0 0 3 5 (-68179961503912) true).map Grid.toRows)
private def box12415_14_gram22_right : Option (Grid 12) := box12415_14_gram22_rightRows.map Grid.ofRows
private theorem box12415_14_gram22_right_eq : splitChild? row12415Orientation.signs box12415_14_gram2_right 0 0 3 5 (-68179961503912) true = box12415_14_gram22_right := by decide +kernel

private def box12415_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_14_gram22_left.bind (run row12415Orientation.signs 2 0x31202153))).map Grid.toRows)
private def box12415_14_gram23_run0 : Option (Grid 12) := box12415_14_gram23_run0Rows.map Grid.ofRows
private theorem box12415_14_gram23_run0_eq : (box12415_14_gram22_left.bind (run row12415Orientation.signs 2 0x31202153)) = box12415_14_gram23_run0 := by decide +kernel

private theorem box12415_14_gram23_run : box12415_14_gram22_left.bind (run row12415Orientation.signs 2 0x31202153) = box12415_14_gram23_run0 :=
  box12415_14_gram23_run0_eq

def box12415_14_gram23 : Tree 12 := .close 2 0x31202153
private theorem box12415_14_gram23_checked : box12415_14_gram23.checkToFrom row12415Orientation.signs (fun _ => false) box12415_14_gram22_left = true :=
  Tree.checkToFrom_close_eq box12415_14_gram23_run (by decide +kernel)

private def box12415_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_14_gram22_right.bind (run row12415Orientation.signs 2 0x53878753))).map Grid.toRows)
private def box12415_14_gram24_run0 : Option (Grid 12) := box12415_14_gram24_run0Rows.map Grid.ofRows
private theorem box12415_14_gram24_run0_eq : (box12415_14_gram22_right.bind (run row12415Orientation.signs 2 0x53878753)) = box12415_14_gram24_run0 := by decide +kernel

private theorem box12415_14_gram24_run : box12415_14_gram22_right.bind (run row12415Orientation.signs 2 0x53878753) = box12415_14_gram24_run0 :=
  box12415_14_gram24_run0_eq

def box12415_14_gram24 : Tree 12 := .close 2 0x53878753
private theorem box12415_14_gram24_checked : box12415_14_gram24.checkToFrom row12415Orientation.signs (fun _ => false) box12415_14_gram22_right = true :=
  Tree.checkToFrom_close_eq box12415_14_gram24_run (by decide +kernel)

def box12415_14_gram22 : Tree 12 := .split 0 0x0 3 5 (-68179961503912) box12415_14_gram23 box12415_14_gram24
private theorem box12415_14_gram22_checked : box12415_14_gram22.checkToFrom row12415Orientation.signs (fun _ => false) box12415_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box12415_14_gram22_run box12415_14_gram22_left_eq box12415_14_gram22_right_eq box12415_14_gram23_checked box12415_14_gram24_checked

def box12415_14_gram2 : Tree 12 := .split 27 0xb4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba64b4a9 1 5 (115860414218537) box12415_14_gram3 box12415_14_gram22
private theorem box12415_14_gram2_checked : box12415_14_gram2.checkToFrom row12415Orientation.signs (fun _ => false) box12415_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box12415_14_gram2_run box12415_14_gram2_left_eq box12415_14_gram2_right_eq box12415_14_gram3_checked box12415_14_gram22_checked

def box12415_14_gram0 : Tree 12 := .split 4 0x327061a4a3726372 3 5 (-112236058003914) box12415_14_gram1 box12415_14_gram2
private theorem box12415_14_gram0_checked : box12415_14_gram0.checkToFrom row12415Orientation.signs (fun _ => false) box12415_14_start = true :=
  Tree.checkToFrom_split_eq box12415_14_gram0_run box12415_14_gram0_left_eq box12415_14_gram0_right_eq box12415_14_gram1_checked box12415_14_gram2_checked

def box12415_14 : CoherenceTree 12 := .box box12415_14_gram0

theorem box12415_14_checked : box12415_14.withAngles row12415Pattern row12415Orientation.signs row12415Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12415Pattern) (s := row12415Orientation.signs) (cuts := row12415Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box12415_14_gram0)
    box12415_14_start_eq box12415_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
