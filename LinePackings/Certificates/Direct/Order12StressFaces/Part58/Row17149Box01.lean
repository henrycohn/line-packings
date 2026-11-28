module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17149 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17149_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17149Pattern row17149Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box17149_1_start : Option (Grid 12) := box17149_1_startRows.map Grid.ofRows
private theorem box17149_1_start_eq : (some (angleStart row17149Pattern row17149Cuts (204157319045446, 204526754952379))) = box17149_1_start := by decide +kernel

private def box17149_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_1_start.bind (run row17149Orientation.signs 7 0x74a676a44021214074a6a0967642))).map Grid.toRows)
private def box17149_1_gram0_run0 : Option (Grid 12) := box17149_1_gram0_run0Rows.map Grid.ofRows
private theorem box17149_1_gram0_run0_eq : (box17149_1_start.bind (run row17149Orientation.signs 7 0x74a676a44021214074a6a0967642)) = box17149_1_gram0_run0 := by decide +kernel

private theorem box17149_1_gram0_run : box17149_1_start.bind (run row17149Orientation.signs 7 0x74a676a44021214074a6a0967642) = box17149_1_gram0_run0 :=
  box17149_1_gram0_run0_eq

private def box17149_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_1_gram0_run0 0 0 4 5 (109603744591009) false).map Grid.toRows)
private def box17149_1_gram0_left : Option (Grid 12) := box17149_1_gram0_leftRows.map Grid.ofRows
private theorem box17149_1_gram0_left_eq : splitChild? row17149Orientation.signs box17149_1_gram0_run0 0 0 4 5 (109603744591009) false = box17149_1_gram0_left := by decide +kernel

private def box17149_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_1_gram0_run0 0 0 4 5 (109603744591009) true).map Grid.toRows)
private def box17149_1_gram0_right : Option (Grid 12) := box17149_1_gram0_rightRows.map Grid.ofRows
private theorem box17149_1_gram0_right_eq : splitChild? row17149Orientation.signs box17149_1_gram0_run0 0 0 4 5 (109603744591009) true = box17149_1_gram0_right := by decide +kernel

private def box17149_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_1_gram0_left.bind (run row17149Orientation.signs 18 0x74a676a474a676a474a676a474a676a474a676a474a676a474a676a474a676a474a676a4))).map Grid.toRows)
private def box17149_1_gram1_run0 : Option (Grid 12) := box17149_1_gram1_run0Rows.map Grid.ofRows
private theorem box17149_1_gram1_run0_eq : (box17149_1_gram0_left.bind (run row17149Orientation.signs 18 0x74a676a474a676a474a676a474a676a474a676a474a676a474a676a474a676a474a676a4)) = box17149_1_gram1_run0 := by decide +kernel

private theorem box17149_1_gram1_run : box17149_1_gram0_left.bind (run row17149Orientation.signs 18 0x74a676a474a676a474a676a474a676a474a676a474a676a474a676a474a676a474a676a4) = box17149_1_gram1_run0 :=
  box17149_1_gram1_run0_eq

private def box17149_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_1_gram1_run0 0 0 5 6 (113583277094910) false).map Grid.toRows)
private def box17149_1_gram1_left : Option (Grid 12) := box17149_1_gram1_leftRows.map Grid.ofRows
private theorem box17149_1_gram1_left_eq : splitChild? row17149Orientation.signs box17149_1_gram1_run0 0 0 5 6 (113583277094910) false = box17149_1_gram1_left := by decide +kernel

private def box17149_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_1_gram1_run0 0 0 5 6 (113583277094910) true).map Grid.toRows)
private def box17149_1_gram1_right : Option (Grid 12) := box17149_1_gram1_rightRows.map Grid.ofRows
private theorem box17149_1_gram1_right_eq : splitChild? row17149Orientation.signs box17149_1_gram1_run0 0 0 5 6 (113583277094910) true = box17149_1_gram1_right := by decide +kernel

private def box17149_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_1_gram1_left.bind (run row17149Orientation.signs 23 0x2174714221407130742074a676a44072734270424031431074a6706576a44072329074a650969265706550627652))).map Grid.toRows)
private def box17149_1_gram2_run0 : Option (Grid 12) := box17149_1_gram2_run0Rows.map Grid.ofRows
private theorem box17149_1_gram2_run0_eq : (box17149_1_gram1_left.bind (run row17149Orientation.signs 23 0x2174714221407130742074a676a44072734270424031431074a6706576a44072329074a650969265706550627652)) = box17149_1_gram2_run0 := by decide +kernel

private theorem box17149_1_gram2_run : box17149_1_gram1_left.bind (run row17149Orientation.signs 23 0x2174714221407130742074a676a44072734270424031431074a6706576a44072329074a650969265706550627652) = box17149_1_gram2_run0 :=
  box17149_1_gram2_run0_eq

def box17149_1_gram2 : Tree 12 := .close 23 0x2174714221407130742074a676a44072734270424031431074a6706576a44072329074a650969265706550627652
private theorem box17149_1_gram2_checked : box17149_1_gram2.checkToFrom row17149Orientation.signs (fun _ => false) box17149_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box17149_1_gram2_run (by decide +kernel)

private def box17149_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_1_gram1_right.bind (run row17149Orientation.signs 3 0x76a474a676a4))).map Grid.toRows)
private def box17149_1_gram3_run0 : Option (Grid 12) := box17149_1_gram3_run0Rows.map Grid.ofRows
private theorem box17149_1_gram3_run0_eq : (box17149_1_gram1_right.bind (run row17149Orientation.signs 3 0x76a474a676a4)) = box17149_1_gram3_run0 := by decide +kernel

private theorem box17149_1_gram3_run : box17149_1_gram1_right.bind (run row17149Orientation.signs 3 0x76a474a676a4) = box17149_1_gram3_run0 :=
  box17149_1_gram3_run0_eq

private def box17149_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_1_gram3_run0 0 0 4 5 (62142239410324) false).map Grid.toRows)
private def box17149_1_gram3_left : Option (Grid 12) := box17149_1_gram3_leftRows.map Grid.ofRows
private theorem box17149_1_gram3_left_eq : splitChild? row17149Orientation.signs box17149_1_gram3_run0 0 0 4 5 (62142239410324) false = box17149_1_gram3_left := by decide +kernel

private def box17149_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_1_gram3_run0 0 0 4 5 (62142239410324) true).map Grid.toRows)
private def box17149_1_gram3_right : Option (Grid 12) := box17149_1_gram3_rightRows.map Grid.ofRows
private theorem box17149_1_gram3_right_eq : splitChild? row17149Orientation.signs box17149_1_gram3_run0 0 0 4 5 (62142239410324) true = box17149_1_gram3_right := by decide +kernel

private theorem box17149_1_gram4_run : box17149_1_gram3_left.bind (run row17149Orientation.signs 0 0x0) = box17149_1_gram3_left :=
  run_from_zero row17149Orientation.signs 0 box17149_1_gram3_left

private def box17149_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_1_gram3_left 0 0 5 6 (159055016023644) false).map Grid.toRows)
private def box17149_1_gram4_left : Option (Grid 12) := box17149_1_gram4_leftRows.map Grid.ofRows
private theorem box17149_1_gram4_left_eq : splitChild? row17149Orientation.signs box17149_1_gram3_left 0 0 5 6 (159055016023644) false = box17149_1_gram4_left := by decide +kernel

private def box17149_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_1_gram3_left 0 0 5 6 (159055016023644) true).map Grid.toRows)
private def box17149_1_gram4_right : Option (Grid 12) := box17149_1_gram4_rightRows.map Grid.ofRows
private theorem box17149_1_gram4_right_eq : splitChild? row17149Orientation.signs box17149_1_gram3_left 0 0 5 6 (159055016023644) true = box17149_1_gram4_right := by decide +kernel

private def box17149_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_1_gram4_left.bind (run row17149Orientation.signs 13 0x4021214040727054504240212140407270545042402121405096))).map Grid.toRows)
private def box17149_1_gram5_run0 : Option (Grid 12) := box17149_1_gram5_run0Rows.map Grid.ofRows
private theorem box17149_1_gram5_run0_eq : (box17149_1_gram4_left.bind (run row17149Orientation.signs 13 0x4021214040727054504240212140407270545042402121405096)) = box17149_1_gram5_run0 := by decide +kernel

private theorem box17149_1_gram5_run : box17149_1_gram4_left.bind (run row17149Orientation.signs 13 0x4021214040727054504240212140407270545042402121405096) = box17149_1_gram5_run0 :=
  box17149_1_gram5_run0_eq

private def box17149_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_1_gram5_run0 0 0 4 5 (38411486819982) false).map Grid.toRows)
private def box17149_1_gram5_left : Option (Grid 12) := box17149_1_gram5_leftRows.map Grid.ofRows
private theorem box17149_1_gram5_left_eq : splitChild? row17149Orientation.signs box17149_1_gram5_run0 0 0 4 5 (38411486819982) false = box17149_1_gram5_left := by decide +kernel

private def box17149_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_1_gram5_run0 0 0 4 5 (38411486819982) true).map Grid.toRows)
private def box17149_1_gram5_right : Option (Grid 12) := box17149_1_gram5_rightRows.map Grid.ofRows
private theorem box17149_1_gram5_right_eq : splitChild? row17149Orientation.signs box17149_1_gram5_run0 0 0 4 5 (38411486819982) true = box17149_1_gram5_right := by decide +kernel

private def box17149_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_1_gram5_left.bind (run row17149Orientation.signs 32 0x607576a460a45074a0647054a07260724072754270425042a281827140317650214071307420431074a6507676a4715440727542704250424031765071307420431074a676a4407273425142704250424031765074204310321074a670425042403176502140431070545042403143104072403143107054504240314310407270545042))).map Grid.toRows)
private def box17149_1_gram6_run0 : Option (Grid 12) := box17149_1_gram6_run0Rows.map Grid.ofRows
private theorem box17149_1_gram6_run0_eq : (box17149_1_gram5_left.bind (run row17149Orientation.signs 32 0x607576a460a45074a0647054a07260724072754270425042a281827140317650214071307420431074a6507676a4715440727542704250424031765071307420431074a676a4407273425142704250424031765074204310321074a670425042403176502140431070545042403143104072403143107054504240314310407270545042)) = box17149_1_gram6_run0 := by decide +kernel

private def box17149_1_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_1_gram6_run0.bind (run row17149Orientation.signs 32 0x607576a460a45074a0647054a07260724072754270425042a281827140317650214071307420431074a6507676a4715440727542704250424031765071307420431074a6))).map Grid.toRows)
private def box17149_1_gram6_run32 : Option (Grid 12) := box17149_1_gram6_run32Rows.map Grid.ofRows
private theorem box17149_1_gram6_run32_eq : (box17149_1_gram6_run0.bind (run row17149Orientation.signs 32 0x607576a460a45074a0647054a07260724072754270425042a281827140317650214071307420431074a6507676a4715440727542704250424031765071307420431074a6)) = box17149_1_gram6_run32 := by decide +kernel

private def box17149_1_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_1_gram6_run32.bind (run row17149Orientation.signs 2 0x607576a4))).map Grid.toRows)
private def box17149_1_gram6_run64 : Option (Grid 12) := box17149_1_gram6_run64Rows.map Grid.ofRows
private theorem box17149_1_gram6_run64_eq : (box17149_1_gram6_run32.bind (run row17149Orientation.signs 2 0x607576a4)) = box17149_1_gram6_run64 := by decide +kernel

private theorem box17149_1_gram6_run : box17149_1_gram5_left.bind (run row17149Orientation.signs 66 0x607576a460a45074a0647054a07260724072754270425042a281827140317650214071307420431074a6507676a4715440727542704250424031765071307420431074a676a4407273425142704250424031765074204310321074a670425042403176502140431070545042403143104072403143107054504240314310407270545042) = box17149_1_gram6_run64 :=
  run_from_eq row17149Orientation.signs 32 34 0x607576a460a45074a0647054a07260724072754270425042a281827140317650214071307420431074a6507676a4715440727542704250424031765071307420431074a676a4407273425142704250424031765074204310321074a670425042403176502140431070545042403143104072403143107054504240314310407270545042 box17149_1_gram6_run0_eq (run_from_eq row17149Orientation.signs 32 2 0x607576a460a45074a0647054a07260724072754270425042a281827140317650214071307420431074a6507676a4715440727542704250424031765071307420431074a6 box17149_1_gram6_run32_eq (box17149_1_gram6_run64_eq))

def box17149_1_gram6 : Tree 12 := .close 66 0x607576a460a45074a0647054a07260724072754270425042a281827140317650214071307420431074a6507676a4715440727542704250424031765071307420431074a676a4407273425142704250424031765074204310321074a670425042403176502140431070545042403143104072403143107054504240314310407270545042
private theorem box17149_1_gram6_checked : box17149_1_gram6.checkToFrom row17149Orientation.signs (fun _ => false) box17149_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box17149_1_gram6_run (by decide +kernel)

private def box17149_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_1_gram5_right.bind (run row17149Orientation.signs 1 0xb254))).map Grid.toRows)
private def box17149_1_gram7_run0 : Option (Grid 12) := box17149_1_gram7_run0Rows.map Grid.ofRows
private theorem box17149_1_gram7_run0_eq : (box17149_1_gram5_right.bind (run row17149Orientation.signs 1 0xb254)) = box17149_1_gram7_run0 := by decide +kernel

private theorem box17149_1_gram7_run : box17149_1_gram5_right.bind (run row17149Orientation.signs 1 0xb254) = box17149_1_gram7_run0 :=
  box17149_1_gram7_run0_eq

private def box17149_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_1_gram7_run0 0 0 5 6 (136319146559277) false).map Grid.toRows)
private def box17149_1_gram7_left : Option (Grid 12) := box17149_1_gram7_leftRows.map Grid.ofRows
private theorem box17149_1_gram7_left_eq : splitChild? row17149Orientation.signs box17149_1_gram7_run0 0 0 5 6 (136319146559277) false = box17149_1_gram7_left := by decide +kernel

private def box17149_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_1_gram7_run0 0 0 5 6 (136319146559277) true).map Grid.toRows)
private def box17149_1_gram7_right : Option (Grid 12) := box17149_1_gram7_rightRows.map Grid.ofRows
private theorem box17149_1_gram7_right_eq : splitChild? row17149Orientation.signs box17149_1_gram7_run0 0 0 5 6 (136319146559277) true = box17149_1_gram7_right := by decide +kernel

private def box17149_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_1_gram7_left.bind (run row17149Orientation.signs 32 0x74a57465a5b476a4ba627642a281a57182715140214071307420715451427042504240312140431070544072a5627342504240314310321074a6a27676a47054407250424031431074a6706576a471a4407274a670657652))).map Grid.toRows)
private def box17149_1_gram8_run0 : Option (Grid 12) := box17149_1_gram8_run0Rows.map Grid.ofRows
private theorem box17149_1_gram8_run0_eq : (box17149_1_gram7_left.bind (run row17149Orientation.signs 32 0x74a57465a5b476a4ba627642a281a57182715140214071307420715451427042504240312140431070544072a5627342504240314310321074a6a27676a47054407250424031431074a6706576a471a4407274a670657652)) = box17149_1_gram8_run0 := by decide +kernel

private def box17149_1_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_1_gram8_run0.bind (run row17149Orientation.signs 12 0x74a57465a5b476a4ba627642a281a5718271514021407130))).map Grid.toRows)
private def box17149_1_gram8_run32 : Option (Grid 12) := box17149_1_gram8_run32Rows.map Grid.ofRows
private theorem box17149_1_gram8_run32_eq : (box17149_1_gram8_run0.bind (run row17149Orientation.signs 12 0x74a57465a5b476a4ba627642a281a5718271514021407130)) = box17149_1_gram8_run32 := by decide +kernel

private theorem box17149_1_gram8_run : box17149_1_gram7_left.bind (run row17149Orientation.signs 44 0x74a57465a5b476a4ba627642a281a57182715140214071307420715451427042504240312140431070544072a5627342504240314310321074a6a27676a47054407250424031431074a6706576a471a4407274a670657652) = box17149_1_gram8_run32 :=
  run_from_eq row17149Orientation.signs 32 12 0x74a57465a5b476a4ba627642a281a57182715140214071307420715451427042504240312140431070544072a5627342504240314310321074a6a27676a47054407250424031431074a6706576a471a4407274a670657652 box17149_1_gram8_run0_eq (box17149_1_gram8_run32_eq)

def box17149_1_gram8 : Tree 12 := .close 44 0x74a57465a5b476a4ba627642a281a57182715140214071307420715451427042504240312140431070544072a5627342504240314310321074a6a27676a47054407250424031431074a6706576a471a4407274a670657652
private theorem box17149_1_gram8_checked : box17149_1_gram8.checkToFrom row17149Orientation.signs (fun _ => false) box17149_1_gram7_left = true :=
  Tree.checkToFrom_close_eq box17149_1_gram8_run (by decide +kernel)

private def box17149_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_1_gram7_right.bind (run row17149Orientation.signs 30 0x60a4a064a0724031a2604310a06470544072706260525042a04140314310509674a576a4a56260524052509674a5a254a5626052a29650969265a564))).map Grid.toRows)
private def box17149_1_gram9_run0 : Option (Grid 12) := box17149_1_gram9_run0Rows.map Grid.ofRows
private theorem box17149_1_gram9_run0_eq : (box17149_1_gram7_right.bind (run row17149Orientation.signs 30 0x60a4a064a0724031a2604310a06470544072706260525042a04140314310509674a576a4a56260524052509674a5a254a5626052a29650969265a564)) = box17149_1_gram9_run0 := by decide +kernel

private theorem box17149_1_gram9_run : box17149_1_gram7_right.bind (run row17149Orientation.signs 30 0x60a4a064a0724031a2604310a06470544072706260525042a04140314310509674a576a4a56260524052509674a5a254a5626052a29650969265a564) = box17149_1_gram9_run0 :=
  box17149_1_gram9_run0_eq

def box17149_1_gram9 : Tree 12 := .close 30 0x60a4a064a0724031a2604310a06470544072706260525042a04140314310509674a576a4a56260524052509674a5a254a5626052a29650969265a564
private theorem box17149_1_gram9_checked : box17149_1_gram9.checkToFrom row17149Orientation.signs (fun _ => false) box17149_1_gram7_right = true :=
  Tree.checkToFrom_close_eq box17149_1_gram9_run (by decide +kernel)

def box17149_1_gram7 : Tree 12 := .split 1 0xb254 5 6 (136319146559277) box17149_1_gram8 box17149_1_gram9
private theorem box17149_1_gram7_checked : box17149_1_gram7.checkToFrom row17149Orientation.signs (fun _ => false) box17149_1_gram5_right = true :=
  Tree.checkToFrom_split_eq box17149_1_gram7_run box17149_1_gram7_left_eq box17149_1_gram7_right_eq box17149_1_gram8_checked box17149_1_gram9_checked

def box17149_1_gram5 : Tree 12 := .split 13 0x4021214040727054504240212140407270545042402121405096 4 5 (38411486819982) box17149_1_gram6 box17149_1_gram7
private theorem box17149_1_gram5_checked : box17149_1_gram5.checkToFrom row17149Orientation.signs (fun _ => false) box17149_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box17149_1_gram5_run box17149_1_gram5_left_eq box17149_1_gram5_right_eq box17149_1_gram6_checked box17149_1_gram7_checked

private def box17149_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_1_gram4_right.bind (run row17149Orientation.signs 1 0x5096))).map Grid.toRows)
private def box17149_1_gram10_run0 : Option (Grid 12) := box17149_1_gram10_run0Rows.map Grid.ofRows
private theorem box17149_1_gram10_run0_eq : (box17149_1_gram4_right.bind (run row17149Orientation.signs 1 0x5096)) = box17149_1_gram10_run0 := by decide +kernel

private theorem box17149_1_gram10_run : box17149_1_gram4_right.bind (run row17149Orientation.signs 1 0x5096) = box17149_1_gram10_run0 :=
  box17149_1_gram10_run0_eq

private def box17149_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_1_gram10_run0 0 0 4 5 (38411486819982) false).map Grid.toRows)
private def box17149_1_gram10_left : Option (Grid 12) := box17149_1_gram10_leftRows.map Grid.ofRows
private theorem box17149_1_gram10_left_eq : splitChild? row17149Orientation.signs box17149_1_gram10_run0 0 0 4 5 (38411486819982) false = box17149_1_gram10_left := by decide +kernel

private def box17149_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_1_gram10_run0 0 0 4 5 (38411486819982) true).map Grid.toRows)
private def box17149_1_gram10_right : Option (Grid 12) := box17149_1_gram10_rightRows.map Grid.ofRows
private theorem box17149_1_gram10_right_eq : splitChild? row17149Orientation.signs box17149_1_gram10_run0 0 0 4 5 (38411486819982) true = box17149_1_gram10_right := by decide +kernel

private def box17149_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_1_gram10_left.bind (run row17149Orientation.signs 32 0x60a4a064a07260524052a28182714031214071304310509671547054605240527342514250424031214071305120431032105096705460524052504240314310509660525042403143104052))).map Grid.toRows)
private def box17149_1_gram11_run0 : Option (Grid 12) := box17149_1_gram11_run0Rows.map Grid.ofRows
private theorem box17149_1_gram11_run0_eq : (box17149_1_gram10_left.bind (run row17149Orientation.signs 32 0x60a4a064a07260524052a28182714031214071304310509671547054605240527342514250424031214071305120431032105096705460524052504240314310509660525042403143104052)) = box17149_1_gram11_run0 := by decide +kernel

private def box17149_1_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_1_gram11_run0.bind (run row17149Orientation.signs 6 0x60a4a064a07260524052a281))).map Grid.toRows)
private def box17149_1_gram11_run32 : Option (Grid 12) := box17149_1_gram11_run32Rows.map Grid.ofRows
private theorem box17149_1_gram11_run32_eq : (box17149_1_gram11_run0.bind (run row17149Orientation.signs 6 0x60a4a064a07260524052a281)) = box17149_1_gram11_run32 := by decide +kernel

private theorem box17149_1_gram11_run : box17149_1_gram10_left.bind (run row17149Orientation.signs 38 0x60a4a064a07260524052a28182714031214071304310509671547054605240527342514250424031214071305120431032105096705460524052504240314310509660525042403143104052) = box17149_1_gram11_run32 :=
  run_from_eq row17149Orientation.signs 32 6 0x60a4a064a07260524052a28182714031214071304310509671547054605240527342514250424031214071305120431032105096705460524052504240314310509660525042403143104052 box17149_1_gram11_run0_eq (box17149_1_gram11_run32_eq)

def box17149_1_gram11 : Tree 12 := .close 38 0x60a4a064a07260524052a28182714031214071304310509671547054605240527342514250424031214071305120431032105096705460524052504240314310509660525042403143104052
private theorem box17149_1_gram11_checked : box17149_1_gram11.checkToFrom row17149Orientation.signs (fun _ => false) box17149_1_gram10_left = true :=
  Tree.checkToFrom_close_eq box17149_1_gram11_run (by decide +kernel)

private def box17149_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_1_gram10_right.bind (run row17149Orientation.signs 9 0x7054504240212140a29650969265a5646542))).map Grid.toRows)
private def box17149_1_gram12_run0 : Option (Grid 12) := box17149_1_gram12_run0Rows.map Grid.ofRows
private theorem box17149_1_gram12_run0_eq : (box17149_1_gram10_right.bind (run row17149Orientation.signs 9 0x7054504240212140a29650969265a5646542)) = box17149_1_gram12_run0 := by decide +kernel

private theorem box17149_1_gram12_run : box17149_1_gram10_right.bind (run row17149Orientation.signs 9 0x7054504240212140a29650969265a5646542) = box17149_1_gram12_run0 :=
  box17149_1_gram12_run0_eq

private def box17149_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_1_gram12_run0 0 0 5 6 (178135799549400) false).map Grid.toRows)
private def box17149_1_gram12_left : Option (Grid 12) := box17149_1_gram12_leftRows.map Grid.ofRows
private theorem box17149_1_gram12_left_eq : splitChild? row17149Orientation.signs box17149_1_gram12_run0 0 0 5 6 (178135799549400) false = box17149_1_gram12_left := by decide +kernel

private def box17149_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_1_gram12_run0 0 0 5 6 (178135799549400) true).map Grid.toRows)
private def box17149_1_gram12_right : Option (Grid 12) := box17149_1_gram12_rightRows.map Grid.ofRows
private theorem box17149_1_gram12_right_eq : splitChild? row17149Orientation.signs box17149_1_gram12_run0 0 0 5 6 (178135799549400) true = box17149_1_gram12_right := by decide +kernel

private def box17149_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_1_gram12_left.bind (run row17149Orientation.signs 32 0x74307310431040a674a571a57054a072a5626052754273425142504240312140712051204310321040a6509674a571a4a094a264a2547054a072a562605240525042402121404296509674a5a29594659265a5626052))).map Grid.toRows)
private def box17149_1_gram13_run0 : Option (Grid 12) := box17149_1_gram13_run0Rows.map Grid.ofRows
private theorem box17149_1_gram13_run0_eq : (box17149_1_gram12_left.bind (run row17149Orientation.signs 32 0x74307310431040a674a571a57054a072a5626052754273425142504240312140712051204310321040a6509674a571a4a094a264a2547054a072a562605240525042402121404296509674a5a29594659265a5626052)) = box17149_1_gram13_run0 := by decide +kernel

private def box17149_1_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_1_gram13_run0.bind (run row17149Orientation.signs 11 0x74307310431040a674a571a57054a072a56260527542))).map Grid.toRows)
private def box17149_1_gram13_run32 : Option (Grid 12) := box17149_1_gram13_run32Rows.map Grid.ofRows
private theorem box17149_1_gram13_run32_eq : (box17149_1_gram13_run0.bind (run row17149Orientation.signs 11 0x74307310431040a674a571a57054a072a56260527542)) = box17149_1_gram13_run32 := by decide +kernel

private theorem box17149_1_gram13_run : box17149_1_gram12_left.bind (run row17149Orientation.signs 43 0x74307310431040a674a571a57054a072a5626052754273425142504240312140712051204310321040a6509674a571a4a094a264a2547054a072a562605240525042402121404296509674a5a29594659265a5626052) = box17149_1_gram13_run32 :=
  run_from_eq row17149Orientation.signs 32 11 0x74307310431040a674a571a57054a072a5626052754273425142504240312140712051204310321040a6509674a571a4a094a264a2547054a072a562605240525042402121404296509674a5a29594659265a5626052 box17149_1_gram13_run0_eq (box17149_1_gram13_run32_eq)

def box17149_1_gram13 : Tree 12 := .close 43 0x74307310431040a674a571a57054a072a5626052754273425142504240312140712051204310321040a6509674a571a4a094a264a2547054a072a562605240525042402121404296509674a5a29594659265a5626052
private theorem box17149_1_gram13_checked : box17149_1_gram13.checkToFrom row17149Orientation.signs (fun _ => false) box17149_1_gram12_left = true :=
  Tree.checkToFrom_close_eq box17149_1_gram13_run (by decide +kernel)

private def box17149_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_1_gram12_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_1_gram14_run0 : Option (Grid 12) := box17149_1_gram14_run0Rows.map Grid.ofRows
private theorem box17149_1_gram14_run0_eq : (box17149_1_gram12_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_1_gram14_run0 := by decide +kernel

private theorem box17149_1_gram14_run : box17149_1_gram12_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_1_gram14_run0 :=
  box17149_1_gram14_run0_eq

def box17149_1_gram14 : Tree 12 := .close 1 0x6054
private theorem box17149_1_gram14_checked : box17149_1_gram14.checkToFrom row17149Orientation.signs (fun _ => false) box17149_1_gram12_right = true :=
  Tree.checkToFrom_close_eq box17149_1_gram14_run (by decide +kernel)

def box17149_1_gram12 : Tree 12 := .split 9 0x7054504240212140a29650969265a5646542 5 6 (178135799549400) box17149_1_gram13 box17149_1_gram14
private theorem box17149_1_gram12_checked : box17149_1_gram12.checkToFrom row17149Orientation.signs (fun _ => false) box17149_1_gram10_right = true :=
  Tree.checkToFrom_split_eq box17149_1_gram12_run box17149_1_gram12_left_eq box17149_1_gram12_right_eq box17149_1_gram13_checked box17149_1_gram14_checked

def box17149_1_gram10 : Tree 12 := .split 1 0x5096 4 5 (38411486819982) box17149_1_gram11 box17149_1_gram12
private theorem box17149_1_gram10_checked : box17149_1_gram10.checkToFrom row17149Orientation.signs (fun _ => false) box17149_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box17149_1_gram10_run box17149_1_gram10_left_eq box17149_1_gram10_right_eq box17149_1_gram11_checked box17149_1_gram12_checked

def box17149_1_gram4 : Tree 12 := .split 0 0x0 5 6 (159055016023644) box17149_1_gram5 box17149_1_gram10
private theorem box17149_1_gram4_checked : box17149_1_gram4.checkToFrom row17149Orientation.signs (fun _ => false) box17149_1_gram3_left = true :=
  Tree.checkToFrom_split_eq box17149_1_gram4_run box17149_1_gram4_left_eq box17149_1_gram4_right_eq box17149_1_gram5_checked box17149_1_gram10_checked

private def box17149_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_1_gram3_right.bind (run row17149Orientation.signs 2 0x50966542))).map Grid.toRows)
private def box17149_1_gram15_run0 : Option (Grid 12) := box17149_1_gram15_run0Rows.map Grid.ofRows
private theorem box17149_1_gram15_run0_eq : (box17149_1_gram3_right.bind (run row17149Orientation.signs 2 0x50966542)) = box17149_1_gram15_run0 := by decide +kernel

private theorem box17149_1_gram15_run : box17149_1_gram3_right.bind (run row17149Orientation.signs 2 0x50966542) = box17149_1_gram15_run0 :=
  box17149_1_gram15_run0_eq

private def box17149_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_1_gram15_run0 0 0 5 6 (146730503766298) false).map Grid.toRows)
private def box17149_1_gram15_left : Option (Grid 12) := box17149_1_gram15_leftRows.map Grid.ofRows
private theorem box17149_1_gram15_left_eq : splitChild? row17149Orientation.signs box17149_1_gram15_run0 0 0 5 6 (146730503766298) false = box17149_1_gram15_left := by decide +kernel

private def box17149_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_1_gram15_run0 0 0 5 6 (146730503766298) true).map Grid.toRows)
private def box17149_1_gram15_right : Option (Grid 12) := box17149_1_gram15_rightRows.map Grid.ofRows
private theorem box17149_1_gram15_right_eq : splitChild? row17149Orientation.signs box17149_1_gram15_run0 0 0 5 6 (146730503766298) true = box17149_1_gram15_right := by decide +kernel

private def box17149_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_1_gram15_left.bind (run row17149Orientation.signs 1 0x9265))).map Grid.toRows)
private def box17149_1_gram16_run0 : Option (Grid 12) := box17149_1_gram16_run0Rows.map Grid.ofRows
private theorem box17149_1_gram16_run0_eq : (box17149_1_gram15_left.bind (run row17149Orientation.signs 1 0x9265)) = box17149_1_gram16_run0 := by decide +kernel

private theorem box17149_1_gram16_run : box17149_1_gram15_left.bind (run row17149Orientation.signs 1 0x9265) = box17149_1_gram16_run0 :=
  box17149_1_gram16_run0_eq

private def box17149_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_1_gram16_run0 0 0 4 5 (85872992000666) false).map Grid.toRows)
private def box17149_1_gram16_left : Option (Grid 12) := box17149_1_gram16_leftRows.map Grid.ofRows
private theorem box17149_1_gram16_left_eq : splitChild? row17149Orientation.signs box17149_1_gram16_run0 0 0 4 5 (85872992000666) false = box17149_1_gram16_left := by decide +kernel

private def box17149_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_1_gram16_run0 0 0 4 5 (85872992000666) true).map Grid.toRows)
private def box17149_1_gram16_right : Option (Grid 12) := box17149_1_gram16_rightRows.map Grid.ofRows
private theorem box17149_1_gram16_right_eq : splitChild? row17149Orientation.signs box17149_1_gram16_run0 0 0 4 5 (85872992000666) true = box17149_1_gram16_right := by decide +kernel

private theorem box17149_1_gram17_run : box17149_1_gram16_left.bind (run row17149Orientation.signs 0 0x0) = box17149_1_gram16_left :=
  run_from_zero row17149Orientation.signs 0 box17149_1_gram16_left

private def box17149_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_1_gram16_left 0 0 5 6 (130156890430604) false).map Grid.toRows)
private def box17149_1_gram17_left : Option (Grid 12) := box17149_1_gram17_leftRows.map Grid.ofRows
private theorem box17149_1_gram17_left_eq : splitChild? row17149Orientation.signs box17149_1_gram16_left 0 0 5 6 (130156890430604) false = box17149_1_gram17_left := by decide +kernel

private def box17149_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_1_gram16_left 0 0 5 6 (130156890430604) true).map Grid.toRows)
private def box17149_1_gram17_right : Option (Grid 12) := box17149_1_gram17_rightRows.map Grid.ofRows
private theorem box17149_1_gram17_right_eq : splitChild? row17149Orientation.signs box17149_1_gram16_left 0 0 5 6 (130156890430604) true = box17149_1_gram17_right := by decide +kernel

private def box17149_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_1_gram17_left.bind (run row17149Orientation.signs 32 0x9076976576a497439742734294307420431074a676a432744072734240319460431074a676a4705440724031431074a6706576a44072329074a65096926570657652))).map Grid.toRows)
private def box17149_1_gram18_run0 : Option (Grid 12) := box17149_1_gram18_run0Rows.map Grid.ofRows
private theorem box17149_1_gram18_run0_eq : (box17149_1_gram17_left.bind (run row17149Orientation.signs 32 0x9076976576a497439742734294307420431074a676a432744072734240319460431074a676a4705440724031431074a6706576a44072329074a65096926570657652)) = box17149_1_gram18_run0 := by decide +kernel

private def box17149_1_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_1_gram18_run0.bind (run row17149Orientation.signs 1 0x9076))).map Grid.toRows)
private def box17149_1_gram18_run32 : Option (Grid 12) := box17149_1_gram18_run32Rows.map Grid.ofRows
private theorem box17149_1_gram18_run32_eq : (box17149_1_gram18_run0.bind (run row17149Orientation.signs 1 0x9076)) = box17149_1_gram18_run32 := by decide +kernel

private theorem box17149_1_gram18_run : box17149_1_gram17_left.bind (run row17149Orientation.signs 33 0x9076976576a497439742734294307420431074a676a432744072734240319460431074a676a4705440724031431074a6706576a44072329074a65096926570657652) = box17149_1_gram18_run32 :=
  run_from_eq row17149Orientation.signs 32 1 0x9076976576a497439742734294307420431074a676a432744072734240319460431074a676a4705440724031431074a6706576a44072329074a65096926570657652 box17149_1_gram18_run0_eq (box17149_1_gram18_run32_eq)

def box17149_1_gram18 : Tree 12 := .close 33 0x9076976576a497439742734294307420431074a676a432744072734240319460431074a676a4705440724031431074a6706576a44072329074a65096926570657652
private theorem box17149_1_gram18_checked : box17149_1_gram18.checkToFrom row17149Orientation.signs (fun _ => false) box17149_1_gram17_left = true :=
  Tree.checkToFrom_close_eq box17149_1_gram18_run (by decide +kernel)

private def box17149_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_1_gram17_right.bind (run row17149Orientation.signs 32 0x90767695976576a460a4a06497439043a072407240319460a26074207310431074a571a5a5b4a0647054a0724072ba62a56260527342514250424031214071204310321051a940a6509697a574a5a5b471a4a094a2547054a0724072ba62a5626052509674a5b254a2547054a562605251424021214042965096a29594659265a564))).map Grid.toRows)
private def box17149_1_gram19_run0 : Option (Grid 12) := box17149_1_gram19_run0Rows.map Grid.ofRows
private theorem box17149_1_gram19_run0_eq : (box17149_1_gram17_right.bind (run row17149Orientation.signs 32 0x90767695976576a460a4a06497439043a072407240319460a26074207310431074a571a5a5b4a0647054a0724072ba62a56260527342514250424031214071204310321051a940a6509697a574a5a5b471a4a094a2547054a0724072ba62a5626052509674a5b254a2547054a562605251424021214042965096a29594659265a564)) = box17149_1_gram19_run0 := by decide +kernel

private def box17149_1_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_1_gram19_run0.bind (run row17149Orientation.signs 32 0x90767695976576a460a4a06497439043a072407240319460a26074207310431074a571a5a5b4a0647054a0724072ba62a56260527342514250424031214071204310))).map Grid.toRows)
private def box17149_1_gram19_run32 : Option (Grid 12) := box17149_1_gram19_run32Rows.map Grid.ofRows
private theorem box17149_1_gram19_run32_eq : (box17149_1_gram19_run0.bind (run row17149Orientation.signs 32 0x90767695976576a460a4a06497439043a072407240319460a26074207310431074a571a5a5b4a0647054a0724072ba62a56260527342514250424031214071204310)) = box17149_1_gram19_run32 := by decide +kernel

private def box17149_1_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_1_gram19_run32.bind (run row17149Orientation.signs 1 0x9076))).map Grid.toRows)
private def box17149_1_gram19_run64 : Option (Grid 12) := box17149_1_gram19_run64Rows.map Grid.ofRows
private theorem box17149_1_gram19_run64_eq : (box17149_1_gram19_run32.bind (run row17149Orientation.signs 1 0x9076)) = box17149_1_gram19_run64 := by decide +kernel

private theorem box17149_1_gram19_run : box17149_1_gram17_right.bind (run row17149Orientation.signs 65 0x90767695976576a460a4a06497439043a072407240319460a26074207310431074a571a5a5b4a0647054a0724072ba62a56260527342514250424031214071204310321051a940a6509697a574a5a5b471a4a094a2547054a0724072ba62a5626052509674a5b254a2547054a562605251424021214042965096a29594659265a564) = box17149_1_gram19_run64 :=
  run_from_eq row17149Orientation.signs 32 33 0x90767695976576a460a4a06497439043a072407240319460a26074207310431074a571a5a5b4a0647054a0724072ba62a56260527342514250424031214071204310321051a940a6509697a574a5a5b471a4a094a2547054a0724072ba62a5626052509674a5b254a2547054a562605251424021214042965096a29594659265a564 box17149_1_gram19_run0_eq (run_from_eq row17149Orientation.signs 32 1 0x90767695976576a460a4a06497439043a072407240319460a26074207310431074a571a5a5b4a0647054a0724072ba62a56260527342514250424031214071204310 box17149_1_gram19_run32_eq (box17149_1_gram19_run64_eq))

def box17149_1_gram19 : Tree 12 := .close 65 0x90767695976576a460a4a06497439043a072407240319460a26074207310431074a571a5a5b4a0647054a0724072ba62a56260527342514250424031214071204310321051a940a6509697a574a5a5b471a4a094a2547054a0724072ba62a5626052509674a5b254a2547054a562605251424021214042965096a29594659265a564
private theorem box17149_1_gram19_checked : box17149_1_gram19.checkToFrom row17149Orientation.signs (fun _ => false) box17149_1_gram17_right = true :=
  Tree.checkToFrom_close_eq box17149_1_gram19_run (by decide +kernel)

def box17149_1_gram17 : Tree 12 := .split 0 0x0 5 6 (130156890430604) box17149_1_gram18 box17149_1_gram19
private theorem box17149_1_gram17_checked : box17149_1_gram17.checkToFrom row17149Orientation.signs (fun _ => false) box17149_1_gram16_left = true :=
  Tree.checkToFrom_split_eq box17149_1_gram17_run box17149_1_gram17_left_eq box17149_1_gram17_right_eq box17149_1_gram18_checked box17149_1_gram19_checked

private def box17149_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_1_gram16_right.bind (run row17149Orientation.signs 32 0x867585b476a4857484b2867275628642764284328271214074207120431082a774a6a27671a576a4327471547043407276427342514240312140742043107054407240314310321074a5a5b470544072ba62a5624031ba602140431071a4a294a094b0647054a0724072b04240319460431074a570544072a56240314310a29470544072403194604310705440724021214074a57054a56274a5a294a5629465a294a564b2549452))).map Grid.toRows)
private def box17149_1_gram20_run0 : Option (Grid 12) := box17149_1_gram20_run0Rows.map Grid.ofRows
private theorem box17149_1_gram20_run0_eq : (box17149_1_gram16_right.bind (run row17149Orientation.signs 32 0x867585b476a4857484b2867275628642764284328271214074207120431082a774a6a27671a576a4327471547043407276427342514240312140742043107054407240314310321074a5a5b470544072ba62a5624031ba602140431071a4a294a094b0647054a0724072b04240319460431074a570544072a56240314310a29470544072403194604310705440724021214074a57054a56274a5a294a5629465a294a564b2549452)) = box17149_1_gram20_run0 := by decide +kernel

private def box17149_1_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_1_gram20_run0.bind (run row17149Orientation.signs 32 0x867585b476a4857484b2867275628642764284328271214074207120431082a774a6a27671a576a4327471547043407276427342514240312140742043107054407240314310321074a5a5b470544072ba62a5624031ba602140431071a4a294a094b0647054a072))).map Grid.toRows)
private def box17149_1_gram20_run32 : Option (Grid 12) := box17149_1_gram20_run32Rows.map Grid.ofRows
private theorem box17149_1_gram20_run32_eq : (box17149_1_gram20_run0.bind (run row17149Orientation.signs 32 0x867585b476a4857484b2867275628642764284328271214074207120431082a774a6a27671a576a4327471547043407276427342514240312140742043107054407240314310321074a5a5b470544072ba62a5624031ba602140431071a4a294a094b0647054a072)) = box17149_1_gram20_run32 := by decide +kernel

private def box17149_1_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_1_gram20_run32.bind (run row17149Orientation.signs 20 0x867585b476a4857484b2867275628642764284328271214074207120431082a774a6a27671a576a4))).map Grid.toRows)
private def box17149_1_gram20_run64 : Option (Grid 12) := box17149_1_gram20_run64Rows.map Grid.ofRows
private theorem box17149_1_gram20_run64_eq : (box17149_1_gram20_run32.bind (run row17149Orientation.signs 20 0x867585b476a4857484b2867275628642764284328271214074207120431082a774a6a27671a576a4)) = box17149_1_gram20_run64 := by decide +kernel

private theorem box17149_1_gram20_run : box17149_1_gram16_right.bind (run row17149Orientation.signs 84 0x867585b476a4857484b2867275628642764284328271214074207120431082a774a6a27671a576a4327471547043407276427342514240312140742043107054407240314310321074a5a5b470544072ba62a5624031ba602140431071a4a294a094b0647054a0724072b04240319460431074a570544072a56240314310a29470544072403194604310705440724021214074a57054a56274a5a294a5629465a294a564b2549452) = box17149_1_gram20_run64 :=
  run_from_eq row17149Orientation.signs 32 52 0x867585b476a4857484b2867275628642764284328271214074207120431082a774a6a27671a576a4327471547043407276427342514240312140742043107054407240314310321074a5a5b470544072ba62a5624031ba602140431071a4a294a094b0647054a0724072b04240319460431074a570544072a56240314310a29470544072403194604310705440724021214074a57054a56274a5a294a5629465a294a564b2549452 box17149_1_gram20_run0_eq (run_from_eq row17149Orientation.signs 32 20 0x867585b476a4857484b2867275628642764284328271214074207120431082a774a6a27671a576a4327471547043407276427342514240312140742043107054407240314310321074a5a5b470544072ba62a5624031ba602140431071a4a294a094b0647054a072 box17149_1_gram20_run32_eq (box17149_1_gram20_run64_eq))

def box17149_1_gram20 : Tree 12 := .close 84 0x867585b476a4857484b2867275628642764284328271214074207120431082a774a6a27671a576a4327471547043407276427342514240312140742043107054407240314310321074a5a5b470544072ba62a5624031ba602140431071a4a294a094b0647054a0724072b04240319460431074a570544072a56240314310a29470544072403194604310705440724021214074a57054a56274a5a294a5629465a294a564b2549452
private theorem box17149_1_gram20_checked : box17149_1_gram20.checkToFrom row17149Orientation.signs (fun _ => false) box17149_1_gram16_right = true :=
  Tree.checkToFrom_close_eq box17149_1_gram20_run (by decide +kernel)

def box17149_1_gram16 : Tree 12 := .split 1 0x9265 4 5 (85872992000666) box17149_1_gram17 box17149_1_gram20
private theorem box17149_1_gram16_checked : box17149_1_gram16.checkToFrom row17149Orientation.signs (fun _ => false) box17149_1_gram15_left = true :=
  Tree.checkToFrom_split_eq box17149_1_gram16_run box17149_1_gram16_left_eq box17149_1_gram16_right_eq box17149_1_gram17_checked box17149_1_gram20_checked

private def box17149_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_1_gram15_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_1_gram21_run0 : Option (Grid 12) := box17149_1_gram21_run0Rows.map Grid.ofRows
private theorem box17149_1_gram21_run0_eq : (box17149_1_gram15_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_1_gram21_run0 := by decide +kernel

private theorem box17149_1_gram21_run : box17149_1_gram15_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_1_gram21_run0 :=
  box17149_1_gram21_run0_eq

def box17149_1_gram21 : Tree 12 := .close 1 0x6054
private theorem box17149_1_gram21_checked : box17149_1_gram21.checkToFrom row17149Orientation.signs (fun _ => false) box17149_1_gram15_right = true :=
  Tree.checkToFrom_close_eq box17149_1_gram21_run (by decide +kernel)

def box17149_1_gram15 : Tree 12 := .split 2 0x50966542 5 6 (146730503766298) box17149_1_gram16 box17149_1_gram21
private theorem box17149_1_gram15_checked : box17149_1_gram15.checkToFrom row17149Orientation.signs (fun _ => false) box17149_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box17149_1_gram15_run box17149_1_gram15_left_eq box17149_1_gram15_right_eq box17149_1_gram16_checked box17149_1_gram21_checked

def box17149_1_gram3 : Tree 12 := .split 3 0x76a474a676a4 4 5 (62142239410324) box17149_1_gram4 box17149_1_gram15
private theorem box17149_1_gram3_checked : box17149_1_gram3.checkToFrom row17149Orientation.signs (fun _ => false) box17149_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box17149_1_gram3_run box17149_1_gram3_left_eq box17149_1_gram3_right_eq box17149_1_gram4_checked box17149_1_gram15_checked

def box17149_1_gram1 : Tree 12 := .split 18 0x74a676a474a676a474a676a474a676a474a676a474a676a474a676a474a676a474a676a4 5 6 (113583277094910) box17149_1_gram2 box17149_1_gram3
private theorem box17149_1_gram1_checked : box17149_1_gram1.checkToFrom row17149Orientation.signs (fun _ => false) box17149_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box17149_1_gram1_run box17149_1_gram1_left_eq box17149_1_gram1_right_eq box17149_1_gram2_checked box17149_1_gram3_checked

private def box17149_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_1_gram0_right.bind (run row17149Orientation.signs 25 0x7240742074a676a4407270424031431074a6706576a44072659074a65096706576a47642654274a642b576a4765265425042))).map Grid.toRows)
private def box17149_1_gram22_run0 : Option (Grid 12) := box17149_1_gram22_run0Rows.map Grid.ofRows
private theorem box17149_1_gram22_run0_eq : (box17149_1_gram0_right.bind (run row17149Orientation.signs 25 0x7240742074a676a4407270424031431074a6706576a44072659074a65096706576a47642654274a642b576a4765265425042)) = box17149_1_gram22_run0 := by decide +kernel

private theorem box17149_1_gram22_run : box17149_1_gram0_right.bind (run row17149Orientation.signs 25 0x7240742074a676a4407270424031431074a6706576a44072659074a65096706576a47642654274a642b576a4765265425042) = box17149_1_gram22_run0 :=
  box17149_1_gram22_run0_eq

def box17149_1_gram22 : Tree 12 := .close 25 0x7240742074a676a4407270424031431074a6706576a44072659074a65096706576a47642654274a642b576a4765265425042
private theorem box17149_1_gram22_checked : box17149_1_gram22.checkToFrom row17149Orientation.signs (fun _ => false) box17149_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box17149_1_gram22_run (by decide +kernel)

def box17149_1_gram0 : Tree 12 := .split 7 0x74a676a44021214074a6a0967642 4 5 (109603744591009) box17149_1_gram1 box17149_1_gram22
private theorem box17149_1_gram0_checked : box17149_1_gram0.checkToFrom row17149Orientation.signs (fun _ => false) box17149_1_start = true :=
  Tree.checkToFrom_split_eq box17149_1_gram0_run box17149_1_gram0_left_eq box17149_1_gram0_right_eq box17149_1_gram1_checked box17149_1_gram22_checked

def box17149_1 : CoherenceTree 12 := .box box17149_1_gram0

theorem box17149_1_checked : box17149_1.withAngles row17149Pattern row17149Orientation.signs row17149Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17149Pattern) (s := row17149Orientation.signs) (cuts := row17149Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box17149_1_gram0)
    box17149_1_start_eq box17149_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
