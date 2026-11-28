module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13233Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13233Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13233 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13233_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13233Pattern row13233Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box13233_4_start : Option (Grid 12) := box13233_4_startRows.map Grid.ofRows
private theorem box13233_4_start_eq : (some (angleStart row13233Pattern row13233Cuts (205265626766245, 205635062673177))) = box13233_4_start := by decide +kernel

private def box13233_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_4_start.bind (run row13233Orientation.signs 15 0xb0412130321051b4b74121303210b1a7a971b74121303210b19491742130))).map Grid.toRows)
private def box13233_4_gram0_run0 : Option (Grid 12) := box13233_4_gram0_run0Rows.map Grid.ofRows
private theorem box13233_4_gram0_run0_eq : (box13233_4_start.bind (run row13233Orientation.signs 15 0xb0412130321051b4b74121303210b1a7a971b74121303210b19491742130)) = box13233_4_gram0_run0 := by decide +kernel

private theorem box13233_4_gram0_run : box13233_4_start.bind (run row13233Orientation.signs 15 0xb0412130321051b4b74121303210b1a7a971b74121303210b19491742130) = box13233_4_gram0_run0 :=
  box13233_4_gram0_run0_eq

private def box13233_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_4_gram0_run0 0 0 4 8 (111770001300543) false).map Grid.toRows)
private def box13233_4_gram0_left : Option (Grid 12) := box13233_4_gram0_leftRows.map Grid.ofRows
private theorem box13233_4_gram0_left_eq : splitChild? row13233Orientation.signs box13233_4_gram0_run0 0 0 4 8 (111770001300543) false = box13233_4_gram0_left := by decide +kernel

private def box13233_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_4_gram0_run0 0 0 4 8 (111770001300543) true).map Grid.toRows)
private def box13233_4_gram0_right : Option (Grid 12) := box13233_4_gram0_rightRows.map Grid.ofRows
private theorem box13233_4_gram0_right_eq : splitChild? row13233Orientation.signs box13233_4_gram0_run0 0 0 4 8 (111770001300543) true = box13233_4_gram0_right := by decide +kernel

private def box13233_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_4_gram0_left.bind (run row13233Orientation.signs 32 0x60b94387b9a4b7a4b0a490847084a974a07474838473807381437043a971a04140317130431043877084917474838473704390414031431043877483847340314310a89743877483847340314310438774838473403143104387847340314310438784734031431040314310403143104031431040314387))).map Grid.toRows)
private def box13233_4_gram1_run0 : Option (Grid 12) := box13233_4_gram1_run0Rows.map Grid.ofRows
private theorem box13233_4_gram1_run0_eq : (box13233_4_gram0_left.bind (run row13233Orientation.signs 32 0x60b94387b9a4b7a4b0a490847084a974a07474838473807381437043a971a04140317130431043877084917474838473704390414031431043877483847340314310a89743877483847340314310438774838473403143104387847340314310438784734031431040314310403143104031431040314387)) = box13233_4_gram1_run0 := by decide +kernel

private def box13233_4_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_4_gram1_run0.bind (run row13233Orientation.signs 28 0x60b94387b9a4b7a4b0a490847084a974a07474838473807381437043a971a041403171304310438770849174748384737043904140314310))).map Grid.toRows)
private def box13233_4_gram1_run32 : Option (Grid 12) := box13233_4_gram1_run32Rows.map Grid.ofRows
private theorem box13233_4_gram1_run32_eq : (box13233_4_gram1_run0.bind (run row13233Orientation.signs 28 0x60b94387b9a4b7a4b0a490847084a974a07474838473807381437043a971a041403171304310438770849174748384737043904140314310)) = box13233_4_gram1_run32 := by decide +kernel

private theorem box13233_4_gram1_run : box13233_4_gram0_left.bind (run row13233Orientation.signs 60 0x60b94387b9a4b7a4b0a490847084a974a07474838473807381437043a971a04140317130431043877084917474838473704390414031431043877483847340314310a89743877483847340314310438774838473403143104387847340314310438784734031431040314310403143104031431040314387) = box13233_4_gram1_run32 :=
  run_from_eq row13233Orientation.signs 32 28 0x60b94387b9a4b7a4b0a490847084a974a07474838473807381437043a971a04140317130431043877084917474838473704390414031431043877483847340314310a89743877483847340314310438774838473403143104387847340314310438784734031431040314310403143104031431040314387 box13233_4_gram1_run0_eq (box13233_4_gram1_run32_eq)

private def box13233_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_4_gram1_run32 0 0 8 10 (-48328294499989) false).map Grid.toRows)
private def box13233_4_gram1_left : Option (Grid 12) := box13233_4_gram1_leftRows.map Grid.ofRows
private theorem box13233_4_gram1_left_eq : splitChild? row13233Orientation.signs box13233_4_gram1_run32 0 0 8 10 (-48328294499989) false = box13233_4_gram1_left := by decide +kernel

private def box13233_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_4_gram1_run32 0 0 8 10 (-48328294499989) true).map Grid.toRows)
private def box13233_4_gram1_right : Option (Grid 12) := box13233_4_gram1_rightRows.map Grid.ofRows
private theorem box13233_4_gram1_right_eq : splitChild? row13233Orientation.signs box13233_4_gram1_run32 0 0 8 10 (-48328294499989) true = box13233_4_gram1_right := by decide +kernel

private def box13233_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_4_gram1_left.bind (run row13233Orientation.signs 5 0xa87474838473a8714310))).map Grid.toRows)
private def box13233_4_gram2_run0 : Option (Grid 12) := box13233_4_gram2_run0Rows.map Grid.ofRows
private theorem box13233_4_gram2_run0_eq : (box13233_4_gram1_left.bind (run row13233Orientation.signs 5 0xa87474838473a8714310)) = box13233_4_gram2_run0 := by decide +kernel

private theorem box13233_4_gram2_run : box13233_4_gram1_left.bind (run row13233Orientation.signs 5 0xa87474838473a8714310) = box13233_4_gram2_run0 :=
  box13233_4_gram2_run0_eq

def box13233_4_gram2 : Tree 12 := .close 5 0xa87474838473a8714310
private theorem box13233_4_gram2_checked : box13233_4_gram2.checkToFrom row13233Orientation.signs (fun _ => false) box13233_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box13233_4_gram2_run (by decide +kernel)

private def box13233_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_4_gram1_right.bind (run row13233Orientation.signs 11 0xa096a0b49084a974b074748384738073704340314310))).map Grid.toRows)
private def box13233_4_gram3_run0 : Option (Grid 12) := box13233_4_gram3_run0Rows.map Grid.ofRows
private theorem box13233_4_gram3_run0_eq : (box13233_4_gram1_right.bind (run row13233Orientation.signs 11 0xa096a0b49084a974b074748384738073704340314310)) = box13233_4_gram3_run0 := by decide +kernel

private theorem box13233_4_gram3_run : box13233_4_gram1_right.bind (run row13233Orientation.signs 11 0xa096a0b49084a974b074748384738073704340314310) = box13233_4_gram3_run0 :=
  box13233_4_gram3_run0_eq

def box13233_4_gram3 : Tree 12 := .close 11 0xa096a0b49084a974b074748384738073704340314310
private theorem box13233_4_gram3_checked : box13233_4_gram3.checkToFrom row13233Orientation.signs (fun _ => false) box13233_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box13233_4_gram3_run (by decide +kernel)

def box13233_4_gram1 : Tree 12 := .split 60 0x60b94387b9a4b7a4b0a490847084a974a07474838473807381437043a971a04140317130431043877084917474838473704390414031431043877483847340314310a89743877483847340314310438774838473403143104387847340314310438784734031431040314310403143104031431040314387 8 10 (-48328294499989) box13233_4_gram2 box13233_4_gram3
private theorem box13233_4_gram1_checked : box13233_4_gram1.checkToFrom row13233Orientation.signs (fun _ => false) box13233_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box13233_4_gram1_run box13233_4_gram1_left_eq box13233_4_gram1_right_eq box13233_4_gram2_checked box13233_4_gram3_checked

private def box13233_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_4_gram0_right.bind (run row13233Orientation.signs 5 0x84ba64a8548781a4a894))).map Grid.toRows)
private def box13233_4_gram4_run0 : Option (Grid 12) := box13233_4_gram4_run0Rows.map Grid.ofRows
private theorem box13233_4_gram4_run0_eq : (box13233_4_gram0_right.bind (run row13233Orientation.signs 5 0x84ba64a8548781a4a894)) = box13233_4_gram4_run0 := by decide +kernel

private theorem box13233_4_gram4_run : box13233_4_gram0_right.bind (run row13233Orientation.signs 5 0x84ba64a8548781a4a894) = box13233_4_gram4_run0 :=
  box13233_4_gram4_run0_eq

private def box13233_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_4_gram4_run0 0 0 8 10 (-68700865590452) false).map Grid.toRows)
private def box13233_4_gram4_left : Option (Grid 12) := box13233_4_gram4_leftRows.map Grid.ofRows
private theorem box13233_4_gram4_left_eq : splitChild? row13233Orientation.signs box13233_4_gram4_run0 0 0 8 10 (-68700865590452) false = box13233_4_gram4_left := by decide +kernel

private def box13233_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_4_gram4_run0 0 0 8 10 (-68700865590452) true).map Grid.toRows)
private def box13233_4_gram4_right : Option (Grid 12) := box13233_4_gram4_rightRows.map Grid.ofRows
private theorem box13233_4_gram4_right_eq : splitChild? row13233Orientation.signs box13233_4_gram4_run0 0 0 8 10 (-68700865590452) true = box13233_4_gram4_right := by decide +kernel

private def box13233_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_4_gram4_left.bind (run row13233Orientation.signs 9 0x843184ba43b8b3a8b8a7b3a781a7a387b8a4))).map Grid.toRows)
private def box13233_4_gram5_run0 : Option (Grid 12) := box13233_4_gram5_run0Rows.map Grid.ofRows
private theorem box13233_4_gram5_run0_eq : (box13233_4_gram4_left.bind (run row13233Orientation.signs 9 0x843184ba43b8b3a8b8a7b3a781a7a387b8a4)) = box13233_4_gram5_run0 := by decide +kernel

private theorem box13233_4_gram5_run : box13233_4_gram4_left.bind (run row13233Orientation.signs 9 0x843184ba43b8b3a8b8a7b3a781a7a387b8a4) = box13233_4_gram5_run0 :=
  box13233_4_gram5_run0_eq

def box13233_4_gram5 : Tree 12 := .close 9 0x843184ba43b8b3a8b8a7b3a781a7a387b8a4
private theorem box13233_4_gram5_checked : box13233_4_gram5.checkToFrom row13233Orientation.signs (fun _ => false) box13233_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box13233_4_gram5_run (by decide +kernel)

private def box13233_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_4_gram4_right.bind (run row13233Orientation.signs 2 0x84baa387))).map Grid.toRows)
private def box13233_4_gram6_run0 : Option (Grid 12) := box13233_4_gram6_run0Rows.map Grid.ofRows
private theorem box13233_4_gram6_run0_eq : (box13233_4_gram4_right.bind (run row13233Orientation.signs 2 0x84baa387)) = box13233_4_gram6_run0 := by decide +kernel

private theorem box13233_4_gram6_run : box13233_4_gram4_right.bind (run row13233Orientation.signs 2 0x84baa387) = box13233_4_gram6_run0 :=
  box13233_4_gram6_run0_eq

private def box13233_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_4_gram6_run0 0 0 4 8 (143918533367055) false).map Grid.toRows)
private def box13233_4_gram6_left : Option (Grid 12) := box13233_4_gram6_leftRows.map Grid.ofRows
private theorem box13233_4_gram6_left_eq : splitChild? row13233Orientation.signs box13233_4_gram6_run0 0 0 4 8 (143918533367055) false = box13233_4_gram6_left := by decide +kernel

private def box13233_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_4_gram6_run0 0 0 4 8 (143918533367055) true).map Grid.toRows)
private def box13233_4_gram6_right : Option (Grid 12) := box13233_4_gram6_rightRows.map Grid.ofRows
private theorem box13233_4_gram6_right_eq : splitChild? row13233Orientation.signs box13233_4_gram6_run0 0 0 4 8 (143918533367055) true = box13233_4_gram6_right := by decide +kernel

private def box13233_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_4_gram6_left.bind (run row13233Orientation.signs 1 0x8694))).map Grid.toRows)
private def box13233_4_gram7_run0 : Option (Grid 12) := box13233_4_gram7_run0Rows.map Grid.ofRows
private theorem box13233_4_gram7_run0_eq : (box13233_4_gram6_left.bind (run row13233Orientation.signs 1 0x8694)) = box13233_4_gram7_run0 := by decide +kernel

private theorem box13233_4_gram7_run : box13233_4_gram6_left.bind (run row13233Orientation.signs 1 0x8694) = box13233_4_gram7_run0 :=
  box13233_4_gram7_run0_eq

private def box13233_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_4_gram7_run0 0 0 8 10 (-43302902759181) false).map Grid.toRows)
private def box13233_4_gram7_left : Option (Grid 12) := box13233_4_gram7_leftRows.map Grid.ofRows
private theorem box13233_4_gram7_left_eq : splitChild? row13233Orientation.signs box13233_4_gram7_run0 0 0 8 10 (-43302902759181) false = box13233_4_gram7_left := by decide +kernel

private def box13233_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_4_gram7_run0 0 0 8 10 (-43302902759181) true).map Grid.toRows)
private def box13233_4_gram7_right : Option (Grid 12) := box13233_4_gram7_rightRows.map Grid.ofRows
private theorem box13233_4_gram7_right_eq : splitChild? row13233Orientation.signs box13233_4_gram7_run0 0 0 8 10 (-43302902759181) true = box13233_4_gram7_right := by decide +kernel

private def box13233_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_4_gram7_left.bind (run row13233Orientation.signs 3 0xa831a38781a4))).map Grid.toRows)
private def box13233_4_gram8_run0 : Option (Grid 12) := box13233_4_gram8_run0Rows.map Grid.ofRows
private theorem box13233_4_gram8_run0_eq : (box13233_4_gram7_left.bind (run row13233Orientation.signs 3 0xa831a38781a4)) = box13233_4_gram8_run0 := by decide +kernel

private theorem box13233_4_gram8_run : box13233_4_gram7_left.bind (run row13233Orientation.signs 3 0xa831a38781a4) = box13233_4_gram8_run0 :=
  box13233_4_gram8_run0_eq

def box13233_4_gram8 : Tree 12 := .close 3 0xa831a38781a4
private theorem box13233_4_gram8_checked : box13233_4_gram8.checkToFrom row13233Orientation.signs (fun _ => false) box13233_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box13233_4_gram8_run (by decide +kernel)

private def box13233_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_4_gram7_right.bind (run row13233Orientation.signs 1 0xa387))).map Grid.toRows)
private def box13233_4_gram9_run0 : Option (Grid 12) := box13233_4_gram9_run0Rows.map Grid.ofRows
private theorem box13233_4_gram9_run0_eq : (box13233_4_gram7_right.bind (run row13233Orientation.signs 1 0xa387)) = box13233_4_gram9_run0 := by decide +kernel

private theorem box13233_4_gram9_run : box13233_4_gram7_right.bind (run row13233Orientation.signs 1 0xa387) = box13233_4_gram9_run0 :=
  box13233_4_gram9_run0_eq

private def box13233_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_4_gram9_run0 0 0 4 8 (127844267333799) false).map Grid.toRows)
private def box13233_4_gram9_left : Option (Grid 12) := box13233_4_gram9_leftRows.map Grid.ofRows
private theorem box13233_4_gram9_left_eq : splitChild? row13233Orientation.signs box13233_4_gram9_run0 0 0 4 8 (127844267333799) false = box13233_4_gram9_left := by decide +kernel

private def box13233_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_4_gram9_run0 0 0 4 8 (127844267333799) true).map Grid.toRows)
private def box13233_4_gram9_right : Option (Grid 12) := box13233_4_gram9_rightRows.map Grid.ofRows
private theorem box13233_4_gram9_right_eq : splitChild? row13233Orientation.signs box13233_4_gram9_run0 0 0 4 8 (127844267333799) true = box13233_4_gram9_right := by decide +kernel

private def box13233_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_4_gram9_left.bind (run row13233Orientation.signs 25 0x4310409890a6a0b46084a0814031431064a8b096b0869084608481a3a0419041403186b964a943a84387b9a4b8a48194a984))).map Grid.toRows)
private def box13233_4_gram10_run0 : Option (Grid 12) := box13233_4_gram10_run0Rows.map Grid.ofRows
private theorem box13233_4_gram10_run0_eq : (box13233_4_gram9_left.bind (run row13233Orientation.signs 25 0x4310409890a6a0b46084a0814031431064a8b096b0869084608481a3a0419041403186b964a943a84387b9a4b8a48194a984)) = box13233_4_gram10_run0 := by decide +kernel

private theorem box13233_4_gram10_run : box13233_4_gram9_left.bind (run row13233Orientation.signs 25 0x4310409890a6a0b46084a0814031431064a8b096b0869084608481a3a0419041403186b964a943a84387b9a4b8a48194a984) = box13233_4_gram10_run0 :=
  box13233_4_gram10_run0_eq

def box13233_4_gram10 : Tree 12 := .close 25 0x4310409890a6a0b46084a0814031431064a8b096b0869084608481a3a0419041403186b964a943a84387b9a4b8a48194a984
private theorem box13233_4_gram10_checked : box13233_4_gram10.checkToFrom row13233Orientation.signs (fun _ => false) box13233_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box13233_4_gram10_run (by decide +kernel)

private def box13233_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_4_gram9_right.bind (run row13233Orientation.signs 32 0x30a1a031a32132a021a0a296a086a0b4a0846084a06292a14031431086b9a296b086608492a140314310b6a864a8a29692864385403186b9548743874385b9a4b8a4a984))).map Grid.toRows)
private def box13233_4_gram11_run0 : Option (Grid 12) := box13233_4_gram11_run0Rows.map Grid.ofRows
private theorem box13233_4_gram11_run0_eq : (box13233_4_gram9_right.bind (run row13233Orientation.signs 32 0x30a1a031a32132a021a0a296a086a0b4a0846084a06292a14031431086b9a296b086608492a140314310b6a864a8a29692864385403186b9548743874385b9a4b8a4a984)) = box13233_4_gram11_run0 := by decide +kernel

private def box13233_4_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_4_gram11_run0.bind (run row13233Orientation.signs 2 0x30a1a031))).map Grid.toRows)
private def box13233_4_gram11_run32 : Option (Grid 12) := box13233_4_gram11_run32Rows.map Grid.ofRows
private theorem box13233_4_gram11_run32_eq : (box13233_4_gram11_run0.bind (run row13233Orientation.signs 2 0x30a1a031)) = box13233_4_gram11_run32 := by decide +kernel

private theorem box13233_4_gram11_run : box13233_4_gram9_right.bind (run row13233Orientation.signs 34 0x30a1a031a32132a021a0a296a086a0b4a0846084a06292a14031431086b9a296b086608492a140314310b6a864a8a29692864385403186b9548743874385b9a4b8a4a984) = box13233_4_gram11_run32 :=
  run_from_eq row13233Orientation.signs 32 2 0x30a1a031a32132a021a0a296a086a0b4a0846084a06292a14031431086b9a296b086608492a140314310b6a864a8a29692864385403186b9548743874385b9a4b8a4a984 box13233_4_gram11_run0_eq (box13233_4_gram11_run32_eq)

def box13233_4_gram11 : Tree 12 := .close 34 0x30a1a031a32132a021a0a296a086a0b4a0846084a06292a14031431086b9a296b086608492a140314310b6a864a8a29692864385403186b9548743874385b9a4b8a4a984
private theorem box13233_4_gram11_checked : box13233_4_gram11.checkToFrom row13233Orientation.signs (fun _ => false) box13233_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box13233_4_gram11_run (by decide +kernel)

def box13233_4_gram9 : Tree 12 := .split 1 0xa387 4 8 (127844267333799) box13233_4_gram10 box13233_4_gram11
private theorem box13233_4_gram9_checked : box13233_4_gram9.checkToFrom row13233Orientation.signs (fun _ => false) box13233_4_gram7_right = true :=
  Tree.checkToFrom_split_eq box13233_4_gram9_run box13233_4_gram9_left_eq box13233_4_gram9_right_eq box13233_4_gram10_checked box13233_4_gram11_checked

def box13233_4_gram7 : Tree 12 := .split 1 0x8694 8 10 (-43302902759181) box13233_4_gram8 box13233_4_gram9
private theorem box13233_4_gram7_checked : box13233_4_gram7.checkToFrom row13233Orientation.signs (fun _ => false) box13233_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box13233_4_gram7_run box13233_4_gram7_left_eq box13233_4_gram7_right_eq box13233_4_gram8_checked box13233_4_gram9_checked

private def box13233_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_4_gram6_right.bind (run row13233Orientation.signs 32 0x90747093978374839062605297a165a192a1a971a96140318490618093406130431086b963b961b960b961a8518790a6a29692864385b9a4b8a49384918490846084a8548254a054a5b381a35483718381435143b04380435043a9714251b341a341a0314031431054ba5187a3b5b3a54385a5b4a0b4917451745483a18371838143b043b34140314310649863984385b1a46194a1839041403186b964a851a75487538743874385a5b4b8a481a4a984a58475845483))).map Grid.toRows)
private def box13233_4_gram12_run0 : Option (Grid 12) := box13233_4_gram12_run0Rows.map Grid.ofRows
private theorem box13233_4_gram12_run0_eq : (box13233_4_gram6_right.bind (run row13233Orientation.signs 32 0x90747093978374839062605297a165a192a1a971a96140318490618093406130431086b963b961b960b961a8518790a6a29692864385b9a4b8a49384918490846084a8548254a054a5b381a35483718381435143b04380435043a9714251b341a341a0314031431054ba5187a3b5b3a54385a5b4a0b4917451745483a18371838143b043b34140314310649863984385b1a46194a1839041403186b964a851a75487538743874385a5b4b8a481a4a984a58475845483)) = box13233_4_gram12_run0 := by decide +kernel

private def box13233_4_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_4_gram12_run0.bind (run row13233Orientation.signs 32 0x90747093978374839062605297a165a192a1a971a96140318490618093406130431086b963b961b960b961a8518790a6a29692864385b9a4b8a49384918490846084a8548254a054a5b381a35483718381435143b04380435043a9714251b341a341a0314031431054ba5187a3b5b3a54385a5b4a0b4))).map Grid.toRows)
private def box13233_4_gram12_run32 : Option (Grid 12) := box13233_4_gram12_run32Rows.map Grid.ofRows
private theorem box13233_4_gram12_run32_eq : (box13233_4_gram12_run0.bind (run row13233Orientation.signs 32 0x90747093978374839062605297a165a192a1a971a96140318490618093406130431086b963b961b960b961a8518790a6a29692864385b9a4b8a49384918490846084a8548254a054a5b381a35483718381435143b04380435043a9714251b341a341a0314031431054ba5187a3b5b3a54385a5b4a0b4)) = box13233_4_gram12_run32 := by decide +kernel

private def box13233_4_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_4_gram12_run32.bind (run row13233Orientation.signs 27 0x90747093978374839062605297a165a192a1a971a96140318490618093406130431086b963b961b960b961a8518790a6a29692864385))).map Grid.toRows)
private def box13233_4_gram12_run64 : Option (Grid 12) := box13233_4_gram12_run64Rows.map Grid.ofRows
private theorem box13233_4_gram12_run64_eq : (box13233_4_gram12_run32.bind (run row13233Orientation.signs 27 0x90747093978374839062605297a165a192a1a971a96140318490618093406130431086b963b961b960b961a8518790a6a29692864385)) = box13233_4_gram12_run64 := by decide +kernel

private theorem box13233_4_gram12_run : box13233_4_gram6_right.bind (run row13233Orientation.signs 91 0x90747093978374839062605297a165a192a1a971a96140318490618093406130431086b963b961b960b961a8518790a6a29692864385b9a4b8a49384918490846084a8548254a054a5b381a35483718381435143b04380435043a9714251b341a341a0314031431054ba5187a3b5b3a54385a5b4a0b4917451745483a18371838143b043b34140314310649863984385b1a46194a1839041403186b964a851a75487538743874385a5b4b8a481a4a984a58475845483) = box13233_4_gram12_run64 :=
  run_from_eq row13233Orientation.signs 32 59 0x90747093978374839062605297a165a192a1a971a96140318490618093406130431086b963b961b960b961a8518790a6a29692864385b9a4b8a49384918490846084a8548254a054a5b381a35483718381435143b04380435043a9714251b341a341a0314031431054ba5187a3b5b3a54385a5b4a0b4917451745483a18371838143b043b34140314310649863984385b1a46194a1839041403186b964a851a75487538743874385a5b4b8a481a4a984a58475845483 box13233_4_gram12_run0_eq (run_from_eq row13233Orientation.signs 32 27 0x90747093978374839062605297a165a192a1a971a96140318490618093406130431086b963b961b960b961a8518790a6a29692864385b9a4b8a49384918490846084a8548254a054a5b381a35483718381435143b04380435043a9714251b341a341a0314031431054ba5187a3b5b3a54385a5b4a0b4 box13233_4_gram12_run32_eq (box13233_4_gram12_run64_eq))

def box13233_4_gram12 : Tree 12 := .close 91 0x90747093978374839062605297a165a192a1a971a96140318490618093406130431086b963b961b960b961a8518790a6a29692864385b9a4b8a49384918490846084a8548254a054a5b381a35483718381435143b04380435043a9714251b341a341a0314031431054ba5187a3b5b3a54385a5b4a0b4917451745483a18371838143b043b34140314310649863984385b1a46194a1839041403186b964a851a75487538743874385a5b4b8a481a4a984a58475845483
private theorem box13233_4_gram12_checked : box13233_4_gram12.checkToFrom row13233Orientation.signs (fun _ => false) box13233_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box13233_4_gram12_run (by decide +kernel)

def box13233_4_gram6 : Tree 12 := .split 2 0x84baa387 4 8 (143918533367055) box13233_4_gram7 box13233_4_gram12
private theorem box13233_4_gram6_checked : box13233_4_gram6.checkToFrom row13233Orientation.signs (fun _ => false) box13233_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box13233_4_gram6_run box13233_4_gram6_left_eq box13233_4_gram6_right_eq box13233_4_gram7_checked box13233_4_gram12_checked

def box13233_4_gram4 : Tree 12 := .split 5 0x84ba64a8548781a4a894 8 10 (-68700865590452) box13233_4_gram5 box13233_4_gram6
private theorem box13233_4_gram4_checked : box13233_4_gram4.checkToFrom row13233Orientation.signs (fun _ => false) box13233_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box13233_4_gram4_run box13233_4_gram4_left_eq box13233_4_gram4_right_eq box13233_4_gram5_checked box13233_4_gram6_checked

def box13233_4_gram0 : Tree 12 := .split 15 0xb0412130321051b4b74121303210b1a7a971b74121303210b19491742130 4 8 (111770001300543) box13233_4_gram1 box13233_4_gram4
private theorem box13233_4_gram0_checked : box13233_4_gram0.checkToFrom row13233Orientation.signs (fun _ => false) box13233_4_start = true :=
  Tree.checkToFrom_split_eq box13233_4_gram0_run box13233_4_gram0_left_eq box13233_4_gram0_right_eq box13233_4_gram1_checked box13233_4_gram4_checked

def box13233_4 : CoherenceTree 12 := .box box13233_4_gram0

theorem box13233_4_checked : box13233_4.withAngles row13233Pattern row13233Orientation.signs row13233Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13233Pattern) (s := row13233Orientation.signs) (cuts := row13233Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box13233_4_gram0)
    box13233_4_start_eq box13233_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
