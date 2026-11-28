module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box02.Bounds

/-! # Gram checks for row 29424 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29424_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_2_gram0_left.bind (run row29424Orientation.signs 1 0x8720))).map Grid.toRows)
private def box29424_2_gram1_run0 : Option (Grid 12) := box29424_2_gram1_run0Rows.map Grid.ofRows
private theorem box29424_2_gram1_run0_eq : (box29424_2_gram0_left.bind (run row29424Orientation.signs 1 0x8720)) = box29424_2_gram1_run0 := by decide +kernel

private theorem box29424_2_gram1_run : box29424_2_gram0_left.bind (run row29424Orientation.signs 1 0x8720) = box29424_2_gram1_run0 :=
  box29424_2_gram1_run0_eq

private def box29424_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_2_gram1_run0 0 0 2 4 (-101511779470539) false).map Grid.toRows)
private def box29424_2_gram1_left : Option (Grid 12) := box29424_2_gram1_leftRows.map Grid.ofRows
private theorem box29424_2_gram1_left_eq : splitChild? row29424Orientation.signs box29424_2_gram1_run0 0 0 2 4 (-101511779470539) false = box29424_2_gram1_left := by decide +kernel

private def box29424_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_2_gram1_run0 0 0 2 4 (-101511779470539) true).map Grid.toRows)
private def box29424_2_gram1_right : Option (Grid 12) := box29424_2_gram1_rightRows.map Grid.ofRows
private theorem box29424_2_gram1_right_eq : splitChild? row29424Orientation.signs box29424_2_gram1_run0 0 0 2 4 (-101511779470539) true = box29424_2_gram1_right := by decide +kernel

private def box29424_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_2_gram1_left.bind (run row29424Orientation.signs 12 0x862176808140608484708740806260218120217484728420))).map Grid.toRows)
private def box29424_2_gram2_run0 : Option (Grid 12) := box29424_2_gram2_run0Rows.map Grid.ofRows
private theorem box29424_2_gram2_run0_eq : (box29424_2_gram1_left.bind (run row29424Orientation.signs 12 0x862176808140608484708740806260218120217484728420)) = box29424_2_gram2_run0 := by decide +kernel

private theorem box29424_2_gram2_run : box29424_2_gram1_left.bind (run row29424Orientation.signs 12 0x862176808140608484708740806260218120217484728420) = box29424_2_gram2_run0 :=
  box29424_2_gram2_run0_eq

private def box29424_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_2_gram2_run0 0 0 2 4 (-141196739517565) false).map Grid.toRows)
private def box29424_2_gram2_left : Option (Grid 12) := box29424_2_gram2_leftRows.map Grid.ofRows
private theorem box29424_2_gram2_left_eq : splitChild? row29424Orientation.signs box29424_2_gram2_run0 0 0 2 4 (-141196739517565) false = box29424_2_gram2_left := by decide +kernel

private def box29424_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_2_gram2_run0 0 0 2 4 (-141196739517565) true).map Grid.toRows)
private def box29424_2_gram2_right : Option (Grid 12) := box29424_2_gram2_rightRows.map Grid.ofRows
private theorem box29424_2_gram2_right_eq : splitChild? row29424Orientation.signs box29424_2_gram2_run0 0 0 2 4 (-141196739517565) true = box29424_2_gram2_right := by decide +kernel

private def box29424_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_2_gram2_left.bind (run row29424Orientation.signs 1 0x8420))).map Grid.toRows)
private def box29424_2_gram3_run0 : Option (Grid 12) := box29424_2_gram3_run0Rows.map Grid.ofRows
private theorem box29424_2_gram3_run0_eq : (box29424_2_gram2_left.bind (run row29424Orientation.signs 1 0x8420)) = box29424_2_gram3_run0 := by decide +kernel

private theorem box29424_2_gram3_run : box29424_2_gram2_left.bind (run row29424Orientation.signs 1 0x8420) = box29424_2_gram3_run0 :=
  box29424_2_gram3_run0_eq

def box29424_2_gram3 : Tree 12 := .close 1 0x8420
private theorem box29424_2_gram3_checked : box29424_2_gram3.checkToFrom row29424Orientation.signs (fun _ => false) box29424_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box29424_2_gram3_run (by decide +kernel)

private def box29424_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_2_gram2_right.bind (run row29424Orientation.signs 32 0x85a4a470847054708540541075a885a450a4a084706280425471a0517541a47084708540714075a885a7a18650a4a684a0846084a6746174876476828672806270625471a051754160217680a470847087408540714075a885a7a087a186a6846084a6746174507386727062a4715471a051754160217680a4708740854073407140a087a186a68460846174217487645073a6828672706254717541862160217680a470734081407140a0872184608461748764a08286727062814280428621602176408140a28721846084617486728472874276428042))).map Grid.toRows)
private def box29424_2_gram4_run0 : Option (Grid 12) := box29424_2_gram4_run0Rows.map Grid.ofRows
private theorem box29424_2_gram4_run0_eq : (box29424_2_gram2_right.bind (run row29424Orientation.signs 32 0x85a4a470847054708540541075a885a450a4a084706280425471a0517541a47084708540714075a885a7a18650a4a684a0846084a6746174876476828672806270625471a051754160217680a470847087408540714075a885a7a087a186a6846084a6746174507386727062a4715471a051754160217680a4708740854073407140a087a186a68460846174217487645073a6828672706254717541862160217680a470734081407140a0872184608461748764a08286727062814280428621602176408140a28721846084617486728472874276428042)) = box29424_2_gram4_run0 := by decide +kernel

private def box29424_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_2_gram4_run0.bind (run row29424Orientation.signs 32 0x85a4a470847054708540541075a885a450a4a084706280425471a0517541a47084708540714075a885a7a18650a4a684a0846084a6746174876476828672806270625471a051754160217680a470847087408540714075a885a7a087a186a6846084a6746174507386727062a4715471a051754160217680a4708740854073407140a087a186a68460846174217487645073a68286727062))).map Grid.toRows)
private def box29424_2_gram4_run32 : Option (Grid 12) := box29424_2_gram4_run32Rows.map Grid.ofRows
private theorem box29424_2_gram4_run32_eq : (box29424_2_gram4_run0.bind (run row29424Orientation.signs 32 0x85a4a470847054708540541075a885a450a4a084706280425471a0517541a47084708540714075a885a7a18650a4a684a0846084a6746174876476828672806270625471a051754160217680a470847087408540714075a885a7a087a186a6846084a6746174507386727062a4715471a051754160217680a4708740854073407140a087a186a68460846174217487645073a68286727062)) = box29424_2_gram4_run32 := by decide +kernel

private def box29424_2_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_2_gram4_run32.bind (run row29424Orientation.signs 32 0x85a4a470847054708540541075a885a450a4a084706280425471a0517541a47084708540714075a885a7a18650a4a684a0846084a6746174876476828672806270625471a051754160217680a470847087408540714075a8))).map Grid.toRows)
private def box29424_2_gram4_run64 : Option (Grid 12) := box29424_2_gram4_run64Rows.map Grid.ofRows
private theorem box29424_2_gram4_run64_eq : (box29424_2_gram4_run32.bind (run row29424Orientation.signs 32 0x85a4a470847054708540541075a885a450a4a084706280425471a0517541a47084708540714075a885a7a18650a4a684a0846084a6746174876476828672806270625471a051754160217680a470847087408540714075a8)) = box29424_2_gram4_run64 := by decide +kernel

private def box29424_2_gram4_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_2_gram4_run64.bind (run row29424Orientation.signs 12 0x85a4a470847054708540541075a885a450a4a08470628042))).map Grid.toRows)
private def box29424_2_gram4_run96 : Option (Grid 12) := box29424_2_gram4_run96Rows.map Grid.ofRows
private theorem box29424_2_gram4_run96_eq : (box29424_2_gram4_run64.bind (run row29424Orientation.signs 12 0x85a4a470847054708540541075a885a450a4a08470628042)) = box29424_2_gram4_run96 := by decide +kernel

private theorem box29424_2_gram4_run : box29424_2_gram2_right.bind (run row29424Orientation.signs 108 0x85a4a470847054708540541075a885a450a4a084706280425471a0517541a47084708540714075a885a7a18650a4a684a0846084a6746174876476828672806270625471a051754160217680a470847087408540714075a885a7a087a186a6846084a6746174507386727062a4715471a051754160217680a4708740854073407140a087a186a68460846174217487645073a6828672706254717541862160217680a470734081407140a0872184608461748764a08286727062814280428621602176408140a28721846084617486728472874276428042) = box29424_2_gram4_run96 :=
  run_from_eq row29424Orientation.signs 32 76 0x85a4a470847054708540541075a885a450a4a084706280425471a0517541a47084708540714075a885a7a18650a4a684a0846084a6746174876476828672806270625471a051754160217680a470847087408540714075a885a7a087a186a6846084a6746174507386727062a4715471a051754160217680a4708740854073407140a087a186a68460846174217487645073a6828672706254717541862160217680a470734081407140a0872184608461748764a08286727062814280428621602176408140a28721846084617486728472874276428042 box29424_2_gram4_run0_eq (run_from_eq row29424Orientation.signs 32 44 0x85a4a470847054708540541075a885a450a4a084706280425471a0517541a47084708540714075a885a7a18650a4a684a0846084a6746174876476828672806270625471a051754160217680a470847087408540714075a885a7a087a186a6846084a6746174507386727062a4715471a051754160217680a4708740854073407140a087a186a68460846174217487645073a68286727062 box29424_2_gram4_run32_eq (run_from_eq row29424Orientation.signs 32 12 0x85a4a470847054708540541075a885a450a4a084706280425471a0517541a47084708540714075a885a7a18650a4a684a0846084a6746174876476828672806270625471a051754160217680a470847087408540714075a8 box29424_2_gram4_run64_eq (box29424_2_gram4_run96_eq)))

def box29424_2_gram4 : Tree 12 := .close 108 0x85a4a470847054708540541075a885a450a4a084706280425471a0517541a47084708540714075a885a7a18650a4a684a0846084a6746174876476828672806270625471a051754160217680a470847087408540714075a885a7a087a186a6846084a6746174507386727062a4715471a051754160217680a4708740854073407140a087a186a68460846174217487645073a6828672706254717541862160217680a470734081407140a0872184608461748764a08286727062814280428621602176408140a28721846084617486728472874276428042
private theorem box29424_2_gram4_checked : box29424_2_gram4.checkToFrom row29424Orientation.signs (fun _ => false) box29424_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box29424_2_gram4_run (by decide +kernel)

def box29424_2_gram2 : Tree 12 := .split 12 0x862176808140608484708740806260218120217484728420 2 4 (-141196739517565) box29424_2_gram3 box29424_2_gram4
private theorem box29424_2_gram2_checked : box29424_2_gram2.checkToFrom row29424Orientation.signs (fun _ => false) box29424_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box29424_2_gram2_run box29424_2_gram2_left_eq box29424_2_gram2_right_eq box29424_2_gram3_checked box29424_2_gram4_checked

private def box29424_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_2_gram1_right.bind (run row29424Orientation.signs 22 0x3210324021404230321032412130321032412140217071407062602121707140617460747062603160747642))).map Grid.toRows)
private def box29424_2_gram5_run0 : Option (Grid 12) := box29424_2_gram5_run0Rows.map Grid.ofRows
private theorem box29424_2_gram5_run0_eq : (box29424_2_gram1_right.bind (run row29424Orientation.signs 22 0x3210324021404230321032412130321032412140217071407062602121707140617460747062603160747642)) = box29424_2_gram5_run0 := by decide +kernel

private theorem box29424_2_gram5_run : box29424_2_gram1_right.bind (run row29424Orientation.signs 22 0x3210324021404230321032412130321032412140217071407062602121707140617460747062603160747642) = box29424_2_gram5_run0 :=
  box29424_2_gram5_run0_eq

def box29424_2_gram5 : Tree 12 := .close 22 0x3210324021404230321032412130321032412140217071407062602121707140617460747062603160747642
private theorem box29424_2_gram5_checked : box29424_2_gram5.checkToFrom row29424Orientation.signs (fun _ => false) box29424_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box29424_2_gram5_run (by decide +kernel)

def box29424_2_gram1 : Tree 12 := .split 1 0x8720 2 4 (-101511779470539) box29424_2_gram2 box29424_2_gram5
theorem box29424_2_gram1_checked : box29424_2_gram1.checkToFrom row29424Orientation.signs (fun _ => false) box29424_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box29424_2_gram1_run box29424_2_gram1_left_eq box29424_2_gram1_right_eq box29424_2_gram2_checked box29424_2_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
