module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27061Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27061Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27061 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27061_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27061Pattern row27061Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box27061_4_start : Option (Grid 12) := box27061_4_startRows.map Grid.ofRows
private theorem box27061_4_start_eq : (some (angleStart row27061Pattern row27061Cuts (205265626766245, 205635062673177))) = box27061_4_start := by decide +kernel

private def box27061_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_4_start.bind (run row27061Orientation.signs 17 0xa8973210216090a4b061a0416031924061a48694a96465a3a653a043904384919041))).map Grid.toRows)
private def box27061_4_gram0_run0 : Option (Grid 12) := box27061_4_gram0_run0Rows.map Grid.ofRows
private theorem box27061_4_gram0_run0_eq : (box27061_4_start.bind (run row27061Orientation.signs 17 0xa8973210216090a4b061a0416031924061a48694a96465a3a653a043904384919041)) = box27061_4_gram0_run0 := by decide +kernel

private theorem box27061_4_gram0_run : box27061_4_start.bind (run row27061Orientation.signs 17 0xa8973210216090a4b061a0416031924061a48694a96465a3a653a043904384919041) = box27061_4_gram0_run0 :=
  box27061_4_gram0_run0_eq

private def box27061_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_4_gram0_run0 0 0 4 11 (-111770001300544) false).map Grid.toRows)
private def box27061_4_gram0_left : Option (Grid 12) := box27061_4_gram0_leftRows.map Grid.ofRows
private theorem box27061_4_gram0_left_eq : splitChild? row27061Orientation.signs box27061_4_gram0_run0 0 0 4 11 (-111770001300544) false = box27061_4_gram0_left := by decide +kernel

private def box27061_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_4_gram0_run0 0 0 4 11 (-111770001300544) true).map Grid.toRows)
private def box27061_4_gram0_right : Option (Grid 12) := box27061_4_gram0_rightRows.map Grid.ofRows
private theorem box27061_4_gram0_right_eq : splitChild? row27061Orientation.signs box27061_4_gram0_run0 0 0 4 11 (-111770001300544) true = box27061_4_gram0_right := by decide +kernel

private def box27061_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_4_gram0_left.bind (run row27061Orientation.signs 13 0xba43b49090b4b394b094b4a39043b3a993b6b3a4b0a4b394ba64))).map Grid.toRows)
private def box27061_4_gram1_run0 : Option (Grid 12) := box27061_4_gram1_run0Rows.map Grid.ofRows
private theorem box27061_4_gram1_run0_eq : (box27061_4_gram0_left.bind (run row27061Orientation.signs 13 0xba43b49090b4b394b094b4a39043b3a993b6b3a4b0a4b394ba64)) = box27061_4_gram1_run0 := by decide +kernel

private theorem box27061_4_gram1_run : box27061_4_gram0_left.bind (run row27061Orientation.signs 13 0xba43b49090b4b394b094b4a39043b3a993b6b3a4b0a4b394ba64) = box27061_4_gram1_run0 :=
  box27061_4_gram1_run0_eq

def box27061_4_gram1 : Tree 12 := .close 13 0xba43b49090b4b394b094b4a39043b3a993b6b3a4b0a4b394ba64
private theorem box27061_4_gram1_checked : box27061_4_gram1.checkToFrom row27061Orientation.signs (fun _ => false) box27061_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box27061_4_gram1_run (by decide +kernel)

private def box27061_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_4_gram0_right.bind (run row27061Orientation.signs 1 0xb364))).map Grid.toRows)
private def box27061_4_gram2_run0 : Option (Grid 12) := box27061_4_gram2_run0Rows.map Grid.ofRows
private theorem box27061_4_gram2_run0_eq : (box27061_4_gram0_right.bind (run row27061Orientation.signs 1 0xb364)) = box27061_4_gram2_run0 := by decide +kernel

private theorem box27061_4_gram2_run : box27061_4_gram0_right.bind (run row27061Orientation.signs 1 0xb364) = box27061_4_gram2_run0 :=
  box27061_4_gram2_run0_eq

private def box27061_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_4_gram2_run0 0 0 1 11 (75645847575164) false).map Grid.toRows)
private def box27061_4_gram2_left : Option (Grid 12) := box27061_4_gram2_leftRows.map Grid.ofRows
private theorem box27061_4_gram2_left_eq : splitChild? row27061Orientation.signs box27061_4_gram2_run0 0 0 1 11 (75645847575164) false = box27061_4_gram2_left := by decide +kernel

private def box27061_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_4_gram2_run0 0 0 1 11 (75645847575164) true).map Grid.toRows)
private def box27061_4_gram2_right : Option (Grid 12) := box27061_4_gram2_rightRows.map Grid.ofRows
private theorem box27061_4_gram2_right_eq : splitChild? row27061Orientation.signs box27061_4_gram2_run0 0 0 1 11 (75645847575164) true = box27061_4_gram2_right := by decide +kernel

private def box27061_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_4_gram2_left.bind (run row27061Orientation.signs 5 0xb84384b1b891b361b351))).map Grid.toRows)
private def box27061_4_gram3_run0 : Option (Grid 12) := box27061_4_gram3_run0Rows.map Grid.ofRows
private theorem box27061_4_gram3_run0_eq : (box27061_4_gram2_left.bind (run row27061Orientation.signs 5 0xb84384b1b891b361b351)) = box27061_4_gram3_run0 := by decide +kernel

private theorem box27061_4_gram3_run : box27061_4_gram2_left.bind (run row27061Orientation.signs 5 0xb84384b1b891b361b351) = box27061_4_gram3_run0 :=
  box27061_4_gram3_run0_eq

def box27061_4_gram3 : Tree 12 := .close 5 0xb84384b1b891b361b351
private theorem box27061_4_gram3_checked : box27061_4_gram3.checkToFrom row27061Orientation.signs (fun _ => false) box27061_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box27061_4_gram3_run (by decide +kernel)

private def box27061_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_4_gram2_right.bind (run row27061Orientation.signs 1 0xb261))).map Grid.toRows)
private def box27061_4_gram4_run0 : Option (Grid 12) := box27061_4_gram4_run0Rows.map Grid.ofRows
private theorem box27061_4_gram4_run0_eq : (box27061_4_gram2_right.bind (run row27061Orientation.signs 1 0xb261)) = box27061_4_gram4_run0 := by decide +kernel

private theorem box27061_4_gram4_run : box27061_4_gram2_right.bind (run row27061Orientation.signs 1 0xb261) = box27061_4_gram4_run0 :=
  box27061_4_gram4_run0_eq

private def box27061_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_4_gram4_run0 0 0 4 11 (-64837470614227) false).map Grid.toRows)
private def box27061_4_gram4_left : Option (Grid 12) := box27061_4_gram4_leftRows.map Grid.ofRows
private theorem box27061_4_gram4_left_eq : splitChild? row27061Orientation.signs box27061_4_gram4_run0 0 0 4 11 (-64837470614227) false = box27061_4_gram4_left := by decide +kernel

private def box27061_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_4_gram4_run0 0 0 4 11 (-64837470614227) true).map Grid.toRows)
private def box27061_4_gram4_right : Option (Grid 12) := box27061_4_gram4_rightRows.map Grid.ofRows
private theorem box27061_4_gram4_right_eq : splitChild? row27061Orientation.signs box27061_4_gram4_run0 0 0 4 11 (-64837470614227) true = box27061_4_gram4_right := by decide +kernel

private def box27061_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_4_gram4_left.bind (run row27061Orientation.signs 3 0xb165b3a4b394))).map Grid.toRows)
private def box27061_4_gram5_run0 : Option (Grid 12) := box27061_4_gram5_run0Rows.map Grid.ofRows
private theorem box27061_4_gram5_run0_eq : (box27061_4_gram4_left.bind (run row27061Orientation.signs 3 0xb165b3a4b394)) = box27061_4_gram5_run0 := by decide +kernel

private theorem box27061_4_gram5_run : box27061_4_gram4_left.bind (run row27061Orientation.signs 3 0xb165b3a4b394) = box27061_4_gram5_run0 :=
  box27061_4_gram5_run0_eq

private def box27061_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_4_gram5_run0 0 0 1 11 (103846819725588) false).map Grid.toRows)
private def box27061_4_gram5_left : Option (Grid 12) := box27061_4_gram5_leftRows.map Grid.ofRows
private theorem box27061_4_gram5_left_eq : splitChild? row27061Orientation.signs box27061_4_gram5_run0 0 0 1 11 (103846819725588) false = box27061_4_gram5_left := by decide +kernel

private def box27061_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_4_gram5_run0 0 0 1 11 (103846819725588) true).map Grid.toRows)
private def box27061_4_gram5_right : Option (Grid 12) := box27061_4_gram5_rightRows.map Grid.ofRows
private theorem box27061_4_gram5_right_eq : splitChild? row27061Orientation.signs box27061_4_gram5_run0 0 0 1 11 (103846819725588) true = box27061_4_gram5_right := by decide +kernel

private def box27061_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_4_gram5_left.bind (run row27061Orientation.signs 22 0x219882a791a4a8b3a9b1ba91b89182919261a2902130b8a9b3a992b632b690a46394a094a964ba5396b1b361))).map Grid.toRows)
private def box27061_4_gram6_run0 : Option (Grid 12) := box27061_4_gram6_run0Rows.map Grid.ofRows
private theorem box27061_4_gram6_run0_eq : (box27061_4_gram5_left.bind (run row27061Orientation.signs 22 0x219882a791a4a8b3a9b1ba91b89182919261a2902130b8a9b3a992b632b690a46394a094a964ba5396b1b361)) = box27061_4_gram6_run0 := by decide +kernel

private theorem box27061_4_gram6_run : box27061_4_gram5_left.bind (run row27061Orientation.signs 22 0x219882a791a4a8b3a9b1ba91b89182919261a2902130b8a9b3a992b632b690a46394a094a964ba5396b1b361) = box27061_4_gram6_run0 :=
  box27061_4_gram6_run0_eq

def box27061_4_gram6 : Tree 12 := .close 22 0x219882a791a4a8b3a9b1ba91b89182919261a2902130b8a9b3a992b632b690a46394a094a964ba5396b1b361
private theorem box27061_4_gram6_checked : box27061_4_gram6.checkToFrom row27061Orientation.signs (fun _ => false) box27061_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box27061_4_gram6_run (by decide +kernel)

private def box27061_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_4_gram5_right.bind (run row27061Orientation.signs 32 0x32103298219882a7a8638163869196819261826132618621a290219082a790a4a964a653a092928153619261a290219082a7a06265b1a8919281a29082a7b16590a4a964a653a06292815361a29082a7a287a09465b1928192618261a2902160b16590a465b1a89186918291a041603192b6a1b561b5b261))).map Grid.toRows)
private def box27061_4_gram7_run0 : Option (Grid 12) := box27061_4_gram7_run0Rows.map Grid.ofRows
private theorem box27061_4_gram7_run0_eq : (box27061_4_gram5_right.bind (run row27061Orientation.signs 32 0x32103298219882a7a8638163869196819261826132618621a290219082a790a4a964a653a092928153619261a290219082a7a06265b1a8919281a29082a7b16590a4a964a653a06292815361a29082a7a287a09465b1928192618261a2902160b16590a465b1a89186918291a041603192b6a1b561b5b261)) = box27061_4_gram7_run0 := by decide +kernel

private def box27061_4_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_4_gram7_run0.bind (run row27061Orientation.signs 28 0x32103298219882a7a8638163869196819261826132618621a290219082a790a4a964a653a092928153619261a290219082a7a06265b1a891))).map Grid.toRows)
private def box27061_4_gram7_run32 : Option (Grid 12) := box27061_4_gram7_run32Rows.map Grid.ofRows
private theorem box27061_4_gram7_run32_eq : (box27061_4_gram7_run0.bind (run row27061Orientation.signs 28 0x32103298219882a7a8638163869196819261826132618621a290219082a790a4a964a653a092928153619261a290219082a7a06265b1a891)) = box27061_4_gram7_run32 := by decide +kernel

private theorem box27061_4_gram7_run : box27061_4_gram5_right.bind (run row27061Orientation.signs 60 0x32103298219882a7a8638163869196819261826132618621a290219082a790a4a964a653a092928153619261a290219082a7a06265b1a8919281a29082a7b16590a4a964a653a06292815361a29082a7a287a09465b1928192618261a2902160b16590a465b1a89186918291a041603192b6a1b561b5b261) = box27061_4_gram7_run32 :=
  run_from_eq row27061Orientation.signs 32 28 0x32103298219882a7a8638163869196819261826132618621a290219082a790a4a964a653a092928153619261a290219082a7a06265b1a8919281a29082a7b16590a4a964a653a06292815361a29082a7a287a09465b1928192618261a2902160b16590a465b1a89186918291a041603192b6a1b561b5b261 box27061_4_gram7_run0_eq (box27061_4_gram7_run32_eq)

def box27061_4_gram7 : Tree 12 := .close 60 0x32103298219882a7a8638163869196819261826132618621a290219082a790a4a964a653a092928153619261a290219082a7a06265b1a8919281a29082a7b16590a4a964a653a06292815361a29082a7a287a09465b1928192618261a2902160b16590a465b1a89186918291a041603192b6a1b561b5b261
private theorem box27061_4_gram7_checked : box27061_4_gram7.checkToFrom row27061Orientation.signs (fun _ => false) box27061_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box27061_4_gram7_run (by decide +kernel)

def box27061_4_gram5 : Tree 12 := .split 3 0xb165b3a4b394 1 11 (103846819725588) box27061_4_gram6 box27061_4_gram7
private theorem box27061_4_gram5_checked : box27061_4_gram5.checkToFrom row27061Orientation.signs (fun _ => false) box27061_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box27061_4_gram5_run box27061_4_gram5_left_eq box27061_4_gram5_right_eq box27061_4_gram6_checked box27061_4_gram7_checked

private def box27061_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_4_gram4_right.bind (run row27061Orientation.signs 14 0x6120218661a48691829182a7a6b4a86381638691a29092b6b49696b4))).map Grid.toRows)
private def box27061_4_gram8_run0 : Option (Grid 12) := box27061_4_gram8_run0Rows.map Grid.ofRows
private theorem box27061_4_gram8_run0_eq : (box27061_4_gram4_right.bind (run row27061Orientation.signs 14 0x6120218661a48691829182a7a6b4a86381638691a29092b6b49696b4)) = box27061_4_gram8_run0 := by decide +kernel

private theorem box27061_4_gram8_run : box27061_4_gram4_right.bind (run row27061Orientation.signs 14 0x6120218661a48691829182a7a6b4a86381638691a29092b6b49696b4) = box27061_4_gram8_run0 :=
  box27061_4_gram8_run0_eq

def box27061_4_gram8 : Tree 12 := .close 14 0x6120218661a48691829182a7a6b4a86381638691a29092b6b49696b4
private theorem box27061_4_gram8_checked : box27061_4_gram8.checkToFrom row27061Orientation.signs (fun _ => false) box27061_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box27061_4_gram8_run (by decide +kernel)

def box27061_4_gram4 : Tree 12 := .split 1 0xb261 4 11 (-64837470614227) box27061_4_gram5 box27061_4_gram8
private theorem box27061_4_gram4_checked : box27061_4_gram4.checkToFrom row27061Orientation.signs (fun _ => false) box27061_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box27061_4_gram4_run box27061_4_gram4_left_eq box27061_4_gram4_right_eq box27061_4_gram5_checked box27061_4_gram8_checked

def box27061_4_gram2 : Tree 12 := .split 1 0xb364 1 11 (75645847575164) box27061_4_gram3 box27061_4_gram4
private theorem box27061_4_gram2_checked : box27061_4_gram2.checkToFrom row27061Orientation.signs (fun _ => false) box27061_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27061_4_gram2_run box27061_4_gram2_left_eq box27061_4_gram2_right_eq box27061_4_gram3_checked box27061_4_gram4_checked

def box27061_4_gram0 : Tree 12 := .split 17 0xa8973210216090a4b061a0416031924061a48694a96465a3a653a043904384919041 4 11 (-111770001300544) box27061_4_gram1 box27061_4_gram2
private theorem box27061_4_gram0_checked : box27061_4_gram0.checkToFrom row27061Orientation.signs (fun _ => false) box27061_4_start = true :=
  Tree.checkToFrom_split_eq box27061_4_gram0_run box27061_4_gram0_left_eq box27061_4_gram0_right_eq box27061_4_gram1_checked box27061_4_gram2_checked

def box27061_4 : CoherenceTree 12 := .box box27061_4_gram0

theorem box27061_4_checked : box27061_4.withAngles row27061Pattern row27061Orientation.signs row27061Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27061Pattern) (s := row27061Orientation.signs) (cuts := row27061Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27061_4_gram0)
    box27061_4_start_eq box27061_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
