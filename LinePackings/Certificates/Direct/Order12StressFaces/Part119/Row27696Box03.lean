module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27696 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27696_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27696Pattern row27696Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box27696_3_start : Option (Grid 12) := box27696_3_startRows.map Grid.ofRows
private theorem box27696_3_start_eq : (some (angleStart row27696Pattern row27696Cuts (205265626766245, 205635062673177))) = box27696_3_start := by decide +kernel

private def box27696_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_3_start.bind (run row27696Orientation.signs 8 0xb586b386a69573959863856376818531))).map Grid.toRows)
private def box27696_3_gram0_run0 : Option (Grid 12) := box27696_3_gram0_run0Rows.map Grid.ofRows
private theorem box27696_3_gram0_run0_eq : (box27696_3_start.bind (run row27696Orientation.signs 8 0xb586b386a69573959863856376818531)) = box27696_3_gram0_run0 := by decide +kernel

private theorem box27696_3_gram0_run : box27696_3_start.bind (run row27696Orientation.signs 8 0xb586b386a69573959863856376818531) = box27696_3_gram0_run0 :=
  box27696_3_gram0_run0_eq

private def box27696_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_3_gram0_run0 0 0 7 11 (-111770001300544) false).map Grid.toRows)
private def box27696_3_gram0_left : Option (Grid 12) := box27696_3_gram0_leftRows.map Grid.ofRows
private theorem box27696_3_gram0_left_eq : splitChild? row27696Orientation.signs box27696_3_gram0_run0 0 0 7 11 (-111770001300544) false = box27696_3_gram0_left := by decide +kernel

private def box27696_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_3_gram0_run0 0 0 7 11 (-111770001300544) true).map Grid.toRows)
private def box27696_3_gram0_right : Option (Grid 12) := box27696_3_gram0_rightRows.map Grid.ofRows
private theorem box27696_3_gram0_right_eq : splitChild? row27696Orientation.signs box27696_3_gram0_run0 0 0 7 11 (-111770001300544) true = box27696_3_gram0_right := by decide +kernel

private def box27696_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_3_gram0_left.bind (run row27696Orientation.signs 14 0x96b79753765375ba73b8b796b365b593765375ba73b8b365b593b397))).map Grid.toRows)
private def box27696_3_gram1_run0 : Option (Grid 12) := box27696_3_gram1_run0Rows.map Grid.ofRows
private theorem box27696_3_gram1_run0_eq : (box27696_3_gram0_left.bind (run row27696Orientation.signs 14 0x96b79753765375ba73b8b796b365b593765375ba73b8b365b593b397)) = box27696_3_gram1_run0 := by decide +kernel

private theorem box27696_3_gram1_run : box27696_3_gram0_left.bind (run row27696Orientation.signs 14 0x96b79753765375ba73b8b796b365b593765375ba73b8b365b593b397) = box27696_3_gram1_run0 :=
  box27696_3_gram1_run0_eq

def box27696_3_gram1 : Tree 12 := .close 14 0x96b79753765375ba73b8b796b365b593765375ba73b8b365b593b397
private theorem box27696_3_gram1_checked : box27696_3_gram1.checkToFrom row27696Orientation.signs (fun _ => false) box27696_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box27696_3_gram1_run (by decide +kernel)

private def box27696_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_3_gram0_right.bind (run row27696Orientation.signs 1 0xa8b7))).map Grid.toRows)
private def box27696_3_gram2_run0 : Option (Grid 12) := box27696_3_gram2_run0Rows.map Grid.ofRows
private theorem box27696_3_gram2_run0_eq : (box27696_3_gram0_right.bind (run row27696Orientation.signs 1 0xa8b7)) = box27696_3_gram2_run0 := by decide +kernel

private theorem box27696_3_gram2_run : box27696_3_gram0_right.bind (run row27696Orientation.signs 1 0xa8b7) = box27696_3_gram2_run0 :=
  box27696_3_gram2_run0_eq

private def box27696_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_3_gram2_run0 0 0 6 7 (100686198473807) false).map Grid.toRows)
private def box27696_3_gram2_left : Option (Grid 12) := box27696_3_gram2_leftRows.map Grid.ofRows
private theorem box27696_3_gram2_left_eq : splitChild? row27696Orientation.signs box27696_3_gram2_run0 0 0 6 7 (100686198473807) false = box27696_3_gram2_left := by decide +kernel

private def box27696_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_3_gram2_run0 0 0 6 7 (100686198473807) true).map Grid.toRows)
private def box27696_3_gram2_right : Option (Grid 12) := box27696_3_gram2_rightRows.map Grid.ofRows
private theorem box27696_3_gram2_right_eq : splitChild? row27696Orientation.signs box27696_3_gram2_run0 0 0 6 7 (100686198473807) true = box27696_3_gram2_right := by decide +kernel

private def box27696_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_3_gram2_left.bind (run row27696Orientation.signs 1 0x7386))).map Grid.toRows)
private def box27696_3_gram3_run0 : Option (Grid 12) := box27696_3_gram3_run0Rows.map Grid.ofRows
private theorem box27696_3_gram3_run0_eq : (box27696_3_gram2_left.bind (run row27696Orientation.signs 1 0x7386)) = box27696_3_gram3_run0 := by decide +kernel

private theorem box27696_3_gram3_run : box27696_3_gram2_left.bind (run row27696Orientation.signs 1 0x7386) = box27696_3_gram3_run0 :=
  box27696_3_gram3_run0_eq

private def box27696_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_3_gram3_run0 0 0 7 11 (-64837470614227) false).map Grid.toRows)
private def box27696_3_gram3_left : Option (Grid 12) := box27696_3_gram3_leftRows.map Grid.ofRows
private theorem box27696_3_gram3_left_eq : splitChild? row27696Orientation.signs box27696_3_gram3_run0 0 0 7 11 (-64837470614227) false = box27696_3_gram3_left := by decide +kernel

private def box27696_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_3_gram3_run0 0 0 7 11 (-64837470614227) true).map Grid.toRows)
private def box27696_3_gram3_right : Option (Grid 12) := box27696_3_gram3_rightRows.map Grid.ofRows
private theorem box27696_3_gram3_right_eq : splitChild? row27696Orientation.signs box27696_3_gram3_run0 0 0 7 11 (-64837470614227) true = box27696_3_gram3_right := by decide +kernel

private def box27696_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_3_gram3_left.bind (run row27696Orientation.signs 2 0x75baa8b7))).map Grid.toRows)
private def box27696_3_gram4_run0 : Option (Grid 12) := box27696_3_gram4_run0Rows.map Grid.ofRows
private theorem box27696_3_gram4_run0_eq : (box27696_3_gram3_left.bind (run row27696Orientation.signs 2 0x75baa8b7)) = box27696_3_gram4_run0 := by decide +kernel

private theorem box27696_3_gram4_run : box27696_3_gram3_left.bind (run row27696Orientation.signs 2 0x75baa8b7) = box27696_3_gram4_run0 :=
  box27696_3_gram4_run0_eq

private def box27696_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_3_gram4_run0 0 0 6 7 (59295569200858) false).map Grid.toRows)
private def box27696_3_gram4_left : Option (Grid 12) := box27696_3_gram4_leftRows.map Grid.ofRows
private theorem box27696_3_gram4_left_eq : splitChild? row27696Orientation.signs box27696_3_gram4_run0 0 0 6 7 (59295569200858) false = box27696_3_gram4_left := by decide +kernel

private def box27696_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_3_gram4_run0 0 0 6 7 (59295569200858) true).map Grid.toRows)
private def box27696_3_gram4_right : Option (Grid 12) := box27696_3_gram4_rightRows.map Grid.ofRows
private theorem box27696_3_gram4_right_eq : splitChild? row27696Orientation.signs box27696_3_gram4_run0 0 0 6 7 (59295569200858) true = box27696_3_gram4_right := by decide +kernel

private def box27696_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_3_gram4_left.bind (run row27696Orientation.signs 28 0x75a975b8b5a7a9b697b695b6b79676a59785a6759754976385639853a6538653548185ba75bab5a7a36575a3b5937563a3b8a6877386b376))).map Grid.toRows)
private def box27696_3_gram5_run0 : Option (Grid 12) := box27696_3_gram5_run0Rows.map Grid.ofRows
private theorem box27696_3_gram5_run0_eq : (box27696_3_gram4_left.bind (run row27696Orientation.signs 28 0x75a975b8b5a7a9b697b695b6b79676a59785a6759754976385639853a6538653548185ba75bab5a7a36575a3b5937563a3b8a6877386b376)) = box27696_3_gram5_run0 := by decide +kernel

private theorem box27696_3_gram5_run : box27696_3_gram4_left.bind (run row27696Orientation.signs 28 0x75a975b8b5a7a9b697b695b6b79676a59785a6759754976385639853a6538653548185ba75bab5a7a36575a3b5937563a3b8a6877386b376) = box27696_3_gram5_run0 :=
  box27696_3_gram5_run0_eq

def box27696_3_gram5 : Tree 12 := .close 28 0x75a975b8b5a7a9b697b695b6b79676a59785a6759754976385639853a6538653548185ba75bab5a7a36575a3b5937563a3b8a6877386b376
private theorem box27696_3_gram5_checked : box27696_3_gram5.checkToFrom row27696Orientation.signs (fun _ => false) box27696_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box27696_3_gram5_run (by decide +kernel)

private def box27696_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_3_gram4_right.bind (run row27696Orientation.signs 23 0x85baa3b8a895a3956185a3659853213085baa3b8a895b365b593a673985385baa3b8b365b5933276b3657386b576))).map Grid.toRows)
private def box27696_3_gram6_run0 : Option (Grid 12) := box27696_3_gram6_run0Rows.map Grid.ofRows
private theorem box27696_3_gram6_run0_eq : (box27696_3_gram4_right.bind (run row27696Orientation.signs 23 0x85baa3b8a895a3956185a3659853213085baa3b8a895b365b593a673985385baa3b8b365b5933276b3657386b576)) = box27696_3_gram6_run0 := by decide +kernel

private theorem box27696_3_gram6_run : box27696_3_gram4_right.bind (run row27696Orientation.signs 23 0x85baa3b8a895a3956185a3659853213085baa3b8a895b365b593a673985385baa3b8b365b5933276b3657386b576) = box27696_3_gram6_run0 :=
  box27696_3_gram6_run0_eq

private def box27696_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_3_gram6_run0 0 0 7 11 (-88303735957386) false).map Grid.toRows)
private def box27696_3_gram6_left : Option (Grid 12) := box27696_3_gram6_leftRows.map Grid.ofRows
private theorem box27696_3_gram6_left_eq : splitChild? row27696Orientation.signs box27696_3_gram6_run0 0 0 7 11 (-88303735957386) false = box27696_3_gram6_left := by decide +kernel

private def box27696_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_3_gram6_run0 0 0 7 11 (-88303735957386) true).map Grid.toRows)
private def box27696_3_gram6_right : Option (Grid 12) := box27696_3_gram6_rightRows.map Grid.ofRows
private theorem box27696_3_gram6_right_eq : splitChild? row27696Orientation.signs box27696_3_gram6_run0 0 0 7 11 (-88303735957386) true = box27696_3_gram6_right := by decide +kernel

private def box27696_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_3_gram6_left.bind (run row27696Orientation.signs 32 0x60536072503163b953a9a3b863a853a8b39885a7a9b695b6b5a6a38698a5a895a395a985709476a395a3a68385637563a95398539753a653865375ba63b985a953a9a3b873b8b3a8a8b7b3a7b58775a35073a8639853a65370626031))).map Grid.toRows)
private def box27696_3_gram7_run0 : Option (Grid 12) := box27696_3_gram7_run0Rows.map Grid.ofRows
private theorem box27696_3_gram7_run0_eq : (box27696_3_gram6_left.bind (run row27696Orientation.signs 32 0x60536072503163b953a9a3b863a853a8b39885a7a9b695b6b5a6a38698a5a895a395a985709476a395a3a68385637563a95398539753a653865375ba63b985a953a9a3b873b8b3a8a8b7b3a7b58775a35073a8639853a65370626031)) = box27696_3_gram7_run0 := by decide +kernel

private def box27696_3_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_3_gram7_run0.bind (run row27696Orientation.signs 14 0x60536072503163b953a9a3b863a853a8b39885a7a9b695b6b5a6a386))).map Grid.toRows)
private def box27696_3_gram7_run32 : Option (Grid 12) := box27696_3_gram7_run32Rows.map Grid.ofRows
private theorem box27696_3_gram7_run32_eq : (box27696_3_gram7_run0.bind (run row27696Orientation.signs 14 0x60536072503163b953a9a3b863a853a8b39885a7a9b695b6b5a6a386)) = box27696_3_gram7_run32 := by decide +kernel

private theorem box27696_3_gram7_run : box27696_3_gram6_left.bind (run row27696Orientation.signs 46 0x60536072503163b953a9a3b863a853a8b39885a7a9b695b6b5a6a38698a5a895a395a985709476a395a3a68385637563a95398539753a653865375ba63b985a953a9a3b873b8b3a8a8b7b3a7b58775a35073a8639853a65370626031) = box27696_3_gram7_run32 :=
  run_from_eq row27696Orientation.signs 32 14 0x60536072503163b953a9a3b863a853a8b39885a7a9b695b6b5a6a38698a5a895a395a985709476a395a3a68385637563a95398539753a653865375ba63b985a953a9a3b873b8b3a8a8b7b3a7b58775a35073a8639853a65370626031 box27696_3_gram7_run0_eq (box27696_3_gram7_run32_eq)

def box27696_3_gram7 : Tree 12 := .close 46 0x60536072503163b953a9a3b863a853a8b39885a7a9b695b6b5a6a38698a5a895a395a985709476a395a3a68385637563a95398539753a653865375ba63b985a953a9a3b873b8b3a8a8b7b3a7b58775a35073a8639853a65370626031
private theorem box27696_3_gram7_checked : box27696_3_gram7.checkToFrom row27696Orientation.signs (fun _ => false) box27696_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box27696_3_gram7_run (by decide +kernel)

private def box27696_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_3_gram6_right.bind (run row27696Orientation.signs 21 0x84a79740a4b7a4b270626031a2877385618597a375a3a653321085baa3b8a8b782b742b7826121303210))).map Grid.toRows)
private def box27696_3_gram8_run0 : Option (Grid 12) := box27696_3_gram8_run0Rows.map Grid.ofRows
private theorem box27696_3_gram8_run0_eq : (box27696_3_gram6_right.bind (run row27696Orientation.signs 21 0x84a79740a4b7a4b270626031a2877385618597a375a3a653321085baa3b8a8b782b742b7826121303210)) = box27696_3_gram8_run0 := by decide +kernel

private theorem box27696_3_gram8_run : box27696_3_gram6_right.bind (run row27696Orientation.signs 21 0x84a79740a4b7a4b270626031a2877385618597a375a3a653321085baa3b8a8b782b742b7826121303210) = box27696_3_gram8_run0 :=
  box27696_3_gram8_run0_eq

private def box27696_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_3_gram8_run0 0 0 6 7 (79990883837332) false).map Grid.toRows)
private def box27696_3_gram8_left : Option (Grid 12) := box27696_3_gram8_leftRows.map Grid.ofRows
private theorem box27696_3_gram8_left_eq : splitChild? row27696Orientation.signs box27696_3_gram8_run0 0 0 6 7 (79990883837332) false = box27696_3_gram8_left := by decide +kernel

private def box27696_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_3_gram8_run0 0 0 6 7 (79990883837332) true).map Grid.toRows)
private def box27696_3_gram8_right : Option (Grid 12) := box27696_3_gram8_rightRows.map Grid.ofRows
private theorem box27696_3_gram8_right_eq : splitChild? row27696Orientation.signs box27696_3_gram8_run0 0 0 6 7 (79990883837332) true = box27696_3_gram8_right := by decide +kernel

private def box27696_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_3_gram8_left.bind (run row27696Orientation.signs 15 0x9765759495747563548185ba75ba549797b695b6b5a67386b576a6737563))).map Grid.toRows)
private def box27696_3_gram9_run0 : Option (Grid 12) := box27696_3_gram9_run0Rows.map Grid.ofRows
private theorem box27696_3_gram9_run0_eq : (box27696_3_gram8_left.bind (run row27696Orientation.signs 15 0x9765759495747563548185ba75ba549797b695b6b5a67386b576a6737563)) = box27696_3_gram9_run0 := by decide +kernel

private theorem box27696_3_gram9_run : box27696_3_gram8_left.bind (run row27696Orientation.signs 15 0x9765759495747563548185ba75ba549797b695b6b5a67386b576a6737563) = box27696_3_gram9_run0 :=
  box27696_3_gram9_run0_eq

def box27696_3_gram9 : Tree 12 := .close 15 0x9765759495747563548185ba75ba549797b695b6b5a67386b576a6737563
private theorem box27696_3_gram9_checked : box27696_3_gram9.checkToFrom row27696Orientation.signs (fun _ => false) box27696_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box27696_3_gram9_run (by decide +kernel)

private def box27696_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_3_gram8_right.bind (run row27696Orientation.signs 11 0x819661a5a1958195a174917498537162213097b63276))).map Grid.toRows)
private def box27696_3_gram10_run0 : Option (Grid 12) := box27696_3_gram10_run0Rows.map Grid.ofRows
private theorem box27696_3_gram10_run0_eq : (box27696_3_gram8_right.bind (run row27696Orientation.signs 11 0x819661a5a1958195a174917498537162213097b63276)) = box27696_3_gram10_run0 := by decide +kernel

private theorem box27696_3_gram10_run : box27696_3_gram8_right.bind (run row27696Orientation.signs 11 0x819661a5a1958195a174917498537162213097b63276) = box27696_3_gram10_run0 :=
  box27696_3_gram10_run0_eq

def box27696_3_gram10 : Tree 12 := .close 11 0x819661a5a1958195a174917498537162213097b63276
private theorem box27696_3_gram10_checked : box27696_3_gram10.checkToFrom row27696Orientation.signs (fun _ => false) box27696_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box27696_3_gram10_run (by decide +kernel)

def box27696_3_gram8 : Tree 12 := .split 21 0x84a79740a4b7a4b270626031a2877385618597a375a3a653321085baa3b8a8b782b742b7826121303210 6 7 (79990883837332) box27696_3_gram9 box27696_3_gram10
private theorem box27696_3_gram8_checked : box27696_3_gram8.checkToFrom row27696Orientation.signs (fun _ => false) box27696_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box27696_3_gram8_run box27696_3_gram8_left_eq box27696_3_gram8_right_eq box27696_3_gram9_checked box27696_3_gram10_checked

def box27696_3_gram6 : Tree 12 := .split 23 0x85baa3b8a895a3956185a3659853213085baa3b8a895b365b593a673985385baa3b8b365b5933276b3657386b576 7 11 (-88303735957386) box27696_3_gram7 box27696_3_gram8
private theorem box27696_3_gram6_checked : box27696_3_gram6.checkToFrom row27696Orientation.signs (fun _ => false) box27696_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box27696_3_gram6_run box27696_3_gram6_left_eq box27696_3_gram6_right_eq box27696_3_gram7_checked box27696_3_gram8_checked

def box27696_3_gram4 : Tree 12 := .split 2 0x75baa8b7 6 7 (59295569200858) box27696_3_gram5 box27696_3_gram6
private theorem box27696_3_gram4_checked : box27696_3_gram4.checkToFrom row27696Orientation.signs (fun _ => false) box27696_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box27696_3_gram4_run box27696_3_gram4_left_eq box27696_3_gram4_right_eq box27696_3_gram5_checked box27696_3_gram6_checked

private def box27696_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_3_gram3_right.bind (run row27696Orientation.signs 32 0x1094918490749153706240626031403176ba53a9a3b86498a8b742b784a743a7649797b695b69186b576a39564857385618597a395a375a3a673a9539853a65386536072548176ba85ba53a9a3b873b8b7a8b3a8a8b7a4b7b5a6a3957094a653a4b8a3b8b7a8a8b797b6b376))).map Grid.toRows)
private def box27696_3_gram11_run0 : Option (Grid 12) := box27696_3_gram11_run0Rows.map Grid.ofRows
private theorem box27696_3_gram11_run0_eq : (box27696_3_gram3_right.bind (run row27696Orientation.signs 32 0x1094918490749153706240626031403176ba53a9a3b86498a8b742b784a743a7649797b695b69186b576a39564857385618597a395a375a3a673a9539853a65386536072548176ba85ba53a9a3b873b8b7a8b3a8a8b7a4b7b5a6a3957094a653a4b8a3b8b7a8a8b797b6b376)) = box27696_3_gram11_run0 := by decide +kernel

private def box27696_3_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_3_gram11_run0.bind (run row27696Orientation.signs 22 0x1094918490749153706240626031403176ba53a9a3b86498a8b742b784a743a7649797b695b69186b576a395))).map Grid.toRows)
private def box27696_3_gram11_run32 : Option (Grid 12) := box27696_3_gram11_run32Rows.map Grid.ofRows
private theorem box27696_3_gram11_run32_eq : (box27696_3_gram11_run0.bind (run row27696Orientation.signs 22 0x1094918490749153706240626031403176ba53a9a3b86498a8b742b784a743a7649797b695b69186b576a395)) = box27696_3_gram11_run32 := by decide +kernel

private theorem box27696_3_gram11_run : box27696_3_gram3_right.bind (run row27696Orientation.signs 54 0x1094918490749153706240626031403176ba53a9a3b86498a8b742b784a743a7649797b695b69186b576a39564857385618597a395a375a3a673a9539853a65386536072548176ba85ba53a9a3b873b8b7a8b3a8a8b7a4b7b5a6a3957094a653a4b8a3b8b7a8a8b797b6b376) = box27696_3_gram11_run32 :=
  run_from_eq row27696Orientation.signs 32 22 0x1094918490749153706240626031403176ba53a9a3b86498a8b742b784a743a7649797b695b69186b576a39564857385618597a395a375a3a673a9539853a65386536072548176ba85ba53a9a3b873b8b7a8b3a8a8b7a4b7b5a6a3957094a653a4b8a3b8b7a8a8b797b6b376 box27696_3_gram11_run0_eq (box27696_3_gram11_run32_eq)

def box27696_3_gram11 : Tree 12 := .close 54 0x1094918490749153706240626031403176ba53a9a3b86498a8b742b784a743a7649797b695b69186b576a39564857385618597a395a375a3a673a9539853a65386536072548176ba85ba53a9a3b873b8b7a8b3a8a8b7a4b7b5a6a3957094a653a4b8a3b8b7a8a8b797b6b376
private theorem box27696_3_gram11_checked : box27696_3_gram11.checkToFrom row27696Orientation.signs (fun _ => false) box27696_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box27696_3_gram11_run (by decide +kernel)

def box27696_3_gram3 : Tree 12 := .split 1 0x7386 7 11 (-64837470614227) box27696_3_gram4 box27696_3_gram11
private theorem box27696_3_gram3_checked : box27696_3_gram3.checkToFrom row27696Orientation.signs (fun _ => false) box27696_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box27696_3_gram3_run box27696_3_gram3_left_eq box27696_3_gram3_right_eq box27696_3_gram4_checked box27696_3_gram11_checked

private def box27696_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_3_gram2_right.bind (run row27696Orientation.signs 32 0x431043a740a7a4977395a095a97490749762706292a0a490a470974070a960a9a0977596a0955073a6537062a0516031974050a9a3b87385618597a3a863a653a07270627361a0515041603185baa3b8a1866185b593a863a65385baa3b8a895a395b365a365b5939853a653548185baa3b8b365b593b365b5767563a672))).map Grid.toRows)
private def box27696_3_gram12_run0 : Option (Grid 12) := box27696_3_gram12_run0Rows.map Grid.ofRows
private theorem box27696_3_gram12_run0_eq : (box27696_3_gram2_right.bind (run row27696Orientation.signs 32 0x431043a740a7a4977395a095a97490749762706292a0a490a470974070a960a9a0977596a0955073a6537062a0516031974050a9a3b87385618597a3a863a653a07270627361a0515041603185baa3b8a1866185b593a863a65385baa3b8a895a395b365a365b5939853a653548185baa3b8b365b593b365b5767563a672)) = box27696_3_gram12_run0 := by decide +kernel

private def box27696_3_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_3_gram12_run0.bind (run row27696Orientation.signs 31 0x431043a740a7a4977395a095a97490749762706292a0a490a470974070a960a9a0977596a0955073a6537062a0516031974050a9a3b87385618597a3a863))).map Grid.toRows)
private def box27696_3_gram12_run32 : Option (Grid 12) := box27696_3_gram12_run32Rows.map Grid.ofRows
private theorem box27696_3_gram12_run32_eq : (box27696_3_gram12_run0.bind (run row27696Orientation.signs 31 0x431043a740a7a4977395a095a97490749762706292a0a490a470974070a960a9a0977596a0955073a6537062a0516031974050a9a3b87385618597a3a863)) = box27696_3_gram12_run32 := by decide +kernel

private theorem box27696_3_gram12_run : box27696_3_gram2_right.bind (run row27696Orientation.signs 63 0x431043a740a7a4977395a095a97490749762706292a0a490a470974070a960a9a0977596a0955073a6537062a0516031974050a9a3b87385618597a3a863a653a07270627361a0515041603185baa3b8a1866185b593a863a65385baa3b8a895a395b365a365b5939853a653548185baa3b8b365b593b365b5767563a672) = box27696_3_gram12_run32 :=
  run_from_eq row27696Orientation.signs 32 31 0x431043a740a7a4977395a095a97490749762706292a0a490a470974070a960a9a0977596a0955073a6537062a0516031974050a9a3b87385618597a3a863a653a07270627361a0515041603185baa3b8a1866185b593a863a65385baa3b8a895a395b365a365b5939853a653548185baa3b8b365b593b365b5767563a672 box27696_3_gram12_run0_eq (box27696_3_gram12_run32_eq)

def box27696_3_gram12 : Tree 12 := .close 63 0x431043a740a7a4977395a095a97490749762706292a0a490a470974070a960a9a0977596a0955073a6537062a0516031974050a9a3b87385618597a3a863a653a07270627361a0515041603185baa3b8a1866185b593a863a65385baa3b8a895a395b365a365b5939853a653548185baa3b8b365b593b365b5767563a672
private theorem box27696_3_gram12_checked : box27696_3_gram12.checkToFrom row27696Orientation.signs (fun _ => false) box27696_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box27696_3_gram12_run (by decide +kernel)

def box27696_3_gram2 : Tree 12 := .split 1 0xa8b7 6 7 (100686198473807) box27696_3_gram3 box27696_3_gram12
private theorem box27696_3_gram2_checked : box27696_3_gram2.checkToFrom row27696Orientation.signs (fun _ => false) box27696_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27696_3_gram2_run box27696_3_gram2_left_eq box27696_3_gram2_right_eq box27696_3_gram3_checked box27696_3_gram12_checked

def box27696_3_gram0 : Tree 12 := .split 8 0xb586b386a69573959863856376818531 7 11 (-111770001300544) box27696_3_gram1 box27696_3_gram2
private theorem box27696_3_gram0_checked : box27696_3_gram0.checkToFrom row27696Orientation.signs (fun _ => false) box27696_3_start = true :=
  Tree.checkToFrom_split_eq box27696_3_gram0_run box27696_3_gram0_left_eq box27696_3_gram0_right_eq box27696_3_gram1_checked box27696_3_gram2_checked

def box27696_3 : CoherenceTree 12 := .box box27696_3_gram0

theorem box27696_3_checked : box27696_3.withAngles row27696Pattern row27696Orientation.signs row27696Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27696Pattern) (s := row27696Orientation.signs) (cuts := row27696Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27696_3_gram0)
    box27696_3_start_eq box27696_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
