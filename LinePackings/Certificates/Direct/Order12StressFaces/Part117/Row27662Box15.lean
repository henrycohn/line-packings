module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27662Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27662Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27662 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27662_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27662Pattern row27662Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box27662_15_start : Option (Grid 12) := box27662_15_startRows.map Grid.ofRows
private theorem box27662_15_start_eq : (some (angleStart row27662Pattern row27662Cuts (209329421742506, 209698857649439))) = box27662_15_start := by decide +kernel

private def box27662_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_15_start.bind (run row27662Orientation.signs 10 0x9574a4815021215092b7b57697b4b38476b2a152))).map Grid.toRows)
private def box27662_15_gram0_run0 : Option (Grid 12) := box27662_15_gram0_run0Rows.map Grid.ofRows
private theorem box27662_15_gram0_run0_eq : (box27662_15_start.bind (run row27662Orientation.signs 10 0x9574a4815021215092b7b57697b4b38476b2a152)) = box27662_15_gram0_run0 := by decide +kernel

private theorem box27662_15_gram0_run : box27662_15_start.bind (run row27662Orientation.signs 10 0x9574a4815021215092b7b57697b4b38476b2a152) = box27662_15_gram0_run0 :=
  box27662_15_gram0_run0_eq

private def box27662_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_15_gram0_run0 0 0 3 7 (119811137748307) false).map Grid.toRows)
private def box27662_15_gram0_left : Option (Grid 12) := box27662_15_gram0_leftRows.map Grid.ofRows
private theorem box27662_15_gram0_left_eq : splitChild? row27662Orientation.signs box27662_15_gram0_run0 0 0 3 7 (119811137748307) false = box27662_15_gram0_left := by decide +kernel

private def box27662_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_15_gram0_run0 0 0 3 7 (119811137748307) true).map Grid.toRows)
private def box27662_15_gram0_right : Option (Grid 12) := box27662_15_gram0_rightRows.map Grid.ofRows
private theorem box27662_15_gram0_right_eq : splitChild? row27662Orientation.signs box27662_15_gram0_run0 0 0 3 7 (119811137748307) true = box27662_15_gram0_right := by decide +kernel

private theorem box27662_15_gram1_run : box27662_15_gram0_left.bind (run row27662Orientation.signs 0 0x0) = box27662_15_gram0_left :=
  run_from_zero row27662Orientation.signs 0 box27662_15_gram0_left

private def box27662_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_15_gram0_left 0 0 1 7 (-113420556629608) false).map Grid.toRows)
private def box27662_15_gram1_left : Option (Grid 12) := box27662_15_gram1_leftRows.map Grid.ofRows
private theorem box27662_15_gram1_left_eq : splitChild? row27662Orientation.signs box27662_15_gram0_left 0 0 1 7 (-113420556629608) false = box27662_15_gram1_left := by decide +kernel

private def box27662_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_15_gram0_left 0 0 1 7 (-113420556629608) true).map Grid.toRows)
private def box27662_15_gram1_right : Option (Grid 12) := box27662_15_gram1_rightRows.map Grid.ofRows
private theorem box27662_15_gram1_right_eq : splitChild? row27662Orientation.signs box27662_15_gram0_left 0 0 1 7 (-113420556629608) true = box27662_15_gram1_right := by decide +kernel

private def box27662_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_15_gram1_left.bind (run row27662Orientation.signs 3 0x312032a88271))).map Grid.toRows)
private def box27662_15_gram2_run0 : Option (Grid 12) := box27662_15_gram2_run0Rows.map Grid.ofRows
private theorem box27662_15_gram2_run0_eq : (box27662_15_gram1_left.bind (run row27662Orientation.signs 3 0x312032a88271)) = box27662_15_gram2_run0 := by decide +kernel

private theorem box27662_15_gram2_run : box27662_15_gram1_left.bind (run row27662Orientation.signs 3 0x312032a88271) = box27662_15_gram2_run0 :=
  box27662_15_gram2_run0_eq

def box27662_15_gram2 : Tree 12 := .close 3 0x312032a88271
private theorem box27662_15_gram2_checked : box27662_15_gram2.checkToFrom row27662Orientation.signs (fun _ => false) box27662_15_gram1_left = true :=
  Tree.checkToFrom_close_eq box27662_15_gram2_run (by decide +kernel)

private def box27662_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_15_gram1_right.bind (run row27662Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27662_15_gram3_run0 : Option (Grid 12) := box27662_15_gram3_run0Rows.map Grid.ofRows
private theorem box27662_15_gram3_run0_eq : (box27662_15_gram1_right.bind (run row27662Orientation.signs 1 0x5471)) = box27662_15_gram3_run0 := by decide +kernel

private theorem box27662_15_gram3_run : box27662_15_gram1_right.bind (run row27662Orientation.signs 1 0x5471) = box27662_15_gram3_run0 :=
  box27662_15_gram3_run0_eq

private def box27662_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_15_gram3_run0 0 0 3 7 (76782510662599) false).map Grid.toRows)
private def box27662_15_gram3_left : Option (Grid 12) := box27662_15_gram3_leftRows.map Grid.ofRows
private theorem box27662_15_gram3_left_eq : splitChild? row27662Orientation.signs box27662_15_gram3_run0 0 0 3 7 (76782510662599) false = box27662_15_gram3_left := by decide +kernel

private def box27662_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_15_gram3_run0 0 0 3 7 (76782510662599) true).map Grid.toRows)
private def box27662_15_gram3_right : Option (Grid 12) := box27662_15_gram3_rightRows.map Grid.ofRows
private theorem box27662_15_gram3_right_eq : splitChild? row27662Orientation.signs box27662_15_gram3_run0 0 0 3 7 (76782510662599) true = box27662_15_gram3_right := by decide +kernel

private def box27662_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_15_gram3_left.bind (run row27662Orientation.signs 32 0x543043b9b4a8b387ba75a475b59354735043405195415021435021505430531043b9b7a8b4a8b387ba7391435043b48150212150543043b9b7a8b5a8b4a885a7b497b387b193a783ba73914343b9b7a8b4a873a8b387a475a783ba73a753))).map Grid.toRows)
private def box27662_15_gram4_run0 : Option (Grid 12) := box27662_15_gram4_run0Rows.map Grid.ofRows
private theorem box27662_15_gram4_run0_eq : (box27662_15_gram3_left.bind (run row27662Orientation.signs 32 0x543043b9b4a8b387ba75a475b59354735043405195415021435021505430531043b9b7a8b4a8b387ba7391435043b48150212150543043b9b7a8b5a8b4a885a7b497b387b193a783ba73914343b9b7a8b4a873a8b387a475a783ba73a753)) = box27662_15_gram4_run0 := by decide +kernel

private def box27662_15_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_15_gram4_run0.bind (run row27662Orientation.signs 15 0x543043b9b4a8b387ba75a475b59354735043405195415021435021505430))).map Grid.toRows)
private def box27662_15_gram4_run32 : Option (Grid 12) := box27662_15_gram4_run32Rows.map Grid.ofRows
private theorem box27662_15_gram4_run32_eq : (box27662_15_gram4_run0.bind (run row27662Orientation.signs 15 0x543043b9b4a8b387ba75a475b59354735043405195415021435021505430)) = box27662_15_gram4_run32 := by decide +kernel

private theorem box27662_15_gram4_run : box27662_15_gram3_left.bind (run row27662Orientation.signs 47 0x543043b9b4a8b387ba75a475b59354735043405195415021435021505430531043b9b7a8b4a8b387ba7391435043b48150212150543043b9b7a8b5a8b4a885a7b497b387b193a783ba73914343b9b7a8b4a873a8b387a475a783ba73a753) = box27662_15_gram4_run32 :=
  run_from_eq row27662Orientation.signs 32 15 0x543043b9b4a8b387ba75a475b59354735043405195415021435021505430531043b9b7a8b4a8b387ba7391435043b48150212150543043b9b7a8b5a8b4a885a7b497b387b193a783ba73914343b9b7a8b4a873a8b387a475a783ba73a753 box27662_15_gram4_run0_eq (box27662_15_gram4_run32_eq)

def box27662_15_gram4 : Tree 12 := .close 47 0x543043b9b4a8b387ba75a475b59354735043405195415021435021505430531043b9b7a8b4a8b387ba7391435043b48150212150543043b9b7a8b5a8b4a885a7b497b387b193a783ba73914343b9b7a8b4a873a8b387a475a783ba73a753
private theorem box27662_15_gram4_checked : box27662_15_gram4.checkToFrom row27662Orientation.signs (fun _ => false) box27662_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box27662_15_gram4_run (by decide +kernel)

private theorem box27662_15_gram5_run : box27662_15_gram3_right.bind (run row27662Orientation.signs 0 0x0) = box27662_15_gram3_right :=
  run_from_zero row27662Orientation.signs 0 box27662_15_gram3_right

private def box27662_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_15_gram3_right 0 0 1 7 (-71648464291605) false).map Grid.toRows)
private def box27662_15_gram5_left : Option (Grid 12) := box27662_15_gram5_leftRows.map Grid.ofRows
private theorem box27662_15_gram5_left_eq : splitChild? row27662Orientation.signs box27662_15_gram3_right 0 0 1 7 (-71648464291605) false = box27662_15_gram5_left := by decide +kernel

private def box27662_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_15_gram3_right 0 0 1 7 (-71648464291605) true).map Grid.toRows)
private def box27662_15_gram5_right : Option (Grid 12) := box27662_15_gram5_rightRows.map Grid.ofRows
private theorem box27662_15_gram5_right_eq : splitChild? row27662Orientation.signs box27662_15_gram3_right 0 0 1 7 (-71648464291605) true = box27662_15_gram5_right := by decide +kernel

private def box27662_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_15_gram5_left.bind (run row27662Orientation.signs 9 0x3210502121303210213085a2ba8282713271))).map Grid.toRows)
private def box27662_15_gram6_run0 : Option (Grid 12) := box27662_15_gram6_run0Rows.map Grid.ofRows
private theorem box27662_15_gram6_run0_eq : (box27662_15_gram5_left.bind (run row27662Orientation.signs 9 0x3210502121303210213085a2ba8282713271)) = box27662_15_gram6_run0 := by decide +kernel

private theorem box27662_15_gram6_run : box27662_15_gram5_left.bind (run row27662Orientation.signs 9 0x3210502121303210213085a2ba8282713271) = box27662_15_gram6_run0 :=
  box27662_15_gram6_run0_eq

private def box27662_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_15_gram6_run0 0 0 3 7 (98296824205453) false).map Grid.toRows)
private def box27662_15_gram6_left : Option (Grid 12) := box27662_15_gram6_leftRows.map Grid.ofRows
private theorem box27662_15_gram6_left_eq : splitChild? row27662Orientation.signs box27662_15_gram6_run0 0 0 3 7 (98296824205453) false = box27662_15_gram6_left := by decide +kernel

private def box27662_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_15_gram6_run0 0 0 3 7 (98296824205453) true).map Grid.toRows)
private def box27662_15_gram6_right : Option (Grid 12) := box27662_15_gram6_rightRows.map Grid.ofRows
private theorem box27662_15_gram6_right_eq : splitChild? row27662Orientation.signs box27662_15_gram6_run0 0 0 3 7 (98296824205453) true = box27662_15_gram6_right := by decide +kernel

private def box27662_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_15_gram6_left.bind (run row27662Orientation.signs 9 0xb193a051b387a475a78395739173b0727031))).map Grid.toRows)
private def box27662_15_gram7_run0 : Option (Grid 12) := box27662_15_gram7_run0Rows.map Grid.ofRows
private theorem box27662_15_gram7_run0_eq : (box27662_15_gram6_left.bind (run row27662Orientation.signs 9 0xb193a051b387a475a78395739173b0727031)) = box27662_15_gram7_run0 := by decide +kernel

private theorem box27662_15_gram7_run : box27662_15_gram6_left.bind (run row27662Orientation.signs 9 0xb193a051b387a475a78395739173b0727031) = box27662_15_gram7_run0 :=
  box27662_15_gram7_run0_eq

private def box27662_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_15_gram7_run0 0 0 1 7 (-92534510460607) false).map Grid.toRows)
private def box27662_15_gram7_left : Option (Grid 12) := box27662_15_gram7_leftRows.map Grid.ofRows
private theorem box27662_15_gram7_left_eq : splitChild? row27662Orientation.signs box27662_15_gram7_run0 0 0 1 7 (-92534510460607) false = box27662_15_gram7_left := by decide +kernel

private def box27662_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_15_gram7_run0 0 0 1 7 (-92534510460607) true).map Grid.toRows)
private def box27662_15_gram7_right : Option (Grid 12) := box27662_15_gram7_rightRows.map Grid.ofRows
private theorem box27662_15_gram7_right_eq : splitChild? row27662Orientation.signs box27662_15_gram7_run0 0 0 1 7 (-92534510460607) true = box27662_15_gram7_right := by decide +kernel

private def box27662_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_15_gram7_left.bind (run row27662Orientation.signs 32 0x43b9b3a9a9b8b4a8b3a8b3a7b497ba75a47598a3b593a953a753b321a32153214350a9409540a93021303210b7a8b5a8b1a8b1a2b281a2815271a0519741a0314031a7215021435021303210b187a175a084917321738073504385a2ba827032a78154714371827132717031))).map Grid.toRows)
private def box27662_15_gram8_run0 : Option (Grid 12) := box27662_15_gram8_run0Rows.map Grid.ofRows
private theorem box27662_15_gram8_run0_eq : (box27662_15_gram7_left.bind (run row27662Orientation.signs 32 0x43b9b3a9a9b8b4a8b3a8b3a7b497ba75a47598a3b593a953a753b321a32153214350a9409540a93021303210b7a8b5a8b1a8b1a2b281a2815271a0519741a0314031a7215021435021303210b187a175a084917321738073504385a2ba827032a78154714371827132717031)) = box27662_15_gram8_run0 := by decide +kernel

private def box27662_15_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_15_gram8_run0.bind (run row27662Orientation.signs 22 0x43b9b3a9a9b8b4a8b3a8b3a7b497ba75a47598a3b593a953a753b321a32153214350a9409540a93021303210))).map Grid.toRows)
private def box27662_15_gram8_run32 : Option (Grid 12) := box27662_15_gram8_run32Rows.map Grid.ofRows
private theorem box27662_15_gram8_run32_eq : (box27662_15_gram8_run0.bind (run row27662Orientation.signs 22 0x43b9b3a9a9b8b4a8b3a8b3a7b497ba75a47598a3b593a953a753b321a32153214350a9409540a93021303210)) = box27662_15_gram8_run32 := by decide +kernel

private theorem box27662_15_gram8_run : box27662_15_gram7_left.bind (run row27662Orientation.signs 54 0x43b9b3a9a9b8b4a8b3a8b3a7b497ba75a47598a3b593a953a753b321a32153214350a9409540a93021303210b7a8b5a8b1a8b1a2b281a2815271a0519741a0314031a7215021435021303210b187a175a084917321738073504385a2ba827032a78154714371827132717031) = box27662_15_gram8_run32 :=
  run_from_eq row27662Orientation.signs 32 22 0x43b9b3a9a9b8b4a8b3a8b3a7b497ba75a47598a3b593a953a753b321a32153214350a9409540a93021303210b7a8b5a8b1a8b1a2b281a2815271a0519741a0314031a7215021435021303210b187a175a084917321738073504385a2ba827032a78154714371827132717031 box27662_15_gram8_run0_eq (box27662_15_gram8_run32_eq)

def box27662_15_gram8 : Tree 12 := .close 54 0x43b9b3a9a9b8b4a8b3a8b3a7b497ba75a47598a3b593a953a753b321a32153214350a9409540a93021303210b7a8b5a8b1a8b1a2b281a2815271a0519741a0314031a7215021435021303210b187a175a084917321738073504385a2ba827032a78154714371827132717031
private theorem box27662_15_gram8_checked : box27662_15_gram8.checkToFrom row27662Orientation.signs (fun _ => false) box27662_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box27662_15_gram8_run (by decide +kernel)

private def box27662_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_15_gram7_right.bind (run row27662Orientation.signs 3 0x4350b1875471))).map Grid.toRows)
private def box27662_15_gram9_run0 : Option (Grid 12) := box27662_15_gram9_run0Rows.map Grid.ofRows
private theorem box27662_15_gram9_run0_eq : (box27662_15_gram7_right.bind (run row27662Orientation.signs 3 0x4350b1875471)) = box27662_15_gram9_run0 := by decide +kernel

private theorem box27662_15_gram9_run : box27662_15_gram7_right.bind (run row27662Orientation.signs 3 0x4350b1875471) = box27662_15_gram9_run0 :=
  box27662_15_gram9_run0_eq

private def box27662_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_15_gram9_run0 0 0 3 7 (87539667434026) false).map Grid.toRows)
private def box27662_15_gram9_left : Option (Grid 12) := box27662_15_gram9_leftRows.map Grid.ofRows
private theorem box27662_15_gram9_left_eq : splitChild? row27662Orientation.signs box27662_15_gram9_run0 0 0 3 7 (87539667434026) false = box27662_15_gram9_left := by decide +kernel

private def box27662_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_15_gram9_run0 0 0 3 7 (87539667434026) true).map Grid.toRows)
private def box27662_15_gram9_right : Option (Grid 12) := box27662_15_gram9_rightRows.map Grid.ofRows
private theorem box27662_15_gram9_right_eq : splitChild? row27662Orientation.signs box27662_15_gram9_run0 0 0 3 7 (87539667434026) true = box27662_15_gram9_right := by decide +kernel

private def box27662_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_15_gram9_left.bind (run row27662Orientation.signs 32 0xb490b45040b9b4a8a475b094b493a783b083b57354735043ba81b081b371403143b9b7a8b5a8b4a8b1a8b3a7b1a7a387a475a175a783ba73857381738073a75353717031))).map Grid.toRows)
private def box27662_15_gram10_run0 : Option (Grid 12) := box27662_15_gram10_run0Rows.map Grid.ofRows
private theorem box27662_15_gram10_run0_eq : (box27662_15_gram9_left.bind (run row27662Orientation.signs 32 0xb490b45040b9b4a8a475b094b493a783b083b57354735043ba81b081b371403143b9b7a8b5a8b4a8b1a8b3a7b1a7a387a475a175a783ba73857381738073a75353717031)) = box27662_15_gram10_run0 := by decide +kernel

private def box27662_15_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_15_gram10_run0.bind (run row27662Orientation.signs 2 0xb490b450))).map Grid.toRows)
private def box27662_15_gram10_run32 : Option (Grid 12) := box27662_15_gram10_run32Rows.map Grid.ofRows
private theorem box27662_15_gram10_run32_eq : (box27662_15_gram10_run0.bind (run row27662Orientation.signs 2 0xb490b450)) = box27662_15_gram10_run32 := by decide +kernel

private theorem box27662_15_gram10_run : box27662_15_gram9_left.bind (run row27662Orientation.signs 34 0xb490b45040b9b4a8a475b094b493a783b083b57354735043ba81b081b371403143b9b7a8b5a8b4a8b1a8b3a7b1a7a387a475a175a783ba73857381738073a75353717031) = box27662_15_gram10_run32 :=
  run_from_eq row27662Orientation.signs 32 2 0xb490b45040b9b4a8a475b094b493a783b083b57354735043ba81b081b371403143b9b7a8b5a8b4a8b1a8b3a7b1a7a387a475a175a783ba73857381738073a75353717031 box27662_15_gram10_run0_eq (box27662_15_gram10_run32_eq)

def box27662_15_gram10 : Tree 12 := .close 34 0xb490b45040b9b4a8a475b094b493a783b083b57354735043ba81b081b371403143b9b7a8b5a8b4a8b1a8b3a7b1a7a387a475a175a783ba73857381738073a75353717031
private theorem box27662_15_gram10_checked : box27662_15_gram10.checkToFrom row27662Orientation.signs (fun _ => false) box27662_15_gram9_left = true :=
  Tree.checkToFrom_close_eq box27662_15_gram10_run (by decide +kernel)

private def box27662_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_15_gram9_right.bind (run row27662Orientation.signs 32 0x43baa3b943b9b4a8a3b7b3a7b395ba75a975a47597b4b394a781a481a751b54195b0b49043b9a9b8a1b8b7a8b4a8b095ba75a475b375a175b194a781a481b081b541b490a1b8b095b175b194b094b59380737032b081b490984095403210b5a8b4a8b497a475b175b094b593ba7385738073a75397537032b081537153414031502121303210b5a8b4a8b497a475b175b593ba738073a7539753703243715321435021303210b5a885719541854150212130a7839573857391738173b0735043437132717031))).map Grid.toRows)
private def box27662_15_gram11_run0 : Option (Grid 12) := box27662_15_gram11_run0Rows.map Grid.ofRows
private theorem box27662_15_gram11_run0_eq : (box27662_15_gram9_right.bind (run row27662Orientation.signs 32 0x43baa3b943b9b4a8a3b7b3a7b395ba75a975a47597b4b394a781a481a751b54195b0b49043b9a9b8a1b8b7a8b4a8b095ba75a475b375a175b194a781a481b081b541b490a1b8b095b175b194b094b59380737032b081b490984095403210b5a8b4a8b497a475b175b094b593ba7385738073a75397537032b081537153414031502121303210b5a8b4a8b497a475b175b593ba738073a7539753703243715321435021303210b5a885719541854150212130a7839573857391738173b0735043437132717031)) = box27662_15_gram11_run0 := by decide +kernel

private def box27662_15_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_15_gram11_run0.bind (run row27662Orientation.signs 32 0x43baa3b943b9b4a8a3b7b3a7b395ba75a975a47597b4b394a781a481a751b54195b0b49043b9a9b8a1b8b7a8b4a8b095ba75a475b375a175b194a781a481b081b541b490a1b8b095b175b194b094b59380737032b081b490984095403210b5a8b4a8b497a475b175b094b593ba7385738073a75397537032b081537153414031502121303210))).map Grid.toRows)
private def box27662_15_gram11_run32 : Option (Grid 12) := box27662_15_gram11_run32Rows.map Grid.ofRows
private theorem box27662_15_gram11_run32_eq : (box27662_15_gram11_run0.bind (run row27662Orientation.signs 32 0x43baa3b943b9b4a8a3b7b3a7b395ba75a975a47597b4b394a781a481a751b54195b0b49043b9a9b8a1b8b7a8b4a8b095ba75a475b375a175b194a781a481b081b541b490a1b8b095b175b194b094b59380737032b081b490984095403210b5a8b4a8b497a475b175b094b593ba7385738073a75397537032b081537153414031502121303210)) = box27662_15_gram11_run32 := by decide +kernel

private def box27662_15_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_15_gram11_run32.bind (run row27662Orientation.signs 32 0x43baa3b943b9b4a8a3b7b3a7b395ba75a975a47597b4b394a781a481a751b54195b0b49043b9a9b8a1b8b7a8b4a8b095ba75a475b375a175b194a781a481b081b541b490a1b8))).map Grid.toRows)
private def box27662_15_gram11_run64 : Option (Grid 12) := box27662_15_gram11_run64Rows.map Grid.ofRows
private theorem box27662_15_gram11_run64_eq : (box27662_15_gram11_run32.bind (run row27662Orientation.signs 32 0x43baa3b943b9b4a8a3b7b3a7b395ba75a975a47597b4b394a781a481a751b54195b0b49043b9a9b8a1b8b7a8b4a8b095ba75a475b375a175b194a781a481b081b541b490a1b8)) = box27662_15_gram11_run64 := by decide +kernel

private def box27662_15_gram11_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_15_gram11_run64.bind (run row27662Orientation.signs 3 0x43baa3b943b9))).map Grid.toRows)
private def box27662_15_gram11_run96 : Option (Grid 12) := box27662_15_gram11_run96Rows.map Grid.ofRows
private theorem box27662_15_gram11_run96_eq : (box27662_15_gram11_run64.bind (run row27662Orientation.signs 3 0x43baa3b943b9)) = box27662_15_gram11_run96 := by decide +kernel

private theorem box27662_15_gram11_run : box27662_15_gram9_right.bind (run row27662Orientation.signs 99 0x43baa3b943b9b4a8a3b7b3a7b395ba75a975a47597b4b394a781a481a751b54195b0b49043b9a9b8a1b8b7a8b4a8b095ba75a475b375a175b194a781a481b081b541b490a1b8b095b175b194b094b59380737032b081b490984095403210b5a8b4a8b497a475b175b094b593ba7385738073a75397537032b081537153414031502121303210b5a8b4a8b497a475b175b593ba738073a7539753703243715321435021303210b5a885719541854150212130a7839573857391738173b0735043437132717031) = box27662_15_gram11_run96 :=
  run_from_eq row27662Orientation.signs 32 67 0x43baa3b943b9b4a8a3b7b3a7b395ba75a975a47597b4b394a781a481a751b54195b0b49043b9a9b8a1b8b7a8b4a8b095ba75a475b375a175b194a781a481b081b541b490a1b8b095b175b194b094b59380737032b081b490984095403210b5a8b4a8b497a475b175b094b593ba7385738073a75397537032b081537153414031502121303210b5a8b4a8b497a475b175b593ba738073a7539753703243715321435021303210b5a885719541854150212130a7839573857391738173b0735043437132717031 box27662_15_gram11_run0_eq (run_from_eq row27662Orientation.signs 32 35 0x43baa3b943b9b4a8a3b7b3a7b395ba75a975a47597b4b394a781a481a751b54195b0b49043b9a9b8a1b8b7a8b4a8b095ba75a475b375a175b194a781a481b081b541b490a1b8b095b175b194b094b59380737032b081b490984095403210b5a8b4a8b497a475b175b094b593ba7385738073a75397537032b081537153414031502121303210 box27662_15_gram11_run32_eq (run_from_eq row27662Orientation.signs 32 3 0x43baa3b943b9b4a8a3b7b3a7b395ba75a975a47597b4b394a781a481a751b54195b0b49043b9a9b8a1b8b7a8b4a8b095ba75a475b375a175b194a781a481b081b541b490a1b8 box27662_15_gram11_run64_eq (box27662_15_gram11_run96_eq)))

def box27662_15_gram11 : Tree 12 := .close 99 0x43baa3b943b9b4a8a3b7b3a7b395ba75a975a47597b4b394a781a481a751b54195b0b49043b9a9b8a1b8b7a8b4a8b095ba75a475b375a175b194a781a481b081b541b490a1b8b095b175b194b094b59380737032b081b490984095403210b5a8b4a8b497a475b175b094b593ba7385738073a75397537032b081537153414031502121303210b5a8b4a8b497a475b175b593ba738073a7539753703243715321435021303210b5a885719541854150212130a7839573857391738173b0735043437132717031
private theorem box27662_15_gram11_checked : box27662_15_gram11.checkToFrom row27662Orientation.signs (fun _ => false) box27662_15_gram9_right = true :=
  Tree.checkToFrom_close_eq box27662_15_gram11_run (by decide +kernel)

def box27662_15_gram9 : Tree 12 := .split 3 0x4350b1875471 3 7 (87539667434026) box27662_15_gram10 box27662_15_gram11
private theorem box27662_15_gram9_checked : box27662_15_gram9.checkToFrom row27662Orientation.signs (fun _ => false) box27662_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box27662_15_gram9_run box27662_15_gram9_left_eq box27662_15_gram9_right_eq box27662_15_gram10_checked box27662_15_gram11_checked

def box27662_15_gram7 : Tree 12 := .split 9 0xb193a051b387a475a78395739173b0727031 1 7 (-92534510460607) box27662_15_gram8 box27662_15_gram9
private theorem box27662_15_gram7_checked : box27662_15_gram7.checkToFrom row27662Orientation.signs (fun _ => false) box27662_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box27662_15_gram7_run box27662_15_gram7_left_eq box27662_15_gram7_right_eq box27662_15_gram8_checked box27662_15_gram9_checked

private def box27662_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_15_gram6_right.bind (run row27662Orientation.signs 32 0xb0a4b094a084a043904384a1ba81a481a451a0514031b490435043b9a3b8a1b8b4a8b1a8a475a175b394b194b09450438132a781a481b081a7514031b321b4904350213043b9a1b8b4a8b1a8a475a175b194b094a781a481b281b0815471a7514031b3215021b4904350a1b8b4a8b1a8a475a175b194813271328032a781a481b281b08154713210a1b8b4a8b1a8b497a475b175a175b194b094ba938273a953975381328032a781a481a7514031954021303210a9b8a1b8b5a8b4a8b497b197a475b175a17598a3ba938273a953a7539753504381327132a781a481547143714031852153214350954021303210a9b8a1b8b5a8b197b175b59385738273b073975350438132713254714371403153215021435021303210b5a898a3ba93857382737132437185215321502121303210a9b8a975b193a7539753a9827132954192315321983021303210b3979873957382739173217380735043b072437132717031))).map Grid.toRows)
private def box27662_15_gram12_run0 : Option (Grid 12) := box27662_15_gram12_run0Rows.map Grid.ofRows
private theorem box27662_15_gram12_run0_eq : (box27662_15_gram6_right.bind (run row27662Orientation.signs 32 0xb0a4b094a084a043904384a1ba81a481a451a0514031b490435043b9a3b8a1b8b4a8b1a8a475a175b394b194b09450438132a781a481b081a7514031b321b4904350213043b9a1b8b4a8b1a8a475a175b194b094a781a481b281b0815471a7514031b3215021b4904350a1b8b4a8b1a8a475a175b194813271328032a781a481b281b08154713210a1b8b4a8b1a8b497a475b175a175b194b094ba938273a953975381328032a781a481a7514031954021303210a9b8a1b8b5a8b4a8b497b197a475b175a17598a3ba938273a953a7539753504381327132a781a481547143714031852153214350954021303210a9b8a1b8b5a8b197b175b59385738273b073975350438132713254714371403153215021435021303210b5a898a3ba93857382737132437185215321502121303210a9b8a975b193a7539753a9827132954192315321983021303210b3979873957382739173217380735043b072437132717031)) = box27662_15_gram12_run0 := by decide +kernel

private def box27662_15_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_15_gram12_run0.bind (run row27662Orientation.signs 32 0xb0a4b094a084a043904384a1ba81a481a451a0514031b490435043b9a3b8a1b8b4a8b1a8a475a175b394b194b09450438132a781a481b081a7514031b321b4904350213043b9a1b8b4a8b1a8a475a175b194b094a781a481b281b0815471a7514031b3215021b4904350a1b8b4a8b1a8a475a175b194813271328032a781a481b281b08154713210a1b8b4a8b1a8b497a475b175a175b194b094ba938273a953975381328032a781a481a7514031954021303210a9b8a1b8b5a8b4a8b497b197a475b175a17598a3ba938273a953a7539753504381327132a781a481547143714031852153214350954021303210a9b8a1b8b5a8b197b175b59385738273b073975350438132713254714371403153215021435021303210b5a898a3ba9385738273))).map Grid.toRows)
private def box27662_15_gram12_run32 : Option (Grid 12) := box27662_15_gram12_run32Rows.map Grid.ofRows
private theorem box27662_15_gram12_run32_eq : (box27662_15_gram12_run0.bind (run row27662Orientation.signs 32 0xb0a4b094a084a043904384a1ba81a481a451a0514031b490435043b9a3b8a1b8b4a8b1a8a475a175b394b194b09450438132a781a481b081a7514031b321b4904350213043b9a1b8b4a8b1a8a475a175b194b094a781a481b281b0815471a7514031b3215021b4904350a1b8b4a8b1a8a475a175b194813271328032a781a481b281b08154713210a1b8b4a8b1a8b497a475b175a175b194b094ba938273a953975381328032a781a481a7514031954021303210a9b8a1b8b5a8b4a8b497b197a475b175a17598a3ba938273a953a7539753504381327132a781a481547143714031852153214350954021303210a9b8a1b8b5a8b197b175b59385738273b073975350438132713254714371403153215021435021303210b5a898a3ba9385738273)) = box27662_15_gram12_run32 := by decide +kernel

private def box27662_15_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_15_gram12_run32.bind (run row27662Orientation.signs 32 0xb0a4b094a084a043904384a1ba81a481a451a0514031b490435043b9a3b8a1b8b4a8b1a8a475a175b394b194b09450438132a781a481b081a7514031b321b4904350213043b9a1b8b4a8b1a8a475a175b194b094a781a481b281b0815471a7514031b3215021b4904350a1b8b4a8b1a8a475a175b194813271328032a781a481b281b08154713210a1b8b4a8b1a8b497a475b175a175b194b094ba938273a953975381328032a781a481a7514031954021303210a9b8a1b8b5a8b4a8b497b197a475b175a17598a3ba938273a953a7539753504381327132a781a481547143714031))).map Grid.toRows)
private def box27662_15_gram12_run64 : Option (Grid 12) := box27662_15_gram12_run64Rows.map Grid.ofRows
private theorem box27662_15_gram12_run64_eq : (box27662_15_gram12_run32.bind (run row27662Orientation.signs 32 0xb0a4b094a084a043904384a1ba81a481a451a0514031b490435043b9a3b8a1b8b4a8b1a8a475a175b394b194b09450438132a781a481b081a7514031b321b4904350213043b9a1b8b4a8b1a8a475a175b194b094a781a481b281b0815471a7514031b3215021b4904350a1b8b4a8b1a8a475a175b194813271328032a781a481b281b08154713210a1b8b4a8b1a8b497a475b175a175b194b094ba938273a953975381328032a781a481a7514031954021303210a9b8a1b8b5a8b4a8b497b197a475b175a17598a3ba938273a953a7539753504381327132a781a481547143714031)) = box27662_15_gram12_run64 := by decide +kernel

private def box27662_15_gram12_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_15_gram12_run64.bind (run row27662Orientation.signs 32 0xb0a4b094a084a043904384a1ba81a481a451a0514031b490435043b9a3b8a1b8b4a8b1a8a475a175b394b194b09450438132a781a481b081a7514031b321b4904350213043b9a1b8b4a8b1a8a475a175b194b094a781a481b281b0815471a7514031b3215021b4904350a1b8b4a8b1a8a475a175b194813271328032a781a481b281b08154713210a1b8b4a8b1a8b497a475b175a175b194b094ba938273a9539753))).map Grid.toRows)
private def box27662_15_gram12_run96 : Option (Grid 12) := box27662_15_gram12_run96Rows.map Grid.ofRows
private theorem box27662_15_gram12_run96_eq : (box27662_15_gram12_run64.bind (run row27662Orientation.signs 32 0xb0a4b094a084a043904384a1ba81a481a451a0514031b490435043b9a3b8a1b8b4a8b1a8a475a175b394b194b09450438132a781a481b081a7514031b321b4904350213043b9a1b8b4a8b1a8a475a175b194b094a781a481b281b0815471a7514031b3215021b4904350a1b8b4a8b1a8a475a175b194813271328032a781a481b281b08154713210a1b8b4a8b1a8b497a475b175a175b194b094ba938273a9539753)) = box27662_15_gram12_run96 := by decide +kernel

private def box27662_15_gram12_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_15_gram12_run96.bind (run row27662Orientation.signs 32 0xb0a4b094a084a043904384a1ba81a481a451a0514031b490435043b9a3b8a1b8b4a8b1a8a475a175b394b194b09450438132a781a481b081a7514031b321b4904350213043b9a1b8b4a8b1a8a475a175b194b094a781a481b281b0815471a7514031))).map Grid.toRows)
private def box27662_15_gram12_run128 : Option (Grid 12) := box27662_15_gram12_run128Rows.map Grid.ofRows
private theorem box27662_15_gram12_run128_eq : (box27662_15_gram12_run96.bind (run row27662Orientation.signs 32 0xb0a4b094a084a043904384a1ba81a481a451a0514031b490435043b9a3b8a1b8b4a8b1a8a475a175b394b194b09450438132a781a481b081a7514031b321b4904350213043b9a1b8b4a8b1a8a475a175b194b094a781a481b281b0815471a7514031)) = box27662_15_gram12_run128 := by decide +kernel

private def box27662_15_gram12_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_15_gram12_run128.bind (run row27662Orientation.signs 17 0xb0a4b094a084a043904384a1ba81a481a451a0514031b490435043b9a3b8a1b8b4a8))).map Grid.toRows)
private def box27662_15_gram12_run160 : Option (Grid 12) := box27662_15_gram12_run160Rows.map Grid.ofRows
private theorem box27662_15_gram12_run160_eq : (box27662_15_gram12_run128.bind (run row27662Orientation.signs 17 0xb0a4b094a084a043904384a1ba81a481a451a0514031b490435043b9a3b8a1b8b4a8)) = box27662_15_gram12_run160 := by decide +kernel

private theorem box27662_15_gram12_run : box27662_15_gram6_right.bind (run row27662Orientation.signs 177 0xb0a4b094a084a043904384a1ba81a481a451a0514031b490435043b9a3b8a1b8b4a8b1a8a475a175b394b194b09450438132a781a481b081a7514031b321b4904350213043b9a1b8b4a8b1a8a475a175b194b094a781a481b281b0815471a7514031b3215021b4904350a1b8b4a8b1a8a475a175b194813271328032a781a481b281b08154713210a1b8b4a8b1a8b497a475b175a175b194b094ba938273a953975381328032a781a481a7514031954021303210a9b8a1b8b5a8b4a8b497b197a475b175a17598a3ba938273a953a7539753504381327132a781a481547143714031852153214350954021303210a9b8a1b8b5a8b197b175b59385738273b073975350438132713254714371403153215021435021303210b5a898a3ba93857382737132437185215321502121303210a9b8a975b193a7539753a9827132954192315321983021303210b3979873957382739173217380735043b072437132717031) = box27662_15_gram12_run160 :=
  run_from_eq row27662Orientation.signs 32 145 0xb0a4b094a084a043904384a1ba81a481a451a0514031b490435043b9a3b8a1b8b4a8b1a8a475a175b394b194b09450438132a781a481b081a7514031b321b4904350213043b9a1b8b4a8b1a8a475a175b194b094a781a481b281b0815471a7514031b3215021b4904350a1b8b4a8b1a8a475a175b194813271328032a781a481b281b08154713210a1b8b4a8b1a8b497a475b175a175b194b094ba938273a953975381328032a781a481a7514031954021303210a9b8a1b8b5a8b4a8b497b197a475b175a17598a3ba938273a953a7539753504381327132a781a481547143714031852153214350954021303210a9b8a1b8b5a8b197b175b59385738273b073975350438132713254714371403153215021435021303210b5a898a3ba93857382737132437185215321502121303210a9b8a975b193a7539753a9827132954192315321983021303210b3979873957382739173217380735043b072437132717031 box27662_15_gram12_run0_eq (run_from_eq row27662Orientation.signs 32 113 0xb0a4b094a084a043904384a1ba81a481a451a0514031b490435043b9a3b8a1b8b4a8b1a8a475a175b394b194b09450438132a781a481b081a7514031b321b4904350213043b9a1b8b4a8b1a8a475a175b194b094a781a481b281b0815471a7514031b3215021b4904350a1b8b4a8b1a8a475a175b194813271328032a781a481b281b08154713210a1b8b4a8b1a8b497a475b175a175b194b094ba938273a953975381328032a781a481a7514031954021303210a9b8a1b8b5a8b4a8b497b197a475b175a17598a3ba938273a953a7539753504381327132a781a481547143714031852153214350954021303210a9b8a1b8b5a8b197b175b59385738273b073975350438132713254714371403153215021435021303210b5a898a3ba9385738273 box27662_15_gram12_run32_eq (run_from_eq row27662Orientation.signs 32 81 0xb0a4b094a084a043904384a1ba81a481a451a0514031b490435043b9a3b8a1b8b4a8b1a8a475a175b394b194b09450438132a781a481b081a7514031b321b4904350213043b9a1b8b4a8b1a8a475a175b194b094a781a481b281b0815471a7514031b3215021b4904350a1b8b4a8b1a8a475a175b194813271328032a781a481b281b08154713210a1b8b4a8b1a8b497a475b175a175b194b094ba938273a953975381328032a781a481a7514031954021303210a9b8a1b8b5a8b4a8b497b197a475b175a17598a3ba938273a953a7539753504381327132a781a481547143714031 box27662_15_gram12_run64_eq (run_from_eq row27662Orientation.signs 32 49 0xb0a4b094a084a043904384a1ba81a481a451a0514031b490435043b9a3b8a1b8b4a8b1a8a475a175b394b194b09450438132a781a481b081a7514031b321b4904350213043b9a1b8b4a8b1a8a475a175b194b094a781a481b281b0815471a7514031b3215021b4904350a1b8b4a8b1a8a475a175b194813271328032a781a481b281b08154713210a1b8b4a8b1a8b497a475b175a175b194b094ba938273a9539753 box27662_15_gram12_run96_eq (run_from_eq row27662Orientation.signs 32 17 0xb0a4b094a084a043904384a1ba81a481a451a0514031b490435043b9a3b8a1b8b4a8b1a8a475a175b394b194b09450438132a781a481b081a7514031b321b4904350213043b9a1b8b4a8b1a8a475a175b194b094a781a481b281b0815471a7514031 box27662_15_gram12_run128_eq (box27662_15_gram12_run160_eq)))))

def box27662_15_gram12 : Tree 12 := .close 177 0xb0a4b094a084a043904384a1ba81a481a451a0514031b490435043b9a3b8a1b8b4a8b1a8a475a175b394b194b09450438132a781a481b081a7514031b321b4904350213043b9a1b8b4a8b1a8a475a175b194b094a781a481b281b0815471a7514031b3215021b4904350a1b8b4a8b1a8a475a175b194813271328032a781a481b281b08154713210a1b8b4a8b1a8b497a475b175a175b194b094ba938273a953975381328032a781a481a7514031954021303210a9b8a1b8b5a8b4a8b497b197a475b175a17598a3ba938273a953a7539753504381327132a781a481547143714031852153214350954021303210a9b8a1b8b5a8b197b175b59385738273b073975350438132713254714371403153215021435021303210b5a898a3ba93857382737132437185215321502121303210a9b8a975b193a7539753a9827132954192315321983021303210b3979873957382739173217380735043b072437132717031
private theorem box27662_15_gram12_checked : box27662_15_gram12.checkToFrom row27662Orientation.signs (fun _ => false) box27662_15_gram6_right = true :=
  Tree.checkToFrom_close_eq box27662_15_gram12_run (by decide +kernel)

def box27662_15_gram6 : Tree 12 := .split 9 0x3210502121303210213085a2ba8282713271 3 7 (98296824205453) box27662_15_gram7 box27662_15_gram12
private theorem box27662_15_gram6_checked : box27662_15_gram6.checkToFrom row27662Orientation.signs (fun _ => false) box27662_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box27662_15_gram6_run box27662_15_gram6_left_eq box27662_15_gram6_right_eq box27662_15_gram7_checked box27662_15_gram12_checked

private def box27662_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_15_gram5_right.bind (run row27662Orientation.signs 2 0x51745471))).map Grid.toRows)
private def box27662_15_gram13_run0 : Option (Grid 12) := box27662_15_gram13_run0Rows.map Grid.ofRows
private theorem box27662_15_gram13_run0_eq : (box27662_15_gram5_right.bind (run row27662Orientation.signs 2 0x51745471)) = box27662_15_gram13_run0 := by decide +kernel

private theorem box27662_15_gram13_run : box27662_15_gram5_right.bind (run row27662Orientation.signs 2 0x51745471) = box27662_15_gram13_run0 :=
  box27662_15_gram13_run0_eq

def box27662_15_gram13 : Tree 12 := .close 2 0x51745471
private theorem box27662_15_gram13_checked : box27662_15_gram13.checkToFrom row27662Orientation.signs (fun _ => false) box27662_15_gram5_right = true :=
  Tree.checkToFrom_close_eq box27662_15_gram13_run (by decide +kernel)

def box27662_15_gram5 : Tree 12 := .split 0 0x0 1 7 (-71648464291605) box27662_15_gram6 box27662_15_gram13
private theorem box27662_15_gram5_checked : box27662_15_gram5.checkToFrom row27662Orientation.signs (fun _ => false) box27662_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box27662_15_gram5_run box27662_15_gram5_left_eq box27662_15_gram5_right_eq box27662_15_gram6_checked box27662_15_gram13_checked

def box27662_15_gram3 : Tree 12 := .split 1 0x5471 3 7 (76782510662599) box27662_15_gram4 box27662_15_gram5
private theorem box27662_15_gram3_checked : box27662_15_gram3.checkToFrom row27662Orientation.signs (fun _ => false) box27662_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box27662_15_gram3_run box27662_15_gram3_left_eq box27662_15_gram3_right_eq box27662_15_gram4_checked box27662_15_gram5_checked

def box27662_15_gram1 : Tree 12 := .split 0 0x0 1 7 (-113420556629608) box27662_15_gram2 box27662_15_gram3
private theorem box27662_15_gram1_checked : box27662_15_gram1.checkToFrom row27662Orientation.signs (fun _ => false) box27662_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box27662_15_gram1_run box27662_15_gram1_left_eq box27662_15_gram1_right_eq box27662_15_gram2_checked box27662_15_gram3_checked

private def box27662_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_15_gram0_right.bind (run row27662Orientation.signs 9 0x321032752150531052105094905495735473))).map Grid.toRows)
private def box27662_15_gram14_run0 : Option (Grid 12) := box27662_15_gram14_run0Rows.map Grid.ofRows
private theorem box27662_15_gram14_run0_eq : (box27662_15_gram0_right.bind (run row27662Orientation.signs 9 0x321032752150531052105094905495735473)) = box27662_15_gram14_run0 := by decide +kernel

private theorem box27662_15_gram14_run : box27662_15_gram0_right.bind (run row27662Orientation.signs 9 0x321032752150531052105094905495735473) = box27662_15_gram14_run0 :=
  box27662_15_gram14_run0_eq

def box27662_15_gram14 : Tree 12 := .close 9 0x321032752150531052105094905495735473
private theorem box27662_15_gram14_checked : box27662_15_gram14.checkToFrom row27662Orientation.signs (fun _ => false) box27662_15_gram0_right = true :=
  Tree.checkToFrom_close_eq box27662_15_gram14_run (by decide +kernel)

def box27662_15_gram0 : Tree 12 := .split 10 0x9574a4815021215092b7b57697b4b38476b2a152 3 7 (119811137748307) box27662_15_gram1 box27662_15_gram14
private theorem box27662_15_gram0_checked : box27662_15_gram0.checkToFrom row27662Orientation.signs (fun _ => false) box27662_15_start = true :=
  Tree.checkToFrom_split_eq box27662_15_gram0_run box27662_15_gram0_left_eq box27662_15_gram0_right_eq box27662_15_gram1_checked box27662_15_gram14_checked

def box27662_15 : CoherenceTree 12 := .box box27662_15_gram0

theorem box27662_15_checked : box27662_15.withAngles row27662Pattern row27662Orientation.signs row27662Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27662Pattern) (s := row27662Orientation.signs) (cuts := row27662Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27662_15_gram0)
    box27662_15_start_eq box27662_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
