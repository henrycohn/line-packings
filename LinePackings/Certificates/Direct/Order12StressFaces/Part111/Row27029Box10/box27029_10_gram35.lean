module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box10.Bounds

/-! # Gram checks for row 27029 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27029_10_gram35_run : box27029_10_gram15_right.bind (run row27029Orientation.signs 0 0x0) = box27029_10_gram15_right :=
  run_from_zero row27029Orientation.signs 0 box27029_10_gram15_right

private def box27029_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram15_right 0 0 1 11 (101240488248526) false).map Grid.toRows)
private def box27029_10_gram35_left : Option (Grid 12) := box27029_10_gram35_leftRows.map Grid.ofRows
private theorem box27029_10_gram35_left_eq : splitChild? row27029Orientation.signs box27029_10_gram15_right 0 0 1 11 (101240488248526) false = box27029_10_gram35_left := by decide +kernel

private def box27029_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram15_right 0 0 1 11 (101240488248526) true).map Grid.toRows)
private def box27029_10_gram35_right : Option (Grid 12) := box27029_10_gram35_rightRows.map Grid.ofRows
private theorem box27029_10_gram35_right_eq : splitChild? row27029Orientation.signs box27029_10_gram15_right 0 0 1 11 (101240488248526) true = box27029_10_gram35_right := by decide +kernel

private def box27029_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram35_left.bind (run row27029Orientation.signs 12 0xb251b051502121b0b210b031b041b431b253b751b451b051))).map Grid.toRows)
private def box27029_10_gram36_run0 : Option (Grid 12) := box27029_10_gram36_run0Rows.map Grid.ofRows
private theorem box27029_10_gram36_run0_eq : (box27029_10_gram35_left.bind (run row27029Orientation.signs 12 0xb251b051502121b0b210b031b041b431b253b751b451b051)) = box27029_10_gram36_run0 := by decide +kernel

private theorem box27029_10_gram36_run : box27029_10_gram35_left.bind (run row27029Orientation.signs 12 0xb251b051502121b0b210b031b041b431b253b751b451b051) = box27029_10_gram36_run0 :=
  box27029_10_gram36_run0_eq

private def box27029_10_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram36_run0 0 0 3 11 (-42841511524561) false).map Grid.toRows)
private def box27029_10_gram36_left : Option (Grid 12) := box27029_10_gram36_leftRows.map Grid.ofRows
private theorem box27029_10_gram36_left_eq : splitChild? row27029Orientation.signs box27029_10_gram36_run0 0 0 3 11 (-42841511524561) false = box27029_10_gram36_left := by decide +kernel

private def box27029_10_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram36_run0 0 0 3 11 (-42841511524561) true).map Grid.toRows)
private def box27029_10_gram36_right : Option (Grid 12) := box27029_10_gram36_rightRows.map Grid.ofRows
private theorem box27029_10_gram36_right_eq : splitChild? row27029Orientation.signs box27029_10_gram36_run0 0 0 3 11 (-42841511524561) true = box27029_10_gram36_right := by decide +kernel

private def box27029_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram36_left.bind (run row27029Orientation.signs 21 0xb251425121b0541095bab9a3a3b1a3b8a175a3b7a3b573b5a1b571b5ba75a394b78193b481b3b431b031))).map Grid.toRows)
private def box27029_10_gram37_run0 : Option (Grid 12) := box27029_10_gram37_run0Rows.map Grid.ofRows
private theorem box27029_10_gram37_run0_eq : (box27029_10_gram36_left.bind (run row27029Orientation.signs 21 0xb251425121b0541095bab9a3a3b1a3b8a175a3b7a3b573b5a1b571b5ba75a394b78193b481b3b431b031)) = box27029_10_gram37_run0 := by decide +kernel

private theorem box27029_10_gram37_run : box27029_10_gram36_left.bind (run row27029Orientation.signs 21 0xb251425121b0541095bab9a3a3b1a3b8a175a3b7a3b573b5a1b571b5ba75a394b78193b481b3b431b031) = box27029_10_gram37_run0 :=
  box27029_10_gram37_run0_eq

private def box27029_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram37_run0 0 0 1 11 (90579369261901) false).map Grid.toRows)
private def box27029_10_gram37_left : Option (Grid 12) := box27029_10_gram37_leftRows.map Grid.ofRows
private theorem box27029_10_gram37_left_eq : splitChild? row27029Orientation.signs box27029_10_gram37_run0 0 0 1 11 (90579369261901) false = box27029_10_gram37_left := by decide +kernel

private def box27029_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram37_run0 0 0 1 11 (90579369261901) true).map Grid.toRows)
private def box27029_10_gram37_right : Option (Grid 12) := box27029_10_gram37_rightRows.map Grid.ofRows
private theorem box27029_10_gram37_right_eq : splitChild? row27029Orientation.signs box27029_10_gram37_run0 0 0 1 11 (90579369261901) true = box27029_10_gram37_right := by decide +kernel

private def box27029_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram37_left.bind (run row27029Orientation.signs 17 0x95325210321092b632959354b9a395a3ba5354b1a3b153b150b1b431b03121b0b210))).map Grid.toRows)
private def box27029_10_gram38_run0 : Option (Grid 12) := box27029_10_gram38_run0Rows.map Grid.ofRows
private theorem box27029_10_gram38_run0_eq : (box27029_10_gram37_left.bind (run row27029Orientation.signs 17 0x95325210321092b632959354b9a395a3ba5354b1a3b153b150b1b431b03121b0b210)) = box27029_10_gram38_run0 := by decide +kernel

private theorem box27029_10_gram38_run : box27029_10_gram37_left.bind (run row27029Orientation.signs 17 0x95325210321092b632959354b9a395a3ba5354b1a3b153b150b1b431b03121b0b210) = box27029_10_gram38_run0 :=
  box27029_10_gram38_run0_eq

def box27029_10_gram38 : Tree 12 := .close 17 0x95325210321092b632959354b9a395a3ba5354b1a3b153b150b1b431b03121b0b210
private theorem box27029_10_gram38_checked : box27029_10_gram38.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram37_left = true :=
  Tree.checkToFrom_close_eq box27029_10_gram38_run (by decide +kernel)

private def box27029_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram37_right.bind (run row27029Orientation.signs 26 0x3240321042a992b6329593549254b9a395a39253423121b05410b210321095baba7593b4a4b332b150b1b751b251b431b03121b0))).map Grid.toRows)
private def box27029_10_gram39_run0 : Option (Grid 12) := box27029_10_gram39_run0Rows.map Grid.ofRows
private theorem box27029_10_gram39_run0_eq : (box27029_10_gram37_right.bind (run row27029Orientation.signs 26 0x3240321042a992b6329593549254b9a395a39253423121b05410b210321095baba7593b4a4b332b150b1b751b251b431b03121b0)) = box27029_10_gram39_run0 := by decide +kernel

private theorem box27029_10_gram39_run : box27029_10_gram37_right.bind (run row27029Orientation.signs 26 0x3240321042a992b6329593549254b9a395a39253423121b05410b210321095baba7593b4a4b332b150b1b751b251b431b03121b0) = box27029_10_gram39_run0 :=
  box27029_10_gram39_run0_eq

def box27029_10_gram39 : Tree 12 := .close 26 0x3240321042a992b6329593549254b9a395a39253423121b05410b210321095baba7593b4a4b332b150b1b751b251b431b03121b0
private theorem box27029_10_gram39_checked : box27029_10_gram39.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram37_right = true :=
  Tree.checkToFrom_close_eq box27029_10_gram39_run (by decide +kernel)

def box27029_10_gram37 : Tree 12 := .split 21 0xb251425121b0541095bab9a3a3b1a3b8a175a3b7a3b573b5a1b571b5ba75a394b78193b481b3b431b031 1 11 (90579369261901) box27029_10_gram38 box27029_10_gram39
private theorem box27029_10_gram37_checked : box27029_10_gram37.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram36_left = true :=
  Tree.checkToFrom_split_eq box27029_10_gram37_run box27029_10_gram37_left_eq box27029_10_gram37_right_eq box27029_10_gram38_checked box27029_10_gram39_checked

private def box27029_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram36_right.bind (run row27029Orientation.signs 31 0x5294925495b3b94393524231423054105310321095ba92b642b6ba75935495b3b943b7215021213054105310b210321093b432b150b1b251b431b03121b0))).map Grid.toRows)
private def box27029_10_gram40_run0 : Option (Grid 12) := box27029_10_gram40_run0Rows.map Grid.ofRows
private theorem box27029_10_gram40_run0_eq : (box27029_10_gram36_right.bind (run row27029Orientation.signs 31 0x5294925495b3b94393524231423054105310321095ba92b642b6ba75935495b3b943b7215021213054105310b210321093b432b150b1b251b431b03121b0)) = box27029_10_gram40_run0 := by decide +kernel

private theorem box27029_10_gram40_run : box27029_10_gram36_right.bind (run row27029Orientation.signs 31 0x5294925495b3b94393524231423054105310321095ba92b642b6ba75935495b3b943b7215021213054105310b210321093b432b150b1b251b431b03121b0) = box27029_10_gram40_run0 :=
  box27029_10_gram40_run0_eq

def box27029_10_gram40 : Tree 12 := .close 31 0x5294925495b3b94393524231423054105310321095ba92b642b6ba75935495b3b943b7215021213054105310b210321093b432b150b1b251b431b03121b0
private theorem box27029_10_gram40_checked : box27029_10_gram40.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram36_right = true :=
  Tree.checkToFrom_close_eq box27029_10_gram40_run (by decide +kernel)

def box27029_10_gram36 : Tree 12 := .split 12 0xb251b051502121b0b210b031b041b431b253b751b451b051 3 11 (-42841511524561) box27029_10_gram37 box27029_10_gram40
private theorem box27029_10_gram36_checked : box27029_10_gram36.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram35_left = true :=
  Tree.checkToFrom_split_eq box27029_10_gram36_run box27029_10_gram36_left_eq box27029_10_gram36_right_eq box27029_10_gram37_checked box27029_10_gram40_checked

private def box27029_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram35_right.bind (run row27029Orientation.signs 3 0x61b5b451b051))).map Grid.toRows)
private def box27029_10_gram41_run0 : Option (Grid 12) := box27029_10_gram41_run0Rows.map Grid.ofRows
private theorem box27029_10_gram41_run0_eq : (box27029_10_gram35_right.bind (run row27029Orientation.signs 3 0x61b5b451b051)) = box27029_10_gram41_run0 := by decide +kernel

private theorem box27029_10_gram41_run : box27029_10_gram35_right.bind (run row27029Orientation.signs 3 0x61b5b451b051) = box27029_10_gram41_run0 :=
  box27029_10_gram41_run0_eq

private def box27029_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram41_run0 0 0 3 11 (-42841511524561) false).map Grid.toRows)
private def box27029_10_gram41_left : Option (Grid 12) := box27029_10_gram41_leftRows.map Grid.ofRows
private theorem box27029_10_gram41_left_eq : splitChild? row27029Orientation.signs box27029_10_gram41_run0 0 0 3 11 (-42841511524561) false = box27029_10_gram41_left := by decide +kernel

private def box27029_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram41_run0 0 0 3 11 (-42841511524561) true).map Grid.toRows)
private def box27029_10_gram41_right : Option (Grid 12) := box27029_10_gram41_rightRows.map Grid.ofRows
private theorem box27029_10_gram41_right_eq : splitChild? row27029Orientation.signs box27029_10_gram41_run0 0 0 3 11 (-42841511524561) true = box27029_10_gram41_right := by decide +kernel

private def box27029_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram41_left.bind (run row27029Orientation.signs 3 0xb451543153b1))).map Grid.toRows)
private def box27029_10_gram42_run0 : Option (Grid 12) := box27029_10_gram42_run0Rows.map Grid.ofRows
private theorem box27029_10_gram42_run0_eq : (box27029_10_gram41_left.bind (run row27029Orientation.signs 3 0xb451543153b1)) = box27029_10_gram42_run0 := by decide +kernel

private theorem box27029_10_gram42_run : box27029_10_gram41_left.bind (run row27029Orientation.signs 3 0xb451543153b1) = box27029_10_gram42_run0 :=
  box27029_10_gram42_run0_eq

private def box27029_10_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram42_run0 0 0 1 11 (111901607235151) false).map Grid.toRows)
private def box27029_10_gram42_left : Option (Grid 12) := box27029_10_gram42_leftRows.map Grid.ofRows
private theorem box27029_10_gram42_left_eq : splitChild? row27029Orientation.signs box27029_10_gram42_run0 0 0 1 11 (111901607235151) false = box27029_10_gram42_left := by decide +kernel

private def box27029_10_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram42_run0 0 0 1 11 (111901607235151) true).map Grid.toRows)
private def box27029_10_gram42_right : Option (Grid 12) := box27029_10_gram42_rightRows.map Grid.ofRows
private theorem box27029_10_gram42_right_eq : splitChild? row27029Orientation.signs box27029_10_gram42_run0 0 0 1 11 (111901607235151) true = box27029_10_gram42_right := by decide +kernel

private def box27029_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram42_left.bind (run row27029Orientation.signs 22 0x64a9a4b8a3b8a3b7a3b573b5ba7585b1b781827181b3854381438043425121b084b354b3b25353b1b431b031))).map Grid.toRows)
private def box27029_10_gram43_run0 : Option (Grid 12) := box27029_10_gram43_run0Rows.map Grid.ofRows
private theorem box27029_10_gram43_run0_eq : (box27029_10_gram42_left.bind (run row27029Orientation.signs 22 0x64a9a4b8a3b8a3b7a3b573b5ba7585b1b781827181b3854381438043425121b084b354b3b25353b1b431b031)) = box27029_10_gram43_run0 := by decide +kernel

private theorem box27029_10_gram43_run : box27029_10_gram42_left.bind (run row27029Orientation.signs 22 0x64a9a4b8a3b8a3b7a3b573b5ba7585b1b781827181b3854381438043425121b084b354b3b25353b1b431b031) = box27029_10_gram43_run0 :=
  box27029_10_gram43_run0_eq

private def box27029_10_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram43_run0 0 0 3 11 (-52059407854716) false).map Grid.toRows)
private def box27029_10_gram43_left : Option (Grid 12) := box27029_10_gram43_leftRows.map Grid.ofRows
private theorem box27029_10_gram43_left_eq : splitChild? row27029Orientation.signs box27029_10_gram43_run0 0 0 3 11 (-52059407854716) false = box27029_10_gram43_left := by decide +kernel

private def box27029_10_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram43_run0 0 0 3 11 (-52059407854716) true).map Grid.toRows)
private def box27029_10_gram43_right : Option (Grid 12) := box27029_10_gram43_rightRows.map Grid.ofRows
private theorem box27029_10_gram43_right_eq : splitChild? row27029Orientation.signs box27029_10_gram43_run0 0 0 3 11 (-52059407854716) true = box27029_10_gram43_right := by decide +kernel

private def box27029_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram43_left.bind (run row27029Orientation.signs 29 0x3240321042a992b6329593549254b9a395a3ba53b253a2539253423121b03210a3b842b6a875a3b493b485b3b25354b153b1b431b03121803210))).map Grid.toRows)
private def box27029_10_gram44_run0 : Option (Grid 12) := box27029_10_gram44_run0Rows.map Grid.ofRows
private theorem box27029_10_gram44_run0_eq : (box27029_10_gram43_left.bind (run row27029Orientation.signs 29 0x3240321042a992b6329593549254b9a395a3ba53b253a2539253423121b03210a3b842b6a875a3b493b485b3b25354b153b1b431b03121803210)) = box27029_10_gram44_run0 := by decide +kernel

private theorem box27029_10_gram44_run : box27029_10_gram43_left.bind (run row27029Orientation.signs 29 0x3240321042a992b6329593549254b9a395a3ba53b253a2539253423121b03210a3b842b6a875a3b493b485b3b25354b153b1b431b03121803210) = box27029_10_gram44_run0 :=
  box27029_10_gram44_run0_eq

def box27029_10_gram44 : Tree 12 := .close 29 0x3240321042a992b6329593549254b9a395a3ba53b253a2539253423121b03210a3b842b6a875a3b493b485b3b25354b153b1b431b03121803210
private theorem box27029_10_gram44_checked : box27029_10_gram44.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram43_left = true :=
  Tree.checkToFrom_close_eq box27029_10_gram44_run (by decide +kernel)

private def box27029_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram43_right.bind (run row27029Orientation.signs 21 0x92b69254b9a395a3ba53423121b0b21095baa3b842b6a875a3b493b485b354b3b25353b1b431b0313210))).map Grid.toRows)
private def box27029_10_gram45_run0 : Option (Grid 12) := box27029_10_gram45_run0Rows.map Grid.ofRows
private theorem box27029_10_gram45_run0_eq : (box27029_10_gram43_right.bind (run row27029Orientation.signs 21 0x92b69254b9a395a3ba53423121b0b21095baa3b842b6a875a3b493b485b354b3b25353b1b431b0313210)) = box27029_10_gram45_run0 := by decide +kernel

private theorem box27029_10_gram45_run : box27029_10_gram43_right.bind (run row27029Orientation.signs 21 0x92b69254b9a395a3ba53423121b0b21095baa3b842b6a875a3b493b485b354b3b25353b1b431b0313210) = box27029_10_gram45_run0 :=
  box27029_10_gram45_run0_eq

def box27029_10_gram45 : Tree 12 := .close 21 0x92b69254b9a395a3ba53423121b0b21095baa3b842b6a875a3b493b485b354b3b25353b1b431b0313210
private theorem box27029_10_gram45_checked : box27029_10_gram45.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram43_right = true :=
  Tree.checkToFrom_close_eq box27029_10_gram45_run (by decide +kernel)

def box27029_10_gram43 : Tree 12 := .split 22 0x64a9a4b8a3b8a3b7a3b573b5ba7585b1b781827181b3854381438043425121b084b354b3b25353b1b431b031 3 11 (-52059407854716) box27029_10_gram44 box27029_10_gram45
private theorem box27029_10_gram43_checked : box27029_10_gram43.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram42_left = true :=
  Tree.checkToFrom_split_eq box27029_10_gram43_run box27029_10_gram43_left_eq box27029_10_gram43_right_eq box27029_10_gram44_checked box27029_10_gram45_checked

private def box27029_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram42_right.bind (run row27029Orientation.signs 7 0x8143421084b3b431b41061b5b031))).map Grid.toRows)
private def box27029_10_gram46_run0 : Option (Grid 12) := box27029_10_gram46_run0Rows.map Grid.ofRows
private theorem box27029_10_gram46_run0_eq : (box27029_10_gram42_right.bind (run row27029Orientation.signs 7 0x8143421084b3b431b41061b5b031)) = box27029_10_gram46_run0 := by decide +kernel

private theorem box27029_10_gram46_run : box27029_10_gram42_right.bind (run row27029Orientation.signs 7 0x8143421084b3b431b41061b5b031) = box27029_10_gram46_run0 :=
  box27029_10_gram46_run0_eq

private def box27029_10_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram46_run0 0 0 3 11 (-52059407854716) false).map Grid.toRows)
private def box27029_10_gram46_left : Option (Grid 12) := box27029_10_gram46_leftRows.map Grid.ofRows
private theorem box27029_10_gram46_left_eq : splitChild? row27029Orientation.signs box27029_10_gram46_run0 0 0 3 11 (-52059407854716) false = box27029_10_gram46_left := by decide +kernel

private def box27029_10_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram46_run0 0 0 3 11 (-52059407854716) true).map Grid.toRows)
private def box27029_10_gram46_right : Option (Grid 12) := box27029_10_gram46_rightRows.map Grid.ofRows
private theorem box27029_10_gram46_right_eq : splitChild? row27029Orientation.signs box27029_10_gram46_run0 0 0 3 11 (-52059407854716) true = box27029_10_gram46_right := by decide +kernel

private def box27029_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram46_left.bind (run row27029Orientation.signs 32 0x509454b395a3b4a350a3a0439043a072906270b170419231213074baa3b892b671b53295ba75a3b460b4b9a493a491a49354a4b395a3b783ba53b753a25364a9a3b8a1b873a5ba75a875a3b495a4a69485b3b25385b1b781748164b0325064a9a4b8a3b8a3b593b484b354b381b3854354b153b150b1b431b031))).map Grid.toRows)
private def box27029_10_gram47_run0 : Option (Grid 12) := box27029_10_gram47_run0Rows.map Grid.ofRows
private theorem box27029_10_gram47_run0_eq : (box27029_10_gram46_left.bind (run row27029Orientation.signs 32 0x509454b395a3b4a350a3a0439043a072906270b170419231213074baa3b892b671b53295ba75a3b460b4b9a493a491a49354a4b395a3b783ba53b753a25364a9a3b8a1b873a5ba75a875a3b495a4a69485b3b25385b1b781748164b0325064a9a4b8a3b8a3b593b484b354b381b3854354b153b150b1b431b031)) = box27029_10_gram47_run0 := by decide +kernel

private def box27029_10_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram47_run0.bind (run row27029Orientation.signs 29 0x509454b395a3b4a350a3a0439043a072906270b170419231213074baa3b892b671b53295ba75a3b460b4b9a493a491a49354a4b395a3b783ba53))).map Grid.toRows)
private def box27029_10_gram47_run32 : Option (Grid 12) := box27029_10_gram47_run32Rows.map Grid.ofRows
private theorem box27029_10_gram47_run32_eq : (box27029_10_gram47_run0.bind (run row27029Orientation.signs 29 0x509454b395a3b4a350a3a0439043a072906270b170419231213074baa3b892b671b53295ba75a3b460b4b9a493a491a49354a4b395a3b783ba53)) = box27029_10_gram47_run32 := by decide +kernel

private theorem box27029_10_gram47_run : box27029_10_gram46_left.bind (run row27029Orientation.signs 61 0x509454b395a3b4a350a3a0439043a072906270b170419231213074baa3b892b671b53295ba75a3b460b4b9a493a491a49354a4b395a3b783ba53b753a25364a9a3b8a1b873a5ba75a875a3b495a4a69485b3b25385b1b781748164b0325064a9a4b8a3b8a3b593b484b354b381b3854354b153b150b1b431b031) = box27029_10_gram47_run32 :=
  run_from_eq row27029Orientation.signs 32 29 0x509454b395a3b4a350a3a0439043a072906270b170419231213074baa3b892b671b53295ba75a3b460b4b9a493a491a49354a4b395a3b783ba53b753a25364a9a3b8a1b873a5ba75a875a3b495a4a69485b3b25385b1b781748164b0325064a9a4b8a3b8a3b593b484b354b381b3854354b153b150b1b431b031 box27029_10_gram47_run0_eq (box27029_10_gram47_run32_eq)

def box27029_10_gram47 : Tree 12 := .close 61 0x509454b395a3b4a350a3a0439043a072906270b170419231213074baa3b892b671b53295ba75a3b460b4b9a493a491a49354a4b395a3b783ba53b753a25364a9a3b8a1b873a5ba75a875a3b495a4a69485b3b25385b1b781748164b0325064a9a4b8a3b8a3b593b484b354b381b3854354b153b150b1b431b031
private theorem box27029_10_gram47_checked : box27029_10_gram47.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram46_left = true :=
  Tree.checkToFrom_close_eq box27029_10_gram47_run (by decide +kernel)

private def box27029_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram46_right.bind (run row27029Orientation.signs 32 0x642064a942a992b6a6949254a6b3a4b3b9a395a3ba53b253a2539253423163503210a3b8a385a875a3b493b460b495b385b365b3b95385b165b163b164b061b021b064a9a4b8a3b893b463b481b3b253854354b153b160b150b1b431b031))).map Grid.toRows)
private def box27029_10_gram48_run0 : Option (Grid 12) := box27029_10_gram48_run0Rows.map Grid.ofRows
private theorem box27029_10_gram48_run0_eq : (box27029_10_gram46_right.bind (run row27029Orientation.signs 32 0x642064a942a992b6a6949254a6b3a4b3b9a395a3ba53b253a2539253423163503210a3b8a385a875a3b493b460b495b385b365b3b95385b165b163b164b061b021b064a9a4b8a3b893b463b481b3b253854354b153b160b150b1b431b031)) = box27029_10_gram48_run0 := by decide +kernel

private def box27029_10_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram48_run0.bind (run row27029Orientation.signs 15 0x642064a942a992b6a6949254a6b3a4b3b9a395a3ba53b253a25392534231))).map Grid.toRows)
private def box27029_10_gram48_run32 : Option (Grid 12) := box27029_10_gram48_run32Rows.map Grid.ofRows
private theorem box27029_10_gram48_run32_eq : (box27029_10_gram48_run0.bind (run row27029Orientation.signs 15 0x642064a942a992b6a6949254a6b3a4b3b9a395a3ba53b253a25392534231)) = box27029_10_gram48_run32 := by decide +kernel

private theorem box27029_10_gram48_run : box27029_10_gram46_right.bind (run row27029Orientation.signs 47 0x642064a942a992b6a6949254a6b3a4b3b9a395a3ba53b253a2539253423163503210a3b8a385a875a3b493b460b495b385b365b3b95385b165b163b164b061b021b064a9a4b8a3b893b463b481b3b253854354b153b160b150b1b431b031) = box27029_10_gram48_run32 :=
  run_from_eq row27029Orientation.signs 32 15 0x642064a942a992b6a6949254a6b3a4b3b9a395a3ba53b253a2539253423163503210a3b8a385a875a3b493b460b495b385b365b3b95385b165b163b164b061b021b064a9a4b8a3b893b463b481b3b253854354b153b160b150b1b431b031 box27029_10_gram48_run0_eq (box27029_10_gram48_run32_eq)

def box27029_10_gram48 : Tree 12 := .close 47 0x642064a942a992b6a6949254a6b3a4b3b9a395a3ba53b253a2539253423163503210a3b8a385a875a3b493b460b495b385b365b3b95385b165b163b164b061b021b064a9a4b8a3b893b463b481b3b253854354b153b160b150b1b431b031
private theorem box27029_10_gram48_checked : box27029_10_gram48.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram46_right = true :=
  Tree.checkToFrom_close_eq box27029_10_gram48_run (by decide +kernel)

def box27029_10_gram46 : Tree 12 := .split 7 0x8143421084b3b431b41061b5b031 3 11 (-52059407854716) box27029_10_gram47 box27029_10_gram48
private theorem box27029_10_gram46_checked : box27029_10_gram46.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram42_right = true :=
  Tree.checkToFrom_split_eq box27029_10_gram46_run box27029_10_gram46_left_eq box27029_10_gram46_right_eq box27029_10_gram47_checked box27029_10_gram48_checked

def box27029_10_gram42 : Tree 12 := .split 3 0xb451543153b1 1 11 (111901607235151) box27029_10_gram43 box27029_10_gram46
private theorem box27029_10_gram42_checked : box27029_10_gram42.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram41_left = true :=
  Tree.checkToFrom_split_eq box27029_10_gram42_run box27029_10_gram42_left_eq box27029_10_gram42_right_eq box27029_10_gram43_checked box27029_10_gram46_checked

private def box27029_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram41_right.bind (run row27029Orientation.signs 6 0x3280804384b380b1b431b031))).map Grid.toRows)
private def box27029_10_gram49_run0 : Option (Grid 12) := box27029_10_gram49_run0Rows.map Grid.ofRows
private theorem box27029_10_gram49_run0_eq : (box27029_10_gram41_right.bind (run row27029Orientation.signs 6 0x3280804384b380b1b431b031)) = box27029_10_gram49_run0 := by decide +kernel

private theorem box27029_10_gram49_run : box27029_10_gram41_right.bind (run row27029Orientation.signs 6 0x3280804384b380b1b431b031) = box27029_10_gram49_run0 :=
  box27029_10_gram49_run0_eq

private def box27029_10_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram49_run0 0 0 1 11 (111901607235151) false).map Grid.toRows)
private def box27029_10_gram49_left : Option (Grid 12) := box27029_10_gram49_leftRows.map Grid.ofRows
private theorem box27029_10_gram49_left_eq : splitChild? row27029Orientation.signs box27029_10_gram49_run0 0 0 1 11 (111901607235151) false = box27029_10_gram49_left := by decide +kernel

private def box27029_10_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram49_run0 0 0 1 11 (111901607235151) true).map Grid.toRows)
private def box27029_10_gram49_right : Option (Grid 12) := box27029_10_gram49_rightRows.map Grid.ofRows
private theorem box27029_10_gram49_right_eq : splitChild? row27029Orientation.signs box27029_10_gram49_run0 0 0 1 11 (111901607235151) true = box27029_10_gram49_right := by decide +kernel

private def box27029_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram49_left.bind (run row27029Orientation.signs 32 0x95a3a382a37295429532a3b18271a25132414231a180214054103210a3b873b8429673b571b5ba7593b464b3b9639253a0826352b781a0514231b721218092b693b495b365b382b3b953b943502132806320321093b4b953b9438143804332b1a251425121b0b210a1b593b463b484b3b253605265b153b150b1b431b03161b0))).map Grid.toRows)
private def box27029_10_gram50_run0 : Option (Grid 12) := box27029_10_gram50_run0Rows.map Grid.ofRows
private theorem box27029_10_gram50_run0_eq : (box27029_10_gram49_left.bind (run row27029Orientation.signs 32 0x95a3a382a37295429532a3b18271a25132414231a180214054103210a3b873b8429673b571b5ba7593b464b3b9639253a0826352b781a0514231b721218092b693b495b365b382b3b953b943502132806320321093b4b953b9438143804332b1a251425121b0b210a1b593b463b484b3b253605265b153b150b1b431b03161b0)) = box27029_10_gram50_run0 := by decide +kernel

private def box27029_10_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram50_run0.bind (run row27029Orientation.signs 32 0x95a3a382a37295429532a3b18271a25132414231a180214054103210a3b873b8429673b571b5ba7593b464b3b9639253a0826352b781a0514231b721218092b6))).map Grid.toRows)
private def box27029_10_gram50_run32 : Option (Grid 12) := box27029_10_gram50_run32Rows.map Grid.ofRows
private theorem box27029_10_gram50_run32_eq : (box27029_10_gram50_run0.bind (run row27029Orientation.signs 32 0x95a3a382a37295429532a3b18271a25132414231a180214054103210a3b873b8429673b571b5ba7593b464b3b9639253a0826352b781a0514231b721218092b6)) = box27029_10_gram50_run32 := by decide +kernel

private theorem box27029_10_gram50_run : box27029_10_gram49_left.bind (run row27029Orientation.signs 64 0x95a3a382a37295429532a3b18271a25132414231a180214054103210a3b873b8429673b571b5ba7593b464b3b9639253a0826352b781a0514231b721218092b693b495b365b382b3b953b943502132806320321093b4b953b9438143804332b1a251425121b0b210a1b593b463b484b3b253605265b153b150b1b431b03161b0) = box27029_10_gram50_run32 :=
  run_from_eq row27029Orientation.signs 32 32 0x95a3a382a37295429532a3b18271a25132414231a180214054103210a3b873b8429673b571b5ba7593b464b3b9639253a0826352b781a0514231b721218092b693b495b365b382b3b953b943502132806320321093b4b953b9438143804332b1a251425121b0b210a1b593b463b484b3b253605265b153b150b1b431b03161b0 box27029_10_gram50_run0_eq (box27029_10_gram50_run32_eq)

def box27029_10_gram50 : Tree 12 := .close 64 0x95a3a382a37295429532a3b18271a25132414231a180214054103210a3b873b8429673b571b5ba7593b464b3b9639253a0826352b781a0514231b721218092b693b495b365b382b3b953b943502132806320321093b4b953b9438143804332b1a251425121b0b210a1b593b463b484b3b253605265b153b150b1b431b03161b0
private theorem box27029_10_gram50_checked : box27029_10_gram50.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram49_left = true :=
  Tree.checkToFrom_close_eq box27029_10_gram50_run (by decide +kernel)

private def box27029_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram49_right.bind (run row27029Orientation.signs 21 0x6320321093b43280b953804365b160b161b021b0b21061b593b463b484b3b253605253b150b1b431b031))).map Grid.toRows)
private def box27029_10_gram51_run0 : Option (Grid 12) := box27029_10_gram51_run0Rows.map Grid.ofRows
private theorem box27029_10_gram51_run0_eq : (box27029_10_gram49_right.bind (run row27029Orientation.signs 21 0x6320321093b43280b953804365b160b161b021b0b21061b593b463b484b3b253605253b150b1b431b031)) = box27029_10_gram51_run0 := by decide +kernel

private theorem box27029_10_gram51_run : box27029_10_gram49_right.bind (run row27029Orientation.signs 21 0x6320321093b43280b953804365b160b161b021b0b21061b593b463b484b3b253605253b150b1b431b031) = box27029_10_gram51_run0 :=
  box27029_10_gram51_run0_eq

private def box27029_10_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram51_run0 0 0 3 11 (-33623615194406) false).map Grid.toRows)
private def box27029_10_gram51_left : Option (Grid 12) := box27029_10_gram51_leftRows.map Grid.ofRows
private theorem box27029_10_gram51_left_eq : splitChild? row27029Orientation.signs box27029_10_gram51_run0 0 0 3 11 (-33623615194406) false = box27029_10_gram51_left := by decide +kernel

private def box27029_10_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram51_run0 0 0 3 11 (-33623615194406) true).map Grid.toRows)
private def box27029_10_gram51_right : Option (Grid 12) := box27029_10_gram51_rightRows.map Grid.ofRows
private theorem box27029_10_gram51_right_eq : splitChild? row27029Orientation.signs box27029_10_gram51_run0 0 0 3 11 (-33623615194406) true = box27029_10_gram51_right := by decide +kernel

private def box27029_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram51_left.bind (run row27029Orientation.signs 32 0xb46264524231321064a9a4b84296a875a694a6b385b365b364b392b3b963635285b1b28132802180a3b493b463b465b3b953854381438043632064a9a4b8a3b884b354b382b353b160b1b431b031))).map Grid.toRows)
private def box27029_10_gram52_run0 : Option (Grid 12) := box27029_10_gram52_run0Rows.map Grid.ofRows
private theorem box27029_10_gram52_run0_eq : (box27029_10_gram51_left.bind (run row27029Orientation.signs 32 0xb46264524231321064a9a4b84296a875a694a6b385b365b364b392b3b963635285b1b28132802180a3b493b463b465b3b953854381438043632064a9a4b8a3b884b354b382b353b160b1b431b031)) = box27029_10_gram52_run0 := by decide +kernel

private def box27029_10_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram52_run0.bind (run row27029Orientation.signs 7 0xb46264524231321064a9a4b84296))).map Grid.toRows)
private def box27029_10_gram52_run32 : Option (Grid 12) := box27029_10_gram52_run32Rows.map Grid.ofRows
private theorem box27029_10_gram52_run32_eq : (box27029_10_gram52_run0.bind (run row27029Orientation.signs 7 0xb46264524231321064a9a4b84296)) = box27029_10_gram52_run32 := by decide +kernel

private theorem box27029_10_gram52_run : box27029_10_gram51_left.bind (run row27029Orientation.signs 39 0xb46264524231321064a9a4b84296a875a694a6b385b365b364b392b3b963635285b1b28132802180a3b493b463b465b3b953854381438043632064a9a4b8a3b884b354b382b353b160b1b431b031) = box27029_10_gram52_run32 :=
  run_from_eq row27029Orientation.signs 32 7 0xb46264524231321064a9a4b84296a875a694a6b385b365b364b392b3b963635285b1b28132802180a3b493b463b465b3b953854381438043632064a9a4b8a3b884b354b382b353b160b1b431b031 box27029_10_gram52_run0_eq (box27029_10_gram52_run32_eq)

def box27029_10_gram52 : Tree 12 := .close 39 0xb46264524231321064a9a4b84296a875a694a6b385b365b364b392b3b963635285b1b28132802180a3b493b463b465b3b953854381438043632064a9a4b8a3b884b354b382b353b160b1b431b031
private theorem box27029_10_gram52_checked : box27029_10_gram52.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram51_left = true :=
  Tree.checkToFrom_close_eq box27029_10_gram52_run (by decide +kernel)

private def box27029_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram51_right.bind (run row27029Orientation.signs 32 0x4230321042b932b992b6b29693b492b4b283b9639253b94363528271423121b0428032804230b210528793b463b485b365b384b382b381b380b3b283b953b253b94353b1b431b031))).map Grid.toRows)
private def box27029_10_gram53_run0 : Option (Grid 12) := box27029_10_gram53_run0Rows.map Grid.ofRows
private theorem box27029_10_gram53_run0_eq : (box27029_10_gram51_right.bind (run row27029Orientation.signs 32 0x4230321042b932b992b6b29693b492b4b283b9639253b94363528271423121b0428032804230b210528793b463b485b365b384b382b381b380b3b283b953b253b94353b1b431b031)) = box27029_10_gram53_run0 := by decide +kernel

private def box27029_10_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram53_run0.bind (run row27029Orientation.signs 4 0x4230321042b932b9))).map Grid.toRows)
private def box27029_10_gram53_run32 : Option (Grid 12) := box27029_10_gram53_run32Rows.map Grid.ofRows
private theorem box27029_10_gram53_run32_eq : (box27029_10_gram53_run0.bind (run row27029Orientation.signs 4 0x4230321042b932b9)) = box27029_10_gram53_run32 := by decide +kernel

private theorem box27029_10_gram53_run : box27029_10_gram51_right.bind (run row27029Orientation.signs 36 0x4230321042b932b992b6b29693b492b4b283b9639253b94363528271423121b0428032804230b210528793b463b485b365b384b382b381b380b3b283b953b253b94353b1b431b031) = box27029_10_gram53_run32 :=
  run_from_eq row27029Orientation.signs 32 4 0x4230321042b932b992b6b29693b492b4b283b9639253b94363528271423121b0428032804230b210528793b463b485b365b384b382b381b380b3b283b953b253b94353b1b431b031 box27029_10_gram53_run0_eq (box27029_10_gram53_run32_eq)

def box27029_10_gram53 : Tree 12 := .close 36 0x4230321042b932b992b6b29693b492b4b283b9639253b94363528271423121b0428032804230b210528793b463b485b365b384b382b381b380b3b283b953b253b94353b1b431b031
private theorem box27029_10_gram53_checked : box27029_10_gram53.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram51_right = true :=
  Tree.checkToFrom_close_eq box27029_10_gram53_run (by decide +kernel)

def box27029_10_gram51 : Tree 12 := .split 21 0x6320321093b43280b953804365b160b161b021b0b21061b593b463b484b3b253605253b150b1b431b031 3 11 (-33623615194406) box27029_10_gram52 box27029_10_gram53
private theorem box27029_10_gram51_checked : box27029_10_gram51.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram49_right = true :=
  Tree.checkToFrom_split_eq box27029_10_gram51_run box27029_10_gram51_left_eq box27029_10_gram51_right_eq box27029_10_gram52_checked box27029_10_gram53_checked

def box27029_10_gram49 : Tree 12 := .split 6 0x3280804384b380b1b431b031 1 11 (111901607235151) box27029_10_gram50 box27029_10_gram51
private theorem box27029_10_gram49_checked : box27029_10_gram49.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram41_right = true :=
  Tree.checkToFrom_split_eq box27029_10_gram49_run box27029_10_gram49_left_eq box27029_10_gram49_right_eq box27029_10_gram50_checked box27029_10_gram51_checked

def box27029_10_gram41 : Tree 12 := .split 3 0x61b5b451b051 3 11 (-42841511524561) box27029_10_gram42 box27029_10_gram49
private theorem box27029_10_gram41_checked : box27029_10_gram41.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram35_right = true :=
  Tree.checkToFrom_split_eq box27029_10_gram41_run box27029_10_gram41_left_eq box27029_10_gram41_right_eq box27029_10_gram42_checked box27029_10_gram49_checked

def box27029_10_gram35 : Tree 12 := .split 0 0x0 1 11 (101240488248526) box27029_10_gram36 box27029_10_gram41
theorem box27029_10_gram35_checked : box27029_10_gram35.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram15_right = true :=
  Tree.checkToFrom_split_eq box27029_10_gram35_run box27029_10_gram35_left_eq box27029_10_gram35_right_eq box27029_10_gram36_checked box27029_10_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
