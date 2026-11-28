module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13218 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13218_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13218Pattern row13218Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box13218_0_start : Option (Grid 12) := box13218_0_startRows.map Grid.ofRows
private theorem box13218_0_start_eq : (some (angleStart row13218Pattern row13218Cuts (203787883138514, 204157319045446))) = box13218_0_start := by decide +kernel

private def box13218_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_0_start.bind (run row13218Orientation.signs 8 0xb65260322130b29582956592b0413260))).map Grid.toRows)
private def box13218_0_gram0_run0 : Option (Grid 12) := box13218_0_gram0_run0Rows.map Grid.ofRows
private theorem box13218_0_gram0_run0_eq : (box13218_0_start.bind (run row13218Orientation.signs 8 0xb65260322130b29582956592b0413260)) = box13218_0_gram0_run0 := by decide +kernel

private theorem box13218_0_gram0_run : box13218_0_start.bind (run row13218Orientation.signs 8 0xb65260322130b29582956592b0413260) = box13218_0_gram0_run0 :=
  box13218_0_gram0_run0_eq

private def box13218_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_0_gram0_run0 0 0 1 8 (111320701832466) false).map Grid.toRows)
private def box13218_0_gram0_left : Option (Grid 12) := box13218_0_gram0_leftRows.map Grid.ofRows
private theorem box13218_0_gram0_left_eq : splitChild? row13218Orientation.signs box13218_0_gram0_run0 0 0 1 8 (111320701832466) false = box13218_0_gram0_left := by decide +kernel

private def box13218_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_0_gram0_run0 0 0 1 8 (111320701832466) true).map Grid.toRows)
private def box13218_0_gram0_right : Option (Grid 12) := box13218_0_gram0_rightRows.map Grid.ofRows
private theorem box13218_0_gram0_right_eq : splitChild? row13218Orientation.signs box13218_0_gram0_run0 0 0 1 8 (111320701832466) true = box13218_0_gram0_right := by decide +kernel

private def box13218_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_0_gram0_left.bind (run row13218Orientation.signs 9 0x506260323260613060316130603161306183))).map Grid.toRows)
private def box13218_0_gram1_run0 : Option (Grid 12) := box13218_0_gram1_run0Rows.map Grid.ofRows
private theorem box13218_0_gram1_run0_eq : (box13218_0_gram0_left.bind (run row13218Orientation.signs 9 0x506260323260613060316130603161306183)) = box13218_0_gram1_run0 := by decide +kernel

private theorem box13218_0_gram1_run : box13218_0_gram0_left.bind (run row13218Orientation.signs 9 0x506260323260613060316130603161306183) = box13218_0_gram1_run0 :=
  box13218_0_gram1_run0_eq

private def box13218_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_0_gram1_run0 0 0 1 9 (142930831210054) false).map Grid.toRows)
private def box13218_0_gram1_left : Option (Grid 12) := box13218_0_gram1_leftRows.map Grid.ofRows
private theorem box13218_0_gram1_left_eq : splitChild? row13218Orientation.signs box13218_0_gram1_run0 0 0 1 9 (142930831210054) false = box13218_0_gram1_left := by decide +kernel

private def box13218_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_0_gram1_run0 0 0 1 9 (142930831210054) true).map Grid.toRows)
private def box13218_0_gram1_right : Option (Grid 12) := box13218_0_gram1_rightRows.map Grid.ofRows
private theorem box13218_0_gram1_right_eq : splitChild? row13218Orientation.signs box13218_0_gram1_run0 0 0 1 9 (142930831210054) true = box13218_0_gram1_right := by decide +kernel

private def box13218_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_0_gram1_left.bind (run row13218Orientation.signs 3 0x312021b9b192))).map Grid.toRows)
private def box13218_0_gram2_run0 : Option (Grid 12) := box13218_0_gram2_run0Rows.map Grid.ofRows
private theorem box13218_0_gram2_run0_eq : (box13218_0_gram1_left.bind (run row13218Orientation.signs 3 0x312021b9b192)) = box13218_0_gram2_run0 := by decide +kernel

private theorem box13218_0_gram2_run : box13218_0_gram1_left.bind (run row13218Orientation.signs 3 0x312021b9b192) = box13218_0_gram2_run0 :=
  box13218_0_gram2_run0_eq

def box13218_0_gram2 : Tree 12 := .close 3 0x312021b9b192
private theorem box13218_0_gram2_checked : box13218_0_gram2.checkToFrom row13218Orientation.signs (fun _ => false) box13218_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box13218_0_gram2_run (by decide +kernel)

private def box13218_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_0_gram1_right.bind (run row13218Orientation.signs 3 0x903193812130))).map Grid.toRows)
private def box13218_0_gram3_run0 : Option (Grid 12) := box13218_0_gram3_run0Rows.map Grid.ofRows
private theorem box13218_0_gram3_run0_eq : (box13218_0_gram1_right.bind (run row13218Orientation.signs 3 0x903193812130)) = box13218_0_gram3_run0 := by decide +kernel

private theorem box13218_0_gram3_run : box13218_0_gram1_right.bind (run row13218Orientation.signs 3 0x903193812130) = box13218_0_gram3_run0 :=
  box13218_0_gram3_run0_eq

private def box13218_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_0_gram3_run0 0 0 1 8 (64902393225976) false).map Grid.toRows)
private def box13218_0_gram3_left : Option (Grid 12) := box13218_0_gram3_leftRows.map Grid.ofRows
private theorem box13218_0_gram3_left_eq : splitChild? row13218Orientation.signs box13218_0_gram3_run0 0 0 1 8 (64902393225976) false = box13218_0_gram3_left := by decide +kernel

private def box13218_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_0_gram3_run0 0 0 1 8 (64902393225976) true).map Grid.toRows)
private def box13218_0_gram3_right : Option (Grid 12) := box13218_0_gram3_rightRows.map Grid.ofRows
private theorem box13218_0_gram3_right_eq : splitChild? row13218Orientation.signs box13218_0_gram3_run0 0 0 1 8 (64902393225976) true = box13218_0_gram3_right := by decide +kernel

private def box13218_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_0_gram3_left.bind (run row13218Orientation.signs 12 0x603232616031613021303210639860982186618393819081))).map Grid.toRows)
private def box13218_0_gram4_run0 : Option (Grid 12) := box13218_0_gram4_run0Rows.map Grid.ofRows
private theorem box13218_0_gram4_run0_eq : (box13218_0_gram3_left.bind (run row13218Orientation.signs 12 0x603232616031613021303210639860982186618393819081)) = box13218_0_gram4_run0 := by decide +kernel

private theorem box13218_0_gram4_run : box13218_0_gram3_left.bind (run row13218Orientation.signs 12 0x603232616031613021303210639860982186618393819081) = box13218_0_gram4_run0 :=
  box13218_0_gram4_run0_eq

def box13218_0_gram4 : Tree 12 := .close 12 0x603232616031613021303210639860982186618393819081
private theorem box13218_0_gram4_checked : box13218_0_gram4.checkToFrom row13218Orientation.signs (fun _ => false) box13218_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box13218_0_gram4_run (by decide +kernel)

private def box13218_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_0_gram3_right.bind (run row13218Orientation.signs 32 0x312032b772632163b392613276a1723021306120321021b96032706160313260b14061302130b092b052603276a140816031326061306198609850928491908170818031))).map Grid.toRows)
private def box13218_0_gram5_run0 : Option (Grid 12) := box13218_0_gram5_run0Rows.map Grid.ofRows
private theorem box13218_0_gram5_run0_eq : (box13218_0_gram3_right.bind (run row13218Orientation.signs 32 0x312032b772632163b392613276a1723021306120321021b96032706160313260b14061302130b092b052603276a140816031326061306198609850928491908170818031)) = box13218_0_gram5_run0 := by decide +kernel

private def box13218_0_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_0_gram5_run0.bind (run row13218Orientation.signs 2 0x312032b7))).map Grid.toRows)
private def box13218_0_gram5_run32 : Option (Grid 12) := box13218_0_gram5_run32Rows.map Grid.ofRows
private theorem box13218_0_gram5_run32_eq : (box13218_0_gram5_run0.bind (run row13218Orientation.signs 2 0x312032b7)) = box13218_0_gram5_run32 := by decide +kernel

private theorem box13218_0_gram5_run : box13218_0_gram3_right.bind (run row13218Orientation.signs 34 0x312032b772632163b392613276a1723021306120321021b96032706160313260b14061302130b092b052603276a140816031326061306198609850928491908170818031) = box13218_0_gram5_run32 :=
  run_from_eq row13218Orientation.signs 32 2 0x312032b772632163b392613276a1723021306120321021b96032706160313260b14061302130b092b052603276a140816031326061306198609850928491908170818031 box13218_0_gram5_run0_eq (box13218_0_gram5_run32_eq)

def box13218_0_gram5 : Tree 12 := .close 34 0x312032b772632163b392613276a1723021306120321021b96032706160313260b14061302130b092b052603276a140816031326061306198609850928491908170818031
private theorem box13218_0_gram5_checked : box13218_0_gram5.checkToFrom row13218Orientation.signs (fun _ => false) box13218_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box13218_0_gram5_run (by decide +kernel)

def box13218_0_gram3 : Tree 12 := .split 3 0x903193812130 1 8 (64902393225976) box13218_0_gram4 box13218_0_gram5
private theorem box13218_0_gram3_checked : box13218_0_gram3.checkToFrom row13218Orientation.signs (fun _ => false) box13218_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box13218_0_gram3_run box13218_0_gram3_left_eq box13218_0_gram3_right_eq box13218_0_gram4_checked box13218_0_gram5_checked

def box13218_0_gram1 : Tree 12 := .split 9 0x506260323260613060316130603161306183 1 9 (142930831210054) box13218_0_gram2 box13218_0_gram3
private theorem box13218_0_gram1_checked : box13218_0_gram1.checkToFrom row13218Orientation.signs (fun _ => false) box13218_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box13218_0_gram1_run box13218_0_gram1_left_eq box13218_0_gram1_right_eq box13218_0_gram2_checked box13218_0_gram3_checked

private theorem box13218_0_gram6_run : box13218_0_gram0_right.bind (run row13218Orientation.signs 0 0x0) = box13218_0_gram0_right :=
  run_from_zero row13218Orientation.signs 0 box13218_0_gram0_right

private def box13218_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_0_gram0_right 0 0 1 9 (141240816442388) false).map Grid.toRows)
private def box13218_0_gram6_left : Option (Grid 12) := box13218_0_gram6_leftRows.map Grid.ofRows
private theorem box13218_0_gram6_left_eq : splitChild? row13218Orientation.signs box13218_0_gram0_right 0 0 1 9 (141240816442388) false = box13218_0_gram6_left := by decide +kernel

private def box13218_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_0_gram0_right 0 0 1 9 (141240816442388) true).map Grid.toRows)
private def box13218_0_gram6_right : Option (Grid 12) := box13218_0_gram6_rightRows.map Grid.ofRows
private theorem box13218_0_gram6_right_eq : splitChild? row13218Orientation.signs box13218_0_gram0_right 0 0 1 9 (141240816442388) true = box13218_0_gram6_right := by decide +kernel

private def box13218_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_0_gram6_left.bind (run row13218Orientation.signs 3 0x312021b9b192))).map Grid.toRows)
private def box13218_0_gram7_run0 : Option (Grid 12) := box13218_0_gram7_run0Rows.map Grid.ofRows
private theorem box13218_0_gram7_run0_eq : (box13218_0_gram6_left.bind (run row13218Orientation.signs 3 0x312021b9b192)) = box13218_0_gram7_run0 := by decide +kernel

private theorem box13218_0_gram7_run : box13218_0_gram6_left.bind (run row13218Orientation.signs 3 0x312021b9b192) = box13218_0_gram7_run0 :=
  box13218_0_gram7_run0_eq

def box13218_0_gram7 : Tree 12 := .close 3 0x312021b9b192
private theorem box13218_0_gram7_checked : box13218_0_gram7.checkToFrom row13218Orientation.signs (fun _ => false) box13218_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box13218_0_gram7_run (by decide +kernel)

private theorem box13218_0_gram8_run : box13218_0_gram6_right.bind (run row13218Orientation.signs 0 0x0) = box13218_0_gram6_right :=
  run_from_zero row13218Orientation.signs 0 box13218_0_gram6_right

private def box13218_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_0_gram6_right 0 0 1 8 (157739010438956) false).map Grid.toRows)
private def box13218_0_gram8_left : Option (Grid 12) := box13218_0_gram8_leftRows.map Grid.ofRows
private theorem box13218_0_gram8_left_eq : splitChild? row13218Orientation.signs box13218_0_gram6_right 0 0 1 8 (157739010438956) false = box13218_0_gram8_left := by decide +kernel

private def box13218_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_0_gram6_right 0 0 1 8 (157739010438956) true).map Grid.toRows)
private def box13218_0_gram8_right : Option (Grid 12) := box13218_0_gram8_rightRows.map Grid.ofRows
private theorem box13218_0_gram8_right_eq : splitChild? row13218Orientation.signs box13218_0_gram6_right 0 0 1 8 (157739010438956) true = box13218_0_gram8_right := by decide +kernel

private def box13218_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_0_gram8_left.bind (run row13218Orientation.signs 32 0x827687b582b5b873b27375929762b36287a1726172302130321097a621767183b6737263b39287a176a17061603132607230613021307183603287a17061603132606130603276a160313260613071837063603287a1603132606130718387a1603161a86198718387a19381))).map Grid.toRows)
private def box13218_0_gram9_run0 : Option (Grid 12) := box13218_0_gram9_run0Rows.map Grid.ofRows
private theorem box13218_0_gram9_run0_eq : (box13218_0_gram8_left.bind (run row13218Orientation.signs 32 0x827687b582b5b873b27375929762b36287a1726172302130321097a621767183b6737263b39287a176a17061603132607230613021307183603287a17061603132606130603276a160313260613071837063603287a1603132606130718387a1603161a86198718387a19381)) = box13218_0_gram9_run0 := by decide +kernel

private def box13218_0_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_0_gram9_run0.bind (run row13218Orientation.signs 22 0x827687b582b5b873b27375929762b36287a1726172302130321097a621767183b6737263b39287a176a17061))).map Grid.toRows)
private def box13218_0_gram9_run32 : Option (Grid 12) := box13218_0_gram9_run32Rows.map Grid.ofRows
private theorem box13218_0_gram9_run32_eq : (box13218_0_gram9_run0.bind (run row13218Orientation.signs 22 0x827687b582b5b873b27375929762b36287a1726172302130321097a621767183b6737263b39287a176a17061)) = box13218_0_gram9_run32 := by decide +kernel

private theorem box13218_0_gram9_run : box13218_0_gram8_left.bind (run row13218Orientation.signs 54 0x827687b582b5b873b27375929762b36287a1726172302130321097a621767183b6737263b39287a176a17061603132607230613021307183603287a17061603132606130603276a160313260613071837063603287a1603132606130718387a1603161a86198718387a19381) = box13218_0_gram9_run32 :=
  run_from_eq row13218Orientation.signs 32 22 0x827687b582b5b873b27375929762b36287a1726172302130321097a621767183b6737263b39287a176a17061603132607230613021307183603287a17061603132606130603276a160313260613071837063603287a1603132606130718387a1603161a86198718387a19381 box13218_0_gram9_run0_eq (box13218_0_gram9_run32_eq)

def box13218_0_gram9 : Tree 12 := .close 54 0x827687b582b5b873b27375929762b36287a1726172302130321097a621767183b6737263b39287a176a17061603132607230613021307183603287a17061603132606130603276a160313260613071837063603287a1603132606130718387a1603161a86198718387a19381
private theorem box13218_0_gram9_checked : box13218_0_gram9.checkToFrom row13218Orientation.signs (fun _ => false) box13218_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box13218_0_gram9_run (by decide +kernel)

private def box13218_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_0_gram8_right.bind (run row13218Orientation.signs 20 0x312021b932b6b183b873b673b392321021b9b163b3923260b67376a1603161a86198b39287a19381))).map Grid.toRows)
private def box13218_0_gram10_run0 : Option (Grid 12) := box13218_0_gram10_run0Rows.map Grid.ofRows
private theorem box13218_0_gram10_run0_eq : (box13218_0_gram8_right.bind (run row13218Orientation.signs 20 0x312021b932b6b183b873b673b392321021b9b163b3923260b67376a1603161a86198b39287a19381)) = box13218_0_gram10_run0 := by decide +kernel

private theorem box13218_0_gram10_run : box13218_0_gram8_right.bind (run row13218Orientation.signs 20 0x312021b932b6b183b873b673b392321021b9b163b3923260b67376a1603161a86198b39287a19381) = box13218_0_gram10_run0 :=
  box13218_0_gram10_run0_eq

def box13218_0_gram10 : Tree 12 := .close 20 0x312021b932b6b183b873b673b392321021b9b163b3923260b67376a1603161a86198b39287a19381
private theorem box13218_0_gram10_checked : box13218_0_gram10.checkToFrom row13218Orientation.signs (fun _ => false) box13218_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box13218_0_gram10_run (by decide +kernel)

def box13218_0_gram8 : Tree 12 := .split 0 0x0 1 8 (157739010438956) box13218_0_gram9 box13218_0_gram10
private theorem box13218_0_gram8_checked : box13218_0_gram8.checkToFrom row13218Orientation.signs (fun _ => false) box13218_0_gram6_right = true :=
  Tree.checkToFrom_split_eq box13218_0_gram8_run box13218_0_gram8_left_eq box13218_0_gram8_right_eq box13218_0_gram9_checked box13218_0_gram10_checked

def box13218_0_gram6 : Tree 12 := .split 0 0x0 1 9 (141240816442388) box13218_0_gram7 box13218_0_gram8
private theorem box13218_0_gram6_checked : box13218_0_gram6.checkToFrom row13218Orientation.signs (fun _ => false) box13218_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box13218_0_gram6_run box13218_0_gram6_left_eq box13218_0_gram6_right_eq box13218_0_gram7_checked box13218_0_gram8_checked

def box13218_0_gram0 : Tree 12 := .split 8 0xb65260322130b29582956592b0413260 1 8 (111320701832466) box13218_0_gram1 box13218_0_gram6
private theorem box13218_0_gram0_checked : box13218_0_gram0.checkToFrom row13218Orientation.signs (fun _ => false) box13218_0_start = true :=
  Tree.checkToFrom_split_eq box13218_0_gram0_run box13218_0_gram0_left_eq box13218_0_gram0_right_eq box13218_0_gram1_checked box13218_0_gram6_checked

def box13218_0 : CoherenceTree 12 := .box box13218_0_gram0

theorem box13218_0_checked : box13218_0.withAngles row13218Pattern row13218Orientation.signs row13218Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13218Pattern) (s := row13218Orientation.signs) (cuts := row13218Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box13218_0_gram0)
    box13218_0_start_eq box13218_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
