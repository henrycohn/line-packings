module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.Bounds

/-! # Gram checks for row 30328 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_13_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram115_right.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
private def box30328_13_gram159_run0 : Option (Grid 12) := box30328_13_gram159_run0Rows.map Grid.ofRows
private theorem box30328_13_gram159_run0_eq : (box30328_13_gram115_right.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_13_gram159_run0 := by decide +kernel

private theorem box30328_13_gram159_run : box30328_13_gram115_right.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_13_gram159_run0 :=
  box30328_13_gram159_run0_eq

private def box30328_13_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram159_run0 0 0 0 5 (136710626180799) false).map Grid.toRows)
private def box30328_13_gram159_left : Option (Grid 12) := box30328_13_gram159_leftRows.map Grid.ofRows
private theorem box30328_13_gram159_left_eq : splitChild? row30328Orientation.signs box30328_13_gram159_run0 0 0 0 5 (136710626180799) false = box30328_13_gram159_left := by decide +kernel

private def box30328_13_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram159_run0 0 0 0 5 (136710626180799) true).map Grid.toRows)
private def box30328_13_gram159_right : Option (Grid 12) := box30328_13_gram159_rightRows.map Grid.ofRows
private theorem box30328_13_gram159_right_eq : splitChild? row30328Orientation.signs box30328_13_gram159_run0 0 0 0 5 (136710626180799) true = box30328_13_gram159_right := by decide +kernel

private def box30328_13_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram159_left.bind (run row30328Orientation.signs 4 0x3120b052a0512150))).map Grid.toRows)
private def box30328_13_gram160_run0 : Option (Grid 12) := box30328_13_gram160_run0Rows.map Grid.ofRows
private theorem box30328_13_gram160_run0_eq : (box30328_13_gram159_left.bind (run row30328Orientation.signs 4 0x3120b052a0512150)) = box30328_13_gram160_run0 := by decide +kernel

private theorem box30328_13_gram160_run : box30328_13_gram159_left.bind (run row30328Orientation.signs 4 0x3120b052a0512150) = box30328_13_gram160_run0 :=
  box30328_13_gram160_run0_eq

private def box30328_13_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram160_run0 0 0 0 7 (90268420643304) false).map Grid.toRows)
private def box30328_13_gram160_left : Option (Grid 12) := box30328_13_gram160_leftRows.map Grid.ofRows
private theorem box30328_13_gram160_left_eq : splitChild? row30328Orientation.signs box30328_13_gram160_run0 0 0 0 7 (90268420643304) false = box30328_13_gram160_left := by decide +kernel

private def box30328_13_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram160_run0 0 0 0 7 (90268420643304) true).map Grid.toRows)
private def box30328_13_gram160_right : Option (Grid 12) := box30328_13_gram160_rightRows.map Grid.ofRows
private theorem box30328_13_gram160_right_eq : splitChild? row30328Orientation.signs box30328_13_gram160_run0 0 0 0 7 (90268420643304) true = box30328_13_gram160_right := by decide +kernel

private theorem box30328_13_gram161_run : box30328_13_gram160_left.bind (run row30328Orientation.signs 0 0x0) = box30328_13_gram160_left :=
  run_from_zero row30328Orientation.signs 0 box30328_13_gram160_left

private def box30328_13_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram160_left 0 0 5 7 (-140561289538332) false).map Grid.toRows)
private def box30328_13_gram161_left : Option (Grid 12) := box30328_13_gram161_leftRows.map Grid.ofRows
private theorem box30328_13_gram161_left_eq : splitChild? row30328Orientation.signs box30328_13_gram160_left 0 0 5 7 (-140561289538332) false = box30328_13_gram161_left := by decide +kernel

private def box30328_13_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram160_left 0 0 5 7 (-140561289538332) true).map Grid.toRows)
private def box30328_13_gram161_right : Option (Grid 12) := box30328_13_gram161_rightRows.map Grid.ofRows
private theorem box30328_13_gram161_right_eq : splitChild? row30328Orientation.signs box30328_13_gram160_left 0 0 5 7 (-140561289538332) true = box30328_13_gram161_right := by decide +kernel

private def box30328_13_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram161_left.bind (run row30328Orientation.signs 8 0xb0a7b075a075b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_13_gram162_run0 : Option (Grid 12) := box30328_13_gram162_run0Rows.map Grid.ofRows
private theorem box30328_13_gram162_run0_eq : (box30328_13_gram161_left.bind (run row30328Orientation.signs 8 0xb0a7b075a075b052a051a1b5b2a5ba75)) = box30328_13_gram162_run0 := by decide +kernel

private theorem box30328_13_gram162_run : box30328_13_gram161_left.bind (run row30328Orientation.signs 8 0xb0a7b075a075b052a051a1b5b2a5ba75) = box30328_13_gram162_run0 :=
  box30328_13_gram162_run0_eq

def box30328_13_gram162 : Tree 12 := .close 8 0xb0a7b075a075b052a051a1b5b2a5ba75
private theorem box30328_13_gram162_checked : box30328_13_gram162.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram161_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram162_run (by decide +kernel)

private def box30328_13_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram161_right.bind (run row30328Orientation.signs 14 0x70a5a075a0727251a05172a07150712072b5a1b5a0b5b2a571a5ba75))).map Grid.toRows)
private def box30328_13_gram163_run0 : Option (Grid 12) := box30328_13_gram163_run0Rows.map Grid.ofRows
private theorem box30328_13_gram163_run0_eq : (box30328_13_gram161_right.bind (run row30328Orientation.signs 14 0x70a5a075a0727251a05172a07150712072b5a1b5a0b5b2a571a5ba75)) = box30328_13_gram163_run0 := by decide +kernel

private theorem box30328_13_gram163_run : box30328_13_gram161_right.bind (run row30328Orientation.signs 14 0x70a5a075a0727251a05172a07150712072b5a1b5a0b5b2a571a5ba75) = box30328_13_gram163_run0 :=
  box30328_13_gram163_run0_eq

def box30328_13_gram163 : Tree 12 := .close 14 0x70a5a075a0727251a05172a07150712072b5a1b5a0b5b2a571a5ba75
private theorem box30328_13_gram163_checked : box30328_13_gram163.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram161_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram163_run (by decide +kernel)

def box30328_13_gram161 : Tree 12 := .split 0 0x0 5 7 (-140561289538332) box30328_13_gram162 box30328_13_gram163
private theorem box30328_13_gram161_checked : box30328_13_gram161.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram160_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram161_run box30328_13_gram161_left_eq box30328_13_gram161_right_eq box30328_13_gram162_checked box30328_13_gram163_checked

private def box30328_13_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram160_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_13_gram164_run0 : Option (Grid 12) := box30328_13_gram164_run0Rows.map Grid.ofRows
private theorem box30328_13_gram164_run0_eq : (box30328_13_gram160_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_13_gram164_run0 := by decide +kernel

private theorem box30328_13_gram164_run : box30328_13_gram160_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_13_gram164_run0 :=
  box30328_13_gram164_run0_eq

private def box30328_13_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram164_run0 0 0 5 7 (-140561289538332) false).map Grid.toRows)
private def box30328_13_gram164_left : Option (Grid 12) := box30328_13_gram164_leftRows.map Grid.ofRows
private theorem box30328_13_gram164_left_eq : splitChild? row30328Orientation.signs box30328_13_gram164_run0 0 0 5 7 (-140561289538332) false = box30328_13_gram164_left := by decide +kernel

private def box30328_13_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram164_run0 0 0 5 7 (-140561289538332) true).map Grid.toRows)
private def box30328_13_gram164_right : Option (Grid 12) := box30328_13_gram164_rightRows.map Grid.ofRows
private theorem box30328_13_gram164_right_eq : splitChild? row30328Orientation.signs box30328_13_gram164_run0 0 0 5 7 (-140561289538332) true = box30328_13_gram164_right := by decide +kernel

private def box30328_13_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram164_left.bind (run row30328Orientation.signs 6 0x721071a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_13_gram165_run0 : Option (Grid 12) := box30328_13_gram165_run0Rows.map Grid.ofRows
private theorem box30328_13_gram165_run0_eq : (box30328_13_gram164_left.bind (run row30328Orientation.signs 6 0x721071a572b5a1b5b2a5ba75)) = box30328_13_gram165_run0 := by decide +kernel

private theorem box30328_13_gram165_run : box30328_13_gram164_left.bind (run row30328Orientation.signs 6 0x721071a572b5a1b5b2a5ba75) = box30328_13_gram165_run0 :=
  box30328_13_gram165_run0_eq

private def box30328_13_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram165_run0 0 0 0 7 (101878972027678) false).map Grid.toRows)
private def box30328_13_gram165_left : Option (Grid 12) := box30328_13_gram165_leftRows.map Grid.ofRows
private theorem box30328_13_gram165_left_eq : splitChild? row30328Orientation.signs box30328_13_gram165_run0 0 0 0 7 (101878972027678) false = box30328_13_gram165_left := by decide +kernel

private def box30328_13_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram165_run0 0 0 0 7 (101878972027678) true).map Grid.toRows)
private def box30328_13_gram165_right : Option (Grid 12) := box30328_13_gram165_rightRows.map Grid.ofRows
private theorem box30328_13_gram165_right_eq : splitChild? row30328Orientation.signs box30328_13_gram165_run0 0 0 0 7 (101878972027678) true = box30328_13_gram165_right := by decide +kernel

private def box30328_13_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram165_left.bind (run row30328Orientation.signs 12 0xa075a0725071a0517120721072b571a5a172b27171207210))).map Grid.toRows)
private def box30328_13_gram166_run0 : Option (Grid 12) := box30328_13_gram166_run0Rows.map Grid.ofRows
private theorem box30328_13_gram166_run0_eq : (box30328_13_gram165_left.bind (run row30328Orientation.signs 12 0xa075a0725071a0517120721072b571a5a172b27171207210)) = box30328_13_gram166_run0 := by decide +kernel

private theorem box30328_13_gram166_run : box30328_13_gram165_left.bind (run row30328Orientation.signs 12 0xa075a0725071a0517120721072b571a5a172b27171207210) = box30328_13_gram166_run0 :=
  box30328_13_gram166_run0_eq

def box30328_13_gram166 : Tree 12 := .close 12 0xa075a0725071a0517120721072b571a5a172b27171207210
private theorem box30328_13_gram166_checked : box30328_13_gram166.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram165_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram166_run (by decide +kernel)

private def box30328_13_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram165_right.bind (run row30328Orientation.signs 32 0x8762873282b6867587b38253657265b065a072a0b37082305320321053b7a0726072b071a051a1b0b3a031707120721072b571a5a372a1723172b0523270b2107210b0a771a5a051a12071208073a0727230))).map Grid.toRows)
private def box30328_13_gram167_run0 : Option (Grid 12) := box30328_13_gram167_run0Rows.map Grid.ofRows
private theorem box30328_13_gram167_run0_eq : (box30328_13_gram165_right.bind (run row30328Orientation.signs 32 0x8762873282b6867587b38253657265b065a072a0b37082305320321053b7a0726072b071a051a1b0b3a031707120721072b571a5a372a1723172b0523270b2107210b0a771a5a051a12071208073a0727230)) = box30328_13_gram167_run0 := by decide +kernel

private def box30328_13_gram167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram167_run0.bind (run row30328Orientation.signs 9 0x8762873282b6867587b38253657265b065a0))).map Grid.toRows)
private def box30328_13_gram167_run32 : Option (Grid 12) := box30328_13_gram167_run32Rows.map Grid.ofRows
private theorem box30328_13_gram167_run32_eq : (box30328_13_gram167_run0.bind (run row30328Orientation.signs 9 0x8762873282b6867587b38253657265b065a0)) = box30328_13_gram167_run32 := by decide +kernel

private theorem box30328_13_gram167_run : box30328_13_gram165_right.bind (run row30328Orientation.signs 41 0x8762873282b6867587b38253657265b065a072a0b37082305320321053b7a0726072b071a051a1b0b3a031707120721072b571a5a372a1723172b0523270b2107210b0a771a5a051a12071208073a0727230) = box30328_13_gram167_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x8762873282b6867587b38253657265b065a072a0b37082305320321053b7a0726072b071a051a1b0b3a031707120721072b571a5a372a1723172b0523270b2107210b0a771a5a051a12071208073a0727230 box30328_13_gram167_run0_eq (box30328_13_gram167_run32_eq)

def box30328_13_gram167 : Tree 12 := .close 41 0x8762873282b6867587b38253657265b065a072a0b37082305320321053b7a0726072b071a051a1b0b3a031707120721072b571a5a372a1723172b0523270b2107210b0a771a5a051a12071208073a0727230
private theorem box30328_13_gram167_checked : box30328_13_gram167.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram165_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram167_run (by decide +kernel)

def box30328_13_gram165 : Tree 12 := .split 6 0x721071a572b5a1b5b2a5ba75 0 7 (101878972027678) box30328_13_gram166 box30328_13_gram167
private theorem box30328_13_gram165_checked : box30328_13_gram165.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram164_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram165_run box30328_13_gram165_left_eq box30328_13_gram165_right_eq box30328_13_gram166_checked box30328_13_gram167_checked

private def box30328_13_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram164_right.bind (run row30328Orientation.signs 10 0x70a5a075a051a120a0b7a0b5b052b210b0a7ba75))).map Grid.toRows)
private def box30328_13_gram168_run0 : Option (Grid 12) := box30328_13_gram168_run0Rows.map Grid.ofRows
private theorem box30328_13_gram168_run0_eq : (box30328_13_gram164_right.bind (run row30328Orientation.signs 10 0x70a5a075a051a120a0b7a0b5b052b210b0a7ba75)) = box30328_13_gram168_run0 := by decide +kernel

private theorem box30328_13_gram168_run : box30328_13_gram164_right.bind (run row30328Orientation.signs 10 0x70a5a075a051a120a0b7a0b5b052b210b0a7ba75) = box30328_13_gram168_run0 :=
  box30328_13_gram168_run0_eq

def box30328_13_gram168 : Tree 12 := .close 10 0x70a5a075a051a120a0b7a0b5b052b210b0a7ba75
private theorem box30328_13_gram168_checked : box30328_13_gram168.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram164_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram168_run (by decide +kernel)

def box30328_13_gram164 : Tree 12 := .split 1 0xa073 5 7 (-140561289538332) box30328_13_gram165 box30328_13_gram168
private theorem box30328_13_gram164_checked : box30328_13_gram164.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram160_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram164_run box30328_13_gram164_left_eq box30328_13_gram164_right_eq box30328_13_gram165_checked box30328_13_gram168_checked

def box30328_13_gram160 : Tree 12 := .split 4 0x3120b052a0512150 0 7 (90268420643304) box30328_13_gram161 box30328_13_gram164
private theorem box30328_13_gram160_checked : box30328_13_gram160.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram159_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram160_run box30328_13_gram160_left_eq box30328_13_gram160_right_eq box30328_13_gram161_checked box30328_13_gram164_checked

private def box30328_13_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram159_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_13_gram169_run0 : Option (Grid 12) := box30328_13_gram169_run0Rows.map Grid.ofRows
private theorem box30328_13_gram169_run0_eq : (box30328_13_gram159_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_13_gram169_run0 := by decide +kernel

private theorem box30328_13_gram169_run : box30328_13_gram159_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_13_gram169_run0 :=
  box30328_13_gram169_run0_eq

private def box30328_13_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram169_run0 0 0 0 7 (90268420643304) false).map Grid.toRows)
private def box30328_13_gram169_left : Option (Grid 12) := box30328_13_gram169_leftRows.map Grid.ofRows
private theorem box30328_13_gram169_left_eq : splitChild? row30328Orientation.signs box30328_13_gram169_run0 0 0 0 7 (90268420643304) false = box30328_13_gram169_left := by decide +kernel

private def box30328_13_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram169_run0 0 0 0 7 (90268420643304) true).map Grid.toRows)
private def box30328_13_gram169_right : Option (Grid 12) := box30328_13_gram169_rightRows.map Grid.ofRows
private theorem box30328_13_gram169_right_eq : splitChild? row30328Orientation.signs box30328_13_gram169_run0 0 0 0 7 (90268420643304) true = box30328_13_gram169_right := by decide +kernel

private theorem box30328_13_gram170_run : box30328_13_gram169_left.bind (run row30328Orientation.signs 0 0x0) = box30328_13_gram169_left :=
  run_from_zero row30328Orientation.signs 0 box30328_13_gram169_left

private def box30328_13_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram169_left 0 0 5 7 (-140561289538332) false).map Grid.toRows)
private def box30328_13_gram170_left : Option (Grid 12) := box30328_13_gram170_leftRows.map Grid.ofRows
private theorem box30328_13_gram170_left_eq : splitChild? row30328Orientation.signs box30328_13_gram169_left 0 0 5 7 (-140561289538332) false = box30328_13_gram170_left := by decide +kernel

private def box30328_13_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram169_left 0 0 5 7 (-140561289538332) true).map Grid.toRows)
private def box30328_13_gram170_right : Option (Grid 12) := box30328_13_gram170_rightRows.map Grid.ofRows
private theorem box30328_13_gram170_right_eq : splitChild? row30328Orientation.signs box30328_13_gram169_left 0 0 5 7 (-140561289538332) true = box30328_13_gram170_right := by decide +kernel

private def box30328_13_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram170_left.bind (run row30328Orientation.signs 32 0x8563865385726572637253728732823153a082a072a032a0a2703170217063b8a8b753b781b731b782b672b5b1a571a58675b275a175876580736572a372a072a051705187b0a1b071b0b3a072a032a0ba70a370a270b170a0b7b0a772b571a5a172b052b271a051a1b071b072a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_13_gram171_run0 : Option (Grid 12) := box30328_13_gram171_run0Rows.map Grid.ofRows
private theorem box30328_13_gram171_run0_eq : (box30328_13_gram170_left.bind (run row30328Orientation.signs 32 0x8563865385726572637253728732823153a082a072a032a0a2703170217063b8a8b753b781b731b782b672b5b1a571a58675b275a175876580736572a372a072a051705187b0a1b071b0b3a072a032a0ba70a370a270b170a0b7b0a772b571a5a172b052b271a051a1b071b072a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75)) = box30328_13_gram171_run0 := by decide +kernel

private def box30328_13_gram171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram171_run0.bind (run row30328Orientation.signs 32 0x8563865385726572637253728732823153a082a072a032a0a2703170217063b8a8b753b781b731b782b672b5b1a571a58675b275a175876580736572a372a072a051))).map Grid.toRows)
private def box30328_13_gram171_run32 : Option (Grid 12) := box30328_13_gram171_run32Rows.map Grid.ofRows
private theorem box30328_13_gram171_run32_eq : (box30328_13_gram171_run0.bind (run row30328Orientation.signs 32 0x8563865385726572637253728732823153a082a072a032a0a2703170217063b8a8b753b781b731b782b672b5b1a571a58675b275a175876580736572a372a072a051)) = box30328_13_gram171_run32 := by decide +kernel

private def box30328_13_gram171_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram171_run32.bind (run row30328Orientation.signs 1 0x8563))).map Grid.toRows)
private def box30328_13_gram171_run64 : Option (Grid 12) := box30328_13_gram171_run64Rows.map Grid.ofRows
private theorem box30328_13_gram171_run64_eq : (box30328_13_gram171_run32.bind (run row30328Orientation.signs 1 0x8563)) = box30328_13_gram171_run64 := by decide +kernel

private theorem box30328_13_gram171_run : box30328_13_gram170_left.bind (run row30328Orientation.signs 65 0x8563865385726572637253728732823153a082a072a032a0a2703170217063b8a8b753b781b731b782b672b5b1a571a58675b275a175876580736572a372a072a051705187b0a1b071b0b3a072a032a0ba70a370a270b170a0b7b0a772b571a5a172b052b271a051a1b071b072a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75) = box30328_13_gram171_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x8563865385726572637253728732823153a082a072a032a0a2703170217063b8a8b753b781b731b782b672b5b1a571a58675b275a175876580736572a372a072a051705187b0a1b071b0b3a072a032a0ba70a370a270b170a0b7b0a772b571a5a172b052b271a051a1b071b072a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75 box30328_13_gram171_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x8563865385726572637253728732823153a082a072a032a0a2703170217063b8a8b753b781b731b782b672b5b1a571a58675b275a175876580736572a372a072a051 box30328_13_gram171_run32_eq (box30328_13_gram171_run64_eq))

def box30328_13_gram171 : Tree 12 := .close 65 0x8563865385726572637253728732823153a082a072a032a0a2703170217063b8a8b753b781b731b782b672b5b1a571a58675b275a175876580736572a372a072a051705187b0a1b071b0b3a072a032a0ba70a370a270b170a0b7b0a772b571a5a172b052b271a051a1b071b072a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75
private theorem box30328_13_gram171_checked : box30328_13_gram171.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram170_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram171_run (by decide +kernel)

private def box30328_13_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram170_right.bind (run row30328Orientation.signs 13 0xb0a7b075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_13_gram172_run0 : Option (Grid 12) := box30328_13_gram172_run0Rows.map Grid.ofRows
private theorem box30328_13_gram172_run0_eq : (box30328_13_gram170_right.bind (run row30328Orientation.signs 13 0xb0a7b075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75)) = box30328_13_gram172_run0 := by decide +kernel

private theorem box30328_13_gram172_run : box30328_13_gram170_right.bind (run row30328Orientation.signs 13 0xb0a7b075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75) = box30328_13_gram172_run0 :=
  box30328_13_gram172_run0_eq

def box30328_13_gram172 : Tree 12 := .close 13 0xb0a7b075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75
private theorem box30328_13_gram172_checked : box30328_13_gram172.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram170_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram172_run (by decide +kernel)

def box30328_13_gram170 : Tree 12 := .split 0 0x0 5 7 (-140561289538332) box30328_13_gram171 box30328_13_gram172
private theorem box30328_13_gram170_checked : box30328_13_gram170.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram169_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram170_run box30328_13_gram170_left_eq box30328_13_gram170_right_eq box30328_13_gram171_checked box30328_13_gram172_checked

private def box30328_13_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram169_right.bind (run row30328Orientation.signs 2 0xa0737230))).map Grid.toRows)
private def box30328_13_gram173_run0 : Option (Grid 12) := box30328_13_gram173_run0Rows.map Grid.ofRows
private theorem box30328_13_gram173_run0_eq : (box30328_13_gram169_right.bind (run row30328Orientation.signs 2 0xa0737230)) = box30328_13_gram173_run0 := by decide +kernel

private theorem box30328_13_gram173_run : box30328_13_gram169_right.bind (run row30328Orientation.signs 2 0xa0737230) = box30328_13_gram173_run0 :=
  box30328_13_gram173_run0_eq

private def box30328_13_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram173_run0 0 0 5 7 (-140561289538332) false).map Grid.toRows)
private def box30328_13_gram173_left : Option (Grid 12) := box30328_13_gram173_leftRows.map Grid.ofRows
private theorem box30328_13_gram173_left_eq : splitChild? row30328Orientation.signs box30328_13_gram173_run0 0 0 5 7 (-140561289538332) false = box30328_13_gram173_left := by decide +kernel

private def box30328_13_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram173_run0 0 0 5 7 (-140561289538332) true).map Grid.toRows)
private def box30328_13_gram173_right : Option (Grid 12) := box30328_13_gram173_rightRows.map Grid.ofRows
private theorem box30328_13_gram173_right_eq : splitChild? row30328Orientation.signs box30328_13_gram173_run0 0 0 5 7 (-140561289538332) true = box30328_13_gram173_right := by decide +kernel

private def box30328_13_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram173_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
private def box30328_13_gram174_run0 : Option (Grid 12) := box30328_13_gram174_run0Rows.map Grid.ofRows
private theorem box30328_13_gram174_run0_eq : (box30328_13_gram173_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_13_gram174_run0 := by decide +kernel

private theorem box30328_13_gram174_run : box30328_13_gram173_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_13_gram174_run0 :=
  box30328_13_gram174_run0_eq

private def box30328_13_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram174_run0 0 0 0 5 (148321177565173) false).map Grid.toRows)
private def box30328_13_gram174_left : Option (Grid 12) := box30328_13_gram174_leftRows.map Grid.ofRows
private theorem box30328_13_gram174_left_eq : splitChild? row30328Orientation.signs box30328_13_gram174_run0 0 0 0 5 (148321177565173) false = box30328_13_gram174_left := by decide +kernel

private def box30328_13_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram174_run0 0 0 0 5 (148321177565173) true).map Grid.toRows)
private def box30328_13_gram174_right : Option (Grid 12) := box30328_13_gram174_rightRows.map Grid.ofRows
private theorem box30328_13_gram174_right_eq : splitChild? row30328Orientation.signs box30328_13_gram174_run0 0 0 0 5 (148321177565173) true = box30328_13_gram174_right := by decide +kernel

private def box30328_13_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram174_left.bind (run row30328Orientation.signs 32 0x82b6b265658386538253637232a063b8867582738753a2536572a37272a032a06510531053b7a2b5b275a37261723172a072b3a072a032a0a0b7b0a772b571a5a3726072b052b271a051a1b071203120a0b7b0a772b571a5b052b271a051a1b072a03270712072b5a0b571a5b052a051a1b0b2a072a0a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_13_gram175_run0 : Option (Grid 12) := box30328_13_gram175_run0Rows.map Grid.ofRows
private theorem box30328_13_gram175_run0_eq : (box30328_13_gram174_left.bind (run row30328Orientation.signs 32 0x82b6b265658386538253637232a063b8867582738753a2536572a37272a032a06510531053b7a2b5b275a37261723172a072b3a072a032a0a0b7b0a772b571a5a3726072b052b271a051a1b071203120a0b7b0a772b571a5b052b271a051a1b072a03270712072b5a0b571a5b052a051a1b0b2a072a0a0b5b0a5b052a0512150)) = box30328_13_gram175_run0 := by decide +kernel

private def box30328_13_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram175_run0.bind (run row30328Orientation.signs 32 0x82b6b265658386538253637232a063b8867582738753a2536572a37272a032a06510531053b7a2b5b275a37261723172a072b3a072a032a0a0b7b0a772b571a5))).map Grid.toRows)
private def box30328_13_gram175_run32 : Option (Grid 12) := box30328_13_gram175_run32Rows.map Grid.ofRows
private theorem box30328_13_gram175_run32_eq : (box30328_13_gram175_run0.bind (run row30328Orientation.signs 32 0x82b6b265658386538253637232a063b8867582738753a2536572a37272a032a06510531053b7a2b5b275a37261723172a072b3a072a032a0a0b7b0a772b571a5)) = box30328_13_gram175_run32 := by decide +kernel

private theorem box30328_13_gram175_run : box30328_13_gram174_left.bind (run row30328Orientation.signs 64 0x82b6b265658386538253637232a063b8867582738753a2536572a37272a032a06510531053b7a2b5b275a37261723172a072b3a072a032a0a0b7b0a772b571a5a3726072b052b271a051a1b071203120a0b7b0a772b571a5b052b271a051a1b072a03270712072b5a0b571a5b052a051a1b0b2a072a0a0b5b0a5b052a0512150) = box30328_13_gram175_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x82b6b265658386538253637232a063b8867582738753a2536572a37272a032a06510531053b7a2b5b275a37261723172a072b3a072a032a0a0b7b0a772b571a5a3726072b052b271a051a1b071203120a0b7b0a772b571a5b052b271a051a1b072a03270712072b5a0b571a5b052a051a1b0b2a072a0a0b5b0a5b052a0512150 box30328_13_gram175_run0_eq (box30328_13_gram175_run32_eq)

def box30328_13_gram175 : Tree 12 := .close 64 0x82b6b265658386538253637232a063b8867582738753a2536572a37272a032a06510531053b7a2b5b275a37261723172a072b3a072a032a0a0b7b0a772b571a5a3726072b052b271a051a1b071203120a0b7b0a772b571a5b052b271a051a1b072a03270712072b5a0b571a5b052a051a1b0b2a072a0a0b5b0a5b052a0512150
private theorem box30328_13_gram175_checked : box30328_13_gram175.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram174_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram175_run (by decide +kernel)

private def box30328_13_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram174_right.bind (run row30328Orientation.signs 32 0x60b880b686738073637260728762b052b271b07171b086a072a032a063b882b6b1a5a853a2538253a672a372a172a0726072b052b271b071a05171b086a072a032a0a8b7a2b5b1a582a382738073a8538753a672a372a172a0726072b271b071a05171b072a053103210a8b7a2b5b1a5a172b271b071a05171b0b3a072a03170b1a5a372a1723172a072b052b271b07171b072a072b571a5b052b271a051a1b071b072a032a0b052a051a1b0b2a0a370712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_13_gram176_run0 : Option (Grid 12) := box30328_13_gram176_run0Rows.map Grid.ofRows
private theorem box30328_13_gram176_run0_eq : (box30328_13_gram174_right.bind (run row30328Orientation.signs 32 0x60b880b686738073637260728762b052b271b07171b086a072a032a063b882b6b1a5a853a2538253a672a372a172a0726072b052b271b071a05171b086a072a032a0a8b7a2b5b1a582a382738073a8538753a672a372a172a0726072b271b071a05171b072a053103210a8b7a2b5b1a5a172b271b071a05171b0b3a072a03170b1a5a372a1723172a072b052b271b07171b072a072b571a5b052b271a051a1b071b072a032a0b052a051a1b0b2a0a370712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150)) = box30328_13_gram176_run0 := by decide +kernel

private def box30328_13_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram176_run0.bind (run row30328Orientation.signs 32 0x60b880b686738073637260728762b052b271b07171b086a072a032a063b882b6b1a5a853a2538253a672a372a172a0726072b052b271b071a05171b086a072a032a0a8b7a2b5b1a582a382738073a8538753a672a372a172a0726072b271b071a05171b072a053103210a8b7a2b5b1a5a172b271b071a05171b0b3a072a03170b1a5a372a1723172a072b052))).map Grid.toRows)
private def box30328_13_gram176_run32 : Option (Grid 12) := box30328_13_gram176_run32Rows.map Grid.ofRows
private theorem box30328_13_gram176_run32_eq : (box30328_13_gram176_run0.bind (run row30328Orientation.signs 32 0x60b880b686738073637260728762b052b271b07171b086a072a032a063b882b6b1a5a853a2538253a672a372a172a0726072b052b271b071a05171b086a072a032a0a8b7a2b5b1a582a382738073a8538753a672a372a172a0726072b271b071a05171b072a053103210a8b7a2b5b1a5a172b271b071a05171b0b3a072a03170b1a5a372a1723172a072b052)) = box30328_13_gram176_run32 := by decide +kernel

private def box30328_13_gram176_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram176_run32.bind (run row30328Orientation.signs 32 0x60b880b686738073637260728762b052b271b07171b086a072a032a063b882b6b1a5a853a2538253a672a372a172a0726072b052b271b071a05171b086a072a032a0a8b7a2b5b1a582a38273))).map Grid.toRows)
private def box30328_13_gram176_run64 : Option (Grid 12) := box30328_13_gram176_run64Rows.map Grid.ofRows
private theorem box30328_13_gram176_run64_eq : (box30328_13_gram176_run32.bind (run row30328Orientation.signs 32 0x60b880b686738073637260728762b052b271b07171b086a072a032a063b882b6b1a5a853a2538253a672a372a172a0726072b052b271b071a05171b086a072a032a0a8b7a2b5b1a582a38273)) = box30328_13_gram176_run64 := by decide +kernel

private def box30328_13_gram176_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram176_run64.bind (run row30328Orientation.signs 6 0x60b880b68673807363726072))).map Grid.toRows)
private def box30328_13_gram176_run96 : Option (Grid 12) := box30328_13_gram176_run96Rows.map Grid.ofRows
private theorem box30328_13_gram176_run96_eq : (box30328_13_gram176_run64.bind (run row30328Orientation.signs 6 0x60b880b68673807363726072)) = box30328_13_gram176_run96 := by decide +kernel

private theorem box30328_13_gram176_run : box30328_13_gram174_right.bind (run row30328Orientation.signs 102 0x60b880b686738073637260728762b052b271b07171b086a072a032a063b882b6b1a5a853a2538253a672a372a172a0726072b052b271b071a05171b086a072a032a0a8b7a2b5b1a582a382738073a8538753a672a372a172a0726072b271b071a05171b072a053103210a8b7a2b5b1a5a172b271b071a05171b0b3a072a03170b1a5a372a1723172a072b052b271b07171b072a072b571a5b052b271a051a1b071b072a032a0b052a051a1b0b2a0a370712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150) = box30328_13_gram176_run96 :=
  run_from_eq row30328Orientation.signs 32 70 0x60b880b686738073637260728762b052b271b07171b086a072a032a063b882b6b1a5a853a2538253a672a372a172a0726072b052b271b071a05171b086a072a032a0a8b7a2b5b1a582a382738073a8538753a672a372a172a0726072b271b071a05171b072a053103210a8b7a2b5b1a5a172b271b071a05171b0b3a072a03170b1a5a372a1723172a072b052b271b07171b072a072b571a5b052b271a051a1b071b072a032a0b052a051a1b0b2a0a370712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150 box30328_13_gram176_run0_eq (run_from_eq row30328Orientation.signs 32 38 0x60b880b686738073637260728762b052b271b07171b086a072a032a063b882b6b1a5a853a2538253a672a372a172a0726072b052b271b071a05171b086a072a032a0a8b7a2b5b1a582a382738073a8538753a672a372a172a0726072b271b071a05171b072a053103210a8b7a2b5b1a5a172b271b071a05171b0b3a072a03170b1a5a372a1723172a072b052 box30328_13_gram176_run32_eq (run_from_eq row30328Orientation.signs 32 6 0x60b880b686738073637260728762b052b271b07171b086a072a032a063b882b6b1a5a853a2538253a672a372a172a0726072b052b271b071a05171b086a072a032a0a8b7a2b5b1a582a38273 box30328_13_gram176_run64_eq (box30328_13_gram176_run96_eq)))

def box30328_13_gram176 : Tree 12 := .close 102 0x60b880b686738073637260728762b052b271b07171b086a072a032a063b882b6b1a5a853a2538253a672a372a172a0726072b052b271b071a05171b086a072a032a0a8b7a2b5b1a582a382738073a8538753a672a372a172a0726072b271b071a05171b072a053103210a8b7a2b5b1a5a172b271b071a05171b0b3a072a03170b1a5a372a1723172a072b052b271b07171b072a072b571a5b052b271a051a1b071b072a032a0b052a051a1b0b2a0a370712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150
private theorem box30328_13_gram176_checked : box30328_13_gram176.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram174_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram176_run (by decide +kernel)

def box30328_13_gram174 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 5 (148321177565173) box30328_13_gram175 box30328_13_gram176
private theorem box30328_13_gram174_checked : box30328_13_gram174.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram173_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram174_run box30328_13_gram174_left_eq box30328_13_gram174_right_eq box30328_13_gram175_checked box30328_13_gram176_checked

private def box30328_13_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram173_right.bind (run row30328Orientation.signs 5 0x65a7b3a7b0a7b2a5ba75))).map Grid.toRows)
private def box30328_13_gram177_run0 : Option (Grid 12) := box30328_13_gram177_run0Rows.map Grid.ofRows
private theorem box30328_13_gram177_run0_eq : (box30328_13_gram173_right.bind (run row30328Orientation.signs 5 0x65a7b3a7b0a7b2a5ba75)) = box30328_13_gram177_run0 := by decide +kernel

private theorem box30328_13_gram177_run : box30328_13_gram173_right.bind (run row30328Orientation.signs 5 0x65a7b3a7b0a7b2a5ba75) = box30328_13_gram177_run0 :=
  box30328_13_gram177_run0_eq

private def box30328_13_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram177_run0 0 0 0 5 (148321177565173) false).map Grid.toRows)
private def box30328_13_gram177_left : Option (Grid 12) := box30328_13_gram177_leftRows.map Grid.ofRows
private theorem box30328_13_gram177_left_eq : splitChild? row30328Orientation.signs box30328_13_gram177_run0 0 0 0 5 (148321177565173) false = box30328_13_gram177_left := by decide +kernel

private def box30328_13_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram177_run0 0 0 0 5 (148321177565173) true).map Grid.toRows)
private def box30328_13_gram177_right : Option (Grid 12) := box30328_13_gram177_rightRows.map Grid.ofRows
private theorem box30328_13_gram177_right_eq : splitChild? row30328Orientation.signs box30328_13_gram177_run0 0 0 0 5 (148321177565173) true = box30328_13_gram177_right := by decide +kernel

private def box30328_13_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram177_left.bind (run row30328Orientation.signs 17 0x75a0a0b7a075b052a051a120b210a0b7b0a7b052a051a120b210a0b7a0b5b0522150))).map Grid.toRows)
private def box30328_13_gram178_run0 : Option (Grid 12) := box30328_13_gram178_run0Rows.map Grid.ofRows
private theorem box30328_13_gram178_run0_eq : (box30328_13_gram177_left.bind (run row30328Orientation.signs 17 0x75a0a0b7a075b052a051a120b210a0b7b0a7b052a051a120b210a0b7a0b5b0522150)) = box30328_13_gram178_run0 := by decide +kernel

private theorem box30328_13_gram178_run : box30328_13_gram177_left.bind (run row30328Orientation.signs 17 0x75a0a0b7a075b052a051a120b210a0b7b0a7b052a051a120b210a0b7a0b5b0522150) = box30328_13_gram178_run0 :=
  box30328_13_gram178_run0_eq

def box30328_13_gram178 : Tree 12 := .close 17 0x75a0a0b7a075b052a051a120b210a0b7b0a7b052a051a120b210a0b7a0b5b0522150
private theorem box30328_13_gram178_checked : box30328_13_gram178.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram177_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram178_run (by decide +kernel)

private def box30328_13_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram177_right.bind (run row30328Orientation.signs 5 0xa0b571a5a152b0522150))).map Grid.toRows)
private def box30328_13_gram179_run0 : Option (Grid 12) := box30328_13_gram179_run0Rows.map Grid.ofRows
private theorem box30328_13_gram179_run0_eq : (box30328_13_gram177_right.bind (run row30328Orientation.signs 5 0xa0b571a5a152b0522150)) = box30328_13_gram179_run0 := by decide +kernel

private theorem box30328_13_gram179_run : box30328_13_gram177_right.bind (run row30328Orientation.signs 5 0xa0b571a5a152b0522150) = box30328_13_gram179_run0 :=
  box30328_13_gram179_run0_eq

private def box30328_13_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram179_run0 0 0 0 7 (101878972027678) false).map Grid.toRows)
private def box30328_13_gram179_left : Option (Grid 12) := box30328_13_gram179_leftRows.map Grid.ofRows
private theorem box30328_13_gram179_left_eq : splitChild? row30328Orientation.signs box30328_13_gram179_run0 0 0 0 7 (101878972027678) false = box30328_13_gram179_left := by decide +kernel

private def box30328_13_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram179_run0 0 0 0 7 (101878972027678) true).map Grid.toRows)
private def box30328_13_gram179_right : Option (Grid 12) := box30328_13_gram179_rightRows.map Grid.ofRows
private theorem box30328_13_gram179_right_eq : splitChild? row30328Orientation.signs box30328_13_gram179_run0 0 0 0 7 (101878972027678) true = box30328_13_gram179_right := by decide +kernel

private def box30328_13_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram179_left.bind (run row30328Orientation.signs 12 0xb0a7b075b052a051a120b210a0b7b0a7b052b27172a07120))).map Grid.toRows)
private def box30328_13_gram180_run0 : Option (Grid 12) := box30328_13_gram180_run0Rows.map Grid.ofRows
private theorem box30328_13_gram180_run0_eq : (box30328_13_gram179_left.bind (run row30328Orientation.signs 12 0xb0a7b075b052a051a120b210a0b7b0a7b052b27172a07120)) = box30328_13_gram180_run0 := by decide +kernel

private theorem box30328_13_gram180_run : box30328_13_gram179_left.bind (run row30328Orientation.signs 12 0xb0a7b075b052a051a120b210a0b7b0a7b052b27172a07120) = box30328_13_gram180_run0 :=
  box30328_13_gram180_run0_eq

def box30328_13_gram180 : Tree 12 := .close 12 0xb0a7b075b052a051a120b210a0b7b0a7b052b27172a07120
private theorem box30328_13_gram180_checked : box30328_13_gram180.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram179_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram180_run (by decide +kernel)

private def box30328_13_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram179_right.bind (run row30328Orientation.signs 32 0x32a8a8b782b6a2b5b2758765b265658386536572a3726372537272a032a0a370531063b831b7a0b7a2b572b5b1a571a58675b275a1756572b052a05171b0b3a0b2a072a0a370a1207120a0b772b5b052b210b0a7a073))).map Grid.toRows)
private def box30328_13_gram181_run0 : Option (Grid 12) := box30328_13_gram181_run0Rows.map Grid.ofRows
private theorem box30328_13_gram181_run0_eq : (box30328_13_gram179_right.bind (run row30328Orientation.signs 32 0x32a8a8b782b6a2b5b2758765b265658386536572a3726372537272a032a0a370531063b831b7a0b7a2b572b5b1a571a58675b275a1756572b052a05171b0b3a0b2a072a0a370a1207120a0b772b5b052b210b0a7a073)) = box30328_13_gram181_run0 := by decide +kernel

private def box30328_13_gram181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram181_run0.bind (run row30328Orientation.signs 11 0x32a8a8b782b6a2b5b2758765b265658386536572a372))).map Grid.toRows)
private def box30328_13_gram181_run32 : Option (Grid 12) := box30328_13_gram181_run32Rows.map Grid.ofRows
private theorem box30328_13_gram181_run32_eq : (box30328_13_gram181_run0.bind (run row30328Orientation.signs 11 0x32a8a8b782b6a2b5b2758765b265658386536572a372)) = box30328_13_gram181_run32 := by decide +kernel

private theorem box30328_13_gram181_run : box30328_13_gram179_right.bind (run row30328Orientation.signs 43 0x32a8a8b782b6a2b5b2758765b265658386536572a3726372537272a032a0a370531063b831b7a0b7a2b572b5b1a571a58675b275a1756572b052a05171b0b3a0b2a072a0a370a1207120a0b772b5b052b210b0a7a073) = box30328_13_gram181_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x32a8a8b782b6a2b5b2758765b265658386536572a3726372537272a032a0a370531063b831b7a0b7a2b572b5b1a571a58675b275a1756572b052a05171b0b3a0b2a072a0a370a1207120a0b772b5b052b210b0a7a073 box30328_13_gram181_run0_eq (box30328_13_gram181_run32_eq)

def box30328_13_gram181 : Tree 12 := .close 43 0x32a8a8b782b6a2b5b2758765b265658386536572a3726372537272a032a0a370531063b831b7a0b7a2b572b5b1a571a58675b275a1756572b052a05171b0b3a0b2a072a0a370a1207120a0b772b5b052b210b0a7a073
private theorem box30328_13_gram181_checked : box30328_13_gram181.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram179_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram181_run (by decide +kernel)

def box30328_13_gram179 : Tree 12 := .split 5 0xa0b571a5a152b0522150 0 7 (101878972027678) box30328_13_gram180 box30328_13_gram181
private theorem box30328_13_gram179_checked : box30328_13_gram179.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram177_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram179_run box30328_13_gram179_left_eq box30328_13_gram179_right_eq box30328_13_gram180_checked box30328_13_gram181_checked

def box30328_13_gram177 : Tree 12 := .split 5 0x65a7b3a7b0a7b2a5ba75 0 5 (148321177565173) box30328_13_gram178 box30328_13_gram179
private theorem box30328_13_gram177_checked : box30328_13_gram177.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram173_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram177_run box30328_13_gram177_left_eq box30328_13_gram177_right_eq box30328_13_gram178_checked box30328_13_gram179_checked

def box30328_13_gram173 : Tree 12 := .split 2 0xa0737230 5 7 (-140561289538332) box30328_13_gram174 box30328_13_gram177
private theorem box30328_13_gram173_checked : box30328_13_gram173.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram169_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram173_run box30328_13_gram173_left_eq box30328_13_gram173_right_eq box30328_13_gram174_checked box30328_13_gram177_checked

def box30328_13_gram169 : Tree 12 := .split 1 0x2150 0 7 (90268420643304) box30328_13_gram170 box30328_13_gram173
private theorem box30328_13_gram169_checked : box30328_13_gram169.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram159_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram169_run box30328_13_gram169_left_eq box30328_13_gram169_right_eq box30328_13_gram170_checked box30328_13_gram173_checked

def box30328_13_gram159 : Tree 12 := .split 2 0xa1b5ba75 0 5 (136710626180799) box30328_13_gram160 box30328_13_gram169
theorem box30328_13_gram159_checked : box30328_13_gram159.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram115_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram159_run box30328_13_gram159_left_eq box30328_13_gram159_right_eq box30328_13_gram160_checked box30328_13_gram169_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
