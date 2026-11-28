module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box15.Bounds

/-! # Gram checks for row 29512 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29512_15_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram204_left.bind (run row29512Orientation.signs 1 0x8130))).map Grid.toRows)
private def box29512_15_gram205_run0 : Option (Grid 12) := box29512_15_gram205_run0Rows.map Grid.ofRows
private theorem box29512_15_gram205_run0_eq : (box29512_15_gram204_left.bind (run row29512Orientation.signs 1 0x8130)) = box29512_15_gram205_run0 := by decide +kernel

private theorem box29512_15_gram205_run : box29512_15_gram204_left.bind (run row29512Orientation.signs 1 0x8130) = box29512_15_gram205_run0 :=
  box29512_15_gram205_run0_eq

private def box29512_15_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram205_run0 0 0 4 8 (-52354182665582) false).map Grid.toRows)
private def box29512_15_gram205_left : Option (Grid 12) := box29512_15_gram205_leftRows.map Grid.ofRows
private theorem box29512_15_gram205_left_eq : splitChild? row29512Orientation.signs box29512_15_gram205_run0 0 0 4 8 (-52354182665582) false = box29512_15_gram205_left := by decide +kernel

private def box29512_15_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram205_run0 0 0 4 8 (-52354182665582) true).map Grid.toRows)
private def box29512_15_gram205_right : Option (Grid 12) := box29512_15_gram205_rightRows.map Grid.ofRows
private theorem box29512_15_gram205_right_eq : splitChild? row29512Orientation.signs box29512_15_gram205_run0 0 0 4 8 (-52354182665582) true = box29512_15_gram205_right := by decide +kernel

private theorem box29512_15_gram206_run : box29512_15_gram205_left.bind (run row29512Orientation.signs 0 0x0) = box29512_15_gram205_left :=
  run_from_zero row29512Orientation.signs 0 box29512_15_gram205_left

private def box29512_15_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram205_left 0 0 0 8 (143719492372233) false).map Grid.toRows)
private def box29512_15_gram206_left : Option (Grid 12) := box29512_15_gram206_leftRows.map Grid.ofRows
private theorem box29512_15_gram206_left_eq : splitChild? row29512Orientation.signs box29512_15_gram205_left 0 0 0 8 (143719492372233) false = box29512_15_gram206_left := by decide +kernel

private def box29512_15_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram205_left 0 0 0 8 (143719492372233) true).map Grid.toRows)
private def box29512_15_gram206_right : Option (Grid 12) := box29512_15_gram206_rightRows.map Grid.ofRows
private theorem box29512_15_gram206_right_eq : splitChild? row29512Orientation.signs box29512_15_gram205_left 0 0 0 8 (143719492372233) true = box29512_15_gram206_right := by decide +kernel

private def box29512_15_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram206_left.bind (run row29512Orientation.signs 4 0x8072874087424280))).map Grid.toRows)
private def box29512_15_gram207_run0 : Option (Grid 12) := box29512_15_gram207_run0Rows.map Grid.ofRows
private theorem box29512_15_gram207_run0_eq : (box29512_15_gram206_left.bind (run row29512Orientation.signs 4 0x8072874087424280)) = box29512_15_gram207_run0 := by decide +kernel

private theorem box29512_15_gram207_run : box29512_15_gram206_left.bind (run row29512Orientation.signs 4 0x8072874087424280) = box29512_15_gram207_run0 :=
  box29512_15_gram207_run0_eq

def box29512_15_gram207 : Tree 12 := .close 4 0x8072874087424280
private theorem box29512_15_gram207_checked : box29512_15_gram207.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram206_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram207_run (by decide +kernel)

private def box29512_15_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram206_right.bind (run row29512Orientation.signs 32 0x91b7b165917397b19781b521b1976187b186b27661a5b16581a4526397817681b871a65173406340a14064876187b58661a5b165a16581a48561a651a041a140862076206410631081a76187b58661a5a165a7847184a65370826072a0418721638032702170a740864073406340a140762063106487a18761876087a7847184a0847682a082708287218740a28421848742428083408140))).map Grid.toRows)
private def box29512_15_gram208_run0 : Option (Grid 12) := box29512_15_gram208_run0Rows.map Grid.ofRows
private theorem box29512_15_gram208_run0_eq : (box29512_15_gram206_right.bind (run row29512Orientation.signs 32 0x91b7b165917397b19781b521b1976187b186b27661a5b16581a4526397817681b871a65173406340a14064876187b58661a5b165a16581a48561a651a041a140862076206410631081a76187b58661a5a165a7847184a65370826072a0418721638032702170a740864073406340a140762063106487a18761876087a7847184a0847682a082708287218740a28421848742428083408140)) = box29512_15_gram208_run0 := by decide +kernel

private def box29512_15_gram208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram208_run0.bind (run row29512Orientation.signs 32 0x91b7b165917397b19781b521b1976187b186b27661a5b16581a4526397817681b871a65173406340a14064876187b58661a5b165a16581a48561a651a041a140862076206410631081a76187b58661a5a165a7847184a653))).map Grid.toRows)
private def box29512_15_gram208_run32 : Option (Grid 12) := box29512_15_gram208_run32Rows.map Grid.ofRows
private theorem box29512_15_gram208_run32_eq : (box29512_15_gram208_run0.bind (run row29512Orientation.signs 32 0x91b7b165917397b19781b521b1976187b186b27661a5b16581a4526397817681b871a65173406340a14064876187b58661a5b165a16581a48561a651a041a140862076206410631081a76187b58661a5a165a7847184a653)) = box29512_15_gram208_run32 := by decide +kernel

private def box29512_15_gram208_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram208_run32.bind (run row29512Orientation.signs 12 0x91b7b165917397b19781b521b1976187b186b27661a5b165))).map Grid.toRows)
private def box29512_15_gram208_run64 : Option (Grid 12) := box29512_15_gram208_run64Rows.map Grid.ofRows
private theorem box29512_15_gram208_run64_eq : (box29512_15_gram208_run32.bind (run row29512Orientation.signs 12 0x91b7b165917397b19781b521b1976187b186b27661a5b165)) = box29512_15_gram208_run64 := by decide +kernel

private theorem box29512_15_gram208_run : box29512_15_gram206_right.bind (run row29512Orientation.signs 76 0x91b7b165917397b19781b521b1976187b186b27661a5b16581a4526397817681b871a65173406340a14064876187b58661a5b165a16581a48561a651a041a140862076206410631081a76187b58661a5a165a7847184a65370826072a0418721638032702170a740864073406340a140762063106487a18761876087a7847184a0847682a082708287218740a28421848742428083408140) = box29512_15_gram208_run64 :=
  run_from_eq row29512Orientation.signs 32 44 0x91b7b165917397b19781b521b1976187b186b27661a5b16581a4526397817681b871a65173406340a14064876187b58661a5b165a16581a48561a651a041a140862076206410631081a76187b58661a5a165a7847184a65370826072a0418721638032702170a740864073406340a140762063106487a18761876087a7847184a0847682a082708287218740a28421848742428083408140 box29512_15_gram208_run0_eq (run_from_eq row29512Orientation.signs 32 12 0x91b7b165917397b19781b521b1976187b186b27661a5b16581a4526397817681b871a65173406340a14064876187b58661a5b165a16581a48561a651a041a140862076206410631081a76187b58661a5a165a7847184a653 box29512_15_gram208_run32_eq (box29512_15_gram208_run64_eq))

def box29512_15_gram208 : Tree 12 := .close 76 0x91b7b165917397b19781b521b1976187b186b27661a5b16581a4526397817681b871a65173406340a14064876187b58661a5b165a16581a48561a651a041a140862076206410631081a76187b58661a5a165a7847184a65370826072a0418721638032702170a740864073406340a140762063106487a18761876087a7847184a0847682a082708287218740a28421848742428083408140
private theorem box29512_15_gram208_checked : box29512_15_gram208.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram206_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram208_run (by decide +kernel)

def box29512_15_gram206 : Tree 12 := .split 0 0x0 0 8 (143719492372233) box29512_15_gram207 box29512_15_gram208
private theorem box29512_15_gram206_checked : box29512_15_gram206.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram205_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram206_run box29512_15_gram206_left_eq box29512_15_gram206_right_eq box29512_15_gram207_checked box29512_15_gram208_checked

private def box29512_15_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram205_right.bind (run row29512Orientation.signs 24 0xa185a16585a46184a1548154548185418640814064a854a885a684a6a68480646480864064a860846482854142808140))).map Grid.toRows)
private def box29512_15_gram209_run0 : Option (Grid 12) := box29512_15_gram209_run0Rows.map Grid.ofRows
private theorem box29512_15_gram209_run0_eq : (box29512_15_gram205_right.bind (run row29512Orientation.signs 24 0xa185a16585a46184a1548154548185418640814064a854a885a684a6a68480646480864064a860846482854142808140)) = box29512_15_gram209_run0 := by decide +kernel

private theorem box29512_15_gram209_run : box29512_15_gram205_right.bind (run row29512Orientation.signs 24 0xa185a16585a46184a1548154548185418640814064a854a885a684a6a68480646480864064a860846482854142808140) = box29512_15_gram209_run0 :=
  box29512_15_gram209_run0_eq

def box29512_15_gram209 : Tree 12 := .close 24 0xa185a16585a46184a1548154548185418640814064a854a885a684a6a68480646480864064a860846482854142808140
private theorem box29512_15_gram209_checked : box29512_15_gram209.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram205_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram209_run (by decide +kernel)

def box29512_15_gram205 : Tree 12 := .split 1 0x8130 4 8 (-52354182665582) box29512_15_gram206 box29512_15_gram209
theorem box29512_15_gram205_checked : box29512_15_gram205.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram204_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram205_run box29512_15_gram205_left_eq box29512_15_gram205_right_eq box29512_15_gram206_checked box29512_15_gram209_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
