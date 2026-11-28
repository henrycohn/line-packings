module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_14_gram47_run : box27686_14_gram25_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram25_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram25_right

private def box27686_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram25_right 0 0 1 7 (-160205639698577) false).map Grid.toRows)
private def box27686_14_gram47_left : Option (Grid 12) := box27686_14_gram47_leftRows.map Grid.ofRows
private theorem box27686_14_gram47_left_eq : splitChild? row27686Orientation.signs box27686_14_gram25_right 0 0 1 7 (-160205639698577) false = box27686_14_gram47_left := by decide +kernel

private def box27686_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram25_right 0 0 1 7 (-160205639698577) true).map Grid.toRows)
private def box27686_14_gram47_right : Option (Grid 12) := box27686_14_gram47_rightRows.map Grid.ofRows
private theorem box27686_14_gram47_right_eq : splitChild? row27686Orientation.signs box27686_14_gram25_right 0 0 1 7 (-160205639698577) true = box27686_14_gram47_right := by decide +kernel

private def box27686_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram47_left.bind (run row27686Orientation.signs 32 0x9740713021303210a1749174a4717031713021303210a1747031713021303210213032109073a471954170319740923071302130321021a75471327170417531))).map Grid.toRows)
private def box27686_14_gram48_run0 : Option (Grid 12) := box27686_14_gram48_run0Rows.map Grid.ofRows
private theorem box27686_14_gram48_run0_eq : (box27686_14_gram47_left.bind (run row27686Orientation.signs 32 0x9740713021303210a1749174a4717031713021303210a1747031713021303210213032109073a471954170319740923071302130321021a75471327170417531)) = box27686_14_gram48_run0 := by decide +kernel

private theorem box27686_14_gram48_run : box27686_14_gram47_left.bind (run row27686Orientation.signs 32 0x9740713021303210a1749174a4717031713021303210a1747031713021303210213032109073a471954170319740923071302130321021a75471327170417531) = box27686_14_gram48_run0 :=
  box27686_14_gram48_run0_eq

private def box27686_14_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram48_run0 0 0 1 10 (67846268171084) false).map Grid.toRows)
private def box27686_14_gram48_left : Option (Grid 12) := box27686_14_gram48_leftRows.map Grid.ofRows
private theorem box27686_14_gram48_left_eq : splitChild? row27686Orientation.signs box27686_14_gram48_run0 0 0 1 10 (67846268171084) false = box27686_14_gram48_left := by decide +kernel

private def box27686_14_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram48_run0 0 0 1 10 (67846268171084) true).map Grid.toRows)
private def box27686_14_gram48_right : Option (Grid 12) := box27686_14_gram48_rightRows.map Grid.ofRows
private theorem box27686_14_gram48_right_eq : splitChild? row27686Orientation.signs box27686_14_gram48_run0 0 0 1 10 (67846268171084) true = box27686_14_gram48_right := by decide +kernel

private def box27686_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram48_left.bind (run row27686Orientation.signs 32 0x8793987387a2985282a1a271a251732197407130321082a721a771a487939073986382636352a15286a1a471a271a2517321702197406320321052a721a771a4967395739273617390737653a6526352a152615275a1a471a271a251732153217021974071306320321052a721a79073607376536352a15275a1a271a251703173216320321052a721a7a17475a1a471a271a251))).map Grid.toRows)
private def box27686_14_gram49_run0 : Option (Grid 12) := box27686_14_gram49_run0Rows.map Grid.ofRows
private theorem box27686_14_gram49_run0_eq : (box27686_14_gram48_left.bind (run row27686Orientation.signs 32 0x8793987387a2985282a1a271a251732197407130321082a721a771a487939073986382636352a15286a1a471a271a2517321702197406320321052a721a771a4967395739273617390737653a6526352a152615275a1a471a271a251732153217021974071306320321052a721a79073607376536352a15275a1a271a251703173216320321052a721a7a17475a1a471a271a251)) = box27686_14_gram49_run0 := by decide +kernel

private def box27686_14_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram49_run0.bind (run row27686Orientation.signs 32 0x8793987387a2985282a1a271a251732197407130321082a721a771a487939073986382636352a15286a1a471a271a2517321702197406320321052a721a771a4967395739273617390737653a6526352a1526152))).map Grid.toRows)
private def box27686_14_gram49_run32 : Option (Grid 12) := box27686_14_gram49_run32Rows.map Grid.ofRows
private theorem box27686_14_gram49_run32_eq : (box27686_14_gram49_run0.bind (run row27686Orientation.signs 32 0x8793987387a2985282a1a271a251732197407130321082a721a771a487939073986382636352a15286a1a471a271a2517321702197406320321052a721a771a4967395739273617390737653a6526352a1526152)) = box27686_14_gram49_run32 := by decide +kernel

private def box27686_14_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram49_run32.bind (run row27686Orientation.signs 10 0x8793987387a2985282a1a271a251732197407130))).map Grid.toRows)
private def box27686_14_gram49_run64 : Option (Grid 12) := box27686_14_gram49_run64Rows.map Grid.ofRows
private theorem box27686_14_gram49_run64_eq : (box27686_14_gram49_run32.bind (run row27686Orientation.signs 10 0x8793987387a2985282a1a271a251732197407130)) = box27686_14_gram49_run64 := by decide +kernel

private theorem box27686_14_gram49_run : box27686_14_gram48_left.bind (run row27686Orientation.signs 74 0x8793987387a2985282a1a271a251732197407130321082a721a771a487939073986382636352a15286a1a471a271a2517321702197406320321052a721a771a4967395739273617390737653a6526352a152615275a1a471a271a251732153217021974071306320321052a721a79073607376536352a15275a1a271a251703173216320321052a721a7a17475a1a471a271a251) = box27686_14_gram49_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x8793987387a2985282a1a271a251732197407130321082a721a771a487939073986382636352a15286a1a471a271a2517321702197406320321052a721a771a4967395739273617390737653a6526352a152615275a1a471a271a251732153217021974071306320321052a721a79073607376536352a15275a1a271a251703173216320321052a721a7a17475a1a471a271a251 box27686_14_gram49_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x8793987387a2985282a1a271a251732197407130321082a721a771a487939073986382636352a15286a1a471a271a2517321702197406320321052a721a771a4967395739273617390737653a6526352a1526152 box27686_14_gram49_run32_eq (box27686_14_gram49_run64_eq))

def box27686_14_gram49 : Tree 12 := .close 74 0x8793987387a2985282a1a271a251732197407130321082a721a771a487939073986382636352a15286a1a471a271a2517321702197406320321052a721a771a4967395739273617390737653a6526352a152615275a1a471a271a251732153217021974071306320321052a721a79073607376536352a15275a1a271a251703173216320321052a721a7a17475a1a471a271a251
private theorem box27686_14_gram49_checked : box27686_14_gram49.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram48_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram49_run (by decide +kernel)

private def box27686_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram48_right.bind (run row27686Orientation.signs 1 0xa974))).map Grid.toRows)
private def box27686_14_gram50_run0 : Option (Grid 12) := box27686_14_gram50_run0Rows.map Grid.ofRows
private theorem box27686_14_gram50_run0_eq : (box27686_14_gram48_right.bind (run row27686Orientation.signs 1 0xa974)) = box27686_14_gram50_run0 := by decide +kernel

private theorem box27686_14_gram50_run : box27686_14_gram48_right.bind (run row27686Orientation.signs 1 0xa974) = box27686_14_gram50_run0 :=
  box27686_14_gram50_run0_eq

private def box27686_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram50_run0 0 0 3 7 (-8825760515265) false).map Grid.toRows)
private def box27686_14_gram50_left : Option (Grid 12) := box27686_14_gram50_leftRows.map Grid.ofRows
private theorem box27686_14_gram50_left_eq : splitChild? row27686Orientation.signs box27686_14_gram50_run0 0 0 3 7 (-8825760515265) false = box27686_14_gram50_left := by decide +kernel

private def box27686_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram50_run0 0 0 3 7 (-8825760515265) true).map Grid.toRows)
private def box27686_14_gram50_right : Option (Grid 12) := box27686_14_gram50_rightRows.map Grid.ofRows
private theorem box27686_14_gram50_right_eq : splitChild? row27686Orientation.signs box27686_14_gram50_run0 0 0 3 7 (-8825760515265) true = box27686_14_gram50_right := by decide +kernel

private def box27686_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram50_left.bind (run row27686Orientation.signs 7 0xa0419073a471a071974071307031))).map Grid.toRows)
private def box27686_14_gram51_run0 : Option (Grid 12) := box27686_14_gram51_run0Rows.map Grid.ofRows
private theorem box27686_14_gram51_run0_eq : (box27686_14_gram50_left.bind (run row27686Orientation.signs 7 0xa0419073a471a071974071307031)) = box27686_14_gram51_run0 := by decide +kernel

private theorem box27686_14_gram51_run : box27686_14_gram50_left.bind (run row27686Orientation.signs 7 0xa0419073a471a071974071307031) = box27686_14_gram51_run0 :=
  box27686_14_gram51_run0_eq

private def box27686_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram51_run0 0 0 1 10 (90849447563864) false).map Grid.toRows)
private def box27686_14_gram51_left : Option (Grid 12) := box27686_14_gram51_leftRows.map Grid.ofRows
private theorem box27686_14_gram51_left_eq : splitChild? row27686Orientation.signs box27686_14_gram51_run0 0 0 1 10 (90849447563864) false = box27686_14_gram51_left := by decide +kernel

private def box27686_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram51_run0 0 0 1 10 (90849447563864) true).map Grid.toRows)
private def box27686_14_gram51_right : Option (Grid 12) := box27686_14_gram51_rightRows.map Grid.ofRows
private theorem box27686_14_gram51_right_eq : splitChild? row27686Orientation.signs box27686_14_gram51_run0 0 0 1 10 (90849447563864) true = box27686_14_gram51_right := by decide +kernel

private def box27686_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram51_left.bind (run row27686Orientation.signs 11 0xa097a094a983a341a041a970987087a3a471a3414370))).map Grid.toRows)
private def box27686_14_gram52_run0 : Option (Grid 12) := box27686_14_gram52_run0Rows.map Grid.ofRows
private theorem box27686_14_gram52_run0_eq : (box27686_14_gram51_left.bind (run row27686Orientation.signs 11 0xa097a094a983a341a041a970987087a3a471a3414370)) = box27686_14_gram52_run0 := by decide +kernel

private theorem box27686_14_gram52_run : box27686_14_gram51_left.bind (run row27686Orientation.signs 11 0xa097a094a983a341a041a970987087a3a471a3414370) = box27686_14_gram52_run0 :=
  box27686_14_gram52_run0_eq

def box27686_14_gram52 : Tree 12 := .close 11 0xa097a094a983a341a041a970987087a3a471a3414370
private theorem box27686_14_gram52_checked : box27686_14_gram52.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram51_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram52_run (by decide +kernel)

private def box27686_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram51_right.bind (run row27686Orientation.signs 23 0xa097a094a983a341a490a970987080a980a3a983a051a0415041a970987087a380a354a1a471a341a04140314370))).map Grid.toRows)
private def box27686_14_gram53_run0 : Option (Grid 12) := box27686_14_gram53_run0Rows.map Grid.ofRows
private theorem box27686_14_gram53_run0_eq : (box27686_14_gram51_right.bind (run row27686Orientation.signs 23 0xa097a094a983a341a490a970987080a980a3a983a051a0415041a970987087a380a354a1a471a341a04140314370)) = box27686_14_gram53_run0 := by decide +kernel

private theorem box27686_14_gram53_run : box27686_14_gram51_right.bind (run row27686Orientation.signs 23 0xa097a094a983a341a490a970987080a980a3a983a051a0415041a970987087a380a354a1a471a341a04140314370) = box27686_14_gram53_run0 :=
  box27686_14_gram53_run0_eq

def box27686_14_gram53 : Tree 12 := .close 23 0xa097a094a983a341a490a970987080a980a3a983a051a0415041a970987087a380a354a1a471a341a04140314370
private theorem box27686_14_gram53_checked : box27686_14_gram53.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram51_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram53_run (by decide +kernel)

def box27686_14_gram51 : Tree 12 := .split 7 0xa0419073a471a071974071307031 1 10 (90849447563864) box27686_14_gram52 box27686_14_gram53
private theorem box27686_14_gram51_checked : box27686_14_gram51.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram50_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram51_run box27686_14_gram51_left_eq box27686_14_gram51_right_eq box27686_14_gram52_checked box27686_14_gram53_checked

private def box27686_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram50_right.bind (run row27686Orientation.signs 15 0x73a88793a372a27198217321974082307130213032109273217332717031))).map Grid.toRows)
private def box27686_14_gram54_run0 : Option (Grid 12) := box27686_14_gram54_run0Rows.map Grid.ofRows
private theorem box27686_14_gram54_run0_eq : (box27686_14_gram50_right.bind (run row27686Orientation.signs 15 0x73a88793a372a27198217321974082307130213032109273217332717031)) = box27686_14_gram54_run0 := by decide +kernel

private theorem box27686_14_gram54_run : box27686_14_gram50_right.bind (run row27686Orientation.signs 15 0x73a88793a372a27198217321974082307130213032109273217332717031) = box27686_14_gram54_run0 :=
  box27686_14_gram54_run0_eq

def box27686_14_gram54 : Tree 12 := .close 15 0x73a88793a372a27198217321974082307130213032109273217332717031
private theorem box27686_14_gram54_checked : box27686_14_gram54.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram50_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram54_run (by decide +kernel)

def box27686_14_gram50 : Tree 12 := .split 1 0xa974 3 7 (-8825760515265) box27686_14_gram51 box27686_14_gram54
private theorem box27686_14_gram50_checked : box27686_14_gram50.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram48_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram50_run box27686_14_gram50_left_eq box27686_14_gram50_right_eq box27686_14_gram51_checked box27686_14_gram54_checked

def box27686_14_gram48 : Tree 12 := .split 32 0x9740713021303210a1749174a4717031713021303210a1747031713021303210213032109073a471954170319740923071302130321021a75471327170417531 1 10 (67846268171084) box27686_14_gram49 box27686_14_gram50
private theorem box27686_14_gram48_checked : box27686_14_gram48.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram47_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram48_run box27686_14_gram48_left_eq box27686_14_gram48_right_eq box27686_14_gram49_checked box27686_14_gram50_checked

private theorem box27686_14_gram55_run : box27686_14_gram47_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram47_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram47_right

private def box27686_14_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram47_right 0 0 1 10 (67499614214712) false).map Grid.toRows)
private def box27686_14_gram55_left : Option (Grid 12) := box27686_14_gram55_leftRows.map Grid.ofRows
private theorem box27686_14_gram55_left_eq : splitChild? row27686Orientation.signs box27686_14_gram47_right 0 0 1 10 (67499614214712) false = box27686_14_gram55_left := by decide +kernel

private def box27686_14_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram47_right 0 0 1 10 (67499614214712) true).map Grid.toRows)
private def box27686_14_gram55_right : Option (Grid 12) := box27686_14_gram55_rightRows.map Grid.ofRows
private theorem box27686_14_gram55_right_eq : splitChild? row27686Orientation.signs box27686_14_gram47_right 0 0 1 10 (67499614214712) true = box27686_14_gram55_right := by decide +kernel

private theorem box27686_14_gram56_run : box27686_14_gram55_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram55_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram55_left

private def box27686_14_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram55_left 0 0 3 7 (-8825760515265) false).map Grid.toRows)
private def box27686_14_gram56_left : Option (Grid 12) := box27686_14_gram56_leftRows.map Grid.ofRows
private theorem box27686_14_gram56_left_eq : splitChild? row27686Orientation.signs box27686_14_gram55_left 0 0 3 7 (-8825760515265) false = box27686_14_gram56_left := by decide +kernel

private def box27686_14_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram55_left 0 0 3 7 (-8825760515265) true).map Grid.toRows)
private def box27686_14_gram56_right : Option (Grid 12) := box27686_14_gram56_rightRows.map Grid.ofRows
private theorem box27686_14_gram56_right_eq : splitChild? row27686Orientation.signs box27686_14_gram55_left 0 0 3 7 (-8825760515265) true = box27686_14_gram56_right := by decide +kernel

private theorem box27686_14_gram57_run : box27686_14_gram56_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram56_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram56_left

private def box27686_14_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram56_left 0 0 1 7 (-137029133327611) false).map Grid.toRows)
private def box27686_14_gram57_left : Option (Grid 12) := box27686_14_gram57_leftRows.map Grid.ofRows
private theorem box27686_14_gram57_left_eq : splitChild? row27686Orientation.signs box27686_14_gram56_left 0 0 1 7 (-137029133327611) false = box27686_14_gram57_left := by decide +kernel

private def box27686_14_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram56_left 0 0 1 7 (-137029133327611) true).map Grid.toRows)
private def box27686_14_gram57_right : Option (Grid 12) := box27686_14_gram57_rightRows.map Grid.ofRows
private theorem box27686_14_gram57_right_eq : splitChild? row27686Orientation.signs box27686_14_gram56_left 0 0 1 7 (-137029133327611) true = box27686_14_gram57_right := by decide +kernel

private def box27686_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram57_left.bind (run row27686Orientation.signs 18 0x73a8879373a88793983191739740403190734371a341437097404351a471547197417031))).map Grid.toRows)
private def box27686_14_gram58_run0 : Option (Grid 12) := box27686_14_gram58_run0Rows.map Grid.ofRows
private theorem box27686_14_gram58_run0_eq : (box27686_14_gram57_left.bind (run row27686Orientation.signs 18 0x73a8879373a88793983191739740403190734371a341437097404351a471547197417031)) = box27686_14_gram58_run0 := by decide +kernel

private theorem box27686_14_gram58_run : box27686_14_gram57_left.bind (run row27686Orientation.signs 18 0x73a8879373a88793983191739740403190734371a341437097404351a471547197417031) = box27686_14_gram58_run0 :=
  box27686_14_gram58_run0_eq

def box27686_14_gram58 : Tree 12 := .close 18 0x73a8879373a88793983191739740403190734371a341437097404351a471547197417031
private theorem box27686_14_gram58_checked : box27686_14_gram58.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram57_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram58_run (by decide +kernel)

private def box27686_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram57_right.bind (run row27686Orientation.signs 2 0xa4717031))).map Grid.toRows)
private def box27686_14_gram59_run0 : Option (Grid 12) := box27686_14_gram59_run0Rows.map Grid.ofRows
private theorem box27686_14_gram59_run0_eq : (box27686_14_gram57_right.bind (run row27686Orientation.signs 2 0xa4717031)) = box27686_14_gram59_run0 := by decide +kernel

private theorem box27686_14_gram59_run : box27686_14_gram57_right.bind (run row27686Orientation.signs 2 0xa4717031) = box27686_14_gram59_run0 :=
  box27686_14_gram59_run0_eq

private def box27686_14_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram59_run0 0 0 1 10 (44323107843746) false).map Grid.toRows)
private def box27686_14_gram59_left : Option (Grid 12) := box27686_14_gram59_leftRows.map Grid.ofRows
private theorem box27686_14_gram59_left_eq : splitChild? row27686Orientation.signs box27686_14_gram59_run0 0 0 1 10 (44323107843746) false = box27686_14_gram59_left := by decide +kernel

private def box27686_14_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram59_run0 0 0 1 10 (44323107843746) true).map Grid.toRows)
private def box27686_14_gram59_right : Option (Grid 12) := box27686_14_gram59_rightRows.map Grid.ofRows
private theorem box27686_14_gram59_right_eq : splitChild? row27686Orientation.signs box27686_14_gram59_run0 0 0 1 10 (44323107843746) true = box27686_14_gram59_right := by decide +kernel

private def box27686_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram59_left.bind (run row27686Orientation.signs 22 0x987398a187a19740981087a380a3a98380919741a341a0419831403191434371437575a154a1a471a071a941))).map Grid.toRows)
private def box27686_14_gram60_run0 : Option (Grid 12) := box27686_14_gram60_run0Rows.map Grid.ofRows
private theorem box27686_14_gram60_run0_eq : (box27686_14_gram59_left.bind (run row27686Orientation.signs 22 0x987398a187a19740981087a380a3a98380919741a341a0419831403191434371437575a154a1a471a071a941)) = box27686_14_gram60_run0 := by decide +kernel

private theorem box27686_14_gram60_run : box27686_14_gram59_left.bind (run row27686Orientation.signs 22 0x987398a187a19740981087a380a3a98380919741a341a0419831403191434371437575a154a1a471a071a941) = box27686_14_gram60_run0 :=
  box27686_14_gram60_run0_eq

def box27686_14_gram60 : Tree 12 := .close 22 0x987398a187a19740981087a380a3a98380919741a341a0419831403191434371437575a154a1a471a071a941
private theorem box27686_14_gram60_checked : box27686_14_gram60.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram59_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram60_run (by decide +kernel)

private def box27686_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram59_right.bind (run row27686Orientation.signs 13 0x90839873807387a1974087a39741a34191434371437575a154a1))).map Grid.toRows)
private def box27686_14_gram61_run0 : Option (Grid 12) := box27686_14_gram61_run0Rows.map Grid.ofRows
private theorem box27686_14_gram61_run0_eq : (box27686_14_gram59_right.bind (run row27686Orientation.signs 13 0x90839873807387a1974087a39741a34191434371437575a154a1)) = box27686_14_gram61_run0 := by decide +kernel

private theorem box27686_14_gram61_run : box27686_14_gram59_right.bind (run row27686Orientation.signs 13 0x90839873807387a1974087a39741a34191434371437575a154a1) = box27686_14_gram61_run0 :=
  box27686_14_gram61_run0_eq

def box27686_14_gram61 : Tree 12 := .close 13 0x90839873807387a1974087a39741a34191434371437575a154a1
private theorem box27686_14_gram61_checked : box27686_14_gram61.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram59_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram61_run (by decide +kernel)

def box27686_14_gram59 : Tree 12 := .split 2 0xa4717031 1 10 (44323107843746) box27686_14_gram60 box27686_14_gram61
private theorem box27686_14_gram59_checked : box27686_14_gram59.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram57_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram59_run box27686_14_gram59_left_eq box27686_14_gram59_right_eq box27686_14_gram60_checked box27686_14_gram61_checked

def box27686_14_gram57 : Tree 12 := .split 0 0x0 1 7 (-137029133327611) box27686_14_gram58 box27686_14_gram59
private theorem box27686_14_gram57_checked : box27686_14_gram57.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram56_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram57_run box27686_14_gram57_left_eq box27686_14_gram57_right_eq box27686_14_gram58_checked box27686_14_gram59_checked

private theorem box27686_14_gram62_run : box27686_14_gram56_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram56_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram56_right

private def box27686_14_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram56_right 0 0 1 7 (-137029133327611) false).map Grid.toRows)
private def box27686_14_gram62_left : Option (Grid 12) := box27686_14_gram62_leftRows.map Grid.ofRows
private theorem box27686_14_gram62_left_eq : splitChild? row27686Orientation.signs box27686_14_gram56_right 0 0 1 7 (-137029133327611) false = box27686_14_gram62_left := by decide +kernel

private def box27686_14_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram56_right 0 0 1 7 (-137029133327611) true).map Grid.toRows)
private def box27686_14_gram62_right : Option (Grid 12) := box27686_14_gram62_rightRows.map Grid.ofRows
private theorem box27686_14_gram62_right_eq : splitChild? row27686Orientation.signs box27686_14_gram56_right 0 0 1 7 (-137029133327611) true = box27686_14_gram62_right := by decide +kernel

private def box27686_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram62_left.bind (run row27686Orientation.signs 19 0x6370213063203210609791739073765343714370974021a7957475a1a4715471327197417031))).map Grid.toRows)
private def box27686_14_gram63_run0 : Option (Grid 12) := box27686_14_gram63_run0Rows.map Grid.ofRows
private theorem box27686_14_gram63_run0_eq : (box27686_14_gram62_left.bind (run row27686Orientation.signs 19 0x6370213063203210609791739073765343714370974021a7957475a1a4715471327197417031)) = box27686_14_gram63_run0 := by decide +kernel

private theorem box27686_14_gram63_run : box27686_14_gram62_left.bind (run row27686Orientation.signs 19 0x6370213063203210609791739073765343714370974021a7957475a1a4715471327197417031) = box27686_14_gram63_run0 :=
  box27686_14_gram63_run0_eq

private def box27686_14_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram63_run0 0 0 1 10 (44323107843746) false).map Grid.toRows)
private def box27686_14_gram63_left : Option (Grid 12) := box27686_14_gram63_leftRows.map Grid.ofRows
private theorem box27686_14_gram63_left_eq : splitChild? row27686Orientation.signs box27686_14_gram63_run0 0 0 1 10 (44323107843746) false = box27686_14_gram63_left := by decide +kernel

private def box27686_14_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram63_run0 0 0 1 10 (44323107843746) true).map Grid.toRows)
private def box27686_14_gram63_right : Option (Grid 12) := box27686_14_gram63_rightRows.map Grid.ofRows
private theorem box27686_14_gram63_right_eq : splitChild? row27686Orientation.signs box27686_14_gram63_run0 0 0 1 10 (44323107843746) true = box27686_14_gram63_right := by decide +kernel

private def box27686_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram63_left.bind (run row27686Orientation.signs 32 0xa1848493985284a182a1a471a271a251852152a721a79276827684a571a5a27587a39673957392737563765386a1a271a34153418521637082a752a721a7639761a5a67563756173765385a175a154a1a471a271a251))).map Grid.toRows)
private def box27686_14_gram64_run0 : Option (Grid 12) := box27686_14_gram64_run0Rows.map Grid.ofRows
private theorem box27686_14_gram64_run0_eq : (box27686_14_gram63_left.bind (run row27686Orientation.signs 32 0xa1848493985284a182a1a471a271a251852152a721a79276827684a571a5a27587a39673957392737563765386a1a271a34153418521637082a752a721a7639761a5a67563756173765385a175a154a1a471a271a251)) = box27686_14_gram64_run0 := by decide +kernel

private def box27686_14_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram64_run0.bind (run row27686Orientation.signs 11 0xa1848493985284a182a1a471a271a251852152a721a7))).map Grid.toRows)
private def box27686_14_gram64_run32 : Option (Grid 12) := box27686_14_gram64_run32Rows.map Grid.ofRows
private theorem box27686_14_gram64_run32_eq : (box27686_14_gram64_run0.bind (run row27686Orientation.signs 11 0xa1848493985284a182a1a471a271a251852152a721a7)) = box27686_14_gram64_run32 := by decide +kernel

private theorem box27686_14_gram64_run : box27686_14_gram63_left.bind (run row27686Orientation.signs 43 0xa1848493985284a182a1a471a271a251852152a721a79276827684a571a5a27587a39673957392737563765386a1a271a34153418521637082a752a721a7639761a5a67563756173765385a175a154a1a471a271a251) = box27686_14_gram64_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xa1848493985284a182a1a471a271a251852152a721a79276827684a571a5a27587a39673957392737563765386a1a271a34153418521637082a752a721a7639761a5a67563756173765385a175a154a1a471a271a251 box27686_14_gram64_run0_eq (box27686_14_gram64_run32_eq)

def box27686_14_gram64 : Tree 12 := .close 43 0xa1848493985284a182a1a471a271a251852152a721a79276827684a571a5a27587a39673957392737563765386a1a271a34153418521637082a752a721a7639761a5a67563756173765385a175a154a1a471a271a251
private theorem box27686_14_gram64_checked : box27686_14_gram64.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram63_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram64_run (by decide +kernel)

private def box27686_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram63_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341))).map Grid.toRows)
private def box27686_14_gram65_run0 : Option (Grid 12) := box27686_14_gram65_run0Rows.map Grid.ofRows
private theorem box27686_14_gram65_run0_eq : (box27686_14_gram63_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341)) = box27686_14_gram65_run0 := by decide +kernel

private theorem box27686_14_gram65_run : box27686_14_gram63_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341) = box27686_14_gram65_run0 :=
  box27686_14_gram65_run0_eq

def box27686_14_gram65 : Tree 12 := .close 5 0x987387a1987187a3a341
private theorem box27686_14_gram65_checked : box27686_14_gram65.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram63_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram65_run (by decide +kernel)

def box27686_14_gram63 : Tree 12 := .split 19 0x6370213063203210609791739073765343714370974021a7957475a1a4715471327197417031 1 10 (44323107843746) box27686_14_gram64 box27686_14_gram65
private theorem box27686_14_gram63_checked : box27686_14_gram63.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram62_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram63_run box27686_14_gram63_left_eq box27686_14_gram63_right_eq box27686_14_gram64_checked box27686_14_gram65_checked

private def box27686_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram62_right.bind (run row27686Orientation.signs 3 0x547197417031))).map Grid.toRows)
private def box27686_14_gram66_run0 : Option (Grid 12) := box27686_14_gram66_run0Rows.map Grid.ofRows
private theorem box27686_14_gram66_run0_eq : (box27686_14_gram62_right.bind (run row27686Orientation.signs 3 0x547197417031)) = box27686_14_gram66_run0 := by decide +kernel

private theorem box27686_14_gram66_run : box27686_14_gram62_right.bind (run row27686Orientation.signs 3 0x547197417031) = box27686_14_gram66_run0 :=
  box27686_14_gram66_run0_eq

private def box27686_14_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram66_run0 0 0 1 10 (44323107843746) false).map Grid.toRows)
private def box27686_14_gram66_left : Option (Grid 12) := box27686_14_gram66_leftRows.map Grid.ofRows
private theorem box27686_14_gram66_left_eq : splitChild? row27686Orientation.signs box27686_14_gram66_run0 0 0 1 10 (44323107843746) false = box27686_14_gram66_left := by decide +kernel

private def box27686_14_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram66_run0 0 0 1 10 (44323107843746) true).map Grid.toRows)
private def box27686_14_gram66_right : Option (Grid 12) := box27686_14_gram66_rightRows.map Grid.ofRows
private theorem box27686_14_gram66_right_eq : splitChild? row27686Orientation.signs box27686_14_gram66_run0 0 0 1 10 (44323107843746) true = box27686_14_gram66_right := by decide +kernel

private def box27686_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram66_left.bind (run row27686Orientation.signs 3 0x437575a154a1))).map Grid.toRows)
private def box27686_14_gram67_run0 : Option (Grid 12) := box27686_14_gram67_run0Rows.map Grid.ofRows
private theorem box27686_14_gram67_run0_eq : (box27686_14_gram66_left.bind (run row27686Orientation.signs 3 0x437575a154a1)) = box27686_14_gram67_run0 := by decide +kernel

private theorem box27686_14_gram67_run : box27686_14_gram66_left.bind (run row27686Orientation.signs 3 0x437575a154a1) = box27686_14_gram67_run0 :=
  box27686_14_gram67_run0_eq

private def box27686_14_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram67_run0 0 0 3 7 (3140040204500) false).map Grid.toRows)
private def box27686_14_gram67_left : Option (Grid 12) := box27686_14_gram67_leftRows.map Grid.ofRows
private theorem box27686_14_gram67_left_eq : splitChild? row27686Orientation.signs box27686_14_gram67_run0 0 0 3 7 (3140040204500) false = box27686_14_gram67_left := by decide +kernel

private def box27686_14_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram67_run0 0 0 3 7 (3140040204500) true).map Grid.toRows)
private def box27686_14_gram67_right : Option (Grid 12) := box27686_14_gram67_rightRows.map Grid.ofRows
private theorem box27686_14_gram67_right_eq : splitChild? row27686Orientation.signs box27686_14_gram67_run0 0 0 3 7 (3140040204500) true = box27686_14_gram67_right := by decide +kernel

private def box27686_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram67_left.bind (run row27686Orientation.signs 11 0x987387a1987187a3a3419143437197404375a3717031))).map Grid.toRows)
private def box27686_14_gram68_run0 : Option (Grid 12) := box27686_14_gram68_run0Rows.map Grid.ofRows
private theorem box27686_14_gram68_run0_eq : (box27686_14_gram67_left.bind (run row27686Orientation.signs 11 0x987387a1987187a3a3419143437197404375a3717031)) = box27686_14_gram68_run0 := by decide +kernel

private theorem box27686_14_gram68_run : box27686_14_gram67_left.bind (run row27686Orientation.signs 11 0x987387a1987187a3a3419143437197404375a3717031) = box27686_14_gram68_run0 :=
  box27686_14_gram68_run0_eq

def box27686_14_gram68 : Tree 12 := .close 11 0x987387a1987187a3a3419143437197404375a3717031
private theorem box27686_14_gram68_checked : box27686_14_gram68.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram67_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram68_run (by decide +kernel)

private def box27686_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram67_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a34143714370a3717031))).map Grid.toRows)
private def box27686_14_gram69_run0 : Option (Grid 12) := box27686_14_gram69_run0Rows.map Grid.ofRows
private theorem box27686_14_gram69_run0_eq : (box27686_14_gram67_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a34143714370a3717031)) = box27686_14_gram69_run0 := by decide +kernel

private theorem box27686_14_gram69_run : box27686_14_gram67_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a34143714370a3717031) = box27686_14_gram69_run0 :=
  box27686_14_gram69_run0_eq

def box27686_14_gram69 : Tree 12 := .close 10 0x987387a19871974087a3a34143714370a3717031
private theorem box27686_14_gram69_checked : box27686_14_gram69.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram67_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram69_run (by decide +kernel)

def box27686_14_gram67 : Tree 12 := .split 3 0x437575a154a1 3 7 (3140040204500) box27686_14_gram68 box27686_14_gram69
private theorem box27686_14_gram67_checked : box27686_14_gram67.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram66_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram67_run box27686_14_gram67_left_eq box27686_14_gram67_right_eq box27686_14_gram68_checked box27686_14_gram69_checked

private def box27686_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram66_right.bind (run row27686Orientation.signs 13 0x90839873807387a1974087a39741a34191434371435154a1a471))).map Grid.toRows)
private def box27686_14_gram70_run0 : Option (Grid 12) := box27686_14_gram70_run0Rows.map Grid.ofRows
private theorem box27686_14_gram70_run0_eq : (box27686_14_gram66_right.bind (run row27686Orientation.signs 13 0x90839873807387a1974087a39741a34191434371435154a1a471)) = box27686_14_gram70_run0 := by decide +kernel

private theorem box27686_14_gram70_run : box27686_14_gram66_right.bind (run row27686Orientation.signs 13 0x90839873807387a1974087a39741a34191434371435154a1a471) = box27686_14_gram70_run0 :=
  box27686_14_gram70_run0_eq

def box27686_14_gram70 : Tree 12 := .close 13 0x90839873807387a1974087a39741a34191434371435154a1a471
private theorem box27686_14_gram70_checked : box27686_14_gram70.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram66_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram70_run (by decide +kernel)

def box27686_14_gram66 : Tree 12 := .split 3 0x547197417031 1 10 (44323107843746) box27686_14_gram67 box27686_14_gram70
private theorem box27686_14_gram66_checked : box27686_14_gram66.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram62_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram66_run box27686_14_gram66_left_eq box27686_14_gram66_right_eq box27686_14_gram67_checked box27686_14_gram70_checked

def box27686_14_gram62 : Tree 12 := .split 0 0x0 1 7 (-137029133327611) box27686_14_gram63 box27686_14_gram66
private theorem box27686_14_gram62_checked : box27686_14_gram62.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram56_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram62_run box27686_14_gram62_left_eq box27686_14_gram62_right_eq box27686_14_gram63_checked box27686_14_gram66_checked

def box27686_14_gram56 : Tree 12 := .split 0 0x0 3 7 (-8825760515265) box27686_14_gram57 box27686_14_gram62
private theorem box27686_14_gram56_checked : box27686_14_gram56.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram55_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram56_run box27686_14_gram56_left_eq box27686_14_gram56_right_eq box27686_14_gram57_checked box27686_14_gram62_checked

private theorem box27686_14_gram71_run : box27686_14_gram55_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram55_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram55_right

private def box27686_14_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram55_right 0 0 3 7 (-8825760515265) false).map Grid.toRows)
private def box27686_14_gram71_left : Option (Grid 12) := box27686_14_gram71_leftRows.map Grid.ofRows
private theorem box27686_14_gram71_left_eq : splitChild? row27686Orientation.signs box27686_14_gram55_right 0 0 3 7 (-8825760515265) false = box27686_14_gram71_left := by decide +kernel

private def box27686_14_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram55_right 0 0 3 7 (-8825760515265) true).map Grid.toRows)
private def box27686_14_gram71_right : Option (Grid 12) := box27686_14_gram71_rightRows.map Grid.ofRows
private theorem box27686_14_gram71_right_eq : splitChild? row27686Orientation.signs box27686_14_gram55_right 0 0 3 7 (-8825760515265) true = box27686_14_gram71_right := by decide +kernel

private theorem box27686_14_gram72_run : box27686_14_gram71_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram71_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram71_left

private def box27686_14_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram71_left 0 0 1 7 (-137029133327611) false).map Grid.toRows)
private def box27686_14_gram72_left : Option (Grid 12) := box27686_14_gram72_leftRows.map Grid.ofRows
private theorem box27686_14_gram72_left_eq : splitChild? row27686Orientation.signs box27686_14_gram71_left 0 0 1 7 (-137029133327611) false = box27686_14_gram72_left := by decide +kernel

private def box27686_14_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram71_left 0 0 1 7 (-137029133327611) true).map Grid.toRows)
private def box27686_14_gram72_right : Option (Grid 12) := box27686_14_gram72_rightRows.map Grid.ofRows
private theorem box27686_14_gram72_right_eq : splitChild? row27686Orientation.signs box27686_14_gram71_left 0 0 1 7 (-137029133327611) true = box27686_14_gram72_right := by decide +kernel

private def box27686_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram72_left.bind (run row27686Orientation.signs 17 0x8793809198319173907397409140907397404031a9744371435154a1a47197417031))).map Grid.toRows)
private def box27686_14_gram73_run0 : Option (Grid 12) := box27686_14_gram73_run0Rows.map Grid.ofRows
private theorem box27686_14_gram73_run0_eq : (box27686_14_gram72_left.bind (run row27686Orientation.signs 17 0x8793809198319173907397409140907397404031a9744371435154a1a47197417031)) = box27686_14_gram73_run0 := by decide +kernel

private theorem box27686_14_gram73_run : box27686_14_gram72_left.bind (run row27686Orientation.signs 17 0x8793809198319173907397409140907397404031a9744371435154a1a47197417031) = box27686_14_gram73_run0 :=
  box27686_14_gram73_run0_eq

private def box27686_14_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram73_run0 0 0 1 10 (90676120585678) false).map Grid.toRows)
private def box27686_14_gram73_left : Option (Grid 12) := box27686_14_gram73_leftRows.map Grid.ofRows
private theorem box27686_14_gram73_left_eq : splitChild? row27686Orientation.signs box27686_14_gram73_run0 0 0 1 10 (90676120585678) false = box27686_14_gram73_left := by decide +kernel

private def box27686_14_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram73_run0 0 0 1 10 (90676120585678) true).map Grid.toRows)
private def box27686_14_gram73_right : Option (Grid 12) := box27686_14_gram73_rightRows.map Grid.ofRows
private theorem box27686_14_gram73_right_eq : splitChild? row27686Orientation.signs box27686_14_gram73_run0 0 0 1 10 (90676120585678) true = box27686_14_gram73_right := by decide +kernel

private def box27686_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram73_left.bind (run row27686Orientation.signs 14 0xa094a9839073a341a0417031987073a887a380a3a083a471a341a041))).map Grid.toRows)
private def box27686_14_gram74_run0 : Option (Grid 12) := box27686_14_gram74_run0Rows.map Grid.ofRows
private theorem box27686_14_gram74_run0_eq : (box27686_14_gram73_left.bind (run row27686Orientation.signs 14 0xa094a9839073a341a0417031987073a887a380a3a083a471a341a041)) = box27686_14_gram74_run0 := by decide +kernel

private theorem box27686_14_gram74_run : box27686_14_gram73_left.bind (run row27686Orientation.signs 14 0xa094a9839073a341a0417031987073a887a380a3a083a471a341a041) = box27686_14_gram74_run0 :=
  box27686_14_gram74_run0_eq

def box27686_14_gram74 : Tree 12 := .close 14 0xa094a9839073a341a0417031987073a887a380a3a083a471a341a041
private theorem box27686_14_gram74_checked : box27686_14_gram74.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram73_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram74_run (by decide +kernel)

private def box27686_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram73_right.bind (run row27686Orientation.signs 12 0xa094a983a341a490987087a380a3a983a083a341a041a471))).map Grid.toRows)
private def box27686_14_gram75_run0 : Option (Grid 12) := box27686_14_gram75_run0Rows.map Grid.ofRows
private theorem box27686_14_gram75_run0_eq : (box27686_14_gram73_right.bind (run row27686Orientation.signs 12 0xa094a983a341a490987087a380a3a983a083a341a041a471)) = box27686_14_gram75_run0 := by decide +kernel

private theorem box27686_14_gram75_run : box27686_14_gram73_right.bind (run row27686Orientation.signs 12 0xa094a983a341a490987087a380a3a983a083a341a041a471) = box27686_14_gram75_run0 :=
  box27686_14_gram75_run0_eq

def box27686_14_gram75 : Tree 12 := .close 12 0xa094a983a341a490987087a380a3a983a083a341a041a471
private theorem box27686_14_gram75_checked : box27686_14_gram75.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram73_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram75_run (by decide +kernel)

def box27686_14_gram73 : Tree 12 := .split 17 0x8793809198319173907397409140907397404031a9744371435154a1a47197417031 1 10 (90676120585678) box27686_14_gram74 box27686_14_gram75
private theorem box27686_14_gram73_checked : box27686_14_gram73.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram72_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram73_run box27686_14_gram73_left_eq box27686_14_gram73_right_eq box27686_14_gram74_checked box27686_14_gram75_checked

private def box27686_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram72_right.bind (run row27686Orientation.signs 15 0x87938091983191739740914040314371a941437575a154a1a47197417031))).map Grid.toRows)
private def box27686_14_gram76_run0 : Option (Grid 12) := box27686_14_gram76_run0Rows.map Grid.ofRows
private theorem box27686_14_gram76_run0_eq : (box27686_14_gram72_right.bind (run row27686Orientation.signs 15 0x87938091983191739740914040314371a941437575a154a1a47197417031)) = box27686_14_gram76_run0 := by decide +kernel

private theorem box27686_14_gram76_run : box27686_14_gram72_right.bind (run row27686Orientation.signs 15 0x87938091983191739740914040314371a941437575a154a1a47197417031) = box27686_14_gram76_run0 :=
  box27686_14_gram76_run0_eq

private def box27686_14_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram76_run0 0 0 1 10 (90676120585678) false).map Grid.toRows)
private def box27686_14_gram76_left : Option (Grid 12) := box27686_14_gram76_leftRows.map Grid.ofRows
private theorem box27686_14_gram76_left_eq : splitChild? row27686Orientation.signs box27686_14_gram76_run0 0 0 1 10 (90676120585678) false = box27686_14_gram76_left := by decide +kernel

private def box27686_14_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram76_run0 0 0 1 10 (90676120585678) true).map Grid.toRows)
private def box27686_14_gram76_right : Option (Grid 12) := box27686_14_gram76_rightRows.map Grid.ofRows
private theorem box27686_14_gram76_right_eq : splitChild? row27686Orientation.signs box27686_14_gram76_run0 0 0 1 10 (90676120585678) true = box27686_14_gram76_right := by decide +kernel

private def box27686_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram76_left.bind (run row27686Orientation.signs 14 0x981081a79187908770949174879397838173807387a1987187a3a341))).map Grid.toRows)
private def box27686_14_gram77_run0 : Option (Grid 12) := box27686_14_gram77_run0Rows.map Grid.ofRows
private theorem box27686_14_gram77_run0_eq : (box27686_14_gram76_left.bind (run row27686Orientation.signs 14 0x981081a79187908770949174879397838173807387a1987187a3a341)) = box27686_14_gram77_run0 := by decide +kernel

private theorem box27686_14_gram77_run : box27686_14_gram76_left.bind (run row27686Orientation.signs 14 0x981081a79187908770949174879397838173807387a1987187a3a341) = box27686_14_gram77_run0 :=
  box27686_14_gram77_run0_eq

def box27686_14_gram77 : Tree 12 := .close 14 0x981081a79187908770949174879397838173807387a1987187a3a341
private theorem box27686_14_gram77_checked : box27686_14_gram77.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram76_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram77_run (by decide +kernel)

private def box27686_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram76_right.bind (run row27686Orientation.signs 23 0x81748493987387a1984084a787a380a3879384939871a341a49087a3a983a341a490a940a983a083a341a041a471))).map Grid.toRows)
private def box27686_14_gram78_run0 : Option (Grid 12) := box27686_14_gram78_run0Rows.map Grid.ofRows
private theorem box27686_14_gram78_run0_eq : (box27686_14_gram76_right.bind (run row27686Orientation.signs 23 0x81748493987387a1984084a787a380a3879384939871a341a49087a3a983a341a490a940a983a083a341a041a471)) = box27686_14_gram78_run0 := by decide +kernel

private theorem box27686_14_gram78_run : box27686_14_gram76_right.bind (run row27686Orientation.signs 23 0x81748493987387a1984084a787a380a3879384939871a341a49087a3a983a341a490a940a983a083a341a041a471) = box27686_14_gram78_run0 :=
  box27686_14_gram78_run0_eq

def box27686_14_gram78 : Tree 12 := .close 23 0x81748493987387a1984084a787a380a3879384939871a341a49087a3a983a341a490a940a983a083a341a041a471
private theorem box27686_14_gram78_checked : box27686_14_gram78.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram76_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram78_run (by decide +kernel)

def box27686_14_gram76 : Tree 12 := .split 15 0x87938091983191739740914040314371a941437575a154a1a47197417031 1 10 (90676120585678) box27686_14_gram77 box27686_14_gram78
private theorem box27686_14_gram76_checked : box27686_14_gram76.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram72_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram76_run box27686_14_gram76_left_eq box27686_14_gram76_right_eq box27686_14_gram77_checked box27686_14_gram78_checked

def box27686_14_gram72 : Tree 12 := .split 0 0x0 1 7 (-137029133327611) box27686_14_gram73 box27686_14_gram76
private theorem box27686_14_gram72_checked : box27686_14_gram72.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram71_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram72_run box27686_14_gram72_left_eq box27686_14_gram72_right_eq box27686_14_gram73_checked box27686_14_gram76_checked

private theorem box27686_14_gram79_run : box27686_14_gram71_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram71_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram71_right

private def box27686_14_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram71_right 0 0 1 7 (-137029133327611) false).map Grid.toRows)
private def box27686_14_gram79_left : Option (Grid 12) := box27686_14_gram79_leftRows.map Grid.ofRows
private theorem box27686_14_gram79_left_eq : splitChild? row27686Orientation.signs box27686_14_gram71_right 0 0 1 7 (-137029133327611) false = box27686_14_gram79_left := by decide +kernel

private def box27686_14_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram71_right 0 0 1 7 (-137029133327611) true).map Grid.toRows)
private def box27686_14_gram79_right : Option (Grid 12) := box27686_14_gram79_rightRows.map Grid.ofRows
private theorem box27686_14_gram79_right_eq : splitChild? row27686Orientation.signs box27686_14_gram71_right 0 0 1 7 (-137029133327611) true = box27686_14_gram79_right := by decide +kernel

private def box27686_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram79_left.bind (run row27686Orientation.signs 8 0x91734371a94143709740a47197417031))).map Grid.toRows)
private def box27686_14_gram80_run0 : Option (Grid 12) := box27686_14_gram80_run0Rows.map Grid.ofRows
private theorem box27686_14_gram80_run0_eq : (box27686_14_gram79_left.bind (run row27686Orientation.signs 8 0x91734371a94143709740a47197417031)) = box27686_14_gram80_run0 := by decide +kernel

private theorem box27686_14_gram80_run : box27686_14_gram79_left.bind (run row27686Orientation.signs 8 0x91734371a94143709740a47197417031) = box27686_14_gram80_run0 :=
  box27686_14_gram80_run0_eq

private def box27686_14_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram80_run0 0 0 1 10 (90676120585678) false).map Grid.toRows)
private def box27686_14_gram80_left : Option (Grid 12) := box27686_14_gram80_leftRows.map Grid.ofRows
private theorem box27686_14_gram80_left_eq : splitChild? row27686Orientation.signs box27686_14_gram80_run0 0 0 1 10 (90676120585678) false = box27686_14_gram80_left := by decide +kernel

private def box27686_14_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram80_run0 0 0 1 10 (90676120585678) true).map Grid.toRows)
private def box27686_14_gram80_right : Option (Grid 12) := box27686_14_gram80_rightRows.map Grid.ofRows
private theorem box27686_14_gram80_right_eq : splitChild? row27686Orientation.signs box27686_14_gram80_run0 0 0 1 10 (90676120585678) true = box27686_14_gram80_right := by decide +kernel

private def box27686_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram80_left.bind (run row27686Orientation.signs 10 0xa19791a4a9839871a341a94087a3a073a471a341))).map Grid.toRows)
private def box27686_14_gram81_run0 : Option (Grid 12) := box27686_14_gram81_run0Rows.map Grid.ofRows
private theorem box27686_14_gram81_run0_eq : (box27686_14_gram80_left.bind (run row27686Orientation.signs 10 0xa19791a4a9839871a341a94087a3a073a471a341)) = box27686_14_gram81_run0 := by decide +kernel

private theorem box27686_14_gram81_run : box27686_14_gram80_left.bind (run row27686Orientation.signs 10 0xa19791a4a9839871a341a94087a3a073a471a341) = box27686_14_gram81_run0 :=
  box27686_14_gram81_run0_eq

def box27686_14_gram81 : Tree 12 := .close 10 0xa19791a4a9839871a341a94087a3a073a471a341
private theorem box27686_14_gram81_checked : box27686_14_gram81.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram80_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram81_run (by decide +kernel)

private def box27686_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram80_right.bind (run row27686Orientation.signs 3 0x87a3a471a341))).map Grid.toRows)
private def box27686_14_gram82_run0 : Option (Grid 12) := box27686_14_gram82_run0Rows.map Grid.ofRows
private theorem box27686_14_gram82_run0_eq : (box27686_14_gram80_right.bind (run row27686Orientation.signs 3 0x87a3a471a341)) = box27686_14_gram82_run0 := by decide +kernel

private theorem box27686_14_gram82_run : box27686_14_gram80_right.bind (run row27686Orientation.signs 3 0x87a3a471a341) = box27686_14_gram82_run0 :=
  box27686_14_gram82_run0_eq

private def box27686_14_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram82_run0 0 0 3 7 (3140040204500) false).map Grid.toRows)
private def box27686_14_gram82_left : Option (Grid 12) := box27686_14_gram82_leftRows.map Grid.ofRows
private theorem box27686_14_gram82_left_eq : splitChild? row27686Orientation.signs box27686_14_gram82_run0 0 0 3 7 (3140040204500) false = box27686_14_gram82_left := by decide +kernel

private def box27686_14_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram82_run0 0 0 3 7 (3140040204500) true).map Grid.toRows)
private def box27686_14_gram82_right : Option (Grid 12) := box27686_14_gram82_rightRows.map Grid.ofRows
private theorem box27686_14_gram82_right_eq : splitChild? row27686Orientation.signs box27686_14_gram82_run0 0 0 3 7 (3140040204500) true = box27686_14_gram82_right := by decide +kernel

private def box27686_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram82_left.bind (run row27686Orientation.signs 10 0x73a88793a3419870974087a39073807343717031))).map Grid.toRows)
private def box27686_14_gram83_run0 : Option (Grid 12) := box27686_14_gram83_run0Rows.map Grid.ofRows
private theorem box27686_14_gram83_run0_eq : (box27686_14_gram82_left.bind (run row27686Orientation.signs 10 0x73a88793a3419870974087a39073807343717031)) = box27686_14_gram83_run0 := by decide +kernel

private theorem box27686_14_gram83_run : box27686_14_gram82_left.bind (run row27686Orientation.signs 10 0x73a88793a3419870974087a39073807343717031) = box27686_14_gram83_run0 :=
  box27686_14_gram83_run0_eq

def box27686_14_gram83 : Tree 12 := .close 10 0x73a88793a3419870974087a39073807343717031
private theorem box27686_14_gram83_checked : box27686_14_gram83.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram82_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram83_run (by decide +kernel)

private def box27686_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram82_right.bind (run row27686Orientation.signs 11 0xa094a983a073a3414031987097409073807343717031))).map Grid.toRows)
private def box27686_14_gram84_run0 : Option (Grid 12) := box27686_14_gram84_run0Rows.map Grid.ofRows
private theorem box27686_14_gram84_run0_eq : (box27686_14_gram82_right.bind (run row27686Orientation.signs 11 0xa094a983a073a3414031987097409073807343717031)) = box27686_14_gram84_run0 := by decide +kernel

private theorem box27686_14_gram84_run : box27686_14_gram82_right.bind (run row27686Orientation.signs 11 0xa094a983a073a3414031987097409073807343717031) = box27686_14_gram84_run0 :=
  box27686_14_gram84_run0_eq

def box27686_14_gram84 : Tree 12 := .close 11 0xa094a983a073a3414031987097409073807343717031
private theorem box27686_14_gram84_checked : box27686_14_gram84.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram82_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram84_run (by decide +kernel)

def box27686_14_gram82 : Tree 12 := .split 3 0x87a3a471a341 3 7 (3140040204500) box27686_14_gram83 box27686_14_gram84
private theorem box27686_14_gram82_checked : box27686_14_gram82.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram80_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram82_run box27686_14_gram82_left_eq box27686_14_gram82_right_eq box27686_14_gram83_checked box27686_14_gram84_checked

def box27686_14_gram80 : Tree 12 := .split 8 0x91734371a94143709740a47197417031 1 10 (90676120585678) box27686_14_gram81 box27686_14_gram82
private theorem box27686_14_gram80_checked : box27686_14_gram80.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram79_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram80_run box27686_14_gram80_left_eq box27686_14_gram80_right_eq box27686_14_gram81_checked box27686_14_gram82_checked

private def box27686_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram79_right.bind (run row27686Orientation.signs 10 0x974097414031914343714351a94154a1a4717031))).map Grid.toRows)
private def box27686_14_gram85_run0 : Option (Grid 12) := box27686_14_gram85_run0Rows.map Grid.ofRows
private theorem box27686_14_gram85_run0_eq : (box27686_14_gram79_right.bind (run row27686Orientation.signs 10 0x974097414031914343714351a94154a1a4717031)) = box27686_14_gram85_run0 := by decide +kernel

private theorem box27686_14_gram85_run : box27686_14_gram79_right.bind (run row27686Orientation.signs 10 0x974097414031914343714351a94154a1a4717031) = box27686_14_gram85_run0 :=
  box27686_14_gram85_run0_eq

private def box27686_14_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram85_run0 0 0 1 10 (90676120585678) false).map Grid.toRows)
private def box27686_14_gram85_left : Option (Grid 12) := box27686_14_gram85_leftRows.map Grid.ofRows
private theorem box27686_14_gram85_left_eq : splitChild? row27686Orientation.signs box27686_14_gram85_run0 0 0 1 10 (90676120585678) false = box27686_14_gram85_left := by decide +kernel

private def box27686_14_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram85_run0 0 0 1 10 (90676120585678) true).map Grid.toRows)
private def box27686_14_gram85_right : Option (Grid 12) := box27686_14_gram85_rightRows.map Grid.ofRows
private theorem box27686_14_gram85_right_eq : splitChild? row27686Orientation.signs box27686_14_gram85_run0 0 0 1 10 (90676120585678) true = box27686_14_gram85_right := by decide +kernel

private def box27686_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram85_left.bind (run row27686Orientation.signs 9 0x87418490987084a78493807387a187a3a341))).map Grid.toRows)
private def box27686_14_gram86_run0 : Option (Grid 12) := box27686_14_gram86_run0Rows.map Grid.ofRows
private theorem box27686_14_gram86_run0_eq : (box27686_14_gram85_left.bind (run row27686Orientation.signs 9 0x87418490987084a78493807387a187a3a341)) = box27686_14_gram86_run0 := by decide +kernel

private theorem box27686_14_gram86_run : box27686_14_gram85_left.bind (run row27686Orientation.signs 9 0x87418490987084a78493807387a187a3a341) = box27686_14_gram86_run0 :=
  box27686_14_gram86_run0_eq

def box27686_14_gram86 : Tree 12 := .close 9 0x87418490987084a78493807387a187a3a341
private theorem box27686_14_gram86_checked : box27686_14_gram86.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram85_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram86_run (by decide +kernel)

private def box27686_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram85_right.bind (run row27686Orientation.signs 3 0xa34175a1a471))).map Grid.toRows)
private def box27686_14_gram87_run0 : Option (Grid 12) := box27686_14_gram87_run0Rows.map Grid.ofRows
private theorem box27686_14_gram87_run0_eq : (box27686_14_gram85_right.bind (run row27686Orientation.signs 3 0xa34175a1a471)) = box27686_14_gram87_run0 := by decide +kernel

private theorem box27686_14_gram87_run : box27686_14_gram85_right.bind (run row27686Orientation.signs 3 0xa34175a1a471) = box27686_14_gram87_run0 :=
  box27686_14_gram87_run0_eq

private def box27686_14_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram87_run0 0 0 3 7 (3140040204500) false).map Grid.toRows)
private def box27686_14_gram87_left : Option (Grid 12) := box27686_14_gram87_leftRows.map Grid.ofRows
private theorem box27686_14_gram87_left_eq : splitChild? row27686Orientation.signs box27686_14_gram87_run0 0 0 3 7 (3140040204500) false = box27686_14_gram87_left := by decide +kernel

private def box27686_14_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram87_run0 0 0 3 7 (3140040204500) true).map Grid.toRows)
private def box27686_14_gram87_right : Option (Grid 12) := box27686_14_gram87_rightRows.map Grid.ofRows
private theorem box27686_14_gram87_right_eq : splitChild? row27686Orientation.signs box27686_14_gram87_run0 0 0 3 7 (3140040204500) true = box27686_14_gram87_right := by decide +kernel

private def box27686_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram87_left.bind (run row27686Orientation.signs 29 0x109491749783987387a1984084a787a387938073a341a490a9408493a98390739871a051a341a0414031974087a3917390735073a37143717031))).map Grid.toRows)
private def box27686_14_gram88_run0 : Option (Grid 12) := box27686_14_gram88_run0Rows.map Grid.ofRows
private theorem box27686_14_gram88_run0_eq : (box27686_14_gram87_left.bind (run row27686Orientation.signs 29 0x109491749783987387a1984084a787a387938073a341a490a9408493a98390739871a051a341a0414031974087a3917390735073a37143717031)) = box27686_14_gram88_run0 := by decide +kernel

private theorem box27686_14_gram88_run : box27686_14_gram87_left.bind (run row27686Orientation.signs 29 0x109491749783987387a1984084a787a387938073a341a490a9408493a98390739871a051a341a0414031974087a3917390735073a37143717031) = box27686_14_gram88_run0 :=
  box27686_14_gram88_run0_eq

def box27686_14_gram88 : Tree 12 := .close 29 0x109491749783987387a1984084a787a387938073a341a490a9408493a98390739871a051a341a0414031974087a3917390735073a37143717031
private theorem box27686_14_gram88_checked : box27686_14_gram88.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram87_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram88_run (by decide +kernel)

private def box27686_14_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram87_right.bind (run row27686Orientation.signs 28 0x73a88793a341a490a9409840974084a787938493a983a0738073984084a787938493907380739871a051974087a3917390735073a3717031))).map Grid.toRows)
private def box27686_14_gram89_run0 : Option (Grid 12) := box27686_14_gram89_run0Rows.map Grid.ofRows
private theorem box27686_14_gram89_run0_eq : (box27686_14_gram87_right.bind (run row27686Orientation.signs 28 0x73a88793a341a490a9409840974084a787938493a983a0738073984084a787938493907380739871a051974087a3917390735073a3717031)) = box27686_14_gram89_run0 := by decide +kernel

private theorem box27686_14_gram89_run : box27686_14_gram87_right.bind (run row27686Orientation.signs 28 0x73a88793a341a490a9409840974084a787938493a983a0738073984084a787938493907380739871a051974087a3917390735073a3717031) = box27686_14_gram89_run0 :=
  box27686_14_gram89_run0_eq

def box27686_14_gram89 : Tree 12 := .close 28 0x73a88793a341a490a9409840974084a787938493a983a0738073984084a787938493907380739871a051974087a3917390735073a3717031
private theorem box27686_14_gram89_checked : box27686_14_gram89.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram87_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram89_run (by decide +kernel)

def box27686_14_gram87 : Tree 12 := .split 3 0xa34175a1a471 3 7 (3140040204500) box27686_14_gram88 box27686_14_gram89
private theorem box27686_14_gram87_checked : box27686_14_gram87.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram85_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram87_run box27686_14_gram87_left_eq box27686_14_gram87_right_eq box27686_14_gram88_checked box27686_14_gram89_checked

def box27686_14_gram85 : Tree 12 := .split 10 0x974097414031914343714351a94154a1a4717031 1 10 (90676120585678) box27686_14_gram86 box27686_14_gram87
private theorem box27686_14_gram85_checked : box27686_14_gram85.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram79_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram85_run box27686_14_gram85_left_eq box27686_14_gram85_right_eq box27686_14_gram86_checked box27686_14_gram87_checked

def box27686_14_gram79 : Tree 12 := .split 0 0x0 1 7 (-137029133327611) box27686_14_gram80 box27686_14_gram85
private theorem box27686_14_gram79_checked : box27686_14_gram79.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram71_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram79_run box27686_14_gram79_left_eq box27686_14_gram79_right_eq box27686_14_gram80_checked box27686_14_gram85_checked

def box27686_14_gram71 : Tree 12 := .split 0 0x0 3 7 (-8825760515265) box27686_14_gram72 box27686_14_gram79
private theorem box27686_14_gram71_checked : box27686_14_gram71.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram55_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram71_run box27686_14_gram71_left_eq box27686_14_gram71_right_eq box27686_14_gram72_checked box27686_14_gram79_checked

def box27686_14_gram55 : Tree 12 := .split 0 0x0 1 10 (67499614214712) box27686_14_gram56 box27686_14_gram71
private theorem box27686_14_gram55_checked : box27686_14_gram55.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram47_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram55_run box27686_14_gram55_left_eq box27686_14_gram55_right_eq box27686_14_gram56_checked box27686_14_gram71_checked

def box27686_14_gram47 : Tree 12 := .split 0 0x0 1 7 (-160205639698577) box27686_14_gram48 box27686_14_gram55
theorem box27686_14_gram47_checked : box27686_14_gram47.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram25_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram47_run box27686_14_gram47_left_eq box27686_14_gram47_right_eq box27686_14_gram48_checked box27686_14_gram55_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
