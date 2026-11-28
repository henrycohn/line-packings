module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_18_gram567_run : box27686_18_gram566_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram566_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram566_left

private def box27686_18_gram567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram566_left 0 0 3 7 (64391220588719) false).map Grid.toRows)
private def box27686_18_gram567_left : Option (Grid 12) := box27686_18_gram567_leftRows.map Grid.ofRows
private theorem box27686_18_gram567_left_eq : splitChild? row27686Orientation.signs box27686_18_gram566_left 0 0 3 7 (64391220588719) false = box27686_18_gram567_left := by decide +kernel

private def box27686_18_gram567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram566_left 0 0 3 7 (64391220588719) true).map Grid.toRows)
private def box27686_18_gram567_right : Option (Grid 12) := box27686_18_gram567_rightRows.map Grid.ofRows
private theorem box27686_18_gram567_right_eq : splitChild? row27686Orientation.signs box27686_18_gram566_left 0 0 3 7 (64391220588719) true = box27686_18_gram567_right := by decide +kernel

private def box27686_18_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram567_left.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_18_gram568_run0 : Option (Grid 12) := box27686_18_gram568_run0Rows.map Grid.ofRows
private theorem box27686_18_gram568_run0_eq : (box27686_18_gram567_left.bind (run row27686Orientation.signs 1 0x9173)) = box27686_18_gram568_run0 := by decide +kernel

private theorem box27686_18_gram568_run : box27686_18_gram567_left.bind (run row27686Orientation.signs 1 0x9173) = box27686_18_gram568_run0 :=
  box27686_18_gram568_run0_eq

private def box27686_18_gram568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram568_run0 0 0 1 10 (69312436210029) false).map Grid.toRows)
private def box27686_18_gram568_left : Option (Grid 12) := box27686_18_gram568_leftRows.map Grid.ofRows
private theorem box27686_18_gram568_left_eq : splitChild? row27686Orientation.signs box27686_18_gram568_run0 0 0 1 10 (69312436210029) false = box27686_18_gram568_left := by decide +kernel

private def box27686_18_gram568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram568_run0 0 0 1 10 (69312436210029) true).map Grid.toRows)
private def box27686_18_gram568_right : Option (Grid 12) := box27686_18_gram568_rightRows.map Grid.ofRows
private theorem box27686_18_gram568_right_eq : splitChild? row27686Orientation.signs box27686_18_gram568_run0 0 0 1 10 (69312436210029) true = box27686_18_gram568_right := by decide +kernel

private theorem box27686_18_gram569_run : box27686_18_gram568_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram568_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram568_left

private def box27686_18_gram569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram568_left 0 0 1 7 (-152236157162481) false).map Grid.toRows)
private def box27686_18_gram569_left : Option (Grid 12) := box27686_18_gram569_leftRows.map Grid.ofRows
private theorem box27686_18_gram569_left_eq : splitChild? row27686Orientation.signs box27686_18_gram568_left 0 0 1 7 (-152236157162481) false = box27686_18_gram569_left := by decide +kernel

private def box27686_18_gram569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram568_left 0 0 1 7 (-152236157162481) true).map Grid.toRows)
private def box27686_18_gram569_right : Option (Grid 12) := box27686_18_gram569_rightRows.map Grid.ofRows
private theorem box27686_18_gram569_right_eq : splitChild? row27686Orientation.signs box27686_18_gram568_left 0 0 1 7 (-152236157162481) true = box27686_18_gram569_right := by decide +kernel

private def box27686_18_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram569_left.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_18_gram570_run0 : Option (Grid 12) := box27686_18_gram570_run0Rows.map Grid.ofRows
private theorem box27686_18_gram570_run0_eq : (box27686_18_gram569_left.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_18_gram570_run0 := by decide +kernel

private theorem box27686_18_gram570_run : box27686_18_gram569_left.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_18_gram570_run0 :=
  box27686_18_gram570_run0_eq

def box27686_18_gram570 : Tree 12 := .close 3 0x321021733271
private theorem box27686_18_gram570_checked : box27686_18_gram570.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram569_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram570_run (by decide +kernel)

private def box27686_18_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram569_right.bind (run row27686Orientation.signs 1 0x9741))).map Grid.toRows)
private def box27686_18_gram571_run0 : Option (Grid 12) := box27686_18_gram571_run0Rows.map Grid.ofRows
private theorem box27686_18_gram571_run0_eq : (box27686_18_gram569_right.bind (run row27686Orientation.signs 1 0x9741)) = box27686_18_gram571_run0 := by decide +kernel

private theorem box27686_18_gram571_run : box27686_18_gram569_right.bind (run row27686Orientation.signs 1 0x9741) = box27686_18_gram571_run0 :=
  box27686_18_gram571_run0_eq

private def box27686_18_gram571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram571_run0 0 0 3 7 (40573503311110) false).map Grid.toRows)
private def box27686_18_gram571_left : Option (Grid 12) := box27686_18_gram571_leftRows.map Grid.ofRows
private theorem box27686_18_gram571_left_eq : splitChild? row27686Orientation.signs box27686_18_gram571_run0 0 0 3 7 (40573503311110) false = box27686_18_gram571_left := by decide +kernel

private def box27686_18_gram571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram571_run0 0 0 3 7 (40573503311110) true).map Grid.toRows)
private def box27686_18_gram571_right : Option (Grid 12) := box27686_18_gram571_rightRows.map Grid.ofRows
private theorem box27686_18_gram571_right_eq : splitChild? row27686Orientation.signs box27686_18_gram571_run0 0 0 3 7 (40573503311110) true = box27686_18_gram571_right := by decide +kernel

private def box27686_18_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram571_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_18_gram572_run0 : Option (Grid 12) := box27686_18_gram572_run0Rows.map Grid.ofRows
private theorem box27686_18_gram572_run0_eq : (box27686_18_gram571_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_18_gram572_run0 := by decide +kernel

private theorem box27686_18_gram572_run : box27686_18_gram571_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_18_gram572_run0 :=
  box27686_18_gram572_run0_eq

private def box27686_18_gram572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram572_run0 0 0 1 10 (46314921535971) false).map Grid.toRows)
private def box27686_18_gram572_left : Option (Grid 12) := box27686_18_gram572_leftRows.map Grid.ofRows
private theorem box27686_18_gram572_left_eq : splitChild? row27686Orientation.signs box27686_18_gram572_run0 0 0 1 10 (46314921535971) false = box27686_18_gram572_left := by decide +kernel

private def box27686_18_gram572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram572_run0 0 0 1 10 (46314921535971) true).map Grid.toRows)
private def box27686_18_gram572_right : Option (Grid 12) := box27686_18_gram572_rightRows.map Grid.ofRows
private theorem box27686_18_gram572_right_eq : splitChild? row27686Orientation.signs box27686_18_gram572_run0 0 0 1 10 (46314921535971) true = box27686_18_gram572_right := by decide +kernel

private def box27686_18_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram572_left.bind (run row27686Orientation.signs 10 0x637076536320607232102173765375a154a16320))).map Grid.toRows)
private def box27686_18_gram573_run0 : Option (Grid 12) := box27686_18_gram573_run0Rows.map Grid.ofRows
private theorem box27686_18_gram573_run0_eq : (box27686_18_gram572_left.bind (run row27686Orientation.signs 10 0x637076536320607232102173765375a154a16320)) = box27686_18_gram573_run0 := by decide +kernel

private theorem box27686_18_gram573_run : box27686_18_gram572_left.bind (run row27686Orientation.signs 10 0x637076536320607232102173765375a154a16320) = box27686_18_gram573_run0 :=
  box27686_18_gram573_run0_eq

private def box27686_18_gram573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram573_run0 0 0 1 7 (-133771811360313) false).map Grid.toRows)
private def box27686_18_gram573_left : Option (Grid 12) := box27686_18_gram573_leftRows.map Grid.ofRows
private theorem box27686_18_gram573_left_eq : splitChild? row27686Orientation.signs box27686_18_gram573_run0 0 0 1 7 (-133771811360313) false = box27686_18_gram573_left := by decide +kernel

private def box27686_18_gram573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram573_run0 0 0 1 7 (-133771811360313) true).map Grid.toRows)
private def box27686_18_gram573_right : Option (Grid 12) := box27686_18_gram573_rightRows.map Grid.ofRows
private theorem box27686_18_gram573_right_eq : splitChild? row27686Orientation.signs box27686_18_gram573_run0 0 0 1 7 (-133771811360313) true = box27686_18_gram573_right := by decide +kernel

private def box27686_18_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram573_left.bind (run row27686Orientation.signs 32 0xa98398739852873285a182a1a271a251a9419541a341923197402130321021a743768276527664a5765386a1a65164516370927661a5a675637591749573827391736173765375a1a4715471437132717031))).map Grid.toRows)
private def box27686_18_gram574_run0 : Option (Grid 12) := box27686_18_gram574_run0Rows.map Grid.ofRows
private theorem box27686_18_gram574_run0_eq : (box27686_18_gram573_left.bind (run row27686Orientation.signs 32 0xa98398739852873285a182a1a271a251a9419541a341923197402130321021a743768276527664a5765386a1a65164516370927661a5a675637591749573827391736173765375a1a4715471437132717031)) = box27686_18_gram574_run0 := by decide +kernel

private def box27686_18_gram574_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram574_run0.bind (run row27686Orientation.signs 9 0xa98398739852873285a182a1a271a251a941))).map Grid.toRows)
private def box27686_18_gram574_run32 : Option (Grid 12) := box27686_18_gram574_run32Rows.map Grid.ofRows
private theorem box27686_18_gram574_run32_eq : (box27686_18_gram574_run0.bind (run row27686Orientation.signs 9 0xa98398739852873285a182a1a271a251a941)) = box27686_18_gram574_run32 := by decide +kernel

private theorem box27686_18_gram574_run : box27686_18_gram573_left.bind (run row27686Orientation.signs 41 0xa98398739852873285a182a1a271a251a9419541a341923197402130321021a743768276527664a5765386a1a65164516370927661a5a675637591749573827391736173765375a1a4715471437132717031) = box27686_18_gram574_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xa98398739852873285a182a1a271a251a9419541a341923197402130321021a743768276527664a5765386a1a65164516370927661a5a675637591749573827391736173765375a1a4715471437132717031 box27686_18_gram574_run0_eq (box27686_18_gram574_run32_eq)

def box27686_18_gram574 : Tree 12 := .close 41 0xa98398739852873285a182a1a271a251a9419541a341923197402130321021a743768276527664a5765386a1a65164516370927661a5a675637591749573827391736173765375a1a4715471437132717031
private theorem box27686_18_gram574_checked : box27686_18_gram574.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram573_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram574_run (by decide +kernel)

private def box27686_18_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram573_right.bind (run row27686Orientation.signs 11 0x987387a19871974087a3a341403143714370a4717031))).map Grid.toRows)
private def box27686_18_gram575_run0 : Option (Grid 12) := box27686_18_gram575_run0Rows.map Grid.ofRows
private theorem box27686_18_gram575_run0_eq : (box27686_18_gram573_right.bind (run row27686Orientation.signs 11 0x987387a19871974087a3a341403143714370a4717031)) = box27686_18_gram575_run0 := by decide +kernel

private theorem box27686_18_gram575_run : box27686_18_gram573_right.bind (run row27686Orientation.signs 11 0x987387a19871974087a3a341403143714370a4717031) = box27686_18_gram575_run0 :=
  box27686_18_gram575_run0_eq

def box27686_18_gram575 : Tree 12 := .close 11 0x987387a19871974087a3a341403143714370a4717031
private theorem box27686_18_gram575_checked : box27686_18_gram575.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram573_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram575_run (by decide +kernel)

def box27686_18_gram573 : Tree 12 := .split 10 0x637076536320607232102173765375a154a16320 1 7 (-133771811360313) box27686_18_gram574 box27686_18_gram575
private theorem box27686_18_gram573_checked : box27686_18_gram573.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram572_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram573_run box27686_18_gram573_left_eq box27686_18_gram573_right_eq box27686_18_gram574_checked box27686_18_gram575_checked

private theorem box27686_18_gram576_run : box27686_18_gram572_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram572_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram572_right

private def box27686_18_gram576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram572_right 0 0 1 7 (-133771811360313) false).map Grid.toRows)
private def box27686_18_gram576_left : Option (Grid 12) := box27686_18_gram576_leftRows.map Grid.ofRows
private theorem box27686_18_gram576_left_eq : splitChild? row27686Orientation.signs box27686_18_gram572_right 0 0 1 7 (-133771811360313) false = box27686_18_gram576_left := by decide +kernel

private def box27686_18_gram576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram572_right 0 0 1 7 (-133771811360313) true).map Grid.toRows)
private def box27686_18_gram576_right : Option (Grid 12) := box27686_18_gram576_rightRows.map Grid.ofRows
private theorem box27686_18_gram576_right_eq : splitChild? row27686Orientation.signs box27686_18_gram572_right 0 0 1 7 (-133771811360313) true = box27686_18_gram576_right := by decide +kernel

private def box27686_18_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram576_left.bind (run row27686Orientation.signs 23 0x91a791a4a194a9839871a3419870974087a380a3a07390734371a941a34140314370974091749173a47143717031))).map Grid.toRows)
private def box27686_18_gram577_run0 : Option (Grid 12) := box27686_18_gram577_run0Rows.map Grid.ofRows
private theorem box27686_18_gram577_run0_eq : (box27686_18_gram576_left.bind (run row27686Orientation.signs 23 0x91a791a4a194a9839871a3419870974087a380a3a07390734371a941a34140314370974091749173a47143717031)) = box27686_18_gram577_run0 := by decide +kernel

private theorem box27686_18_gram577_run : box27686_18_gram576_left.bind (run row27686Orientation.signs 23 0x91a791a4a194a9839871a3419870974087a380a3a07390734371a941a34140314370974091749173a47143717031) = box27686_18_gram577_run0 :=
  box27686_18_gram577_run0_eq

def box27686_18_gram577 : Tree 12 := .close 23 0x91a791a4a194a9839871a3419870974087a380a3a07390734371a941a34140314370974091749173a47143717031
private theorem box27686_18_gram577_checked : box27686_18_gram577.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram576_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram577_run (by decide +kernel)

private def box27686_18_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram576_right.bind (run row27686Orientation.signs 13 0x987387a19870974087a380a3a341a04140314371435154a1a471))).map Grid.toRows)
private def box27686_18_gram578_run0 : Option (Grid 12) := box27686_18_gram578_run0Rows.map Grid.ofRows
private theorem box27686_18_gram578_run0_eq : (box27686_18_gram576_right.bind (run row27686Orientation.signs 13 0x987387a19870974087a380a3a341a04140314371435154a1a471)) = box27686_18_gram578_run0 := by decide +kernel

private theorem box27686_18_gram578_run : box27686_18_gram576_right.bind (run row27686Orientation.signs 13 0x987387a19870974087a380a3a341a04140314371435154a1a471) = box27686_18_gram578_run0 :=
  box27686_18_gram578_run0_eq

def box27686_18_gram578 : Tree 12 := .close 13 0x987387a19870974087a380a3a341a04140314371435154a1a471
private theorem box27686_18_gram578_checked : box27686_18_gram578.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram576_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram578_run (by decide +kernel)

def box27686_18_gram576 : Tree 12 := .split 0 0x0 1 7 (-133771811360313) box27686_18_gram577 box27686_18_gram578
private theorem box27686_18_gram576_checked : box27686_18_gram576.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram572_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram576_run box27686_18_gram576_left_eq box27686_18_gram576_right_eq box27686_18_gram577_checked box27686_18_gram578_checked

def box27686_18_gram572 : Tree 12 := .split 1 0x7031 1 10 (46314921535971) box27686_18_gram573 box27686_18_gram576
private theorem box27686_18_gram572_checked : box27686_18_gram572.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram571_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram572_run box27686_18_gram572_left_eq box27686_18_gram572_right_eq box27686_18_gram573_checked box27686_18_gram576_checked

private def box27686_18_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram571_right.bind (run row27686Orientation.signs 14 0x82739231213032102130321097409230823021309173437132717031))).map Grid.toRows)
private def box27686_18_gram579_run0 : Option (Grid 12) := box27686_18_gram579_run0Rows.map Grid.ofRows
private theorem box27686_18_gram579_run0_eq : (box27686_18_gram571_right.bind (run row27686Orientation.signs 14 0x82739231213032102130321097409230823021309173437132717031)) = box27686_18_gram579_run0 := by decide +kernel

private theorem box27686_18_gram579_run : box27686_18_gram571_right.bind (run row27686Orientation.signs 14 0x82739231213032102130321097409230823021309173437132717031) = box27686_18_gram579_run0 :=
  box27686_18_gram579_run0_eq

private def box27686_18_gram579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram579_run0 0 0 1 10 (46314921535971) false).map Grid.toRows)
private def box27686_18_gram579_left : Option (Grid 12) := box27686_18_gram579_leftRows.map Grid.ofRows
private theorem box27686_18_gram579_left_eq : splitChild? row27686Orientation.signs box27686_18_gram579_run0 0 0 1 10 (46314921535971) false = box27686_18_gram579_left := by decide +kernel

private def box27686_18_gram579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram579_run0 0 0 1 10 (46314921535971) true).map Grid.toRows)
private def box27686_18_gram579_right : Option (Grid 12) := box27686_18_gram579_rightRows.map Grid.ofRows
private theorem box27686_18_gram579_right_eq : splitChild? row27686Orientation.signs box27686_18_gram579_run0 0 0 1 10 (46314921535971) true = box27686_18_gram579_right := by decide +kernel

private def box27686_18_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram579_left.bind (run row27686Orientation.signs 18 0x90749783987387a187418490987084a78493807343729832873282a142a1a471a271a251))).map Grid.toRows)
private def box27686_18_gram580_run0 : Option (Grid 12) := box27686_18_gram580_run0Rows.map Grid.ofRows
private theorem box27686_18_gram580_run0_eq : (box27686_18_gram579_left.bind (run row27686Orientation.signs 18 0x90749783987387a187418490987084a78493807343729832873282a142a1a471a271a251)) = box27686_18_gram580_run0 := by decide +kernel

private theorem box27686_18_gram580_run : box27686_18_gram579_left.bind (run row27686Orientation.signs 18 0x90749783987387a187418490987084a78493807343729832873282a142a1a471a271a251) = box27686_18_gram580_run0 :=
  box27686_18_gram580_run0_eq

def box27686_18_gram580 : Tree 12 := .close 18 0x90749783987387a187418490987084a78493807343729832873282a142a1a471a271a251
private theorem box27686_18_gram580_checked : box27686_18_gram580.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram579_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram580_run (by decide +kernel)

private def box27686_18_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram579_right.bind (run row27686Orientation.signs 4 0x42a1a381a471a251))).map Grid.toRows)
private def box27686_18_gram581_run0 : Option (Grid 12) := box27686_18_gram581_run0Rows.map Grid.ofRows
private theorem box27686_18_gram581_run0_eq : (box27686_18_gram579_right.bind (run row27686Orientation.signs 4 0x42a1a381a471a251)) = box27686_18_gram581_run0 := by decide +kernel

private theorem box27686_18_gram581_run : box27686_18_gram579_right.bind (run row27686Orientation.signs 4 0x42a1a381a471a251) = box27686_18_gram581_run0 :=
  box27686_18_gram581_run0_eq

private def box27686_18_gram581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram581_run0 0 0 1 7 (-133771811360313) false).map Grid.toRows)
private def box27686_18_gram581_left : Option (Grid 12) := box27686_18_gram581_leftRows.map Grid.ofRows
private theorem box27686_18_gram581_left_eq : splitChild? row27686Orientation.signs box27686_18_gram581_run0 0 0 1 7 (-133771811360313) false = box27686_18_gram581_left := by decide +kernel

private def box27686_18_gram581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram581_run0 0 0 1 7 (-133771811360313) true).map Grid.toRows)
private def box27686_18_gram581_right : Option (Grid 12) := box27686_18_gram581_rightRows.map Grid.ofRows
private theorem box27686_18_gram581_right_eq : splitChild? row27686Orientation.signs box27686_18_gram581_run0 0 0 1 7 (-133771811360313) true = box27686_18_gram581_right := by decide +kernel

private def box27686_18_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram581_left.bind (run row27686Orientation.signs 6 0x73a8a372a271327187317321))).map Grid.toRows)
private def box27686_18_gram582_run0 : Option (Grid 12) := box27686_18_gram582_run0Rows.map Grid.ofRows
private theorem box27686_18_gram582_run0_eq : (box27686_18_gram581_left.bind (run row27686Orientation.signs 6 0x73a8a372a271327187317321)) = box27686_18_gram582_run0 := by decide +kernel

private theorem box27686_18_gram582_run : box27686_18_gram581_left.bind (run row27686Orientation.signs 6 0x73a8a372a271327187317321) = box27686_18_gram582_run0 :=
  box27686_18_gram582_run0_eq

def box27686_18_gram582 : Tree 12 := .close 6 0x73a8a372a271327187317321
private theorem box27686_18_gram582_checked : box27686_18_gram582.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram581_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram582_run (by decide +kernel)

private def box27686_18_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram581_right.bind (run row27686Orientation.signs 6 0xa341435154a1a471a2714271))).map Grid.toRows)
private def box27686_18_gram583_run0 : Option (Grid 12) := box27686_18_gram583_run0Rows.map Grid.ofRows
private theorem box27686_18_gram583_run0_eq : (box27686_18_gram581_right.bind (run row27686Orientation.signs 6 0xa341435154a1a471a2714271)) = box27686_18_gram583_run0 := by decide +kernel

private theorem box27686_18_gram583_run : box27686_18_gram581_right.bind (run row27686Orientation.signs 6 0xa341435154a1a471a2714271) = box27686_18_gram583_run0 :=
  box27686_18_gram583_run0_eq

private def box27686_18_gram583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram583_run0 0 0 3 7 (52482361949914) false).map Grid.toRows)
private def box27686_18_gram583_left : Option (Grid 12) := box27686_18_gram583_leftRows.map Grid.ofRows
private theorem box27686_18_gram583_left_eq : splitChild? row27686Orientation.signs box27686_18_gram583_run0 0 0 3 7 (52482361949914) false = box27686_18_gram583_left := by decide +kernel

private def box27686_18_gram583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram583_run0 0 0 3 7 (52482361949914) true).map Grid.toRows)
private def box27686_18_gram583_right : Option (Grid 12) := box27686_18_gram583_rightRows.map Grid.ofRows
private theorem box27686_18_gram583_right_eq : splitChild? row27686Orientation.signs box27686_18_gram583_run0 0 0 3 7 (52482361949914) true = box27686_18_gram583_right := by decide +kernel

private def box27686_18_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram583_left.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a371))).map Grid.toRows)
private def box27686_18_gram584_run0 : Option (Grid 12) := box27686_18_gram584_run0Rows.map Grid.ofRows
private theorem box27686_18_gram584_run0_eq : (box27686_18_gram583_left.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a371)) = box27686_18_gram584_run0 := by decide +kernel

private theorem box27686_18_gram584_run : box27686_18_gram583_left.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a371) = box27686_18_gram584_run0 :=
  box27686_18_gram584_run0_eq

def box27686_18_gram584 : Tree 12 := .close 6 0x90839873807387a187a3a371
private theorem box27686_18_gram584_checked : box27686_18_gram584.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram583_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram584_run (by decide +kernel)

private def box27686_18_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram583_right.bind (run row27686Orientation.signs 18 0xa98398739832873282a1a271a9419741a3419231a3212130a27382739173437232718731))).map Grid.toRows)
private def box27686_18_gram585_run0 : Option (Grid 12) := box27686_18_gram585_run0Rows.map Grid.ofRows
private theorem box27686_18_gram585_run0_eq : (box27686_18_gram583_right.bind (run row27686Orientation.signs 18 0xa98398739832873282a1a271a9419741a3419231a3212130a27382739173437232718731)) = box27686_18_gram585_run0 := by decide +kernel

private theorem box27686_18_gram585_run : box27686_18_gram583_right.bind (run row27686Orientation.signs 18 0xa98398739832873282a1a271a9419741a3419231a3212130a27382739173437232718731) = box27686_18_gram585_run0 :=
  box27686_18_gram585_run0_eq

def box27686_18_gram585 : Tree 12 := .close 18 0xa98398739832873282a1a271a9419741a3419231a3212130a27382739173437232718731
private theorem box27686_18_gram585_checked : box27686_18_gram585.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram583_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram585_run (by decide +kernel)

def box27686_18_gram583 : Tree 12 := .split 6 0xa341435154a1a471a2714271 3 7 (52482361949914) box27686_18_gram584 box27686_18_gram585
private theorem box27686_18_gram583_checked : box27686_18_gram583.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram581_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram583_run box27686_18_gram583_left_eq box27686_18_gram583_right_eq box27686_18_gram584_checked box27686_18_gram585_checked

def box27686_18_gram581 : Tree 12 := .split 4 0x42a1a381a471a251 1 7 (-133771811360313) box27686_18_gram582 box27686_18_gram583
private theorem box27686_18_gram581_checked : box27686_18_gram581.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram579_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram581_run box27686_18_gram581_left_eq box27686_18_gram581_right_eq box27686_18_gram582_checked box27686_18_gram583_checked

def box27686_18_gram579 : Tree 12 := .split 14 0x82739231213032102130321097409230823021309173437132717031 1 10 (46314921535971) box27686_18_gram580 box27686_18_gram581
private theorem box27686_18_gram579_checked : box27686_18_gram579.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram571_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram579_run box27686_18_gram579_left_eq box27686_18_gram579_right_eq box27686_18_gram580_checked box27686_18_gram581_checked

def box27686_18_gram571 : Tree 12 := .split 1 0x9741 3 7 (40573503311110) box27686_18_gram572 box27686_18_gram579
private theorem box27686_18_gram571_checked : box27686_18_gram571.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram569_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram571_run box27686_18_gram571_left_eq box27686_18_gram571_right_eq box27686_18_gram572_checked box27686_18_gram579_checked

def box27686_18_gram569 : Tree 12 := .split 0 0x0 1 7 (-152236157162481) box27686_18_gram570 box27686_18_gram571
private theorem box27686_18_gram569_checked : box27686_18_gram569.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram568_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram569_run box27686_18_gram569_left_eq box27686_18_gram569_right_eq box27686_18_gram570_checked box27686_18_gram571_checked

private theorem box27686_18_gram586_run : box27686_18_gram568_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram568_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram568_right

private def box27686_18_gram586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram568_right 0 0 1 7 (-152236157162481) false).map Grid.toRows)
private def box27686_18_gram586_left : Option (Grid 12) := box27686_18_gram586_leftRows.map Grid.ofRows
private theorem box27686_18_gram586_left_eq : splitChild? row27686Orientation.signs box27686_18_gram568_right 0 0 1 7 (-152236157162481) false = box27686_18_gram586_left := by decide +kernel

private def box27686_18_gram586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram568_right 0 0 1 7 (-152236157162481) true).map Grid.toRows)
private def box27686_18_gram586_right : Option (Grid 12) := box27686_18_gram586_rightRows.map Grid.ofRows
private theorem box27686_18_gram586_right_eq : splitChild? row27686Orientation.signs box27686_18_gram568_right 0 0 1 7 (-152236157162481) true = box27686_18_gram586_right := by decide +kernel

private def box27686_18_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram586_left.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_18_gram587_run0 : Option (Grid 12) := box27686_18_gram587_run0Rows.map Grid.ofRows
private theorem box27686_18_gram587_run0_eq : (box27686_18_gram586_left.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_18_gram587_run0 := by decide +kernel

private theorem box27686_18_gram587_run : box27686_18_gram586_left.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_18_gram587_run0 :=
  box27686_18_gram587_run0_eq

def box27686_18_gram587 : Tree 12 := .close 3 0x321021733271
private theorem box27686_18_gram587_checked : box27686_18_gram587.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram586_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram587_run (by decide +kernel)

private def box27686_18_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram586_right.bind (run row27686Orientation.signs 1 0x9741))).map Grid.toRows)
private def box27686_18_gram588_run0 : Option (Grid 12) := box27686_18_gram588_run0Rows.map Grid.ofRows
private theorem box27686_18_gram588_run0_eq : (box27686_18_gram586_right.bind (run row27686Orientation.signs 1 0x9741)) = box27686_18_gram588_run0 := by decide +kernel

private theorem box27686_18_gram588_run : box27686_18_gram586_right.bind (run row27686Orientation.signs 1 0x9741) = box27686_18_gram588_run0 :=
  box27686_18_gram588_run0_eq

private def box27686_18_gram588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram588_run0 0 0 3 7 (40573503311110) false).map Grid.toRows)
private def box27686_18_gram588_left : Option (Grid 12) := box27686_18_gram588_leftRows.map Grid.ofRows
private theorem box27686_18_gram588_left_eq : splitChild? row27686Orientation.signs box27686_18_gram588_run0 0 0 3 7 (40573503311110) false = box27686_18_gram588_left := by decide +kernel

private def box27686_18_gram588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram588_run0 0 0 3 7 (40573503311110) true).map Grid.toRows)
private def box27686_18_gram588_right : Option (Grid 12) := box27686_18_gram588_rightRows.map Grid.ofRows
private theorem box27686_18_gram588_right_eq : splitChild? row27686Orientation.signs box27686_18_gram588_run0 0 0 3 7 (40573503311110) true = box27686_18_gram588_right := by decide +kernel

private theorem box27686_18_gram589_run : box27686_18_gram588_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram588_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram588_left

private def box27686_18_gram589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram588_left 0 0 1 10 (92309950884086) false).map Grid.toRows)
private def box27686_18_gram589_left : Option (Grid 12) := box27686_18_gram589_leftRows.map Grid.ofRows
private theorem box27686_18_gram589_left_eq : splitChild? row27686Orientation.signs box27686_18_gram588_left 0 0 1 10 (92309950884086) false = box27686_18_gram589_left := by decide +kernel

private def box27686_18_gram589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram588_left 0 0 1 10 (92309950884086) true).map Grid.toRows)
private def box27686_18_gram589_right : Option (Grid 12) := box27686_18_gram589_rightRows.map Grid.ofRows
private theorem box27686_18_gram589_right_eq : splitChild? row27686Orientation.signs box27686_18_gram588_left 0 0 1 10 (92309950884086) true = box27686_18_gram589_right := by decide +kernel

private def box27686_18_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram589_left.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_18_gram590_run0 : Option (Grid 12) := box27686_18_gram590_run0Rows.map Grid.ofRows
private theorem box27686_18_gram590_run0_eq : (box27686_18_gram589_left.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_18_gram590_run0 := by decide +kernel

private theorem box27686_18_gram590_run : box27686_18_gram589_left.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_18_gram590_run0 :=
  box27686_18_gram590_run0_eq

private def box27686_18_gram590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram590_run0 0 0 1 7 (-133771811360313) false).map Grid.toRows)
private def box27686_18_gram590_left : Option (Grid 12) := box27686_18_gram590_leftRows.map Grid.ofRows
private theorem box27686_18_gram590_left_eq : splitChild? row27686Orientation.signs box27686_18_gram590_run0 0 0 1 7 (-133771811360313) false = box27686_18_gram590_left := by decide +kernel

private def box27686_18_gram590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram590_run0 0 0 1 7 (-133771811360313) true).map Grid.toRows)
private def box27686_18_gram590_right : Option (Grid 12) := box27686_18_gram590_rightRows.map Grid.ofRows
private theorem box27686_18_gram590_right_eq : splitChild? row27686Orientation.signs box27686_18_gram590_run0 0 0 1 7 (-133771811360313) true = box27686_18_gram590_right := by decide +kernel

private def box27686_18_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram590_left.bind (run row27686Orientation.signs 13 0x987387a19870974087a380a3a073a3414371435154a1a4717031))).map Grid.toRows)
private def box27686_18_gram591_run0 : Option (Grid 12) := box27686_18_gram591_run0Rows.map Grid.ofRows
private theorem box27686_18_gram591_run0_eq : (box27686_18_gram590_left.bind (run row27686Orientation.signs 13 0x987387a19870974087a380a3a073a3414371435154a1a4717031)) = box27686_18_gram591_run0 := by decide +kernel

private theorem box27686_18_gram591_run : box27686_18_gram590_left.bind (run row27686Orientation.signs 13 0x987387a19870974087a380a3a073a3414371435154a1a4717031) = box27686_18_gram591_run0 :=
  box27686_18_gram591_run0_eq

def box27686_18_gram591 : Tree 12 := .close 13 0x987387a19870974087a380a3a073a3414371435154a1a4717031
private theorem box27686_18_gram591_checked : box27686_18_gram591.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram590_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram591_run (by decide +kernel)

private def box27686_18_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram590_right.bind (run row27686Orientation.signs 11 0x987387a19870974087a380a3a073a341403143717031))).map Grid.toRows)
private def box27686_18_gram592_run0 : Option (Grid 12) := box27686_18_gram592_run0Rows.map Grid.ofRows
private theorem box27686_18_gram592_run0_eq : (box27686_18_gram590_right.bind (run row27686Orientation.signs 11 0x987387a19870974087a380a3a073a341403143717031)) = box27686_18_gram592_run0 := by decide +kernel

private theorem box27686_18_gram592_run : box27686_18_gram590_right.bind (run row27686Orientation.signs 11 0x987387a19870974087a380a3a073a341403143717031) = box27686_18_gram592_run0 :=
  box27686_18_gram592_run0_eq

def box27686_18_gram592 : Tree 12 := .close 11 0x987387a19870974087a380a3a073a341403143717031
private theorem box27686_18_gram592_checked : box27686_18_gram592.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram590_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram592_run (by decide +kernel)

def box27686_18_gram590 : Tree 12 := .split 3 0x435154a1a471 1 7 (-133771811360313) box27686_18_gram591 box27686_18_gram592
private theorem box27686_18_gram590_checked : box27686_18_gram590.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram589_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram590_run box27686_18_gram590_left_eq box27686_18_gram590_right_eq box27686_18_gram591_checked box27686_18_gram592_checked

private def box27686_18_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram589_right.bind (run row27686Orientation.signs 5 0x437575a154a1a471a941))).map Grid.toRows)
private def box27686_18_gram593_run0 : Option (Grid 12) := box27686_18_gram593_run0Rows.map Grid.ofRows
private theorem box27686_18_gram593_run0_eq : (box27686_18_gram589_right.bind (run row27686Orientation.signs 5 0x437575a154a1a471a941)) = box27686_18_gram593_run0 := by decide +kernel

private theorem box27686_18_gram593_run : box27686_18_gram589_right.bind (run row27686Orientation.signs 5 0x437575a154a1a471a941) = box27686_18_gram593_run0 :=
  box27686_18_gram593_run0_eq

private def box27686_18_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram593_run0 0 0 1 7 (-133771811360313) false).map Grid.toRows)
private def box27686_18_gram593_left : Option (Grid 12) := box27686_18_gram593_leftRows.map Grid.ofRows
private theorem box27686_18_gram593_left_eq : splitChild? row27686Orientation.signs box27686_18_gram593_run0 0 0 1 7 (-133771811360313) false = box27686_18_gram593_left := by decide +kernel

private def box27686_18_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram593_run0 0 0 1 7 (-133771811360313) true).map Grid.toRows)
private def box27686_18_gram593_right : Option (Grid 12) := box27686_18_gram593_rightRows.map Grid.ofRows
private theorem box27686_18_gram593_right_eq : splitChild? row27686Orientation.signs box27686_18_gram593_run0 0 0 1 7 (-133771811360313) true = box27686_18_gram593_right := by decide +kernel

private def box27686_18_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram593_left.bind (run row27686Orientation.signs 32 0xa094a983a341a4909870a94087a3a98390738073a321987097402130321087a380a3a273a0734031a32121303210a2739073a2714351a051a3419740213032102173507354a1a471437132717031))).map Grid.toRows)
private def box27686_18_gram594_run0 : Option (Grid 12) := box27686_18_gram594_run0Rows.map Grid.ofRows
private theorem box27686_18_gram594_run0_eq : (box27686_18_gram593_left.bind (run row27686Orientation.signs 32 0xa094a983a341a4909870a94087a3a98390738073a321987097402130321087a380a3a273a0734031a32121303210a2739073a2714351a051a3419740213032102173507354a1a471437132717031)) = box27686_18_gram594_run0 := by decide +kernel

private def box27686_18_gram594_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram594_run0.bind (run row27686Orientation.signs 7 0xa094a983a341a4909870a94087a3))).map Grid.toRows)
private def box27686_18_gram594_run32 : Option (Grid 12) := box27686_18_gram594_run32Rows.map Grid.ofRows
private theorem box27686_18_gram594_run32_eq : (box27686_18_gram594_run0.bind (run row27686Orientation.signs 7 0xa094a983a341a4909870a94087a3)) = box27686_18_gram594_run32 := by decide +kernel

private theorem box27686_18_gram594_run : box27686_18_gram593_left.bind (run row27686Orientation.signs 39 0xa094a983a341a4909870a94087a3a98390738073a321987097402130321087a380a3a273a0734031a32121303210a2739073a2714351a051a3419740213032102173507354a1a471437132717031) = box27686_18_gram594_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xa094a983a341a4909870a94087a3a98390738073a321987097402130321087a380a3a273a0734031a32121303210a2739073a2714351a051a3419740213032102173507354a1a471437132717031 box27686_18_gram594_run0_eq (box27686_18_gram594_run32_eq)

def box27686_18_gram594 : Tree 12 := .close 39 0xa094a983a341a4909870a94087a3a98390738073a321987097402130321087a380a3a273a0734031a32121303210a2739073a2714351a051a3419740213032102173507354a1a471437132717031
private theorem box27686_18_gram594_checked : box27686_18_gram594.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram593_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram594_run (by decide +kernel)

private def box27686_18_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram593_right.bind (run row27686Orientation.signs 18 0x109491749783987387a19870974087a380a3a073a0517051a3415041403175a1a4714371))).map Grid.toRows)
private def box27686_18_gram595_run0 : Option (Grid 12) := box27686_18_gram595_run0Rows.map Grid.ofRows
private theorem box27686_18_gram595_run0_eq : (box27686_18_gram593_right.bind (run row27686Orientation.signs 18 0x109491749783987387a19870974087a380a3a073a0517051a3415041403175a1a4714371)) = box27686_18_gram595_run0 := by decide +kernel

private theorem box27686_18_gram595_run : box27686_18_gram593_right.bind (run row27686Orientation.signs 18 0x109491749783987387a19870974087a380a3a073a0517051a3415041403175a1a4714371) = box27686_18_gram595_run0 :=
  box27686_18_gram595_run0_eq

def box27686_18_gram595 : Tree 12 := .close 18 0x109491749783987387a19870974087a380a3a073a0517051a3415041403175a1a4714371
private theorem box27686_18_gram595_checked : box27686_18_gram595.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram593_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram595_run (by decide +kernel)

def box27686_18_gram593 : Tree 12 := .split 5 0x437575a154a1a471a941 1 7 (-133771811360313) box27686_18_gram594 box27686_18_gram595
private theorem box27686_18_gram593_checked : box27686_18_gram593.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram589_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram593_run box27686_18_gram593_left_eq box27686_18_gram593_right_eq box27686_18_gram594_checked box27686_18_gram595_checked

def box27686_18_gram589 : Tree 12 := .split 0 0x0 1 10 (92309950884086) box27686_18_gram590 box27686_18_gram593
private theorem box27686_18_gram589_checked : box27686_18_gram589.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram588_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram589_run box27686_18_gram589_left_eq box27686_18_gram589_right_eq box27686_18_gram590_checked box27686_18_gram593_checked

private def box27686_18_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram588_right.bind (run row27686Orientation.signs 9 0x213032102130321021303210213032717031))).map Grid.toRows)
private def box27686_18_gram596_run0 : Option (Grid 12) := box27686_18_gram596_run0Rows.map Grid.ofRows
private theorem box27686_18_gram596_run0_eq : (box27686_18_gram588_right.bind (run row27686Orientation.signs 9 0x213032102130321021303210213032717031)) = box27686_18_gram596_run0 := by decide +kernel

private theorem box27686_18_gram596_run : box27686_18_gram588_right.bind (run row27686Orientation.signs 9 0x213032102130321021303210213032717031) = box27686_18_gram596_run0 :=
  box27686_18_gram596_run0_eq

private def box27686_18_gram596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram596_run0 0 0 1 10 (92309950884086) false).map Grid.toRows)
private def box27686_18_gram596_left : Option (Grid 12) := box27686_18_gram596_leftRows.map Grid.ofRows
private theorem box27686_18_gram596_left_eq : splitChild? row27686Orientation.signs box27686_18_gram596_run0 0 0 1 10 (92309950884086) false = box27686_18_gram596_left := by decide +kernel

private def box27686_18_gram596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram596_run0 0 0 1 10 (92309950884086) true).map Grid.toRows)
private def box27686_18_gram596_right : Option (Grid 12) := box27686_18_gram596_rightRows.map Grid.ofRows
private theorem box27686_18_gram596_right_eq : splitChild? row27686Orientation.signs box27686_18_gram596_run0 0 0 1 10 (92309950884086) true = box27686_18_gram596_right := by decide +kernel

private def box27686_18_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram596_left.bind (run row27686Orientation.signs 5 0xa2734351a34154a1a471))).map Grid.toRows)
private def box27686_18_gram597_run0 : Option (Grid 12) := box27686_18_gram597_run0Rows.map Grid.ofRows
private theorem box27686_18_gram597_run0_eq : (box27686_18_gram596_left.bind (run row27686Orientation.signs 5 0xa2734351a34154a1a471)) = box27686_18_gram597_run0 := by decide +kernel

private theorem box27686_18_gram597_run : box27686_18_gram596_left.bind (run row27686Orientation.signs 5 0xa2734351a34154a1a471) = box27686_18_gram597_run0 :=
  box27686_18_gram597_run0_eq

private def box27686_18_gram597_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram597_run0 0 0 1 7 (-133771811360313) false).map Grid.toRows)
private def box27686_18_gram597_left : Option (Grid 12) := box27686_18_gram597_leftRows.map Grid.ofRows
private theorem box27686_18_gram597_left_eq : splitChild? row27686Orientation.signs box27686_18_gram597_run0 0 0 1 7 (-133771811360313) false = box27686_18_gram597_left := by decide +kernel

private def box27686_18_gram597_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram597_run0 0 0 1 7 (-133771811360313) true).map Grid.toRows)
private def box27686_18_gram597_right : Option (Grid 12) := box27686_18_gram597_rightRows.map Grid.ofRows
private theorem box27686_18_gram597_right_eq : splitChild? row27686Orientation.signs box27686_18_gram597_run0 0 0 1 7 (-133771811360313) true = box27686_18_gram597_right := by decide +kernel

private def box27686_18_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram597_left.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_18_gram598_run0 : Option (Grid 12) := box27686_18_gram598_run0Rows.map Grid.ofRows
private theorem box27686_18_gram598_run0_eq : (box27686_18_gram597_left.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_18_gram598_run0 := by decide +kernel

private theorem box27686_18_gram598_run : box27686_18_gram597_left.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_18_gram598_run0 :=
  box27686_18_gram598_run0_eq

def box27686_18_gram598 : Tree 12 := .close 3 0x321021733271
private theorem box27686_18_gram598_checked : box27686_18_gram598.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram597_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram598_run (by decide +kernel)

private def box27686_18_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram597_right.bind (run row27686Orientation.signs 32 0x90848493804384a198a084a0a490984084a787a38493a983a3418790a4909870a983a07380739870a94087a38073a321974087a3a273a3414031a321a2734351a051a941a341a321507375a154a1a4714371a2717031))).map Grid.toRows)
private def box27686_18_gram599_run0 : Option (Grid 12) := box27686_18_gram599_run0Rows.map Grid.ofRows
private theorem box27686_18_gram599_run0_eq : (box27686_18_gram597_right.bind (run row27686Orientation.signs 32 0x90848493804384a198a084a0a490984084a787a38493a983a3418790a4909870a983a07380739870a94087a38073a321974087a3a273a3414031a321a2734351a051a941a341a321507375a154a1a4714371a2717031)) = box27686_18_gram599_run0 := by decide +kernel

private def box27686_18_gram599_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram599_run0.bind (run row27686Orientation.signs 11 0x90848493804384a198a084a0a490984084a787a38493))).map Grid.toRows)
private def box27686_18_gram599_run32 : Option (Grid 12) := box27686_18_gram599_run32Rows.map Grid.ofRows
private theorem box27686_18_gram599_run32_eq : (box27686_18_gram599_run0.bind (run row27686Orientation.signs 11 0x90848493804384a198a084a0a490984084a787a38493)) = box27686_18_gram599_run32 := by decide +kernel

private theorem box27686_18_gram599_run : box27686_18_gram597_right.bind (run row27686Orientation.signs 43 0x90848493804384a198a084a0a490984084a787a38493a983a3418790a4909870a983a07380739870a94087a38073a321974087a3a273a3414031a321a2734351a051a941a341a321507375a154a1a4714371a2717031) = box27686_18_gram599_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x90848493804384a198a084a0a490984084a787a38493a983a3418790a4909870a983a07380739870a94087a38073a321974087a3a273a3414031a321a2734351a051a941a341a321507375a154a1a4714371a2717031 box27686_18_gram599_run0_eq (box27686_18_gram599_run32_eq)

def box27686_18_gram599 : Tree 12 := .close 43 0x90848493804384a198a084a0a490984084a787a38493a983a3418790a4909870a983a07380739870a94087a38073a321974087a3a273a3414031a321a2734351a051a941a341a321507375a154a1a4714371a2717031
private theorem box27686_18_gram599_checked : box27686_18_gram599.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram597_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram599_run (by decide +kernel)

def box27686_18_gram597 : Tree 12 := .split 5 0xa2734351a34154a1a471 1 7 (-133771811360313) box27686_18_gram598 box27686_18_gram599
private theorem box27686_18_gram597_checked : box27686_18_gram597.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram596_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram597_run box27686_18_gram597_left_eq box27686_18_gram597_right_eq box27686_18_gram598_checked box27686_18_gram599_checked

private def box27686_18_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram596_right.bind (run row27686Orientation.signs 10 0xa321a2734351a051a341507375a154a1a471a941))).map Grid.toRows)
private def box27686_18_gram600_run0 : Option (Grid 12) := box27686_18_gram600_run0Rows.map Grid.ofRows
private theorem box27686_18_gram600_run0_eq : (box27686_18_gram596_right.bind (run row27686Orientation.signs 10 0xa321a2734351a051a341507375a154a1a471a941)) = box27686_18_gram600_run0 := by decide +kernel

private theorem box27686_18_gram600_run : box27686_18_gram596_right.bind (run row27686Orientation.signs 10 0xa321a2734351a051a341507375a154a1a471a941) = box27686_18_gram600_run0 :=
  box27686_18_gram600_run0_eq

private def box27686_18_gram600_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram600_run0 0 0 1 7 (-133771811360313) false).map Grid.toRows)
private def box27686_18_gram600_left : Option (Grid 12) := box27686_18_gram600_leftRows.map Grid.ofRows
private theorem box27686_18_gram600_left_eq : splitChild? row27686Orientation.signs box27686_18_gram600_run0 0 0 1 7 (-133771811360313) false = box27686_18_gram600_left := by decide +kernel

private def box27686_18_gram600_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram600_run0 0 0 1 7 (-133771811360313) true).map Grid.toRows)
private def box27686_18_gram600_right : Option (Grid 12) := box27686_18_gram600_rightRows.map Grid.ofRows
private theorem box27686_18_gram600_right_eq : splitChild? row27686Orientation.signs box27686_18_gram600_run0 0 0 1 7 (-133771811360313) true = box27686_18_gram600_right := by decide +kernel

private def box27686_18_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram600_left.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_18_gram601_run0 : Option (Grid 12) := box27686_18_gram601_run0Rows.map Grid.ofRows
private theorem box27686_18_gram601_run0_eq : (box27686_18_gram600_left.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_18_gram601_run0 := by decide +kernel

private theorem box27686_18_gram601_run : box27686_18_gram600_left.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_18_gram601_run0 :=
  box27686_18_gram601_run0_eq

def box27686_18_gram601 : Tree 12 := .close 3 0x321021733271
private theorem box27686_18_gram601_checked : box27686_18_gram601.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram600_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram601_run (by decide +kernel)

private def box27686_18_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram600_right.bind (run row27686Orientation.signs 32 0xa094a983a34198a0a4909870a983807387a09870a940807387a0807387a097408073403187a34351a341a321a273a07354714351a34175a154a1a47143717031))).map Grid.toRows)
private def box27686_18_gram602_run0 : Option (Grid 12) := box27686_18_gram602_run0Rows.map Grid.ofRows
private theorem box27686_18_gram602_run0_eq : (box27686_18_gram600_right.bind (run row27686Orientation.signs 32 0xa094a983a34198a0a4909870a983807387a09870a940807387a0807387a097408073403187a34351a341a321a273a07354714351a34175a154a1a47143717031)) = box27686_18_gram602_run0 := by decide +kernel

private theorem box27686_18_gram602_run : box27686_18_gram600_right.bind (run row27686Orientation.signs 32 0xa094a983a34198a0a4909870a983807387a09870a940807387a0807387a097408073403187a34351a341a321a273a07354714351a34175a154a1a47143717031) = box27686_18_gram602_run0 :=
  box27686_18_gram602_run0_eq

def box27686_18_gram602 : Tree 12 := .close 32 0xa094a983a34198a0a4909870a983807387a09870a940807387a0807387a097408073403187a34351a341a321a273a07354714351a34175a154a1a47143717031
private theorem box27686_18_gram602_checked : box27686_18_gram602.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram600_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram602_run (by decide +kernel)

def box27686_18_gram600 : Tree 12 := .split 10 0xa321a2734351a051a341507375a154a1a471a941 1 7 (-133771811360313) box27686_18_gram601 box27686_18_gram602
private theorem box27686_18_gram600_checked : box27686_18_gram600.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram596_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram600_run box27686_18_gram600_left_eq box27686_18_gram600_right_eq box27686_18_gram601_checked box27686_18_gram602_checked

def box27686_18_gram596 : Tree 12 := .split 9 0x213032102130321021303210213032717031 1 10 (92309950884086) box27686_18_gram597 box27686_18_gram600
private theorem box27686_18_gram596_checked : box27686_18_gram596.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram588_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram596_run box27686_18_gram596_left_eq box27686_18_gram596_right_eq box27686_18_gram597_checked box27686_18_gram600_checked

def box27686_18_gram588 : Tree 12 := .split 1 0x9741 3 7 (40573503311110) box27686_18_gram589 box27686_18_gram596
private theorem box27686_18_gram588_checked : box27686_18_gram588.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram586_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram588_run box27686_18_gram588_left_eq box27686_18_gram588_right_eq box27686_18_gram589_checked box27686_18_gram596_checked

def box27686_18_gram586 : Tree 12 := .split 0 0x0 1 7 (-152236157162481) box27686_18_gram587 box27686_18_gram588
private theorem box27686_18_gram586_checked : box27686_18_gram586.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram568_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram586_run box27686_18_gram586_left_eq box27686_18_gram586_right_eq box27686_18_gram587_checked box27686_18_gram588_checked

def box27686_18_gram568 : Tree 12 := .split 1 0x9173 1 10 (69312436210029) box27686_18_gram569 box27686_18_gram586
private theorem box27686_18_gram568_checked : box27686_18_gram568.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram567_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram568_run box27686_18_gram568_left_eq box27686_18_gram568_right_eq box27686_18_gram569_checked box27686_18_gram586_checked

private def box27686_18_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram567_right.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_18_gram603_run0 : Option (Grid 12) := box27686_18_gram603_run0Rows.map Grid.ofRows
private theorem box27686_18_gram603_run0_eq : (box27686_18_gram567_right.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_18_gram603_run0 := by decide +kernel

private theorem box27686_18_gram603_run : box27686_18_gram567_right.bind (run row27686Orientation.signs 2 0x31203271) = box27686_18_gram603_run0 :=
  box27686_18_gram603_run0_eq

def box27686_18_gram603 : Tree 12 := .close 2 0x31203271
private theorem box27686_18_gram603_checked : box27686_18_gram603.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram567_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram603_run (by decide +kernel)

def box27686_18_gram567 : Tree 12 := .split 0 0x0 3 7 (64391220588719) box27686_18_gram568 box27686_18_gram603
theorem box27686_18_gram567_checked : box27686_18_gram567.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram566_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram567_run box27686_18_gram567_left_eq box27686_18_gram567_right_eq box27686_18_gram568_checked box27686_18_gram603_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
