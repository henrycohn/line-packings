module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box12.Bounds

/-! # Gram checks for row 27929 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27929_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram0_right.bind (run row27929Orientation.signs 13 0x7032321021303210213032102130321021303210213075633271))).map Grid.toRows)
private def box27929_12_gram50_run0 : Option (Grid 12) := box27929_12_gram50_run0Rows.map Grid.ofRows
private theorem box27929_12_gram50_run0_eq : (box27929_12_gram0_right.bind (run row27929Orientation.signs 13 0x7032321021303210213032102130321021303210213075633271)) = box27929_12_gram50_run0 := by decide +kernel

private theorem box27929_12_gram50_run : box27929_12_gram0_right.bind (run row27929Orientation.signs 13 0x7032321021303210213032102130321021303210213075633271) = box27929_12_gram50_run0 :=
  box27929_12_gram50_run0_eq

private def box27929_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram50_run0 0 0 0 7 (102874829218999) false).map Grid.toRows)
private def box27929_12_gram50_left : Option (Grid 12) := box27929_12_gram50_leftRows.map Grid.ofRows
private theorem box27929_12_gram50_left_eq : splitChild? row27929Orientation.signs box27929_12_gram50_run0 0 0 0 7 (102874829218999) false = box27929_12_gram50_left := by decide +kernel

private def box27929_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram50_run0 0 0 0 7 (102874829218999) true).map Grid.toRows)
private def box27929_12_gram50_right : Option (Grid 12) := box27929_12_gram50_rightRows.map Grid.ofRows
private theorem box27929_12_gram50_right_eq : splitChild? row27929Orientation.signs box27929_12_gram50_run0 0 0 0 7 (102874829218999) true = box27929_12_gram50_right := by decide +kernel

private def box27929_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram50_left.bind (run row27929Orientation.signs 32 0x907575b3978395739073507395b253b27392b982b9329732703295715271523191803270213073207120751032103297b387b28775b382939783928382738073716370328271632153213270213073207120321052636132703250315321502132702130b3875263703232707320))).map Grid.toRows)
private def box27929_12_gram51_run0 : Option (Grid 12) := box27929_12_gram51_run0Rows.map Grid.ofRows
private theorem box27929_12_gram51_run0_eq : (box27929_12_gram50_left.bind (run row27929Orientation.signs 32 0x907575b3978395739073507395b253b27392b982b9329732703295715271523191803270213073207120751032103297b387b28775b382939783928382738073716370328271632153213270213073207120321052636132703250315321502132702130b3875263703232707320)) = box27929_12_gram51_run0 := by decide +kernel

private def box27929_12_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram51_run0.bind (run row27929Orientation.signs 23 0x907575b3978395739073507395b253b27392b982b932973270329571527152319180327021307320712075103210))).map Grid.toRows)
private def box27929_12_gram51_run32 : Option (Grid 12) := box27929_12_gram51_run32Rows.map Grid.ofRows
private theorem box27929_12_gram51_run32_eq : (box27929_12_gram51_run0.bind (run row27929Orientation.signs 23 0x907575b3978395739073507395b253b27392b982b932973270329571527152319180327021307320712075103210)) = box27929_12_gram51_run32 := by decide +kernel

private theorem box27929_12_gram51_run : box27929_12_gram50_left.bind (run row27929Orientation.signs 55 0x907575b3978395739073507395b253b27392b982b9329732703295715271523191803270213073207120751032103297b387b28775b382939783928382738073716370328271632153213270213073207120321052636132703250315321502132702130b3875263703232707320) = box27929_12_gram51_run32 :=
  run_from_eq row27929Orientation.signs 32 23 0x907575b3978395739073507395b253b27392b982b9329732703295715271523191803270213073207120751032103297b387b28775b382939783928382738073716370328271632153213270213073207120321052636132703250315321502132702130b3875263703232707320 box27929_12_gram51_run0_eq (box27929_12_gram51_run32_eq)

def box27929_12_gram51 : Tree 12 := .close 55 0x907575b3978395739073507395b253b27392b982b9329732703295715271523191803270213073207120751032103297b387b28775b382939783928382738073716370328271632153213270213073207120321052636132703250315321502132702130b3875263703232707320
private theorem box27929_12_gram51_checked : box27929_12_gram51.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram50_left = true :=
  Tree.checkToFrom_close_eq box27929_12_gram51_run (by decide +kernel)

private theorem box27929_12_gram52_run : box27929_12_gram50_right.bind (run row27929Orientation.signs 0 0x0) = box27929_12_gram50_right :=
  run_from_zero row27929Orientation.signs 0 box27929_12_gram50_right

private def box27929_12_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram50_right 0 0 3 7 (161498918880232) false).map Grid.toRows)
private def box27929_12_gram52_left : Option (Grid 12) := box27929_12_gram52_leftRows.map Grid.ofRows
private theorem box27929_12_gram52_left_eq : splitChild? row27929Orientation.signs box27929_12_gram50_right 0 0 3 7 (161498918880232) false = box27929_12_gram52_left := by decide +kernel

private def box27929_12_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram50_right 0 0 3 7 (161498918880232) true).map Grid.toRows)
private def box27929_12_gram52_right : Option (Grid 12) := box27929_12_gram52_rightRows.map Grid.ofRows
private theorem box27929_12_gram52_right_eq : splitChild? row27929Orientation.signs box27929_12_gram50_right 0 0 3 7 (161498918880232) true = box27929_12_gram52_right := by decide +kernel

private def box27929_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram52_left.bind (run row27929Orientation.signs 2 0xb3879783))).map Grid.toRows)
private def box27929_12_gram53_run0 : Option (Grid 12) := box27929_12_gram53_run0Rows.map Grid.ofRows
private theorem box27929_12_gram53_run0_eq : (box27929_12_gram52_left.bind (run row27929Orientation.signs 2 0xb3879783)) = box27929_12_gram53_run0 := by decide +kernel

private theorem box27929_12_gram53_run : box27929_12_gram52_left.bind (run row27929Orientation.signs 2 0xb3879783) = box27929_12_gram53_run0 :=
  box27929_12_gram53_run0_eq

private def box27929_12_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram53_run0 0 0 0 7 (124784917643072) false).map Grid.toRows)
private def box27929_12_gram53_left : Option (Grid 12) := box27929_12_gram53_leftRows.map Grid.ofRows
private theorem box27929_12_gram53_left_eq : splitChild? row27929Orientation.signs box27929_12_gram53_run0 0 0 0 7 (124784917643072) false = box27929_12_gram53_left := by decide +kernel

private def box27929_12_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram53_run0 0 0 0 7 (124784917643072) true).map Grid.toRows)
private def box27929_12_gram53_right : Option (Grid 12) := box27929_12_gram53_rightRows.map Grid.ofRows
private theorem box27929_12_gram53_right_eq : splitChild? row27929Orientation.signs box27929_12_gram53_run0 0 0 0 7 (124784917643072) true = box27929_12_gram53_right := by decide +kernel

private def box27929_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram53_left.bind (run row27929Orientation.signs 11 0x321075b3213032102130321061929180213080733270))).map Grid.toRows)
private def box27929_12_gram54_run0 : Option (Grid 12) := box27929_12_gram54_run0Rows.map Grid.ofRows
private theorem box27929_12_gram54_run0_eq : (box27929_12_gram53_left.bind (run row27929Orientation.signs 11 0x321075b3213032102130321061929180213080733270)) = box27929_12_gram54_run0 := by decide +kernel

private theorem box27929_12_gram54_run : box27929_12_gram53_left.bind (run row27929Orientation.signs 11 0x321075b3213032102130321061929180213080733270) = box27929_12_gram54_run0 :=
  box27929_12_gram54_run0_eq

private def box27929_12_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram54_run0 0 0 3 7 (140910396434526) false).map Grid.toRows)
private def box27929_12_gram54_left : Option (Grid 12) := box27929_12_gram54_leftRows.map Grid.ofRows
private theorem box27929_12_gram54_left_eq : splitChild? row27929Orientation.signs box27929_12_gram54_run0 0 0 3 7 (140910396434526) false = box27929_12_gram54_left := by decide +kernel

private def box27929_12_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram54_run0 0 0 3 7 (140910396434526) true).map Grid.toRows)
private def box27929_12_gram54_right : Option (Grid 12) := box27929_12_gram54_rightRows.map Grid.ofRows
private theorem box27929_12_gram54_right_eq : splitChild? row27929Orientation.signs box27929_12_gram54_run0 0 0 3 7 (140910396434526) true = box27929_12_gram54_right := by decide +kernel

private def box27929_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram54_left.bind (run row27929Orientation.signs 15 0x923191302130321032979783907373929072916221303297978392838273))).map Grid.toRows)
private def box27929_12_gram55_run0 : Option (Grid 12) := box27929_12_gram55_run0Rows.map Grid.ofRows
private theorem box27929_12_gram55_run0_eq : (box27929_12_gram54_left.bind (run row27929Orientation.signs 15 0x923191302130321032979783907373929072916221303297978392838273)) = box27929_12_gram55_run0 := by decide +kernel

private theorem box27929_12_gram55_run : box27929_12_gram54_left.bind (run row27929Orientation.signs 15 0x923191302130321032979783907373929072916221303297978392838273) = box27929_12_gram55_run0 :=
  box27929_12_gram55_run0_eq

def box27929_12_gram55 : Tree 12 := .close 15 0x923191302130321032979783907373929072916221303297978392838273
private theorem box27929_12_gram55_checked : box27929_12_gram55.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram54_left = true :=
  Tree.checkToFrom_close_eq box27929_12_gram55_run (by decide +kernel)

private def box27929_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram54_right.bind (run row27929Orientation.signs 12 0x539885b753b7b387957675b3978385735371753176217130))).map Grid.toRows)
private def box27929_12_gram56_run0 : Option (Grid 12) := box27929_12_gram56_run0Rows.map Grid.ofRows
private theorem box27929_12_gram56_run0_eq : (box27929_12_gram54_right.bind (run row27929Orientation.signs 12 0x539885b753b7b387957675b3978385735371753176217130)) = box27929_12_gram56_run0 := by decide +kernel

private theorem box27929_12_gram56_run : box27929_12_gram54_right.bind (run row27929Orientation.signs 12 0x539885b753b7b387957675b3978385735371753176217130) = box27929_12_gram56_run0 :=
  box27929_12_gram56_run0_eq

def box27929_12_gram56 : Tree 12 := .close 12 0x539885b753b7b387957675b3978385735371753176217130
private theorem box27929_12_gram56_checked : box27929_12_gram56.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram54_right = true :=
  Tree.checkToFrom_close_eq box27929_12_gram56_run (by decide +kernel)

def box27929_12_gram54 : Tree 12 := .split 11 0x321075b3213032102130321061929180213080733270 3 7 (140910396434526) box27929_12_gram55 box27929_12_gram56
private theorem box27929_12_gram54_checked : box27929_12_gram54.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram53_left = true :=
  Tree.checkToFrom_split_eq box27929_12_gram54_run box27929_12_gram54_left_eq box27929_12_gram54_right_eq box27929_12_gram55_checked box27929_12_gram56_checked

private def box27929_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram53_right.bind (run row27929Orientation.signs 4 0x8074809380739072))).map Grid.toRows)
private def box27929_12_gram57_run0 : Option (Grid 12) := box27929_12_gram57_run0Rows.map Grid.ofRows
private theorem box27929_12_gram57_run0_eq : (box27929_12_gram53_right.bind (run row27929Orientation.signs 4 0x8074809380739072)) = box27929_12_gram57_run0 := by decide +kernel

private theorem box27929_12_gram57_run : box27929_12_gram53_right.bind (run row27929Orientation.signs 4 0x8074809380739072) = box27929_12_gram57_run0 :=
  box27929_12_gram57_run0_eq

def box27929_12_gram57 : Tree 12 := .close 4 0x8074809380739072
private theorem box27929_12_gram57_checked : box27929_12_gram57.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram53_right = true :=
  Tree.checkToFrom_close_eq box27929_12_gram57_run (by decide +kernel)

def box27929_12_gram53 : Tree 12 := .split 2 0xb3879783 0 7 (124784917643072) box27929_12_gram54 box27929_12_gram57
private theorem box27929_12_gram53_checked : box27929_12_gram53.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram52_left = true :=
  Tree.checkToFrom_split_eq box27929_12_gram53_run box27929_12_gram53_left_eq box27929_12_gram53_right_eq box27929_12_gram54_checked box27929_12_gram57_checked

private def box27929_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram52_right.bind (run row27929Orientation.signs 1 0x7631))).map Grid.toRows)
private def box27929_12_gram58_run0 : Option (Grid 12) := box27929_12_gram58_run0Rows.map Grid.ofRows
private theorem box27929_12_gram58_run0_eq : (box27929_12_gram52_right.bind (run row27929Orientation.signs 1 0x7631)) = box27929_12_gram58_run0 := by decide +kernel

private theorem box27929_12_gram58_run : box27929_12_gram52_right.bind (run row27929Orientation.signs 1 0x7631) = box27929_12_gram58_run0 :=
  box27929_12_gram58_run0_eq

def box27929_12_gram58 : Tree 12 := .close 1 0x7631
private theorem box27929_12_gram58_checked : box27929_12_gram58.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram52_right = true :=
  Tree.checkToFrom_close_eq box27929_12_gram58_run (by decide +kernel)

def box27929_12_gram52 : Tree 12 := .split 0 0x0 3 7 (161498918880232) box27929_12_gram53 box27929_12_gram58
private theorem box27929_12_gram52_checked : box27929_12_gram52.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram50_right = true :=
  Tree.checkToFrom_split_eq box27929_12_gram52_run box27929_12_gram52_left_eq box27929_12_gram52_right_eq box27929_12_gram53_checked box27929_12_gram58_checked

def box27929_12_gram50 : Tree 12 := .split 13 0x7032321021303210213032102130321021303210213075633271 0 7 (102874829218999) box27929_12_gram51 box27929_12_gram52
theorem box27929_12_gram50_checked : box27929_12_gram50.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27929_12_gram50_run box27929_12_gram50_left_eq box27929_12_gram50_right_eq box27929_12_gram51_checked box27929_12_gram52_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
