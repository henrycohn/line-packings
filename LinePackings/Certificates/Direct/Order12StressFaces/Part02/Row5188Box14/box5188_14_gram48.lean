module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box14.Bounds

/-! # Gram checks for row 5188 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5188_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram0_right.bind (run row5188Orientation.signs 8 0x213042103261321072302130321032612130321032612130321032612130321032612130326121303210))).map Grid.toRows)
private def box5188_14_gram48_run0 : Option (Grid 12) := box5188_14_gram48_run0Rows.map Grid.ofRows
private theorem box5188_14_gram48_run0_eq : (box5188_14_gram0_right.bind (run row5188Orientation.signs 8 0x213042103261321072302130321032612130321032612130321032612130321032612130326121303210)) = box5188_14_gram48_run0 := by decide +kernel

private def box5188_14_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram48_run0.bind (run row5188Orientation.signs 8 0x2130421032613210723021303210326121303210326121303210))).map Grid.toRows)
private def box5188_14_gram48_run8 : Option (Grid 12) := box5188_14_gram48_run8Rows.map Grid.ofRows
private theorem box5188_14_gram48_run8_eq : (box5188_14_gram48_run0.bind (run row5188Orientation.signs 8 0x2130421032613210723021303210326121303210326121303210)) = box5188_14_gram48_run8 := by decide +kernel

private def box5188_14_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram48_run8.bind (run row5188Orientation.signs 5 0x21304210326132107230))).map Grid.toRows)
private def box5188_14_gram48_run16 : Option (Grid 12) := box5188_14_gram48_run16Rows.map Grid.ofRows
private theorem box5188_14_gram48_run16_eq : (box5188_14_gram48_run8.bind (run row5188Orientation.signs 5 0x21304210326132107230)) = box5188_14_gram48_run16 := by decide +kernel

private theorem box5188_14_gram48_run : box5188_14_gram0_right.bind (run row5188Orientation.signs 21 0x213042103261321072302130321032612130321032612130321032612130321032612130326121303210) = box5188_14_gram48_run16 :=
  run_from_eq row5188Orientation.signs 8 13 0x213042103261321072302130321032612130321032612130321032612130321032612130326121303210 box5188_14_gram48_run0_eq (run_from_eq row5188Orientation.signs 8 5 0x2130421032613210723021303210326121303210326121303210 box5188_14_gram48_run8_eq (box5188_14_gram48_run16_eq))

private def box5188_14_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram48_run16 0 0 3 9 (-99840432540582) false).map Grid.toRows)
private def box5188_14_gram48_left : Option (Grid 12) := box5188_14_gram48_leftRows.map Grid.ofRows
private theorem box5188_14_gram48_left_eq : splitChild? row5188Orientation.signs box5188_14_gram48_run16 0 0 3 9 (-99840432540582) false = box5188_14_gram48_left := by decide +kernel

private def box5188_14_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram48_run16 0 0 3 9 (-99840432540582) true).map Grid.toRows)
private def box5188_14_gram48_right : Option (Grid 12) := box5188_14_gram48_rightRows.map Grid.ofRows
private theorem box5188_14_gram48_right_eq : splitChild? row5188Orientation.signs box5188_14_gram48_run16 0 0 3 9 (-99840432540582) true = box5188_14_gram48_right := by decide +kernel

private theorem box5188_14_gram49_run : box5188_14_gram48_left.bind (run row5188Orientation.signs 0 0x0) = box5188_14_gram48_left :=
  run_from_zero row5188Orientation.signs 0 box5188_14_gram48_left

private def box5188_14_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram48_left 0 0 2 9 (158531125408841) false).map Grid.toRows)
private def box5188_14_gram49_left : Option (Grid 12) := box5188_14_gram49_leftRows.map Grid.ofRows
private theorem box5188_14_gram49_left_eq : splitChild? row5188Orientation.signs box5188_14_gram48_left 0 0 2 9 (158531125408841) false = box5188_14_gram49_left := by decide +kernel

private def box5188_14_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram48_left 0 0 2 9 (158531125408841) true).map Grid.toRows)
private def box5188_14_gram49_right : Option (Grid 12) := box5188_14_gram49_rightRows.map Grid.ofRows
private theorem box5188_14_gram49_right_eq : splitChild? row5188Orientation.signs box5188_14_gram48_left 0 0 2 9 (158531125408841) true = box5188_14_gram49_right := by decide +kernel

private def box5188_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram49_left.bind (run row5188Orientation.signs 8 0x61739163726140312130321076934293714343713261962121309163716376933261962193212130321072959163))).map Grid.toRows)
private def box5188_14_gram50_run0 : Option (Grid 12) := box5188_14_gram50_run0Rows.map Grid.ofRows
private theorem box5188_14_gram50_run0_eq : (box5188_14_gram49_left.bind (run row5188Orientation.signs 8 0x61739163726140312130321076934293714343713261962121309163716376933261962193212130321072959163)) = box5188_14_gram50_run0 := by decide +kernel

private def box5188_14_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram50_run0.bind (run row5188Orientation.signs 8 0x617391637261403121303210769342937143437132619621213091637163))).map Grid.toRows)
private def box5188_14_gram50_run8 : Option (Grid 12) := box5188_14_gram50_run8Rows.map Grid.ofRows
private theorem box5188_14_gram50_run8_eq : (box5188_14_gram50_run0.bind (run row5188Orientation.signs 8 0x617391637261403121303210769342937143437132619621213091637163)) = box5188_14_gram50_run8 := by decide +kernel

private def box5188_14_gram50_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram50_run8.bind (run row5188Orientation.signs 7 0x6173916372614031213032107693))).map Grid.toRows)
private def box5188_14_gram50_run16 : Option (Grid 12) := box5188_14_gram50_run16Rows.map Grid.ofRows
private theorem box5188_14_gram50_run16_eq : (box5188_14_gram50_run8.bind (run row5188Orientation.signs 7 0x6173916372614031213032107693)) = box5188_14_gram50_run16 := by decide +kernel

private theorem box5188_14_gram50_run : box5188_14_gram49_left.bind (run row5188Orientation.signs 23 0x61739163726140312130321076934293714343713261962121309163716376933261962193212130321072959163) = box5188_14_gram50_run16 :=
  run_from_eq row5188Orientation.signs 8 15 0x61739163726140312130321076934293714343713261962121309163716376933261962193212130321072959163 box5188_14_gram50_run0_eq (run_from_eq row5188Orientation.signs 8 7 0x617391637261403121303210769342937143437132619621213091637163 box5188_14_gram50_run8_eq (box5188_14_gram50_run16_eq))

private def box5188_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram50_run16 0 0 2 3 (87466036461656) false).map Grid.toRows)
private def box5188_14_gram50_left : Option (Grid 12) := box5188_14_gram50_leftRows.map Grid.ofRows
private theorem box5188_14_gram50_left_eq : splitChild? row5188Orientation.signs box5188_14_gram50_run16 0 0 2 3 (87466036461656) false = box5188_14_gram50_left := by decide +kernel

private def box5188_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram50_run16 0 0 2 3 (87466036461656) true).map Grid.toRows)
private def box5188_14_gram50_right : Option (Grid 12) := box5188_14_gram50_rightRows.map Grid.ofRows
private theorem box5188_14_gram50_right_eq : splitChild? row5188Orientation.signs box5188_14_gram50_run16 0 0 2 3 (87466036461656) true = box5188_14_gram50_right := by decide +kernel

private def box5188_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram50_left.bind (run row5188Orientation.signs 8 0x4295927372439342543232614321423061302130539742936032326140319321432142706130421091632163613260323261403196214321402121304210))).map Grid.toRows)
private def box5188_14_gram51_run0 : Option (Grid 12) := box5188_14_gram51_run0Rows.map Grid.ofRows
private theorem box5188_14_gram51_run0_eq : (box5188_14_gram50_left.bind (run row5188Orientation.signs 8 0x4295927372439342543232614321423061302130539742936032326140319321432142706130421091632163613260323261403196214321402121304210)) = box5188_14_gram51_run0 := by decide +kernel

private def box5188_14_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram51_run0.bind (run row5188Orientation.signs 8 0x42959273724393425432326143214230613021305397429360323261403193214321427061304210916321636132))).map Grid.toRows)
private def box5188_14_gram51_run8 : Option (Grid 12) := box5188_14_gram51_run8Rows.map Grid.ofRows
private theorem box5188_14_gram51_run8_eq : (box5188_14_gram51_run0.bind (run row5188Orientation.signs 8 0x42959273724393425432326143214230613021305397429360323261403193214321427061304210916321636132)) = box5188_14_gram51_run8 := by decide +kernel

private def box5188_14_gram51_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram51_run8.bind (run row5188Orientation.signs 8 0x429592737243934254323261432142306130213053974293603232614031))).map Grid.toRows)
private def box5188_14_gram51_run16 : Option (Grid 12) := box5188_14_gram51_run16Rows.map Grid.ofRows
private theorem box5188_14_gram51_run16_eq : (box5188_14_gram51_run8.bind (run row5188Orientation.signs 8 0x429592737243934254323261432142306130213053974293603232614031)) = box5188_14_gram51_run16 := by decide +kernel

private def box5188_14_gram51_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram51_run16.bind (run row5188Orientation.signs 7 0x4295927372439342543232614321))).map Grid.toRows)
private def box5188_14_gram51_run24 : Option (Grid 12) := box5188_14_gram51_run24Rows.map Grid.ofRows
private theorem box5188_14_gram51_run24_eq : (box5188_14_gram51_run16.bind (run row5188Orientation.signs 7 0x4295927372439342543232614321)) = box5188_14_gram51_run24 := by decide +kernel

private theorem box5188_14_gram51_run : box5188_14_gram50_left.bind (run row5188Orientation.signs 31 0x4295927372439342543232614321423061302130539742936032326140319321432142706130421091632163613260323261403196214321402121304210) = box5188_14_gram51_run24 :=
  run_from_eq row5188Orientation.signs 8 23 0x4295927372439342543232614321423061302130539742936032326140319321432142706130421091632163613260323261403196214321402121304210 box5188_14_gram51_run0_eq (run_from_eq row5188Orientation.signs 8 15 0x42959273724393425432326143214230613021305397429360323261403193214321427061304210916321636132 box5188_14_gram51_run8_eq (run_from_eq row5188Orientation.signs 8 7 0x429592737243934254323261432142306130213053974293603232614031 box5188_14_gram51_run16_eq (box5188_14_gram51_run24_eq)))

def box5188_14_gram51 : Tree 12 := .close 31 0x4295927372439342543232614321423061302130539742936032326140319321432142706130421091632163613260323261403196214321402121304210
private theorem box5188_14_gram51_checked : box5188_14_gram51.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram50_left = true :=
  Tree.checkToFrom_close_eq box5188_14_gram51_run (by decide +kernel)

private def box5188_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram50_right.bind (run row5188Orientation.signs 2 0x32412130))).map Grid.toRows)
private def box5188_14_gram52_run0 : Option (Grid 12) := box5188_14_gram52_run0Rows.map Grid.ofRows
private theorem box5188_14_gram52_run0_eq : (box5188_14_gram50_right.bind (run row5188Orientation.signs 2 0x32412130)) = box5188_14_gram52_run0 := by decide +kernel

private theorem box5188_14_gram52_run : box5188_14_gram50_right.bind (run row5188Orientation.signs 2 0x32412130) = box5188_14_gram52_run0 :=
  box5188_14_gram52_run0_eq

def box5188_14_gram52 : Tree 12 := .close 2 0x32412130
private theorem box5188_14_gram52_checked : box5188_14_gram52.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram50_right = true :=
  Tree.checkToFrom_close_eq box5188_14_gram52_run (by decide +kernel)

def box5188_14_gram50 : Tree 12 := .split 23 0x61739163726140312130321076934293714343713261962121309163716376933261962193212130321072959163 2 3 (87466036461656) box5188_14_gram51 box5188_14_gram52
private theorem box5188_14_gram50_checked : box5188_14_gram50.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram49_left = true :=
  Tree.checkToFrom_split_eq box5188_14_gram50_run box5188_14_gram50_left_eq box5188_14_gram50_right_eq box5188_14_gram51_checked box5188_14_gram52_checked

private def box5188_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram49_right.bind (run row5188Orientation.signs 3 0x603232414293))).map Grid.toRows)
private def box5188_14_gram53_run0 : Option (Grid 12) := box5188_14_gram53_run0Rows.map Grid.ofRows
private theorem box5188_14_gram53_run0_eq : (box5188_14_gram49_right.bind (run row5188Orientation.signs 3 0x603232414293)) = box5188_14_gram53_run0 := by decide +kernel

private theorem box5188_14_gram53_run : box5188_14_gram49_right.bind (run row5188Orientation.signs 3 0x603232414293) = box5188_14_gram53_run0 :=
  box5188_14_gram53_run0_eq

def box5188_14_gram53 : Tree 12 := .close 3 0x603232414293
private theorem box5188_14_gram53_checked : box5188_14_gram53.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram49_right = true :=
  Tree.checkToFrom_close_eq box5188_14_gram53_run (by decide +kernel)

def box5188_14_gram49 : Tree 12 := .split 0 0x0 2 9 (158531125408841) box5188_14_gram50 box5188_14_gram53
private theorem box5188_14_gram49_checked : box5188_14_gram49.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram48_left = true :=
  Tree.checkToFrom_split_eq box5188_14_gram49_run box5188_14_gram49_left_eq box5188_14_gram49_right_eq box5188_14_gram50_checked box5188_14_gram53_checked

private theorem box5188_14_gram54_run : box5188_14_gram48_right.bind (run row5188Orientation.signs 0 0x0) = box5188_14_gram48_right :=
  run_from_zero row5188Orientation.signs 0 box5188_14_gram48_right

private def box5188_14_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram48_right 0 0 2 9 (158531125408841) false).map Grid.toRows)
private def box5188_14_gram54_left : Option (Grid 12) := box5188_14_gram54_leftRows.map Grid.ofRows
private theorem box5188_14_gram54_left_eq : splitChild? row5188Orientation.signs box5188_14_gram48_right 0 0 2 9 (158531125408841) false = box5188_14_gram54_left := by decide +kernel

private def box5188_14_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram48_right 0 0 2 9 (158531125408841) true).map Grid.toRows)
private def box5188_14_gram54_right : Option (Grid 12) := box5188_14_gram54_rightRows.map Grid.ofRows
private theorem box5188_14_gram54_right_eq : splitChild? row5188Orientation.signs box5188_14_gram48_right 0 0 2 9 (158531125408841) true = box5188_14_gram54_right := by decide +kernel

private def box5188_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram54_left.bind (run row5188Orientation.signs 2 0x72954295))).map Grid.toRows)
private def box5188_14_gram55_run0 : Option (Grid 12) := box5188_14_gram55_run0Rows.map Grid.ofRows
private theorem box5188_14_gram55_run0_eq : (box5188_14_gram54_left.bind (run row5188Orientation.signs 2 0x72954295)) = box5188_14_gram55_run0 := by decide +kernel

private theorem box5188_14_gram55_run : box5188_14_gram54_left.bind (run row5188Orientation.signs 2 0x72954295) = box5188_14_gram55_run0 :=
  box5188_14_gram55_run0_eq

private def box5188_14_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram55_run0 0 0 2 3 (87413832829098) false).map Grid.toRows)
private def box5188_14_gram55_left : Option (Grid 12) := box5188_14_gram55_leftRows.map Grid.ofRows
private theorem box5188_14_gram55_left_eq : splitChild? row5188Orientation.signs box5188_14_gram55_run0 0 0 2 3 (87413832829098) false = box5188_14_gram55_left := by decide +kernel

private def box5188_14_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram55_run0 0 0 2 3 (87413832829098) true).map Grid.toRows)
private def box5188_14_gram55_right : Option (Grid 12) := box5188_14_gram55_rightRows.map Grid.ofRows
private theorem box5188_14_gram55_right_eq : splitChild? row5188Orientation.signs box5188_14_gram55_run0 0 0 2 3 (87413832829098) true = box5188_14_gram55_right := by decide +kernel

private def box5188_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram55_left.bind (run row5188Orientation.signs 8 0x729572437542432175404230724354923261403143214021427072406130421021635062603240314321402172302130))).map Grid.toRows)
private def box5188_14_gram56_run0 : Option (Grid 12) := box5188_14_gram56_run0Rows.map Grid.ofRows
private theorem box5188_14_gram56_run0_eq : (box5188_14_gram55_left.bind (run row5188Orientation.signs 8 0x729572437542432175404230724354923261403143214021427072406130421021635062603240314321402172302130)) = box5188_14_gram56_run0 := by decide +kernel

private def box5188_14_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram56_run0.bind (run row5188Orientation.signs 8 0x7295724375424321754042307243549232614031432140214270724061304210))).map Grid.toRows)
private def box5188_14_gram56_run8 : Option (Grid 12) := box5188_14_gram56_run8Rows.map Grid.ofRows
private theorem box5188_14_gram56_run8_eq : (box5188_14_gram56_run0.bind (run row5188Orientation.signs 8 0x7295724375424321754042307243549232614031432140214270724061304210)) = box5188_14_gram56_run8 := by decide +kernel

private def box5188_14_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram56_run8.bind (run row5188Orientation.signs 8 0x72957243754243217540423072435492))).map Grid.toRows)
private def box5188_14_gram56_run16 : Option (Grid 12) := box5188_14_gram56_run16Rows.map Grid.ofRows
private theorem box5188_14_gram56_run16_eq : (box5188_14_gram56_run8.bind (run row5188Orientation.signs 8 0x72957243754243217540423072435492)) = box5188_14_gram56_run16 := by decide +kernel

private theorem box5188_14_gram56_run : box5188_14_gram55_left.bind (run row5188Orientation.signs 24 0x729572437542432175404230724354923261403143214021427072406130421021635062603240314321402172302130) = box5188_14_gram56_run16 :=
  run_from_eq row5188Orientation.signs 8 16 0x729572437542432175404230724354923261403143214021427072406130421021635062603240314321402172302130 box5188_14_gram56_run0_eq (run_from_eq row5188Orientation.signs 8 8 0x7295724375424321754042307243549232614031432140214270724061304210 box5188_14_gram56_run8_eq (box5188_14_gram56_run16_eq))

def box5188_14_gram56 : Tree 12 := .close 24 0x729572437542432175404230724354923261403143214021427072406130421021635062603240314321402172302130
private theorem box5188_14_gram56_checked : box5188_14_gram56.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram55_left = true :=
  Tree.checkToFrom_close_eq box5188_14_gram56_run (by decide +kernel)

private def box5188_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram55_right.bind (run row5188Orientation.signs 2 0x32412130))).map Grid.toRows)
private def box5188_14_gram57_run0 : Option (Grid 12) := box5188_14_gram57_run0Rows.map Grid.ofRows
private theorem box5188_14_gram57_run0_eq : (box5188_14_gram55_right.bind (run row5188Orientation.signs 2 0x32412130)) = box5188_14_gram57_run0 := by decide +kernel

private theorem box5188_14_gram57_run : box5188_14_gram55_right.bind (run row5188Orientation.signs 2 0x32412130) = box5188_14_gram57_run0 :=
  box5188_14_gram57_run0_eq

def box5188_14_gram57 : Tree 12 := .close 2 0x32412130
private theorem box5188_14_gram57_checked : box5188_14_gram57.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram55_right = true :=
  Tree.checkToFrom_close_eq box5188_14_gram57_run (by decide +kernel)

def box5188_14_gram55 : Tree 12 := .split 2 0x72954295 2 3 (87413832829098) box5188_14_gram56 box5188_14_gram57
private theorem box5188_14_gram55_checked : box5188_14_gram55.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram54_left = true :=
  Tree.checkToFrom_split_eq box5188_14_gram55_run box5188_14_gram55_left_eq box5188_14_gram55_right_eq box5188_14_gram56_checked box5188_14_gram57_checked

private def box5188_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram54_right.bind (run row5188Orientation.signs 3 0x603232414295))).map Grid.toRows)
private def box5188_14_gram58_run0 : Option (Grid 12) := box5188_14_gram58_run0Rows.map Grid.ofRows
private theorem box5188_14_gram58_run0_eq : (box5188_14_gram54_right.bind (run row5188Orientation.signs 3 0x603232414295)) = box5188_14_gram58_run0 := by decide +kernel

private theorem box5188_14_gram58_run : box5188_14_gram54_right.bind (run row5188Orientation.signs 3 0x603232414295) = box5188_14_gram58_run0 :=
  box5188_14_gram58_run0_eq

def box5188_14_gram58 : Tree 12 := .close 3 0x603232414295
private theorem box5188_14_gram58_checked : box5188_14_gram58.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram54_right = true :=
  Tree.checkToFrom_close_eq box5188_14_gram58_run (by decide +kernel)

def box5188_14_gram54 : Tree 12 := .split 0 0x0 2 9 (158531125408841) box5188_14_gram55 box5188_14_gram58
private theorem box5188_14_gram54_checked : box5188_14_gram54.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram48_right = true :=
  Tree.checkToFrom_split_eq box5188_14_gram54_run box5188_14_gram54_left_eq box5188_14_gram54_right_eq box5188_14_gram55_checked box5188_14_gram58_checked

def box5188_14_gram48 : Tree 12 := .split 21 0x213042103261321072302130321032612130321032612130321032612130321032612130326121303210 3 9 (-99840432540582) box5188_14_gram49 box5188_14_gram54
theorem box5188_14_gram48_checked : box5188_14_gram48.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box5188_14_gram48_run box5188_14_gram48_left_eq box5188_14_gram48_right_eq box5188_14_gram49_checked box5188_14_gram54_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
