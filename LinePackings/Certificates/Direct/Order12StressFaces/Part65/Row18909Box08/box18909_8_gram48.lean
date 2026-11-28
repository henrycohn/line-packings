module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box08.Bounds

/-! # Gram checks for row 18909 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_8_gram48_run : box18909_8_gram47_left.bind (run row18909Orientation.signs 0 0x0) = box18909_8_gram47_left :=
  run_from_zero row18909Orientation.signs 0 box18909_8_gram47_left

private def box18909_8_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram47_left 0 0 1 9 (52557062044436) false).map Grid.toRows)
private def box18909_8_gram48_left : Option (Grid 12) := box18909_8_gram48_leftRows.map Grid.ofRows
private theorem box18909_8_gram48_left_eq : splitChild? row18909Orientation.signs box18909_8_gram47_left 0 0 1 9 (52557062044436) false = box18909_8_gram48_left := by decide +kernel

private def box18909_8_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram47_left 0 0 1 9 (52557062044436) true).map Grid.toRows)
private def box18909_8_gram48_right : Option (Grid 12) := box18909_8_gram48_rightRows.map Grid.ofRows
private theorem box18909_8_gram48_right_eq : splitChild? row18909Orientation.signs box18909_8_gram47_left 0 0 1 9 (52557062044436) true = box18909_8_gram48_right := by decide +kernel

private def box18909_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram48_left.bind (run row18909Orientation.signs 2 0x61945491))).map Grid.toRows)
private def box18909_8_gram49_run0 : Option (Grid 12) := box18909_8_gram49_run0Rows.map Grid.ofRows
private theorem box18909_8_gram49_run0_eq : (box18909_8_gram48_left.bind (run row18909Orientation.signs 2 0x61945491)) = box18909_8_gram49_run0 := by decide +kernel

private theorem box18909_8_gram49_run : box18909_8_gram48_left.bind (run row18909Orientation.signs 2 0x61945491) = box18909_8_gram49_run0 :=
  box18909_8_gram49_run0_eq

private def box18909_8_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram49_run0 0 0 3 9 (-80182426820811) false).map Grid.toRows)
private def box18909_8_gram49_left : Option (Grid 12) := box18909_8_gram49_leftRows.map Grid.ofRows
private theorem box18909_8_gram49_left_eq : splitChild? row18909Orientation.signs box18909_8_gram49_run0 0 0 3 9 (-80182426820811) false = box18909_8_gram49_left := by decide +kernel

private def box18909_8_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram49_run0 0 0 3 9 (-80182426820811) true).map Grid.toRows)
private def box18909_8_gram49_right : Option (Grid 12) := box18909_8_gram49_rightRows.map Grid.ofRows
private theorem box18909_8_gram49_right_eq : splitChild? row18909Orientation.signs box18909_8_gram49_run0 0 0 3 9 (-80182426820811) true = box18909_8_gram49_right := by decide +kernel

private def box18909_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram49_left.bind (run row18909Orientation.signs 17 0x21303210215321303210725321538541503121303210639775937193215353914391))).map Grid.toRows)
private def box18909_8_gram50_run0 : Option (Grid 12) := box18909_8_gram50_run0Rows.map Grid.ofRows
private theorem box18909_8_gram50_run0_eq : (box18909_8_gram49_left.bind (run row18909Orientation.signs 17 0x21303210215321303210725321538541503121303210639775937193215353914391)) = box18909_8_gram50_run0 := by decide +kernel

private theorem box18909_8_gram50_run : box18909_8_gram49_left.bind (run row18909Orientation.signs 17 0x21303210215321303210725321538541503121303210639775937193215353914391) = box18909_8_gram50_run0 :=
  box18909_8_gram50_run0_eq

private def box18909_8_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram50_run0 0 0 5 9 (12114808718837) false).map Grid.toRows)
private def box18909_8_gram50_left : Option (Grid 12) := box18909_8_gram50_leftRows.map Grid.ofRows
private theorem box18909_8_gram50_left_eq : splitChild? row18909Orientation.signs box18909_8_gram50_run0 0 0 5 9 (12114808718837) false = box18909_8_gram50_left := by decide +kernel

private def box18909_8_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram50_run0 0 0 5 9 (12114808718837) true).map Grid.toRows)
private def box18909_8_gram50_right : Option (Grid 12) := box18909_8_gram50_rightRows.map Grid.ofRows
private theorem box18909_8_gram50_right_eq : splitChild? row18909Orientation.signs box18909_8_gram50_run0 0 0 5 9 (12114808718837) true = box18909_8_gram50_right := by decide +kernel

private def box18909_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram50_left.bind (run row18909Orientation.signs 32 0x3120329898b682b6b296219686956195b9659865b265859461849864b56392639253b56265326591854186318231213032105496b2962196b9a5649563956195819498536453b5626152653221303210b296b9a56593215363928591a97163902130321098532153609285919051503121303210819498539253215354915391))).map Grid.toRows)
private def box18909_8_gram51_run0 : Option (Grid 12) := box18909_8_gram51_run0Rows.map Grid.ofRows
private theorem box18909_8_gram51_run0_eq : (box18909_8_gram50_left.bind (run row18909Orientation.signs 32 0x3120329898b682b6b296219686956195b9659865b265859461849864b56392639253b56265326591854186318231213032105496b2962196b9a5649563956195819498536453b5626152653221303210b296b9a56593215363928591a97163902130321098532153609285919051503121303210819498539253215354915391)) = box18909_8_gram51_run0 := by decide +kernel

private def box18909_8_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram51_run0.bind (run row18909Orientation.signs 32 0x3120329898b682b6b296219686956195b9659865b265859461849864b56392639253b56265326591854186318231213032105496b2962196b9a5649563956195))).map Grid.toRows)
private def box18909_8_gram51_run32 : Option (Grid 12) := box18909_8_gram51_run32Rows.map Grid.ofRows
private theorem box18909_8_gram51_run32_eq : (box18909_8_gram51_run0.bind (run row18909Orientation.signs 32 0x3120329898b682b6b296219686956195b9659865b265859461849864b56392639253b56265326591854186318231213032105496b2962196b9a5649563956195)) = box18909_8_gram51_run32 := by decide +kernel

private theorem box18909_8_gram51_run : box18909_8_gram50_left.bind (run row18909Orientation.signs 64 0x3120329898b682b6b296219686956195b9659865b265859461849864b56392639253b56265326591854186318231213032105496b2962196b9a5649563956195819498536453b5626152653221303210b296b9a56593215363928591a97163902130321098532153609285919051503121303210819498539253215354915391) = box18909_8_gram51_run32 :=
  run_from_eq row18909Orientation.signs 32 32 0x3120329898b682b6b296219686956195b9659865b265859461849864b56392639253b56265326591854186318231213032105496b2962196b9a5649563956195819498536453b5626152653221303210b296b9a56593215363928591a97163902130321098532153609285919051503121303210819498539253215354915391 box18909_8_gram51_run0_eq (box18909_8_gram51_run32_eq)

def box18909_8_gram51 : Tree 12 := .close 64 0x3120329898b682b6b296219686956195b9659865b265859461849864b56392639253b56265326591854186318231213032105496b2962196b9a5649563956195819498536453b5626152653221303210b296b9a56593215363928591a97163902130321098532153609285919051503121303210819498539253215354915391
private theorem box18909_8_gram51_checked : box18909_8_gram51.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram50_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram51_run (by decide +kernel)

private def box18909_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram50_right.bind (run row18909Orientation.signs 29 0xa1957693a9716120a1956052a971a1956593a9716390a1956052a971a195a971a195a971a195a971a195a9717296a17575937293925390513210))).map Grid.toRows)
private def box18909_8_gram52_run0 : Option (Grid 12) := box18909_8_gram52_run0Rows.map Grid.ofRows
private theorem box18909_8_gram52_run0_eq : (box18909_8_gram50_right.bind (run row18909Orientation.signs 29 0xa1957693a9716120a1956052a971a1956593a9716390a1956052a971a195a971a195a971a195a971a195a9717296a17575937293925390513210)) = box18909_8_gram52_run0 := by decide +kernel

private theorem box18909_8_gram52_run : box18909_8_gram50_right.bind (run row18909Orientation.signs 29 0xa1957693a9716120a1956052a971a1956593a9716390a1956052a971a195a971a195a971a195a971a195a9717296a17575937293925390513210) = box18909_8_gram52_run0 :=
  box18909_8_gram52_run0_eq

private def box18909_8_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram52_run0 0 0 1 9 (37394048221264) false).map Grid.toRows)
private def box18909_8_gram52_left : Option (Grid 12) := box18909_8_gram52_leftRows.map Grid.ofRows
private theorem box18909_8_gram52_left_eq : splitChild? row18909Orientation.signs box18909_8_gram52_run0 0 0 1 9 (37394048221264) false = box18909_8_gram52_left := by decide +kernel

private def box18909_8_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram52_run0 0 0 1 9 (37394048221264) true).map Grid.toRows)
private def box18909_8_gram52_right : Option (Grid 12) := box18909_8_gram52_rightRows.map Grid.ofRows
private theorem box18909_8_gram52_right_eq : splitChild? row18909Orientation.signs box18909_8_gram52_run0 0 0 1 9 (37394048221264) true = box18909_8_gram52_right := by decide +kernel

private def box18909_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram52_left.bind (run row18909Orientation.signs 32 0x6183813282312130321086baa6b8a8b682962196a895a6958695639561958594985392536532a69165916391a971854163909840213032102196a195619471939253814361727691549153914391a97190519031))).map Grid.toRows)
private def box18909_8_gram53_run0 : Option (Grid 12) := box18909_8_gram53_run0Rows.map Grid.ofRows
private theorem box18909_8_gram53_run0_eq : (box18909_8_gram52_left.bind (run row18909Orientation.signs 32 0x6183813282312130321086baa6b8a8b682962196a895a6958695639561958594985392536532a69165916391a971854163909840213032102196a195619471939253814361727691549153914391a97190519031)) = box18909_8_gram53_run0 := by decide +kernel

private def box18909_8_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram53_run0.bind (run row18909Orientation.signs 10 0x6183813282312130321086baa6b8a8b682962196))).map Grid.toRows)
private def box18909_8_gram53_run32 : Option (Grid 12) := box18909_8_gram53_run32Rows.map Grid.ofRows
private theorem box18909_8_gram53_run32_eq : (box18909_8_gram53_run0.bind (run row18909Orientation.signs 10 0x6183813282312130321086baa6b8a8b682962196)) = box18909_8_gram53_run32 := by decide +kernel

private theorem box18909_8_gram53_run : box18909_8_gram52_left.bind (run row18909Orientation.signs 42 0x6183813282312130321086baa6b8a8b682962196a895a6958695639561958594985392536532a69165916391a971854163909840213032102196a195619471939253814361727691549153914391a97190519031) = box18909_8_gram53_run32 :=
  run_from_eq row18909Orientation.signs 32 10 0x6183813282312130321086baa6b8a8b682962196a895a6958695639561958594985392536532a69165916391a971854163909840213032102196a195619471939253814361727691549153914391a97190519031 box18909_8_gram53_run0_eq (box18909_8_gram53_run32_eq)

def box18909_8_gram53 : Tree 12 := .close 42 0x6183813282312130321086baa6b8a8b682962196a895a6958695639561958594985392536532a69165916391a971854163909840213032102196a195619471939253814361727691549153914391a97190519031
private theorem box18909_8_gram53_checked : box18909_8_gram53.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram52_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram53_run (by decide +kernel)

private def box18909_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram52_right.bind (run row18909Orientation.signs 22 0x3120219661946493925363926172769143914351213061203210729672937193925321536092549153919031))).map Grid.toRows)
private def box18909_8_gram54_run0 : Option (Grid 12) := box18909_8_gram54_run0Rows.map Grid.ofRows
private theorem box18909_8_gram54_run0_eq : (box18909_8_gram52_right.bind (run row18909Orientation.signs 22 0x3120219661946493925363926172769143914351213061203210729672937193925321536092549153919031)) = box18909_8_gram54_run0 := by decide +kernel

private theorem box18909_8_gram54_run : box18909_8_gram52_right.bind (run row18909Orientation.signs 22 0x3120219661946493925363926172769143914351213061203210729672937193925321536092549153919031) = box18909_8_gram54_run0 :=
  box18909_8_gram54_run0_eq

def box18909_8_gram54 : Tree 12 := .close 22 0x3120219661946493925363926172769143914351213061203210729672937193925321536092549153919031
private theorem box18909_8_gram54_checked : box18909_8_gram54.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram52_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram54_run (by decide +kernel)

def box18909_8_gram52 : Tree 12 := .split 29 0xa1957693a9716120a1956052a971a1956593a9716390a1956052a971a195a971a195a971a195a971a195a9717296a17575937293925390513210 1 9 (37394048221264) box18909_8_gram53 box18909_8_gram54
private theorem box18909_8_gram52_checked : box18909_8_gram52.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram50_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram52_run box18909_8_gram52_left_eq box18909_8_gram52_right_eq box18909_8_gram53_checked box18909_8_gram54_checked

def box18909_8_gram50 : Tree 12 := .split 17 0x21303210215321303210725321538541503121303210639775937193215353914391 5 9 (12114808718837) box18909_8_gram51 box18909_8_gram52
private theorem box18909_8_gram50_checked : box18909_8_gram50.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram49_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram50_run box18909_8_gram50_left_eq box18909_8_gram50_right_eq box18909_8_gram51_checked box18909_8_gram52_checked

private def box18909_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram49_right.bind (run row18909Orientation.signs 4 0x2130321021535391))).map Grid.toRows)
private def box18909_8_gram55_run0 : Option (Grid 12) := box18909_8_gram55_run0Rows.map Grid.ofRows
private theorem box18909_8_gram55_run0_eq : (box18909_8_gram49_right.bind (run row18909Orientation.signs 4 0x2130321021535391)) = box18909_8_gram55_run0 := by decide +kernel

private theorem box18909_8_gram55_run : box18909_8_gram49_right.bind (run row18909Orientation.signs 4 0x2130321021535391) = box18909_8_gram55_run0 :=
  box18909_8_gram55_run0_eq

private def box18909_8_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram55_run0 0 0 5 9 (12114808718837) false).map Grid.toRows)
private def box18909_8_gram55_left : Option (Grid 12) := box18909_8_gram55_leftRows.map Grid.ofRows
private theorem box18909_8_gram55_left_eq : splitChild? row18909Orientation.signs box18909_8_gram55_run0 0 0 5 9 (12114808718837) false = box18909_8_gram55_left := by decide +kernel

private def box18909_8_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram55_run0 0 0 5 9 (12114808718837) true).map Grid.toRows)
private def box18909_8_gram55_right : Option (Grid 12) := box18909_8_gram55_rightRows.map Grid.ofRows
private theorem box18909_8_gram55_right_eq : splitChild? row18909Orientation.signs box18909_8_gram55_run0 0 0 5 9 (12114808718837) true = box18909_8_gram55_right := by decide +kernel

private def box18909_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram55_left.bind (run row18909Orientation.signs 32 0x6172769121303210729692537253215361727691213032102153617276912130321072532153617276912130321072967693619321536392639060927593925353919051))).map Grid.toRows)
private def box18909_8_gram56_run0 : Option (Grid 12) := box18909_8_gram56_run0Rows.map Grid.ofRows
private theorem box18909_8_gram56_run0_eq : (box18909_8_gram55_left.bind (run row18909Orientation.signs 32 0x6172769121303210729692537253215361727691213032102153617276912130321072532153617276912130321072967693619321536392639060927593925353919051)) = box18909_8_gram56_run0 := by decide +kernel

private def box18909_8_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram56_run0.bind (run row18909Orientation.signs 2 0x61727691))).map Grid.toRows)
private def box18909_8_gram56_run32 : Option (Grid 12) := box18909_8_gram56_run32Rows.map Grid.ofRows
private theorem box18909_8_gram56_run32_eq : (box18909_8_gram56_run0.bind (run row18909Orientation.signs 2 0x61727691)) = box18909_8_gram56_run32 := by decide +kernel

private theorem box18909_8_gram56_run : box18909_8_gram55_left.bind (run row18909Orientation.signs 34 0x6172769121303210729692537253215361727691213032102153617276912130321072532153617276912130321072967693619321536392639060927593925353919051) = box18909_8_gram56_run32 :=
  run_from_eq row18909Orientation.signs 32 2 0x6172769121303210729692537253215361727691213032102153617276912130321072532153617276912130321072967693619321536392639060927593925353919051 box18909_8_gram56_run0_eq (box18909_8_gram56_run32_eq)

private def box18909_8_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram56_run32 0 0 1 9 (37394048221264) false).map Grid.toRows)
private def box18909_8_gram56_left : Option (Grid 12) := box18909_8_gram56_leftRows.map Grid.ofRows
private theorem box18909_8_gram56_left_eq : splitChild? row18909Orientation.signs box18909_8_gram56_run32 0 0 1 9 (37394048221264) false = box18909_8_gram56_left := by decide +kernel

private def box18909_8_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram56_run32 0 0 1 9 (37394048221264) true).map Grid.toRows)
private def box18909_8_gram56_right : Option (Grid 12) := box18909_8_gram56_rightRows.map Grid.ofRows
private theorem box18909_8_gram56_right_eq : splitChild? row18909Orientation.signs box18909_8_gram56_run32 0 0 1 9 (37394048221264) true = box18909_8_gram56_right := by decide +kernel

private def box18909_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram56_left.bind (run row18909Orientation.signs 32 0x3120329882962196986592536532854186318231984032102196639561958675859481948793985365327691659140518541503198402130321021966194814361727691759154915391439172919031))).map Grid.toRows)
private def box18909_8_gram57_run0 : Option (Grid 12) := box18909_8_gram57_run0Rows.map Grid.ofRows
private theorem box18909_8_gram57_run0_eq : (box18909_8_gram56_left.bind (run row18909Orientation.signs 32 0x3120329882962196986592536532854186318231984032102196639561958675859481948793985365327691659140518541503198402130321021966194814361727691759154915391439172919031)) = box18909_8_gram57_run0 := by decide +kernel

private def box18909_8_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram57_run0.bind (run row18909Orientation.signs 8 0x31203298829621969865925365328541))).map Grid.toRows)
private def box18909_8_gram57_run32 : Option (Grid 12) := box18909_8_gram57_run32Rows.map Grid.ofRows
private theorem box18909_8_gram57_run32_eq : (box18909_8_gram57_run0.bind (run row18909Orientation.signs 8 0x31203298829621969865925365328541)) = box18909_8_gram57_run32 := by decide +kernel

private theorem box18909_8_gram57_run : box18909_8_gram56_left.bind (run row18909Orientation.signs 40 0x3120329882962196986592536532854186318231984032102196639561958675859481948793985365327691659140518541503198402130321021966194814361727691759154915391439172919031) = box18909_8_gram57_run32 :=
  run_from_eq row18909Orientation.signs 32 8 0x3120329882962196986592536532854186318231984032102196639561958675859481948793985365327691659140518541503198402130321021966194814361727691759154915391439172919031 box18909_8_gram57_run0_eq (box18909_8_gram57_run32_eq)

def box18909_8_gram57 : Tree 12 := .close 40 0x3120329882962196986592536532854186318231984032102196639561958675859481948793985365327691659140518541503198402130321021966194814361727691759154915391439172919031
private theorem box18909_8_gram57_checked : box18909_8_gram57.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram56_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram57_run (by decide +kernel)

private def box18909_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram56_right.bind (run row18909Orientation.signs 11 0x31202196619561946453635265326591549153913210))).map Grid.toRows)
private def box18909_8_gram58_run0 : Option (Grid 12) := box18909_8_gram58_run0Rows.map Grid.ofRows
private theorem box18909_8_gram58_run0_eq : (box18909_8_gram56_right.bind (run row18909Orientation.signs 11 0x31202196619561946453635265326591549153913210)) = box18909_8_gram58_run0 := by decide +kernel

private theorem box18909_8_gram58_run : box18909_8_gram56_right.bind (run row18909Orientation.signs 11 0x31202196619561946453635265326591549153913210) = box18909_8_gram58_run0 :=
  box18909_8_gram58_run0_eq

def box18909_8_gram58 : Tree 12 := .close 11 0x31202196619561946453635265326591549153913210
private theorem box18909_8_gram58_checked : box18909_8_gram58.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram56_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram58_run (by decide +kernel)

def box18909_8_gram56 : Tree 12 := .split 34 0x6172769121303210729692537253215361727691213032102153617276912130321072532153617276912130321072967693619321536392639060927593925353919051 1 9 (37394048221264) box18909_8_gram57 box18909_8_gram58
private theorem box18909_8_gram56_checked : box18909_8_gram56.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram55_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram56_run box18909_8_gram56_left_eq box18909_8_gram56_right_eq box18909_8_gram57_checked box18909_8_gram58_checked

private def box18909_8_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram55_right.bind (run row18909Orientation.signs 25 0x6591617276916172769172967693619392537253215363926390213032109253215360922130321075939253215353919051))).map Grid.toRows)
private def box18909_8_gram59_run0 : Option (Grid 12) := box18909_8_gram59_run0Rows.map Grid.ofRows
private theorem box18909_8_gram59_run0_eq : (box18909_8_gram55_right.bind (run row18909Orientation.signs 25 0x6591617276916172769172967693619392537253215363926390213032109253215360922130321075939253215353919051)) = box18909_8_gram59_run0 := by decide +kernel

private theorem box18909_8_gram59_run : box18909_8_gram55_right.bind (run row18909Orientation.signs 25 0x6591617276916172769172967693619392537253215363926390213032109253215360922130321075939253215353919051) = box18909_8_gram59_run0 :=
  box18909_8_gram59_run0_eq

private def box18909_8_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram59_run0 0 0 1 9 (37394048221264) false).map Grid.toRows)
private def box18909_8_gram59_left : Option (Grid 12) := box18909_8_gram59_leftRows.map Grid.ofRows
private theorem box18909_8_gram59_left_eq : splitChild? row18909Orientation.signs box18909_8_gram59_run0 0 0 1 9 (37394048221264) false = box18909_8_gram59_left := by decide +kernel

private def box18909_8_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram59_run0 0 0 1 9 (37394048221264) true).map Grid.toRows)
private def box18909_8_gram59_right : Option (Grid 12) := box18909_8_gram59_rightRows.map Grid.ofRows
private theorem box18909_8_gram59_right_eq : splitChild? row18909Orientation.signs box18909_8_gram59_run0 0 0 1 9 (37394048221264) true = box18909_8_gram59_right := by decide +kernel

private def box18909_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram59_left.bind (run row18909Orientation.signs 32 0x21baa2b8b298b198b2968296b986a895869598658594b1838143b34265325432a971a25192514251854186318231432186509840854021303210b29642962196b9a564956395a195819498539253617265326032769164917291a97190514051854150315021213032106395a195a97561947593719392532153814361726532769175915491539143917291))).map Grid.toRows)
private def box18909_8_gram60_run0 : Option (Grid 12) := box18909_8_gram60_run0Rows.map Grid.ofRows
private theorem box18909_8_gram60_run0_eq : (box18909_8_gram59_left.bind (run row18909Orientation.signs 32 0x21baa2b8b298b198b2968296b986a895869598658594b1838143b34265325432a971a25192514251854186318231432186509840854021303210b29642962196b9a564956395a195819498539253617265326032769164917291a97190514051854150315021213032106395a195a97561947593719392532153814361726532769175915491539143917291)) = box18909_8_gram60_run0 := by decide +kernel

private def box18909_8_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram60_run0.bind (run row18909Orientation.signs 32 0x21baa2b8b298b198b2968296b986a895869598658594b1838143b34265325432a971a25192514251854186318231432186509840854021303210b29642962196b9a564956395a19581949853))).map Grid.toRows)
private def box18909_8_gram60_run32 : Option (Grid 12) := box18909_8_gram60_run32Rows.map Grid.ofRows
private theorem box18909_8_gram60_run32_eq : (box18909_8_gram60_run0.bind (run row18909Orientation.signs 32 0x21baa2b8b298b198b2968296b986a895869598658594b1838143b34265325432a971a25192514251854186318231432186509840854021303210b29642962196b9a564956395a19581949853)) = box18909_8_gram60_run32 := by decide +kernel

private def box18909_8_gram60_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram60_run32.bind (run row18909Orientation.signs 6 0x21baa2b8b298b198b2968296))).map Grid.toRows)
private def box18909_8_gram60_run64 : Option (Grid 12) := box18909_8_gram60_run64Rows.map Grid.ofRows
private theorem box18909_8_gram60_run64_eq : (box18909_8_gram60_run32.bind (run row18909Orientation.signs 6 0x21baa2b8b298b198b2968296)) = box18909_8_gram60_run64 := by decide +kernel

private theorem box18909_8_gram60_run : box18909_8_gram59_left.bind (run row18909Orientation.signs 70 0x21baa2b8b298b198b2968296b986a895869598658594b1838143b34265325432a971a25192514251854186318231432186509840854021303210b29642962196b9a564956395a195819498539253617265326032769164917291a97190514051854150315021213032106395a195a97561947593719392532153814361726532769175915491539143917291) = box18909_8_gram60_run64 :=
  run_from_eq row18909Orientation.signs 32 38 0x21baa2b8b298b198b2968296b986a895869598658594b1838143b34265325432a971a25192514251854186318231432186509840854021303210b29642962196b9a564956395a195819498539253617265326032769164917291a97190514051854150315021213032106395a195a97561947593719392532153814361726532769175915491539143917291 box18909_8_gram60_run0_eq (run_from_eq row18909Orientation.signs 32 6 0x21baa2b8b298b198b2968296b986a895869598658594b1838143b34265325432a971a25192514251854186318231432186509840854021303210b29642962196b9a564956395a19581949853 box18909_8_gram60_run32_eq (box18909_8_gram60_run64_eq))

def box18909_8_gram60 : Tree 12 := .close 70 0x21baa2b8b298b198b2968296b986a895869598658594b1838143b34265325432a971a25192514251854186318231432186509840854021303210b29642962196b9a564956395a195819498539253617265326032769164917291a97190514051854150315021213032106395a195a97561947593719392532153814361726532769175915491539143917291
private theorem box18909_8_gram60_checked : box18909_8_gram60.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram59_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram60_run (by decide +kernel)

private def box18909_8_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram59_right.bind (run row18909Orientation.signs 8 0x31202196619561946453653254914391))).map Grid.toRows)
private def box18909_8_gram61_run0 : Option (Grid 12) := box18909_8_gram61_run0Rows.map Grid.ofRows
private theorem box18909_8_gram61_run0_eq : (box18909_8_gram59_right.bind (run row18909Orientation.signs 8 0x31202196619561946453653254914391)) = box18909_8_gram61_run0 := by decide +kernel

private theorem box18909_8_gram61_run : box18909_8_gram59_right.bind (run row18909Orientation.signs 8 0x31202196619561946453653254914391) = box18909_8_gram61_run0 :=
  box18909_8_gram61_run0_eq

def box18909_8_gram61 : Tree 12 := .close 8 0x31202196619561946453653254914391
private theorem box18909_8_gram61_checked : box18909_8_gram61.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram59_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram61_run (by decide +kernel)

def box18909_8_gram59 : Tree 12 := .split 25 0x6591617276916172769172967693619392537253215363926390213032109253215360922130321075939253215353919051 1 9 (37394048221264) box18909_8_gram60 box18909_8_gram61
private theorem box18909_8_gram59_checked : box18909_8_gram59.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram55_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram59_run box18909_8_gram59_left_eq box18909_8_gram59_right_eq box18909_8_gram60_checked box18909_8_gram61_checked

def box18909_8_gram55 : Tree 12 := .split 4 0x2130321021535391 5 9 (12114808718837) box18909_8_gram56 box18909_8_gram59
private theorem box18909_8_gram55_checked : box18909_8_gram55.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram49_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram55_run box18909_8_gram55_left_eq box18909_8_gram55_right_eq box18909_8_gram56_checked box18909_8_gram59_checked

def box18909_8_gram49 : Tree 12 := .split 2 0x61945491 3 9 (-80182426820811) box18909_8_gram50 box18909_8_gram55
private theorem box18909_8_gram49_checked : box18909_8_gram49.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram48_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram49_run box18909_8_gram49_left_eq box18909_8_gram49_right_eq box18909_8_gram50_checked box18909_8_gram55_checked

private def box18909_8_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram48_right.bind (run row18909Orientation.signs 13 0x9253213032102153213032102130321021534351503154915391))).map Grid.toRows)
private def box18909_8_gram62_run0 : Option (Grid 12) := box18909_8_gram62_run0Rows.map Grid.ofRows
private theorem box18909_8_gram62_run0_eq : (box18909_8_gram48_right.bind (run row18909Orientation.signs 13 0x9253213032102153213032102130321021534351503154915391)) = box18909_8_gram62_run0 := by decide +kernel

private theorem box18909_8_gram62_run : box18909_8_gram48_right.bind (run row18909Orientation.signs 13 0x9253213032102153213032102130321021534351503154915391) = box18909_8_gram62_run0 :=
  box18909_8_gram62_run0_eq

private def box18909_8_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram62_run0 0 0 3 9 (-80182426820811) false).map Grid.toRows)
private def box18909_8_gram62_left : Option (Grid 12) := box18909_8_gram62_leftRows.map Grid.ofRows
private theorem box18909_8_gram62_left_eq : splitChild? row18909Orientation.signs box18909_8_gram62_run0 0 0 3 9 (-80182426820811) false = box18909_8_gram62_left := by decide +kernel

private def box18909_8_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram62_run0 0 0 3 9 (-80182426820811) true).map Grid.toRows)
private def box18909_8_gram62_right : Option (Grid 12) := box18909_8_gram62_rightRows.map Grid.ofRows
private theorem box18909_8_gram62_right_eq : splitChild? row18909Orientation.signs box18909_8_gram62_run0 0 0 3 9 (-80182426820811) true = box18909_8_gram62_right := by decide +kernel

private def box18909_8_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram62_left.bind (run row18909Orientation.signs 15 0x653263916594619464936392543163909253609253914391905195319031))).map Grid.toRows)
private def box18909_8_gram63_run0 : Option (Grid 12) := box18909_8_gram63_run0Rows.map Grid.ofRows
private theorem box18909_8_gram63_run0_eq : (box18909_8_gram62_left.bind (run row18909Orientation.signs 15 0x653263916594619464936392543163909253609253914391905195319031)) = box18909_8_gram63_run0 := by decide +kernel

private theorem box18909_8_gram63_run : box18909_8_gram62_left.bind (run row18909Orientation.signs 15 0x653263916594619464936392543163909253609253914391905195319031) = box18909_8_gram63_run0 :=
  box18909_8_gram63_run0_eq

def box18909_8_gram63 : Tree 12 := .close 15 0x653263916594619464936392543163909253609253914391905195319031
private theorem box18909_8_gram63_checked : box18909_8_gram63.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram62_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram63_run (by decide +kernel)

private def box18909_8_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram62_right.bind (run row18909Orientation.signs 21 0x106363526152605265326591639161946593649361936392639032109253215360924391903121303210))).map Grid.toRows)
private def box18909_8_gram64_run0 : Option (Grid 12) := box18909_8_gram64_run0Rows.map Grid.ofRows
private theorem box18909_8_gram64_run0_eq : (box18909_8_gram62_right.bind (run row18909Orientation.signs 21 0x106363526152605265326591639161946593649361936392639032109253215360924391903121303210)) = box18909_8_gram64_run0 := by decide +kernel

private theorem box18909_8_gram64_run : box18909_8_gram62_right.bind (run row18909Orientation.signs 21 0x106363526152605265326591639161946593649361936392639032109253215360924391903121303210) = box18909_8_gram64_run0 :=
  box18909_8_gram64_run0_eq

def box18909_8_gram64 : Tree 12 := .close 21 0x106363526152605265326591639161946593649361936392639032109253215360924391903121303210
private theorem box18909_8_gram64_checked : box18909_8_gram64.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram62_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram64_run (by decide +kernel)

def box18909_8_gram62 : Tree 12 := .split 13 0x9253213032102153213032102130321021534351503154915391 3 9 (-80182426820811) box18909_8_gram63 box18909_8_gram64
private theorem box18909_8_gram62_checked : box18909_8_gram62.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram48_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram62_run box18909_8_gram62_left_eq box18909_8_gram62_right_eq box18909_8_gram63_checked box18909_8_gram64_checked

def box18909_8_gram48 : Tree 12 := .split 0 0x0 1 9 (52557062044436) box18909_8_gram49 box18909_8_gram62
theorem box18909_8_gram48_checked : box18909_8_gram48.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram47_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram48_run box18909_8_gram48_left_eq box18909_8_gram48_right_eq box18909_8_gram49_checked box18909_8_gram62_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
