module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box12.Bounds

/-! # Gram checks for row 18909 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_12_gram50_run : box18909_12_gram49_left.bind (run row18909Orientation.signs 0 0x0) = box18909_12_gram49_left :=
  run_from_zero row18909Orientation.signs 0 box18909_12_gram49_left

private def box18909_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram49_left 0 0 1 9 (55829898340168) false).map Grid.toRows)
private def box18909_12_gram50_left : Option (Grid 12) := box18909_12_gram50_leftRows.map Grid.ofRows
private theorem box18909_12_gram50_left_eq : splitChild? row18909Orientation.signs box18909_12_gram49_left 0 0 1 9 (55829898340168) false = box18909_12_gram50_left := by decide +kernel

private def box18909_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram49_left 0 0 1 9 (55829898340168) true).map Grid.toRows)
private def box18909_12_gram50_right : Option (Grid 12) := box18909_12_gram50_rightRows.map Grid.ofRows
private theorem box18909_12_gram50_right_eq : splitChild? row18909Orientation.signs box18909_12_gram49_left 0 0 1 9 (55829898340168) true = box18909_12_gram50_right := by decide +kernel

private def box18909_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram50_left.bind (run row18909Orientation.signs 1 0x6194))).map Grid.toRows)
private def box18909_12_gram51_run0 : Option (Grid 12) := box18909_12_gram51_run0Rows.map Grid.ofRows
private theorem box18909_12_gram51_run0_eq : (box18909_12_gram50_left.bind (run row18909Orientation.signs 1 0x6194)) = box18909_12_gram51_run0 := by decide +kernel

private theorem box18909_12_gram51_run : box18909_12_gram50_left.bind (run row18909Orientation.signs 1 0x6194) = box18909_12_gram51_run0 :=
  box18909_12_gram51_run0_eq

private def box18909_12_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram51_run0 0 0 3 9 (-82729904972449) false).map Grid.toRows)
private def box18909_12_gram51_left : Option (Grid 12) := box18909_12_gram51_leftRows.map Grid.ofRows
private theorem box18909_12_gram51_left_eq : splitChild? row18909Orientation.signs box18909_12_gram51_run0 0 0 3 9 (-82729904972449) false = box18909_12_gram51_left := by decide +kernel

private def box18909_12_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram51_run0 0 0 3 9 (-82729904972449) true).map Grid.toRows)
private def box18909_12_gram51_right : Option (Grid 12) := box18909_12_gram51_rightRows.map Grid.ofRows
private theorem box18909_12_gram51_right_eq : splitChild? row18909Orientation.signs box18909_12_gram51_run0 0 0 3 9 (-82729904972449) true = box18909_12_gram51_right := by decide +kernel

private def box18909_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram51_left.bind (run row18909Orientation.signs 7 0x7591503163977193539143919031))).map Grid.toRows)
private def box18909_12_gram52_run0 : Option (Grid 12) := box18909_12_gram52_run0Rows.map Grid.ofRows
private theorem box18909_12_gram52_run0_eq : (box18909_12_gram51_left.bind (run row18909Orientation.signs 7 0x7591503163977193539143919031)) = box18909_12_gram52_run0 := by decide +kernel

private theorem box18909_12_gram52_run : box18909_12_gram51_left.bind (run row18909Orientation.signs 7 0x7591503163977193539143919031) = box18909_12_gram52_run0 :=
  box18909_12_gram52_run0_eq

private def box18909_12_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram52_run0 0 0 5 9 (16189681705828) false).map Grid.toRows)
private def box18909_12_gram52_left : Option (Grid 12) := box18909_12_gram52_leftRows.map Grid.ofRows
private theorem box18909_12_gram52_left_eq : splitChild? row18909Orientation.signs box18909_12_gram52_run0 0 0 5 9 (16189681705828) false = box18909_12_gram52_left := by decide +kernel

private def box18909_12_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram52_run0 0 0 5 9 (16189681705828) true).map Grid.toRows)
private def box18909_12_gram52_right : Option (Grid 12) := box18909_12_gram52_rightRows.map Grid.ofRows
private theorem box18909_12_gram52_right_eq : splitChild? row18909Orientation.signs box18909_12_gram52_run0 0 0 5 9 (16189681705828) true = box18909_12_gram52_right := by decide +kernel

private def box18909_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram52_left.bind (run row18909Orientation.signs 32 0x95838563865385326532859165918231321085b982b6b296219686956395b9659865b265859461849253b562653285913210b598b2962196b9868695649581959865859461849853925365328541321054962196869564956195859498536453925365328541213032102196639561956532321065936193215363926390213092536092321092532153213032102153814343519051503121303210215354915391))).map Grid.toRows)
private def box18909_12_gram53_run0 : Option (Grid 12) := box18909_12_gram53_run0Rows.map Grid.ofRows
private theorem box18909_12_gram53_run0_eq : (box18909_12_gram52_left.bind (run row18909Orientation.signs 32 0x95838563865385326532859165918231321085b982b6b296219686956395b9659865b265859461849253b562653285913210b598b2962196b9868695649581959865859461849853925365328541321054962196869564956195859498536453925365328541213032102196639561956532321065936193215363926390213092536092321092532153213032102153814343519051503121303210215354915391)) = box18909_12_gram53_run0 := by decide +kernel

private def box18909_12_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram53_run0.bind (run row18909Orientation.signs 32 0x95838563865385326532859165918231321085b982b6b296219686956395b9659865b265859461849253b562653285913210b598b2962196b98686956495819598658594618498539253653285413210549621968695649561958594985364539253))).map Grid.toRows)
private def box18909_12_gram53_run32 : Option (Grid 12) := box18909_12_gram53_run32Rows.map Grid.ofRows
private theorem box18909_12_gram53_run32_eq : (box18909_12_gram53_run0.bind (run row18909Orientation.signs 32 0x95838563865385326532859165918231321085b982b6b296219686956395b9659865b265859461849253b562653285913210b598b2962196b98686956495819598658594618498539253653285413210549621968695649561958594985364539253)) = box18909_12_gram53_run32 := by decide +kernel

private def box18909_12_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram53_run32.bind (run row18909Orientation.signs 17 0x95838563865385326532859165918231321085b982b6b296219686956395b9659865))).map Grid.toRows)
private def box18909_12_gram53_run64 : Option (Grid 12) := box18909_12_gram53_run64Rows.map Grid.ofRows
private theorem box18909_12_gram53_run64_eq : (box18909_12_gram53_run32.bind (run row18909Orientation.signs 17 0x95838563865385326532859165918231321085b982b6b296219686956395b9659865)) = box18909_12_gram53_run64 := by decide +kernel

private theorem box18909_12_gram53_run : box18909_12_gram52_left.bind (run row18909Orientation.signs 81 0x95838563865385326532859165918231321085b982b6b296219686956395b9659865b265859461849253b562653285913210b598b2962196b9868695649581959865859461849853925365328541321054962196869564956195859498536453925365328541213032102196639561956532321065936193215363926390213092536092321092532153213032102153814343519051503121303210215354915391) = box18909_12_gram53_run64 :=
  run_from_eq row18909Orientation.signs 32 49 0x95838563865385326532859165918231321085b982b6b296219686956395b9659865b265859461849253b562653285913210b598b2962196b9868695649581959865859461849853925365328541321054962196869564956195859498536453925365328541213032102196639561956532321065936193215363926390213092536092321092532153213032102153814343519051503121303210215354915391 box18909_12_gram53_run0_eq (run_from_eq row18909Orientation.signs 32 17 0x95838563865385326532859165918231321085b982b6b296219686956395b9659865b265859461849253b562653285913210b598b2962196b98686956495819598658594618498539253653285413210549621968695649561958594985364539253 box18909_12_gram53_run32_eq (box18909_12_gram53_run64_eq))

def box18909_12_gram53 : Tree 12 := .close 81 0x95838563865385326532859165918231321085b982b6b296219686956395b9659865b265859461849253b562653285913210b598b2962196b9868695649581959865859461849853925365328541321054962196869564956195859498536453925365328541213032102196639561956532321065936193215363926390213092536092321092532153213032102153814343519051503121303210215354915391
private theorem box18909_12_gram53_checked : box18909_12_gram53.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram52_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram53_run (by decide +kernel)

private def box18909_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram52_right.bind (run row18909Orientation.signs 22 0xa1956052a971a195a971a195a971a195a971a195a971a195a971a195a97121303210a195a975759321539051))).map Grid.toRows)
private def box18909_12_gram54_run0 : Option (Grid 12) := box18909_12_gram54_run0Rows.map Grid.ofRows
private theorem box18909_12_gram54_run0_eq : (box18909_12_gram52_right.bind (run row18909Orientation.signs 22 0xa1956052a971a195a971a195a971a195a971a195a971a195a971a195a97121303210a195a975759321539051)) = box18909_12_gram54_run0 := by decide +kernel

private theorem box18909_12_gram54_run : box18909_12_gram52_right.bind (run row18909Orientation.signs 22 0xa1956052a971a195a971a195a971a195a971a195a971a195a971a195a97121303210a195a975759321539051) = box18909_12_gram54_run0 :=
  box18909_12_gram54_run0_eq

private def box18909_12_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram54_run0 0 0 1 9 (41209029912313) false).map Grid.toRows)
private def box18909_12_gram54_left : Option (Grid 12) := box18909_12_gram54_leftRows.map Grid.ofRows
private theorem box18909_12_gram54_left_eq : splitChild? row18909Orientation.signs box18909_12_gram54_run0 0 0 1 9 (41209029912313) false = box18909_12_gram54_left := by decide +kernel

private def box18909_12_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram54_run0 0 0 1 9 (41209029912313) true).map Grid.toRows)
private def box18909_12_gram54_right : Option (Grid 12) := box18909_12_gram54_rightRows.map Grid.ofRows
private theorem box18909_12_gram54_right_eq : splitChild? row18909Orientation.signs box18909_12_gram54_run0 0 0 1 9 (41209029912313) true = box18909_12_gram54_right := by decide +kernel

private def box18909_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram54_left.bind (run row18909Orientation.signs 32 0xa6b8a8b6a8958695986598536532a6918591a971a671321086ba85a981a9a8b62196a8958695a195619598658594985392536532a691a971a671854186312130321021966395a1956195925381436532a971438098402130321021966395a1956195925361526532a971405121303210a1956194659371932153549153914391a971905190316390))).map Grid.toRows)
private def box18909_12_gram55_run0 : Option (Grid 12) := box18909_12_gram55_run0Rows.map Grid.ofRows
private theorem box18909_12_gram55_run0_eq : (box18909_12_gram54_left.bind (run row18909Orientation.signs 32 0xa6b8a8b6a8958695986598536532a6918591a971a671321086ba85a981a9a8b62196a8958695a195619598658594985392536532a691a971a671854186312130321021966395a1956195925381436532a971438098402130321021966395a1956195925361526532a971405121303210a1956194659371932153549153914391a971905190316390)) = box18909_12_gram55_run0 := by decide +kernel

private def box18909_12_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram55_run0.bind (run row18909Orientation.signs 32 0xa6b8a8b6a8958695986598536532a6918591a971a671321086ba85a981a9a8b62196a8958695a195619598658594985392536532a691a971a671854186312130321021966395a195))).map Grid.toRows)
private def box18909_12_gram55_run32 : Option (Grid 12) := box18909_12_gram55_run32Rows.map Grid.ofRows
private theorem box18909_12_gram55_run32_eq : (box18909_12_gram55_run0.bind (run row18909Orientation.signs 32 0xa6b8a8b6a8958695986598536532a6918591a971a671321086ba85a981a9a8b62196a8958695a195619598658594985392536532a691a971a671854186312130321021966395a195)) = box18909_12_gram55_run32 := by decide +kernel

private def box18909_12_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram55_run32.bind (run row18909Orientation.signs 4 0xa6b8a8b6a8958695))).map Grid.toRows)
private def box18909_12_gram55_run64 : Option (Grid 12) := box18909_12_gram55_run64Rows.map Grid.ofRows
private theorem box18909_12_gram55_run64_eq : (box18909_12_gram55_run32.bind (run row18909Orientation.signs 4 0xa6b8a8b6a8958695)) = box18909_12_gram55_run64 := by decide +kernel

private theorem box18909_12_gram55_run : box18909_12_gram54_left.bind (run row18909Orientation.signs 68 0xa6b8a8b6a8958695986598536532a6918591a971a671321086ba85a981a9a8b62196a8958695a195619598658594985392536532a691a971a671854186312130321021966395a1956195925381436532a971438098402130321021966395a1956195925361526532a971405121303210a1956194659371932153549153914391a971905190316390) = box18909_12_gram55_run64 :=
  run_from_eq row18909Orientation.signs 32 36 0xa6b8a8b6a8958695986598536532a6918591a971a671321086ba85a981a9a8b62196a8958695a195619598658594985392536532a691a971a671854186312130321021966395a1956195925381436532a971438098402130321021966395a1956195925361526532a971405121303210a1956194659371932153549153914391a971905190316390 box18909_12_gram55_run0_eq (run_from_eq row18909Orientation.signs 32 4 0xa6b8a8b6a8958695986598536532a6918591a971a671321086ba85a981a9a8b62196a8958695a195619598658594985392536532a691a971a671854186312130321021966395a195 box18909_12_gram55_run32_eq (box18909_12_gram55_run64_eq))

def box18909_12_gram55 : Tree 12 := .close 68 0xa6b8a8b6a8958695986598536532a6918591a971a671321086ba85a981a9a8b62196a8958695a195619598658594985392536532a691a971a671854186312130321021966395a1956195925381436532a971438098402130321021966395a1956195925361526532a971405121303210a1956194659371932153549153914391a971905190316390
private theorem box18909_12_gram55_checked : box18909_12_gram55.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram54_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram55_run (by decide +kernel)

private def box18909_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram54_right.bind (run row18909Orientation.signs 17 0x21966195619464539253615265326390213032106593215354915391439190516390))).map Grid.toRows)
private def box18909_12_gram56_run0 : Option (Grid 12) := box18909_12_gram56_run0Rows.map Grid.ofRows
private theorem box18909_12_gram56_run0_eq : (box18909_12_gram54_right.bind (run row18909Orientation.signs 17 0x21966195619464539253615265326390213032106593215354915391439190516390)) = box18909_12_gram56_run0 := by decide +kernel

private theorem box18909_12_gram56_run : box18909_12_gram54_right.bind (run row18909Orientation.signs 17 0x21966195619464539253615265326390213032106593215354915391439190516390) = box18909_12_gram56_run0 :=
  box18909_12_gram56_run0_eq

def box18909_12_gram56 : Tree 12 := .close 17 0x21966195619464539253615265326390213032106593215354915391439190516390
private theorem box18909_12_gram56_checked : box18909_12_gram56.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram54_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram56_run (by decide +kernel)

def box18909_12_gram54 : Tree 12 := .split 22 0xa1956052a971a195a971a195a971a195a971a195a971a195a971a195a97121303210a195a975759321539051 1 9 (41209029912313) box18909_12_gram55 box18909_12_gram56
private theorem box18909_12_gram54_checked : box18909_12_gram54.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram52_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram54_run box18909_12_gram54_left_eq box18909_12_gram54_right_eq box18909_12_gram55_checked box18909_12_gram56_checked

def box18909_12_gram52 : Tree 12 := .split 7 0x7591503163977193539143919031 5 9 (16189681705828) box18909_12_gram53 box18909_12_gram54
private theorem box18909_12_gram52_checked : box18909_12_gram52.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram51_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram52_run box18909_12_gram52_left_eq box18909_12_gram52_right_eq box18909_12_gram53_checked box18909_12_gram54_checked

private def box18909_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram51_right.bind (run row18909Orientation.signs 1 0x7193))).map Grid.toRows)
private def box18909_12_gram57_run0 : Option (Grid 12) := box18909_12_gram57_run0Rows.map Grid.ofRows
private theorem box18909_12_gram57_run0_eq : (box18909_12_gram51_right.bind (run row18909Orientation.signs 1 0x7193)) = box18909_12_gram57_run0 := by decide +kernel

private theorem box18909_12_gram57_run : box18909_12_gram51_right.bind (run row18909Orientation.signs 1 0x7193) = box18909_12_gram57_run0 :=
  box18909_12_gram57_run0_eq

private def box18909_12_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram57_run0 0 0 5 9 (16189681705828) false).map Grid.toRows)
private def box18909_12_gram57_left : Option (Grid 12) := box18909_12_gram57_leftRows.map Grid.ofRows
private theorem box18909_12_gram57_left_eq : splitChild? row18909Orientation.signs box18909_12_gram57_run0 0 0 5 9 (16189681705828) false = box18909_12_gram57_left := by decide +kernel

private def box18909_12_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram57_run0 0 0 5 9 (16189681705828) true).map Grid.toRows)
private def box18909_12_gram57_right : Option (Grid 12) := box18909_12_gram57_rightRows.map Grid.ofRows
private theorem box18909_12_gram57_right_eq : splitChild? row18909Orientation.signs box18909_12_gram57_run0 0 0 5 9 (16189681705828) true = box18909_12_gram57_right := by decide +kernel

private def box18909_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram57_left.bind (run row18909Orientation.signs 32 0x617276912130321072969253725321536172769161727691617276912130321072967693619392537253215363926390213032109253215360924351905150312130321075939253215354915391))).map Grid.toRows)
private def box18909_12_gram58_run0 : Option (Grid 12) := box18909_12_gram58_run0Rows.map Grid.ofRows
private theorem box18909_12_gram58_run0_eq : (box18909_12_gram57_left.bind (run row18909Orientation.signs 32 0x617276912130321072969253725321536172769161727691617276912130321072967693619392537253215363926390213032109253215360924351905150312130321075939253215354915391)) = box18909_12_gram58_run0 := by decide +kernel

private def box18909_12_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram58_run0.bind (run row18909Orientation.signs 7 0x6172769121303210729692537253))).map Grid.toRows)
private def box18909_12_gram58_run32 : Option (Grid 12) := box18909_12_gram58_run32Rows.map Grid.ofRows
private theorem box18909_12_gram58_run32_eq : (box18909_12_gram58_run0.bind (run row18909Orientation.signs 7 0x6172769121303210729692537253)) = box18909_12_gram58_run32 := by decide +kernel

private theorem box18909_12_gram58_run : box18909_12_gram57_left.bind (run row18909Orientation.signs 39 0x617276912130321072969253725321536172769161727691617276912130321072967693619392537253215363926390213032109253215360924351905150312130321075939253215354915391) = box18909_12_gram58_run32 :=
  run_from_eq row18909Orientation.signs 32 7 0x617276912130321072969253725321536172769161727691617276912130321072967693619392537253215363926390213032109253215360924351905150312130321075939253215354915391 box18909_12_gram58_run0_eq (box18909_12_gram58_run32_eq)

private def box18909_12_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram58_run32 0 0 1 9 (41209029912313) false).map Grid.toRows)
private def box18909_12_gram58_left : Option (Grid 12) := box18909_12_gram58_leftRows.map Grid.ofRows
private theorem box18909_12_gram58_left_eq : splitChild? row18909Orientation.signs box18909_12_gram58_run32 0 0 1 9 (41209029912313) false = box18909_12_gram58_left := by decide +kernel

private def box18909_12_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram58_run32 0 0 1 9 (41209029912313) true).map Grid.toRows)
private def box18909_12_gram58_right : Option (Grid 12) := box18909_12_gram58_rightRows.map Grid.ofRows
private theorem box18909_12_gram58_right_eq : splitChild? row18909Orientation.signs box18909_12_gram58_run32 0 0 1 9 (41209029912313) true = box18909_12_gram58_right := by decide +kernel

private def box18909_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram58_left.bind (run row18909Orientation.signs 32 0x329898b682b6b28686959865b265859485939253b562983265323210b5985496b29682962196b9866395619598659253653285418231864021303210219664956395619585948194608498539253653260328541863121303210219664956395619586758594819487939853925365327691649185419840213032102196619592536532659190514051503121303210619421538143759154915391439190313210))).map Grid.toRows)
private def box18909_12_gram59_run0 : Option (Grid 12) := box18909_12_gram59_run0Rows.map Grid.ofRows
private theorem box18909_12_gram59_run0_eq : (box18909_12_gram58_left.bind (run row18909Orientation.signs 32 0x329898b682b6b28686959865b265859485939253b562983265323210b5985496b29682962196b9866395619598659253653285418231864021303210219664956395619585948194608498539253653260328541863121303210219664956395619586758594819487939853925365327691649185419840213032102196619592536532659190514051503121303210619421538143759154915391439190313210)) = box18909_12_gram59_run0 := by decide +kernel

private def box18909_12_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram59_run0.bind (run row18909Orientation.signs 32 0x329898b682b6b28686959865b265859485939253b562983265323210b5985496b29682962196b98663956195986592536532854182318640213032102196649563956195859481946084985392536532603285418631213032102196649563956195))).map Grid.toRows)
private def box18909_12_gram59_run32 : Option (Grid 12) := box18909_12_gram59_run32Rows.map Grid.ofRows
private theorem box18909_12_gram59_run32_eq : (box18909_12_gram59_run0.bind (run row18909Orientation.signs 32 0x329898b682b6b28686959865b265859485939253b562983265323210b5985496b29682962196b98663956195986592536532854182318640213032102196649563956195859481946084985392536532603285418631213032102196649563956195)) = box18909_12_gram59_run32 := by decide +kernel

private def box18909_12_gram59_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram59_run32.bind (run row18909Orientation.signs 17 0x329898b682b6b28686959865b265859485939253b562983265323210b5985496b296))).map Grid.toRows)
private def box18909_12_gram59_run64 : Option (Grid 12) := box18909_12_gram59_run64Rows.map Grid.ofRows
private theorem box18909_12_gram59_run64_eq : (box18909_12_gram59_run32.bind (run row18909Orientation.signs 17 0x329898b682b6b28686959865b265859485939253b562983265323210b5985496b296)) = box18909_12_gram59_run64 := by decide +kernel

private theorem box18909_12_gram59_run : box18909_12_gram58_left.bind (run row18909Orientation.signs 81 0x329898b682b6b28686959865b265859485939253b562983265323210b5985496b29682962196b9866395619598659253653285418231864021303210219664956395619585948194608498539253653260328541863121303210219664956395619586758594819487939853925365327691649185419840213032102196619592536532659190514051503121303210619421538143759154915391439190313210) = box18909_12_gram59_run64 :=
  run_from_eq row18909Orientation.signs 32 49 0x329898b682b6b28686959865b265859485939253b562983265323210b5985496b29682962196b9866395619598659253653285418231864021303210219664956395619585948194608498539253653260328541863121303210219664956395619586758594819487939853925365327691649185419840213032102196619592536532659190514051503121303210619421538143759154915391439190313210 box18909_12_gram59_run0_eq (run_from_eq row18909Orientation.signs 32 17 0x329898b682b6b28686959865b265859485939253b562983265323210b5985496b29682962196b98663956195986592536532854182318640213032102196649563956195859481946084985392536532603285418631213032102196649563956195 box18909_12_gram59_run32_eq (box18909_12_gram59_run64_eq))

def box18909_12_gram59 : Tree 12 := .close 81 0x329898b682b6b28686959865b265859485939253b562983265323210b5985496b29682962196b9866395619598659253653285418231864021303210219664956395619585948194608498539253653260328541863121303210219664956395619586758594819487939853925365327691649185419840213032102196619592536532659190514051503121303210619421538143759154915391439190313210
private theorem box18909_12_gram59_checked : box18909_12_gram59.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram58_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram59_run (by decide +kernel)

private def box18909_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram58_right.bind (run row18909Orientation.signs 17 0x61526532659163912130321021966194649392536172635276916591639153914391))).map Grid.toRows)
private def box18909_12_gram60_run0 : Option (Grid 12) := box18909_12_gram60_run0Rows.map Grid.ofRows
private theorem box18909_12_gram60_run0_eq : (box18909_12_gram58_right.bind (run row18909Orientation.signs 17 0x61526532659163912130321021966194649392536172635276916591639153914391)) = box18909_12_gram60_run0 := by decide +kernel

private theorem box18909_12_gram60_run : box18909_12_gram58_right.bind (run row18909Orientation.signs 17 0x61526532659163912130321021966194649392536172635276916591639153914391) = box18909_12_gram60_run0 :=
  box18909_12_gram60_run0_eq

def box18909_12_gram60 : Tree 12 := .close 17 0x61526532659163912130321021966194649392536172635276916591639153914391
private theorem box18909_12_gram60_checked : box18909_12_gram60.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram58_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram60_run (by decide +kernel)

def box18909_12_gram58 : Tree 12 := .split 39 0x617276912130321072969253725321536172769161727691617276912130321072967693619392537253215363926390213032109253215360924351905150312130321075939253215354915391 1 9 (41209029912313) box18909_12_gram59 box18909_12_gram60
private theorem box18909_12_gram58_checked : box18909_12_gram58.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram57_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram58_run box18909_12_gram58_left_eq box18909_12_gram58_right_eq box18909_12_gram59_checked box18909_12_gram60_checked

private theorem box18909_12_gram61_run : box18909_12_gram57_right.bind (run row18909Orientation.signs 0 0x0) = box18909_12_gram57_right :=
  run_from_zero row18909Orientation.signs 0 box18909_12_gram57_right

private def box18909_12_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram57_right 0 0 1 9 (41209029912313) false).map Grid.toRows)
private def box18909_12_gram61_left : Option (Grid 12) := box18909_12_gram61_leftRows.map Grid.ofRows
private theorem box18909_12_gram61_left_eq : splitChild? row18909Orientation.signs box18909_12_gram57_right 0 0 1 9 (41209029912313) false = box18909_12_gram61_left := by decide +kernel

private def box18909_12_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram57_right 0 0 1 9 (41209029912313) true).map Grid.toRows)
private def box18909_12_gram61_right : Option (Grid 12) := box18909_12_gram61_rightRows.map Grid.ofRows
private theorem box18909_12_gram61_right_eq : splitChild? row18909Orientation.signs box18909_12_gram57_right 0 0 1 9 (41209029912313) true = box18909_12_gram61_right := by decide +kernel

private def box18909_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram61_left.bind (run row18909Orientation.signs 32 0x54214280213032108296219692868695859485936183986298328132854182318640213032108296219663959253814365328631432186509840854021303210429621966495639592536172653260327691649140515021213032107296219663956195819472939853925361526532321065937291905185415031639021303210619471939253215381435491539143919051))).map Grid.toRows)
private def box18909_12_gram62_run0 : Option (Grid 12) := box18909_12_gram62_run0Rows.map Grid.ofRows
private theorem box18909_12_gram62_run0_eq : (box18909_12_gram61_left.bind (run row18909Orientation.signs 32 0x54214280213032108296219692868695859485936183986298328132854182318640213032108296219663959253814365328631432186509840854021303210429621966495639592536172653260327691649140515021213032107296219663956195819472939853925361526532321065937291905185415031639021303210619471939253215381435491539143919051)) = box18909_12_gram62_run0 := by decide +kernel

private def box18909_12_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram62_run0.bind (run row18909Orientation.signs 32 0x542142802130321082962196928686958594859361839862983281328541823186402130321082962196639592538143653286314321865098408540213032104296219664956395925361726532603276916491))).map Grid.toRows)
private def box18909_12_gram62_run32 : Option (Grid 12) := box18909_12_gram62_run32Rows.map Grid.ofRows
private theorem box18909_12_gram62_run32_eq : (box18909_12_gram62_run0.bind (run row18909Orientation.signs 32 0x542142802130321082962196928686958594859361839862983281328541823186402130321082962196639592538143653286314321865098408540213032104296219664956395925361726532603276916491)) = box18909_12_gram62_run32 := by decide +kernel

private def box18909_12_gram62_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram62_run32.bind (run row18909Orientation.signs 10 0x5421428021303210829621969286869585948593))).map Grid.toRows)
private def box18909_12_gram62_run64 : Option (Grid 12) := box18909_12_gram62_run64Rows.map Grid.ofRows
private theorem box18909_12_gram62_run64_eq : (box18909_12_gram62_run32.bind (run row18909Orientation.signs 10 0x5421428021303210829621969286869585948593)) = box18909_12_gram62_run64 := by decide +kernel

private theorem box18909_12_gram62_run : box18909_12_gram61_left.bind (run row18909Orientation.signs 74 0x54214280213032108296219692868695859485936183986298328132854182318640213032108296219663959253814365328631432186509840854021303210429621966495639592536172653260327691649140515021213032107296219663956195819472939853925361526532321065937291905185415031639021303210619471939253215381435491539143919051) = box18909_12_gram62_run64 :=
  run_from_eq row18909Orientation.signs 32 42 0x54214280213032108296219692868695859485936183986298328132854182318640213032108296219663959253814365328631432186509840854021303210429621966495639592536172653260327691649140515021213032107296219663956195819472939853925361526532321065937291905185415031639021303210619471939253215381435491539143919051 box18909_12_gram62_run0_eq (run_from_eq row18909Orientation.signs 32 10 0x542142802130321082962196928686958594859361839862983281328541823186402130321082962196639592538143653286314321865098408540213032104296219664956395925361726532603276916491 box18909_12_gram62_run32_eq (box18909_12_gram62_run64_eq))

def box18909_12_gram62 : Tree 12 := .close 74 0x54214280213032108296219692868695859485936183986298328132854182318640213032108296219663959253814365328631432186509840854021303210429621966495639592536172653260327691649140515021213032107296219663956195819472939853925361526532321065937291905185415031639021303210619471939253215381435491539143919051
private theorem box18909_12_gram62_checked : box18909_12_gram62.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram61_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram62_run (by decide +kernel)

private def box18909_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram61_right.bind (run row18909Orientation.signs 17 0x31202196619561526532639161946593649363924391639043959253549153919051))).map Grid.toRows)
private def box18909_12_gram63_run0 : Option (Grid 12) := box18909_12_gram63_run0Rows.map Grid.ofRows
private theorem box18909_12_gram63_run0_eq : (box18909_12_gram61_right.bind (run row18909Orientation.signs 17 0x31202196619561526532639161946593649363924391639043959253549153919051)) = box18909_12_gram63_run0 := by decide +kernel

private theorem box18909_12_gram63_run : box18909_12_gram61_right.bind (run row18909Orientation.signs 17 0x31202196619561526532639161946593649363924391639043959253549153919051) = box18909_12_gram63_run0 :=
  box18909_12_gram63_run0_eq

def box18909_12_gram63 : Tree 12 := .close 17 0x31202196619561526532639161946593649363924391639043959253549153919051
private theorem box18909_12_gram63_checked : box18909_12_gram63.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram61_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram63_run (by decide +kernel)

def box18909_12_gram61 : Tree 12 := .split 0 0x0 1 9 (41209029912313) box18909_12_gram62 box18909_12_gram63
private theorem box18909_12_gram61_checked : box18909_12_gram61.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram57_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram61_run box18909_12_gram61_left_eq box18909_12_gram61_right_eq box18909_12_gram62_checked box18909_12_gram63_checked

def box18909_12_gram57 : Tree 12 := .split 1 0x7193 5 9 (16189681705828) box18909_12_gram58 box18909_12_gram61
private theorem box18909_12_gram57_checked : box18909_12_gram57.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram51_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram57_run box18909_12_gram57_left_eq box18909_12_gram57_right_eq box18909_12_gram58_checked box18909_12_gram61_checked

def box18909_12_gram51 : Tree 12 := .split 1 0x6194 3 9 (-82729904972449) box18909_12_gram52 box18909_12_gram57
private theorem box18909_12_gram51_checked : box18909_12_gram51.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram50_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram51_run box18909_12_gram51_left_eq box18909_12_gram51_right_eq box18909_12_gram52_checked box18909_12_gram57_checked

private def box18909_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram50_right.bind (run row18909Orientation.signs 5 0x21536052503153919351))).map Grid.toRows)
private def box18909_12_gram64_run0 : Option (Grid 12) := box18909_12_gram64_run0Rows.map Grid.ofRows
private theorem box18909_12_gram64_run0_eq : (box18909_12_gram50_right.bind (run row18909Orientation.signs 5 0x21536052503153919351)) = box18909_12_gram64_run0 := by decide +kernel

private theorem box18909_12_gram64_run : box18909_12_gram50_right.bind (run row18909Orientation.signs 5 0x21536052503153919351) = box18909_12_gram64_run0 :=
  box18909_12_gram64_run0_eq

private def box18909_12_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram64_run0 0 0 5 9 (16189681705828) false).map Grid.toRows)
private def box18909_12_gram64_left : Option (Grid 12) := box18909_12_gram64_leftRows.map Grid.ofRows
private theorem box18909_12_gram64_left_eq : splitChild? row18909Orientation.signs box18909_12_gram64_run0 0 0 5 9 (16189681705828) false = box18909_12_gram64_left := by decide +kernel

private def box18909_12_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram64_run0 0 0 5 9 (16189681705828) true).map Grid.toRows)
private def box18909_12_gram64_right : Option (Grid 12) := box18909_12_gram64_rightRows.map Grid.ofRows
private theorem box18909_12_gram64_right_eq : splitChild? row18909Orientation.signs box18909_12_gram64_run0 0 0 5 9 (16189681705828) true = box18909_12_gram64_right := by decide +kernel

private def box18909_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram64_left.bind (run row18909Orientation.signs 18 0x653263916594619464936392435154316390321043959253215354915391935190513210))).map Grid.toRows)
private def box18909_12_gram65_run0 : Option (Grid 12) := box18909_12_gram65_run0Rows.map Grid.ofRows
private theorem box18909_12_gram65_run0_eq : (box18909_12_gram64_left.bind (run row18909Orientation.signs 18 0x653263916594619464936392435154316390321043959253215354915391935190513210)) = box18909_12_gram65_run0 := by decide +kernel

private theorem box18909_12_gram65_run : box18909_12_gram64_left.bind (run row18909Orientation.signs 18 0x653263916594619464936392435154316390321043959253215354915391935190513210) = box18909_12_gram65_run0 :=
  box18909_12_gram65_run0_eq

def box18909_12_gram65 : Tree 12 := .close 18 0x653263916594619464936392435154316390321043959253215354915391935190513210
private theorem box18909_12_gram65_checked : box18909_12_gram65.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram64_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram65_run (by decide +kernel)

private def box18909_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram64_right.bind (run row18909Orientation.signs 23 0x91656594619464536152653263916194659364936392639092536092435132104395925321535491905121303210))).map Grid.toRows)
private def box18909_12_gram66_run0 : Option (Grid 12) := box18909_12_gram66_run0Rows.map Grid.ofRows
private theorem box18909_12_gram66_run0_eq : (box18909_12_gram64_right.bind (run row18909Orientation.signs 23 0x91656594619464536152653263916194659364936392639092536092435132104395925321535491905121303210)) = box18909_12_gram66_run0 := by decide +kernel

private theorem box18909_12_gram66_run : box18909_12_gram64_right.bind (run row18909Orientation.signs 23 0x91656594619464536152653263916194659364936392639092536092435132104395925321535491905121303210) = box18909_12_gram66_run0 :=
  box18909_12_gram66_run0_eq

def box18909_12_gram66 : Tree 12 := .close 23 0x91656594619464536152653263916194659364936392639092536092435132104395925321535491905121303210
private theorem box18909_12_gram66_checked : box18909_12_gram66.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram64_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram66_run (by decide +kernel)

def box18909_12_gram64 : Tree 12 := .split 5 0x21536052503153919351 5 9 (16189681705828) box18909_12_gram65 box18909_12_gram66
private theorem box18909_12_gram64_checked : box18909_12_gram64.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram50_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram64_run box18909_12_gram64_left_eq box18909_12_gram64_right_eq box18909_12_gram65_checked box18909_12_gram66_checked

def box18909_12_gram50 : Tree 12 := .split 0 0x0 1 9 (55829898340168) box18909_12_gram51 box18909_12_gram64
theorem box18909_12_gram50_checked : box18909_12_gram50.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram49_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram50_run box18909_12_gram50_left_eq box18909_12_gram50_right_eq box18909_12_gram51_checked box18909_12_gram64_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
