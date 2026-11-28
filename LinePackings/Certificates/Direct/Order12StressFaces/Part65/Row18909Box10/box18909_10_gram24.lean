module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box10.Bounds

/-! # Gram checks for row 18909 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram23_left.bind (run row18909Orientation.signs 3 0x639795319031))).map Grid.toRows)
private def box18909_10_gram24_run0 : Option (Grid 12) := box18909_10_gram24_run0Rows.map Grid.ofRows
private theorem box18909_10_gram24_run0_eq : (box18909_10_gram23_left.bind (run row18909Orientation.signs 3 0x639795319031)) = box18909_10_gram24_run0 := by decide +kernel

private theorem box18909_10_gram24_run : box18909_10_gram23_left.bind (run row18909Orientation.signs 3 0x639795319031) = box18909_10_gram24_run0 :=
  box18909_10_gram24_run0_eq

private def box18909_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram24_run0 0 0 5 9 (-32052325745068) false).map Grid.toRows)
private def box18909_10_gram24_left : Option (Grid 12) := box18909_10_gram24_leftRows.map Grid.ofRows
private theorem box18909_10_gram24_left_eq : splitChild? row18909Orientation.signs box18909_10_gram24_run0 0 0 5 9 (-32052325745068) false = box18909_10_gram24_left := by decide +kernel

private def box18909_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram24_run0 0 0 5 9 (-32052325745068) true).map Grid.toRows)
private def box18909_10_gram24_right : Option (Grid 12) := box18909_10_gram24_rightRows.map Grid.ofRows
private theorem box18909_10_gram24_right_eq : splitChild? row18909Orientation.signs box18909_10_gram24_run0 0 0 5 9 (-32052325745068) true = box18909_10_gram24_right := by decide +kernel

private def box18909_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram24_left.bind (run row18909Orientation.signs 32 0x85b685968695986498548563b562653286318540321065975496b2962196b9a576956495639561958675647561946532769165917491a971657150318740854032109153215370538143617276915431403185302130321072967495a195619476937293619363927591549153914391435150316390709392537253915321539053549153919351))).map Grid.toRows)
private def box18909_10_gram25_run0 : Option (Grid 12) := box18909_10_gram25_run0Rows.map Grid.ofRows
private theorem box18909_10_gram25_run0_eq : (box18909_10_gram24_left.bind (run row18909Orientation.signs 32 0x85b685968695986498548563b562653286318540321065975496b2962196b9a576956495639561958675647561946532769165917491a971657150318740854032109153215370538143617276915431403185302130321072967495a195619476937293619363927591549153914391435150316390709392537253915321539053549153919351)) = box18909_10_gram25_run0 := by decide +kernel

private def box18909_10_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram25_run0.bind (run row18909Orientation.signs 32 0x85b685968695986498548563b562653286318540321065975496b2962196b9a576956495639561958675647561946532769165917491a97165715031874085403210915321537053))).map Grid.toRows)
private def box18909_10_gram25_run32 : Option (Grid 12) := box18909_10_gram25_run32Rows.map Grid.ofRows
private theorem box18909_10_gram25_run32_eq : (box18909_10_gram25_run0.bind (run row18909Orientation.signs 32 0x85b685968695986498548563b562653286318540321065975496b2962196b9a576956495639561958675647561946532769165917491a97165715031874085403210915321537053)) = box18909_10_gram25_run32 := by decide +kernel

private def box18909_10_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram25_run32.bind (run row18909Orientation.signs 4 0x85b6859686959864))).map Grid.toRows)
private def box18909_10_gram25_run64 : Option (Grid 12) := box18909_10_gram25_run64Rows.map Grid.ofRows
private theorem box18909_10_gram25_run64_eq : (box18909_10_gram25_run32.bind (run row18909Orientation.signs 4 0x85b6859686959864)) = box18909_10_gram25_run64 := by decide +kernel

private theorem box18909_10_gram25_run : box18909_10_gram24_left.bind (run row18909Orientation.signs 68 0x85b685968695986498548563b562653286318540321065975496b2962196b9a576956495639561958675647561946532769165917491a971657150318740854032109153215370538143617276915431403185302130321072967495a195619476937293619363927591549153914391435150316390709392537253915321539053549153919351) = box18909_10_gram25_run64 :=
  run_from_eq row18909Orientation.signs 32 36 0x85b685968695986498548563b562653286318540321065975496b2962196b9a576956495639561958675647561946532769165917491a971657150318740854032109153215370538143617276915431403185302130321072967495a195619476937293619363927591549153914391435150316390709392537253915321539053549153919351 box18909_10_gram25_run0_eq (run_from_eq row18909Orientation.signs 32 4 0x85b685968695986498548563b562653286318540321065975496b2962196b9a576956495639561958675647561946532769165917491a97165715031874085403210915321537053 box18909_10_gram25_run32_eq (box18909_10_gram25_run64_eq))

def box18909_10_gram25 : Tree 12 := .close 68 0x85b685968695986498548563b562653286318540321065975496b2962196b9a576956495639561958675647561946532769165917491a971657150318740854032109153215370538143617276915431403185302130321072967495a195619476937293619363927591549153914391435150316390709392537253915321539053549153919351
private theorem box18909_10_gram25_checked : box18909_10_gram25.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram24_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram25_run (by decide +kernel)

private def box18909_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram24_right.bind (run row18909Orientation.signs 4 0xb5a9b296a9719253))).map Grid.toRows)
private def box18909_10_gram26_run0 : Option (Grid 12) := box18909_10_gram26_run0Rows.map Grid.ofRows
private theorem box18909_10_gram26_run0_eq : (box18909_10_gram24_right.bind (run row18909Orientation.signs 4 0xb5a9b296a9719253)) = box18909_10_gram26_run0 := by decide +kernel

private theorem box18909_10_gram26_run : box18909_10_gram24_right.bind (run row18909Orientation.signs 4 0xb5a9b296a9719253) = box18909_10_gram26_run0 :=
  box18909_10_gram26_run0_eq

private def box18909_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram26_run0 0 0 1 9 (44458278655090) false).map Grid.toRows)
private def box18909_10_gram26_left : Option (Grid 12) := box18909_10_gram26_leftRows.map Grid.ofRows
private theorem box18909_10_gram26_left_eq : splitChild? row18909Orientation.signs box18909_10_gram26_run0 0 0 1 9 (44458278655090) false = box18909_10_gram26_left := by decide +kernel

private def box18909_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram26_run0 0 0 1 9 (44458278655090) true).map Grid.toRows)
private def box18909_10_gram26_right : Option (Grid 12) := box18909_10_gram26_rightRows.map Grid.ofRows
private theorem box18909_10_gram26_right_eq : splitChild? row18909Orientation.signs box18909_10_gram26_run0 0 0 1 9 (44458278655090) true = box18909_10_gram26_right := by decide +kernel

private def box18909_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram26_left.bind (run row18909Orientation.signs 32 0x61838132823163b882b6b296b9868695639561959865b365b265859481949864b56265328541863132105496b2962196b9a56495639561959253b562653221303210549621966395619564756532769165912130321021966172769121303210729692537253215361727691213032107296749576936193925372532153814363926390321061946092759174915491539143919031))).map Grid.toRows)
private def box18909_10_gram27_run0 : Option (Grid 12) := box18909_10_gram27_run0Rows.map Grid.ofRows
private theorem box18909_10_gram27_run0_eq : (box18909_10_gram26_left.bind (run row18909Orientation.signs 32 0x61838132823163b882b6b296b9868695639561959865b365b265859481949864b56265328541863132105496b2962196b9a56495639561959253b562653221303210549621966395619564756532769165912130321021966172769121303210729692537253215361727691213032107296749576936193925372532153814363926390321061946092759174915491539143919031)) = box18909_10_gram27_run0 := by decide +kernel

private def box18909_10_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram27_run0.bind (run row18909Orientation.signs 32 0x61838132823163b882b6b296b9868695639561959865b365b265859481949864b56265328541863132105496b2962196b9a56495639561959253b5626532213032105496219663956195647565327691659121303210))).map Grid.toRows)
private def box18909_10_gram27_run32 : Option (Grid 12) := box18909_10_gram27_run32Rows.map Grid.ofRows
private theorem box18909_10_gram27_run32_eq : (box18909_10_gram27_run0.bind (run row18909Orientation.signs 32 0x61838132823163b882b6b296b9868695639561959865b365b265859481949864b56265328541863132105496b2962196b9a56495639561959253b5626532213032105496219663956195647565327691659121303210)) = box18909_10_gram27_run32 := by decide +kernel

private def box18909_10_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram27_run32.bind (run row18909Orientation.signs 11 0x61838132823163b882b6b296b9868695639561959865))).map Grid.toRows)
private def box18909_10_gram27_run64 : Option (Grid 12) := box18909_10_gram27_run64Rows.map Grid.ofRows
private theorem box18909_10_gram27_run64_eq : (box18909_10_gram27_run32.bind (run row18909Orientation.signs 11 0x61838132823163b882b6b296b9868695639561959865)) = box18909_10_gram27_run64 := by decide +kernel

private theorem box18909_10_gram27_run : box18909_10_gram26_left.bind (run row18909Orientation.signs 75 0x61838132823163b882b6b296b9868695639561959865b365b265859481949864b56265328541863132105496b2962196b9a56495639561959253b562653221303210549621966395619564756532769165912130321021966172769121303210729692537253215361727691213032107296749576936193925372532153814363926390321061946092759174915491539143919031) = box18909_10_gram27_run64 :=
  run_from_eq row18909Orientation.signs 32 43 0x61838132823163b882b6b296b9868695639561959865b365b265859481949864b56265328541863132105496b2962196b9a56495639561959253b562653221303210549621966395619564756532769165912130321021966172769121303210729692537253215361727691213032107296749576936193925372532153814363926390321061946092759174915491539143919031 box18909_10_gram27_run0_eq (run_from_eq row18909Orientation.signs 32 11 0x61838132823163b882b6b296b9868695639561959865b365b265859481949864b56265328541863132105496b2962196b9a56495639561959253b5626532213032105496219663956195647565327691659121303210 box18909_10_gram27_run32_eq (box18909_10_gram27_run64_eq))

def box18909_10_gram27 : Tree 12 := .close 75 0x61838132823163b882b6b296b9868695639561959865b365b265859481949864b56265328541863132105496b2962196b9a56495639561959253b562653221303210549621966395619564756532769165912130321021966172769121303210729692537253215361727691213032107296749576936193925372532153814363926390321061946092759174915491539143919031
private theorem box18909_10_gram27_checked : box18909_10_gram27.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram26_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram27_run (by decide +kernel)

private def box18909_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram26_right.bind (run row18909Orientation.signs 14 0x65326591639132102196619464936193639263909253539193519031))).map Grid.toRows)
private def box18909_10_gram28_run0 : Option (Grid 12) := box18909_10_gram28_run0Rows.map Grid.ofRows
private theorem box18909_10_gram28_run0_eq : (box18909_10_gram26_right.bind (run row18909Orientation.signs 14 0x65326591639132102196619464936193639263909253539193519031)) = box18909_10_gram28_run0 := by decide +kernel

private theorem box18909_10_gram28_run : box18909_10_gram26_right.bind (run row18909Orientation.signs 14 0x65326591639132102196619464936193639263909253539193519031) = box18909_10_gram28_run0 :=
  box18909_10_gram28_run0_eq

def box18909_10_gram28 : Tree 12 := .close 14 0x65326591639132102196619464936193639263909253539193519031
private theorem box18909_10_gram28_checked : box18909_10_gram28.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram26_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram28_run (by decide +kernel)

def box18909_10_gram26 : Tree 12 := .split 4 0xb5a9b296a9719253 1 9 (44458278655090) box18909_10_gram27 box18909_10_gram28
private theorem box18909_10_gram26_checked : box18909_10_gram26.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram24_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram26_run box18909_10_gram26_left_eq box18909_10_gram26_right_eq box18909_10_gram27_checked box18909_10_gram28_checked

def box18909_10_gram24 : Tree 12 := .split 3 0x639795319031 5 9 (-32052325745068) box18909_10_gram25 box18909_10_gram26
theorem box18909_10_gram24_checked : box18909_10_gram24.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram23_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram24_run box18909_10_gram24_left_eq box18909_10_gram24_right_eq box18909_10_gram25_checked box18909_10_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
