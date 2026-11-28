module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box04.Bounds

/-! # Gram checks for row 21110 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21110_4_gram5_run : box21110_4_gram4_left.bind (run row21110Orientation.signs 0 0x0) = box21110_4_gram4_left :=
  run_from_zero row21110Orientation.signs 0 box21110_4_gram4_left

private def box21110_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_4_gram4_left 0 0 1 2 (79665673158649) false).map Grid.toRows)
private def box21110_4_gram5_left : Option (Grid 12) := box21110_4_gram5_leftRows.map Grid.ofRows
private theorem box21110_4_gram5_left_eq : splitChild? row21110Orientation.signs box21110_4_gram4_left 0 0 1 2 (79665673158649) false = box21110_4_gram5_left := by decide +kernel

private def box21110_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_4_gram4_left 0 0 1 2 (79665673158649) true).map Grid.toRows)
private def box21110_4_gram5_right : Option (Grid 12) := box21110_4_gram5_rightRows.map Grid.ofRows
private theorem box21110_4_gram5_right_eq : splitChild? row21110Orientation.signs box21110_4_gram4_left 0 0 1 2 (79665673158649) true = box21110_4_gram5_right := by decide +kernel

private def box21110_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram5_left.bind (run row21110Orientation.signs 11 0x65432153532150215410321021535321502132102153))).map Grid.toRows)
private def box21110_4_gram6_run0 : Option (Grid 12) := box21110_4_gram6_run0Rows.map Grid.ofRows
private theorem box21110_4_gram6_run0_eq : (box21110_4_gram5_left.bind (run row21110Orientation.signs 11 0x65432153532150215410321021535321502132102153)) = box21110_4_gram6_run0 := by decide +kernel

private theorem box21110_4_gram6_run : box21110_4_gram5_left.bind (run row21110Orientation.signs 11 0x65432153532150215410321021535321502132102153) = box21110_4_gram6_run0 :=
  box21110_4_gram6_run0_eq

private def box21110_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_4_gram6_run0 0 0 0 7 (145762199388343) false).map Grid.toRows)
private def box21110_4_gram6_left : Option (Grid 12) := box21110_4_gram6_leftRows.map Grid.ofRows
private theorem box21110_4_gram6_left_eq : splitChild? row21110Orientation.signs box21110_4_gram6_run0 0 0 0 7 (145762199388343) false = box21110_4_gram6_left := by decide +kernel

private def box21110_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_4_gram6_run0 0 0 0 7 (145762199388343) true).map Grid.toRows)
private def box21110_4_gram6_right : Option (Grid 12) := box21110_4_gram6_rightRows.map Grid.ofRows
private theorem box21110_4_gram6_right_eq : splitChild? row21110Orientation.signs box21110_4_gram6_run0 0 0 0 7 (145762199388343) true = box21110_4_gram6_right := by decide +kernel

private def box21110_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram6_left.bind (run row21110Orientation.signs 32 0x20979076709492739261762173909640934073406140907671946072769074909640907690417621964061407194915490549573745360527351745075207120))).map Grid.toRows)
private def box21110_4_gram7_run0 : Option (Grid 12) := box21110_4_gram7_run0Rows.map Grid.ofRows
private theorem box21110_4_gram7_run0_eq : (box21110_4_gram6_left.bind (run row21110Orientation.signs 32 0x20979076709492739261762173909640934073406140907671946072769074909640907690417621964061407194915490549573745360527351745075207120)) = box21110_4_gram7_run0 := by decide +kernel

private theorem box21110_4_gram7_run : box21110_4_gram6_left.bind (run row21110Orientation.signs 32 0x20979076709492739261762173909640934073406140907671946072769074909640907690417621964061407194915490549573745360527351745075207120) = box21110_4_gram7_run0 :=
  box21110_4_gram7_run0_eq

def box21110_4_gram7 : Tree 12 := .close 32 0x20979076709492739261762173909640934073406140907671946072769074909640907690417621964061407194915490549573745360527351745075207120
private theorem box21110_4_gram7_checked : box21110_4_gram7.checkToFrom row21110Orientation.signs (fun _ => false) box21110_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box21110_4_gram7_run (by decide +kernel)

private def box21110_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram6_right.bind (run row21110Orientation.signs 2 0x63406052))).map Grid.toRows)
private def box21110_4_gram8_run0 : Option (Grid 12) := box21110_4_gram8_run0Rows.map Grid.ofRows
private theorem box21110_4_gram8_run0_eq : (box21110_4_gram6_right.bind (run row21110Orientation.signs 2 0x63406052)) = box21110_4_gram8_run0 := by decide +kernel

private theorem box21110_4_gram8_run : box21110_4_gram6_right.bind (run row21110Orientation.signs 2 0x63406052) = box21110_4_gram8_run0 :=
  box21110_4_gram8_run0_eq

private def box21110_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_4_gram8_run0 0 0 1 2 (64098581699379) false).map Grid.toRows)
private def box21110_4_gram8_left : Option (Grid 12) := box21110_4_gram8_leftRows.map Grid.ofRows
private theorem box21110_4_gram8_left_eq : splitChild? row21110Orientation.signs box21110_4_gram8_run0 0 0 1 2 (64098581699379) false = box21110_4_gram8_left := by decide +kernel

private def box21110_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_4_gram8_run0 0 0 1 2 (64098581699379) true).map Grid.toRows)
private def box21110_4_gram8_right : Option (Grid 12) := box21110_4_gram8_rightRows.map Grid.ofRows
private theorem box21110_4_gram8_right_eq : splitChild? row21110Orientation.signs box21110_4_gram8_run0 0 0 1 2 (64098581699379) true = box21110_4_gram8_right := by decide +kernel

private def box21110_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram8_left.bind (run row21110Orientation.signs 27 0x973273909240321093549054957392739372753290415431423173215321924021307320712042103210915421533251543153215021))).map Grid.toRows)
private def box21110_4_gram9_run0 : Option (Grid 12) := box21110_4_gram9_run0Rows.map Grid.ofRows
private theorem box21110_4_gram9_run0_eq : (box21110_4_gram8_left.bind (run row21110Orientation.signs 27 0x973273909240321093549054957392739372753290415431423173215321924021307320712042103210915421533251543153215021)) = box21110_4_gram9_run0 := by decide +kernel

private theorem box21110_4_gram9_run : box21110_4_gram8_left.bind (run row21110Orientation.signs 27 0x973273909240321093549054957392739372753290415431423173215321924021307320712042103210915421533251543153215021) = box21110_4_gram9_run0 :=
  box21110_4_gram9_run0_eq

def box21110_4_gram9 : Tree 12 := .close 27 0x973273909240321093549054957392739372753290415431423173215321924021307320712042103210915421533251543153215021
private theorem box21110_4_gram9_checked : box21110_4_gram9.checkToFrom row21110Orientation.signs (fun _ => false) box21110_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box21110_4_gram9_run (by decide +kernel)

private def box21110_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram8_right.bind (run row21110Orientation.signs 32 0x63baa6b8a3b863b8b3a8a8b6a354b3a2a690a490a840864086baa6b8a8b6b2a6a0548453a2538043a690a490a8409640864086baa6b8907685a4a854a354a054845380436052a690a4909640864086ba907685a4a854a054845365437621a690a490a640964063406140907685a4a854a0546052a49096409076a05465437621a49096406340a24061409076a394a0546052a49096409076a0546543a0517621964063406140a495a15490726052953290419540541091549054957392738453654385327532803282717321532150219240712042103210))).map Grid.toRows)
private def box21110_4_gram10_run0 : Option (Grid 12) := box21110_4_gram10_run0Rows.map Grid.ofRows
private theorem box21110_4_gram10_run0_eq : (box21110_4_gram8_right.bind (run row21110Orientation.signs 32 0x63baa6b8a3b863b8b3a8a8b6a354b3a2a690a490a840864086baa6b8a8b6b2a6a0548453a2538043a690a490a8409640864086baa6b8907685a4a854a354a054845380436052a690a4909640864086ba907685a4a854a054845365437621a690a490a640964063406140907685a4a854a0546052a49096409076a05465437621a49096406340a24061409076a394a0546052a49096409076a0546543a0517621964063406140a495a15490726052953290419540541091549054957392738453654385327532803282717321532150219240712042103210)) = box21110_4_gram10_run0 := by decide +kernel

private def box21110_4_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram10_run0.bind (run row21110Orientation.signs 32 0x63baa6b8a3b863b8b3a8a8b6a354b3a2a690a490a840864086baa6b8a8b6b2a6a0548453a2538043a690a490a8409640864086baa6b8907685a4a854a354a054845380436052a690a4909640864086ba907685a4a854a054845365437621a690a490a640964063406140907685a4a854a0546052a49096409076a05465437621a49096406340a24061409076a394a0546052a49096409076))).map Grid.toRows)
private def box21110_4_gram10_run32 : Option (Grid 12) := box21110_4_gram10_run32Rows.map Grid.ofRows
private theorem box21110_4_gram10_run32_eq : (box21110_4_gram10_run0.bind (run row21110Orientation.signs 32 0x63baa6b8a3b863b8b3a8a8b6a354b3a2a690a490a840864086baa6b8a8b6b2a6a0548453a2538043a690a490a8409640864086baa6b8907685a4a854a354a054845380436052a690a4909640864086ba907685a4a854a054845365437621a690a490a640964063406140907685a4a854a0546052a49096409076a05465437621a49096406340a24061409076a394a0546052a49096409076)) = box21110_4_gram10_run32 := by decide +kernel

private def box21110_4_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram10_run32.bind (run row21110Orientation.signs 32 0x63baa6b8a3b863b8b3a8a8b6a354b3a2a690a490a840864086baa6b8a8b6b2a6a0548453a2538043a690a490a8409640864086baa6b8907685a4a854a354a054845380436052a690a4909640864086ba907685a4a854a054))).map Grid.toRows)
private def box21110_4_gram10_run64 : Option (Grid 12) := box21110_4_gram10_run64Rows.map Grid.ofRows
private theorem box21110_4_gram10_run64_eq : (box21110_4_gram10_run32.bind (run row21110Orientation.signs 32 0x63baa6b8a3b863b8b3a8a8b6a354b3a2a690a490a840864086baa6b8a8b6b2a6a0548453a2538043a690a490a8409640864086baa6b8907685a4a854a354a054845380436052a690a4909640864086ba907685a4a854a054)) = box21110_4_gram10_run64 := by decide +kernel

private def box21110_4_gram10_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram10_run64.bind (run row21110Orientation.signs 12 0x63baa6b8a3b863b8b3a8a8b6a354b3a2a690a490a8408640))).map Grid.toRows)
private def box21110_4_gram10_run96 : Option (Grid 12) := box21110_4_gram10_run96Rows.map Grid.ofRows
private theorem box21110_4_gram10_run96_eq : (box21110_4_gram10_run64.bind (run row21110Orientation.signs 12 0x63baa6b8a3b863b8b3a8a8b6a354b3a2a690a490a8408640)) = box21110_4_gram10_run96 := by decide +kernel

private theorem box21110_4_gram10_run : box21110_4_gram8_right.bind (run row21110Orientation.signs 108 0x63baa6b8a3b863b8b3a8a8b6a354b3a2a690a490a840864086baa6b8a8b6b2a6a0548453a2538043a690a490a8409640864086baa6b8907685a4a854a354a054845380436052a690a4909640864086ba907685a4a854a054845365437621a690a490a640964063406140907685a4a854a0546052a49096409076a05465437621a49096406340a24061409076a394a0546052a49096409076a0546543a0517621964063406140a495a15490726052953290419540541091549054957392738453654385327532803282717321532150219240712042103210) = box21110_4_gram10_run96 :=
  run_from_eq row21110Orientation.signs 32 76 0x63baa6b8a3b863b8b3a8a8b6a354b3a2a690a490a840864086baa6b8a8b6b2a6a0548453a2538043a690a490a8409640864086baa6b8907685a4a854a354a054845380436052a690a4909640864086ba907685a4a854a054845365437621a690a490a640964063406140907685a4a854a0546052a49096409076a05465437621a49096406340a24061409076a394a0546052a49096409076a0546543a0517621964063406140a495a15490726052953290419540541091549054957392738453654385327532803282717321532150219240712042103210 box21110_4_gram10_run0_eq (run_from_eq row21110Orientation.signs 32 44 0x63baa6b8a3b863b8b3a8a8b6a354b3a2a690a490a840864086baa6b8a8b6b2a6a0548453a2538043a690a490a8409640864086baa6b8907685a4a854a354a054845380436052a690a4909640864086ba907685a4a854a054845365437621a690a490a640964063406140907685a4a854a0546052a49096409076a05465437621a49096406340a24061409076a394a0546052a49096409076 box21110_4_gram10_run32_eq (run_from_eq row21110Orientation.signs 32 12 0x63baa6b8a3b863b8b3a8a8b6a354b3a2a690a490a840864086baa6b8a8b6b2a6a0548453a2538043a690a490a8409640864086baa6b8907685a4a854a354a054845380436052a690a4909640864086ba907685a4a854a054 box21110_4_gram10_run64_eq (box21110_4_gram10_run96_eq)))

def box21110_4_gram10 : Tree 12 := .close 108 0x63baa6b8a3b863b8b3a8a8b6a354b3a2a690a490a840864086baa6b8a8b6b2a6a0548453a2538043a690a490a8409640864086baa6b8907685a4a854a354a054845380436052a690a4909640864086ba907685a4a854a054845365437621a690a490a640964063406140907685a4a854a0546052a49096409076a05465437621a49096406340a24061409076a394a0546052a49096409076a0546543a0517621964063406140a495a15490726052953290419540541091549054957392738453654385327532803282717321532150219240712042103210
private theorem box21110_4_gram10_checked : box21110_4_gram10.checkToFrom row21110Orientation.signs (fun _ => false) box21110_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box21110_4_gram10_run (by decide +kernel)

def box21110_4_gram8 : Tree 12 := .split 2 0x63406052 1 2 (64098581699379) box21110_4_gram9 box21110_4_gram10
private theorem box21110_4_gram8_checked : box21110_4_gram8.checkToFrom row21110Orientation.signs (fun _ => false) box21110_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box21110_4_gram8_run box21110_4_gram8_left_eq box21110_4_gram8_right_eq box21110_4_gram9_checked box21110_4_gram10_checked

def box21110_4_gram6 : Tree 12 := .split 11 0x65432153532150215410321021535321502132102153 0 7 (145762199388343) box21110_4_gram7 box21110_4_gram8
private theorem box21110_4_gram6_checked : box21110_4_gram6.checkToFrom row21110Orientation.signs (fun _ => false) box21110_4_gram5_left = true :=
  Tree.checkToFrom_split_eq box21110_4_gram6_run box21110_4_gram6_left_eq box21110_4_gram6_right_eq box21110_4_gram7_checked box21110_4_gram8_checked

private def box21110_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram5_right.bind (run row21110Orientation.signs 15 0x213054103210927382317321502121307120321021303210213032102130))).map Grid.toRows)
private def box21110_4_gram11_run0 : Option (Grid 12) := box21110_4_gram11_run0Rows.map Grid.ofRows
private theorem box21110_4_gram11_run0_eq : (box21110_4_gram5_right.bind (run row21110Orientation.signs 15 0x213054103210927382317321502121307120321021303210213032102130)) = box21110_4_gram11_run0 := by decide +kernel

private theorem box21110_4_gram11_run : box21110_4_gram5_right.bind (run row21110Orientation.signs 15 0x213054103210927382317321502121307120321021303210213032102130) = box21110_4_gram11_run0 :=
  box21110_4_gram11_run0_eq

private def box21110_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_4_gram11_run0 0 0 0 7 (145762199388343) false).map Grid.toRows)
private def box21110_4_gram11_left : Option (Grid 12) := box21110_4_gram11_leftRows.map Grid.ofRows
private theorem box21110_4_gram11_left_eq : splitChild? row21110Orientation.signs box21110_4_gram11_run0 0 0 0 7 (145762199388343) false = box21110_4_gram11_left := by decide +kernel

private def box21110_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_4_gram11_run0 0 0 0 7 (145762199388343) true).map Grid.toRows)
private def box21110_4_gram11_right : Option (Grid 12) := box21110_4_gram11_rightRows.map Grid.ofRows
private theorem box21110_4_gram11_right_eq : splitChild? row21110Orientation.signs box21110_4_gram11_run0 0 0 0 7 (145762199388343) true = box21110_4_gram11_right := by decide +kernel

private def box21110_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram11_left.bind (run row21110Orientation.signs 8 0x90739043739093709073907273217120))).map Grid.toRows)
private def box21110_4_gram12_run0 : Option (Grid 12) := box21110_4_gram12_run0Rows.map Grid.ofRows
private theorem box21110_4_gram12_run0_eq : (box21110_4_gram11_left.bind (run row21110Orientation.signs 8 0x90739043739093709073907273217120)) = box21110_4_gram12_run0 := by decide +kernel

private theorem box21110_4_gram12_run : box21110_4_gram11_left.bind (run row21110Orientation.signs 8 0x90739043739093709073907273217120) = box21110_4_gram12_run0 :=
  box21110_4_gram12_run0_eq

def box21110_4_gram12 : Tree 12 := .close 8 0x90739043739093709073907273217120
private theorem box21110_4_gram12_checked : box21110_4_gram12.checkToFrom row21110Orientation.signs (fun _ => false) box21110_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box21110_4_gram12_run (by decide +kernel)

private def box21110_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram11_right.bind (run row21110Orientation.signs 10 0x8132827181328271927365438132827173217120))).map Grid.toRows)
private def box21110_4_gram13_run0 : Option (Grid 12) := box21110_4_gram13_run0Rows.map Grid.ofRows
private theorem box21110_4_gram13_run0_eq : (box21110_4_gram11_right.bind (run row21110Orientation.signs 10 0x8132827181328271927365438132827173217120)) = box21110_4_gram13_run0 := by decide +kernel

private theorem box21110_4_gram13_run : box21110_4_gram11_right.bind (run row21110Orientation.signs 10 0x8132827181328271927365438132827173217120) = box21110_4_gram13_run0 :=
  box21110_4_gram13_run0_eq

private def box21110_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_4_gram13_run0 0 0 1 2 (89925498969586) false).map Grid.toRows)
private def box21110_4_gram13_left : Option (Grid 12) := box21110_4_gram13_leftRows.map Grid.ofRows
private theorem box21110_4_gram13_left_eq : splitChild? row21110Orientation.signs box21110_4_gram13_run0 0 0 1 2 (89925498969586) false = box21110_4_gram13_left := by decide +kernel

private def box21110_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_4_gram13_run0 0 0 1 2 (89925498969586) true).map Grid.toRows)
private def box21110_4_gram13_right : Option (Grid 12) := box21110_4_gram13_rightRows.map Grid.ofRows
private theorem box21110_4_gram13_right_eq : splitChild? row21110Orientation.signs box21110_4_gram13_run0 0 0 1 2 (89925498969586) true = box21110_4_gram13_right := by decide +kernel

private def box21110_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram13_left.bind (run row21110Orientation.signs 32 0xa8b6a854845385328271a690a4909640864086baa6b8a854a05484536052904285328132867182717621a690a490964086408540a0549273845365436052934290428532813280328271a051634061405410a495a154957392736543635260526542934295327532543165217321532150219240712042103210))).map Grid.toRows)
private def box21110_4_gram14_run0 : Option (Grid 12) := box21110_4_gram14_run0Rows.map Grid.ofRows
private theorem box21110_4_gram14_run0_eq : (box21110_4_gram13_left.bind (run row21110Orientation.signs 32 0xa8b6a854845385328271a690a4909640864086baa6b8a854a05484536052904285328132867182717621a690a490964086408540a0549273845365436052934290428532813280328271a051634061405410a495a154957392736543635260526542934295327532543165217321532150219240712042103210)) = box21110_4_gram14_run0 := by decide +kernel

private def box21110_4_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram14_run0.bind (run row21110Orientation.signs 29 0xa8b6a854845385328271a690a4909640864086baa6b8a854a05484536052904285328132867182717621a690a490964086408540a05492738453))).map Grid.toRows)
private def box21110_4_gram14_run32 : Option (Grid 12) := box21110_4_gram14_run32Rows.map Grid.ofRows
private theorem box21110_4_gram14_run32_eq : (box21110_4_gram14_run0.bind (run row21110Orientation.signs 29 0xa8b6a854845385328271a690a4909640864086baa6b8a854a05484536052904285328132867182717621a690a490964086408540a05492738453)) = box21110_4_gram14_run32 := by decide +kernel

private theorem box21110_4_gram14_run : box21110_4_gram13_left.bind (run row21110Orientation.signs 61 0xa8b6a854845385328271a690a4909640864086baa6b8a854a05484536052904285328132867182717621a690a490964086408540a0549273845365436052934290428532813280328271a051634061405410a495a154957392736543635260526542934295327532543165217321532150219240712042103210) = box21110_4_gram14_run32 :=
  run_from_eq row21110Orientation.signs 32 29 0xa8b6a854845385328271a690a4909640864086baa6b8a854a05484536052904285328132867182717621a690a490964086408540a0549273845365436052934290428532813280328271a051634061405410a495a154957392736543635260526542934295327532543165217321532150219240712042103210 box21110_4_gram14_run0_eq (box21110_4_gram14_run32_eq)

def box21110_4_gram14 : Tree 12 := .close 61 0xa8b6a854845385328271a690a4909640864086baa6b8a854a05484536052904285328132867182717621a690a490964086408540a0549273845365436052934290428532813280328271a051634061405410a495a154957392736543635260526542934295327532543165217321532150219240712042103210
private theorem box21110_4_gram14_checked : box21110_4_gram14.checkToFrom row21110Orientation.signs (fun _ => false) box21110_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box21110_4_gram14_run (by decide +kernel)

private def box21110_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram13_right.bind (run row21110Orientation.signs 32 0xb2a5b5a4a294b58492739342b26142317321a490614021307120541042103210a4b8b486b1a5a1957385b175b584a854a154a054b2839273b463845360529342904295328532753286718271a05142317621652173215321502186409540854063408240614021307120541042103210a4957385b38495739273907380736052654293429042953275328432913281327132827185315431823142316521732153215021213071203210))).map Grid.toRows)
private def box21110_4_gram15_run0 : Option (Grid 12) := box21110_4_gram15_run0Rows.map Grid.ofRows
private theorem box21110_4_gram15_run0_eq : (box21110_4_gram13_right.bind (run row21110Orientation.signs 32 0xb2a5b5a4a294b58492739342b26142317321a490614021307120541042103210a4b8b486b1a5a1957385b175b584a854a154a054b2839273b463845360529342904295328532753286718271a05142317621652173215321502186409540854063408240614021307120541042103210a4957385b38495739273907380736052654293429042953275328432913281327132827185315431823142316521732153215021213071203210)) = box21110_4_gram15_run0 := by decide +kernel

private def box21110_4_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram15_run0.bind (run row21110Orientation.signs 32 0xb2a5b5a4a294b58492739342b26142317321a490614021307120541042103210a4b8b486b1a5a1957385b175b584a854a154a054b2839273b463845360529342904295328532753286718271a05142317621652173215321502186409540854063408240614021307120))).map Grid.toRows)
private def box21110_4_gram15_run32 : Option (Grid 12) := box21110_4_gram15_run32Rows.map Grid.ofRows
private theorem box21110_4_gram15_run32_eq : (box21110_4_gram15_run0.bind (run row21110Orientation.signs 32 0xb2a5b5a4a294b58492739342b26142317321a490614021307120541042103210a4b8b486b1a5a1957385b175b584a854a154a054b2839273b463845360529342904295328532753286718271a05142317621652173215321502186409540854063408240614021307120)) = box21110_4_gram15_run32 := by decide +kernel

private def box21110_4_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram15_run32.bind (run row21110Orientation.signs 21 0xb2a5b5a4a294b58492739342b26142317321a490614021307120541042103210a4b8b486b1a5a1957385))).map Grid.toRows)
private def box21110_4_gram15_run64 : Option (Grid 12) := box21110_4_gram15_run64Rows.map Grid.ofRows
private theorem box21110_4_gram15_run64_eq : (box21110_4_gram15_run32.bind (run row21110Orientation.signs 21 0xb2a5b5a4a294b58492739342b26142317321a490614021307120541042103210a4b8b486b1a5a1957385)) = box21110_4_gram15_run64 := by decide +kernel

private theorem box21110_4_gram15_run : box21110_4_gram13_right.bind (run row21110Orientation.signs 85 0xb2a5b5a4a294b58492739342b26142317321a490614021307120541042103210a4b8b486b1a5a1957385b175b584a854a154a054b2839273b463845360529342904295328532753286718271a05142317621652173215321502186409540854063408240614021307120541042103210a4957385b38495739273907380736052654293429042953275328432913281327132827185315431823142316521732153215021213071203210) = box21110_4_gram15_run64 :=
  run_from_eq row21110Orientation.signs 32 53 0xb2a5b5a4a294b58492739342b26142317321a490614021307120541042103210a4b8b486b1a5a1957385b175b584a854a154a054b2839273b463845360529342904295328532753286718271a05142317621652173215321502186409540854063408240614021307120541042103210a4957385b38495739273907380736052654293429042953275328432913281327132827185315431823142316521732153215021213071203210 box21110_4_gram15_run0_eq (run_from_eq row21110Orientation.signs 32 21 0xb2a5b5a4a294b58492739342b26142317321a490614021307120541042103210a4b8b486b1a5a1957385b175b584a854a154a054b2839273b463845360529342904295328532753286718271a05142317621652173215321502186409540854063408240614021307120 box21110_4_gram15_run32_eq (box21110_4_gram15_run64_eq))

def box21110_4_gram15 : Tree 12 := .close 85 0xb2a5b5a4a294b58492739342b26142317321a490614021307120541042103210a4b8b486b1a5a1957385b175b584a854a154a054b2839273b463845360529342904295328532753286718271a05142317621652173215321502186409540854063408240614021307120541042103210a4957385b38495739273907380736052654293429042953275328432913281327132827185315431823142316521732153215021213071203210
private theorem box21110_4_gram15_checked : box21110_4_gram15.checkToFrom row21110Orientation.signs (fun _ => false) box21110_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box21110_4_gram15_run (by decide +kernel)

def box21110_4_gram13 : Tree 12 := .split 10 0x8132827181328271927365438132827173217120 1 2 (89925498969586) box21110_4_gram14 box21110_4_gram15
private theorem box21110_4_gram13_checked : box21110_4_gram13.checkToFrom row21110Orientation.signs (fun _ => false) box21110_4_gram11_right = true :=
  Tree.checkToFrom_split_eq box21110_4_gram13_run box21110_4_gram13_left_eq box21110_4_gram13_right_eq box21110_4_gram14_checked box21110_4_gram15_checked

def box21110_4_gram11 : Tree 12 := .split 15 0x213054103210927382317321502121307120321021303210213032102130 0 7 (145762199388343) box21110_4_gram12 box21110_4_gram13
private theorem box21110_4_gram11_checked : box21110_4_gram11.checkToFrom row21110Orientation.signs (fun _ => false) box21110_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box21110_4_gram11_run box21110_4_gram11_left_eq box21110_4_gram11_right_eq box21110_4_gram12_checked box21110_4_gram13_checked

def box21110_4_gram5 : Tree 12 := .split 0 0x0 1 2 (79665673158649) box21110_4_gram6 box21110_4_gram11
theorem box21110_4_gram5_checked : box21110_4_gram5.checkToFrom row21110Orientation.signs (fun _ => false) box21110_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box21110_4_gram5_run box21110_4_gram5_left_eq box21110_4_gram5_right_eq box21110_4_gram6_checked box21110_4_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
