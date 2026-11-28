module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box06.Bounds

/-! # Gram checks for row 21110 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21110_6_gram5_run : box21110_6_gram4_left.bind (run row21110Orientation.signs 0 0x0) = box21110_6_gram4_left :=
  run_from_zero row21110Orientation.signs 0 box21110_6_gram4_left

private def box21110_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_6_gram4_left 0 0 1 2 (81195570109521) false).map Grid.toRows)
private def box21110_6_gram5_left : Option (Grid 12) := box21110_6_gram5_leftRows.map Grid.ofRows
private theorem box21110_6_gram5_left_eq : splitChild? row21110Orientation.signs box21110_6_gram4_left 0 0 1 2 (81195570109521) false = box21110_6_gram5_left := by decide +kernel

private def box21110_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_6_gram4_left 0 0 1 2 (81195570109521) true).map Grid.toRows)
private def box21110_6_gram5_right : Option (Grid 12) := box21110_6_gram5_rightRows.map Grid.ofRows
private theorem box21110_6_gram5_right_eq : splitChild? row21110Orientation.signs box21110_6_gram4_left 0 0 1 2 (81195570109521) true = box21110_6_gram5_right := by decide +kernel

private def box21110_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram5_left.bind (run row21110Orientation.signs 20 0x60526543634021536052532150215410321021536543532150215410321021535321502132102153))).map Grid.toRows)
private def box21110_6_gram6_run0 : Option (Grid 12) := box21110_6_gram6_run0Rows.map Grid.ofRows
private theorem box21110_6_gram6_run0_eq : (box21110_6_gram5_left.bind (run row21110Orientation.signs 20 0x60526543634021536052532150215410321021536543532150215410321021535321502132102153)) = box21110_6_gram6_run0 := by decide +kernel

private theorem box21110_6_gram6_run : box21110_6_gram5_left.bind (run row21110Orientation.signs 20 0x60526543634021536052532150215410321021536543532150215410321021535321502132102153) = box21110_6_gram6_run0 :=
  box21110_6_gram6_run0_eq

private def box21110_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_6_gram6_run0 0 0 0 7 (146565271194248) false).map Grid.toRows)
private def box21110_6_gram6_left : Option (Grid 12) := box21110_6_gram6_leftRows.map Grid.ofRows
private theorem box21110_6_gram6_left_eq : splitChild? row21110Orientation.signs box21110_6_gram6_run0 0 0 0 7 (146565271194248) false = box21110_6_gram6_left := by decide +kernel

private def box21110_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_6_gram6_run0 0 0 0 7 (146565271194248) true).map Grid.toRows)
private def box21110_6_gram6_right : Option (Grid 12) := box21110_6_gram6_rightRows.map Grid.ofRows
private theorem box21110_6_gram6_right_eq : splitChild? row21110Orientation.signs box21110_6_gram6_run0 0 0 0 7 (146565271194248) true = box21110_6_gram6_right := by decide +kernel

private def box21110_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram6_left.bind (run row21110Orientation.signs 32 0x93709340907660727621769096406140907671947364745360727562904176217690749096409076719491329640907692739253605276219640614071949154905495737453654373517450634075207120))).map Grid.toRows)
private def box21110_6_gram7_run0 : Option (Grid 12) := box21110_6_gram7_run0Rows.map Grid.ofRows
private theorem box21110_6_gram7_run0_eq : (box21110_6_gram6_left.bind (run row21110Orientation.signs 32 0x93709340907660727621769096406140907671947364745360727562904176217690749096409076719491329640907692739253605276219640614071949154905495737453654373517450634075207120)) = box21110_6_gram7_run0 := by decide +kernel

private def box21110_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram7_run0.bind (run row21110Orientation.signs 9 0x937093409076607276217690964061409076))).map Grid.toRows)
private def box21110_6_gram7_run32 : Option (Grid 12) := box21110_6_gram7_run32Rows.map Grid.ofRows
private theorem box21110_6_gram7_run32_eq : (box21110_6_gram7_run0.bind (run row21110Orientation.signs 9 0x937093409076607276217690964061409076)) = box21110_6_gram7_run32 := by decide +kernel

private theorem box21110_6_gram7_run : box21110_6_gram6_left.bind (run row21110Orientation.signs 41 0x93709340907660727621769096406140907671947364745360727562904176217690749096409076719491329640907692739253605276219640614071949154905495737453654373517450634075207120) = box21110_6_gram7_run32 :=
  run_from_eq row21110Orientation.signs 32 9 0x93709340907660727621769096406140907671947364745360727562904176217690749096409076719491329640907692739253605276219640614071949154905495737453654373517450634075207120 box21110_6_gram7_run0_eq (box21110_6_gram7_run32_eq)

def box21110_6_gram7 : Tree 12 := .close 41 0x93709340907660727621769096406140907671947364745360727562904176217690749096409076719491329640907692739253605276219640614071949154905495737453654373517450634075207120
private theorem box21110_6_gram7_checked : box21110_6_gram7.checkToFrom row21110Orientation.signs (fun _ => false) box21110_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box21110_6_gram7_run (by decide +kernel)

private theorem box21110_6_gram8_run : box21110_6_gram6_right.bind (run row21110Orientation.signs 0 0x0) = box21110_6_gram6_right :=
  run_from_zero row21110Orientation.signs 0 box21110_6_gram6_right

private def box21110_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_6_gram6_right 0 0 1 2 (65753803333615) false).map Grid.toRows)
private def box21110_6_gram8_left : Option (Grid 12) := box21110_6_gram8_leftRows.map Grid.ofRows
private theorem box21110_6_gram8_left_eq : splitChild? row21110Orientation.signs box21110_6_gram6_right 0 0 1 2 (65753803333615) false = box21110_6_gram8_left := by decide +kernel

private def box21110_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_6_gram6_right 0 0 1 2 (65753803333615) true).map Grid.toRows)
private def box21110_6_gram8_right : Option (Grid 12) := box21110_6_gram8_rightRows.map Grid.ofRows
private theorem box21110_6_gram8_right_eq : splitChild? row21110Orientation.signs box21110_6_gram6_right 0 0 1 2 (65753803333615) true = box21110_6_gram8_right := by decide +kernel

private def box21110_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram8_left.bind (run row21110Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21110_6_gram9_run0 : Option (Grid 12) := box21110_6_gram9_run0Rows.map Grid.ofRows
private theorem box21110_6_gram9_run0_eq : (box21110_6_gram8_left.bind (run row21110Orientation.signs 2 0x31203251)) = box21110_6_gram9_run0 := by decide +kernel

private theorem box21110_6_gram9_run : box21110_6_gram8_left.bind (run row21110Orientation.signs 2 0x31203251) = box21110_6_gram9_run0 :=
  box21110_6_gram9_run0_eq

def box21110_6_gram9 : Tree 12 := .close 2 0x31203251
private theorem box21110_6_gram9_checked : box21110_6_gram9.checkToFrom row21110Orientation.signs (fun _ => false) box21110_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box21110_6_gram9_run (by decide +kernel)

private def box21110_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram8_right.bind (run row21110Orientation.signs 32 0x9076a154605296409076a49565437621964095406340605290766543964063406140907660529532904196405410915490549573927392536543753242317621732153215021712042103210))).map Grid.toRows)
private def box21110_6_gram10_run0 : Option (Grid 12) := box21110_6_gram10_run0Rows.map Grid.ofRows
private theorem box21110_6_gram10_run0_eq : (box21110_6_gram8_right.bind (run row21110Orientation.signs 32 0x9076a154605296409076a49565437621964095406340605290766543964063406140907660529532904196405410915490549573927392536543753242317621732153215021712042103210)) = box21110_6_gram10_run0 := by decide +kernel

private def box21110_6_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram10_run0.bind (run row21110Orientation.signs 6 0x9076a154605296409076a495))).map Grid.toRows)
private def box21110_6_gram10_run32 : Option (Grid 12) := box21110_6_gram10_run32Rows.map Grid.ofRows
private theorem box21110_6_gram10_run32_eq : (box21110_6_gram10_run0.bind (run row21110Orientation.signs 6 0x9076a154605296409076a495)) = box21110_6_gram10_run32 := by decide +kernel

private theorem box21110_6_gram10_run : box21110_6_gram8_right.bind (run row21110Orientation.signs 38 0x9076a154605296409076a49565437621964095406340605290766543964063406140907660529532904196405410915490549573927392536543753242317621732153215021712042103210) = box21110_6_gram10_run32 :=
  run_from_eq row21110Orientation.signs 32 6 0x9076a154605296409076a49565437621964095406340605290766543964063406140907660529532904196405410915490549573927392536543753242317621732153215021712042103210 box21110_6_gram10_run0_eq (box21110_6_gram10_run32_eq)

private def box21110_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_6_gram10_run32 0 0 0 7 (156533381743047) false).map Grid.toRows)
private def box21110_6_gram10_left : Option (Grid 12) := box21110_6_gram10_leftRows.map Grid.ofRows
private theorem box21110_6_gram10_left_eq : splitChild? row21110Orientation.signs box21110_6_gram10_run32 0 0 0 7 (156533381743047) false = box21110_6_gram10_left := by decide +kernel

private def box21110_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_6_gram10_run32 0 0 0 7 (156533381743047) true).map Grid.toRows)
private def box21110_6_gram10_right : Option (Grid 12) := box21110_6_gram10_rightRows.map Grid.ofRows
private theorem box21110_6_gram10_right_eq : splitChild? row21110Orientation.signs box21110_6_gram10_run32 0 0 0 7 (156533381743047) true = box21110_6_gram10_right := by decide +kernel

private def box21110_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram10_left.bind (run row21110Orientation.signs 32 0xa0b6b084a054b083a690a490b486b38690768475a05460727532867176217690a49074907390964086407340634061409076845360727462853280328271a0517690))).map Grid.toRows)
private def box21110_6_gram11_run0 : Option (Grid 12) := box21110_6_gram11_run0Rows.map Grid.ofRows
private theorem box21110_6_gram11_run0_eq : (box21110_6_gram10_left.bind (run row21110Orientation.signs 32 0xa0b6b084a054b083a690a490b486b38690768475a05460727532867176217690a49074907390964086407340634061409076845360727462853280328271a0517690)) = box21110_6_gram11_run0 := by decide +kernel

private def box21110_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram11_run0.bind (run row21110Orientation.signs 1 0xa0b6))).map Grid.toRows)
private def box21110_6_gram11_run32 : Option (Grid 12) := box21110_6_gram11_run32Rows.map Grid.ofRows
private theorem box21110_6_gram11_run32_eq : (box21110_6_gram11_run0.bind (run row21110Orientation.signs 1 0xa0b6)) = box21110_6_gram11_run32 := by decide +kernel

private theorem box21110_6_gram11_run : box21110_6_gram10_left.bind (run row21110Orientation.signs 33 0xa0b6b084a054b083a690a490b486b38690768475a05460727532867176217690a49074907390964086407340634061409076845360727462853280328271a0517690) = box21110_6_gram11_run32 :=
  run_from_eq row21110Orientation.signs 32 1 0xa0b6b084a054b083a690a490b486b38690768475a05460727532867176217690a49074907390964086407340634061409076845360727462853280328271a0517690 box21110_6_gram11_run0_eq (box21110_6_gram11_run32_eq)

def box21110_6_gram11 : Tree 12 := .close 33 0xa0b6b084a054b083a690a490b486b38690768475a05460727532867176217690a49074907390964086407340634061409076845360727462853280328271a0517690
private theorem box21110_6_gram11_checked : box21110_6_gram11.checkToFrom row21110Orientation.signs (fun _ => false) box21110_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box21110_6_gram11_run (by decide +kernel)

private def box21110_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram10_right.bind (run row21110Orientation.signs 32 0x9387739593857385987585a49854935495a385a3a4538453853275328261a49086baa6b8a3b8a8b6b3969076738585a4a854a354a0548453a6b0b9a0a690a490864086baa6b8a8b685a4a854a054b08384538043b3a26052a690a490a64096408640954086bab2a6907685a480a4a854a354a254a0548453a25365437621a690a490a640964063406140907685a4a354a0546052a49096409076a05465437621a490a3509640634061409076a0546052a49096409076a0548453654385328271a251a05176219640634061407120))).map Grid.toRows)
private def box21110_6_gram12_run0 : Option (Grid 12) := box21110_6_gram12_run0Rows.map Grid.ofRows
private theorem box21110_6_gram12_run0_eq : (box21110_6_gram10_right.bind (run row21110Orientation.signs 32 0x9387739593857385987585a49854935495a385a3a4538453853275328261a49086baa6b8a3b8a8b6b3969076738585a4a854a354a0548453a6b0b9a0a690a490864086baa6b8a8b685a4a854a054b08384538043b3a26052a690a490a64096408640954086bab2a6907685a480a4a854a354a254a0548453a25365437621a690a490a640964063406140907685a4a354a0546052a49096409076a05465437621a490a3509640634061409076a0546052a49096409076a0548453654385328271a251a05176219640634061407120)) = box21110_6_gram12_run0 := by decide +kernel

private def box21110_6_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram12_run0.bind (run row21110Orientation.signs 32 0x9387739593857385987585a49854935495a385a3a4538453853275328261a49086baa6b8a3b8a8b6b3969076738585a4a854a354a0548453a6b0b9a0a690a490864086baa6b8a8b685a4a854a054b08384538043b3a26052a690a490a64096408640954086bab2a6907685a480a4a854a354a254a0548453a25365437621a690a490a640964063406140907685a4))).map Grid.toRows)
private def box21110_6_gram12_run32 : Option (Grid 12) := box21110_6_gram12_run32Rows.map Grid.ofRows
private theorem box21110_6_gram12_run32_eq : (box21110_6_gram12_run0.bind (run row21110Orientation.signs 32 0x9387739593857385987585a49854935495a385a3a4538453853275328261a49086baa6b8a3b8a8b6b3969076738585a4a854a354a0548453a6b0b9a0a690a490864086baa6b8a8b685a4a854a054b08384538043b3a26052a690a490a64096408640954086bab2a6907685a480a4a854a354a254a0548453a25365437621a690a490a640964063406140907685a4)) = box21110_6_gram12_run32 := by decide +kernel

private def box21110_6_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram12_run32.bind (run row21110Orientation.signs 32 0x9387739593857385987585a49854935495a385a3a4538453853275328261a49086baa6b8a3b8a8b6b3969076738585a4a854a354a0548453a6b0b9a0a690a490864086baa6b8a8b685a4a854a054))).map Grid.toRows)
private def box21110_6_gram12_run64 : Option (Grid 12) := box21110_6_gram12_run64Rows.map Grid.ofRows
private theorem box21110_6_gram12_run64_eq : (box21110_6_gram12_run32.bind (run row21110Orientation.signs 32 0x9387739593857385987585a49854935495a385a3a4538453853275328261a49086baa6b8a3b8a8b6b3969076738585a4a854a354a0548453a6b0b9a0a690a490864086baa6b8a8b685a4a854a054)) = box21110_6_gram12_run64 := by decide +kernel

private def box21110_6_gram12_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram12_run64.bind (run row21110Orientation.signs 7 0x9387739593857385987585a49854))).map Grid.toRows)
private def box21110_6_gram12_run96 : Option (Grid 12) := box21110_6_gram12_run96Rows.map Grid.ofRows
private theorem box21110_6_gram12_run96_eq : (box21110_6_gram12_run64.bind (run row21110Orientation.signs 7 0x9387739593857385987585a49854)) = box21110_6_gram12_run96 := by decide +kernel

private theorem box21110_6_gram12_run : box21110_6_gram10_right.bind (run row21110Orientation.signs 103 0x9387739593857385987585a49854935495a385a3a4538453853275328261a49086baa6b8a3b8a8b6b3969076738585a4a854a354a0548453a6b0b9a0a690a490864086baa6b8a8b685a4a854a054b08384538043b3a26052a690a490a64096408640954086bab2a6907685a480a4a854a354a254a0548453a25365437621a690a490a640964063406140907685a4a354a0546052a49096409076a05465437621a490a3509640634061409076a0546052a49096409076a0548453654385328271a251a05176219640634061407120) = box21110_6_gram12_run96 :=
  run_from_eq row21110Orientation.signs 32 71 0x9387739593857385987585a49854935495a385a3a4538453853275328261a49086baa6b8a3b8a8b6b3969076738585a4a854a354a0548453a6b0b9a0a690a490864086baa6b8a8b685a4a854a054b08384538043b3a26052a690a490a64096408640954086bab2a6907685a480a4a854a354a254a0548453a25365437621a690a490a640964063406140907685a4a354a0546052a49096409076a05465437621a490a3509640634061409076a0546052a49096409076a0548453654385328271a251a05176219640634061407120 box21110_6_gram12_run0_eq (run_from_eq row21110Orientation.signs 32 39 0x9387739593857385987585a49854935495a385a3a4538453853275328261a49086baa6b8a3b8a8b6b3969076738585a4a854a354a0548453a6b0b9a0a690a490864086baa6b8a8b685a4a854a054b08384538043b3a26052a690a490a64096408640954086bab2a6907685a480a4a854a354a254a0548453a25365437621a690a490a640964063406140907685a4 box21110_6_gram12_run32_eq (run_from_eq row21110Orientation.signs 32 7 0x9387739593857385987585a49854935495a385a3a4538453853275328261a49086baa6b8a3b8a8b6b3969076738585a4a854a354a0548453a6b0b9a0a690a490864086baa6b8a8b685a4a854a054 box21110_6_gram12_run64_eq (box21110_6_gram12_run96_eq)))

def box21110_6_gram12 : Tree 12 := .close 103 0x9387739593857385987585a49854935495a385a3a4538453853275328261a49086baa6b8a3b8a8b6b3969076738585a4a854a354a0548453a6b0b9a0a690a490864086baa6b8a8b685a4a854a054b08384538043b3a26052a690a490a64096408640954086bab2a6907685a480a4a854a354a254a0548453a25365437621a690a490a640964063406140907685a4a354a0546052a49096409076a05465437621a490a3509640634061409076a0546052a49096409076a0548453654385328271a251a05176219640634061407120
private theorem box21110_6_gram12_checked : box21110_6_gram12.checkToFrom row21110Orientation.signs (fun _ => false) box21110_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box21110_6_gram12_run (by decide +kernel)

def box21110_6_gram10 : Tree 12 := .split 38 0x9076a154605296409076a49565437621964095406340605290766543964063406140907660529532904196405410915490549573927392536543753242317621732153215021712042103210 0 7 (156533381743047) box21110_6_gram11 box21110_6_gram12
private theorem box21110_6_gram10_checked : box21110_6_gram10.checkToFrom row21110Orientation.signs (fun _ => false) box21110_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box21110_6_gram10_run box21110_6_gram10_left_eq box21110_6_gram10_right_eq box21110_6_gram11_checked box21110_6_gram12_checked

def box21110_6_gram8 : Tree 12 := .split 0 0x0 1 2 (65753803333615) box21110_6_gram9 box21110_6_gram10
private theorem box21110_6_gram8_checked : box21110_6_gram8.checkToFrom row21110Orientation.signs (fun _ => false) box21110_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box21110_6_gram8_run box21110_6_gram8_left_eq box21110_6_gram8_right_eq box21110_6_gram9_checked box21110_6_gram10_checked

def box21110_6_gram6 : Tree 12 := .split 20 0x60526543634021536052532150215410321021536543532150215410321021535321502132102153 0 7 (146565271194248) box21110_6_gram7 box21110_6_gram8
private theorem box21110_6_gram6_checked : box21110_6_gram6.checkToFrom row21110Orientation.signs (fun _ => false) box21110_6_gram5_left = true :=
  Tree.checkToFrom_split_eq box21110_6_gram6_run box21110_6_gram6_left_eq box21110_6_gram6_right_eq box21110_6_gram7_checked box21110_6_gram8_checked

private def box21110_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram5_right.bind (run row21110Orientation.signs 13 0x2130541032109273713273215021213071203210213032102130))).map Grid.toRows)
private def box21110_6_gram13_run0 : Option (Grid 12) := box21110_6_gram13_run0Rows.map Grid.ofRows
private theorem box21110_6_gram13_run0_eq : (box21110_6_gram5_right.bind (run row21110Orientation.signs 13 0x2130541032109273713273215021213071203210213032102130)) = box21110_6_gram13_run0 := by decide +kernel

private theorem box21110_6_gram13_run : box21110_6_gram5_right.bind (run row21110Orientation.signs 13 0x2130541032109273713273215021213071203210213032102130) = box21110_6_gram13_run0 :=
  box21110_6_gram13_run0_eq

private def box21110_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_6_gram13_run0 0 0 0 7 (146565271194248) false).map Grid.toRows)
private def box21110_6_gram13_left : Option (Grid 12) := box21110_6_gram13_leftRows.map Grid.ofRows
private theorem box21110_6_gram13_left_eq : splitChild? row21110Orientation.signs box21110_6_gram13_run0 0 0 0 7 (146565271194248) false = box21110_6_gram13_left := by decide +kernel

private def box21110_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_6_gram13_run0 0 0 0 7 (146565271194248) true).map Grid.toRows)
private def box21110_6_gram13_right : Option (Grid 12) := box21110_6_gram13_rightRows.map Grid.ofRows
private theorem box21110_6_gram13_right_eq : splitChild? row21110Orientation.signs box21110_6_gram13_run0 0 0 0 7 (146565271194248) true = box21110_6_gram13_right := by decide +kernel

private def box21110_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram13_left.bind (run row21110Orientation.signs 19 0x9470748570948573907374907390854093409073845374539072803285715371827173217120))).map Grid.toRows)
private def box21110_6_gram14_run0 : Option (Grid 12) := box21110_6_gram14_run0Rows.map Grid.ofRows
private theorem box21110_6_gram14_run0_eq : (box21110_6_gram13_left.bind (run row21110Orientation.signs 19 0x9470748570948573907374907390854093409073845374539072803285715371827173217120)) = box21110_6_gram14_run0 := by decide +kernel

private theorem box21110_6_gram14_run : box21110_6_gram13_left.bind (run row21110Orientation.signs 19 0x9470748570948573907374907390854093409073845374539072803285715371827173217120) = box21110_6_gram14_run0 :=
  box21110_6_gram14_run0_eq

def box21110_6_gram14 : Tree 12 := .close 19 0x9470748570948573907374907390854093409073845374539072803285715371827173217120
private theorem box21110_6_gram14_checked : box21110_6_gram14.checkToFrom row21110Orientation.signs (fun _ => false) box21110_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box21110_6_gram14_run (by decide +kernel)

private def box21110_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram13_right.bind (run row21110Orientation.signs 5 0x92736543732161407120))).map Grid.toRows)
private def box21110_6_gram15_run0 : Option (Grid 12) := box21110_6_gram15_run0Rows.map Grid.ofRows
private theorem box21110_6_gram15_run0_eq : (box21110_6_gram13_right.bind (run row21110Orientation.signs 5 0x92736543732161407120)) = box21110_6_gram15_run0 := by decide +kernel

private theorem box21110_6_gram15_run : box21110_6_gram13_right.bind (run row21110Orientation.signs 5 0x92736543732161407120) = box21110_6_gram15_run0 :=
  box21110_6_gram15_run0_eq

private def box21110_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_6_gram15_run0 0 0 1 2 (91402475622385) false).map Grid.toRows)
private def box21110_6_gram15_left : Option (Grid 12) := box21110_6_gram15_leftRows.map Grid.ofRows
private theorem box21110_6_gram15_left_eq : splitChild? row21110Orientation.signs box21110_6_gram15_run0 0 0 1 2 (91402475622385) false = box21110_6_gram15_left := by decide +kernel

private def box21110_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_6_gram15_run0 0 0 1 2 (91402475622385) true).map Grid.toRows)
private def box21110_6_gram15_right : Option (Grid 12) := box21110_6_gram15_rightRows.map Grid.ofRows
private theorem box21110_6_gram15_right_eq : splitChild? row21110Orientation.signs box21110_6_gram15_run0 0 0 1 2 (91402475622385) true = box21110_6_gram15_right := by decide +kernel

private def box21110_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram15_left.bind (run row21110Orientation.signs 32 0xa8b6a854a690a49086baa6b8a8b6a854a05484538532867182717621a690a4909640864085406140a05484536052a490a054654390428532813280328271a05163405410a495a154957392736052654293429532753254318231423165217321532150219240712042103210))).map Grid.toRows)
private def box21110_6_gram16_run0 : Option (Grid 12) := box21110_6_gram16_run0Rows.map Grid.ofRows
private theorem box21110_6_gram16_run0_eq : (box21110_6_gram15_left.bind (run row21110Orientation.signs 32 0xa8b6a854a690a49086baa6b8a8b6a854a05484538532867182717621a690a4909640864085406140a05484536052a490a054654390428532813280328271a05163405410a495a154957392736052654293429532753254318231423165217321532150219240712042103210)) = box21110_6_gram16_run0 := by decide +kernel

private def box21110_6_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram16_run0.bind (run row21110Orientation.signs 22 0xa8b6a854a690a49086baa6b8a8b6a854a05484538532867182717621a690a4909640864085406140a0548453))).map Grid.toRows)
private def box21110_6_gram16_run32 : Option (Grid 12) := box21110_6_gram16_run32Rows.map Grid.ofRows
private theorem box21110_6_gram16_run32_eq : (box21110_6_gram16_run0.bind (run row21110Orientation.signs 22 0xa8b6a854a690a49086baa6b8a8b6a854a05484538532867182717621a690a4909640864085406140a0548453)) = box21110_6_gram16_run32 := by decide +kernel

private theorem box21110_6_gram16_run : box21110_6_gram15_left.bind (run row21110Orientation.signs 54 0xa8b6a854a690a49086baa6b8a8b6a854a05484538532867182717621a690a4909640864085406140a05484536052a490a054654390428532813280328271a05163405410a495a154957392736052654293429532753254318231423165217321532150219240712042103210) = box21110_6_gram16_run32 :=
  run_from_eq row21110Orientation.signs 32 22 0xa8b6a854a690a49086baa6b8a8b6a854a05484538532867182717621a690a4909640864085406140a05484536052a490a054654390428532813280328271a05163405410a495a154957392736052654293429532753254318231423165217321532150219240712042103210 box21110_6_gram16_run0_eq (box21110_6_gram16_run32_eq)

def box21110_6_gram16 : Tree 12 := .close 54 0xa8b6a854a690a49086baa6b8a8b6a854a05484538532867182717621a690a4909640864085406140a05484536052a490a054654390428532813280328271a05163405410a495a154957392736052654293429532753254318231423165217321532150219240712042103210
private theorem box21110_6_gram16_checked : box21110_6_gram16.checkToFrom row21110Orientation.signs (fun _ => false) box21110_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box21110_6_gram16_run (by decide +kernel)

private def box21110_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram15_right.bind (run row21110Orientation.signs 32 0xb0a6a6b5b5a4b584b084a05484536052857180316521a690a4909640854061402130712054103210b486a054845360529042853275328132713286718271a05176216521532150218640614021307120541042103210a495738595739273807384536052654293429532853275328132713282715431823142316521732153215021213071203210))).map Grid.toRows)
private def box21110_6_gram17_run0 : Option (Grid 12) := box21110_6_gram17_run0Rows.map Grid.ofRows
private theorem box21110_6_gram17_run0_eq : (box21110_6_gram15_right.bind (run row21110Orientation.signs 32 0xb0a6a6b5b5a4b584b084a05484536052857180316521a690a4909640854061402130712054103210b486a054845360529042853275328132713286718271a05176216521532150218640614021307120541042103210a495738595739273807384536052654293429532853275328132713282715431823142316521732153215021213071203210)) = box21110_6_gram17_run0 := by decide +kernel

private def box21110_6_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram17_run0.bind (run row21110Orientation.signs 32 0xb0a6a6b5b5a4b584b084a05484536052857180316521a690a4909640854061402130712054103210b486a054845360529042853275328132713286718271a0517621652153215021))).map Grid.toRows)
private def box21110_6_gram17_run32 : Option (Grid 12) := box21110_6_gram17_run32Rows.map Grid.ofRows
private theorem box21110_6_gram17_run32_eq : (box21110_6_gram17_run0.bind (run row21110Orientation.signs 32 0xb0a6a6b5b5a4b584b084a05484536052857180316521a690a4909640854061402130712054103210b486a054845360529042853275328132713286718271a0517621652153215021)) = box21110_6_gram17_run32 := by decide +kernel

private def box21110_6_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram17_run32.bind (run row21110Orientation.signs 4 0xb0a6a6b5b5a4b584))).map Grid.toRows)
private def box21110_6_gram17_run64 : Option (Grid 12) := box21110_6_gram17_run64Rows.map Grid.ofRows
private theorem box21110_6_gram17_run64_eq : (box21110_6_gram17_run32.bind (run row21110Orientation.signs 4 0xb0a6a6b5b5a4b584)) = box21110_6_gram17_run64 := by decide +kernel

private theorem box21110_6_gram17_run : box21110_6_gram15_right.bind (run row21110Orientation.signs 68 0xb0a6a6b5b5a4b584b084a05484536052857180316521a690a4909640854061402130712054103210b486a054845360529042853275328132713286718271a05176216521532150218640614021307120541042103210a495738595739273807384536052654293429532853275328132713282715431823142316521732153215021213071203210) = box21110_6_gram17_run64 :=
  run_from_eq row21110Orientation.signs 32 36 0xb0a6a6b5b5a4b584b084a05484536052857180316521a690a4909640854061402130712054103210b486a054845360529042853275328132713286718271a05176216521532150218640614021307120541042103210a495738595739273807384536052654293429532853275328132713282715431823142316521732153215021213071203210 box21110_6_gram17_run0_eq (run_from_eq row21110Orientation.signs 32 4 0xb0a6a6b5b5a4b584b084a05484536052857180316521a690a4909640854061402130712054103210b486a054845360529042853275328132713286718271a0517621652153215021 box21110_6_gram17_run32_eq (box21110_6_gram17_run64_eq))

def box21110_6_gram17 : Tree 12 := .close 68 0xb0a6a6b5b5a4b584b084a05484536052857180316521a690a4909640854061402130712054103210b486a054845360529042853275328132713286718271a05176216521532150218640614021307120541042103210a495738595739273807384536052654293429532853275328132713282715431823142316521732153215021213071203210
private theorem box21110_6_gram17_checked : box21110_6_gram17.checkToFrom row21110Orientation.signs (fun _ => false) box21110_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box21110_6_gram17_run (by decide +kernel)

def box21110_6_gram15 : Tree 12 := .split 5 0x92736543732161407120 1 2 (91402475622385) box21110_6_gram16 box21110_6_gram17
private theorem box21110_6_gram15_checked : box21110_6_gram15.checkToFrom row21110Orientation.signs (fun _ => false) box21110_6_gram13_right = true :=
  Tree.checkToFrom_split_eq box21110_6_gram15_run box21110_6_gram15_left_eq box21110_6_gram15_right_eq box21110_6_gram16_checked box21110_6_gram17_checked

def box21110_6_gram13 : Tree 12 := .split 13 0x2130541032109273713273215021213071203210213032102130 0 7 (146565271194248) box21110_6_gram14 box21110_6_gram15
private theorem box21110_6_gram13_checked : box21110_6_gram13.checkToFrom row21110Orientation.signs (fun _ => false) box21110_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box21110_6_gram13_run box21110_6_gram13_left_eq box21110_6_gram13_right_eq box21110_6_gram14_checked box21110_6_gram15_checked

def box21110_6_gram5 : Tree 12 := .split 0 0x0 1 2 (81195570109521) box21110_6_gram6 box21110_6_gram13
theorem box21110_6_gram5_checked : box21110_6_gram5.checkToFrom row21110Orientation.signs (fun _ => false) box21110_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box21110_6_gram5_run box21110_6_gram5_left_eq box21110_6_gram5_right_eq box21110_6_gram6_checked box21110_6_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
