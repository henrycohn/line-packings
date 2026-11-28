module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box12.Bounds

/-! # Gram checks for row 21109 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21109_12_gram6_run : box21109_12_gram5_left.bind (run row21109Orientation.signs 0 0x0) = box21109_12_gram5_left :=
  run_from_zero row21109Orientation.signs 0 box21109_12_gram5_left

private def box21109_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_12_gram5_left 0 0 0 7 (159524835336921) false).map Grid.toRows)
private def box21109_12_gram6_left : Option (Grid 12) := box21109_12_gram6_leftRows.map Grid.ofRows
private theorem box21109_12_gram6_left_eq : splitChild? row21109Orientation.signs box21109_12_gram5_left 0 0 0 7 (159524835336921) false = box21109_12_gram6_left := by decide +kernel

private def box21109_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_12_gram5_left 0 0 0 7 (159524835336921) true).map Grid.toRows)
private def box21109_12_gram6_right : Option (Grid 12) := box21109_12_gram6_rightRows.map Grid.ofRows
private theorem box21109_12_gram6_right_eq : splitChild? row21109Orientation.signs box21109_12_gram5_left 0 0 0 7 (159524835336921) true = box21109_12_gram6_right := by decide +kernel

private def box21109_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_12_gram6_left.bind (run row21109Orientation.signs 25 0x6340614060526543634060526543634060526543634090b7b0726052904191b7b187b087b175b57365437351634075207120))).map Grid.toRows)
private def box21109_12_gram7_run0 : Option (Grid 12) := box21109_12_gram7_run0Rows.map Grid.ofRows
private theorem box21109_12_gram7_run0_eq : (box21109_12_gram6_left.bind (run row21109Orientation.signs 25 0x6340614060526543634060526543634060526543634090b7b0726052904191b7b187b087b175b57365437351634075207120)) = box21109_12_gram7_run0 := by decide +kernel

private theorem box21109_12_gram7_run : box21109_12_gram6_left.bind (run row21109Orientation.signs 25 0x6340614060526543634060526543634060526543634090b7b0726052904191b7b187b087b175b57365437351634075207120) = box21109_12_gram7_run0 :=
  box21109_12_gram7_run0_eq

private def box21109_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_12_gram7_run0 0 0 1 2 (73336734555358) false).map Grid.toRows)
private def box21109_12_gram7_left : Option (Grid 12) := box21109_12_gram7_leftRows.map Grid.ofRows
private theorem box21109_12_gram7_left_eq : splitChild? row21109Orientation.signs box21109_12_gram7_run0 0 0 1 2 (73336734555358) false = box21109_12_gram7_left := by decide +kernel

private def box21109_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_12_gram7_run0 0 0 1 2 (73336734555358) true).map Grid.toRows)
private def box21109_12_gram7_right : Option (Grid 12) := box21109_12_gram7_rightRows.map Grid.ofRows
private theorem box21109_12_gram7_right_eq : splitChild? row21109Orientation.signs box21109_12_gram7_run0 0 0 1 2 (73336734555358) true = box21109_12_gram7_right := by decide +kernel

private def box21109_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_12_gram7_left.bind (run row21109Orientation.signs 2 0x10323251))).map Grid.toRows)
private def box21109_12_gram8_run0 : Option (Grid 12) := box21109_12_gram8_run0Rows.map Grid.ofRows
private theorem box21109_12_gram8_run0_eq : (box21109_12_gram7_left.bind (run row21109Orientation.signs 2 0x10323251)) = box21109_12_gram8_run0 := by decide +kernel

private theorem box21109_12_gram8_run : box21109_12_gram7_left.bind (run row21109Orientation.signs 2 0x10323251) = box21109_12_gram8_run0 :=
  box21109_12_gram8_run0_eq

def box21109_12_gram8 : Tree 12 := .close 2 0x10323251
private theorem box21109_12_gram8_checked : box21109_12_gram8.checkToFrom row21109Orientation.signs (fun _ => false) box21109_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box21109_12_gram8_run (by decide +kernel)

private def box21109_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_12_gram7_right.bind (run row21109Orientation.signs 32 0x8162813282618640614086baa6b881758253807260527532813253718271a69096408640754086baa6b890b7b0967385a054b08384537453825365438072605275328132713280328671857153718271543186216521a690a490964063406140b7a890b7b38773858175a054a783b083825365438072605276427532813271328032537182716521a490634061405410b7a8b3877385a054a793a78390738253654360527532a4327132543176216521732153215021712042103210))).map Grid.toRows)
private def box21109_12_gram9_run0 : Option (Grid 12) := box21109_12_gram9_run0Rows.map Grid.ofRows
private theorem box21109_12_gram9_run0_eq : (box21109_12_gram7_right.bind (run row21109Orientation.signs 32 0x8162813282618640614086baa6b881758253807260527532813253718271a69096408640754086baa6b890b7b0967385a054b08384537453825365438072605275328132713280328671857153718271543186216521a690a490964063406140b7a890b7b38773858175a054a783b083825365438072605276427532813271328032537182716521a490634061405410b7a8b3877385a054a793a78390738253654360527532a4327132543176216521732153215021712042103210)) = box21109_12_gram9_run0 := by decide +kernel

private def box21109_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_12_gram9_run0.bind (run row21109Orientation.signs 32 0x8162813282618640614086baa6b881758253807260527532813253718271a69096408640754086baa6b890b7b0967385a054b08384537453825365438072605275328132713280328671857153718271543186216521a690a490964063406140b7a890b7b38773858175a054a783b083825365438072605276427532))).map Grid.toRows)
private def box21109_12_gram9_run32 : Option (Grid 12) := box21109_12_gram9_run32Rows.map Grid.ofRows
private theorem box21109_12_gram9_run32_eq : (box21109_12_gram9_run0.bind (run row21109Orientation.signs 32 0x8162813282618640614086baa6b881758253807260527532813253718271a69096408640754086baa6b890b7b0967385a054b08384537453825365438072605275328132713280328671857153718271543186216521a690a490964063406140b7a890b7b38773858175a054a783b083825365438072605276427532)) = box21109_12_gram9_run32 := by decide +kernel

private def box21109_12_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_12_gram9_run32.bind (run row21109Orientation.signs 30 0x8162813282618640614086baa6b881758253807260527532813253718271a69096408640754086baa6b890b7b0967385a054b0838453745382536543))).map Grid.toRows)
private def box21109_12_gram9_run64 : Option (Grid 12) := box21109_12_gram9_run64Rows.map Grid.ofRows
private theorem box21109_12_gram9_run64_eq : (box21109_12_gram9_run32.bind (run row21109Orientation.signs 30 0x8162813282618640614086baa6b881758253807260527532813253718271a69096408640754086baa6b890b7b0967385a054b0838453745382536543)) = box21109_12_gram9_run64 := by decide +kernel

private theorem box21109_12_gram9_run : box21109_12_gram7_right.bind (run row21109Orientation.signs 94 0x8162813282618640614086baa6b881758253807260527532813253718271a69096408640754086baa6b890b7b0967385a054b08384537453825365438072605275328132713280328671857153718271543186216521a690a490964063406140b7a890b7b38773858175a054a783b083825365438072605276427532813271328032537182716521a490634061405410b7a8b3877385a054a793a78390738253654360527532a4327132543176216521732153215021712042103210) = box21109_12_gram9_run64 :=
  run_from_eq row21109Orientation.signs 32 62 0x8162813282618640614086baa6b881758253807260527532813253718271a69096408640754086baa6b890b7b0967385a054b08384537453825365438072605275328132713280328671857153718271543186216521a690a490964063406140b7a890b7b38773858175a054a783b083825365438072605276427532813271328032537182716521a490634061405410b7a8b3877385a054a793a78390738253654360527532a4327132543176216521732153215021712042103210 box21109_12_gram9_run0_eq (run_from_eq row21109Orientation.signs 32 30 0x8162813282618640614086baa6b881758253807260527532813253718271a69096408640754086baa6b890b7b0967385a054b08384537453825365438072605275328132713280328671857153718271543186216521a690a490964063406140b7a890b7b38773858175a054a783b083825365438072605276427532 box21109_12_gram9_run32_eq (box21109_12_gram9_run64_eq))

def box21109_12_gram9 : Tree 12 := .close 94 0x8162813282618640614086baa6b881758253807260527532813253718271a69096408640754086baa6b890b7b0967385a054b08384537453825365438072605275328132713280328671857153718271543186216521a690a490964063406140b7a890b7b38773858175a054a783b083825365438072605276427532813271328032537182716521a490634061405410b7a8b3877385a054a793a78390738253654360527532a4327132543176216521732153215021712042103210
private theorem box21109_12_gram9_checked : box21109_12_gram9.checkToFrom row21109Orientation.signs (fun _ => false) box21109_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box21109_12_gram9_run (by decide +kernel)

def box21109_12_gram7 : Tree 12 := .split 25 0x6340614060526543634060526543634060526543634090b7b0726052904191b7b187b087b175b57365437351634075207120 1 2 (73336734555358) box21109_12_gram8 box21109_12_gram9
private theorem box21109_12_gram7_checked : box21109_12_gram7.checkToFrom row21109Orientation.signs (fun _ => false) box21109_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box21109_12_gram7_run box21109_12_gram7_left_eq box21109_12_gram7_right_eq box21109_12_gram8_checked box21109_12_gram9_checked

private theorem box21109_12_gram10_run : box21109_12_gram6_right.bind (run row21109Orientation.signs 0 0x0) = box21109_12_gram6_right :=
  run_from_zero row21109Orientation.signs 0 box21109_12_gram6_right

private def box21109_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_12_gram6_right 0 0 1 2 (73336734555358) false).map Grid.toRows)
private def box21109_12_gram10_left : Option (Grid 12) := box21109_12_gram10_leftRows.map Grid.ofRows
private theorem box21109_12_gram10_left_eq : splitChild? row21109Orientation.signs box21109_12_gram6_right 0 0 1 2 (73336734555358) false = box21109_12_gram10_left := by decide +kernel

private def box21109_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_12_gram6_right 0 0 1 2 (73336734555358) true).map Grid.toRows)
private def box21109_12_gram10_right : Option (Grid 12) := box21109_12_gram10_rightRows.map Grid.ofRows
private theorem box21109_12_gram10_right_eq : splitChild? row21109Orientation.signs box21109_12_gram6_right 0 0 1 2 (73336734555358) true = box21109_12_gram10_right := by decide +kernel

private def box21109_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_12_gram10_left.bind (run row21109Orientation.signs 2 0x10323251))).map Grid.toRows)
private def box21109_12_gram11_run0 : Option (Grid 12) := box21109_12_gram11_run0Rows.map Grid.ofRows
private theorem box21109_12_gram11_run0_eq : (box21109_12_gram10_left.bind (run row21109Orientation.signs 2 0x10323251)) = box21109_12_gram11_run0 := by decide +kernel

private theorem box21109_12_gram11_run : box21109_12_gram10_left.bind (run row21109Orientation.signs 2 0x10323251) = box21109_12_gram11_run0 :=
  box21109_12_gram11_run0_eq

def box21109_12_gram11 : Tree 12 := .close 2 0x10323251
private theorem box21109_12_gram11_checked : box21109_12_gram11.checkToFrom row21109Orientation.signs (fun _ => false) box21109_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box21109_12_gram11_run (by decide +kernel)

private def box21109_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_12_gram10_right.bind (run row21109Orientation.signs 5 0x7385a253825353213210))).map Grid.toRows)
private def box21109_12_gram12_run0 : Option (Grid 12) := box21109_12_gram12_run0Rows.map Grid.ofRows
private theorem box21109_12_gram12_run0_eq : (box21109_12_gram10_right.bind (run row21109Orientation.signs 5 0x7385a253825353213210)) = box21109_12_gram12_run0 := by decide +kernel

private theorem box21109_12_gram12_run : box21109_12_gram10_right.bind (run row21109Orientation.signs 5 0x7385a253825353213210) = box21109_12_gram12_run0 :=
  box21109_12_gram12_run0_eq

private def box21109_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_12_gram12_run0 0 0 0 7 (167887172389007) false).map Grid.toRows)
private def box21109_12_gram12_left : Option (Grid 12) := box21109_12_gram12_leftRows.map Grid.ofRows
private theorem box21109_12_gram12_left_eq : splitChild? row21109Orientation.signs box21109_12_gram12_run0 0 0 0 7 (167887172389007) false = box21109_12_gram12_left := by decide +kernel

private def box21109_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_12_gram12_run0 0 0 0 7 (167887172389007) true).map Grid.toRows)
private def box21109_12_gram12_right : Option (Grid 12) := box21109_12_gram12_rightRows.map Grid.ofRows
private theorem box21109_12_gram12_right_eq : splitChild? row21109Orientation.signs box21109_12_gram12_run0 0 0 0 7 (167887172389007) true = box21109_12_gram12_right := by decide +kernel

private def box21109_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_12_gram12_left.bind (run row21109Orientation.signs 8 0xb283b0836543b3878271732163407120))).map Grid.toRows)
private def box21109_12_gram13_run0 : Option (Grid 12) := box21109_12_gram13_run0Rows.map Grid.ofRows
private theorem box21109_12_gram13_run0_eq : (box21109_12_gram12_left.bind (run row21109Orientation.signs 8 0xb283b0836543b3878271732163407120)) = box21109_12_gram13_run0 := by decide +kernel

private theorem box21109_12_gram13_run : box21109_12_gram12_left.bind (run row21109Orientation.signs 8 0xb283b0836543b3878271732163407120) = box21109_12_gram13_run0 :=
  box21109_12_gram13_run0_eq

private def box21109_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_12_gram13_run0 0 0 1 2 (80769722226788) false).map Grid.toRows)
private def box21109_12_gram13_left : Option (Grid 12) := box21109_12_gram13_leftRows.map Grid.ofRows
private theorem box21109_12_gram13_left_eq : splitChild? row21109Orientation.signs box21109_12_gram13_run0 0 0 1 2 (80769722226788) false = box21109_12_gram13_left := by decide +kernel

private def box21109_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_12_gram13_run0 0 0 1 2 (80769722226788) true).map Grid.toRows)
private def box21109_12_gram13_right : Option (Grid 12) := box21109_12_gram13_rightRows.map Grid.ofRows
private theorem box21109_12_gram13_right_eq : splitChild? row21109Orientation.signs box21109_12_gram13_run0 0 0 1 2 (80769722226788) true = box21109_12_gram13_right := by decide +kernel

private def box21109_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_12_gram13_left.bind (run row21109Orientation.signs 25 0x86baa6b8865282718621a6406140a4858175a054a45384538253605265428532753281328271543142315321502171203210))).map Grid.toRows)
private def box21109_12_gram14_run0 : Option (Grid 12) := box21109_12_gram14_run0Rows.map Grid.ofRows
private theorem box21109_12_gram14_run0_eq : (box21109_12_gram13_left.bind (run row21109Orientation.signs 25 0x86baa6b8865282718621a6406140a4858175a054a45384538253605265428532753281328271543142315321502171203210)) = box21109_12_gram14_run0 := by decide +kernel

private theorem box21109_12_gram14_run : box21109_12_gram13_left.bind (run row21109Orientation.signs 25 0x86baa6b8865282718621a6406140a4858175a054a45384538253605265428532753281328271543142315321502171203210) = box21109_12_gram14_run0 :=
  box21109_12_gram14_run0_eq

def box21109_12_gram14 : Tree 12 := .close 25 0x86baa6b8865282718621a6406140a4858175a054a45384538253605265428532753281328271543142315321502171203210
private theorem box21109_12_gram14_checked : box21109_12_gram14.checkToFrom row21109Orientation.signs (fun _ => false) box21109_12_gram13_left = true :=
  Tree.checkToFrom_close_eq box21109_12_gram14_run (by decide +kernel)

private def box21109_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_12_gram13_right.bind (run row21109Orientation.signs 32 0x8462826186baa6b886718621a6909640614090b78175a054b083b0738073a4538253b3a2a38260727642753281327132827154317621732153215021712042103210))).map Grid.toRows)
private def box21109_12_gram15_run0 : Option (Grid 12) := box21109_12_gram15_run0Rows.map Grid.ofRows
private theorem box21109_12_gram15_run0_eq : (box21109_12_gram13_right.bind (run row21109Orientation.signs 32 0x8462826186baa6b886718621a6909640614090b78175a054b083b0738073a4538253b3a2a38260727642753281327132827154317621732153215021712042103210)) = box21109_12_gram15_run0 := by decide +kernel

private def box21109_12_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_12_gram15_run0.bind (run row21109Orientation.signs 1 0x8462))).map Grid.toRows)
private def box21109_12_gram15_run32 : Option (Grid 12) := box21109_12_gram15_run32Rows.map Grid.ofRows
private theorem box21109_12_gram15_run32_eq : (box21109_12_gram15_run0.bind (run row21109Orientation.signs 1 0x8462)) = box21109_12_gram15_run32 := by decide +kernel

private theorem box21109_12_gram15_run : box21109_12_gram13_right.bind (run row21109Orientation.signs 33 0x8462826186baa6b886718621a6909640614090b78175a054b083b0738073a4538253b3a2a38260727642753281327132827154317621732153215021712042103210) = box21109_12_gram15_run32 :=
  run_from_eq row21109Orientation.signs 32 1 0x8462826186baa6b886718621a6909640614090b78175a054b083b0738073a4538253b3a2a38260727642753281327132827154317621732153215021712042103210 box21109_12_gram15_run0_eq (box21109_12_gram15_run32_eq)

def box21109_12_gram15 : Tree 12 := .close 33 0x8462826186baa6b886718621a6909640614090b78175a054b083b0738073a4538253b3a2a38260727642753281327132827154317621732153215021712042103210
private theorem box21109_12_gram15_checked : box21109_12_gram15.checkToFrom row21109Orientation.signs (fun _ => false) box21109_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box21109_12_gram15_run (by decide +kernel)

def box21109_12_gram13 : Tree 12 := .split 8 0xb283b0836543b3878271732163407120 1 2 (80769722226788) box21109_12_gram14 box21109_12_gram15
private theorem box21109_12_gram13_checked : box21109_12_gram13.checkToFrom row21109Orientation.signs (fun _ => false) box21109_12_gram12_left = true :=
  Tree.checkToFrom_split_eq box21109_12_gram13_run box21109_12_gram13_left_eq box21109_12_gram13_right_eq box21109_12_gram14_checked box21109_12_gram15_checked

private def box21109_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_12_gram12_right.bind (run row21109Orientation.signs 2 0x65436340))).map Grid.toRows)
private def box21109_12_gram16_run0 : Option (Grid 12) := box21109_12_gram16_run0Rows.map Grid.ofRows
private theorem box21109_12_gram16_run0_eq : (box21109_12_gram12_right.bind (run row21109Orientation.signs 2 0x65436340)) = box21109_12_gram16_run0 := by decide +kernel

private theorem box21109_12_gram16_run : box21109_12_gram12_right.bind (run row21109Orientation.signs 2 0x65436340) = box21109_12_gram16_run0 :=
  box21109_12_gram16_run0_eq

private def box21109_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_12_gram16_run0 0 0 1 2 (80769722226788) false).map Grid.toRows)
private def box21109_12_gram16_left : Option (Grid 12) := box21109_12_gram16_leftRows.map Grid.ofRows
private theorem box21109_12_gram16_left_eq : splitChild? row21109Orientation.signs box21109_12_gram16_run0 0 0 1 2 (80769722226788) false = box21109_12_gram16_left := by decide +kernel

private def box21109_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_12_gram16_run0 0 0 1 2 (80769722226788) true).map Grid.toRows)
private def box21109_12_gram16_right : Option (Grid 12) := box21109_12_gram16_rightRows.map Grid.ofRows
private theorem box21109_12_gram16_right_eq : splitChild? row21109Orientation.signs box21109_12_gram16_run0 0 0 1 2 (80769722226788) true = box21109_12_gram16_right := by decide +kernel

private def box21109_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_12_gram16_left.bind (run row21109Orientation.signs 21 0x8462826186baa6b88453867186217621a6406140a054a453825360526542543153215021712042103210))).map Grid.toRows)
private def box21109_12_gram17_run0 : Option (Grid 12) := box21109_12_gram17_run0Rows.map Grid.ofRows
private theorem box21109_12_gram17_run0_eq : (box21109_12_gram16_left.bind (run row21109Orientation.signs 21 0x8462826186baa6b88453867186217621a6406140a054a453825360526542543153215021712042103210)) = box21109_12_gram17_run0 := by decide +kernel

private theorem box21109_12_gram17_run : box21109_12_gram16_left.bind (run row21109Orientation.signs 21 0x8462826186baa6b88453867186217621a6406140a054a453825360526542543153215021712042103210) = box21109_12_gram17_run0 :=
  box21109_12_gram17_run0_eq

def box21109_12_gram17 : Tree 12 := .close 21 0x8462826186baa6b88453867186217621a6406140a054a453825360526542543153215021712042103210
private theorem box21109_12_gram17_checked : box21109_12_gram17.checkToFrom row21109Orientation.signs (fun _ => false) box21109_12_gram16_left = true :=
  Tree.checkToFrom_close_eq box21109_12_gram17_run (by decide +kernel)

private def box21109_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_12_gram16_right.bind (run row21109Orientation.signs 32 0xa8b68621a6909640614086baa6b890b7b096a054b083b3a2a3826052a432b2618621652180219640614086baa6b890b7b1a5a185b083b573a253a382605285328132803286718271a6218621762165216140b7a8b5a8b3877385a185a783b283a2538253805360526542a73285327532a1328132827154314231732153215021712042103210))).map Grid.toRows)
private def box21109_12_gram18_run0 : Option (Grid 12) := box21109_12_gram18_run0Rows.map Grid.ofRows
private theorem box21109_12_gram18_run0_eq : (box21109_12_gram16_right.bind (run row21109Orientation.signs 32 0xa8b68621a6909640614086baa6b890b7b096a054b083b3a2a3826052a432b2618621652180219640614086baa6b890b7b1a5a185b083b573a253a382605285328132803286718271a6218621762165216140b7a8b5a8b3877385a185a783b283a2538253805360526542a73285327532a1328132827154314231732153215021712042103210)) = box21109_12_gram18_run0 := by decide +kernel

private def box21109_12_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_12_gram18_run0.bind (run row21109Orientation.signs 32 0xa8b68621a6909640614086baa6b890b7b096a054b083b3a2a3826052a432b2618621652180219640614086baa6b890b7b1a5a185b083b573a253a38260528532813280328671))).map Grid.toRows)
private def box21109_12_gram18_run32 : Option (Grid 12) := box21109_12_gram18_run32Rows.map Grid.ofRows
private theorem box21109_12_gram18_run32_eq : (box21109_12_gram18_run0.bind (run row21109Orientation.signs 32 0xa8b68621a6909640614086baa6b890b7b096a054b083b3a2a3826052a432b2618621652180219640614086baa6b890b7b1a5a185b083b573a253a38260528532813280328671)) = box21109_12_gram18_run32 := by decide +kernel

private def box21109_12_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_12_gram18_run32.bind (run row21109Orientation.signs 3 0xa8b68621a690))).map Grid.toRows)
private def box21109_12_gram18_run64 : Option (Grid 12) := box21109_12_gram18_run64Rows.map Grid.ofRows
private theorem box21109_12_gram18_run64_eq : (box21109_12_gram18_run32.bind (run row21109Orientation.signs 3 0xa8b68621a690)) = box21109_12_gram18_run64 := by decide +kernel

private theorem box21109_12_gram18_run : box21109_12_gram16_right.bind (run row21109Orientation.signs 67 0xa8b68621a6909640614086baa6b890b7b096a054b083b3a2a3826052a432b2618621652180219640614086baa6b890b7b1a5a185b083b573a253a382605285328132803286718271a6218621762165216140b7a8b5a8b3877385a185a783b283a2538253805360526542a73285327532a1328132827154314231732153215021712042103210) = box21109_12_gram18_run64 :=
  run_from_eq row21109Orientation.signs 32 35 0xa8b68621a6909640614086baa6b890b7b096a054b083b3a2a3826052a432b2618621652180219640614086baa6b890b7b1a5a185b083b573a253a382605285328132803286718271a6218621762165216140b7a8b5a8b3877385a185a783b283a2538253805360526542a73285327532a1328132827154314231732153215021712042103210 box21109_12_gram18_run0_eq (run_from_eq row21109Orientation.signs 32 3 0xa8b68621a6909640614086baa6b890b7b096a054b083b3a2a3826052a432b2618621652180219640614086baa6b890b7b1a5a185b083b573a253a38260528532813280328671 box21109_12_gram18_run32_eq (box21109_12_gram18_run64_eq))

def box21109_12_gram18 : Tree 12 := .close 67 0xa8b68621a6909640614086baa6b890b7b096a054b083b3a2a3826052a432b2618621652180219640614086baa6b890b7b1a5a185b083b573a253a382605285328132803286718271a6218621762165216140b7a8b5a8b3877385a185a783b283a2538253805360526542a73285327532a1328132827154314231732153215021712042103210
private theorem box21109_12_gram18_checked : box21109_12_gram18.checkToFrom row21109Orientation.signs (fun _ => false) box21109_12_gram16_right = true :=
  Tree.checkToFrom_close_eq box21109_12_gram18_run (by decide +kernel)

def box21109_12_gram16 : Tree 12 := .split 2 0x65436340 1 2 (80769722226788) box21109_12_gram17 box21109_12_gram18
private theorem box21109_12_gram16_checked : box21109_12_gram16.checkToFrom row21109Orientation.signs (fun _ => false) box21109_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box21109_12_gram16_run box21109_12_gram16_left_eq box21109_12_gram16_right_eq box21109_12_gram17_checked box21109_12_gram18_checked

def box21109_12_gram12 : Tree 12 := .split 5 0x7385a253825353213210 0 7 (167887172389007) box21109_12_gram13 box21109_12_gram16
private theorem box21109_12_gram12_checked : box21109_12_gram12.checkToFrom row21109Orientation.signs (fun _ => false) box21109_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box21109_12_gram12_run box21109_12_gram12_left_eq box21109_12_gram12_right_eq box21109_12_gram13_checked box21109_12_gram16_checked

def box21109_12_gram10 : Tree 12 := .split 0 0x0 1 2 (73336734555358) box21109_12_gram11 box21109_12_gram12
private theorem box21109_12_gram10_checked : box21109_12_gram10.checkToFrom row21109Orientation.signs (fun _ => false) box21109_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box21109_12_gram10_run box21109_12_gram10_left_eq box21109_12_gram10_right_eq box21109_12_gram11_checked box21109_12_gram12_checked

def box21109_12_gram6 : Tree 12 := .split 0 0x0 0 7 (159524835336921) box21109_12_gram7 box21109_12_gram10
theorem box21109_12_gram6_checked : box21109_12_gram6.checkToFrom row21109Orientation.signs (fun _ => false) box21109_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box21109_12_gram6_run box21109_12_gram6_left_eq box21109_12_gram6_right_eq box21109_12_gram7_checked box21109_12_gram10_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
