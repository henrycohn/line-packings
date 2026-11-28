module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box11.Bounds

/-! # Gram checks for row 21109 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21109_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_11_gram5_left.bind (run row21109Orientation.signs 2 0x60526543))).map Grid.toRows)
private def box21109_11_gram6_run0 : Option (Grid 12) := box21109_11_gram6_run0Rows.map Grid.ofRows
private theorem box21109_11_gram6_run0_eq : (box21109_11_gram5_left.bind (run row21109Orientation.signs 2 0x60526543)) = box21109_11_gram6_run0 := by decide +kernel

private theorem box21109_11_gram6_run : box21109_11_gram5_left.bind (run row21109Orientation.signs 2 0x60526543) = box21109_11_gram6_run0 :=
  box21109_11_gram6_run0_eq

private def box21109_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_11_gram6_run0 0 0 0 7 (159500519940616) false).map Grid.toRows)
private def box21109_11_gram6_left : Option (Grid 12) := box21109_11_gram6_leftRows.map Grid.ofRows
private theorem box21109_11_gram6_left_eq : splitChild? row21109Orientation.signs box21109_11_gram6_run0 0 0 0 7 (159500519940616) false = box21109_11_gram6_left := by decide +kernel

private def box21109_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_11_gram6_run0 0 0 0 7 (159500519940616) true).map Grid.toRows)
private def box21109_11_gram6_right : Option (Grid 12) := box21109_11_gram6_rightRows.map Grid.ofRows
private theorem box21109_11_gram6_right_eq : splitChild? row21109Orientation.signs box21109_11_gram6_run0 0 0 0 7 (159500519940616) true = box21109_11_gram6_right := by decide +kernel

private def box21109_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_11_gram6_left.bind (run row21109Orientation.signs 22 0x6340614060526543634090b7b083605265436340b3756052904191b7b187b087b175b5736543735163407120))).map Grid.toRows)
private def box21109_11_gram7_run0 : Option (Grid 12) := box21109_11_gram7_run0Rows.map Grid.ofRows
private theorem box21109_11_gram7_run0_eq : (box21109_11_gram6_left.bind (run row21109Orientation.signs 22 0x6340614060526543634090b7b083605265436340b3756052904191b7b187b087b175b5736543735163407120)) = box21109_11_gram7_run0 := by decide +kernel

private theorem box21109_11_gram7_run : box21109_11_gram6_left.bind (run row21109Orientation.signs 22 0x6340614060526543634090b7b083605265436340b3756052904191b7b187b087b175b5736543735163407120) = box21109_11_gram7_run0 :=
  box21109_11_gram7_run0_eq

private def box21109_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_11_gram7_run0 0 0 1 2 (72483387262767) false).map Grid.toRows)
private def box21109_11_gram7_left : Option (Grid 12) := box21109_11_gram7_leftRows.map Grid.ofRows
private theorem box21109_11_gram7_left_eq : splitChild? row21109Orientation.signs box21109_11_gram7_run0 0 0 1 2 (72483387262767) false = box21109_11_gram7_left := by decide +kernel

private def box21109_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_11_gram7_run0 0 0 1 2 (72483387262767) true).map Grid.toRows)
private def box21109_11_gram7_right : Option (Grid 12) := box21109_11_gram7_rightRows.map Grid.ofRows
private theorem box21109_11_gram7_right_eq : splitChild? row21109Orientation.signs box21109_11_gram7_run0 0 0 1 2 (72483387262767) true = box21109_11_gram7_right := by decide +kernel

private def box21109_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_11_gram7_left.bind (run row21109Orientation.signs 2 0x10323251))).map Grid.toRows)
private def box21109_11_gram8_run0 : Option (Grid 12) := box21109_11_gram8_run0Rows.map Grid.ofRows
private theorem box21109_11_gram8_run0_eq : (box21109_11_gram7_left.bind (run row21109Orientation.signs 2 0x10323251)) = box21109_11_gram8_run0 := by decide +kernel

private theorem box21109_11_gram8_run : box21109_11_gram7_left.bind (run row21109Orientation.signs 2 0x10323251) = box21109_11_gram8_run0 :=
  box21109_11_gram8_run0_eq

def box21109_11_gram8 : Tree 12 := .close 2 0x10323251
private theorem box21109_11_gram8_checked : box21109_11_gram8.checkToFrom row21109Orientation.signs (fun _ => false) box21109_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box21109_11_gram8_run (by decide +kernel)

private def box21109_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_11_gram7_right.bind (run row21109Orientation.signs 32 0x8162813282618640614086baa6b88253605253716521a69096408640614086baa6b890b7b09673858175a054b0738453654380726052753281327132803286718571537182716521a690a4909640864063406140b7a890b7b38773858175a054a783b083845365438072605276427532813271328032857182716521a490634061405410b7a8b3877385a054a793a78390738253654360527532a4327132543176216521732153215021712042103210))).map Grid.toRows)
private def box21109_11_gram9_run0 : Option (Grid 12) := box21109_11_gram9_run0Rows.map Grid.ofRows
private theorem box21109_11_gram9_run0_eq : (box21109_11_gram7_right.bind (run row21109Orientation.signs 32 0x8162813282618640614086baa6b88253605253716521a69096408640614086baa6b890b7b09673858175a054b0738453654380726052753281327132803286718571537182716521a690a4909640864063406140b7a890b7b38773858175a054a783b083845365438072605276427532813271328032857182716521a490634061405410b7a8b3877385a054a793a78390738253654360527532a4327132543176216521732153215021712042103210)) = box21109_11_gram9_run0 := by decide +kernel

private def box21109_11_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_11_gram9_run0.bind (run row21109Orientation.signs 32 0x8162813282618640614086baa6b88253605253716521a69096408640614086baa6b890b7b09673858175a054b0738453654380726052753281327132803286718571537182716521a690a4909640864063406140b7a890b7b38773858175a054a783b083845365438072605276427532))).map Grid.toRows)
private def box21109_11_gram9_run32 : Option (Grid 12) := box21109_11_gram9_run32Rows.map Grid.ofRows
private theorem box21109_11_gram9_run32_eq : (box21109_11_gram9_run0.bind (run row21109Orientation.signs 32 0x8162813282618640614086baa6b88253605253716521a69096408640614086baa6b890b7b09673858175a054b0738453654380726052753281327132803286718571537182716521a690a4909640864063406140b7a890b7b38773858175a054a783b083845365438072605276427532)) = box21109_11_gram9_run32 := by decide +kernel

private def box21109_11_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_11_gram9_run32.bind (run row21109Orientation.signs 24 0x8162813282618640614086baa6b88253605253716521a69096408640614086baa6b890b7b09673858175a054b0738453))).map Grid.toRows)
private def box21109_11_gram9_run64 : Option (Grid 12) := box21109_11_gram9_run64Rows.map Grid.ofRows
private theorem box21109_11_gram9_run64_eq : (box21109_11_gram9_run32.bind (run row21109Orientation.signs 24 0x8162813282618640614086baa6b88253605253716521a69096408640614086baa6b890b7b09673858175a054b0738453)) = box21109_11_gram9_run64 := by decide +kernel

private theorem box21109_11_gram9_run : box21109_11_gram7_right.bind (run row21109Orientation.signs 88 0x8162813282618640614086baa6b88253605253716521a69096408640614086baa6b890b7b09673858175a054b0738453654380726052753281327132803286718571537182716521a690a4909640864063406140b7a890b7b38773858175a054a783b083845365438072605276427532813271328032857182716521a490634061405410b7a8b3877385a054a793a78390738253654360527532a4327132543176216521732153215021712042103210) = box21109_11_gram9_run64 :=
  run_from_eq row21109Orientation.signs 32 56 0x8162813282618640614086baa6b88253605253716521a69096408640614086baa6b890b7b09673858175a054b0738453654380726052753281327132803286718571537182716521a690a4909640864063406140b7a890b7b38773858175a054a783b083845365438072605276427532813271328032857182716521a490634061405410b7a8b3877385a054a793a78390738253654360527532a4327132543176216521732153215021712042103210 box21109_11_gram9_run0_eq (run_from_eq row21109Orientation.signs 32 24 0x8162813282618640614086baa6b88253605253716521a69096408640614086baa6b890b7b09673858175a054b0738453654380726052753281327132803286718571537182716521a690a4909640864063406140b7a890b7b38773858175a054a783b083845365438072605276427532 box21109_11_gram9_run32_eq (box21109_11_gram9_run64_eq))

def box21109_11_gram9 : Tree 12 := .close 88 0x8162813282618640614086baa6b88253605253716521a69096408640614086baa6b890b7b09673858175a054b0738453654380726052753281327132803286718571537182716521a690a4909640864063406140b7a890b7b38773858175a054a783b083845365438072605276427532813271328032857182716521a490634061405410b7a8b3877385a054a793a78390738253654360527532a4327132543176216521732153215021712042103210
private theorem box21109_11_gram9_checked : box21109_11_gram9.checkToFrom row21109Orientation.signs (fun _ => false) box21109_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box21109_11_gram9_run (by decide +kernel)

def box21109_11_gram7 : Tree 12 := .split 22 0x6340614060526543634090b7b083605265436340b3756052904191b7b187b087b175b5736543735163407120 1 2 (72483387262767) box21109_11_gram8 box21109_11_gram9
private theorem box21109_11_gram7_checked : box21109_11_gram7.checkToFrom row21109Orientation.signs (fun _ => false) box21109_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box21109_11_gram7_run box21109_11_gram7_left_eq box21109_11_gram7_right_eq box21109_11_gram8_checked box21109_11_gram9_checked

private theorem box21109_11_gram10_run : box21109_11_gram6_right.bind (run row21109Orientation.signs 0 0x0) = box21109_11_gram6_right :=
  run_from_zero row21109Orientation.signs 0 box21109_11_gram6_right

private def box21109_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_11_gram6_right 0 0 1 2 (72483387262767) false).map Grid.toRows)
private def box21109_11_gram10_left : Option (Grid 12) := box21109_11_gram10_leftRows.map Grid.ofRows
private theorem box21109_11_gram10_left_eq : splitChild? row21109Orientation.signs box21109_11_gram6_right 0 0 1 2 (72483387262767) false = box21109_11_gram10_left := by decide +kernel

private def box21109_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_11_gram6_right 0 0 1 2 (72483387262767) true).map Grid.toRows)
private def box21109_11_gram10_right : Option (Grid 12) := box21109_11_gram10_rightRows.map Grid.ofRows
private theorem box21109_11_gram10_right_eq : splitChild? row21109Orientation.signs box21109_11_gram6_right 0 0 1 2 (72483387262767) true = box21109_11_gram10_right := by decide +kernel

private def box21109_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_11_gram10_left.bind (run row21109Orientation.signs 2 0x10323251))).map Grid.toRows)
private def box21109_11_gram11_run0 : Option (Grid 12) := box21109_11_gram11_run0Rows.map Grid.ofRows
private theorem box21109_11_gram11_run0_eq : (box21109_11_gram10_left.bind (run row21109Orientation.signs 2 0x10323251)) = box21109_11_gram11_run0 := by decide +kernel

private theorem box21109_11_gram11_run : box21109_11_gram10_left.bind (run row21109Orientation.signs 2 0x10323251) = box21109_11_gram11_run0 :=
  box21109_11_gram11_run0_eq

def box21109_11_gram11 : Tree 12 := .close 2 0x10323251
private theorem box21109_11_gram11_checked : box21109_11_gram11.checkToFrom row21109Orientation.signs (fun _ => false) box21109_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box21109_11_gram11_run (by decide +kernel)

private def box21109_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_11_gram10_right.bind (run row21109Orientation.signs 9 0xa1327385b283a25382538271532171203210))).map Grid.toRows)
private def box21109_11_gram12_run0 : Option (Grid 12) := box21109_11_gram12_run0Rows.map Grid.ofRows
private theorem box21109_11_gram12_run0_eq : (box21109_11_gram10_right.bind (run row21109Orientation.signs 9 0xa1327385b283a25382538271532171203210)) = box21109_11_gram12_run0 := by decide +kernel

private theorem box21109_11_gram12_run : box21109_11_gram10_right.bind (run row21109Orientation.signs 9 0xa1327385b283a25382538271532171203210) = box21109_11_gram12_run0 :=
  box21109_11_gram12_run0_eq

private def box21109_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_11_gram12_run0 0 0 0 7 (167805336907597) false).map Grid.toRows)
private def box21109_11_gram12_left : Option (Grid 12) := box21109_11_gram12_leftRows.map Grid.ofRows
private theorem box21109_11_gram12_left_eq : splitChild? row21109Orientation.signs box21109_11_gram12_run0 0 0 0 7 (167805336907597) false = box21109_11_gram12_left := by decide +kernel

private def box21109_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_11_gram12_run0 0 0 0 7 (167805336907597) true).map Grid.toRows)
private def box21109_11_gram12_right : Option (Grid 12) := box21109_11_gram12_rightRows.map Grid.ofRows
private theorem box21109_11_gram12_right_eq : splitChild? row21109Orientation.signs box21109_11_gram12_run0 0 0 0 7 (167805336907597) true = box21109_11_gram12_right := by decide +kernel

private def box21109_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_11_gram12_left.bind (run row21109Orientation.signs 32 0x90766052762165219640614090766543605276216521964063406140654360526521634061406543605265216340614090b7b0836543b3a26052652163406140b28365436052652163406140b3876543807260528032827165217321634061407120))).map Grid.toRows)
private def box21109_11_gram13_run0 : Option (Grid 12) := box21109_11_gram13_run0Rows.map Grid.ofRows
private theorem box21109_11_gram13_run0_eq : (box21109_11_gram12_left.bind (run row21109Orientation.signs 32 0x90766052762165219640614090766543605276216521964063406140654360526521634061406543605265216340614090b7b0836543b3a26052652163406140b28365436052652163406140b3876543807260528032827165217321634061407120)) = box21109_11_gram13_run0 := by decide +kernel

private def box21109_11_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_11_gram13_run0.bind (run row21109Orientation.signs 17 0x90766052762165219640614090766543605276216521964063406140654360526521))).map Grid.toRows)
private def box21109_11_gram13_run32 : Option (Grid 12) := box21109_11_gram13_run32Rows.map Grid.ofRows
private theorem box21109_11_gram13_run32_eq : (box21109_11_gram13_run0.bind (run row21109Orientation.signs 17 0x90766052762165219640614090766543605276216521964063406140654360526521)) = box21109_11_gram13_run32 := by decide +kernel

private theorem box21109_11_gram13_run : box21109_11_gram12_left.bind (run row21109Orientation.signs 49 0x90766052762165219640614090766543605276216521964063406140654360526521634061406543605265216340614090b7b0836543b3a26052652163406140b28365436052652163406140b3876543807260528032827165217321634061407120) = box21109_11_gram13_run32 :=
  run_from_eq row21109Orientation.signs 32 17 0x90766052762165219640614090766543605276216521964063406140654360526521634061406543605265216340614090b7b0836543b3a26052652163406140b28365436052652163406140b3876543807260528032827165217321634061407120 box21109_11_gram13_run0_eq (box21109_11_gram13_run32_eq)

private def box21109_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_11_gram13_run32 0 0 1 2 (79948610035478) false).map Grid.toRows)
private def box21109_11_gram13_left : Option (Grid 12) := box21109_11_gram13_leftRows.map Grid.ofRows
private theorem box21109_11_gram13_left_eq : splitChild? row21109Orientation.signs box21109_11_gram13_run32 0 0 1 2 (79948610035478) false = box21109_11_gram13_left := by decide +kernel

private def box21109_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_11_gram13_run32 0 0 1 2 (79948610035478) true).map Grid.toRows)
private def box21109_11_gram13_right : Option (Grid 12) := box21109_11_gram13_rightRows.map Grid.ofRows
private theorem box21109_11_gram13_right_eq : splitChild? row21109Orientation.signs box21109_11_gram13_run32 0 0 1 2 (79948610035478) true = box21109_11_gram13_right := by decide +kernel

private def box21109_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_11_gram13_left.bind (run row21109Orientation.signs 32 0x8621614086baa6b88175605275328132867182718621a690964061407520907673858175a054a4538253654363526052654275328132827154314231762165217321532150219640712042103210))).map Grid.toRows)
private def box21109_11_gram14_run0 : Option (Grid 12) := box21109_11_gram14_run0Rows.map Grid.ofRows
private theorem box21109_11_gram14_run0_eq : (box21109_11_gram13_left.bind (run row21109Orientation.signs 32 0x8621614086baa6b88175605275328132867182718621a690964061407520907673858175a054a4538253654363526052654275328132827154314231762165217321532150219640712042103210)) = box21109_11_gram14_run0 := by decide +kernel

private def box21109_11_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_11_gram14_run0.bind (run row21109Orientation.signs 7 0x8621614086baa6b8817560527532))).map Grid.toRows)
private def box21109_11_gram14_run32 : Option (Grid 12) := box21109_11_gram14_run32Rows.map Grid.ofRows
private theorem box21109_11_gram14_run32_eq : (box21109_11_gram14_run0.bind (run row21109Orientation.signs 7 0x8621614086baa6b8817560527532)) = box21109_11_gram14_run32 := by decide +kernel

private theorem box21109_11_gram14_run : box21109_11_gram13_left.bind (run row21109Orientation.signs 39 0x8621614086baa6b88175605275328132867182718621a690964061407520907673858175a054a4538253654363526052654275328132827154314231762165217321532150219640712042103210) = box21109_11_gram14_run32 :=
  run_from_eq row21109Orientation.signs 32 7 0x8621614086baa6b88175605275328132867182718621a690964061407520907673858175a054a4538253654363526052654275328132827154314231762165217321532150219640712042103210 box21109_11_gram14_run0_eq (box21109_11_gram14_run32_eq)

def box21109_11_gram14 : Tree 12 := .close 39 0x8621614086baa6b88175605275328132867182718621a690964061407520907673858175a054a4538253654363526052654275328132827154314231762165217321532150219640712042103210
private theorem box21109_11_gram14_checked : box21109_11_gram14.checkToFrom row21109Orientation.signs (fun _ => false) box21109_11_gram13_left = true :=
  Tree.checkToFrom_close_eq box21109_11_gram14_run (by decide +kernel)

private def box21109_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_11_gram13_right.bind (run row21109Orientation.signs 32 0x8462826186baa6b886718621a6909640614090b78175a054b083b07380738253b3a2a3826072a432813271328271543142317621752173215321502171203210))).map Grid.toRows)
private def box21109_11_gram15_run0 : Option (Grid 12) := box21109_11_gram15_run0Rows.map Grid.ofRows
private theorem box21109_11_gram15_run0_eq : (box21109_11_gram13_right.bind (run row21109Orientation.signs 32 0x8462826186baa6b886718621a6909640614090b78175a054b083b07380738253b3a2a3826072a432813271328271543142317621752173215321502171203210)) = box21109_11_gram15_run0 := by decide +kernel

private theorem box21109_11_gram15_run : box21109_11_gram13_right.bind (run row21109Orientation.signs 32 0x8462826186baa6b886718621a6909640614090b78175a054b083b07380738253b3a2a3826072a432813271328271543142317621752173215321502171203210) = box21109_11_gram15_run0 :=
  box21109_11_gram15_run0_eq

def box21109_11_gram15 : Tree 12 := .close 32 0x8462826186baa6b886718621a6909640614090b78175a054b083b07380738253b3a2a3826072a432813271328271543142317621752173215321502171203210
private theorem box21109_11_gram15_checked : box21109_11_gram15.checkToFrom row21109Orientation.signs (fun _ => false) box21109_11_gram13_right = true :=
  Tree.checkToFrom_close_eq box21109_11_gram15_run (by decide +kernel)

def box21109_11_gram13 : Tree 12 := .split 49 0x90766052762165219640614090766543605276216521964063406140654360526521634061406543605265216340614090b7b0836543b3a26052652163406140b28365436052652163406140b3876543807260528032827165217321634061407120 1 2 (79948610035478) box21109_11_gram14 box21109_11_gram15
private theorem box21109_11_gram13_checked : box21109_11_gram13.checkToFrom row21109Orientation.signs (fun _ => false) box21109_11_gram12_left = true :=
  Tree.checkToFrom_split_eq box21109_11_gram13_run box21109_11_gram13_left_eq box21109_11_gram13_right_eq box21109_11_gram14_checked box21109_11_gram15_checked

private def box21109_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_11_gram12_right.bind (run row21109Orientation.signs 27 0x614060526521614065436052652163406140654360526521634061406543605265216340614065436052634065436052652163406140))).map Grid.toRows)
private def box21109_11_gram16_run0 : Option (Grid 12) := box21109_11_gram16_run0Rows.map Grid.ofRows
private theorem box21109_11_gram16_run0_eq : (box21109_11_gram12_right.bind (run row21109Orientation.signs 27 0x614060526521614065436052652163406140654360526521634061406543605265216340614065436052634065436052652163406140)) = box21109_11_gram16_run0 := by decide +kernel

private theorem box21109_11_gram16_run : box21109_11_gram12_right.bind (run row21109Orientation.signs 27 0x614060526521614065436052652163406140654360526521634061406543605265216340614065436052634065436052652163406140) = box21109_11_gram16_run0 :=
  box21109_11_gram16_run0_eq

private def box21109_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_11_gram16_run0 0 0 1 2 (79948610035478) false).map Grid.toRows)
private def box21109_11_gram16_left : Option (Grid 12) := box21109_11_gram16_leftRows.map Grid.ofRows
private theorem box21109_11_gram16_left_eq : splitChild? row21109Orientation.signs box21109_11_gram16_run0 0 0 1 2 (79948610035478) false = box21109_11_gram16_left := by decide +kernel

private def box21109_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_11_gram16_run0 0 0 1 2 (79948610035478) true).map Grid.toRows)
private def box21109_11_gram16_right : Option (Grid 12) := box21109_11_gram16_rightRows.map Grid.ofRows
private theorem box21109_11_gram16_right_eq : splitChild? row21109Orientation.signs box21109_11_gram16_run0 0 0 1 2 (79948610035478) true = box21109_11_gram16_right := by decide +kernel

private def box21109_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_11_gram16_left.bind (run row21109Orientation.signs 26 0x81628132826186baa6b88621a640614086baa6b8a054a4538253605265428671827154314231a621762165215321502171203210))).map Grid.toRows)
private def box21109_11_gram17_run0 : Option (Grid 12) := box21109_11_gram17_run0Rows.map Grid.ofRows
private theorem box21109_11_gram17_run0_eq : (box21109_11_gram16_left.bind (run row21109Orientation.signs 26 0x81628132826186baa6b88621a640614086baa6b8a054a4538253605265428671827154314231a621762165215321502171203210)) = box21109_11_gram17_run0 := by decide +kernel

private theorem box21109_11_gram17_run : box21109_11_gram16_left.bind (run row21109Orientation.signs 26 0x81628132826186baa6b88621a640614086baa6b8a054a4538253605265428671827154314231a621762165215321502171203210) = box21109_11_gram17_run0 :=
  box21109_11_gram17_run0_eq

def box21109_11_gram17 : Tree 12 := .close 26 0x81628132826186baa6b88621a640614086baa6b8a054a4538253605265428671827154314231a621762165215321502171203210
private theorem box21109_11_gram17_checked : box21109_11_gram17.checkToFrom row21109Orientation.signs (fun _ => false) box21109_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box21109_11_gram17_run (by decide +kernel)

private def box21109_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_11_gram16_right.bind (run row21109Orientation.signs 32 0x816281328261614086baa6b860528132827186216521a6909640614086baa6b890b7b064a054b083b073b463b3a2a3826052a4328132803286718271b261a621862176216521634061405410b7a8b497a187b1a574857385a185b175a793a783b283b083b5737453a25382538053b3a26052654285327532a13281328271543142316521732153215021712042103210))).map Grid.toRows)
private def box21109_11_gram18_run0 : Option (Grid 12) := box21109_11_gram18_run0Rows.map Grid.ofRows
private theorem box21109_11_gram18_run0_eq : (box21109_11_gram16_right.bind (run row21109Orientation.signs 32 0x816281328261614086baa6b860528132827186216521a6909640614086baa6b890b7b064a054b083b073b463b3a2a3826052a4328132803286718271b261a621862176216521634061405410b7a8b497a187b1a574857385a185b175a793a783b283b083b5737453a25382538053b3a26052654285327532a13281328271543142316521732153215021712042103210)) = box21109_11_gram18_run0 := by decide +kernel

private def box21109_11_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_11_gram18_run0.bind (run row21109Orientation.signs 32 0x816281328261614086baa6b860528132827186216521a6909640614086baa6b890b7b064a054b083b073b463b3a2a3826052a4328132803286718271b261a621862176216521634061405410b7a8b497))).map Grid.toRows)
private def box21109_11_gram18_run32 : Option (Grid 12) := box21109_11_gram18_run32Rows.map Grid.ofRows
private theorem box21109_11_gram18_run32_eq : (box21109_11_gram18_run0.bind (run row21109Orientation.signs 32 0x816281328261614086baa6b860528132827186216521a6909640614086baa6b890b7b064a054b083b073b463b3a2a3826052a4328132803286718271b261a621862176216521634061405410b7a8b497)) = box21109_11_gram18_run32 := by decide +kernel

private def box21109_11_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_11_gram18_run32.bind (run row21109Orientation.signs 8 0x816281328261614086baa6b860528132))).map Grid.toRows)
private def box21109_11_gram18_run64 : Option (Grid 12) := box21109_11_gram18_run64Rows.map Grid.ofRows
private theorem box21109_11_gram18_run64_eq : (box21109_11_gram18_run32.bind (run row21109Orientation.signs 8 0x816281328261614086baa6b860528132)) = box21109_11_gram18_run64 := by decide +kernel

private theorem box21109_11_gram18_run : box21109_11_gram16_right.bind (run row21109Orientation.signs 72 0x816281328261614086baa6b860528132827186216521a6909640614086baa6b890b7b064a054b083b073b463b3a2a3826052a4328132803286718271b261a621862176216521634061405410b7a8b497a187b1a574857385a185b175a793a783b283b083b5737453a25382538053b3a26052654285327532a13281328271543142316521732153215021712042103210) = box21109_11_gram18_run64 :=
  run_from_eq row21109Orientation.signs 32 40 0x816281328261614086baa6b860528132827186216521a6909640614086baa6b890b7b064a054b083b073b463b3a2a3826052a4328132803286718271b261a621862176216521634061405410b7a8b497a187b1a574857385a185b175a793a783b283b083b5737453a25382538053b3a26052654285327532a13281328271543142316521732153215021712042103210 box21109_11_gram18_run0_eq (run_from_eq row21109Orientation.signs 32 8 0x816281328261614086baa6b860528132827186216521a6909640614086baa6b890b7b064a054b083b073b463b3a2a3826052a4328132803286718271b261a621862176216521634061405410b7a8b497 box21109_11_gram18_run32_eq (box21109_11_gram18_run64_eq))

def box21109_11_gram18 : Tree 12 := .close 72 0x816281328261614086baa6b860528132827186216521a6909640614086baa6b890b7b064a054b083b073b463b3a2a3826052a4328132803286718271b261a621862176216521634061405410b7a8b497a187b1a574857385a185b175a793a783b283b083b5737453a25382538053b3a26052654285327532a13281328271543142316521732153215021712042103210
private theorem box21109_11_gram18_checked : box21109_11_gram18.checkToFrom row21109Orientation.signs (fun _ => false) box21109_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box21109_11_gram18_run (by decide +kernel)

def box21109_11_gram16 : Tree 12 := .split 27 0x614060526521614065436052652163406140654360526521634061406543605265216340614065436052634065436052652163406140 1 2 (79948610035478) box21109_11_gram17 box21109_11_gram18
private theorem box21109_11_gram16_checked : box21109_11_gram16.checkToFrom row21109Orientation.signs (fun _ => false) box21109_11_gram12_right = true :=
  Tree.checkToFrom_split_eq box21109_11_gram16_run box21109_11_gram16_left_eq box21109_11_gram16_right_eq box21109_11_gram17_checked box21109_11_gram18_checked

def box21109_11_gram12 : Tree 12 := .split 9 0xa1327385b283a25382538271532171203210 0 7 (167805336907597) box21109_11_gram13 box21109_11_gram16
private theorem box21109_11_gram12_checked : box21109_11_gram12.checkToFrom row21109Orientation.signs (fun _ => false) box21109_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box21109_11_gram12_run box21109_11_gram12_left_eq box21109_11_gram12_right_eq box21109_11_gram13_checked box21109_11_gram16_checked

def box21109_11_gram10 : Tree 12 := .split 0 0x0 1 2 (72483387262767) box21109_11_gram11 box21109_11_gram12
private theorem box21109_11_gram10_checked : box21109_11_gram10.checkToFrom row21109Orientation.signs (fun _ => false) box21109_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box21109_11_gram10_run box21109_11_gram10_left_eq box21109_11_gram10_right_eq box21109_11_gram11_checked box21109_11_gram12_checked

def box21109_11_gram6 : Tree 12 := .split 2 0x60526543 0 7 (159500519940616) box21109_11_gram7 box21109_11_gram10
theorem box21109_11_gram6_checked : box21109_11_gram6.checkToFrom row21109Orientation.signs (fun _ => false) box21109_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box21109_11_gram6_run box21109_11_gram6_left_eq box21109_11_gram6_right_eq box21109_11_gram7_checked box21109_11_gram10_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
