module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box02.Bounds

/-! # Gram checks for row 23830 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23830_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_2_gram0_left.bind (run row23830Orientation.signs 14 0x50212130321021534251213032102153213032102153213032102153))).map Grid.toRows)
private def box23830_2_gram1_run0 : Option (Grid 12) := box23830_2_gram1_run0Rows.map Grid.ofRows
private theorem box23830_2_gram1_run0_eq : (box23830_2_gram0_left.bind (run row23830Orientation.signs 14 0x50212130321021534251213032102153213032102153213032102153)) = box23830_2_gram1_run0 := by decide +kernel

private theorem box23830_2_gram1_run : box23830_2_gram0_left.bind (run row23830Orientation.signs 14 0x50212130321021534251213032102153213032102153213032102153) = box23830_2_gram1_run0 :=
  box23830_2_gram1_run0_eq

private def box23830_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_2_gram1_run0 0 0 1 11 (63039195157742) false).map Grid.toRows)
private def box23830_2_gram1_left : Option (Grid 12) := box23830_2_gram1_leftRows.map Grid.ofRows
private theorem box23830_2_gram1_left_eq : splitChild? row23830Orientation.signs box23830_2_gram1_run0 0 0 1 11 (63039195157742) false = box23830_2_gram1_left := by decide +kernel

private def box23830_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_2_gram1_run0 0 0 1 11 (63039195157742) true).map Grid.toRows)
private def box23830_2_gram1_right : Option (Grid 12) := box23830_2_gram1_rightRows.map Grid.ofRows
private theorem box23830_2_gram1_right_eq : splitChild? row23830Orientation.signs box23830_2_gram1_run0 0 0 1 11 (63039195157742) true = box23830_2_gram1_right := by decide +kernel

private def box23830_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_2_gram1_left.bind (run row23830Orientation.signs 32 0xb641b690614061b864a774a67685867576a49043867265727532743286b165b140514321502161b0b69064903240213064a761b57685738576a44253904386727532743286b165b1b05140514321502161b0b69064903240213064a761b57685738576a4b1548253425321539043867276427532743286b165b154b1b05140514321502161b0b69064903240213061b5738576a4b1548253425321537532743254b1b051405143215021b6906490324021307385b154425321538642753254b1b051405143215021324021307385b154825342532153753254b1405143215021324021307385b15442532153753254b1432132402130b1544253215384b154b143213240b154425354b184514321b154425354b1b041))).map Grid.toRows)
private def box23830_2_gram2_run0 : Option (Grid 12) := box23830_2_gram2_run0Rows.map Grid.ofRows
private theorem box23830_2_gram2_run0_eq : (box23830_2_gram1_left.bind (run row23830Orientation.signs 32 0xb641b690614061b864a774a67685867576a49043867265727532743286b165b140514321502161b0b69064903240213064a761b57685738576a44253904386727532743286b165b1b05140514321502161b0b69064903240213064a761b57685738576a4b1548253425321539043867276427532743286b165b154b1b05140514321502161b0b69064903240213061b5738576a4b1548253425321537532743254b1b051405143215021b6906490324021307385b154425321538642753254b1b051405143215021324021307385b154825342532153753254b1405143215021324021307385b15442532153753254b1432132402130b1544253215384b154b143213240b154425354b184514321b154425354b1b041)) = box23830_2_gram2_run0 := by decide +kernel

private def box23830_2_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_2_gram2_run0.bind (run row23830Orientation.signs 32 0xb641b690614061b864a774a67685867576a49043867265727532743286b165b140514321502161b0b69064903240213064a761b57685738576a44253904386727532743286b165b1b05140514321502161b0b69064903240213064a761b57685738576a4b1548253425321539043867276427532743286b165b154b1b05140514321502161b0b69064903240213061b5738576a4b1548253425321537532743254b1b051405143215021b6906490324021307385b154425321538642753254b1b051405143215021324021307385b154825342532153))).map Grid.toRows)
private def box23830_2_gram2_run32 : Option (Grid 12) := box23830_2_gram2_run32Rows.map Grid.ofRows
private theorem box23830_2_gram2_run32_eq : (box23830_2_gram2_run0.bind (run row23830Orientation.signs 32 0xb641b690614061b864a774a67685867576a49043867265727532743286b165b140514321502161b0b69064903240213064a761b57685738576a44253904386727532743286b165b1b05140514321502161b0b69064903240213064a761b57685738576a4b1548253425321539043867276427532743286b165b154b1b05140514321502161b0b69064903240213061b5738576a4b1548253425321537532743254b1b051405143215021b6906490324021307385b154425321538642753254b1b051405143215021324021307385b154825342532153)) = box23830_2_gram2_run32 := by decide +kernel

private def box23830_2_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_2_gram2_run32.bind (run row23830Orientation.signs 32 0xb641b690614061b864a774a67685867576a49043867265727532743286b165b140514321502161b0b69064903240213064a761b57685738576a44253904386727532743286b165b1b05140514321502161b0b69064903240213064a761b57685738576a4b1548253425321539043867276427532743286b165b154b1b05140514321502161b0b69064903240213061b5738576a4b154))).map Grid.toRows)
private def box23830_2_gram2_run64 : Option (Grid 12) := box23830_2_gram2_run64Rows.map Grid.ofRows
private theorem box23830_2_gram2_run64_eq : (box23830_2_gram2_run32.bind (run row23830Orientation.signs 32 0xb641b690614061b864a774a67685867576a49043867265727532743286b165b140514321502161b0b69064903240213064a761b57685738576a44253904386727532743286b165b1b05140514321502161b0b69064903240213064a761b57685738576a4b1548253425321539043867276427532743286b165b154b1b05140514321502161b0b69064903240213061b5738576a4b154)) = box23830_2_gram2_run64 := by decide +kernel

private def box23830_2_gram2_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_2_gram2_run64.bind (run row23830Orientation.signs 32 0xb641b690614061b864a774a67685867576a49043867265727532743286b165b140514321502161b0b69064903240213064a761b57685738576a44253904386727532743286b165b1b05140514321502161b0b6906490))).map Grid.toRows)
private def box23830_2_gram2_run96 : Option (Grid 12) := box23830_2_gram2_run96Rows.map Grid.ofRows
private theorem box23830_2_gram2_run96_eq : (box23830_2_gram2_run64.bind (run row23830Orientation.signs 32 0xb641b690614061b864a774a67685867576a49043867265727532743286b165b140514321502161b0b69064903240213064a761b57685738576a44253904386727532743286b165b1b05140514321502161b0b6906490)) = box23830_2_gram2_run96 := by decide +kernel

private def box23830_2_gram2_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_2_gram2_run96.bind (run row23830Orientation.signs 11 0xb641b690614061b864a774a67685867576a490438672))).map Grid.toRows)
private def box23830_2_gram2_run128 : Option (Grid 12) := box23830_2_gram2_run128Rows.map Grid.ofRows
private theorem box23830_2_gram2_run128_eq : (box23830_2_gram2_run96.bind (run row23830Orientation.signs 11 0xb641b690614061b864a774a67685867576a490438672)) = box23830_2_gram2_run128 := by decide +kernel

private theorem box23830_2_gram2_run : box23830_2_gram1_left.bind (run row23830Orientation.signs 139 0xb641b690614061b864a774a67685867576a49043867265727532743286b165b140514321502161b0b69064903240213064a761b57685738576a44253904386727532743286b165b1b05140514321502161b0b69064903240213064a761b57685738576a4b1548253425321539043867276427532743286b165b154b1b05140514321502161b0b69064903240213061b5738576a4b1548253425321537532743254b1b051405143215021b6906490324021307385b154425321538642753254b1b051405143215021324021307385b154825342532153753254b1405143215021324021307385b15442532153753254b1432132402130b1544253215384b154b143213240b154425354b184514321b154425354b1b041) = box23830_2_gram2_run128 :=
  run_from_eq row23830Orientation.signs 32 107 0xb641b690614061b864a774a67685867576a49043867265727532743286b165b140514321502161b0b69064903240213064a761b57685738576a44253904386727532743286b165b1b05140514321502161b0b69064903240213064a761b57685738576a4b1548253425321539043867276427532743286b165b154b1b05140514321502161b0b69064903240213061b5738576a4b1548253425321537532743254b1b051405143215021b6906490324021307385b154425321538642753254b1b051405143215021324021307385b154825342532153753254b1405143215021324021307385b15442532153753254b1432132402130b1544253215384b154b143213240b154425354b184514321b154425354b1b041 box23830_2_gram2_run0_eq (run_from_eq row23830Orientation.signs 32 75 0xb641b690614061b864a774a67685867576a49043867265727532743286b165b140514321502161b0b69064903240213064a761b57685738576a44253904386727532743286b165b1b05140514321502161b0b69064903240213064a761b57685738576a4b1548253425321539043867276427532743286b165b154b1b05140514321502161b0b69064903240213061b5738576a4b1548253425321537532743254b1b051405143215021b6906490324021307385b154425321538642753254b1b051405143215021324021307385b154825342532153 box23830_2_gram2_run32_eq (run_from_eq row23830Orientation.signs 32 43 0xb641b690614061b864a774a67685867576a49043867265727532743286b165b140514321502161b0b69064903240213064a761b57685738576a44253904386727532743286b165b1b05140514321502161b0b69064903240213064a761b57685738576a4b1548253425321539043867276427532743286b165b154b1b05140514321502161b0b69064903240213061b5738576a4b154 box23830_2_gram2_run64_eq (run_from_eq row23830Orientation.signs 32 11 0xb641b690614061b864a774a67685867576a49043867265727532743286b165b140514321502161b0b69064903240213064a761b57685738576a44253904386727532743286b165b1b05140514321502161b0b6906490 box23830_2_gram2_run96_eq (box23830_2_gram2_run128_eq))))

def box23830_2_gram2 : Tree 12 := .close 139 0xb641b690614061b864a774a67685867576a49043867265727532743286b165b140514321502161b0b69064903240213064a761b57685738576a44253904386727532743286b165b1b05140514321502161b0b69064903240213064a761b57685738576a4b1548253425321539043867276427532743286b165b154b1b05140514321502161b0b69064903240213061b5738576a4b1548253425321537532743254b1b051405143215021b6906490324021307385b154425321538642753254b1b051405143215021324021307385b154825342532153753254b1405143215021324021307385b15442532153753254b1432132402130b1544253215384b154b143213240b154425354b184514321b154425354b1b041
private theorem box23830_2_gram2_checked : box23830_2_gram2.checkToFrom row23830Orientation.signs (fun _ => false) box23830_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box23830_2_gram2_run (by decide +kernel)

private def box23830_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_2_gram1_right.bind (run row23830Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23830_2_gram3_run0 : Option (Grid 12) := box23830_2_gram3_run0Rows.map Grid.ofRows
private theorem box23830_2_gram3_run0_eq : (box23830_2_gram1_right.bind (run row23830Orientation.signs 1 0x54b1)) = box23830_2_gram3_run0 := by decide +kernel

private theorem box23830_2_gram3_run : box23830_2_gram1_right.bind (run row23830Orientation.signs 1 0x54b1) = box23830_2_gram3_run0 :=
  box23830_2_gram3_run0_eq

private def box23830_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_2_gram3_run0 0 0 0 5 (161737369898638) false).map Grid.toRows)
private def box23830_2_gram3_left : Option (Grid 12) := box23830_2_gram3_leftRows.map Grid.ofRows
private theorem box23830_2_gram3_left_eq : splitChild? row23830Orientation.signs box23830_2_gram3_run0 0 0 0 5 (161737369898638) false = box23830_2_gram3_left := by decide +kernel

private def box23830_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_2_gram3_run0 0 0 0 5 (161737369898638) true).map Grid.toRows)
private def box23830_2_gram3_right : Option (Grid 12) := box23830_2_gram3_rightRows.map Grid.ofRows
private theorem box23830_2_gram3_right_eq : splitChild? row23830Orientation.signs box23830_2_gram3_run0 0 0 0 5 (161737369898638) true = box23830_2_gram3_right := by decide +kernel

private def box23830_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_2_gram3_left.bind (run row23830Orientation.signs 32 0x964064a774a676a46072703276b1b781745194b0b6906490321064a7738576a47153705361b26172753271327451b251b05176215321502194b061502150213053203210738576a4715361b275327132b251b05185315021b690215021307420532053104210321073857053753270324251b05185315021649021502130531032107385753240515021215021305320321073857532502121505310))).map Grid.toRows)
private def box23830_2_gram4_run0 : Option (Grid 12) := box23830_2_gram4_run0Rows.map Grid.ofRows
private theorem box23830_2_gram4_run0_eq : (box23830_2_gram3_left.bind (run row23830Orientation.signs 32 0x964064a774a676a46072703276b1b781745194b0b6906490321064a7738576a47153705361b26172753271327451b251b05176215321502194b061502150213053203210738576a4715361b275327132b251b05185315021b690215021307420532053104210321073857053753270324251b05185315021649021502130531032107385753240515021215021305320321073857532502121505310)) = box23830_2_gram4_run0 := by decide +kernel

private def box23830_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_2_gram4_run0.bind (run row23830Orientation.signs 32 0x964064a774a676a46072703276b1b781745194b0b6906490321064a7738576a47153705361b26172753271327451b251b05176215321502194b061502150213053203210738576a4715361b275327132b251b05185315021b6902150))).map Grid.toRows)
private def box23830_2_gram4_run32 : Option (Grid 12) := box23830_2_gram4_run32Rows.map Grid.ofRows
private theorem box23830_2_gram4_run32_eq : (box23830_2_gram4_run0.bind (run row23830Orientation.signs 32 0x964064a774a676a46072703276b1b781745194b0b6906490321064a7738576a47153705361b26172753271327451b251b05176215321502194b061502150213053203210738576a4715361b275327132b251b05185315021b6902150)) = box23830_2_gram4_run32 := by decide +kernel

private def box23830_2_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_2_gram4_run32.bind (run row23830Orientation.signs 14 0x964064a774a676a46072703276b1b781745194b0b6906490321064a7))).map Grid.toRows)
private def box23830_2_gram4_run64 : Option (Grid 12) := box23830_2_gram4_run64Rows.map Grid.ofRows
private theorem box23830_2_gram4_run64_eq : (box23830_2_gram4_run32.bind (run row23830Orientation.signs 14 0x964064a774a676a46072703276b1b781745194b0b6906490321064a7)) = box23830_2_gram4_run64 := by decide +kernel

private theorem box23830_2_gram4_run : box23830_2_gram3_left.bind (run row23830Orientation.signs 78 0x964064a774a676a46072703276b1b781745194b0b6906490321064a7738576a47153705361b26172753271327451b251b05176215321502194b061502150213053203210738576a4715361b275327132b251b05185315021b690215021307420532053104210321073857053753270324251b05185315021649021502130531032107385753240515021215021305320321073857532502121505310) = box23830_2_gram4_run64 :=
  run_from_eq row23830Orientation.signs 32 46 0x964064a774a676a46072703276b1b781745194b0b6906490321064a7738576a47153705361b26172753271327451b251b05176215321502194b061502150213053203210738576a4715361b275327132b251b05185315021b690215021307420532053104210321073857053753270324251b05185315021649021502130531032107385753240515021215021305320321073857532502121505310 box23830_2_gram4_run0_eq (run_from_eq row23830Orientation.signs 32 14 0x964064a774a676a46072703276b1b781745194b0b6906490321064a7738576a47153705361b26172753271327451b251b05176215321502194b061502150213053203210738576a4715361b275327132b251b05185315021b6902150 box23830_2_gram4_run32_eq (box23830_2_gram4_run64_eq))

def box23830_2_gram4 : Tree 12 := .close 78 0x964064a774a676a46072703276b1b781745194b0b6906490321064a7738576a47153705361b26172753271327451b251b05176215321502194b061502150213053203210738576a4715361b275327132b251b05185315021b690215021307420532053104210321073857053753270324251b05185315021649021502130531032107385753240515021215021305320321073857532502121505310
private theorem box23830_2_gram4_checked : box23830_2_gram4.checkToFrom row23830Orientation.signs (fun _ => false) box23830_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box23830_2_gram4_run (by decide +kernel)

private theorem box23830_2_gram5_run : box23830_2_gram3_right.bind (run row23830Orientation.signs 0 0x0) = box23830_2_gram3_right :=
  run_from_zero row23830Orientation.signs 0 box23830_2_gram3_right

private def box23830_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_2_gram3_right 0 0 1 11 (86682027774670) false).map Grid.toRows)
private def box23830_2_gram5_left : Option (Grid 12) := box23830_2_gram5_leftRows.map Grid.ofRows
private theorem box23830_2_gram5_left_eq : splitChild? row23830Orientation.signs box23830_2_gram3_right 0 0 1 11 (86682027774670) false = box23830_2_gram5_left := by decide +kernel

private def box23830_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_2_gram3_right 0 0 1 11 (86682027774670) true).map Grid.toRows)
private def box23830_2_gram5_right : Option (Grid 12) := box23830_2_gram5_rightRows.map Grid.ofRows
private theorem box23830_2_gram5_right_eq : splitChild? row23830Orientation.signs box23830_2_gram3_right 0 0 1 11 (86682027774670) true = box23830_2_gram5_right := by decide +kernel

private def box23830_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_2_gram5_left.bind (run row23830Orientation.signs 2 0x425354b1))).map Grid.toRows)
private def box23830_2_gram6_run0 : Option (Grid 12) := box23830_2_gram6_run0Rows.map Grid.ofRows
private theorem box23830_2_gram6_run0_eq : (box23830_2_gram5_left.bind (run row23830Orientation.signs 2 0x425354b1)) = box23830_2_gram6_run0 := by decide +kernel

private theorem box23830_2_gram6_run : box23830_2_gram5_left.bind (run row23830Orientation.signs 2 0x425354b1) = box23830_2_gram6_run0 :=
  box23830_2_gram6_run0_eq

private def box23830_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_2_gram6_run0 0 0 0 5 (183316780378975) false).map Grid.toRows)
private def box23830_2_gram6_left : Option (Grid 12) := box23830_2_gram6_leftRows.map Grid.ofRows
private theorem box23830_2_gram6_left_eq : splitChild? row23830Orientation.signs box23830_2_gram6_run0 0 0 0 5 (183316780378975) false = box23830_2_gram6_left := by decide +kernel

private def box23830_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_2_gram6_run0 0 0 0 5 (183316780378975) true).map Grid.toRows)
private def box23830_2_gram6_right : Option (Grid 12) := box23830_2_gram6_rightRows.map Grid.ofRows
private theorem box23830_2_gram6_right_eq : splitChild? row23830Orientation.signs box23830_2_gram6_run0 0 0 0 5 (183316780378975) true = box23830_2_gram6_right := by decide +kernel

private def box23830_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_2_gram6_left.bind (run row23830Orientation.signs 30 0x738575323210738576a4745382532153753232107385753264902130321086b97385753294b0b69021303210738575324351b0514051432121505310))).map Grid.toRows)
private def box23830_2_gram7_run0 : Option (Grid 12) := box23830_2_gram7_run0Rows.map Grid.ofRows
private theorem box23830_2_gram7_run0_eq : (box23830_2_gram6_left.bind (run row23830Orientation.signs 30 0x738575323210738576a4745382532153753232107385753264902130321086b97385753294b0b69021303210738575324351b0514051432121505310)) = box23830_2_gram7_run0 := by decide +kernel

private theorem box23830_2_gram7_run : box23830_2_gram6_left.bind (run row23830Orientation.signs 30 0x738575323210738576a4745382532153753232107385753264902130321086b97385753294b0b69021303210738575324351b0514051432121505310) = box23830_2_gram7_run0 :=
  box23830_2_gram7_run0_eq

private def box23830_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_2_gram7_run0 0 0 1 11 (74860611466206) false).map Grid.toRows)
private def box23830_2_gram7_left : Option (Grid 12) := box23830_2_gram7_leftRows.map Grid.ofRows
private theorem box23830_2_gram7_left_eq : splitChild? row23830Orientation.signs box23830_2_gram7_run0 0 0 1 11 (74860611466206) false = box23830_2_gram7_left := by decide +kernel

private def box23830_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_2_gram7_run0 0 0 1 11 (74860611466206) true).map Grid.toRows)
private def box23830_2_gram7_right : Option (Grid 12) := box23830_2_gram7_rightRows.map Grid.ofRows
private theorem box23830_2_gram7_right_eq : splitChild? row23830Orientation.signs box23830_2_gram7_run0 0 0 1 11 (74860611466206) true = box23830_2_gram7_right := by decide +kernel

private def box23830_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_2_gram7_left.bind (run row23830Orientation.signs 25 0x867576a47453657286b165b1435164b061b0b69064a774a661b5768576a47453867265727652753286b165b154b1b05161b0))).map Grid.toRows)
private def box23830_2_gram8_run0 : Option (Grid 12) := box23830_2_gram8_run0Rows.map Grid.ofRows
private theorem box23830_2_gram8_run0_eq : (box23830_2_gram7_left.bind (run row23830Orientation.signs 25 0x867576a47453657286b165b1435164b061b0b69064a774a661b5768576a47453867265727652753286b165b154b1b05161b0)) = box23830_2_gram8_run0 := by decide +kernel

private theorem box23830_2_gram8_run : box23830_2_gram7_left.bind (run row23830Orientation.signs 25 0x867576a47453657286b165b1435164b061b0b69064a774a661b5768576a47453867265727652753286b165b154b1b05161b0) = box23830_2_gram8_run0 :=
  box23830_2_gram8_run0_eq

def box23830_2_gram8 : Tree 12 := .close 25 0x867576a47453657286b165b1435164b061b0b69064a774a661b5768576a47453867265727652753286b165b154b1b05161b0
private theorem box23830_2_gram8_checked : box23830_2_gram8.checkToFrom row23830Orientation.signs (fun _ => false) box23830_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box23830_2_gram8_run (by decide +kernel)

private def box23830_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_2_gram7_right.bind (run row23830Orientation.signs 24 0x64a774a67685867576a4867286b176b1b781654164b061b0b690718576a474537153b762765265b154b1b251b05161b0))).map Grid.toRows)
private def box23830_2_gram9_run0 : Option (Grid 12) := box23830_2_gram9_run0Rows.map Grid.ofRows
private theorem box23830_2_gram9_run0_eq : (box23830_2_gram7_right.bind (run row23830Orientation.signs 24 0x64a774a67685867576a4867286b176b1b781654164b061b0b690718576a474537153b762765265b154b1b251b05161b0)) = box23830_2_gram9_run0 := by decide +kernel

private theorem box23830_2_gram9_run : box23830_2_gram7_right.bind (run row23830Orientation.signs 24 0x64a774a67685867576a4867286b176b1b781654164b061b0b690718576a474537153b762765265b154b1b251b05161b0) = box23830_2_gram9_run0 :=
  box23830_2_gram9_run0_eq

def box23830_2_gram9 : Tree 12 := .close 24 0x64a774a67685867576a4867286b176b1b781654164b061b0b690718576a474537153b762765265b154b1b251b05161b0
private theorem box23830_2_gram9_checked : box23830_2_gram9.checkToFrom row23830Orientation.signs (fun _ => false) box23830_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box23830_2_gram9_run (by decide +kernel)

def box23830_2_gram7 : Tree 12 := .split 30 0x738575323210738576a4745382532153753232107385753264902130321086b97385753294b0b69021303210738575324351b0514051432121505310 1 11 (74860611466206) box23830_2_gram8 box23830_2_gram9
private theorem box23830_2_gram7_checked : box23830_2_gram7.checkToFrom row23830Orientation.signs (fun _ => false) box23830_2_gram6_left = true :=
  Tree.checkToFrom_split_eq box23830_2_gram7_run box23830_2_gram7_left_eq box23830_2_gram7_right_eq box23830_2_gram8_checked box23830_2_gram9_checked

private def box23830_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_2_gram6_right.bind (run row23830Orientation.signs 3 0x435140515310))).map Grid.toRows)
private def box23830_2_gram10_run0 : Option (Grid 12) := box23830_2_gram10_run0Rows.map Grid.ofRows
private theorem box23830_2_gram10_run0_eq : (box23830_2_gram6_right.bind (run row23830Orientation.signs 3 0x435140515310)) = box23830_2_gram10_run0 := by decide +kernel

private theorem box23830_2_gram10_run : box23830_2_gram6_right.bind (run row23830Orientation.signs 3 0x435140515310) = box23830_2_gram10_run0 :=
  box23830_2_gram10_run0_eq

private def box23830_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_2_gram10_run0 0 0 1 11 (74860611466206) false).map Grid.toRows)
private def box23830_2_gram10_left : Option (Grid 12) := box23830_2_gram10_leftRows.map Grid.ofRows
private theorem box23830_2_gram10_left_eq : splitChild? row23830Orientation.signs box23830_2_gram10_run0 0 0 1 11 (74860611466206) false = box23830_2_gram10_left := by decide +kernel

private def box23830_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_2_gram10_run0 0 0 1 11 (74860611466206) true).map Grid.toRows)
private def box23830_2_gram10_right : Option (Grid 12) := box23830_2_gram10_rightRows.map Grid.ofRows
private theorem box23830_2_gram10_right_eq : splitChild? row23830Orientation.signs box23830_2_gram10_run0 0 0 1 11 (74860611466206) true = box23830_2_gram10_right := by decide +kernel

private def box23830_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_2_gram10_left.bind (run row23830Orientation.signs 28 0x74a67685867576a4867276527532743286b165b164b061b0b690649086b9738582534253904375324351405194b0b6903240425354b1b051))).map Grid.toRows)
private def box23830_2_gram11_run0 : Option (Grid 12) := box23830_2_gram11_run0Rows.map Grid.ofRows
private theorem box23830_2_gram11_run0_eq : (box23830_2_gram10_left.bind (run row23830Orientation.signs 28 0x74a67685867576a4867276527532743286b165b164b061b0b690649086b9738582534253904375324351405194b0b6903240425354b1b051)) = box23830_2_gram11_run0 := by decide +kernel

private theorem box23830_2_gram11_run : box23830_2_gram10_left.bind (run row23830Orientation.signs 28 0x74a67685867576a4867276527532743286b165b164b061b0b690649086b9738582534253904375324351405194b0b6903240425354b1b051) = box23830_2_gram11_run0 :=
  box23830_2_gram11_run0_eq

def box23830_2_gram11 : Tree 12 := .close 28 0x74a67685867576a4867276527532743286b165b164b061b0b690649086b9738582534253904375324351405194b0b6903240425354b1b051
private theorem box23830_2_gram11_checked : box23830_2_gram11.checkToFrom row23830Orientation.signs (fun _ => false) box23830_2_gram10_left = true :=
  Tree.checkToFrom_close_eq box23830_2_gram11_run (by decide +kernel)

private def box23830_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_2_gram10_right.bind (run row23830Orientation.signs 32 0x90767685867597a476a47094a9649743904397327532743286b194b064b0b69086b964a774a6738576a4904386729762765275327432654194b064b061b0b690649092403240738576a4745382534253904375324351405194b064b0b6903240425354b1b051))).map Grid.toRows)
private def box23830_2_gram12_run0 : Option (Grid 12) := box23830_2_gram12_run0Rows.map Grid.ofRows
private theorem box23830_2_gram12_run0_eq : (box23830_2_gram10_right.bind (run row23830Orientation.signs 32 0x90767685867597a476a47094a9649743904397327532743286b194b064b0b69086b964a774a6738576a4904386729762765275327432654194b064b061b0b690649092403240738576a4745382534253904375324351405194b064b0b6903240425354b1b051)) = box23830_2_gram12_run0 := by decide +kernel

private def box23830_2_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_2_gram12_run0.bind (run row23830Orientation.signs 19 0x90767685867597a476a47094a9649743904397327532743286b194b064b0b69086b964a774a6))).map Grid.toRows)
private def box23830_2_gram12_run32 : Option (Grid 12) := box23830_2_gram12_run32Rows.map Grid.ofRows
private theorem box23830_2_gram12_run32_eq : (box23830_2_gram12_run0.bind (run row23830Orientation.signs 19 0x90767685867597a476a47094a9649743904397327532743286b194b064b0b69086b964a774a6)) = box23830_2_gram12_run32 := by decide +kernel

private theorem box23830_2_gram12_run : box23830_2_gram10_right.bind (run row23830Orientation.signs 51 0x90767685867597a476a47094a9649743904397327532743286b194b064b0b69086b964a774a6738576a4904386729762765275327432654194b064b061b0b690649092403240738576a4745382534253904375324351405194b064b0b6903240425354b1b051) = box23830_2_gram12_run32 :=
  run_from_eq row23830Orientation.signs 32 19 0x90767685867597a476a47094a9649743904397327532743286b194b064b0b69086b964a774a6738576a4904386729762765275327432654194b064b061b0b690649092403240738576a4745382534253904375324351405194b064b0b6903240425354b1b051 box23830_2_gram12_run0_eq (box23830_2_gram12_run32_eq)

def box23830_2_gram12 : Tree 12 := .close 51 0x90767685867597a476a47094a9649743904397327532743286b194b064b0b69086b964a774a6738576a4904386729762765275327432654194b064b061b0b690649092403240738576a4745382534253904375324351405194b064b0b6903240425354b1b051
private theorem box23830_2_gram12_checked : box23830_2_gram12.checkToFrom row23830Orientation.signs (fun _ => false) box23830_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box23830_2_gram12_run (by decide +kernel)

def box23830_2_gram10 : Tree 12 := .split 3 0x435140515310 1 11 (74860611466206) box23830_2_gram11 box23830_2_gram12
private theorem box23830_2_gram10_checked : box23830_2_gram10.checkToFrom row23830Orientation.signs (fun _ => false) box23830_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box23830_2_gram10_run box23830_2_gram10_left_eq box23830_2_gram10_right_eq box23830_2_gram11_checked box23830_2_gram12_checked

def box23830_2_gram6 : Tree 12 := .split 2 0x425354b1 0 5 (183316780378975) box23830_2_gram7 box23830_2_gram10
private theorem box23830_2_gram6_checked : box23830_2_gram6.checkToFrom row23830Orientation.signs (fun _ => false) box23830_2_gram5_left = true :=
  Tree.checkToFrom_split_eq box23830_2_gram6_run box23830_2_gram6_left_eq box23830_2_gram6_right_eq box23830_2_gram7_checked box23830_2_gram10_checked

private def box23830_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_2_gram5_right.bind (run row23830Orientation.signs 2 0x405154b1))).map Grid.toRows)
private def box23830_2_gram13_run0 : Option (Grid 12) := box23830_2_gram13_run0Rows.map Grid.ofRows
private theorem box23830_2_gram13_run0_eq : (box23830_2_gram5_right.bind (run row23830Orientation.signs 2 0x405154b1)) = box23830_2_gram13_run0 := by decide +kernel

private theorem box23830_2_gram13_run : box23830_2_gram5_right.bind (run row23830Orientation.signs 2 0x405154b1) = box23830_2_gram13_run0 :=
  box23830_2_gram13_run0_eq

private def box23830_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_2_gram13_run0 0 0 0 5 (183316780378975) false).map Grid.toRows)
private def box23830_2_gram13_left : Option (Grid 12) := box23830_2_gram13_leftRows.map Grid.ofRows
private theorem box23830_2_gram13_left_eq : splitChild? row23830Orientation.signs box23830_2_gram13_run0 0 0 0 5 (183316780378975) false = box23830_2_gram13_left := by decide +kernel

private def box23830_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_2_gram13_run0 0 0 0 5 (183316780378975) true).map Grid.toRows)
private def box23830_2_gram13_right : Option (Grid 12) := box23830_2_gram13_rightRows.map Grid.ofRows
private theorem box23830_2_gram13_right_eq : splitChild? row23830Orientation.signs box23830_2_gram13_run0 0 0 0 5 (183316780378975) true = box23830_2_gram13_right := by decide +kernel

private def box23830_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_2_gram13_left.bind (run row23830Orientation.signs 14 0x73852153753221303210738521537532213032107385405121505310))).map Grid.toRows)
private def box23830_2_gram14_run0 : Option (Grid 12) := box23830_2_gram14_run0Rows.map Grid.ofRows
private theorem box23830_2_gram14_run0_eq : (box23830_2_gram13_left.bind (run row23830Orientation.signs 14 0x73852153753221303210738521537532213032107385405121505310)) = box23830_2_gram14_run0 := by decide +kernel

private theorem box23830_2_gram14_run : box23830_2_gram13_left.bind (run row23830Orientation.signs 14 0x73852153753221303210738521537532213032107385405121505310) = box23830_2_gram14_run0 :=
  box23830_2_gram14_run0_eq

private def box23830_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_2_gram14_run0 0 0 1 11 (98503444083134) false).map Grid.toRows)
private def box23830_2_gram14_left : Option (Grid 12) := box23830_2_gram14_leftRows.map Grid.ofRows
private theorem box23830_2_gram14_left_eq : splitChild? row23830Orientation.signs box23830_2_gram14_run0 0 0 1 11 (98503444083134) false = box23830_2_gram14_left := by decide +kernel

private def box23830_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_2_gram14_run0 0 0 1 11 (98503444083134) true).map Grid.toRows)
private def box23830_2_gram14_right : Option (Grid 12) := box23830_2_gram14_rightRows.map Grid.ofRows
private theorem box23830_2_gram14_right_eq : splitChild? row23830Orientation.signs box23830_2_gram14_run0 0 0 1 11 (98503444083134) true = box23830_2_gram14_right := by decide +kernel

private def box23830_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_2_gram14_left.bind (run row23830Orientation.signs 26 0xa094a964a072703294b064b064a774a6a276738576a4745370537652753243514051654164b061b0b6907385753254b1b0513210))).map Grid.toRows)
private def box23830_2_gram15_run0 : Option (Grid 12) := box23830_2_gram15_run0Rows.map Grid.ofRows
private theorem box23830_2_gram15_run0_eq : (box23830_2_gram14_left.bind (run row23830Orientation.signs 26 0xa094a964a072703294b064b064a774a6a276738576a4745370537652753243514051654164b061b0b6907385753254b1b0513210)) = box23830_2_gram15_run0 := by decide +kernel

private theorem box23830_2_gram15_run : box23830_2_gram14_left.bind (run row23830Orientation.signs 26 0xa094a964a072703294b064b064a774a6a276738576a4745370537652753243514051654164b061b0b6907385753254b1b0513210) = box23830_2_gram15_run0 :=
  box23830_2_gram15_run0_eq

def box23830_2_gram15 : Tree 12 := .close 26 0xa094a964a072703294b064b064a774a6a276738576a4745370537652753243514051654164b061b0b6907385753254b1b0513210
private theorem box23830_2_gram15_checked : box23830_2_gram15.checkToFrom row23830Orientation.signs (fun _ => false) box23830_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box23830_2_gram15_run (by decide +kernel)

private def box23830_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_2_gram14_right.bind (run row23830Orientation.signs 21 0x60a4a094a964a07264a774a6a27676a4745370537652753243514051654194b064b061b0b69054b1b051))).map Grid.toRows)
private def box23830_2_gram16_run0 : Option (Grid 12) := box23830_2_gram16_run0Rows.map Grid.ofRows
private theorem box23830_2_gram16_run0_eq : (box23830_2_gram14_right.bind (run row23830Orientation.signs 21 0x60a4a094a964a07264a774a6a27676a4745370537652753243514051654194b064b061b0b69054b1b051)) = box23830_2_gram16_run0 := by decide +kernel

private theorem box23830_2_gram16_run : box23830_2_gram14_right.bind (run row23830Orientation.signs 21 0x60a4a094a964a07264a774a6a27676a4745370537652753243514051654194b064b061b0b69054b1b051) = box23830_2_gram16_run0 :=
  box23830_2_gram16_run0_eq

def box23830_2_gram16 : Tree 12 := .close 21 0x60a4a094a964a07264a774a6a27676a4745370537652753243514051654194b064b061b0b69054b1b051
private theorem box23830_2_gram16_checked : box23830_2_gram16.checkToFrom row23830Orientation.signs (fun _ => false) box23830_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box23830_2_gram16_run (by decide +kernel)

def box23830_2_gram14 : Tree 12 := .split 14 0x73852153753221303210738521537532213032107385405121505310 1 11 (98503444083134) box23830_2_gram15 box23830_2_gram16
private theorem box23830_2_gram14_checked : box23830_2_gram14.checkToFrom row23830Orientation.signs (fun _ => false) box23830_2_gram13_left = true :=
  Tree.checkToFrom_split_eq box23830_2_gram14_run box23830_2_gram14_left_eq box23830_2_gram14_right_eq box23830_2_gram15_checked box23830_2_gram16_checked

private def box23830_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_2_gram13_right.bind (run row23830Orientation.signs 22 0x73857532738575327385753232107385215375323210738564902153753294b0321021534351b05121505310))).map Grid.toRows)
private def box23830_2_gram17_run0 : Option (Grid 12) := box23830_2_gram17_run0Rows.map Grid.ofRows
private theorem box23830_2_gram17_run0_eq : (box23830_2_gram13_right.bind (run row23830Orientation.signs 22 0x73857532738575327385753232107385215375323210738564902153753294b0321021534351b05121505310)) = box23830_2_gram17_run0 := by decide +kernel

private theorem box23830_2_gram17_run : box23830_2_gram13_right.bind (run row23830Orientation.signs 22 0x73857532738575327385753232107385215375323210738564902153753294b0321021534351b05121505310) = box23830_2_gram17_run0 :=
  box23830_2_gram17_run0_eq

private def box23830_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_2_gram17_run0 0 0 1 11 (98503444083134) false).map Grid.toRows)
private def box23830_2_gram17_left : Option (Grid 12) := box23830_2_gram17_leftRows.map Grid.ofRows
private theorem box23830_2_gram17_left_eq : splitChild? row23830Orientation.signs box23830_2_gram17_run0 0 0 1 11 (98503444083134) false = box23830_2_gram17_left := by decide +kernel

private def box23830_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_2_gram17_run0 0 0 1 11 (98503444083134) true).map Grid.toRows)
private def box23830_2_gram17_right : Option (Grid 12) := box23830_2_gram17_rightRows.map Grid.ofRows
private theorem box23830_2_gram17_right_eq : splitChild? row23830Orientation.signs box23830_2_gram17_run0 0 0 1 11 (98503444083134) true = box23830_2_gram17_right := by decide +kernel

private def box23830_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_2_gram17_left.bind (run row23830Orientation.signs 32 0xa974a96497647453974397627342753294b064b0b6909240324064a742a774a6a276738576a474534253904376527532654194b064b061b0b690324064a774a676a47453425390437652753243514051654194b064b061b0b6907385753254b1b051))).map Grid.toRows)
private def box23830_2_gram18_run0 : Option (Grid 12) := box23830_2_gram18_run0Rows.map Grid.ofRows
private theorem box23830_2_gram18_run0_eq : (box23830_2_gram17_left.bind (run row23830Orientation.signs 32 0xa974a96497647453974397627342753294b064b0b6909240324064a742a774a6a276738576a474534253904376527532654194b064b061b0b690324064a774a676a47453425390437652753243514051654194b064b061b0b6907385753254b1b051)) = box23830_2_gram18_run0 := by decide +kernel

private def box23830_2_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_2_gram18_run0.bind (run row23830Orientation.signs 17 0xa974a96497647453974397627342753294b064b0b6909240324064a742a774a6a276))).map Grid.toRows)
private def box23830_2_gram18_run32 : Option (Grid 12) := box23830_2_gram18_run32Rows.map Grid.ofRows
private theorem box23830_2_gram18_run32_eq : (box23830_2_gram18_run0.bind (run row23830Orientation.signs 17 0xa974a96497647453974397627342753294b064b0b6909240324064a742a774a6a276)) = box23830_2_gram18_run32 := by decide +kernel

private theorem box23830_2_gram18_run : box23830_2_gram17_left.bind (run row23830Orientation.signs 49 0xa974a96497647453974397627342753294b064b0b6909240324064a742a774a6a276738576a474534253904376527532654194b064b061b0b690324064a774a676a47453425390437652753243514051654194b064b061b0b6907385753254b1b051) = box23830_2_gram18_run32 :=
  run_from_eq row23830Orientation.signs 32 17 0xa974a96497647453974397627342753294b064b0b6909240324064a742a774a6a276738576a474534253904376527532654194b064b061b0b690324064a774a676a47453425390437652753243514051654194b064b061b0b6907385753254b1b051 box23830_2_gram18_run0_eq (box23830_2_gram18_run32_eq)

def box23830_2_gram18 : Tree 12 := .close 49 0xa974a96497647453974397627342753294b064b0b6909240324064a742a774a6a276738576a474534253904376527532654194b064b061b0b690324064a774a676a47453425390437652753243514051654194b064b061b0b6907385753254b1b051
private theorem box23830_2_gram18_checked : box23830_2_gram18.checkToFrom row23830Orientation.signs (fun _ => false) box23830_2_gram17_left = true :=
  Tree.checkToFrom_close_eq box23830_2_gram18_run (by decide +kernel)

private def box23830_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_2_gram17_right.bind (run row23830Orientation.signs 32 0x42a6a296a27676a4a940924064a742a774a6a276a07676a47453a07276527532654194b064b0324064a7a27676a4709497837453425397627652753243514051654194b064b061b0b690924076a498b37453425354b1b351b051))).map Grid.toRows)
private def box23830_2_gram19_run0 : Option (Grid 12) := box23830_2_gram19_run0Rows.map Grid.ofRows
private theorem box23830_2_gram19_run0_eq : (box23830_2_gram17_right.bind (run row23830Orientation.signs 32 0x42a6a296a27676a4a940924064a742a774a6a276a07676a47453a07276527532654194b064b0324064a7a27676a4709497837453425397627652753243514051654194b064b061b0b690924076a498b37453425354b1b351b051)) = box23830_2_gram19_run0 := by decide +kernel

private def box23830_2_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_2_gram19_run0.bind (run row23830Orientation.signs 13 0x42a6a296a27676a4a940924064a742a774a6a276a07676a47453))).map Grid.toRows)
private def box23830_2_gram19_run32 : Option (Grid 12) := box23830_2_gram19_run32Rows.map Grid.ofRows
private theorem box23830_2_gram19_run32_eq : (box23830_2_gram19_run0.bind (run row23830Orientation.signs 13 0x42a6a296a27676a4a940924064a742a774a6a276a07676a47453)) = box23830_2_gram19_run32 := by decide +kernel

private theorem box23830_2_gram19_run : box23830_2_gram17_right.bind (run row23830Orientation.signs 45 0x42a6a296a27676a4a940924064a742a774a6a276a07676a47453a07276527532654194b064b0324064a7a27676a4709497837453425397627652753243514051654194b064b061b0b690924076a498b37453425354b1b351b051) = box23830_2_gram19_run32 :=
  run_from_eq row23830Orientation.signs 32 13 0x42a6a296a27676a4a940924064a742a774a6a276a07676a47453a07276527532654194b064b0324064a7a27676a4709497837453425397627652753243514051654194b064b061b0b690924076a498b37453425354b1b351b051 box23830_2_gram19_run0_eq (box23830_2_gram19_run32_eq)

def box23830_2_gram19 : Tree 12 := .close 45 0x42a6a296a27676a4a940924064a742a774a6a276a07676a47453a07276527532654194b064b0324064a7a27676a4709497837453425397627652753243514051654194b064b061b0b690924076a498b37453425354b1b351b051
private theorem box23830_2_gram19_checked : box23830_2_gram19.checkToFrom row23830Orientation.signs (fun _ => false) box23830_2_gram17_right = true :=
  Tree.checkToFrom_close_eq box23830_2_gram19_run (by decide +kernel)

def box23830_2_gram17 : Tree 12 := .split 22 0x73857532738575327385753232107385215375323210738564902153753294b0321021534351b05121505310 1 11 (98503444083134) box23830_2_gram18 box23830_2_gram19
private theorem box23830_2_gram17_checked : box23830_2_gram17.checkToFrom row23830Orientation.signs (fun _ => false) box23830_2_gram13_right = true :=
  Tree.checkToFrom_split_eq box23830_2_gram17_run box23830_2_gram17_left_eq box23830_2_gram17_right_eq box23830_2_gram18_checked box23830_2_gram19_checked

def box23830_2_gram13 : Tree 12 := .split 2 0x405154b1 0 5 (183316780378975) box23830_2_gram14 box23830_2_gram17
private theorem box23830_2_gram13_checked : box23830_2_gram13.checkToFrom row23830Orientation.signs (fun _ => false) box23830_2_gram5_right = true :=
  Tree.checkToFrom_split_eq box23830_2_gram13_run box23830_2_gram13_left_eq box23830_2_gram13_right_eq box23830_2_gram14_checked box23830_2_gram17_checked

def box23830_2_gram5 : Tree 12 := .split 0 0x0 1 11 (86682027774670) box23830_2_gram6 box23830_2_gram13
private theorem box23830_2_gram5_checked : box23830_2_gram5.checkToFrom row23830Orientation.signs (fun _ => false) box23830_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box23830_2_gram5_run box23830_2_gram5_left_eq box23830_2_gram5_right_eq box23830_2_gram6_checked box23830_2_gram13_checked

def box23830_2_gram3 : Tree 12 := .split 1 0x54b1 0 5 (161737369898638) box23830_2_gram4 box23830_2_gram5
private theorem box23830_2_gram3_checked : box23830_2_gram3.checkToFrom row23830Orientation.signs (fun _ => false) box23830_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box23830_2_gram3_run box23830_2_gram3_left_eq box23830_2_gram3_right_eq box23830_2_gram4_checked box23830_2_gram5_checked

def box23830_2_gram1 : Tree 12 := .split 14 0x50212130321021534251213032102153213032102153213032102153 1 11 (63039195157742) box23830_2_gram2 box23830_2_gram3
theorem box23830_2_gram1_checked : box23830_2_gram1.checkToFrom row23830Orientation.signs (fun _ => false) box23830_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box23830_2_gram1_run box23830_2_gram1_left_eq box23830_2_gram1_right_eq box23830_2_gram2_checked box23830_2_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
