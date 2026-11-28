module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box06.Bounds

/-! # Gram checks for row 27702 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27702_6_gram34_run : box27702_6_gram33_left.bind (run row27702Orientation.signs 0 0x0) = box27702_6_gram33_left :=
  run_from_zero row27702Orientation.signs 0 box27702_6_gram33_left

private def box27702_6_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram33_left 0 0 3 11 (-85536448378965) false).map Grid.toRows)
private def box27702_6_gram34_left : Option (Grid 12) := box27702_6_gram34_leftRows.map Grid.ofRows
private theorem box27702_6_gram34_left_eq : splitChild? row27702Orientation.signs box27702_6_gram33_left 0 0 3 11 (-85536448378965) false = box27702_6_gram34_left := by decide +kernel

private def box27702_6_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram33_left 0 0 3 11 (-85536448378965) true).map Grid.toRows)
private def box27702_6_gram34_right : Option (Grid 12) := box27702_6_gram34_rightRows.map Grid.ofRows
private theorem box27702_6_gram34_right_eq : splitChild? row27702Orientation.signs box27702_6_gram33_left 0 0 3 11 (-85536448378965) true = box27702_6_gram34_right := by decide +kernel

private def box27702_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram34_left.bind (run row27702Orientation.signs 1 0x63b9))).map Grid.toRows)
private def box27702_6_gram35_run0 : Option (Grid 12) := box27702_6_gram35_run0Rows.map Grid.ofRows
private theorem box27702_6_gram35_run0_eq : (box27702_6_gram34_left.bind (run row27702Orientation.signs 1 0x63b9)) = box27702_6_gram35_run0 := by decide +kernel

private theorem box27702_6_gram35_run : box27702_6_gram34_left.bind (run row27702Orientation.signs 1 0x63b9) = box27702_6_gram35_run0 :=
  box27702_6_gram35_run0_eq

private def box27702_6_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram35_run0 0 0 1 11 (41496664715761) false).map Grid.toRows)
private def box27702_6_gram35_left : Option (Grid 12) := box27702_6_gram35_leftRows.map Grid.ofRows
private theorem box27702_6_gram35_left_eq : splitChild? row27702Orientation.signs box27702_6_gram35_run0 0 0 1 11 (41496664715761) false = box27702_6_gram35_left := by decide +kernel

private def box27702_6_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram35_run0 0 0 1 11 (41496664715761) true).map Grid.toRows)
private def box27702_6_gram35_right : Option (Grid 12) := box27702_6_gram35_rightRows.map Grid.ofRows
private theorem box27702_6_gram35_right_eq : splitChild? row27702Orientation.signs box27702_6_gram35_run0 0 0 1 11 (41496664715761) true = box27702_6_gram35_right := by decide +kernel

private def box27702_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram35_left.bind (run row27702Orientation.signs 11 0x21b0b29692b6b210b031619464b391b39143b04343b1))).map Grid.toRows)
private def box27702_6_gram36_run0 : Option (Grid 12) := box27702_6_gram36_run0Rows.map Grid.ofRows
private theorem box27702_6_gram36_run0_eq : (box27702_6_gram35_left.bind (run row27702Orientation.signs 11 0x21b0b29692b6b210b031619464b391b39143b04343b1)) = box27702_6_gram36_run0 := by decide +kernel

private theorem box27702_6_gram36_run : box27702_6_gram35_left.bind (run row27702Orientation.signs 11 0x21b0b29692b6b210b031619464b391b39143b04343b1) = box27702_6_gram36_run0 :=
  box27702_6_gram36_run0_eq

private def box27702_6_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram36_run0 0 0 3 11 (-105676029396978) false).map Grid.toRows)
private def box27702_6_gram36_left : Option (Grid 12) := box27702_6_gram36_leftRows.map Grid.ofRows
private theorem box27702_6_gram36_left_eq : splitChild? row27702Orientation.signs box27702_6_gram36_run0 0 0 3 11 (-105676029396978) false = box27702_6_gram36_left := by decide +kernel

private def box27702_6_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram36_run0 0 0 3 11 (-105676029396978) true).map Grid.toRows)
private def box27702_6_gram36_right : Option (Grid 12) := box27702_6_gram36_rightRows.map Grid.ofRows
private theorem box27702_6_gram36_right_eq : splitChild? row27702Orientation.signs box27702_6_gram36_run0 0 0 3 11 (-105676029396978) true = box27702_6_gram36_right := by decide +kernel

private def box27702_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram36_left.bind (run row27702Orientation.signs 23 0x21b3b36232b1b261b2312130321032b992b6b263613232612130321032b992b6b263326121b063b961b3b0313210))).map Grid.toRows)
private def box27702_6_gram37_run0 : Option (Grid 12) := box27702_6_gram37_run0Rows.map Grid.ofRows
private theorem box27702_6_gram37_run0_eq : (box27702_6_gram36_left.bind (run row27702Orientation.signs 23 0x21b3b36232b1b261b2312130321032b992b6b263613232612130321032b992b6b263326121b063b961b3b0313210)) = box27702_6_gram37_run0 := by decide +kernel

private theorem box27702_6_gram37_run : box27702_6_gram36_left.bind (run row27702Orientation.signs 23 0x21b3b36232b1b261b2312130321032b992b6b263613232612130321032b992b6b263326121b063b961b3b0313210) = box27702_6_gram37_run0 :=
  box27702_6_gram37_run0_eq

def box27702_6_gram37 : Tree 12 := .close 23 0x21b3b36232b1b261b2312130321032b992b6b263613232612130321032b992b6b263326121b063b961b3b0313210
private theorem box27702_6_gram37_checked : box27702_6_gram37.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram36_left = true :=
  Tree.checkToFrom_close_eq box27702_6_gram37_run (by decide +kernel)

private def box27702_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram36_right.bind (run row27702Orientation.signs 12 0x613232b1321063b9619464b391b361b321b3b26343b13210))).map Grid.toRows)
private def box27702_6_gram38_run0 : Option (Grid 12) := box27702_6_gram38_run0Rows.map Grid.ofRows
private theorem box27702_6_gram38_run0_eq : (box27702_6_gram36_right.bind (run row27702Orientation.signs 12 0x613232b1321063b9619464b391b361b321b3b26343b13210)) = box27702_6_gram38_run0 := by decide +kernel

private theorem box27702_6_gram38_run : box27702_6_gram36_right.bind (run row27702Orientation.signs 12 0x613232b1321063b9619464b391b361b321b3b26343b13210) = box27702_6_gram38_run0 :=
  box27702_6_gram38_run0_eq

def box27702_6_gram38 : Tree 12 := .close 12 0x613232b1321063b9619464b391b361b321b3b26343b13210
private theorem box27702_6_gram38_checked : box27702_6_gram38.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram36_right = true :=
  Tree.checkToFrom_close_eq box27702_6_gram38_run (by decide +kernel)

def box27702_6_gram36 : Tree 12 := .split 11 0x21b0b29692b6b210b031619464b391b39143b04343b1 3 11 (-105676029396978) box27702_6_gram37 box27702_6_gram38
private theorem box27702_6_gram36_checked : box27702_6_gram36.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram35_left = true :=
  Tree.checkToFrom_split_eq box27702_6_gram36_run box27702_6_gram36_left_eq box27702_6_gram36_right_eq box27702_6_gram37_checked box27702_6_gram38_checked

private def box27702_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram35_right.bind (run row27702Orientation.signs 6 0x321021b0b031b04343b1b041))).map Grid.toRows)
private def box27702_6_gram39_run0 : Option (Grid 12) := box27702_6_gram39_run0Rows.map Grid.ofRows
private theorem box27702_6_gram39_run0_eq : (box27702_6_gram35_right.bind (run row27702Orientation.signs 6 0x321021b0b031b04343b1b041)) = box27702_6_gram39_run0 := by decide +kernel

private theorem box27702_6_gram39_run : box27702_6_gram35_right.bind (run row27702Orientation.signs 6 0x321021b0b031b04343b1b041) = box27702_6_gram39_run0 :=
  box27702_6_gram39_run0_eq

private def box27702_6_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram39_run0 0 0 3 11 (-105676029396978) false).map Grid.toRows)
private def box27702_6_gram39_left : Option (Grid 12) := box27702_6_gram39_leftRows.map Grid.ofRows
private theorem box27702_6_gram39_left_eq : splitChild? row27702Orientation.signs box27702_6_gram39_run0 0 0 3 11 (-105676029396978) false = box27702_6_gram39_left := by decide +kernel

private def box27702_6_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram39_run0 0 0 3 11 (-105676029396978) true).map Grid.toRows)
private def box27702_6_gram39_right : Option (Grid 12) := box27702_6_gram39_rightRows.map Grid.ofRows
private theorem box27702_6_gram39_right_eq : splitChild? row27702Orientation.signs box27702_6_gram39_run0 0 0 3 11 (-105676029396978) true = box27702_6_gram39_right := by decide +kernel

private def box27702_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram39_left.bind (run row27702Orientation.signs 32 0x95a2a972974252b1b24192412130321042a7a274a4b3a25343b2a47252b142b1b26132612130321042a792b6ba85a253613285b152b1b261326121b03210a2b3b2638163613221b03210a9b8a4b8ba85526385b184b1b261326152b021b08563b263816365b1b261326161b36193321065b3a4b391b38593849321b086b963b9a3b891b898b381b3ba5343b150b1b031))).map Grid.toRows)
private def box27702_6_gram40_run0 : Option (Grid 12) := box27702_6_gram40_run0Rows.map Grid.ofRows
private theorem box27702_6_gram40_run0_eq : (box27702_6_gram39_left.bind (run row27702Orientation.signs 32 0x95a2a972974252b1b24192412130321042a7a274a4b3a25343b2a47252b142b1b26132612130321042a792b6ba85a253613285b152b1b261326121b03210a2b3b2638163613221b03210a9b8a4b8ba85526385b184b1b261326152b021b08563b263816365b1b261326161b36193321065b3a4b391b38593849321b086b963b9a3b891b898b381b3ba5343b150b1b031)) = box27702_6_gram40_run0 := by decide +kernel

private def box27702_6_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram40_run0.bind (run row27702Orientation.signs 32 0x95a2a972974252b1b24192412130321042a7a274a4b3a25343b2a47252b142b1b26132612130321042a792b6ba85a253613285b152b1b261326121b03210a2b3b2638163613221b03210a9b8a4b8ba85))).map Grid.toRows)
private def box27702_6_gram40_run32 : Option (Grid 12) := box27702_6_gram40_run32Rows.map Grid.ofRows
private theorem box27702_6_gram40_run32_eq : (box27702_6_gram40_run0.bind (run row27702Orientation.signs 32 0x95a2a972974252b1b24192412130321042a7a274a4b3a25343b2a47252b142b1b26132612130321042a792b6ba85a253613285b152b1b261326121b03210a2b3b2638163613221b03210a9b8a4b8ba85)) = box27702_6_gram40_run32 := by decide +kernel

private def box27702_6_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram40_run32.bind (run row27702Orientation.signs 8 0x95a2a972974252b1b241924121303210))).map Grid.toRows)
private def box27702_6_gram40_run64 : Option (Grid 12) := box27702_6_gram40_run64Rows.map Grid.ofRows
private theorem box27702_6_gram40_run64_eq : (box27702_6_gram40_run32.bind (run row27702Orientation.signs 8 0x95a2a972974252b1b241924121303210)) = box27702_6_gram40_run64 := by decide +kernel

private theorem box27702_6_gram40_run : box27702_6_gram39_left.bind (run row27702Orientation.signs 72 0x95a2a972974252b1b24192412130321042a7a274a4b3a25343b2a47252b142b1b26132612130321042a792b6ba85a253613285b152b1b261326121b03210a2b3b2638163613221b03210a9b8a4b8ba85526385b184b1b261326152b021b08563b263816365b1b261326161b36193321065b3a4b391b38593849321b086b963b9a3b891b898b381b3ba5343b150b1b031) = box27702_6_gram40_run64 :=
  run_from_eq row27702Orientation.signs 32 40 0x95a2a972974252b1b24192412130321042a7a274a4b3a25343b2a47252b142b1b26132612130321042a792b6ba85a253613285b152b1b261326121b03210a2b3b2638163613221b03210a9b8a4b8ba85526385b184b1b261326152b021b08563b263816365b1b261326161b36193321065b3a4b391b38593849321b086b963b9a3b891b898b381b3ba5343b150b1b031 box27702_6_gram40_run0_eq (run_from_eq row27702Orientation.signs 32 8 0x95a2a972974252b1b24192412130321042a7a274a4b3a25343b2a47252b142b1b26132612130321042a792b6ba85a253613285b152b1b261326121b03210a2b3b2638163613221b03210a9b8a4b8ba85 box27702_6_gram40_run32_eq (box27702_6_gram40_run64_eq))

def box27702_6_gram40 : Tree 12 := .close 72 0x95a2a972974252b1b24192412130321042a7a274a4b3a25343b2a47252b142b1b26132612130321042a792b6ba85a253613285b152b1b261326121b03210a2b3b2638163613221b03210a9b8a4b8ba85526385b184b1b261326152b021b08563b263816365b1b261326161b36193321065b3a4b391b38593849321b086b963b9a3b891b898b381b3ba5343b150b1b031
private theorem box27702_6_gram40_checked : box27702_6_gram40.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram39_left = true :=
  Tree.checkToFrom_close_eq box27702_6_gram40_run (by decide +kernel)

private def box27702_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram39_right.bind (run row27702Orientation.signs 26 0xb1626132b2312130321032b992b6b2632130321032b992b661b3b26332b1b26121b0b21063b9619464b391b361b3914343b1b031))).map Grid.toRows)
private def box27702_6_gram41_run0 : Option (Grid 12) := box27702_6_gram41_run0Rows.map Grid.ofRows
private theorem box27702_6_gram41_run0_eq : (box27702_6_gram39_right.bind (run row27702Orientation.signs 26 0xb1626132b2312130321032b992b6b2632130321032b992b661b3b26332b1b26121b0b21063b9619464b391b361b3914343b1b031)) = box27702_6_gram41_run0 := by decide +kernel

private theorem box27702_6_gram41_run : box27702_6_gram39_right.bind (run row27702Orientation.signs 26 0xb1626132b2312130321032b992b6b2632130321032b992b661b3b26332b1b26121b0b21063b9619464b391b361b3914343b1b031) = box27702_6_gram41_run0 :=
  box27702_6_gram41_run0_eq

def box27702_6_gram41 : Tree 12 := .close 26 0xb1626132b2312130321032b992b6b2632130321032b992b661b3b26332b1b26121b0b21063b9619464b391b361b3914343b1b031
private theorem box27702_6_gram41_checked : box27702_6_gram41.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram39_right = true :=
  Tree.checkToFrom_close_eq box27702_6_gram41_run (by decide +kernel)

def box27702_6_gram39 : Tree 12 := .split 6 0x321021b0b031b04343b1b041 3 11 (-105676029396978) box27702_6_gram40 box27702_6_gram41
private theorem box27702_6_gram39_checked : box27702_6_gram39.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram35_right = true :=
  Tree.checkToFrom_split_eq box27702_6_gram39_run box27702_6_gram39_left_eq box27702_6_gram39_right_eq box27702_6_gram40_checked box27702_6_gram41_checked

def box27702_6_gram35 : Tree 12 := .split 1 0x63b9 1 11 (41496664715761) box27702_6_gram36 box27702_6_gram39
private theorem box27702_6_gram35_checked : box27702_6_gram35.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram34_left = true :=
  Tree.checkToFrom_split_eq box27702_6_gram35_run box27702_6_gram35_left_eq box27702_6_gram35_right_eq box27702_6_gram36_checked box27702_6_gram39_checked

private def box27702_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram34_right.bind (run row27702Orientation.signs 25 0x913232b1b26192312130321092b632b1b2612130321032b6619421b0b210b09464b39143b431b031403163b943b9b04343b1))).map Grid.toRows)
private def box27702_6_gram42_run0 : Option (Grid 12) := box27702_6_gram42_run0Rows.map Grid.ofRows
private theorem box27702_6_gram42_run0_eq : (box27702_6_gram34_right.bind (run row27702Orientation.signs 25 0x913232b1b26192312130321092b632b1b2612130321032b6619421b0b210b09464b39143b431b031403163b943b9b04343b1)) = box27702_6_gram42_run0 := by decide +kernel

private theorem box27702_6_gram42_run : box27702_6_gram34_right.bind (run row27702Orientation.signs 25 0x913232b1b26192312130321092b632b1b2612130321032b6619421b0b210b09464b39143b431b031403163b943b9b04343b1) = box27702_6_gram42_run0 :=
  box27702_6_gram42_run0_eq

def box27702_6_gram42 : Tree 12 := .close 25 0x913232b1b26192312130321092b632b1b2612130321032b6619421b0b210b09464b39143b431b031403163b943b9b04343b1
private theorem box27702_6_gram42_checked : box27702_6_gram42.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram34_right = true :=
  Tree.checkToFrom_close_eq box27702_6_gram42_run (by decide +kernel)

def box27702_6_gram34 : Tree 12 := .split 0 0x0 3 11 (-85536448378965) box27702_6_gram35 box27702_6_gram42
theorem box27702_6_gram34_checked : box27702_6_gram34.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram33_left = true :=
  Tree.checkToFrom_split_eq box27702_6_gram34_run box27702_6_gram34_left_eq box27702_6_gram34_right_eq box27702_6_gram35_checked box27702_6_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
