module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.Bounds

/-! # Gram checks for row 12112 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_16_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram601_right.bind (run row12112Orientation.signs 17 0x21304210321021303210213032102130321021303210213061203210425372302130))).map Grid.toRows)
private def box12112_16_gram669_run0 : Option (Grid 12) := box12112_16_gram669_run0Rows.map Grid.ofRows
private theorem box12112_16_gram669_run0_eq : (box12112_16_gram601_right.bind (run row12112Orientation.signs 17 0x21304210321021303210213032102130321021303210213061203210425372302130)) = box12112_16_gram669_run0 := by decide +kernel

private theorem box12112_16_gram669_run : box12112_16_gram601_right.bind (run row12112Orientation.signs 17 0x21304210321021303210213032102130321021303210213061203210425372302130) = box12112_16_gram669_run0 :=
  box12112_16_gram669_run0_eq

private def box12112_16_gram669_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram669_run0 0 0 3 6 (63678530527681) false).map Grid.toRows)
private def box12112_16_gram669_left : Option (Grid 12) := box12112_16_gram669_leftRows.map Grid.ofRows
private theorem box12112_16_gram669_left_eq : splitChild? row12112Orientation.signs box12112_16_gram669_run0 0 0 3 6 (63678530527681) false = box12112_16_gram669_left := by decide +kernel

private def box12112_16_gram669_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram669_run0 0 0 3 6 (63678530527681) true).map Grid.toRows)
private def box12112_16_gram669_right : Option (Grid 12) := box12112_16_gram669_rightRows.map Grid.ofRows
private theorem box12112_16_gram669_right_eq : splitChild? row12112Orientation.signs box12112_16_gram669_run0 0 0 3 6 (63678530527681) true = box12112_16_gram669_right := by decide +kernel

private def box12112_16_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram669_left.bind (run row12112Orientation.signs 5 0x51325120506265326032))).map Grid.toRows)
private def box12112_16_gram670_run0 : Option (Grid 12) := box12112_16_gram670_run0Rows.map Grid.ofRows
private theorem box12112_16_gram670_run0_eq : (box12112_16_gram669_left.bind (run row12112Orientation.signs 5 0x51325120506265326032)) = box12112_16_gram670_run0 := by decide +kernel

private theorem box12112_16_gram670_run : box12112_16_gram669_left.bind (run row12112Orientation.signs 5 0x51325120506265326032) = box12112_16_gram670_run0 :=
  box12112_16_gram670_run0_eq

private def box12112_16_gram670_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram670_run0 0 0 2 8 (-68405297885430) false).map Grid.toRows)
private def box12112_16_gram670_left : Option (Grid 12) := box12112_16_gram670_leftRows.map Grid.ofRows
private theorem box12112_16_gram670_left_eq : splitChild? row12112Orientation.signs box12112_16_gram670_run0 0 0 2 8 (-68405297885430) false = box12112_16_gram670_left := by decide +kernel

private def box12112_16_gram670_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram670_run0 0 0 2 8 (-68405297885430) true).map Grid.toRows)
private def box12112_16_gram670_right : Option (Grid 12) := box12112_16_gram670_rightRows.map Grid.ofRows
private theorem box12112_16_gram670_right_eq : splitChild? row12112Orientation.signs box12112_16_gram670_run0 0 0 2 8 (-68405297885430) true = box12112_16_gram670_right := by decide +kernel

private def box12112_16_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram670_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_16_gram671_run0 : Option (Grid 12) := box12112_16_gram671_run0Rows.map Grid.ofRows
private theorem box12112_16_gram671_run0_eq : (box12112_16_gram670_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_16_gram671_run0 := by decide +kernel

private theorem box12112_16_gram671_run : box12112_16_gram670_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_16_gram671_run0 :=
  box12112_16_gram671_run0_eq

private def box12112_16_gram671_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram671_run0 0 0 3 6 (39803604224388) false).map Grid.toRows)
private def box12112_16_gram671_left : Option (Grid 12) := box12112_16_gram671_leftRows.map Grid.ofRows
private theorem box12112_16_gram671_left_eq : splitChild? row12112Orientation.signs box12112_16_gram671_run0 0 0 3 6 (39803604224388) false = box12112_16_gram671_left := by decide +kernel

private def box12112_16_gram671_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram671_run0 0 0 3 6 (39803604224388) true).map Grid.toRows)
private def box12112_16_gram671_right : Option (Grid 12) := box12112_16_gram671_rightRows.map Grid.ofRows
private theorem box12112_16_gram671_right_eq : splitChild? row12112Orientation.signs box12112_16_gram671_run0 0 0 3 6 (39803604224388) true = box12112_16_gram671_right := by decide +kernel

private def box12112_16_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram671_left.bind (run row12112Orientation.signs 2 0xb1626130))).map Grid.toRows)
private def box12112_16_gram672_run0 : Option (Grid 12) := box12112_16_gram672_run0Rows.map Grid.ofRows
private theorem box12112_16_gram672_run0_eq : (box12112_16_gram671_left.bind (run row12112Orientation.signs 2 0xb1626130)) = box12112_16_gram672_run0 := by decide +kernel

private theorem box12112_16_gram672_run : box12112_16_gram671_left.bind (run row12112Orientation.signs 2 0xb1626130) = box12112_16_gram672_run0 :=
  box12112_16_gram672_run0_eq

private def box12112_16_gram672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram672_run0 0 0 2 8 (-91492429629099) false).map Grid.toRows)
private def box12112_16_gram672_left : Option (Grid 12) := box12112_16_gram672_leftRows.map Grid.ofRows
private theorem box12112_16_gram672_left_eq : splitChild? row12112Orientation.signs box12112_16_gram672_run0 0 0 2 8 (-91492429629099) false = box12112_16_gram672_left := by decide +kernel

private def box12112_16_gram672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram672_run0 0 0 2 8 (-91492429629099) true).map Grid.toRows)
private def box12112_16_gram672_right : Option (Grid 12) := box12112_16_gram672_rightRows.map Grid.ofRows
private theorem box12112_16_gram672_right_eq : splitChild? row12112Orientation.signs box12112_16_gram672_run0 0 0 2 8 (-91492429629099) true = box12112_16_gram672_right := by decide +kernel

private def box12112_16_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram672_left.bind (run row12112Orientation.signs 1 0x8132))).map Grid.toRows)
private def box12112_16_gram673_run0 : Option (Grid 12) := box12112_16_gram673_run0Rows.map Grid.ofRows
private theorem box12112_16_gram673_run0_eq : (box12112_16_gram672_left.bind (run row12112Orientation.signs 1 0x8132)) = box12112_16_gram673_run0 := by decide +kernel

private theorem box12112_16_gram673_run : box12112_16_gram672_left.bind (run row12112Orientation.signs 1 0x8132) = box12112_16_gram673_run0 :=
  box12112_16_gram673_run0_eq

private def box12112_16_gram673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram673_run0 0 0 3 6 (27866141072741) false).map Grid.toRows)
private def box12112_16_gram673_left : Option (Grid 12) := box12112_16_gram673_leftRows.map Grid.ofRows
private theorem box12112_16_gram673_left_eq : splitChild? row12112Orientation.signs box12112_16_gram673_run0 0 0 3 6 (27866141072741) false = box12112_16_gram673_left := by decide +kernel

private def box12112_16_gram673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram673_run0 0 0 3 6 (27866141072741) true).map Grid.toRows)
private def box12112_16_gram673_right : Option (Grid 12) := box12112_16_gram673_rightRows.map Grid.ofRows
private theorem box12112_16_gram673_right_eq : splitChild? row12112Orientation.signs box12112_16_gram673_run0 0 0 3 6 (27866141072741) true = box12112_16_gram673_right := by decide +kernel

private def box12112_16_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram673_left.bind (run row12112Orientation.signs 10 0x8690907170637683918386739362906261326032))).map Grid.toRows)
private def box12112_16_gram674_run0 : Option (Grid 12) := box12112_16_gram674_run0Rows.map Grid.ofRows
private theorem box12112_16_gram674_run0_eq : (box12112_16_gram673_left.bind (run row12112Orientation.signs 10 0x8690907170637683918386739362906261326032)) = box12112_16_gram674_run0 := by decide +kernel

private theorem box12112_16_gram674_run : box12112_16_gram673_left.bind (run row12112Orientation.signs 10 0x8690907170637683918386739362906261326032) = box12112_16_gram674_run0 :=
  box12112_16_gram674_run0_eq

private def box12112_16_gram674_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram674_run0 0 0 2 8 (-103035995500933) false).map Grid.toRows)
private def box12112_16_gram674_left : Option (Grid 12) := box12112_16_gram674_leftRows.map Grid.ofRows
private theorem box12112_16_gram674_left_eq : splitChild? row12112Orientation.signs box12112_16_gram674_run0 0 0 2 8 (-103035995500933) false = box12112_16_gram674_left := by decide +kernel

private def box12112_16_gram674_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram674_run0 0 0 2 8 (-103035995500933) true).map Grid.toRows)
private def box12112_16_gram674_right : Option (Grid 12) := box12112_16_gram674_rightRows.map Grid.ofRows
private theorem box12112_16_gram674_right_eq : splitChild? row12112Orientation.signs box12112_16_gram674_run0 0 0 2 8 (-103035995500933) true = box12112_16_gram674_right := by decide +kernel

private def box12112_16_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram674_left.bind (run row12112Orientation.signs 11 0x81968193918386929382936292719286728386328132))).map Grid.toRows)
private def box12112_16_gram675_run0 : Option (Grid 12) := box12112_16_gram675_run0Rows.map Grid.ofRows
private theorem box12112_16_gram675_run0_eq : (box12112_16_gram674_left.bind (run row12112Orientation.signs 11 0x81968193918386929382936292719286728386328132)) = box12112_16_gram675_run0 := by decide +kernel

private theorem box12112_16_gram675_run : box12112_16_gram674_left.bind (run row12112Orientation.signs 11 0x81968193918386929382936292719286728386328132) = box12112_16_gram675_run0 :=
  box12112_16_gram675_run0_eq

def box12112_16_gram675 : Tree 12 := .close 11 0x81968193918386929382936292719286728386328132
private theorem box12112_16_gram675_checked : box12112_16_gram675.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram674_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram675_run (by decide +kernel)

private def box12112_16_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram674_right.bind (run row12112Orientation.signs 1 0x7683))).map Grid.toRows)
private def box12112_16_gram676_run0 : Option (Grid 12) := box12112_16_gram676_run0Rows.map Grid.ofRows
private theorem box12112_16_gram676_run0_eq : (box12112_16_gram674_right.bind (run row12112Orientation.signs 1 0x7683)) = box12112_16_gram676_run0 := by decide +kernel

private theorem box12112_16_gram676_run : box12112_16_gram674_right.bind (run row12112Orientation.signs 1 0x7683) = box12112_16_gram676_run0 :=
  box12112_16_gram676_run0_eq

private def box12112_16_gram676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram676_run0 0 0 2 3 (93912405895435) false).map Grid.toRows)
private def box12112_16_gram676_left : Option (Grid 12) := box12112_16_gram676_leftRows.map Grid.ofRows
private theorem box12112_16_gram676_left_eq : splitChild? row12112Orientation.signs box12112_16_gram676_run0 0 0 2 3 (93912405895435) false = box12112_16_gram676_left := by decide +kernel

private def box12112_16_gram676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram676_run0 0 0 2 3 (93912405895435) true).map Grid.toRows)
private def box12112_16_gram676_right : Option (Grid 12) := box12112_16_gram676_rightRows.map Grid.ofRows
private theorem box12112_16_gram676_right_eq : splitChild? row12112Orientation.signs box12112_16_gram676_run0 0 0 2 3 (93912405895435) true = box12112_16_gram676_right := by decide +kernel

private def box12112_16_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram676_left.bind (run row12112Orientation.signs 23 0xb1a5a194b563a982b372b172653271329271a251b276a19476837283918372635382518293628632813251322130))).map Grid.toRows)
private def box12112_16_gram677_run0 : Option (Grid 12) := box12112_16_gram677_run0Rows.map Grid.ofRows
private theorem box12112_16_gram677_run0_eq : (box12112_16_gram676_left.bind (run row12112Orientation.signs 23 0xb1a5a194b563a982b372b172653271329271a251b276a19476837283918372635382518293628632813251322130)) = box12112_16_gram677_run0 := by decide +kernel

private theorem box12112_16_gram677_run : box12112_16_gram676_left.bind (run row12112Orientation.signs 23 0xb1a5a194b563a982b372b172653271329271a251b276a19476837283918372635382518293628632813251322130) = box12112_16_gram677_run0 :=
  box12112_16_gram677_run0_eq

def box12112_16_gram677 : Tree 12 := .close 23 0xb1a5a194b563a982b372b172653271329271a251b276a19476837283918372635382518293628632813251322130
private theorem box12112_16_gram677_checked : box12112_16_gram677.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram676_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram677_run (by decide +kernel)

private def box12112_16_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram676_right.bind (run row12112Orientation.signs 32 0x6194645365826132432186904210321054968063658295629062603243919271907142518690213032109286728391837063936290628632653281325132603292712130))).map Grid.toRows)
private def box12112_16_gram678_run0 : Option (Grid 12) := box12112_16_gram678_run0Rows.map Grid.ofRows
private theorem box12112_16_gram678_run0_eq : (box12112_16_gram676_right.bind (run row12112Orientation.signs 32 0x6194645365826132432186904210321054968063658295629062603243919271907142518690213032109286728391837063936290628632653281325132603292712130)) = box12112_16_gram678_run0 := by decide +kernel

private def box12112_16_gram678_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram678_run0.bind (run row12112Orientation.signs 2 0x61946453))).map Grid.toRows)
private def box12112_16_gram678_run32 : Option (Grid 12) := box12112_16_gram678_run32Rows.map Grid.ofRows
private theorem box12112_16_gram678_run32_eq : (box12112_16_gram678_run0.bind (run row12112Orientation.signs 2 0x61946453)) = box12112_16_gram678_run32 := by decide +kernel

private theorem box12112_16_gram678_run : box12112_16_gram676_right.bind (run row12112Orientation.signs 34 0x6194645365826132432186904210321054968063658295629062603243919271907142518690213032109286728391837063936290628632653281325132603292712130) = box12112_16_gram678_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x6194645365826132432186904210321054968063658295629062603243919271907142518690213032109286728391837063936290628632653281325132603292712130 box12112_16_gram678_run0_eq (box12112_16_gram678_run32_eq)

def box12112_16_gram678 : Tree 12 := .close 34 0x6194645365826132432186904210321054968063658295629062603243919271907142518690213032109286728391837063936290628632653281325132603292712130
private theorem box12112_16_gram678_checked : box12112_16_gram678.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram676_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram678_run (by decide +kernel)

def box12112_16_gram676 : Tree 12 := .split 1 0x7683 2 3 (93912405895435) box12112_16_gram677 box12112_16_gram678
private theorem box12112_16_gram676_checked : box12112_16_gram676.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram674_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram676_run box12112_16_gram676_left_eq box12112_16_gram676_right_eq box12112_16_gram677_checked box12112_16_gram678_checked

def box12112_16_gram674 : Tree 12 := .split 10 0x8690907170637683918386739362906261326032 2 8 (-103035995500933) box12112_16_gram675 box12112_16_gram676
private theorem box12112_16_gram674_checked : box12112_16_gram674.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram673_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram674_run box12112_16_gram674_left_eq box12112_16_gram674_right_eq box12112_16_gram675_checked box12112_16_gram676_checked

private def box12112_16_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram673_right.bind (run row12112Orientation.signs 10 0x8690907170637683918386739362906261326032))).map Grid.toRows)
private def box12112_16_gram679_run0 : Option (Grid 12) := box12112_16_gram679_run0Rows.map Grid.ofRows
private theorem box12112_16_gram679_run0_eq : (box12112_16_gram673_right.bind (run row12112Orientation.signs 10 0x8690907170637683918386739362906261326032)) = box12112_16_gram679_run0 := by decide +kernel

private theorem box12112_16_gram679_run : box12112_16_gram673_right.bind (run row12112Orientation.signs 10 0x8690907170637683918386739362906261326032) = box12112_16_gram679_run0 :=
  box12112_16_gram679_run0_eq

private def box12112_16_gram679_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram679_run0 0 0 2 8 (-103035995500933) false).map Grid.toRows)
private def box12112_16_gram679_left : Option (Grid 12) := box12112_16_gram679_leftRows.map Grid.ofRows
private theorem box12112_16_gram679_left_eq : splitChild? row12112Orientation.signs box12112_16_gram679_run0 0 0 2 8 (-103035995500933) false = box12112_16_gram679_left := by decide +kernel

private def box12112_16_gram679_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram679_run0 0 0 2 8 (-103035995500933) true).map Grid.toRows)
private def box12112_16_gram679_right : Option (Grid 12) := box12112_16_gram679_rightRows.map Grid.ofRows
private theorem box12112_16_gram679_right_eq : splitChild? row12112Orientation.signs box12112_16_gram679_run0 0 0 2 8 (-103035995500933) true = box12112_16_gram679_right := by decide +kernel

private def box12112_16_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram679_left.bind (run row12112Orientation.signs 13 0x6194643043914031918393624391927192867283918386328132))).map Grid.toRows)
private def box12112_16_gram680_run0 : Option (Grid 12) := box12112_16_gram680_run0Rows.map Grid.ofRows
private theorem box12112_16_gram680_run0_eq : (box12112_16_gram679_left.bind (run row12112Orientation.signs 13 0x6194643043914031918393624391927192867283918386328132)) = box12112_16_gram680_run0 := by decide +kernel

private theorem box12112_16_gram680_run : box12112_16_gram679_left.bind (run row12112Orientation.signs 13 0x6194643043914031918393624391927192867283918386328132) = box12112_16_gram680_run0 :=
  box12112_16_gram680_run0_eq

def box12112_16_gram680 : Tree 12 := .close 13 0x6194643043914031918393624391927192867283918386328132
private theorem box12112_16_gram680_checked : box12112_16_gram680.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram679_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram680_run (by decide +kernel)

private def box12112_16_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram679_right.bind (run row12112Orientation.signs 1 0x7683))).map Grid.toRows)
private def box12112_16_gram681_run0 : Option (Grid 12) := box12112_16_gram681_run0Rows.map Grid.ofRows
private theorem box12112_16_gram681_run0_eq : (box12112_16_gram679_right.bind (run row12112Orientation.signs 1 0x7683)) = box12112_16_gram681_run0 := by decide +kernel

private theorem box12112_16_gram681_run : box12112_16_gram679_right.bind (run row12112Orientation.signs 1 0x7683) = box12112_16_gram681_run0 :=
  box12112_16_gram681_run0_eq

private def box12112_16_gram681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram681_run0 0 0 2 3 (93912405895435) false).map Grid.toRows)
private def box12112_16_gram681_left : Option (Grid 12) := box12112_16_gram681_leftRows.map Grid.ofRows
private theorem box12112_16_gram681_left_eq : splitChild? row12112Orientation.signs box12112_16_gram681_run0 0 0 2 3 (93912405895435) false = box12112_16_gram681_left := by decide +kernel

private def box12112_16_gram681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram681_run0 0 0 2 3 (93912405895435) true).map Grid.toRows)
private def box12112_16_gram681_right : Option (Grid 12) := box12112_16_gram681_rightRows.map Grid.ofRows
private theorem box12112_16_gram681_right_eq : splitChild? row12112Orientation.signs box12112_16_gram681_run0 0 0 2 3 (93912405895435) true = box12112_16_gram681_right := by decide +kernel

private def box12112_16_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram681_left.bind (run row12112Orientation.signs 21 0xb1a5a194b563a982b372b172653271329271a251b276a194768372839183726353825182936286328132))).map Grid.toRows)
private def box12112_16_gram682_run0 : Option (Grid 12) := box12112_16_gram682_run0Rows.map Grid.ofRows
private theorem box12112_16_gram682_run0_eq : (box12112_16_gram681_left.bind (run row12112Orientation.signs 21 0xb1a5a194b563a982b372b172653271329271a251b276a194768372839183726353825182936286328132)) = box12112_16_gram682_run0 := by decide +kernel

private theorem box12112_16_gram682_run : box12112_16_gram681_left.bind (run row12112Orientation.signs 21 0xb1a5a194b563a982b372b172653271329271a251b276a194768372839183726353825182936286328132) = box12112_16_gram682_run0 :=
  box12112_16_gram682_run0_eq

def box12112_16_gram682 : Tree 12 := .close 21 0xb1a5a194b563a982b372b172653271329271a251b276a194768372839183726353825182936286328132
private theorem box12112_16_gram682_checked : box12112_16_gram682.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram681_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram682_run (by decide +kernel)

private def box12112_16_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram681_right.bind (run row12112Orientation.signs 21 0x964164306194918340639362643261324031432142106032439142513210918393628132513292712130))).map Grid.toRows)
private def box12112_16_gram683_run0 : Option (Grid 12) := box12112_16_gram683_run0Rows.map Grid.ofRows
private theorem box12112_16_gram683_run0_eq : (box12112_16_gram681_right.bind (run row12112Orientation.signs 21 0x964164306194918340639362643261324031432142106032439142513210918393628132513292712130)) = box12112_16_gram683_run0 := by decide +kernel

private theorem box12112_16_gram683_run : box12112_16_gram681_right.bind (run row12112Orientation.signs 21 0x964164306194918340639362643261324031432142106032439142513210918393628132513292712130) = box12112_16_gram683_run0 :=
  box12112_16_gram683_run0_eq

def box12112_16_gram683 : Tree 12 := .close 21 0x964164306194918340639362643261324031432142106032439142513210918393628132513292712130
private theorem box12112_16_gram683_checked : box12112_16_gram683.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram681_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram683_run (by decide +kernel)

def box12112_16_gram681 : Tree 12 := .split 1 0x7683 2 3 (93912405895435) box12112_16_gram682 box12112_16_gram683
private theorem box12112_16_gram681_checked : box12112_16_gram681.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram679_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram681_run box12112_16_gram681_left_eq box12112_16_gram681_right_eq box12112_16_gram682_checked box12112_16_gram683_checked

def box12112_16_gram679 : Tree 12 := .split 10 0x8690907170637683918386739362906261326032 2 8 (-103035995500933) box12112_16_gram680 box12112_16_gram681
private theorem box12112_16_gram679_checked : box12112_16_gram679.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram673_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram679_run box12112_16_gram679_left_eq box12112_16_gram679_right_eq box12112_16_gram680_checked box12112_16_gram681_checked

def box12112_16_gram673 : Tree 12 := .split 1 0x8132 3 6 (27866141072741) box12112_16_gram674 box12112_16_gram679
private theorem box12112_16_gram673_checked : box12112_16_gram673.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram672_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram673_run box12112_16_gram673_left_eq box12112_16_gram673_right_eq box12112_16_gram674_checked box12112_16_gram679_checked

private def box12112_16_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram672_right.bind (run row12112Orientation.signs 9 0x86328673b263b37276327283b26372818132))).map Grid.toRows)
private def box12112_16_gram684_run0 : Option (Grid 12) := box12112_16_gram684_run0Rows.map Grid.ofRows
private theorem box12112_16_gram684_run0_eq : (box12112_16_gram672_right.bind (run row12112Orientation.signs 9 0x86328673b263b37276327283b26372818132)) = box12112_16_gram684_run0 := by decide +kernel

private theorem box12112_16_gram684_run : box12112_16_gram672_right.bind (run row12112Orientation.signs 9 0x86328673b263b37276327283b26372818132) = box12112_16_gram684_run0 :=
  box12112_16_gram684_run0_eq

private def box12112_16_gram684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram684_run0 0 0 3 6 (27866141072741) false).map Grid.toRows)
private def box12112_16_gram684_left : Option (Grid 12) := box12112_16_gram684_leftRows.map Grid.ofRows
private theorem box12112_16_gram684_left_eq : splitChild? row12112Orientation.signs box12112_16_gram684_run0 0 0 3 6 (27866141072741) false = box12112_16_gram684_left := by decide +kernel

private def box12112_16_gram684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram684_run0 0 0 3 6 (27866141072741) true).map Grid.toRows)
private def box12112_16_gram684_right : Option (Grid 12) := box12112_16_gram684_rightRows.map Grid.ofRows
private theorem box12112_16_gram684_right_eq : splitChild? row12112Orientation.signs box12112_16_gram684_run0 0 0 3 6 (27866141072741) true = box12112_16_gram684_right := by decide +kernel

private def box12112_16_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram684_left.bind (run row12112Orientation.signs 17 0xb387b873b863b387b873b863b387b873b863b387b8736532b387b873b863b3726132))).map Grid.toRows)
private def box12112_16_gram685_run0 : Option (Grid 12) := box12112_16_gram685_run0Rows.map Grid.ofRows
private theorem box12112_16_gram685_run0_eq : (box12112_16_gram684_left.bind (run row12112Orientation.signs 17 0xb387b873b863b387b873b863b387b873b863b387b8736532b387b873b863b3726132)) = box12112_16_gram685_run0 := by decide +kernel

private theorem box12112_16_gram685_run : box12112_16_gram684_left.bind (run row12112Orientation.signs 17 0xb387b873b863b387b873b863b387b873b863b387b8736532b387b873b863b3726132) = box12112_16_gram685_run0 :=
  box12112_16_gram685_run0_eq

private def box12112_16_gram685_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram685_run0 0 0 2 8 (-79948863757265) false).map Grid.toRows)
private def box12112_16_gram685_left : Option (Grid 12) := box12112_16_gram685_leftRows.map Grid.ofRows
private theorem box12112_16_gram685_left_eq : splitChild? row12112Orientation.signs box12112_16_gram685_run0 0 0 2 8 (-79948863757265) false = box12112_16_gram685_left := by decide +kernel

private def box12112_16_gram685_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram685_run0 0 0 2 8 (-79948863757265) true).map Grid.toRows)
private def box12112_16_gram685_right : Option (Grid 12) := box12112_16_gram685_rightRows.map Grid.ofRows
private theorem box12112_16_gram685_right_eq : splitChild? row12112Orientation.signs box12112_16_gram685_run0 0 0 2 8 (-79948863757265) true = box12112_16_gram685_right := by decide +kernel

private def box12112_16_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram685_left.bind (run row12112Orientation.signs 30 0xb1a5a1949183b563a982b372b172815251bab1a5b563b263a182b372b17293629271a251a8b5a19472837183b873b563b26365825382918251828132))).map Grid.toRows)
private def box12112_16_gram686_run0 : Option (Grid 12) := box12112_16_gram686_run0Rows.map Grid.ofRows
private theorem box12112_16_gram686_run0_eq : (box12112_16_gram685_left.bind (run row12112Orientation.signs 30 0xb1a5a1949183b563a982b372b172815251bab1a5b563b263a182b372b17293629271a251a8b5a19472837183b873b563b26365825382918251828132)) = box12112_16_gram686_run0 := by decide +kernel

private theorem box12112_16_gram686_run : box12112_16_gram685_left.bind (run row12112Orientation.signs 30 0xb1a5a1949183b563a982b372b172815251bab1a5b563b263a182b372b17293629271a251a8b5a19472837183b873b563b26365825382918251828132) = box12112_16_gram686_run0 :=
  box12112_16_gram686_run0_eq

def box12112_16_gram686 : Tree 12 := .close 30 0xb1a5a1949183b563a982b372b172815251bab1a5b563b263a182b372b17293629271a251a8b5a19472837183b873b563b26365825382918251828132
private theorem box12112_16_gram686_checked : box12112_16_gram686.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram685_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram686_run (by decide +kernel)

private def box12112_16_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram685_right.bind (run row12112Orientation.signs 14 0x61949184645354829182846142515496958265825382518286328132))).map Grid.toRows)
private def box12112_16_gram687_run0 : Option (Grid 12) := box12112_16_gram687_run0Rows.map Grid.ofRows
private theorem box12112_16_gram687_run0_eq : (box12112_16_gram685_right.bind (run row12112Orientation.signs 14 0x61949184645354829182846142515496958265825382518286328132)) = box12112_16_gram687_run0 := by decide +kernel

private theorem box12112_16_gram687_run : box12112_16_gram685_right.bind (run row12112Orientation.signs 14 0x61949184645354829182846142515496958265825382518286328132) = box12112_16_gram687_run0 :=
  box12112_16_gram687_run0_eq

def box12112_16_gram687 : Tree 12 := .close 14 0x61949184645354829182846142515496958265825382518286328132
private theorem box12112_16_gram687_checked : box12112_16_gram687.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram685_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram687_run (by decide +kernel)

def box12112_16_gram685 : Tree 12 := .split 17 0xb387b873b863b387b873b863b387b873b863b387b8736532b387b873b863b3726132 2 8 (-79948863757265) box12112_16_gram686 box12112_16_gram687
private theorem box12112_16_gram685_checked : box12112_16_gram685.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram684_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram685_run box12112_16_gram685_left_eq box12112_16_gram685_right_eq box12112_16_gram686_checked box12112_16_gram687_checked

private def box12112_16_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram684_right.bind (run row12112Orientation.signs 16 0xb387b873b863b263b387b873b863b387b873b863b3879286b873b863b3728632))).map Grid.toRows)
private def box12112_16_gram688_run0 : Option (Grid 12) := box12112_16_gram688_run0Rows.map Grid.ofRows
private theorem box12112_16_gram688_run0_eq : (box12112_16_gram684_right.bind (run row12112Orientation.signs 16 0xb387b873b863b263b387b873b863b387b873b863b3879286b873b863b3728632)) = box12112_16_gram688_run0 := by decide +kernel

private theorem box12112_16_gram688_run : box12112_16_gram684_right.bind (run row12112Orientation.signs 16 0xb387b873b863b263b387b873b863b387b873b863b3879286b873b863b3728632) = box12112_16_gram688_run0 :=
  box12112_16_gram688_run0_eq

private def box12112_16_gram688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram688_run0 0 0 2 8 (-79948863757265) false).map Grid.toRows)
private def box12112_16_gram688_left : Option (Grid 12) := box12112_16_gram688_leftRows.map Grid.ofRows
private theorem box12112_16_gram688_left_eq : splitChild? row12112Orientation.signs box12112_16_gram688_run0 0 0 2 8 (-79948863757265) false = box12112_16_gram688_left := by decide +kernel

private def box12112_16_gram688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram688_run0 0 0 2 8 (-79948863757265) true).map Grid.toRows)
private def box12112_16_gram688_right : Option (Grid 12) := box12112_16_gram688_rightRows.map Grid.ofRows
private theorem box12112_16_gram688_right_eq : splitChild? row12112Orientation.signs box12112_16_gram688_run0 0 0 2 8 (-79948863757265) true = box12112_16_gram688_right := by decide +kernel

private def box12112_16_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram688_left.bind (run row12112Orientation.signs 19 0xb1a2a152a2b1b271a25151bab1a5a19472837183b563b26365825382918251826532b1328132))).map Grid.toRows)
private def box12112_16_gram689_run0 : Option (Grid 12) := box12112_16_gram689_run0Rows.map Grid.ofRows
private theorem box12112_16_gram689_run0_eq : (box12112_16_gram688_left.bind (run row12112Orientation.signs 19 0xb1a2a152a2b1b271a25151bab1a5a19472837183b563b26365825382918251826532b1328132)) = box12112_16_gram689_run0 := by decide +kernel

private theorem box12112_16_gram689_run : box12112_16_gram688_left.bind (run row12112Orientation.signs 19 0xb1a2a152a2b1b271a25151bab1a5a19472837183b563b26365825382918251826532b1328132) = box12112_16_gram689_run0 :=
  box12112_16_gram689_run0_eq

def box12112_16_gram689 : Tree 12 := .close 19 0xb1a2a152a2b1b271a25151bab1a5a19472837183b563b26365825382918251826532b1328132
private theorem box12112_16_gram689_checked : box12112_16_gram689.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram688_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram689_run (by decide +kernel)

private def box12112_16_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram688_right.bind (run row12112Orientation.signs 25 0x54324381428184615461425151ba54969586a186a8b5b1a5a6858465a1946183b563816365829182618251828632b1328132))).map Grid.toRows)
private def box12112_16_gram690_run0 : Option (Grid 12) := box12112_16_gram690_run0Rows.map Grid.ofRows
private theorem box12112_16_gram690_run0_eq : (box12112_16_gram688_right.bind (run row12112Orientation.signs 25 0x54324381428184615461425151ba54969586a186a8b5b1a5a6858465a1946183b563816365829182618251828632b1328132)) = box12112_16_gram690_run0 := by decide +kernel

private theorem box12112_16_gram690_run : box12112_16_gram688_right.bind (run row12112Orientation.signs 25 0x54324381428184615461425151ba54969586a186a8b5b1a5a6858465a1946183b563816365829182618251828632b1328132) = box12112_16_gram690_run0 :=
  box12112_16_gram690_run0_eq

def box12112_16_gram690 : Tree 12 := .close 25 0x54324381428184615461425151ba54969586a186a8b5b1a5a6858465a1946183b563816365829182618251828632b1328132
private theorem box12112_16_gram690_checked : box12112_16_gram690.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram688_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram690_run (by decide +kernel)

def box12112_16_gram688 : Tree 12 := .split 16 0xb387b873b863b263b387b873b863b387b873b863b3879286b873b863b3728632 2 8 (-79948863757265) box12112_16_gram689 box12112_16_gram690
private theorem box12112_16_gram688_checked : box12112_16_gram688.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram684_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram688_run box12112_16_gram688_left_eq box12112_16_gram688_right_eq box12112_16_gram689_checked box12112_16_gram690_checked

def box12112_16_gram684 : Tree 12 := .split 9 0x86328673b263b37276327283b26372818132 3 6 (27866141072741) box12112_16_gram685 box12112_16_gram688
private theorem box12112_16_gram684_checked : box12112_16_gram684.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram672_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram684_run box12112_16_gram684_left_eq box12112_16_gram684_right_eq box12112_16_gram685_checked box12112_16_gram688_checked

def box12112_16_gram672 : Tree 12 := .split 2 0xb1626130 2 8 (-91492429629099) box12112_16_gram673 box12112_16_gram684
private theorem box12112_16_gram672_checked : box12112_16_gram672.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram671_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram672_run box12112_16_gram672_left_eq box12112_16_gram672_right_eq box12112_16_gram673_checked box12112_16_gram684_checked

private def box12112_16_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram671_right.bind (run row12112Orientation.signs 6 0x91639362b162865261326130))).map Grid.toRows)
private def box12112_16_gram691_run0 : Option (Grid 12) := box12112_16_gram691_run0Rows.map Grid.ofRows
private theorem box12112_16_gram691_run0_eq : (box12112_16_gram671_right.bind (run row12112Orientation.signs 6 0x91639362b162865261326130)) = box12112_16_gram691_run0 := by decide +kernel

private theorem box12112_16_gram691_run : box12112_16_gram671_right.bind (run row12112Orientation.signs 6 0x91639362b162865261326130) = box12112_16_gram691_run0 :=
  box12112_16_gram691_run0_eq

private def box12112_16_gram691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram691_run0 0 0 2 8 (-91492429629099) false).map Grid.toRows)
private def box12112_16_gram691_left : Option (Grid 12) := box12112_16_gram691_leftRows.map Grid.ofRows
private theorem box12112_16_gram691_left_eq : splitChild? row12112Orientation.signs box12112_16_gram691_run0 0 0 2 8 (-91492429629099) false = box12112_16_gram691_left := by decide +kernel

private def box12112_16_gram691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram691_run0 0 0 2 8 (-91492429629099) true).map Grid.toRows)
private def box12112_16_gram691_right : Option (Grid 12) := box12112_16_gram691_rightRows.map Grid.ofRows
private theorem box12112_16_gram691_right_eq : splitChild? row12112Orientation.signs box12112_16_gram691_run0 0 0 2 8 (-91492429629099) true = box12112_16_gram691_right := by decide +kernel

private def box12112_16_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram691_left.bind (run row12112Orientation.signs 2 0x72839271))).map Grid.toRows)
private def box12112_16_gram692_run0 : Option (Grid 12) := box12112_16_gram692_run0Rows.map Grid.ofRows
private theorem box12112_16_gram692_run0_eq : (box12112_16_gram691_left.bind (run row12112Orientation.signs 2 0x72839271)) = box12112_16_gram692_run0 := by decide +kernel

private theorem box12112_16_gram692_run : box12112_16_gram691_left.bind (run row12112Orientation.signs 2 0x72839271) = box12112_16_gram692_run0 :=
  box12112_16_gram692_run0_eq

private def box12112_16_gram692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram692_run0 0 0 3 6 (51741067376034) false).map Grid.toRows)
private def box12112_16_gram692_left : Option (Grid 12) := box12112_16_gram692_leftRows.map Grid.ofRows
private theorem box12112_16_gram692_left_eq : splitChild? row12112Orientation.signs box12112_16_gram692_run0 0 0 3 6 (51741067376034) false = box12112_16_gram692_left := by decide +kernel

private def box12112_16_gram692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram692_run0 0 0 3 6 (51741067376034) true).map Grid.toRows)
private def box12112_16_gram692_right : Option (Grid 12) := box12112_16_gram692_rightRows.map Grid.ofRows
private theorem box12112_16_gram692_right_eq : splitChild? row12112Orientation.signs box12112_16_gram692_run0 0 0 3 6 (51741067376034) true = box12112_16_gram692_right := by decide +kernel

private def box12112_16_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram692_left.bind (run row12112Orientation.signs 6 0x706393629271768390626032))).map Grid.toRows)
private def box12112_16_gram693_run0 : Option (Grid 12) := box12112_16_gram693_run0Rows.map Grid.ofRows
private theorem box12112_16_gram693_run0_eq : (box12112_16_gram692_left.bind (run row12112Orientation.signs 6 0x706393629271768390626032)) = box12112_16_gram693_run0 := by decide +kernel

private theorem box12112_16_gram693_run : box12112_16_gram692_left.bind (run row12112Orientation.signs 6 0x706393629271768390626032) = box12112_16_gram693_run0 :=
  box12112_16_gram693_run0_eq

private def box12112_16_gram693_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram693_run0 0 0 2 8 (-103035995500933) false).map Grid.toRows)
private def box12112_16_gram693_left : Option (Grid 12) := box12112_16_gram693_leftRows.map Grid.ofRows
private theorem box12112_16_gram693_left_eq : splitChild? row12112Orientation.signs box12112_16_gram693_run0 0 0 2 8 (-103035995500933) false = box12112_16_gram693_left := by decide +kernel

private def box12112_16_gram693_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram693_run0 0 0 2 8 (-103035995500933) true).map Grid.toRows)
private def box12112_16_gram693_right : Option (Grid 12) := box12112_16_gram693_rightRows.map Grid.ofRows
private theorem box12112_16_gram693_right_eq : splitChild? row12112Orientation.signs box12112_16_gram693_run0 0 0 2 8 (-103035995500933) true = box12112_16_gram693_right := by decide +kernel

private def box12112_16_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram693_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132))).map Grid.toRows)
private def box12112_16_gram694_run0 : Option (Grid 12) := box12112_16_gram694_run0Rows.map Grid.ofRows
private theorem box12112_16_gram694_run0_eq : (box12112_16_gram693_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132)) = box12112_16_gram694_run0 := by decide +kernel

private theorem box12112_16_gram694_run : box12112_16_gram693_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132) = box12112_16_gram694_run0 :=
  box12112_16_gram694_run0_eq

def box12112_16_gram694 : Tree 12 := .close 7 0x6194643040314321439191838132
private theorem box12112_16_gram694_checked : box12112_16_gram694.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram693_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram694_run (by decide +kernel)

private def box12112_16_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram693_right.bind (run row12112Orientation.signs 2 0x90717280))).map Grid.toRows)
private def box12112_16_gram695_run0 : Option (Grid 12) := box12112_16_gram695_run0Rows.map Grid.ofRows
private theorem box12112_16_gram695_run0_eq : (box12112_16_gram693_right.bind (run row12112Orientation.signs 2 0x90717280)) = box12112_16_gram695_run0 := by decide +kernel

private theorem box12112_16_gram695_run : box12112_16_gram693_right.bind (run row12112Orientation.signs 2 0x90717280) = box12112_16_gram695_run0 :=
  box12112_16_gram695_run0_eq

private def box12112_16_gram695_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram695_run0 0 0 2 3 (93912405895435) false).map Grid.toRows)
private def box12112_16_gram695_left : Option (Grid 12) := box12112_16_gram695_leftRows.map Grid.ofRows
private theorem box12112_16_gram695_left_eq : splitChild? row12112Orientation.signs box12112_16_gram695_run0 0 0 2 3 (93912405895435) false = box12112_16_gram695_left := by decide +kernel

private def box12112_16_gram695_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram695_run0 0 0 2 3 (93912405895435) true).map Grid.toRows)
private def box12112_16_gram695_right : Option (Grid 12) := box12112_16_gram695_rightRows.map Grid.ofRows
private theorem box12112_16_gram695_right_eq : splitChild? row12112Orientation.signs box12112_16_gram695_run0 0 0 2 3 (93912405895435) true = box12112_16_gram695_right := by decide +kernel

private def box12112_16_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram695_left.bind (run row12112Orientation.signs 18 0xb1a5a194b563a982b372b17265327132a251a19472839183b26353825182936281322130))).map Grid.toRows)
private def box12112_16_gram696_run0 : Option (Grid 12) := box12112_16_gram696_run0Rows.map Grid.ofRows
private theorem box12112_16_gram696_run0_eq : (box12112_16_gram695_left.bind (run row12112Orientation.signs 18 0xb1a5a194b563a982b372b17265327132a251a19472839183b26353825182936281322130)) = box12112_16_gram696_run0 := by decide +kernel

private theorem box12112_16_gram696_run : box12112_16_gram695_left.bind (run row12112Orientation.signs 18 0xb1a5a194b563a982b372b17265327132a251a19472839183b26353825182936281322130) = box12112_16_gram696_run0 :=
  box12112_16_gram696_run0_eq

def box12112_16_gram696 : Tree 12 := .close 18 0xb1a5a194b563a982b372b17265327132a251a19472839183b26353825182936281322130
private theorem box12112_16_gram696_checked : box12112_16_gram696.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram695_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram696_run (by decide +kernel)

private def box12112_16_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram695_right.bind (run row12112Orientation.signs 31 0x9641643043106194918340639362643281326132603242514031432121304210321081638632613251324391425186902130321091838132513260322130))).map Grid.toRows)
private def box12112_16_gram697_run0 : Option (Grid 12) := box12112_16_gram697_run0Rows.map Grid.ofRows
private theorem box12112_16_gram697_run0_eq : (box12112_16_gram695_right.bind (run row12112Orientation.signs 31 0x9641643043106194918340639362643281326132603242514031432121304210321081638632613251324391425186902130321091838132513260322130)) = box12112_16_gram697_run0 := by decide +kernel

private theorem box12112_16_gram697_run : box12112_16_gram695_right.bind (run row12112Orientation.signs 31 0x9641643043106194918340639362643281326132603242514031432121304210321081638632613251324391425186902130321091838132513260322130) = box12112_16_gram697_run0 :=
  box12112_16_gram697_run0_eq

def box12112_16_gram697 : Tree 12 := .close 31 0x9641643043106194918340639362643281326132603242514031432121304210321081638632613251324391425186902130321091838132513260322130
private theorem box12112_16_gram697_checked : box12112_16_gram697.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram695_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram697_run (by decide +kernel)

def box12112_16_gram695 : Tree 12 := .split 2 0x90717280 2 3 (93912405895435) box12112_16_gram696 box12112_16_gram697
private theorem box12112_16_gram695_checked : box12112_16_gram695.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram693_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram695_run box12112_16_gram695_left_eq box12112_16_gram695_right_eq box12112_16_gram696_checked box12112_16_gram697_checked

def box12112_16_gram693 : Tree 12 := .split 6 0x706393629271768390626032 2 8 (-103035995500933) box12112_16_gram694 box12112_16_gram695
private theorem box12112_16_gram693_checked : box12112_16_gram693.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram692_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram693_run box12112_16_gram693_left_eq box12112_16_gram693_right_eq box12112_16_gram694_checked box12112_16_gram695_checked

private def box12112_16_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram692_right.bind (run row12112Orientation.signs 11 0x40318690439190719362927170639162906261326032))).map Grid.toRows)
private def box12112_16_gram698_run0 : Option (Grid 12) := box12112_16_gram698_run0Rows.map Grid.ofRows
private theorem box12112_16_gram698_run0_eq : (box12112_16_gram692_right.bind (run row12112Orientation.signs 11 0x40318690439190719362927170639162906261326032)) = box12112_16_gram698_run0 := by decide +kernel

private theorem box12112_16_gram698_run : box12112_16_gram692_right.bind (run row12112Orientation.signs 11 0x40318690439190719362927170639162906261326032) = box12112_16_gram698_run0 :=
  box12112_16_gram698_run0_eq

private def box12112_16_gram698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram698_run0 0 0 2 8 (-103035995500933) false).map Grid.toRows)
private def box12112_16_gram698_left : Option (Grid 12) := box12112_16_gram698_leftRows.map Grid.ofRows
private theorem box12112_16_gram698_left_eq : splitChild? row12112Orientation.signs box12112_16_gram698_run0 0 0 2 8 (-103035995500933) false = box12112_16_gram698_left := by decide +kernel

private def box12112_16_gram698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram698_run0 0 0 2 8 (-103035995500933) true).map Grid.toRows)
private def box12112_16_gram698_right : Option (Grid 12) := box12112_16_gram698_rightRows.map Grid.ofRows
private theorem box12112_16_gram698_right_eq : splitChild? row12112Orientation.signs box12112_16_gram698_run0 0 0 2 8 (-103035995500933) true = box12112_16_gram698_right := by decide +kernel

private def box12112_16_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram698_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132))).map Grid.toRows)
private def box12112_16_gram699_run0 : Option (Grid 12) := box12112_16_gram699_run0Rows.map Grid.ofRows
private theorem box12112_16_gram699_run0_eq : (box12112_16_gram698_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132)) = box12112_16_gram699_run0 := by decide +kernel

private theorem box12112_16_gram699_run : box12112_16_gram698_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132) = box12112_16_gram699_run0 :=
  box12112_16_gram699_run0_eq

def box12112_16_gram699 : Tree 12 := .close 7 0x6194643040314321439191838132
private theorem box12112_16_gram699_checked : box12112_16_gram699.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram698_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram699_run (by decide +kernel)

private theorem box12112_16_gram700_run : box12112_16_gram698_right.bind (run row12112Orientation.signs 0 0x0) = box12112_16_gram698_right :=
  run_from_zero row12112Orientation.signs 0 box12112_16_gram698_right

private def box12112_16_gram700_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram698_right 0 0 2 3 (93912405895435) false).map Grid.toRows)
private def box12112_16_gram700_left : Option (Grid 12) := box12112_16_gram700_leftRows.map Grid.ofRows
private theorem box12112_16_gram700_left_eq : splitChild? row12112Orientation.signs box12112_16_gram698_right 0 0 2 3 (93912405895435) false = box12112_16_gram700_left := by decide +kernel

private def box12112_16_gram700_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram698_right 0 0 2 3 (93912405895435) true).map Grid.toRows)
private def box12112_16_gram700_right : Option (Grid 12) := box12112_16_gram700_rightRows.map Grid.ofRows
private theorem box12112_16_gram700_right_eq : splitChild? row12112Orientation.signs box12112_16_gram698_right 0 0 2 3 (93912405895435) true = box12112_16_gram700_right := by decide +kernel

private def box12112_16_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram700_left.bind (run row12112Orientation.signs 12 0x619464818431432164804210845342535382813261328032))).map Grid.toRows)
private def box12112_16_gram701_run0 : Option (Grid 12) := box12112_16_gram701_run0Rows.map Grid.ofRows
private theorem box12112_16_gram701_run0_eq : (box12112_16_gram700_left.bind (run row12112Orientation.signs 12 0x619464818431432164804210845342535382813261328032)) = box12112_16_gram701_run0 := by decide +kernel

private theorem box12112_16_gram701_run : box12112_16_gram700_left.bind (run row12112Orientation.signs 12 0x619464818431432164804210845342535382813261328032) = box12112_16_gram701_run0 :=
  box12112_16_gram701_run0_eq

def box12112_16_gram701 : Tree 12 := .close 12 0x619464818431432164804210845342535382813261328032
private theorem box12112_16_gram701_checked : box12112_16_gram701.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram700_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram701_run (by decide +kernel)

private def box12112_16_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram700_right.bind (run row12112Orientation.signs 18 0x946164304310619440639162643261326032425140314321213042103210425351322130))).map Grid.toRows)
private def box12112_16_gram702_run0 : Option (Grid 12) := box12112_16_gram702_run0Rows.map Grid.ofRows
private theorem box12112_16_gram702_run0_eq : (box12112_16_gram700_right.bind (run row12112Orientation.signs 18 0x946164304310619440639162643261326032425140314321213042103210425351322130)) = box12112_16_gram702_run0 := by decide +kernel

private theorem box12112_16_gram702_run : box12112_16_gram700_right.bind (run row12112Orientation.signs 18 0x946164304310619440639162643261326032425140314321213042103210425351322130) = box12112_16_gram702_run0 :=
  box12112_16_gram702_run0_eq

def box12112_16_gram702 : Tree 12 := .close 18 0x946164304310619440639162643261326032425140314321213042103210425351322130
private theorem box12112_16_gram702_checked : box12112_16_gram702.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram700_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram702_run (by decide +kernel)

def box12112_16_gram700 : Tree 12 := .split 0 0x0 2 3 (93912405895435) box12112_16_gram701 box12112_16_gram702
private theorem box12112_16_gram700_checked : box12112_16_gram700.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram698_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram700_run box12112_16_gram700_left_eq box12112_16_gram700_right_eq box12112_16_gram701_checked box12112_16_gram702_checked

def box12112_16_gram698 : Tree 12 := .split 11 0x40318690439190719362927170639162906261326032 2 8 (-103035995500933) box12112_16_gram699 box12112_16_gram700
private theorem box12112_16_gram698_checked : box12112_16_gram698.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram692_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram698_run box12112_16_gram698_left_eq box12112_16_gram698_right_eq box12112_16_gram699_checked box12112_16_gram700_checked

def box12112_16_gram692 : Tree 12 := .split 2 0x72839271 3 6 (51741067376034) box12112_16_gram693 box12112_16_gram698
private theorem box12112_16_gram692_checked : box12112_16_gram692.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram691_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram692_run box12112_16_gram692_left_eq box12112_16_gram692_right_eq box12112_16_gram693_checked box12112_16_gram698_checked

private def box12112_16_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram691_right.bind (run row12112Orientation.signs 23 0xb387b873b863b387b873b863b387b873b863b372b263b37292867283b263b3728632728186214285b26386528132))).map Grid.toRows)
private def box12112_16_gram703_run0 : Option (Grid 12) := box12112_16_gram703_run0Rows.map Grid.ofRows
private theorem box12112_16_gram703_run0_eq : (box12112_16_gram691_right.bind (run row12112Orientation.signs 23 0xb387b873b863b387b873b863b387b873b863b372b263b37292867283b263b3728632728186214285b26386528132)) = box12112_16_gram703_run0 := by decide +kernel

private theorem box12112_16_gram703_run : box12112_16_gram691_right.bind (run row12112Orientation.signs 23 0xb387b873b863b387b873b863b387b873b863b372b263b37292867283b263b3728632728186214285b26386528132) = box12112_16_gram703_run0 :=
  box12112_16_gram703_run0_eq

private def box12112_16_gram703_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram703_run0 0 0 3 6 (51741067376034) false).map Grid.toRows)
private def box12112_16_gram703_left : Option (Grid 12) := box12112_16_gram703_leftRows.map Grid.ofRows
private theorem box12112_16_gram703_left_eq : splitChild? row12112Orientation.signs box12112_16_gram703_run0 0 0 3 6 (51741067376034) false = box12112_16_gram703_left := by decide +kernel

private def box12112_16_gram703_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram703_run0 0 0 3 6 (51741067376034) true).map Grid.toRows)
private def box12112_16_gram703_right : Option (Grid 12) := box12112_16_gram703_rightRows.map Grid.ofRows
private theorem box12112_16_gram703_right_eq : splitChild? row12112Orientation.signs box12112_16_gram703_run0 0 0 3 6 (51741067376034) true = box12112_16_gram703_right := by decide +kernel

private def box12112_16_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram703_left.bind (run row12112Orientation.signs 32 0x4231432142304310421042a543b24081546140314021421051baa2b8b387a8b542a5b873b563b26343b2a1526532b13251325461403151baa2b8b3875386a8b5b873b863b563b26343b2a1526532b13251324391a2b8b3875386a8b5b873b863b563b263936265329271b3875386b873b86372636532b3875386a19476837183b873b8638163916265326132))).map Grid.toRows)
private def box12112_16_gram704_run0 : Option (Grid 12) := box12112_16_gram704_run0Rows.map Grid.ofRows
private theorem box12112_16_gram704_run0_eq : (box12112_16_gram703_left.bind (run row12112Orientation.signs 32 0x4231432142304310421042a543b24081546140314021421051baa2b8b387a8b542a5b873b563b26343b2a1526532b13251325461403151baa2b8b3875386a8b5b873b863b563b26343b2a1526532b13251324391a2b8b3875386a8b5b873b863b563b263936265329271b3875386b873b86372636532b3875386a19476837183b873b8638163916265326132)) = box12112_16_gram704_run0 := by decide +kernel

private def box12112_16_gram704_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram704_run0.bind (run row12112Orientation.signs 32 0x4231432142304310421042a543b24081546140314021421051baa2b8b387a8b542a5b873b563b26343b2a1526532b13251325461403151baa2b8b3875386a8b5b873b863b563b26343b2a152))).map Grid.toRows)
private def box12112_16_gram704_run32 : Option (Grid 12) := box12112_16_gram704_run32Rows.map Grid.ofRows
private theorem box12112_16_gram704_run32_eq : (box12112_16_gram704_run0.bind (run row12112Orientation.signs 32 0x4231432142304310421042a543b24081546140314021421051baa2b8b387a8b542a5b873b563b26343b2a1526532b13251325461403151baa2b8b3875386a8b5b873b863b563b26343b2a152)) = box12112_16_gram704_run32 := by decide +kernel

private def box12112_16_gram704_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram704_run32.bind (run row12112Orientation.signs 6 0x4231432142304310421042a5))).map Grid.toRows)
private def box12112_16_gram704_run64 : Option (Grid 12) := box12112_16_gram704_run64Rows.map Grid.ofRows
private theorem box12112_16_gram704_run64_eq : (box12112_16_gram704_run32.bind (run row12112Orientation.signs 6 0x4231432142304310421042a5)) = box12112_16_gram704_run64 := by decide +kernel

private theorem box12112_16_gram704_run : box12112_16_gram703_left.bind (run row12112Orientation.signs 70 0x4231432142304310421042a543b24081546140314021421051baa2b8b387a8b542a5b873b563b26343b2a1526532b13251325461403151baa2b8b3875386a8b5b873b863b563b26343b2a1526532b13251324391a2b8b3875386a8b5b873b863b563b263936265329271b3875386b873b86372636532b3875386a19476837183b873b8638163916265326132) = box12112_16_gram704_run64 :=
  run_from_eq row12112Orientation.signs 32 38 0x4231432142304310421042a543b24081546140314021421051baa2b8b387a8b542a5b873b563b26343b2a1526532b13251325461403151baa2b8b3875386a8b5b873b863b563b26343b2a1526532b13251324391a2b8b3875386a8b5b873b863b563b263936265329271b3875386b873b86372636532b3875386a19476837183b873b8638163916265326132 box12112_16_gram704_run0_eq (run_from_eq row12112Orientation.signs 32 6 0x4231432142304310421042a543b24081546140314021421051baa2b8b387a8b542a5b873b563b26343b2a1526532b13251325461403151baa2b8b3875386a8b5b873b863b563b26343b2a152 box12112_16_gram704_run32_eq (box12112_16_gram704_run64_eq))

def box12112_16_gram704 : Tree 12 := .close 70 0x4231432142304310421042a543b24081546140314021421051baa2b8b387a8b542a5b873b563b26343b2a1526532b13251325461403151baa2b8b3875386a8b5b873b863b563b26343b2a1526532b13251324391a2b8b3875386a8b5b873b863b563b263936265329271b3875386b873b86372636532b3875386a19476837183b873b8638163916265326132
private theorem box12112_16_gram704_checked : box12112_16_gram704.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram703_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram704_run (by decide +kernel)

private def box12112_16_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram703_right.bind (run row12112Orientation.signs 22 0x21b7b1a5a1947183b563b26372636582b1729162653281325132b387538692867683b8638263863265326132))).map Grid.toRows)
private def box12112_16_gram705_run0 : Option (Grid 12) := box12112_16_gram705_run0Rows.map Grid.ofRows
private theorem box12112_16_gram705_run0_eq : (box12112_16_gram703_right.bind (run row12112Orientation.signs 22 0x21b7b1a5a1947183b563b26372636582b1729162653281325132b387538692867683b8638263863265326132)) = box12112_16_gram705_run0 := by decide +kernel

private theorem box12112_16_gram705_run : box12112_16_gram703_right.bind (run row12112Orientation.signs 22 0x21b7b1a5a1947183b563b26372636582b1729162653281325132b387538692867683b8638263863265326132) = box12112_16_gram705_run0 :=
  box12112_16_gram705_run0_eq

def box12112_16_gram705 : Tree 12 := .close 22 0x21b7b1a5a1947183b563b26372636582b1729162653281325132b387538692867683b8638263863265326132
private theorem box12112_16_gram705_checked : box12112_16_gram705.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram703_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram705_run (by decide +kernel)

def box12112_16_gram703 : Tree 12 := .split 23 0xb387b873b863b387b873b863b387b873b863b372b263b37292867283b263b3728632728186214285b26386528132 3 6 (51741067376034) box12112_16_gram704 box12112_16_gram705
private theorem box12112_16_gram703_checked : box12112_16_gram703.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram691_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram703_run box12112_16_gram703_left_eq box12112_16_gram703_right_eq box12112_16_gram704_checked box12112_16_gram705_checked

def box12112_16_gram691 : Tree 12 := .split 6 0x91639362b162865261326130 2 8 (-91492429629099) box12112_16_gram692 box12112_16_gram703
private theorem box12112_16_gram691_checked : box12112_16_gram691.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram671_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram691_run box12112_16_gram691_left_eq box12112_16_gram691_right_eq box12112_16_gram692_checked box12112_16_gram703_checked

def box12112_16_gram671 : Tree 12 := .split 2 0x92717283 3 6 (39803604224388) box12112_16_gram672 box12112_16_gram691
private theorem box12112_16_gram671_checked : box12112_16_gram671.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram670_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram671_run box12112_16_gram671_left_eq box12112_16_gram671_right_eq box12112_16_gram672_checked box12112_16_gram691_checked

private def box12112_16_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram670_right.bind (run row12112Orientation.signs 15 0x619491846483916363826182438186218421428561838163618286528132))).map Grid.toRows)
private def box12112_16_gram706_run0 : Option (Grid 12) := box12112_16_gram706_run0Rows.map Grid.ofRows
private theorem box12112_16_gram706_run0_eq : (box12112_16_gram670_right.bind (run row12112Orientation.signs 15 0x619491846483916363826182438186218421428561838163618286528132)) = box12112_16_gram706_run0 := by decide +kernel

private theorem box12112_16_gram706_run : box12112_16_gram670_right.bind (run row12112Orientation.signs 15 0x619491846483916363826182438186218421428561838163618286528132) = box12112_16_gram706_run0 :=
  box12112_16_gram706_run0_eq

def box12112_16_gram706 : Tree 12 := .close 15 0x619491846483916363826182438186218421428561838163618286528132
private theorem box12112_16_gram706_checked : box12112_16_gram706.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram670_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram706_run (by decide +kernel)

def box12112_16_gram670 : Tree 12 := .split 5 0x51325120506265326032 2 8 (-68405297885430) box12112_16_gram671 box12112_16_gram706
private theorem box12112_16_gram670_checked : box12112_16_gram670.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram669_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram670_run box12112_16_gram670_left_eq box12112_16_gram670_right_eq box12112_16_gram671_checked box12112_16_gram706_checked

private def box12112_16_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram669_right.bind (run row12112Orientation.signs 2 0x86736132))).map Grid.toRows)
private def box12112_16_gram707_run0 : Option (Grid 12) := box12112_16_gram707_run0Rows.map Grid.ofRows
private theorem box12112_16_gram707_run0_eq : (box12112_16_gram669_right.bind (run row12112Orientation.signs 2 0x86736132)) = box12112_16_gram707_run0 := by decide +kernel

private theorem box12112_16_gram707_run : box12112_16_gram669_right.bind (run row12112Orientation.signs 2 0x86736132) = box12112_16_gram707_run0 :=
  box12112_16_gram707_run0_eq

private def box12112_16_gram707_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram707_run0 0 0 2 8 (-68405297885430) false).map Grid.toRows)
private def box12112_16_gram707_left : Option (Grid 12) := box12112_16_gram707_leftRows.map Grid.ofRows
private theorem box12112_16_gram707_left_eq : splitChild? row12112Orientation.signs box12112_16_gram707_run0 0 0 2 8 (-68405297885430) false = box12112_16_gram707_left := by decide +kernel

private def box12112_16_gram707_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram707_run0 0 0 2 8 (-68405297885430) true).map Grid.toRows)
private def box12112_16_gram707_right : Option (Grid 12) := box12112_16_gram707_rightRows.map Grid.ofRows
private theorem box12112_16_gram707_right_eq : splitChild? row12112Orientation.signs box12112_16_gram707_run0 0 0 2 8 (-68405297885430) true = box12112_16_gram707_right := by decide +kernel

private def box12112_16_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram707_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_16_gram708_run0 : Option (Grid 12) := box12112_16_gram708_run0Rows.map Grid.ofRows
private theorem box12112_16_gram708_run0_eq : (box12112_16_gram707_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_16_gram708_run0 := by decide +kernel

private theorem box12112_16_gram708_run : box12112_16_gram707_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_16_gram708_run0 :=
  box12112_16_gram708_run0_eq

private def box12112_16_gram708_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram708_run0 0 0 3 6 (87553456830974) false).map Grid.toRows)
private def box12112_16_gram708_left : Option (Grid 12) := box12112_16_gram708_leftRows.map Grid.ofRows
private theorem box12112_16_gram708_left_eq : splitChild? row12112Orientation.signs box12112_16_gram708_run0 0 0 3 6 (87553456830974) false = box12112_16_gram708_left := by decide +kernel

private def box12112_16_gram708_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram708_run0 0 0 3 6 (87553456830974) true).map Grid.toRows)
private def box12112_16_gram708_right : Option (Grid 12) := box12112_16_gram708_rightRows.map Grid.ofRows
private theorem box12112_16_gram708_right_eq : splitChild? row12112Orientation.signs box12112_16_gram708_run0 0 0 3 6 (87553456830974) true = box12112_16_gram708_right := by decide +kernel

private def box12112_16_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram708_left.bind (run row12112Orientation.signs 29 0x94616430619491646432432140214230429640314321643042304031432142104391403193629162439192717263916276839163936261326032))).map Grid.toRows)
private def box12112_16_gram709_run0 : Option (Grid 12) := box12112_16_gram709_run0Rows.map Grid.ofRows
private theorem box12112_16_gram709_run0_eq : (box12112_16_gram708_left.bind (run row12112Orientation.signs 29 0x94616430619491646432432140214230429640314321643042304031432142104391403193629162439192717263916276839163936261326032)) = box12112_16_gram709_run0 := by decide +kernel

private theorem box12112_16_gram709_run : box12112_16_gram708_left.bind (run row12112Orientation.signs 29 0x94616430619491646432432140214230429640314321643042304031432142104391403193629162439192717263916276839163936261326032) = box12112_16_gram709_run0 :=
  box12112_16_gram709_run0_eq

def box12112_16_gram709 : Tree 12 := .close 29 0x94616430619491646432432140214230429640314321643042304031432142104391403193629162439192717263916276839163936261326032
private theorem box12112_16_gram709_checked : box12112_16_gram709.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram708_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram709_run (by decide +kernel)

private def box12112_16_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram708_right.bind (run row12112Orientation.signs 32 0xb142b1324261b241b421b3876194b8734263b172b342b261432164304230b3874296b1a46194b8734063b172b342a142b4326432403143214230b3874296b863b26340314321643042304031432142104391403172639362916243919271b120a1947683b0639362916261326032))).map Grid.toRows)
private def box12112_16_gram710_run0 : Option (Grid 12) := box12112_16_gram710_run0Rows.map Grid.ofRows
private theorem box12112_16_gram710_run0_eq : (box12112_16_gram708_right.bind (run row12112Orientation.signs 32 0xb142b1324261b241b421b3876194b8734263b172b342b261432164304230b3874296b1a46194b8734063b172b342a142b4326432403143214230b3874296b863b26340314321643042304031432142104391403172639362916243919271b120a1947683b0639362916261326032)) = box12112_16_gram710_run0 := by decide +kernel

private def box12112_16_gram710_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram710_run0.bind (run row12112Orientation.signs 23 0xb142b1324261b241b421b3876194b8734263b172b342b261432164304230b3874296b1a46194b8734063b172b342))).map Grid.toRows)
private def box12112_16_gram710_run32 : Option (Grid 12) := box12112_16_gram710_run32Rows.map Grid.ofRows
private theorem box12112_16_gram710_run32_eq : (box12112_16_gram710_run0.bind (run row12112Orientation.signs 23 0xb142b1324261b241b421b3876194b8734263b172b342b261432164304230b3874296b1a46194b8734063b172b342)) = box12112_16_gram710_run32 := by decide +kernel

private theorem box12112_16_gram710_run : box12112_16_gram708_right.bind (run row12112Orientation.signs 55 0xb142b1324261b241b421b3876194b8734263b172b342b261432164304230b3874296b1a46194b8734063b172b342a142b4326432403143214230b3874296b863b26340314321643042304031432142104391403172639362916243919271b120a1947683b0639362916261326032) = box12112_16_gram710_run32 :=
  run_from_eq row12112Orientation.signs 32 23 0xb142b1324261b241b421b3876194b8734263b172b342b261432164304230b3874296b1a46194b8734063b172b342a142b4326432403143214230b3874296b863b26340314321643042304031432142104391403172639362916243919271b120a1947683b0639362916261326032 box12112_16_gram710_run0_eq (box12112_16_gram710_run32_eq)

def box12112_16_gram710 : Tree 12 := .close 55 0xb142b1324261b241b421b3876194b8734263b172b342b261432164304230b3874296b1a46194b8734063b172b342a142b4326432403143214230b3874296b863b26340314321643042304031432142104391403172639362916243919271b120a1947683b0639362916261326032
private theorem box12112_16_gram710_checked : box12112_16_gram710.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram708_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram710_run (by decide +kernel)

def box12112_16_gram708 : Tree 12 := .split 2 0x92717283 3 6 (87553456830974) box12112_16_gram709 box12112_16_gram710
private theorem box12112_16_gram708_checked : box12112_16_gram708.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram707_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram708_run box12112_16_gram708_left_eq box12112_16_gram708_right_eq box12112_16_gram709_checked box12112_16_gram710_checked

private def box12112_16_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram707_right.bind (run row12112Orientation.signs 3 0x816286328132))).map Grid.toRows)
private def box12112_16_gram711_run0 : Option (Grid 12) := box12112_16_gram711_run0Rows.map Grid.ofRows
private theorem box12112_16_gram711_run0_eq : (box12112_16_gram707_right.bind (run row12112Orientation.signs 3 0x816286328132)) = box12112_16_gram711_run0 := by decide +kernel

private theorem box12112_16_gram711_run : box12112_16_gram707_right.bind (run row12112Orientation.signs 3 0x816286328132) = box12112_16_gram711_run0 :=
  box12112_16_gram711_run0_eq

def box12112_16_gram711 : Tree 12 := .close 3 0x816286328132
private theorem box12112_16_gram711_checked : box12112_16_gram711.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram707_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram711_run (by decide +kernel)

def box12112_16_gram707 : Tree 12 := .split 2 0x86736132 2 8 (-68405297885430) box12112_16_gram708 box12112_16_gram711
private theorem box12112_16_gram707_checked : box12112_16_gram707.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram669_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram707_run box12112_16_gram707_left_eq box12112_16_gram707_right_eq box12112_16_gram708_checked box12112_16_gram711_checked

def box12112_16_gram669 : Tree 12 := .split 17 0x21304210321021303210213032102130321021303210213061203210425372302130 3 6 (63678530527681) box12112_16_gram670 box12112_16_gram707
theorem box12112_16_gram669_checked : box12112_16_gram669.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram601_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram669_run box12112_16_gram669_left_eq box12112_16_gram669_right_eq box12112_16_gram670_checked box12112_16_gram707_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
