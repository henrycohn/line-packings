module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box04.Bounds

/-! # Gram checks for row 29675 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29675_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram4_left.bind (run row29675Orientation.signs 1 0x6082))).map Grid.toRows)
private def box29675_4_gram5_run0 : Option (Grid 12) := box29675_4_gram5_run0Rows.map Grid.ofRows
private theorem box29675_4_gram5_run0_eq : (box29675_4_gram4_left.bind (run row29675Orientation.signs 1 0x6082)) = box29675_4_gram5_run0 := by decide +kernel

private theorem box29675_4_gram5_run : box29675_4_gram4_left.bind (run row29675Orientation.signs 1 0x6082) = box29675_4_gram5_run0 :=
  box29675_4_gram5_run0_eq

private def box29675_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram5_run0 0 0 1 8 (-64837470614227) false).map Grid.toRows)
private def box29675_4_gram5_left : Option (Grid 12) := box29675_4_gram5_leftRows.map Grid.ofRows
private theorem box29675_4_gram5_left_eq : splitChild? row29675Orientation.signs box29675_4_gram5_run0 0 0 1 8 (-64837470614227) false = box29675_4_gram5_left := by decide +kernel

private def box29675_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram5_run0 0 0 1 8 (-64837470614227) true).map Grid.toRows)
private def box29675_4_gram5_right : Option (Grid 12) := box29675_4_gram5_rightRows.map Grid.ofRows
private theorem box29675_4_gram5_right_eq : splitChild? row29675Orientation.signs box29675_4_gram5_run0 0 0 1 8 (-64837470614227) true = box29675_4_gram5_right := by decide +kernel

private def box29675_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram5_left.bind (run row29675Orientation.signs 1 0xb891))).map Grid.toRows)
private def box29675_4_gram6_run0 : Option (Grid 12) := box29675_4_gram6_run0Rows.map Grid.ofRows
private theorem box29675_4_gram6_run0_eq : (box29675_4_gram5_left.bind (run row29675Orientation.signs 1 0xb891)) = box29675_4_gram6_run0 := by decide +kernel

private theorem box29675_4_gram6_run : box29675_4_gram5_left.bind (run row29675Orientation.signs 1 0xb891) = box29675_4_gram6_run0 :=
  box29675_4_gram6_run0_eq

private def box29675_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram6_run0 0 0 0 8 (68282247473649) false).map Grid.toRows)
private def box29675_4_gram6_left : Option (Grid 12) := box29675_4_gram6_leftRows.map Grid.ofRows
private theorem box29675_4_gram6_left_eq : splitChild? row29675Orientation.signs box29675_4_gram6_run0 0 0 0 8 (68282247473649) false = box29675_4_gram6_left := by decide +kernel

private def box29675_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram6_run0 0 0 0 8 (68282247473649) true).map Grid.toRows)
private def box29675_4_gram6_right : Option (Grid 12) := box29675_4_gram6_rightRows.map Grid.ofRows
private theorem box29675_4_gram6_right_eq : splitChild? row29675Orientation.signs box29675_4_gram6_run0 0 0 0 8 (68282247473649) true = box29675_4_gram6_right := by decide +kernel

private def box29675_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram6_left.bind (run row29675Orientation.signs 2 0x80728740))).map Grid.toRows)
private def box29675_4_gram7_run0 : Option (Grid 12) := box29675_4_gram7_run0Rows.map Grid.ofRows
private theorem box29675_4_gram7_run0_eq : (box29675_4_gram6_left.bind (run row29675Orientation.signs 2 0x80728740)) = box29675_4_gram7_run0 := by decide +kernel

private theorem box29675_4_gram7_run : box29675_4_gram6_left.bind (run row29675Orientation.signs 2 0x80728740) = box29675_4_gram7_run0 :=
  box29675_4_gram7_run0_eq

def box29675_4_gram7 : Tree 12 := .close 2 0x80728740
private theorem box29675_4_gram7_checked : box29675_4_gram7.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box29675_4_gram7_run (by decide +kernel)

private def box29675_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram6_right.bind (run row29675Orientation.signs 6 0xa840a870a874768087408720))).map Grid.toRows)
private def box29675_4_gram8_run0 : Option (Grid 12) := box29675_4_gram8_run0Rows.map Grid.ofRows
private theorem box29675_4_gram8_run0_eq : (box29675_4_gram6_right.bind (run row29675Orientation.signs 6 0xa840a870a874768087408720)) = box29675_4_gram8_run0 := by decide +kernel

private theorem box29675_4_gram8_run : box29675_4_gram6_right.bind (run row29675Orientation.signs 6 0xa840a870a874768087408720) = box29675_4_gram8_run0 :=
  box29675_4_gram8_run0_eq

private def box29675_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram8_run0 0 0 1 8 (-88303735957386) false).map Grid.toRows)
private def box29675_4_gram8_left : Option (Grid 12) := box29675_4_gram8_leftRows.map Grid.ofRows
private theorem box29675_4_gram8_left_eq : splitChild? row29675Orientation.signs box29675_4_gram8_run0 0 0 1 8 (-88303735957386) false = box29675_4_gram8_left := by decide +kernel

private def box29675_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram8_run0 0 0 1 8 (-88303735957386) true).map Grid.toRows)
private def box29675_4_gram8_right : Option (Grid 12) := box29675_4_gram8_rightRows.map Grid.ofRows
private theorem box29675_4_gram8_right_eq : splitChild? row29675Orientation.signs box29675_4_gram8_run0 0 0 1 8 (-88303735957386) true = box29675_4_gram8_right := by decide +kernel

private def box29675_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram8_left.bind (run row29675Orientation.signs 9 0xba40b0949541b485b1859782b89154819281))).map Grid.toRows)
private def box29675_4_gram9_run0 : Option (Grid 12) := box29675_4_gram9_run0Rows.map Grid.ofRows
private theorem box29675_4_gram9_run0_eq : (box29675_4_gram8_left.bind (run row29675Orientation.signs 9 0xba40b0949541b485b1859782b89154819281)) = box29675_4_gram9_run0 := by decide +kernel

private theorem box29675_4_gram9_run : box29675_4_gram8_left.bind (run row29675Orientation.signs 9 0xba40b0949541b485b1859782b89154819281) = box29675_4_gram9_run0 :=
  box29675_4_gram9_run0_eq

private def box29675_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram9_run0 0 0 0 8 (91174383340237) false).map Grid.toRows)
private def box29675_4_gram9_left : Option (Grid 12) := box29675_4_gram9_leftRows.map Grid.ofRows
private theorem box29675_4_gram9_left_eq : splitChild? row29675Orientation.signs box29675_4_gram9_run0 0 0 0 8 (91174383340237) false = box29675_4_gram9_left := by decide +kernel

private def box29675_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram9_run0 0 0 0 8 (91174383340237) true).map Grid.toRows)
private def box29675_4_gram9_right : Option (Grid 12) := box29675_4_gram9_rightRows.map Grid.ofRows
private theorem box29675_4_gram9_right_eq : splitChild? row29675Orientation.signs box29675_4_gram9_run0 0 0 0 8 (91174383340237) true = box29675_4_gram9_right := by decide +kernel

private def box29675_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram9_left.bind (run row29675Orientation.signs 32 0xb451b470b170b710b7a6b185b094b062b87190717680ba40b7a6b286b485b185718497a36072b0627352b7819781b8717680872073106087b7a67584718470827680328087408720))).map Grid.toRows)
private def box29675_4_gram10_run0 : Option (Grid 12) := box29675_4_gram10_run0Rows.map Grid.ofRows
private theorem box29675_4_gram10_run0_eq : (box29675_4_gram9_left.bind (run row29675Orientation.signs 32 0xb451b470b170b710b7a6b185b094b062b87190717680ba40b7a6b286b485b185718497a36072b0627352b7819781b8717680872073106087b7a67584718470827680328087408720)) = box29675_4_gram10_run0 := by decide +kernel

private def box29675_4_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram10_run0.bind (run row29675Orientation.signs 4 0xb451b470b170b710))).map Grid.toRows)
private def box29675_4_gram10_run32 : Option (Grid 12) := box29675_4_gram10_run32Rows.map Grid.ofRows
private theorem box29675_4_gram10_run32_eq : (box29675_4_gram10_run0.bind (run row29675Orientation.signs 4 0xb451b470b170b710)) = box29675_4_gram10_run32 := by decide +kernel

private theorem box29675_4_gram10_run : box29675_4_gram9_left.bind (run row29675Orientation.signs 36 0xb451b470b170b710b7a6b185b094b062b87190717680ba40b7a6b286b485b185718497a36072b0627352b7819781b8717680872073106087b7a67584718470827680328087408720) = box29675_4_gram10_run32 :=
  run_from_eq row29675Orientation.signs 32 4 0xb451b470b170b710b7a6b185b094b062b87190717680ba40b7a6b286b485b185718497a36072b0627352b7819781b8717680872073106087b7a67584718470827680328087408720 box29675_4_gram10_run0_eq (box29675_4_gram10_run32_eq)

def box29675_4_gram10 : Tree 12 := .close 36 0xb451b470b170b710b7a6b185b094b062b87190717680ba40b7a6b286b485b185718497a36072b0627352b7819781b8717680872073106087b7a67584718470827680328087408720
private theorem box29675_4_gram10_checked : box29675_4_gram10.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box29675_4_gram10_run (by decide +kernel)

private def box29675_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram9_right.bind (run row29675Orientation.signs 1 0x9081))).map Grid.toRows)
private def box29675_4_gram11_run0 : Option (Grid 12) := box29675_4_gram11_run0Rows.map Grid.ofRows
private theorem box29675_4_gram11_run0_eq : (box29675_4_gram9_right.bind (run row29675Orientation.signs 1 0x9081)) = box29675_4_gram11_run0 := by decide +kernel

private theorem box29675_4_gram11_run : box29675_4_gram9_right.bind (run row29675Orientation.signs 1 0x9081) = box29675_4_gram11_run0 :=
  box29675_4_gram11_run0_eq

private def box29675_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram11_run0 0 0 1 8 (-100036868628965) false).map Grid.toRows)
private def box29675_4_gram11_left : Option (Grid 12) := box29675_4_gram11_leftRows.map Grid.ofRows
private theorem box29675_4_gram11_left_eq : splitChild? row29675Orientation.signs box29675_4_gram11_run0 0 0 1 8 (-100036868628965) false = box29675_4_gram11_left := by decide +kernel

private def box29675_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram11_run0 0 0 1 8 (-100036868628965) true).map Grid.toRows)
private def box29675_4_gram11_right : Option (Grid 12) := box29675_4_gram11_rightRows.map Grid.ofRows
private theorem box29675_4_gram11_right_eq : splitChild? row29675Orientation.signs box29675_4_gram11_run0 0 0 1 8 (-100036868628965) true = box29675_4_gram11_right := by decide +kernel

private def box29675_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram11_left.bind (run row29675Orientation.signs 32 0xb075b0a4b094b052b791b7815041a470974087407540b7a697a375627352b851b451403173504350ba407540b185b09475847184b89154814381908150818721))).map Grid.toRows)
private def box29675_4_gram12_run0 : Option (Grid 12) := box29675_4_gram12_run0Rows.map Grid.ofRows
private theorem box29675_4_gram12_run0_eq : (box29675_4_gram11_left.bind (run row29675Orientation.signs 32 0xb075b0a4b094b052b791b7815041a470974087407540b7a697a375627352b851b451403173504350ba407540b185b09475847184b89154814381908150818721)) = box29675_4_gram12_run0 := by decide +kernel

private theorem box29675_4_gram12_run : box29675_4_gram11_left.bind (run row29675Orientation.signs 32 0xb075b0a4b094b052b791b7815041a470974087407540b7a697a375627352b851b451403173504350ba407540b185b09475847184b89154814381908150818721) = box29675_4_gram12_run0 :=
  box29675_4_gram12_run0_eq

def box29675_4_gram12 : Tree 12 := .close 32 0xb075b0a4b094b052b791b7815041a470974087407540b7a697a375627352b851b451403173504350ba407540b185b09475847184b89154814381908150818721
private theorem box29675_4_gram12_checked : box29675_4_gram12.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box29675_4_gram12_run (by decide +kernel)

private def box29675_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram11_right.bind (run row29675Orientation.signs 8 0xa541ba40b0944350b485958154815081))).map Grid.toRows)
private def box29675_4_gram13_run0 : Option (Grid 12) := box29675_4_gram13_run0Rows.map Grid.ofRows
private theorem box29675_4_gram13_run0_eq : (box29675_4_gram11_right.bind (run row29675Orientation.signs 8 0xa541ba40b0944350b485958154815081)) = box29675_4_gram13_run0 := by decide +kernel

private theorem box29675_4_gram13_run : box29675_4_gram11_right.bind (run row29675Orientation.signs 8 0xa541ba40b0944350b485958154815081) = box29675_4_gram13_run0 :=
  box29675_4_gram13_run0_eq

private def box29675_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram13_run0 0 0 0 8 (102620451273531) false).map Grid.toRows)
private def box29675_4_gram13_left : Option (Grid 12) := box29675_4_gram13_leftRows.map Grid.ofRows
private theorem box29675_4_gram13_left_eq : splitChild? row29675Orientation.signs box29675_4_gram13_run0 0 0 0 8 (102620451273531) false = box29675_4_gram13_left := by decide +kernel

private def box29675_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram13_run0 0 0 0 8 (102620451273531) true).map Grid.toRows)
private def box29675_4_gram13_right : Option (Grid 12) := box29675_4_gram13_rightRows.map Grid.ofRows
private theorem box29675_4_gram13_right_eq : splitChild? row29675Orientation.signs box29675_4_gram13_run0 0 0 0 8 (102620451273531) true = box29675_4_gram13_right := by decide +kernel

private def box29675_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram13_left.bind (run row29675Orientation.signs 32 0x519895b7b7a697b597b1b791b781978175a0ba40a540a5b6b7a6b485b1857584718497a365727352b87176808720b7a675847184708265329780768073803280874087208310))).map Grid.toRows)
private def box29675_4_gram14_run0 : Option (Grid 12) := box29675_4_gram14_run0Rows.map Grid.ofRows
private theorem box29675_4_gram14_run0_eq : (box29675_4_gram13_left.bind (run row29675Orientation.signs 32 0x519895b7b7a697b597b1b791b781978175a0ba40a540a5b6b7a6b485b1857584718497a365727352b87176808720b7a675847184708265329780768073803280874087208310)) = box29675_4_gram14_run0 := by decide +kernel

private def box29675_4_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram14_run0.bind (run row29675Orientation.signs 3 0x519895b7b7a6))).map Grid.toRows)
private def box29675_4_gram14_run32 : Option (Grid 12) := box29675_4_gram14_run32Rows.map Grid.ofRows
private theorem box29675_4_gram14_run32_eq : (box29675_4_gram14_run0.bind (run row29675Orientation.signs 3 0x519895b7b7a6)) = box29675_4_gram14_run32 := by decide +kernel

private theorem box29675_4_gram14_run : box29675_4_gram13_left.bind (run row29675Orientation.signs 35 0x519895b7b7a697b597b1b791b781978175a0ba40a540a5b6b7a6b485b1857584718497a365727352b87176808720b7a675847184708265329780768073803280874087208310) = box29675_4_gram14_run32 :=
  run_from_eq row29675Orientation.signs 32 3 0x519895b7b7a697b597b1b791b781978175a0ba40a540a5b6b7a6b485b1857584718497a365727352b87176808720b7a675847184708265329780768073803280874087208310 box29675_4_gram14_run0_eq (box29675_4_gram14_run32_eq)

def box29675_4_gram14 : Tree 12 := .close 35 0x519895b7b7a697b597b1b791b781978175a0ba40a540a5b6b7a6b485b1857584718497a365727352b87176808720b7a675847184708265329780768073803280874087208310
private theorem box29675_4_gram14_checked : box29675_4_gram14.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box29675_4_gram14_run (by decide +kernel)

private def box29675_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram13_right.bind (run row29675Orientation.signs 31 0xb0a4b094b074b470b740b485b891b781b081b871b1857184b8718740b7a6b18571847082b87176808740b7a64031ba40b094718443819081768087408310))).map Grid.toRows)
private def box29675_4_gram15_run0 : Option (Grid 12) := box29675_4_gram15_run0Rows.map Grid.ofRows
private theorem box29675_4_gram15_run0_eq : (box29675_4_gram13_right.bind (run row29675Orientation.signs 31 0xb0a4b094b074b470b740b485b891b781b081b871b1857184b8718740b7a6b18571847082b87176808740b7a64031ba40b094718443819081768087408310)) = box29675_4_gram15_run0 := by decide +kernel

private theorem box29675_4_gram15_run : box29675_4_gram13_right.bind (run row29675Orientation.signs 31 0xb0a4b094b074b470b740b485b891b781b081b871b1857184b8718740b7a6b18571847082b87176808740b7a64031ba40b094718443819081768087408310) = box29675_4_gram15_run0 :=
  box29675_4_gram15_run0_eq

def box29675_4_gram15 : Tree 12 := .close 31 0xb0a4b094b074b470b740b485b891b781b081b871b1857184b8718740b7a6b18571847082b87176808740b7a64031ba40b094718443819081768087408310
private theorem box29675_4_gram15_checked : box29675_4_gram15.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box29675_4_gram15_run (by decide +kernel)

def box29675_4_gram13 : Tree 12 := .split 8 0xa541ba40b0944350b485958154815081 0 8 (102620451273531) box29675_4_gram14 box29675_4_gram15
private theorem box29675_4_gram13_checked : box29675_4_gram13.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram11_right = true :=
  Tree.checkToFrom_split_eq box29675_4_gram13_run box29675_4_gram13_left_eq box29675_4_gram13_right_eq box29675_4_gram14_checked box29675_4_gram15_checked

def box29675_4_gram11 : Tree 12 := .split 1 0x9081 1 8 (-100036868628965) box29675_4_gram12 box29675_4_gram13
private theorem box29675_4_gram11_checked : box29675_4_gram11.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram9_right = true :=
  Tree.checkToFrom_split_eq box29675_4_gram11_run box29675_4_gram11_left_eq box29675_4_gram11_right_eq box29675_4_gram12_checked box29675_4_gram13_checked

def box29675_4_gram9 : Tree 12 := .split 9 0xba40b0949541b485b1859782b89154819281 0 8 (91174383340237) box29675_4_gram10 box29675_4_gram11
private theorem box29675_4_gram9_checked : box29675_4_gram9.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram8_left = true :=
  Tree.checkToFrom_split_eq box29675_4_gram9_run box29675_4_gram9_left_eq box29675_4_gram9_right_eq box29675_4_gram10_checked box29675_4_gram11_checked

private def box29675_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram8_right.bind (run row29675Orientation.signs 6 0xa58665729541b48575845481))).map Grid.toRows)
private def box29675_4_gram16_run0 : Option (Grid 12) := box29675_4_gram16_run0Rows.map Grid.ofRows
private theorem box29675_4_gram16_run0_eq : (box29675_4_gram8_right.bind (run row29675Orientation.signs 6 0xa58665729541b48575845481)) = box29675_4_gram16_run0 := by decide +kernel

private theorem box29675_4_gram16_run : box29675_4_gram8_right.bind (run row29675Orientation.signs 6 0xa58665729541b48575845481) = box29675_4_gram16_run0 :=
  box29675_4_gram16_run0_eq

private def box29675_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram16_run0 0 0 0 8 (91174383340237) false).map Grid.toRows)
private def box29675_4_gram16_left : Option (Grid 12) := box29675_4_gram16_leftRows.map Grid.ofRows
private theorem box29675_4_gram16_left_eq : splitChild? row29675Orientation.signs box29675_4_gram16_run0 0 0 0 8 (91174383340237) false = box29675_4_gram16_left := by decide +kernel

private def box29675_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram16_run0 0 0 0 8 (91174383340237) true).map Grid.toRows)
private def box29675_4_gram16_right : Option (Grid 12) := box29675_4_gram16_rightRows.map Grid.ofRows
private theorem box29675_4_gram16_right_eq : splitChild? row29675Orientation.signs box29675_4_gram16_run0 0 0 0 8 (91174383340237) true = box29675_4_gram16_right := by decide +kernel

private def box29675_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram16_left.bind (run row29675Orientation.signs 32 0xb572b752b791b781b871b26197a087a075a09130a51090a8b197a5b652b6b7a6a186b16565847184618497a3a893a09390838672653264817621a1806180a870ba40a94097402130872083207310321064a861a8b09864a7618790a4b0947584718497a3a893a09370828672607290815021a9807680a480738071802180a870a47087402130872090a45084a89390836182708260828672408176803280874087208310))).map Grid.toRows)
private def box29675_4_gram17_run0 : Option (Grid 12) := box29675_4_gram17_run0Rows.map Grid.ofRows
private theorem box29675_4_gram17_run0_eq : (box29675_4_gram16_left.bind (run row29675Orientation.signs 32 0xb572b752b791b781b871b26197a087a075a09130a51090a8b197a5b652b6b7a6a186b16565847184618497a3a893a09390838672653264817621a1806180a870ba40a94097402130872083207310321064a861a8b09864a7618790a4b0947584718497a3a893a09370828672607290815021a9807680a480738071802180a870a47087402130872090a45084a89390836182708260828672408176803280874087208310)) = box29675_4_gram17_run0 := by decide +kernel

private def box29675_4_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram17_run0.bind (run row29675Orientation.signs 32 0xb572b752b791b781b871b26197a087a075a09130a51090a8b197a5b652b6b7a6a186b16565847184618497a3a893a09390838672653264817621a1806180a870ba40a94097402130872083207310321064a861a8b09864a7618790a4b0947584718497a3))).map Grid.toRows)
private def box29675_4_gram17_run32 : Option (Grid 12) := box29675_4_gram17_run32Rows.map Grid.ofRows
private theorem box29675_4_gram17_run32_eq : (box29675_4_gram17_run0.bind (run row29675Orientation.signs 32 0xb572b752b791b781b871b26197a087a075a09130a51090a8b197a5b652b6b7a6a186b16565847184618497a3a893a09390838672653264817621a1806180a870ba40a94097402130872083207310321064a861a8b09864a7618790a4b0947584718497a3)) = box29675_4_gram17_run32 := by decide +kernel

private def box29675_4_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram17_run32.bind (run row29675Orientation.signs 18 0xb572b752b791b781b871b26197a087a075a09130a51090a8b197a5b652b6b7a6a186b165))).map Grid.toRows)
private def box29675_4_gram17_run64 : Option (Grid 12) := box29675_4_gram17_run64Rows.map Grid.ofRows
private theorem box29675_4_gram17_run64_eq : (box29675_4_gram17_run32.bind (run row29675Orientation.signs 18 0xb572b752b791b781b871b26197a087a075a09130a51090a8b197a5b652b6b7a6a186b165)) = box29675_4_gram17_run64 := by decide +kernel

private theorem box29675_4_gram17_run : box29675_4_gram16_left.bind (run row29675Orientation.signs 82 0xb572b752b791b781b871b26197a087a075a09130a51090a8b197a5b652b6b7a6a186b16565847184618497a3a893a09390838672653264817621a1806180a870ba40a94097402130872083207310321064a861a8b09864a7618790a4b0947584718497a3a893a09370828672607290815021a9807680a480738071802180a870a47087402130872090a45084a89390836182708260828672408176803280874087208310) = box29675_4_gram17_run64 :=
  run_from_eq row29675Orientation.signs 32 50 0xb572b752b791b781b871b26197a087a075a09130a51090a8b197a5b652b6b7a6a186b16565847184618497a3a893a09390838672653264817621a1806180a870ba40a94097402130872083207310321064a861a8b09864a7618790a4b0947584718497a3a893a09370828672607290815021a9807680a480738071802180a870a47087402130872090a45084a89390836182708260828672408176803280874087208310 box29675_4_gram17_run0_eq (run_from_eq row29675Orientation.signs 32 18 0xb572b752b791b781b871b26197a087a075a09130a51090a8b197a5b652b6b7a6a186b16565847184618497a3a893a09390838672653264817621a1806180a870ba40a94097402130872083207310321064a861a8b09864a7618790a4b0947584718497a3 box29675_4_gram17_run32_eq (box29675_4_gram17_run64_eq))

def box29675_4_gram17 : Tree 12 := .close 82 0xb572b752b791b781b871b26197a087a075a09130a51090a8b197a5b652b6b7a6a186b16565847184618497a3a893a09390838672653264817621a1806180a870ba40a94097402130872083207310321064a861a8b09864a7618790a4b0947584718497a3a893a09370828672607290815021a9807680a480738071802180a870a47087402130872090a45084a89390836182708260828672408176803280874087208310
private theorem box29675_4_gram17_checked : box29675_4_gram17.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box29675_4_gram17_run (by decide +kernel)

private theorem box29675_4_gram18_run : box29675_4_gram16_right.bind (run row29675Orientation.signs 0 0x0) = box29675_4_gram16_right :=
  run_from_zero row29675Orientation.signs 0 box29675_4_gram16_right

private def box29675_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram16_right 0 0 1 8 (-76570603285807) false).map Grid.toRows)
private def box29675_4_gram18_left : Option (Grid 12) := box29675_4_gram18_leftRows.map Grid.ofRows
private theorem box29675_4_gram18_left_eq : splitChild? row29675Orientation.signs box29675_4_gram16_right 0 0 1 8 (-76570603285807) false = box29675_4_gram18_left := by decide +kernel

private def box29675_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram16_right 0 0 1 8 (-76570603285807) true).map Grid.toRows)
private def box29675_4_gram18_right : Option (Grid 12) := box29675_4_gram18_rightRows.map Grid.ofRows
private theorem box29675_4_gram18_right_eq : splitChild? row29675Orientation.signs box29675_4_gram16_right 0 0 1 8 (-76570603285807) true = box29675_4_gram18_right := by decide +kernel

private def box29675_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram18_left.bind (run row29675Orientation.signs 5 0xb1859782b89154819281))).map Grid.toRows)
private def box29675_4_gram19_run0 : Option (Grid 12) := box29675_4_gram19_run0Rows.map Grid.ofRows
private theorem box29675_4_gram19_run0_eq : (box29675_4_gram18_left.bind (run row29675Orientation.signs 5 0xb1859782b89154819281)) = box29675_4_gram19_run0 := by decide +kernel

private theorem box29675_4_gram19_run : box29675_4_gram18_left.bind (run row29675Orientation.signs 5 0xb1859782b89154819281) = box29675_4_gram19_run0 :=
  box29675_4_gram19_run0_eq

private def box29675_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram19_run0 0 0 0 8 (102620451273531) false).map Grid.toRows)
private def box29675_4_gram19_left : Option (Grid 12) := box29675_4_gram19_leftRows.map Grid.ofRows
private theorem box29675_4_gram19_left_eq : splitChild? row29675Orientation.signs box29675_4_gram19_run0 0 0 0 8 (102620451273531) false = box29675_4_gram19_left := by decide +kernel

private def box29675_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram19_run0 0 0 0 8 (102620451273531) true).map Grid.toRows)
private def box29675_4_gram19_right : Option (Grid 12) := box29675_4_gram19_rightRows.map Grid.ofRows
private theorem box29675_4_gram19_right_eq : splitChild? row29675Orientation.signs box29675_4_gram19_run0 0 0 0 8 (102620451273531) true = box29675_4_gram19_right := by decide +kernel

private def box29675_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram19_left.bind (run row29675Orientation.signs 9 0xa084a074a893a480a470a940a89340818310))).map Grid.toRows)
private def box29675_4_gram20_run0 : Option (Grid 12) := box29675_4_gram20_run0Rows.map Grid.ofRows
private theorem box29675_4_gram20_run0_eq : (box29675_4_gram19_left.bind (run row29675Orientation.signs 9 0xa084a074a893a480a470a940a89340818310)) = box29675_4_gram20_run0 := by decide +kernel

private theorem box29675_4_gram20_run : box29675_4_gram19_left.bind (run row29675Orientation.signs 9 0xa084a074a893a480a470a940a89340818310) = box29675_4_gram20_run0 :=
  box29675_4_gram20_run0_eq

def box29675_4_gram20 : Tree 12 := .close 9 0xa084a074a893a480a470a940a89340818310
private theorem box29675_4_gram20_checked : box29675_4_gram20.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram19_left = true :=
  Tree.checkToFrom_close_eq box29675_4_gram20_run (by decide +kernel)

private def box29675_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram19_right.bind (run row29675Orientation.signs 14 0xa980b7a6a8937680ba40a8408740b094403143504381908150818310))).map Grid.toRows)
private def box29675_4_gram21_run0 : Option (Grid 12) := box29675_4_gram21_run0Rows.map Grid.ofRows
private theorem box29675_4_gram21_run0_eq : (box29675_4_gram19_right.bind (run row29675Orientation.signs 14 0xa980b7a6a8937680ba40a8408740b094403143504381908150818310)) = box29675_4_gram21_run0 := by decide +kernel

private theorem box29675_4_gram21_run : box29675_4_gram19_right.bind (run row29675Orientation.signs 14 0xa980b7a6a8937680ba40a8408740b094403143504381908150818310) = box29675_4_gram21_run0 :=
  box29675_4_gram21_run0_eq

private def box29675_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram21_run0 0 0 1 8 (-82437169621597) false).map Grid.toRows)
private def box29675_4_gram21_left : Option (Grid 12) := box29675_4_gram21_leftRows.map Grid.ofRows
private theorem box29675_4_gram21_left_eq : splitChild? row29675Orientation.signs box29675_4_gram21_run0 0 0 1 8 (-82437169621597) false = box29675_4_gram21_left := by decide +kernel

private def box29675_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram21_run0 0 0 1 8 (-82437169621597) true).map Grid.toRows)
private def box29675_4_gram21_right : Option (Grid 12) := box29675_4_gram21_rightRows.map Grid.ofRows
private theorem box29675_4_gram21_right_eq : splitChild? row29675Orientation.signs box29675_4_gram21_run0 0 0 1 8 (-82437169621597) true = box29675_4_gram21_right := by decide +kernel

private def box29675_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram21_left.bind (run row29675Orientation.signs 32 0x519895b7b7a6758497a37352b781b87187a076807380ba40a940974087407540b7a64081534150414031ba40b895b485b185b0947184a893b891958154814381908132808310))).map Grid.toRows)
private def box29675_4_gram22_run0 : Option (Grid 12) := box29675_4_gram22_run0Rows.map Grid.ofRows
private theorem box29675_4_gram22_run0_eq : (box29675_4_gram21_left.bind (run row29675Orientation.signs 32 0x519895b7b7a6758497a37352b781b87187a076807380ba40a940974087407540b7a64081534150414031ba40b895b485b185b0947184a893b891958154814381908132808310)) = box29675_4_gram22_run0 := by decide +kernel

private def box29675_4_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram22_run0.bind (run row29675Orientation.signs 3 0x519895b7b7a6))).map Grid.toRows)
private def box29675_4_gram22_run32 : Option (Grid 12) := box29675_4_gram22_run32Rows.map Grid.ofRows
private theorem box29675_4_gram22_run32_eq : (box29675_4_gram22_run0.bind (run row29675Orientation.signs 3 0x519895b7b7a6)) = box29675_4_gram22_run32 := by decide +kernel

private theorem box29675_4_gram22_run : box29675_4_gram21_left.bind (run row29675Orientation.signs 35 0x519895b7b7a6758497a37352b781b87187a076807380ba40a940974087407540b7a64081534150414031ba40b895b485b185b0947184a893b891958154814381908132808310) = box29675_4_gram22_run32 :=
  run_from_eq row29675Orientation.signs 32 3 0x519895b7b7a6758497a37352b781b87187a076807380ba40a940974087407540b7a64081534150414031ba40b895b485b185b0947184a893b891958154814381908132808310 box29675_4_gram22_run0_eq (box29675_4_gram22_run32_eq)

def box29675_4_gram22 : Tree 12 := .close 35 0x519895b7b7a6758497a37352b781b87187a076807380ba40a940974087407540b7a64081534150414031ba40b895b485b185b0947184a893b891958154814381908132808310
private theorem box29675_4_gram22_checked : box29675_4_gram22.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram21_left = true :=
  Tree.checkToFrom_close_eq box29675_4_gram22_run (by decide +kernel)

private def box29675_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram21_right.bind (run row29675Orientation.signs 32 0xb075b0a4b0947584907497a370827352b781528150815341b7a087a094a0a98073802180a870a470b4504350ba408740754071402130b895b485b09471845084a893908395819481548143815081408132808310))).map Grid.toRows)
private def box29675_4_gram23_run0 : Option (Grid 12) := box29675_4_gram23_run0Rows.map Grid.ofRows
private theorem box29675_4_gram23_run0_eq : (box29675_4_gram21_right.bind (run row29675Orientation.signs 32 0xb075b0a4b0947584907497a370827352b781528150815341b7a087a094a0a98073802180a870a470b4504350ba408740754071402130b895b485b09471845084a893908395819481548143815081408132808310)) = box29675_4_gram23_run0 := by decide +kernel

private def box29675_4_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram23_run0.bind (run row29675Orientation.signs 10 0xb075b0a4b0947584907497a370827352b7815281))).map Grid.toRows)
private def box29675_4_gram23_run32 : Option (Grid 12) := box29675_4_gram23_run32Rows.map Grid.ofRows
private theorem box29675_4_gram23_run32_eq : (box29675_4_gram23_run0.bind (run row29675Orientation.signs 10 0xb075b0a4b0947584907497a370827352b7815281)) = box29675_4_gram23_run32 := by decide +kernel

private theorem box29675_4_gram23_run : box29675_4_gram21_right.bind (run row29675Orientation.signs 42 0xb075b0a4b0947584907497a370827352b781528150815341b7a087a094a0a98073802180a870a470b4504350ba408740754071402130b895b485b09471845084a893908395819481548143815081408132808310) = box29675_4_gram23_run32 :=
  run_from_eq row29675Orientation.signs 32 10 0xb075b0a4b0947584907497a370827352b781528150815341b7a087a094a0a98073802180a870a470b4504350ba408740754071402130b895b485b09471845084a893908395819481548143815081408132808310 box29675_4_gram23_run0_eq (box29675_4_gram23_run32_eq)

def box29675_4_gram23 : Tree 12 := .close 42 0xb075b0a4b0947584907497a370827352b781528150815341b7a087a094a0a98073802180a870a470b4504350ba408740754071402130b895b485b09471845084a893908395819481548143815081408132808310
private theorem box29675_4_gram23_checked : box29675_4_gram23.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram21_right = true :=
  Tree.checkToFrom_close_eq box29675_4_gram23_run (by decide +kernel)

def box29675_4_gram21 : Tree 12 := .split 14 0xa980b7a6a8937680ba40a8408740b094403143504381908150818310 1 8 (-82437169621597) box29675_4_gram22 box29675_4_gram23
private theorem box29675_4_gram21_checked : box29675_4_gram21.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram19_right = true :=
  Tree.checkToFrom_split_eq box29675_4_gram21_run box29675_4_gram21_left_eq box29675_4_gram21_right_eq box29675_4_gram22_checked box29675_4_gram23_checked

def box29675_4_gram19 : Tree 12 := .split 5 0xb1859782b89154819281 0 8 (102620451273531) box29675_4_gram20 box29675_4_gram21
private theorem box29675_4_gram19_checked : box29675_4_gram19.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram18_left = true :=
  Tree.checkToFrom_split_eq box29675_4_gram19_run box29675_4_gram19_left_eq box29675_4_gram19_right_eq box29675_4_gram20_checked box29675_4_gram21_checked

private def box29675_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram18_right.bind (run row29675Orientation.signs 32 0x85a4a584a891a470a940a8409130a5b6a48590a4a584a184a093657275a0a480a180a470ba40a840a5b6a18690a475846184a09365726472653287a07680ba403210b09864a761876087618590a4b09475847184a893708265724281425187a07680a4802180a870a470a9408740a5402130b485a893908354815081408132808310))).map Grid.toRows)
private def box29675_4_gram24_run0 : Option (Grid 12) := box29675_4_gram24_run0Rows.map Grid.ofRows
private theorem box29675_4_gram24_run0_eq : (box29675_4_gram18_right.bind (run row29675Orientation.signs 32 0x85a4a584a891a470a940a8409130a5b6a48590a4a584a184a093657275a0a480a180a470ba40a840a5b6a18690a475846184a09365726472653287a07680ba403210b09864a761876087618590a4b09475847184a893708265724281425187a07680a4802180a870a470a9408740a5402130b485a893908354815081408132808310)) = box29675_4_gram24_run0 := by decide +kernel

private def box29675_4_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram24_run0.bind (run row29675Orientation.signs 32 0x85a4a584a891a470a940a8409130a5b6a48590a4a584a184a093657275a0a480a180a470ba40a840a5b6a18690a475846184a09365726472653287a07680ba403210))).map Grid.toRows)
private def box29675_4_gram24_run32 : Option (Grid 12) := box29675_4_gram24_run32Rows.map Grid.ofRows
private theorem box29675_4_gram24_run32_eq : (box29675_4_gram24_run0.bind (run row29675Orientation.signs 32 0x85a4a584a891a470a940a8409130a5b6a48590a4a584a184a093657275a0a480a180a470ba40a840a5b6a18690a475846184a09365726472653287a07680ba403210)) = box29675_4_gram24_run32 := by decide +kernel

private def box29675_4_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram24_run32.bind (run row29675Orientation.signs 1 0x85a4))).map Grid.toRows)
private def box29675_4_gram24_run64 : Option (Grid 12) := box29675_4_gram24_run64Rows.map Grid.ofRows
private theorem box29675_4_gram24_run64_eq : (box29675_4_gram24_run32.bind (run row29675Orientation.signs 1 0x85a4)) = box29675_4_gram24_run64 := by decide +kernel

private theorem box29675_4_gram24_run : box29675_4_gram18_right.bind (run row29675Orientation.signs 65 0x85a4a584a891a470a940a8409130a5b6a48590a4a584a184a093657275a0a480a180a470ba40a840a5b6a18690a475846184a09365726472653287a07680ba403210b09864a761876087618590a4b09475847184a893708265724281425187a07680a4802180a870a470a9408740a5402130b485a893908354815081408132808310) = box29675_4_gram24_run64 :=
  run_from_eq row29675Orientation.signs 32 33 0x85a4a584a891a470a940a8409130a5b6a48590a4a584a184a093657275a0a480a180a470ba40a840a5b6a18690a475846184a09365726472653287a07680ba403210b09864a761876087618590a4b09475847184a893708265724281425187a07680a4802180a870a470a9408740a5402130b485a893908354815081408132808310 box29675_4_gram24_run0_eq (run_from_eq row29675Orientation.signs 32 1 0x85a4a584a891a470a940a8409130a5b6a48590a4a584a184a093657275a0a480a180a470ba40a840a5b6a18690a475846184a09365726472653287a07680ba403210 box29675_4_gram24_run32_eq (box29675_4_gram24_run64_eq))

def box29675_4_gram24 : Tree 12 := .close 65 0x85a4a584a891a470a940a8409130a5b6a48590a4a584a184a093657275a0a480a180a470ba40a840a5b6a18690a475846184a09365726472653287a07680ba403210b09864a761876087618590a4b09475847184a893708265724281425187a07680a4802180a870a470a9408740a5402130b485a893908354815081408132808310
private theorem box29675_4_gram24_checked : box29675_4_gram24.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram18_right = true :=
  Tree.checkToFrom_close_eq box29675_4_gram24_run (by decide +kernel)

def box29675_4_gram18 : Tree 12 := .split 0 0x0 1 8 (-76570603285807) box29675_4_gram19 box29675_4_gram24
private theorem box29675_4_gram18_checked : box29675_4_gram18.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram16_right = true :=
  Tree.checkToFrom_split_eq box29675_4_gram18_run box29675_4_gram18_left_eq box29675_4_gram18_right_eq box29675_4_gram19_checked box29675_4_gram24_checked

def box29675_4_gram16 : Tree 12 := .split 6 0xa58665729541b48575845481 0 8 (91174383340237) box29675_4_gram17 box29675_4_gram18
private theorem box29675_4_gram16_checked : box29675_4_gram16.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram8_right = true :=
  Tree.checkToFrom_split_eq box29675_4_gram16_run box29675_4_gram16_left_eq box29675_4_gram16_right_eq box29675_4_gram17_checked box29675_4_gram18_checked

def box29675_4_gram8 : Tree 12 := .split 6 0xa840a870a874768087408720 1 8 (-88303735957386) box29675_4_gram9 box29675_4_gram16
private theorem box29675_4_gram8_checked : box29675_4_gram8.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box29675_4_gram8_run box29675_4_gram8_left_eq box29675_4_gram8_right_eq box29675_4_gram9_checked box29675_4_gram16_checked

def box29675_4_gram6 : Tree 12 := .split 1 0xb891 0 8 (68282247473649) box29675_4_gram7 box29675_4_gram8
private theorem box29675_4_gram6_checked : box29675_4_gram6.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram5_left = true :=
  Tree.checkToFrom_split_eq box29675_4_gram6_run box29675_4_gram6_left_eq box29675_4_gram6_right_eq box29675_4_gram7_checked box29675_4_gram8_checked

private def box29675_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram5_right.bind (run row29675Orientation.signs 19 0xb895718481545481872081549581548181545481815454818154548181545481954181545481))).map Grid.toRows)
private def box29675_4_gram25_run0 : Option (Grid 12) := box29675_4_gram25_run0Rows.map Grid.ofRows
private theorem box29675_4_gram25_run0_eq : (box29675_4_gram5_right.bind (run row29675Orientation.signs 19 0xb895718481545481872081549581548181545481815454818154548181545481954181545481)) = box29675_4_gram25_run0 := by decide +kernel

private theorem box29675_4_gram25_run : box29675_4_gram5_right.bind (run row29675Orientation.signs 19 0xb895718481545481872081549581548181545481815454818154548181545481954181545481) = box29675_4_gram25_run0 :=
  box29675_4_gram25_run0_eq

private def box29675_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram25_run0 0 0 0 8 (70484726004625) false).map Grid.toRows)
private def box29675_4_gram25_left : Option (Grid 12) := box29675_4_gram25_leftRows.map Grid.ofRows
private theorem box29675_4_gram25_left_eq : splitChild? row29675Orientation.signs box29675_4_gram25_run0 0 0 0 8 (70484726004625) false = box29675_4_gram25_left := by decide +kernel

private def box29675_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram25_run0 0 0 0 8 (70484726004625) true).map Grid.toRows)
private def box29675_4_gram25_right : Option (Grid 12) := box29675_4_gram25_rightRows.map Grid.ofRows
private theorem box29675_4_gram25_right_eq : splitChild? row29675Orientation.signs box29675_4_gram25_run0 0 0 0 8 (70484726004625) true = box29675_4_gram25_right := by decide +kernel

private def box29675_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram25_left.bind (run row29675Orientation.signs 5 0x80728741718087408720))).map Grid.toRows)
private def box29675_4_gram26_run0 : Option (Grid 12) := box29675_4_gram26_run0Rows.map Grid.ofRows
private theorem box29675_4_gram26_run0_eq : (box29675_4_gram25_left.bind (run row29675Orientation.signs 5 0x80728741718087408720)) = box29675_4_gram26_run0 := by decide +kernel

private theorem box29675_4_gram26_run : box29675_4_gram25_left.bind (run row29675Orientation.signs 5 0x80728741718087408720) = box29675_4_gram26_run0 :=
  box29675_4_gram26_run0_eq

def box29675_4_gram26 : Tree 12 := .close 5 0x80728741718087408720
private theorem box29675_4_gram26_checked : box29675_4_gram26.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram25_left = true :=
  Tree.checkToFrom_close_eq box29675_4_gram26_run (by decide +kernel)

private def box29675_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram25_right.bind (run row29675Orientation.signs 32 0xb185b194b85481545481b870b470b7508740b7a6b485b0a4b09475848154a09390837082b781405150217680a470ba40a940874021308720831032106087b895b485b185b0a490a4b0947184b7547082b05295815481508140817680a4708740754021303210b895b4857584508481549083b85395815481408150213280215087208310))).map Grid.toRows)
private def box29675_4_gram27_run0 : Option (Grid 12) := box29675_4_gram27_run0Rows.map Grid.ofRows
private theorem box29675_4_gram27_run0_eq : (box29675_4_gram25_right.bind (run row29675Orientation.signs 32 0xb185b194b85481545481b870b470b7508740b7a6b485b0a4b09475848154a09390837082b781405150217680a470ba40a940874021308720831032106087b895b485b185b0a490a4b0947184b7547082b05295815481508140817680a4708740754021303210b895b4857584508481549083b85395815481408150213280215087208310)) = box29675_4_gram27_run0 := by decide +kernel

private def box29675_4_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram27_run0.bind (run row29675Orientation.signs 32 0xb185b194b85481545481b870b470b7508740b7a6b485b0a4b09475848154a09390837082b781405150217680a470ba40a940874021308720831032106087b895b485b185))).map Grid.toRows)
private def box29675_4_gram27_run32 : Option (Grid 12) := box29675_4_gram27_run32Rows.map Grid.ofRows
private theorem box29675_4_gram27_run32_eq : (box29675_4_gram27_run0.bind (run row29675Orientation.signs 32 0xb185b194b85481545481b870b470b7508740b7a6b485b0a4b09475848154a09390837082b781405150217680a470ba40a940874021308720831032106087b895b485b185)) = box29675_4_gram27_run32 := by decide +kernel

private def box29675_4_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram27_run32.bind (run row29675Orientation.signs 2 0xb185b194))).map Grid.toRows)
private def box29675_4_gram27_run64 : Option (Grid 12) := box29675_4_gram27_run64Rows.map Grid.ofRows
private theorem box29675_4_gram27_run64_eq : (box29675_4_gram27_run32.bind (run row29675Orientation.signs 2 0xb185b194)) = box29675_4_gram27_run64 := by decide +kernel

private theorem box29675_4_gram27_run : box29675_4_gram25_right.bind (run row29675Orientation.signs 66 0xb185b194b85481545481b870b470b7508740b7a6b485b0a4b09475848154a09390837082b781405150217680a470ba40a940874021308720831032106087b895b485b185b0a490a4b0947184b7547082b05295815481508140817680a4708740754021303210b895b4857584508481549083b85395815481408150213280215087208310) = box29675_4_gram27_run64 :=
  run_from_eq row29675Orientation.signs 32 34 0xb185b194b85481545481b870b470b7508740b7a6b485b0a4b09475848154a09390837082b781405150217680a470ba40a940874021308720831032106087b895b485b185b0a490a4b0947184b7547082b05295815481508140817680a4708740754021303210b895b4857584508481549083b85395815481408150213280215087208310 box29675_4_gram27_run0_eq (run_from_eq row29675Orientation.signs 32 2 0xb185b194b85481545481b870b470b7508740b7a6b485b0a4b09475848154a09390837082b781405150217680a470ba40a940874021308720831032106087b895b485b185 box29675_4_gram27_run32_eq (box29675_4_gram27_run64_eq))

def box29675_4_gram27 : Tree 12 := .close 66 0xb185b194b85481545481b870b470b7508740b7a6b485b0a4b09475848154a09390837082b781405150217680a470ba40a940874021308720831032106087b895b485b185b0a490a4b0947184b7547082b05295815481508140817680a4708740754021303210b895b4857584508481549083b85395815481408150213280215087208310
private theorem box29675_4_gram27_checked : box29675_4_gram27.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram25_right = true :=
  Tree.checkToFrom_close_eq box29675_4_gram27_run (by decide +kernel)

def box29675_4_gram25 : Tree 12 := .split 19 0xb895718481545481872081549581548181545481815454818154548181545481954181545481 0 8 (70484726004625) box29675_4_gram26 box29675_4_gram27
private theorem box29675_4_gram25_checked : box29675_4_gram25.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box29675_4_gram25_run box29675_4_gram25_left_eq box29675_4_gram25_right_eq box29675_4_gram26_checked box29675_4_gram27_checked

def box29675_4_gram5 : Tree 12 := .split 1 0x6082 1 8 (-64837470614227) box29675_4_gram6 box29675_4_gram25
theorem box29675_4_gram5_checked : box29675_4_gram5.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box29675_4_gram5_run box29675_4_gram5_left_eq box29675_4_gram5_right_eq box29675_4_gram6_checked box29675_4_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
