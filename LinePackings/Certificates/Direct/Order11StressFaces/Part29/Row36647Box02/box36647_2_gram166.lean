module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box02.Bounds

/-! # Gram checks for row 36647 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_2_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram140_right.bind (run row36647Orientation.signs 5 0x927676a5a75221a5a265))).map Grid.toRows)
private def box36647_2_gram166_run0 : Option (Grid 11) := box36647_2_gram166_run0Rows.map Grid.ofRows
private theorem box36647_2_gram166_run0_eq : (box36647_2_gram140_right.bind (run row36647Orientation.signs 5 0x927676a5a75221a5a265)) = box36647_2_gram166_run0 := by decide +kernel

private theorem box36647_2_gram166_run : box36647_2_gram140_right.bind (run row36647Orientation.signs 5 0x927676a5a75221a5a265) = box36647_2_gram166_run0 :=
  box36647_2_gram166_run0_eq

private def box36647_2_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram166_run0 0 0 4 5 (14746568900760) false).map Grid.toRows)
private def box36647_2_gram166_left : Option (Grid 11) := box36647_2_gram166_leftRows.map Grid.ofRows
private theorem box36647_2_gram166_left_eq : splitChild? row36647Orientation.signs box36647_2_gram166_run0 0 0 4 5 (14746568900760) false = box36647_2_gram166_left := by decide +kernel

private def box36647_2_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram166_run0 0 0 4 5 (14746568900760) true).map Grid.toRows)
private def box36647_2_gram166_right : Option (Grid 11) := box36647_2_gram166_rightRows.map Grid.ofRows
private theorem box36647_2_gram166_right_eq : splitChild? row36647Orientation.signs box36647_2_gram166_run0 0 0 4 5 (14746568900760) true = box36647_2_gram166_right := by decide +kernel

private def box36647_2_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram166_left.bind (run row36647Orientation.signs 5 0x904140519154a4515041))).map Grid.toRows)
private def box36647_2_gram167_run0 : Option (Grid 11) := box36647_2_gram167_run0Rows.map Grid.ofRows
private theorem box36647_2_gram167_run0_eq : (box36647_2_gram166_left.bind (run row36647Orientation.signs 5 0x904140519154a4515041)) = box36647_2_gram167_run0 := by decide +kernel

private theorem box36647_2_gram167_run : box36647_2_gram166_left.bind (run row36647Orientation.signs 5 0x904140519154a4515041) = box36647_2_gram167_run0 :=
  box36647_2_gram167_run0_eq

private def box36647_2_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram167_run0 0 0 4 6 (-169684363381541) false).map Grid.toRows)
private def box36647_2_gram167_left : Option (Grid 11) := box36647_2_gram167_leftRows.map Grid.ofRows
private theorem box36647_2_gram167_left_eq : splitChild? row36647Orientation.signs box36647_2_gram167_run0 0 0 4 6 (-169684363381541) false = box36647_2_gram167_left := by decide +kernel

private def box36647_2_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram167_run0 0 0 4 6 (-169684363381541) true).map Grid.toRows)
private def box36647_2_gram167_right : Option (Grid 11) := box36647_2_gram167_rightRows.map Grid.ofRows
private theorem box36647_2_gram167_right_eq : splitChild? row36647Orientation.signs box36647_2_gram167_run0 0 0 4 6 (-169684363381541) true = box36647_2_gram167_right := by decide +kernel

private def box36647_2_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram167_left.bind (run row36647Orientation.signs 4 0x429692a68694a964))).map Grid.toRows)
private def box36647_2_gram168_run0 : Option (Grid 11) := box36647_2_gram168_run0Rows.map Grid.ofRows
private theorem box36647_2_gram168_run0_eq : (box36647_2_gram167_left.bind (run row36647Orientation.signs 4 0x429692a68694a964)) = box36647_2_gram168_run0 := by decide +kernel

private theorem box36647_2_gram168_run : box36647_2_gram167_left.bind (run row36647Orientation.signs 4 0x429692a68694a964) = box36647_2_gram168_run0 :=
  box36647_2_gram168_run0_eq

private def box36647_2_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram168_run0 0 0 5 6 (182595846254938) false).map Grid.toRows)
private def box36647_2_gram168_left : Option (Grid 11) := box36647_2_gram168_leftRows.map Grid.ofRows
private theorem box36647_2_gram168_left_eq : splitChild? row36647Orientation.signs box36647_2_gram168_run0 0 0 5 6 (182595846254938) false = box36647_2_gram168_left := by decide +kernel

private def box36647_2_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram168_run0 0 0 5 6 (182595846254938) true).map Grid.toRows)
private def box36647_2_gram168_right : Option (Grid 11) := box36647_2_gram168_rightRows.map Grid.ofRows
private theorem box36647_2_gram168_right_eq : splitChild? row36647Orientation.signs box36647_2_gram168_run0 0 0 5 6 (182595846254938) true = box36647_2_gram168_right := by decide +kernel

private def box36647_2_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram168_left.bind (run row36647Orientation.signs 4 0x85a682a621a5a265))).map Grid.toRows)
private def box36647_2_gram169_run0 : Option (Grid 11) := box36647_2_gram169_run0Rows.map Grid.ofRows
private theorem box36647_2_gram169_run0_eq : (box36647_2_gram168_left.bind (run row36647Orientation.signs 4 0x85a682a621a5a265)) = box36647_2_gram169_run0 := by decide +kernel

private theorem box36647_2_gram169_run : box36647_2_gram168_left.bind (run row36647Orientation.signs 4 0x85a682a621a5a265) = box36647_2_gram169_run0 :=
  box36647_2_gram169_run0_eq

private def box36647_2_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram169_run0 0 0 4 5 (1835086027362) false).map Grid.toRows)
private def box36647_2_gram169_left : Option (Grid 11) := box36647_2_gram169_leftRows.map Grid.ofRows
private theorem box36647_2_gram169_left_eq : splitChild? row36647Orientation.signs box36647_2_gram169_run0 0 0 4 5 (1835086027362) false = box36647_2_gram169_left := by decide +kernel

private def box36647_2_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram169_run0 0 0 4 5 (1835086027362) true).map Grid.toRows)
private def box36647_2_gram169_right : Option (Grid 11) := box36647_2_gram169_rightRows.map Grid.ofRows
private theorem box36647_2_gram169_right_eq : splitChild? row36647Orientation.signs box36647_2_gram169_run0 0 0 4 5 (1835086027362) true = box36647_2_gram169_right := by decide +kernel

private def box36647_2_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram169_left.bind (run row36647Orientation.signs 8 0xa4828210421082a940a8a084805485a681a6809586a4a96498549054a062405185a686a5a465426581946194956491546154506260525041))).map Grid.toRows)
private def box36647_2_gram170_run0 : Option (Grid 11) := box36647_2_gram170_run0Rows.map Grid.ofRows
private theorem box36647_2_gram170_run0_eq : (box36647_2_gram169_left.bind (run row36647Orientation.signs 8 0xa4828210421082a940a8a084805485a681a6809586a4a96498549054a062405185a686a5a465426581946194956491546154506260525041)) = box36647_2_gram170_run0 := by decide +kernel

private def box36647_2_gram170_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram170_run0.bind (run row36647Orientation.signs 8 0xa4828210421082a940a8a084805485a681a6809586a4a96498549054a062405185a686a5a4654265))).map Grid.toRows)
private def box36647_2_gram170_run8 : Option (Grid 11) := box36647_2_gram170_run8Rows.map Grid.ofRows
private theorem box36647_2_gram170_run8_eq : (box36647_2_gram170_run0.bind (run row36647Orientation.signs 8 0xa4828210421082a940a8a084805485a681a6809586a4a96498549054a062405185a686a5a4654265)) = box36647_2_gram170_run8 := by decide +kernel

private def box36647_2_gram170_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram170_run8.bind (run row36647Orientation.signs 8 0xa4828210421082a940a8a084805485a681a6809586a4a964))).map Grid.toRows)
private def box36647_2_gram170_run16 : Option (Grid 11) := box36647_2_gram170_run16Rows.map Grid.ofRows
private theorem box36647_2_gram170_run16_eq : (box36647_2_gram170_run8.bind (run row36647Orientation.signs 8 0xa4828210421082a940a8a084805485a681a6809586a4a964)) = box36647_2_gram170_run16 := by decide +kernel

private def box36647_2_gram170_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram170_run16.bind (run row36647Orientation.signs 4 0xa4828210421082a9))).map Grid.toRows)
private def box36647_2_gram170_run24 : Option (Grid 11) := box36647_2_gram170_run24Rows.map Grid.ofRows
private theorem box36647_2_gram170_run24_eq : (box36647_2_gram170_run16.bind (run row36647Orientation.signs 4 0xa4828210421082a9)) = box36647_2_gram170_run24 := by decide +kernel

private theorem box36647_2_gram170_run : box36647_2_gram169_left.bind (run row36647Orientation.signs 28 0xa4828210421082a940a8a084805485a681a6809586a4a96498549054a062405185a686a5a465426581946194956491546154506260525041) = box36647_2_gram170_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0xa4828210421082a940a8a084805485a681a6809586a4a96498549054a062405185a686a5a465426581946194956491546154506260525041 box36647_2_gram170_run0_eq (run_from_eq row36647Orientation.signs 8 12 0xa4828210421082a940a8a084805485a681a6809586a4a96498549054a062405185a686a5a4654265 box36647_2_gram170_run8_eq (run_from_eq row36647Orientation.signs 8 4 0xa4828210421082a940a8a084805485a681a6809586a4a964 box36647_2_gram170_run16_eq (box36647_2_gram170_run24_eq)))

def box36647_2_gram170 : Tree 11 := .close 28 0xa4828210421082a940a8a084805485a681a6809586a4a96498549054a062405185a686a5a465426581946194956491546154506260525041
private theorem box36647_2_gram170_checked : box36647_2_gram170.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram169_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram170_run (by decide +kernel)

private def box36647_2_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram169_right.bind (run row36647Orientation.signs 8 0x98549154506260524051a465426595645062605242515041))).map Grid.toRows)
private def box36647_2_gram171_run0 : Option (Grid 11) := box36647_2_gram171_run0Rows.map Grid.ofRows
private theorem box36647_2_gram171_run0_eq : (box36647_2_gram169_right.bind (run row36647Orientation.signs 8 0x98549154506260524051a465426595645062605242515041)) = box36647_2_gram171_run0 := by decide +kernel

private def box36647_2_gram171_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram171_run0.bind (run row36647Orientation.signs 4 0x9854915450626052))).map Grid.toRows)
private def box36647_2_gram171_run8 : Option (Grid 11) := box36647_2_gram171_run8Rows.map Grid.ofRows
private theorem box36647_2_gram171_run8_eq : (box36647_2_gram171_run0.bind (run row36647Orientation.signs 4 0x9854915450626052)) = box36647_2_gram171_run8 := by decide +kernel

private theorem box36647_2_gram171_run : box36647_2_gram169_right.bind (run row36647Orientation.signs 12 0x98549154506260524051a465426595645062605242515041) = box36647_2_gram171_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x98549154506260524051a465426595645062605242515041 box36647_2_gram171_run0_eq (box36647_2_gram171_run8_eq)

private def box36647_2_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram171_run8 0 0 4 6 (-182595846254939) false).map Grid.toRows)
private def box36647_2_gram171_left : Option (Grid 11) := box36647_2_gram171_leftRows.map Grid.ofRows
private theorem box36647_2_gram171_left_eq : splitChild? row36647Orientation.signs box36647_2_gram171_run8 0 0 4 6 (-182595846254939) false = box36647_2_gram171_left := by decide +kernel

private def box36647_2_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram171_run8 0 0 4 6 (-182595846254939) true).map Grid.toRows)
private def box36647_2_gram171_right : Option (Grid 11) := box36647_2_gram171_rightRows.map Grid.ofRows
private theorem box36647_2_gram171_right_eq : splitChild? row36647Orientation.signs box36647_2_gram171_run8 0 0 4 6 (-182595846254939) true = box36647_2_gram171_right := by decide +kernel

private def box36647_2_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram171_left.bind (run row36647Orientation.signs 8 0x807387427042408180418120821082a94296a964985492548054804185a981a67496a46586946194a9649564))).map Grid.toRows)
private def box36647_2_gram172_run0 : Option (Grid 11) := box36647_2_gram172_run0Rows.map Grid.ofRows
private theorem box36647_2_gram172_run0_eq : (box36647_2_gram171_left.bind (run row36647Orientation.signs 8 0x807387427042408180418120821082a94296a964985492548054804185a981a67496a46586946194a9649564)) = box36647_2_gram172_run0 := by decide +kernel

private def box36647_2_gram172_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram172_run0.bind (run row36647Orientation.signs 8 0x807387427042408180418120821082a94296a9649854925480548041))).map Grid.toRows)
private def box36647_2_gram172_run8 : Option (Grid 11) := box36647_2_gram172_run8Rows.map Grid.ofRows
private theorem box36647_2_gram172_run8_eq : (box36647_2_gram172_run0.bind (run row36647Orientation.signs 8 0x807387427042408180418120821082a94296a9649854925480548041)) = box36647_2_gram172_run8 := by decide +kernel

private def box36647_2_gram172_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram172_run8.bind (run row36647Orientation.signs 6 0x807387427042408180418120))).map Grid.toRows)
private def box36647_2_gram172_run16 : Option (Grid 11) := box36647_2_gram172_run16Rows.map Grid.ofRows
private theorem box36647_2_gram172_run16_eq : (box36647_2_gram172_run8.bind (run row36647Orientation.signs 6 0x807387427042408180418120)) = box36647_2_gram172_run16 := by decide +kernel

private theorem box36647_2_gram172_run : box36647_2_gram171_left.bind (run row36647Orientation.signs 22 0x807387427042408180418120821082a94296a964985492548054804185a981a67496a46586946194a9649564) = box36647_2_gram172_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x807387427042408180418120821082a94296a964985492548054804185a981a67496a46586946194a9649564 box36647_2_gram172_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x807387427042408180418120821082a94296a9649854925480548041 box36647_2_gram172_run8_eq (box36647_2_gram172_run16_eq))

def box36647_2_gram172 : Tree 11 := .close 22 0x807387427042408180418120821082a94296a964985492548054804185a981a67496a46586946194a9649564
private theorem box36647_2_gram172_checked : box36647_2_gram172.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram171_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram172_run (by decide +kernel)

private def box36647_2_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram171_right.bind (run row36647Orientation.signs 8 0x1052504240818120821082a9a96498548054804185a981a9a4654265a9649564))).map Grid.toRows)
private def box36647_2_gram173_run0 : Option (Grid 11) := box36647_2_gram173_run0Rows.map Grid.ofRows
private theorem box36647_2_gram173_run0_eq : (box36647_2_gram171_right.bind (run row36647Orientation.signs 8 0x1052504240818120821082a9a96498548054804185a981a9a4654265a9649564)) = box36647_2_gram173_run0 := by decide +kernel

private def box36647_2_gram173_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram173_run0.bind (run row36647Orientation.signs 8 0x1052504240818120821082a9a9649854))).map Grid.toRows)
private def box36647_2_gram173_run8 : Option (Grid 11) := box36647_2_gram173_run8Rows.map Grid.ofRows
private theorem box36647_2_gram173_run8_eq : (box36647_2_gram173_run0.bind (run row36647Orientation.signs 8 0x1052504240818120821082a9a9649854)) = box36647_2_gram173_run8 := by decide +kernel

private theorem box36647_2_gram173_run : box36647_2_gram171_right.bind (run row36647Orientation.signs 16 0x1052504240818120821082a9a96498548054804185a981a9a4654265a9649564) = box36647_2_gram173_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x1052504240818120821082a9a96498548054804185a981a9a4654265a9649564 box36647_2_gram173_run0_eq (box36647_2_gram173_run8_eq)

def box36647_2_gram173 : Tree 11 := .close 16 0x1052504240818120821082a9a96498548054804185a981a9a4654265a9649564
private theorem box36647_2_gram173_checked : box36647_2_gram173.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram171_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram173_run (by decide +kernel)

def box36647_2_gram171 : Tree 11 := .split 12 0x98549154506260524051a465426595645062605242515041 4 6 (-182595846254939) box36647_2_gram172 box36647_2_gram173
private theorem box36647_2_gram171_checked : box36647_2_gram171.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram169_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram171_run box36647_2_gram171_left_eq box36647_2_gram171_right_eq box36647_2_gram172_checked box36647_2_gram173_checked

def box36647_2_gram169 : Tree 11 := .split 4 0x85a682a621a5a265 4 5 (1835086027362) box36647_2_gram170 box36647_2_gram171
private theorem box36647_2_gram169_checked : box36647_2_gram169.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram168_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram169_run box36647_2_gram169_left_eq box36647_2_gram169_right_eq box36647_2_gram170_checked box36647_2_gram171_checked

private def box36647_2_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram168_right.bind (run row36647Orientation.signs 8 0x85a686a585a686a585a686a585a686a585a67496927686a576a55062a752605295a685a682a621a5a7657465a265))).map Grid.toRows)
private def box36647_2_gram174_run0 : Option (Grid 11) := box36647_2_gram174_run0Rows.map Grid.ofRows
private theorem box36647_2_gram174_run0_eq : (box36647_2_gram168_right.bind (run row36647Orientation.signs 8 0x85a686a585a686a585a686a585a686a585a67496927686a576a55062a752605295a685a682a621a5a7657465a265)) = box36647_2_gram174_run0 := by decide +kernel

private def box36647_2_gram174_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram174_run0.bind (run row36647Orientation.signs 8 0x85a686a585a686a585a686a585a686a585a67496927686a576a55062a752))).map Grid.toRows)
private def box36647_2_gram174_run8 : Option (Grid 11) := box36647_2_gram174_run8Rows.map Grid.ofRows
private theorem box36647_2_gram174_run8_eq : (box36647_2_gram174_run0.bind (run row36647Orientation.signs 8 0x85a686a585a686a585a686a585a686a585a67496927686a576a55062a752)) = box36647_2_gram174_run8 := by decide +kernel

private def box36647_2_gram174_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram174_run8.bind (run row36647Orientation.signs 7 0x85a686a585a686a585a686a585a6))).map Grid.toRows)
private def box36647_2_gram174_run16 : Option (Grid 11) := box36647_2_gram174_run16Rows.map Grid.ofRows
private theorem box36647_2_gram174_run16_eq : (box36647_2_gram174_run8.bind (run row36647Orientation.signs 7 0x85a686a585a686a585a686a585a6)) = box36647_2_gram174_run16 := by decide +kernel

private theorem box36647_2_gram174_run : box36647_2_gram168_right.bind (run row36647Orientation.signs 23 0x85a686a585a686a585a686a585a686a585a67496927686a576a55062a752605295a685a682a621a5a7657465a265) = box36647_2_gram174_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x85a686a585a686a585a686a585a686a585a67496927686a576a55062a752605295a685a682a621a5a7657465a265 box36647_2_gram174_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x85a686a585a686a585a686a585a686a585a67496927686a576a55062a752 box36647_2_gram174_run8_eq (box36647_2_gram174_run16_eq))

private def box36647_2_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram174_run16 0 0 4 5 (1835086027362) false).map Grid.toRows)
private def box36647_2_gram174_left : Option (Grid 11) := box36647_2_gram174_leftRows.map Grid.ofRows
private theorem box36647_2_gram174_left_eq : splitChild? row36647Orientation.signs box36647_2_gram174_run16 0 0 4 5 (1835086027362) false = box36647_2_gram174_left := by decide +kernel

private def box36647_2_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram174_run16 0 0 4 5 (1835086027362) true).map Grid.toRows)
private def box36647_2_gram174_right : Option (Grid 11) := box36647_2_gram174_rightRows.map Grid.ofRows
private theorem box36647_2_gram174_right_eq : splitChild? row36647Orientation.signs box36647_2_gram174_run16 0 0 4 5 (1835086027362) true = box36647_2_gram174_right := by decide +kernel

private def box36647_2_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram174_left.bind (run row36647Orientation.signs 8 0x8762873286a132a13280318032708140821082a940a881a6a9648054a06250626052706140518095a465985471546154905450626052a4515041))).map Grid.toRows)
private def box36647_2_gram175_run0 : Option (Grid 11) := box36647_2_gram175_run0Rows.map Grid.ofRows
private theorem box36647_2_gram175_run0_eq : (box36647_2_gram174_left.bind (run row36647Orientation.signs 8 0x8762873286a132a13280318032708140821082a940a881a6a9648054a06250626052706140518095a465985471546154905450626052a4515041)) = box36647_2_gram175_run0 := by decide +kernel

private def box36647_2_gram175_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram175_run0.bind (run row36647Orientation.signs 8 0x8762873286a132a13280318032708140821082a940a881a6a9648054a06250626052706140518095a465))).map Grid.toRows)
private def box36647_2_gram175_run8 : Option (Grid 11) := box36647_2_gram175_run8Rows.map Grid.ofRows
private theorem box36647_2_gram175_run8_eq : (box36647_2_gram175_run0.bind (run row36647Orientation.signs 8 0x8762873286a132a13280318032708140821082a940a881a6a9648054a06250626052706140518095a465)) = box36647_2_gram175_run8 := by decide +kernel

private def box36647_2_gram175_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram175_run8.bind (run row36647Orientation.signs 8 0x8762873286a132a13280318032708140821082a940a881a6a964))).map Grid.toRows)
private def box36647_2_gram175_run16 : Option (Grid 11) := box36647_2_gram175_run16Rows.map Grid.ofRows
private theorem box36647_2_gram175_run16_eq : (box36647_2_gram175_run8.bind (run row36647Orientation.signs 8 0x8762873286a132a13280318032708140821082a940a881a6a964)) = box36647_2_gram175_run16 := by decide +kernel

private def box36647_2_gram175_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram175_run16.bind (run row36647Orientation.signs 5 0x8762873286a132a13280))).map Grid.toRows)
private def box36647_2_gram175_run24 : Option (Grid 11) := box36647_2_gram175_run24Rows.map Grid.ofRows
private theorem box36647_2_gram175_run24_eq : (box36647_2_gram175_run16.bind (run row36647Orientation.signs 5 0x8762873286a132a13280)) = box36647_2_gram175_run24 := by decide +kernel

private theorem box36647_2_gram175_run : box36647_2_gram174_left.bind (run row36647Orientation.signs 29 0x8762873286a132a13280318032708140821082a940a881a6a9648054a06250626052706140518095a465985471546154905450626052a4515041) = box36647_2_gram175_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x8762873286a132a13280318032708140821082a940a881a6a9648054a06250626052706140518095a465985471546154905450626052a4515041 box36647_2_gram175_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x8762873286a132a13280318032708140821082a940a881a6a9648054a06250626052706140518095a465 box36647_2_gram175_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x8762873286a132a13280318032708140821082a940a881a6a964 box36647_2_gram175_run16_eq (box36647_2_gram175_run24_eq)))

def box36647_2_gram175 : Tree 11 := .close 29 0x8762873286a132a13280318032708140821082a940a881a6a9648054a06250626052706140518095a465985471546154905450626052a4515041
private theorem box36647_2_gram175_checked : box36647_2_gram175.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram174_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram175_run (by decide +kernel)

private def box36647_2_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram174_right.bind (run row36647Orientation.signs 8 0x807387427042408180418120821082a981a94296a98686a59854805495628542821092a885a6429686a598548054956250626052405192a885a686a550626052821085a686a58195a964985492549154805450626052405185a686a58095a4759564985490545062605242515041))).map Grid.toRows)
private def box36647_2_gram176_run0 : Option (Grid 11) := box36647_2_gram176_run0Rows.map Grid.ofRows
private theorem box36647_2_gram176_run0_eq : (box36647_2_gram174_right.bind (run row36647Orientation.signs 8 0x807387427042408180418120821082a981a94296a98686a59854805495628542821092a885a6429686a598548054956250626052405192a885a686a550626052821085a686a58195a964985492549154805450626052405185a686a58095a4759564985490545062605242515041)) = box36647_2_gram176_run0 := by decide +kernel

private def box36647_2_gram176_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram176_run0.bind (run row36647Orientation.signs 8 0x807387427042408180418120821082a981a94296a98686a59854805495628542821092a885a6429686a598548054956250626052405192a885a686a550626052821085a686a58195a964985492549154805450626052405185a686a58095))).map Grid.toRows)
private def box36647_2_gram176_run8 : Option (Grid 11) := box36647_2_gram176_run8Rows.map Grid.ofRows
private theorem box36647_2_gram176_run8_eq : (box36647_2_gram176_run0.bind (run row36647Orientation.signs 8 0x807387427042408180418120821082a981a94296a98686a59854805495628542821092a885a6429686a598548054956250626052405192a885a686a550626052821085a686a58195a964985492549154805450626052405185a686a58095)) = box36647_2_gram176_run8 := by decide +kernel

private def box36647_2_gram176_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram176_run8.bind (run row36647Orientation.signs 8 0x807387427042408180418120821082a981a94296a98686a59854805495628542821092a885a6429686a598548054956250626052405192a885a686a550626052821085a686a58195a96498549254))).map Grid.toRows)
private def box36647_2_gram176_run16 : Option (Grid 11) := box36647_2_gram176_run16Rows.map Grid.ofRows
private theorem box36647_2_gram176_run16_eq : (box36647_2_gram176_run8.bind (run row36647Orientation.signs 8 0x807387427042408180418120821082a981a94296a98686a59854805495628542821092a885a6429686a598548054956250626052405192a885a686a550626052821085a686a58195a96498549254)) = box36647_2_gram176_run16 := by decide +kernel

private def box36647_2_gram176_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram176_run16.bind (run row36647Orientation.signs 8 0x807387427042408180418120821082a981a94296a98686a59854805495628542821092a885a6429686a598548054956250626052405192a885a686a55062))).map Grid.toRows)
private def box36647_2_gram176_run24 : Option (Grid 11) := box36647_2_gram176_run24Rows.map Grid.ofRows
private theorem box36647_2_gram176_run24_eq : (box36647_2_gram176_run16.bind (run row36647Orientation.signs 8 0x807387427042408180418120821082a981a94296a98686a59854805495628542821092a885a6429686a598548054956250626052405192a885a686a55062)) = box36647_2_gram176_run24 := by decide +kernel

private def box36647_2_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram176_run24.bind (run row36647Orientation.signs 8 0x807387427042408180418120821082a981a94296a98686a59854805495628542821092a885a6429686a598548054))).map Grid.toRows)
private def box36647_2_gram176_run32 : Option (Grid 11) := box36647_2_gram176_run32Rows.map Grid.ofRows
private theorem box36647_2_gram176_run32_eq : (box36647_2_gram176_run24.bind (run row36647Orientation.signs 8 0x807387427042408180418120821082a981a94296a98686a59854805495628542821092a885a6429686a598548054)) = box36647_2_gram176_run32 := by decide +kernel

private def box36647_2_gram176_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram176_run32.bind (run row36647Orientation.signs 8 0x807387427042408180418120821082a981a94296a98686a5985480549562))).map Grid.toRows)
private def box36647_2_gram176_run40 : Option (Grid 11) := box36647_2_gram176_run40Rows.map Grid.ofRows
private theorem box36647_2_gram176_run40_eq : (box36647_2_gram176_run32.bind (run row36647Orientation.signs 8 0x807387427042408180418120821082a981a94296a98686a5985480549562)) = box36647_2_gram176_run40 := by decide +kernel

private def box36647_2_gram176_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram176_run40.bind (run row36647Orientation.signs 7 0x8073874270424081804181208210))).map Grid.toRows)
private def box36647_2_gram176_run48 : Option (Grid 11) := box36647_2_gram176_run48Rows.map Grid.ofRows
private theorem box36647_2_gram176_run48_eq : (box36647_2_gram176_run40.bind (run row36647Orientation.signs 7 0x8073874270424081804181208210)) = box36647_2_gram176_run48 := by decide +kernel

private theorem box36647_2_gram176_run : box36647_2_gram174_right.bind (run row36647Orientation.signs 55 0x807387427042408180418120821082a981a94296a98686a59854805495628542821092a885a6429686a598548054956250626052405192a885a686a550626052821085a686a58195a964985492549154805450626052405185a686a58095a4759564985490545062605242515041) = box36647_2_gram176_run48 :=
  run_from_eq row36647Orientation.signs 8 47 0x807387427042408180418120821082a981a94296a98686a59854805495628542821092a885a6429686a598548054956250626052405192a885a686a550626052821085a686a58195a964985492549154805450626052405185a686a58095a4759564985490545062605242515041 box36647_2_gram176_run0_eq (run_from_eq row36647Orientation.signs 8 39 0x807387427042408180418120821082a981a94296a98686a59854805495628542821092a885a6429686a598548054956250626052405192a885a686a550626052821085a686a58195a964985492549154805450626052405185a686a58095 box36647_2_gram176_run8_eq (run_from_eq row36647Orientation.signs 8 31 0x807387427042408180418120821082a981a94296a98686a59854805495628542821092a885a6429686a598548054956250626052405192a885a686a550626052821085a686a58195a96498549254 box36647_2_gram176_run16_eq (run_from_eq row36647Orientation.signs 8 23 0x807387427042408180418120821082a981a94296a98686a59854805495628542821092a885a6429686a598548054956250626052405192a885a686a55062 box36647_2_gram176_run24_eq (run_from_eq row36647Orientation.signs 8 15 0x807387427042408180418120821082a981a94296a98686a59854805495628542821092a885a6429686a598548054 box36647_2_gram176_run32_eq (run_from_eq row36647Orientation.signs 8 7 0x807387427042408180418120821082a981a94296a98686a5985480549562 box36647_2_gram176_run40_eq (box36647_2_gram176_run48_eq))))))

def box36647_2_gram176 : Tree 11 := .close 55 0x807387427042408180418120821082a981a94296a98686a59854805495628542821092a885a6429686a598548054956250626052405192a885a686a550626052821085a686a58195a964985492549154805450626052405185a686a58095a4759564985490545062605242515041
private theorem box36647_2_gram176_checked : box36647_2_gram176.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram174_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram176_run (by decide +kernel)

def box36647_2_gram174 : Tree 11 := .split 23 0x85a686a585a686a585a686a585a686a585a67496927686a576a55062a752605295a685a682a621a5a7657465a265 4 5 (1835086027362) box36647_2_gram175 box36647_2_gram176
private theorem box36647_2_gram174_checked : box36647_2_gram174.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram168_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram174_run box36647_2_gram174_left_eq box36647_2_gram174_right_eq box36647_2_gram175_checked box36647_2_gram176_checked

def box36647_2_gram168 : Tree 11 := .split 4 0x429692a68694a964 5 6 (182595846254938) box36647_2_gram169 box36647_2_gram174
private theorem box36647_2_gram168_checked : box36647_2_gram168.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram167_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram168_run box36647_2_gram168_left_eq box36647_2_gram168_right_eq box36647_2_gram169_checked box36647_2_gram174_checked

private def box36647_2_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram167_right.bind (run row36647Orientation.signs 2 0x42a6a465))).map Grid.toRows)
private def box36647_2_gram177_run0 : Option (Grid 11) := box36647_2_gram177_run0Rows.map Grid.ofRows
private theorem box36647_2_gram177_run0_eq : (box36647_2_gram167_right.bind (run row36647Orientation.signs 2 0x42a6a465)) = box36647_2_gram177_run0 := by decide +kernel

private theorem box36647_2_gram177_run : box36647_2_gram167_right.bind (run row36647Orientation.signs 2 0x42a6a465) = box36647_2_gram177_run0 :=
  box36647_2_gram177_run0_eq

private def box36647_2_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram177_run0 0 0 4 6 (-156772880508143) false).map Grid.toRows)
private def box36647_2_gram177_left : Option (Grid 11) := box36647_2_gram177_leftRows.map Grid.ofRows
private theorem box36647_2_gram177_left_eq : splitChild? row36647Orientation.signs box36647_2_gram177_run0 0 0 4 6 (-156772880508143) false = box36647_2_gram177_left := by decide +kernel

private def box36647_2_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram177_run0 0 0 4 6 (-156772880508143) true).map Grid.toRows)
private def box36647_2_gram177_right : Option (Grid 11) := box36647_2_gram177_rightRows.map Grid.ofRows
private theorem box36647_2_gram177_right_eq : splitChild? row36647Orientation.signs box36647_2_gram177_run0 0 0 4 6 (-156772880508143) true = box36647_2_gram177_right := by decide +kernel

private def box36647_2_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram177_left.bind (run row36647Orientation.signs 6 0x85a682a68694a96498649564))).map Grid.toRows)
private def box36647_2_gram178_run0 : Option (Grid 11) := box36647_2_gram178_run0Rows.map Grid.ofRows
private theorem box36647_2_gram178_run0_eq : (box36647_2_gram177_left.bind (run row36647Orientation.signs 6 0x85a682a68694a96498649564)) = box36647_2_gram178_run0 := by decide +kernel

private theorem box36647_2_gram178_run : box36647_2_gram177_left.bind (run row36647Orientation.signs 6 0x85a682a68694a96498649564) = box36647_2_gram178_run0 :=
  box36647_2_gram178_run0_eq

private def box36647_2_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram178_run0 0 0 5 6 (182595846254938) false).map Grid.toRows)
private def box36647_2_gram178_left : Option (Grid 11) := box36647_2_gram178_leftRows.map Grid.ofRows
private theorem box36647_2_gram178_left_eq : splitChild? row36647Orientation.signs box36647_2_gram178_run0 0 0 5 6 (182595846254938) false = box36647_2_gram178_left := by decide +kernel

private def box36647_2_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram178_run0 0 0 5 6 (182595846254938) true).map Grid.toRows)
private def box36647_2_gram178_right : Option (Grid 11) := box36647_2_gram178_rightRows.map Grid.ofRows
private theorem box36647_2_gram178_right_eq : splitChild? row36647Orientation.signs box36647_2_gram178_run0 0 0 5 6 (182595846254938) true = box36647_2_gram178_right := by decide +kernel

private def box36647_2_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram178_left.bind (run row36647Orientation.signs 8 0x85a68065865485a6865485a6865485a6865485a6865485a6865485a6865485a686546052405185a686a45062605221a5a465a265426550626052))).map Grid.toRows)
private def box36647_2_gram179_run0 : Option (Grid 11) := box36647_2_gram179_run0Rows.map Grid.ofRows
private theorem box36647_2_gram179_run0_eq : (box36647_2_gram178_left.bind (run row36647Orientation.signs 8 0x85a68065865485a6865485a6865485a6865485a6865485a6865485a6865485a686546052405185a686a45062605221a5a465a265426550626052)) = box36647_2_gram179_run0 := by decide +kernel

private def box36647_2_gram179_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram179_run0.bind (run row36647Orientation.signs 8 0x85a68065865485a6865485a6865485a6865485a6865485a6865485a6865485a686546052405185a686a4))).map Grid.toRows)
private def box36647_2_gram179_run8 : Option (Grid 11) := box36647_2_gram179_run8Rows.map Grid.ofRows
private theorem box36647_2_gram179_run8_eq : (box36647_2_gram179_run0.bind (run row36647Orientation.signs 8 0x85a68065865485a6865485a6865485a6865485a6865485a6865485a6865485a686546052405185a686a4)) = box36647_2_gram179_run8 := by decide +kernel

private def box36647_2_gram179_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram179_run8.bind (run row36647Orientation.signs 8 0x85a68065865485a6865485a6865485a6865485a6865485a68654))).map Grid.toRows)
private def box36647_2_gram179_run16 : Option (Grid 11) := box36647_2_gram179_run16Rows.map Grid.ofRows
private theorem box36647_2_gram179_run16_eq : (box36647_2_gram179_run8.bind (run row36647Orientation.signs 8 0x85a68065865485a6865485a6865485a6865485a6865485a68654)) = box36647_2_gram179_run16 := by decide +kernel

private def box36647_2_gram179_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram179_run16.bind (run row36647Orientation.signs 5 0x85a68065865485a68654))).map Grid.toRows)
private def box36647_2_gram179_run24 : Option (Grid 11) := box36647_2_gram179_run24Rows.map Grid.ofRows
private theorem box36647_2_gram179_run24_eq : (box36647_2_gram179_run16.bind (run row36647Orientation.signs 5 0x85a68065865485a68654)) = box36647_2_gram179_run24 := by decide +kernel

private theorem box36647_2_gram179_run : box36647_2_gram178_left.bind (run row36647Orientation.signs 29 0x85a68065865485a6865485a6865485a6865485a6865485a6865485a6865485a686546052405185a686a45062605221a5a465a265426550626052) = box36647_2_gram179_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x85a68065865485a6865485a6865485a6865485a6865485a6865485a6865485a686546052405185a686a45062605221a5a465a265426550626052 box36647_2_gram179_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x85a68065865485a6865485a6865485a6865485a6865485a6865485a6865485a686546052405185a686a4 box36647_2_gram179_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x85a68065865485a6865485a6865485a6865485a6865485a68654 box36647_2_gram179_run16_eq (box36647_2_gram179_run24_eq)))

private def box36647_2_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram179_run24 0 0 4 5 (1835086027362) false).map Grid.toRows)
private def box36647_2_gram179_left : Option (Grid 11) := box36647_2_gram179_leftRows.map Grid.ofRows
private theorem box36647_2_gram179_left_eq : splitChild? row36647Orientation.signs box36647_2_gram179_run24 0 0 4 5 (1835086027362) false = box36647_2_gram179_left := by decide +kernel

private def box36647_2_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram179_run24 0 0 4 5 (1835086027362) true).map Grid.toRows)
private def box36647_2_gram179_right : Option (Grid 11) := box36647_2_gram179_rightRows.map Grid.ofRows
private theorem box36647_2_gram179_right_eq : splitChild? row36647Orientation.signs box36647_2_gram179_run24 0 0 4 5 (1835086027362) true = box36647_2_gram179_right := by decide +kernel

private def box36647_2_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram179_left.bind (run row36647Orientation.signs 8 0x86106098809690869085859461949564985486549154815490545062605240525041))).map Grid.toRows)
private def box36647_2_gram180_run0 : Option (Grid 11) := box36647_2_gram180_run0Rows.map Grid.ofRows
private theorem box36647_2_gram180_run0_eq : (box36647_2_gram179_left.bind (run row36647Orientation.signs 8 0x86106098809690869085859461949564985486549154815490545062605240525041)) = box36647_2_gram180_run0 := by decide +kernel

private def box36647_2_gram180_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram180_run0.bind (run row36647Orientation.signs 8 0x861060988096908690858594619495649854))).map Grid.toRows)
private def box36647_2_gram180_run8 : Option (Grid 11) := box36647_2_gram180_run8Rows.map Grid.ofRows
private theorem box36647_2_gram180_run8_eq : (box36647_2_gram180_run0.bind (run row36647Orientation.signs 8 0x861060988096908690858594619495649854)) = box36647_2_gram180_run8 := by decide +kernel

private def box36647_2_gram180_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram180_run8.bind (run row36647Orientation.signs 1 0x8610))).map Grid.toRows)
private def box36647_2_gram180_run16 : Option (Grid 11) := box36647_2_gram180_run16Rows.map Grid.ofRows
private theorem box36647_2_gram180_run16_eq : (box36647_2_gram180_run8.bind (run row36647Orientation.signs 1 0x8610)) = box36647_2_gram180_run16 := by decide +kernel

private theorem box36647_2_gram180_run : box36647_2_gram179_left.bind (run row36647Orientation.signs 17 0x86106098809690869085859461949564985486549154815490545062605240525041) = box36647_2_gram180_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x86106098809690869085859461949564985486549154815490545062605240525041 box36647_2_gram180_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x861060988096908690858594619495649854 box36647_2_gram180_run8_eq (box36647_2_gram180_run16_eq))

def box36647_2_gram180 : Tree 11 := .close 17 0x86106098809690869085859461949564985486549154815490545062605240525041
private theorem box36647_2_gram180_checked : box36647_2_gram180.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram179_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram180_run (by decide +kernel)

private def box36647_2_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram179_right.bind (run row36647Orientation.signs 8 0x504240818120821081a94265216561945084825491548054504242515041))).map Grid.toRows)
private def box36647_2_gram181_run0 : Option (Grid 11) := box36647_2_gram181_run0Rows.map Grid.ofRows
private theorem box36647_2_gram181_run0_eq : (box36647_2_gram179_right.bind (run row36647Orientation.signs 8 0x504240818120821081a94265216561945084825491548054504242515041)) = box36647_2_gram181_run0 := by decide +kernel

private def box36647_2_gram181_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram181_run0.bind (run row36647Orientation.signs 7 0x504240818120821081a942652165))).map Grid.toRows)
private def box36647_2_gram181_run8 : Option (Grid 11) := box36647_2_gram181_run8Rows.map Grid.ofRows
private theorem box36647_2_gram181_run8_eq : (box36647_2_gram181_run0.bind (run row36647Orientation.signs 7 0x504240818120821081a942652165)) = box36647_2_gram181_run8 := by decide +kernel

private theorem box36647_2_gram181_run : box36647_2_gram179_right.bind (run row36647Orientation.signs 15 0x504240818120821081a94265216561945084825491548054504242515041) = box36647_2_gram181_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x504240818120821081a94265216561945084825491548054504242515041 box36647_2_gram181_run0_eq (box36647_2_gram181_run8_eq)

def box36647_2_gram181 : Tree 11 := .close 15 0x504240818120821081a94265216561945084825491548054504242515041
private theorem box36647_2_gram181_checked : box36647_2_gram181.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram179_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram181_run (by decide +kernel)

def box36647_2_gram179 : Tree 11 := .split 29 0x85a68065865485a6865485a6865485a6865485a6865485a6865485a6865485a686546052405185a686a45062605221a5a465a265426550626052 4 5 (1835086027362) box36647_2_gram180 box36647_2_gram181
private theorem box36647_2_gram179_checked : box36647_2_gram179.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram178_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram179_run box36647_2_gram179_left_eq box36647_2_gram179_right_eq box36647_2_gram180_checked box36647_2_gram181_checked

private def box36647_2_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram178_right.bind (run row36647Orientation.signs 8 0x85a9809586a4a96498549054405185a9a465a2654265956450626052))).map Grid.toRows)
private def box36647_2_gram182_run0 : Option (Grid 11) := box36647_2_gram182_run0Rows.map Grid.ofRows
private theorem box36647_2_gram182_run0_eq : (box36647_2_gram178_right.bind (run row36647Orientation.signs 8 0x85a9809586a4a96498549054405185a9a465a2654265956450626052)) = box36647_2_gram182_run0 := by decide +kernel

private def box36647_2_gram182_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram182_run0.bind (run row36647Orientation.signs 6 0x85a9809586a4a96498549054))).map Grid.toRows)
private def box36647_2_gram182_run8 : Option (Grid 11) := box36647_2_gram182_run8Rows.map Grid.ofRows
private theorem box36647_2_gram182_run8_eq : (box36647_2_gram182_run0.bind (run row36647Orientation.signs 6 0x85a9809586a4a96498549054)) = box36647_2_gram182_run8 := by decide +kernel

private theorem box36647_2_gram182_run : box36647_2_gram178_right.bind (run row36647Orientation.signs 14 0x85a9809586a4a96498549054405185a9a465a2654265956450626052) = box36647_2_gram182_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x85a9809586a4a96498549054405185a9a465a2654265956450626052 box36647_2_gram182_run0_eq (box36647_2_gram182_run8_eq)

private def box36647_2_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram182_run8 0 0 4 5 (1835086027362) false).map Grid.toRows)
private def box36647_2_gram182_left : Option (Grid 11) := box36647_2_gram182_leftRows.map Grid.ofRows
private theorem box36647_2_gram182_left_eq : splitChild? row36647Orientation.signs box36647_2_gram182_run8 0 0 4 5 (1835086027362) false = box36647_2_gram182_left := by decide +kernel

private def box36647_2_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram182_run8 0 0 4 5 (1835086027362) true).map Grid.toRows)
private def box36647_2_gram182_right : Option (Grid 11) := box36647_2_gram182_rightRows.map Grid.ofRows
private theorem box36647_2_gram182_right_eq : splitChild? row36647Orientation.signs box36647_2_gram182_run8 0 0 4 5 (1835086027362) true = box36647_2_gram182_right := by decide +kernel

private def box36647_2_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram182_left.bind (run row36647Orientation.signs 8 0x8240821082a940a84098809690862176908542656194a084985486549154815490548054a06250626052405242515041))).map Grid.toRows)
private def box36647_2_gram183_run0 : Option (Grid 11) := box36647_2_gram183_run0Rows.map Grid.ofRows
private theorem box36647_2_gram183_run0_eq : (box36647_2_gram182_left.bind (run row36647Orientation.signs 8 0x8240821082a940a84098809690862176908542656194a084985486549154815490548054a06250626052405242515041)) = box36647_2_gram183_run0 := by decide +kernel

private def box36647_2_gram183_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram183_run0.bind (run row36647Orientation.signs 8 0x8240821082a940a84098809690862176908542656194a0849854865491548154))).map Grid.toRows)
private def box36647_2_gram183_run8 : Option (Grid 11) := box36647_2_gram183_run8Rows.map Grid.ofRows
private theorem box36647_2_gram183_run8_eq : (box36647_2_gram183_run0.bind (run row36647Orientation.signs 8 0x8240821082a940a84098809690862176908542656194a0849854865491548154)) = box36647_2_gram183_run8 := by decide +kernel

private def box36647_2_gram183_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram183_run8.bind (run row36647Orientation.signs 8 0x8240821082a940a84098809690862176))).map Grid.toRows)
private def box36647_2_gram183_run16 : Option (Grid 11) := box36647_2_gram183_run16Rows.map Grid.ofRows
private theorem box36647_2_gram183_run16_eq : (box36647_2_gram183_run8.bind (run row36647Orientation.signs 8 0x8240821082a940a84098809690862176)) = box36647_2_gram183_run16 := by decide +kernel

private theorem box36647_2_gram183_run : box36647_2_gram182_left.bind (run row36647Orientation.signs 24 0x8240821082a940a84098809690862176908542656194a084985486549154815490548054a06250626052405242515041) = box36647_2_gram183_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x8240821082a940a84098809690862176908542656194a084985486549154815490548054a06250626052405242515041 box36647_2_gram183_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x8240821082a940a84098809690862176908542656194a0849854865491548154 box36647_2_gram183_run8_eq (box36647_2_gram183_run16_eq))

def box36647_2_gram183 : Tree 11 := .close 24 0x8240821082a940a84098809690862176908542656194a084985486549154815490548054a06250626052405242515041
private theorem box36647_2_gram183_checked : box36647_2_gram183.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram182_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram183_run (by decide +kernel)

private def box36647_2_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram182_right.bind (run row36647Orientation.signs 8 0x1052504240818120821082a981a94265915480545062605242515041))).map Grid.toRows)
private def box36647_2_gram184_run0 : Option (Grid 11) := box36647_2_gram184_run0Rows.map Grid.ofRows
private theorem box36647_2_gram184_run0_eq : (box36647_2_gram182_right.bind (run row36647Orientation.signs 8 0x1052504240818120821082a981a94265915480545062605242515041)) = box36647_2_gram184_run0 := by decide +kernel

private def box36647_2_gram184_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram184_run0.bind (run row36647Orientation.signs 6 0x1052504240818120821082a9))).map Grid.toRows)
private def box36647_2_gram184_run8 : Option (Grid 11) := box36647_2_gram184_run8Rows.map Grid.ofRows
private theorem box36647_2_gram184_run8_eq : (box36647_2_gram184_run0.bind (run row36647Orientation.signs 6 0x1052504240818120821082a9)) = box36647_2_gram184_run8 := by decide +kernel

private theorem box36647_2_gram184_run : box36647_2_gram182_right.bind (run row36647Orientation.signs 14 0x1052504240818120821082a981a94265915480545062605242515041) = box36647_2_gram184_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x1052504240818120821082a981a94265915480545062605242515041 box36647_2_gram184_run0_eq (box36647_2_gram184_run8_eq)

def box36647_2_gram184 : Tree 11 := .close 14 0x1052504240818120821082a981a94265915480545062605242515041
private theorem box36647_2_gram184_checked : box36647_2_gram184.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram182_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram184_run (by decide +kernel)

def box36647_2_gram182 : Tree 11 := .split 14 0x85a9809586a4a96498549054405185a9a465a2654265956450626052 4 5 (1835086027362) box36647_2_gram183 box36647_2_gram184
private theorem box36647_2_gram182_checked : box36647_2_gram182.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram178_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram182_run box36647_2_gram182_left_eq box36647_2_gram182_right_eq box36647_2_gram183_checked box36647_2_gram184_checked

def box36647_2_gram178 : Tree 11 := .split 6 0x85a682a68694a96498649564 5 6 (182595846254938) box36647_2_gram179 box36647_2_gram182
private theorem box36647_2_gram178_checked : box36647_2_gram178.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram177_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram178_run box36647_2_gram178_left_eq box36647_2_gram178_right_eq box36647_2_gram179_checked box36647_2_gram182_checked

private def box36647_2_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram177_right.bind (run row36647Orientation.signs 4 0x85a686a49864a465))).map Grid.toRows)
private def box36647_2_gram185_run0 : Option (Grid 11) := box36647_2_gram185_run0Rows.map Grid.ofRows
private theorem box36647_2_gram185_run0_eq : (box36647_2_gram177_right.bind (run row36647Orientation.signs 4 0x85a686a49864a465)) = box36647_2_gram185_run0 := by decide +kernel

private theorem box36647_2_gram185_run : box36647_2_gram177_right.bind (run row36647Orientation.signs 4 0x85a686a49864a465) = box36647_2_gram185_run0 :=
  box36647_2_gram185_run0_eq

private def box36647_2_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram185_run0 0 0 5 6 (182595846254938) false).map Grid.toRows)
private def box36647_2_gram185_left : Option (Grid 11) := box36647_2_gram185_leftRows.map Grid.ofRows
private theorem box36647_2_gram185_left_eq : splitChild? row36647Orientation.signs box36647_2_gram185_run0 0 0 5 6 (182595846254938) false = box36647_2_gram185_left := by decide +kernel

private def box36647_2_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram185_run0 0 0 5 6 (182595846254938) true).map Grid.toRows)
private def box36647_2_gram185_right : Option (Grid 11) := box36647_2_gram185_rightRows.map Grid.ofRows
private theorem box36647_2_gram185_right_eq : splitChild? row36647Orientation.signs box36647_2_gram185_run0 0 0 5 6 (182595846254938) true = box36647_2_gram185_right := by decide +kernel

private def box36647_2_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram185_left.bind (run row36647Orientation.signs 7 0x5062605285a9a964a46542659564))).map Grid.toRows)
private def box36647_2_gram186_run0 : Option (Grid 11) := box36647_2_gram186_run0Rows.map Grid.ofRows
private theorem box36647_2_gram186_run0_eq : (box36647_2_gram185_left.bind (run row36647Orientation.signs 7 0x5062605285a9a964a46542659564)) = box36647_2_gram186_run0 := by decide +kernel

private theorem box36647_2_gram186_run : box36647_2_gram185_left.bind (run row36647Orientation.signs 7 0x5062605285a9a964a46542659564) = box36647_2_gram186_run0 :=
  box36647_2_gram186_run0_eq

private def box36647_2_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram186_run0 0 0 4 5 (1835086027362) false).map Grid.toRows)
private def box36647_2_gram186_left : Option (Grid 11) := box36647_2_gram186_leftRows.map Grid.ofRows
private theorem box36647_2_gram186_left_eq : splitChild? row36647Orientation.signs box36647_2_gram186_run0 0 0 4 5 (1835086027362) false = box36647_2_gram186_left := by decide +kernel

private def box36647_2_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram186_run0 0 0 4 5 (1835086027362) true).map Grid.toRows)
private def box36647_2_gram186_right : Option (Grid 11) := box36647_2_gram186_rightRows.map Grid.ofRows
private theorem box36647_2_gram186_right_eq : splitChild? row36647Orientation.signs box36647_2_gram186_run0 0 0 4 5 (1835086027362) true = box36647_2_gram186_right := by decide +kernel

private def box36647_2_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram186_left.bind (run row36647Orientation.signs 8 0x609880969086908598548654905460524052504242515041))).map Grid.toRows)
private def box36647_2_gram187_run0 : Option (Grid 11) := box36647_2_gram187_run0Rows.map Grid.ofRows
private theorem box36647_2_gram187_run0_eq : (box36647_2_gram186_left.bind (run row36647Orientation.signs 8 0x609880969086908598548654905460524052504242515041)) = box36647_2_gram187_run0 := by decide +kernel

private def box36647_2_gram187_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram187_run0.bind (run row36647Orientation.signs 4 0x6098809690869085))).map Grid.toRows)
private def box36647_2_gram187_run8 : Option (Grid 11) := box36647_2_gram187_run8Rows.map Grid.ofRows
private theorem box36647_2_gram187_run8_eq : (box36647_2_gram187_run0.bind (run row36647Orientation.signs 4 0x6098809690869085)) = box36647_2_gram187_run8 := by decide +kernel

private theorem box36647_2_gram187_run : box36647_2_gram186_left.bind (run row36647Orientation.signs 12 0x609880969086908598548654905460524052504242515041) = box36647_2_gram187_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x609880969086908598548654905460524052504242515041 box36647_2_gram187_run0_eq (box36647_2_gram187_run8_eq)

def box36647_2_gram187 : Tree 11 := .close 12 0x609880969086908598548654905460524052504242515041
private theorem box36647_2_gram187_checked : box36647_2_gram187.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram186_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram187_run (by decide +kernel)

private def box36647_2_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram186_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_2_gram188_run0 : Option (Grid 11) := box36647_2_gram188_run0Rows.map Grid.ofRows
private theorem box36647_2_gram188_run0_eq : (box36647_2_gram186_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_2_gram188_run0 := by decide +kernel

private theorem box36647_2_gram188_run : box36647_2_gram186_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_2_gram188_run0 :=
  box36647_2_gram188_run0_eq

def box36647_2_gram188 : Tree 11 := .close 2 0x65424251
private theorem box36647_2_gram188_checked : box36647_2_gram188.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram186_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram188_run (by decide +kernel)

def box36647_2_gram186 : Tree 11 := .split 7 0x5062605285a9a964a46542659564 4 5 (1835086027362) box36647_2_gram187 box36647_2_gram188
private theorem box36647_2_gram186_checked : box36647_2_gram186.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram185_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram186_run box36647_2_gram186_left_eq box36647_2_gram186_right_eq box36647_2_gram187_checked box36647_2_gram188_checked

private def box36647_2_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram185_right.bind (run row36647Orientation.signs 8 0x8095985490545062605285a9a964985421a5a465a26542659564))).map Grid.toRows)
private def box36647_2_gram189_run0 : Option (Grid 11) := box36647_2_gram189_run0Rows.map Grid.ofRows
private theorem box36647_2_gram189_run0_eq : (box36647_2_gram185_right.bind (run row36647Orientation.signs 8 0x8095985490545062605285a9a964985421a5a465a26542659564)) = box36647_2_gram189_run0 := by decide +kernel

private def box36647_2_gram189_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram189_run0.bind (run row36647Orientation.signs 5 0x80959854905450626052))).map Grid.toRows)
private def box36647_2_gram189_run8 : Option (Grid 11) := box36647_2_gram189_run8Rows.map Grid.ofRows
private theorem box36647_2_gram189_run8_eq : (box36647_2_gram189_run0.bind (run row36647Orientation.signs 5 0x80959854905450626052)) = box36647_2_gram189_run8 := by decide +kernel

private theorem box36647_2_gram189_run : box36647_2_gram185_right.bind (run row36647Orientation.signs 13 0x8095985490545062605285a9a964985421a5a465a26542659564) = box36647_2_gram189_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x8095985490545062605285a9a964985421a5a465a26542659564 box36647_2_gram189_run0_eq (box36647_2_gram189_run8_eq)

private def box36647_2_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram189_run8 0 0 4 5 (1835086027362) false).map Grid.toRows)
private def box36647_2_gram189_left : Option (Grid 11) := box36647_2_gram189_leftRows.map Grid.ofRows
private theorem box36647_2_gram189_left_eq : splitChild? row36647Orientation.signs box36647_2_gram189_run8 0 0 4 5 (1835086027362) false = box36647_2_gram189_left := by decide +kernel

private def box36647_2_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram189_run8 0 0 4 5 (1835086027362) true).map Grid.toRows)
private def box36647_2_gram189_right : Option (Grid 11) := box36647_2_gram189_rightRows.map Grid.ofRows
private theorem box36647_2_gram189_right_eq : splitChild? row36647Orientation.signs box36647_2_gram189_run8 0 0 4 5 (1835086027362) true = box36647_2_gram189_right := by decide +kernel

private def box36647_2_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram189_left.bind (run row36647Orientation.signs 8 0x40a84098809690869085a065a0845084985486549054805450626052405242515041))).map Grid.toRows)
private def box36647_2_gram190_run0 : Option (Grid 11) := box36647_2_gram190_run0Rows.map Grid.ofRows
private theorem box36647_2_gram190_run0_eq : (box36647_2_gram189_left.bind (run row36647Orientation.signs 8 0x40a84098809690869085a065a0845084985486549054805450626052405242515041)) = box36647_2_gram190_run0 := by decide +kernel

private def box36647_2_gram190_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram190_run0.bind (run row36647Orientation.signs 8 0x40a84098809690869085a065a08450849854))).map Grid.toRows)
private def box36647_2_gram190_run8 : Option (Grid 11) := box36647_2_gram190_run8Rows.map Grid.ofRows
private theorem box36647_2_gram190_run8_eq : (box36647_2_gram190_run0.bind (run row36647Orientation.signs 8 0x40a84098809690869085a065a08450849854)) = box36647_2_gram190_run8 := by decide +kernel

private def box36647_2_gram190_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram190_run8.bind (run row36647Orientation.signs 1 0x40a8))).map Grid.toRows)
private def box36647_2_gram190_run16 : Option (Grid 11) := box36647_2_gram190_run16Rows.map Grid.ofRows
private theorem box36647_2_gram190_run16_eq : (box36647_2_gram190_run8.bind (run row36647Orientation.signs 1 0x40a8)) = box36647_2_gram190_run16 := by decide +kernel

private theorem box36647_2_gram190_run : box36647_2_gram189_left.bind (run row36647Orientation.signs 17 0x40a84098809690869085a065a0845084985486549054805450626052405242515041) = box36647_2_gram190_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x40a84098809690869085a065a0845084985486549054805450626052405242515041 box36647_2_gram190_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x40a84098809690869085a065a08450849854 box36647_2_gram190_run8_eq (box36647_2_gram190_run16_eq))

def box36647_2_gram190 : Tree 11 := .close 17 0x40a84098809690869085a065a0845084985486549054805450626052405242515041
private theorem box36647_2_gram190_checked : box36647_2_gram190.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram189_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram190_run (by decide +kernel)

private def box36647_2_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram189_right.bind (run row36647Orientation.signs 4 0x6254546265424251))).map Grid.toRows)
private def box36647_2_gram191_run0 : Option (Grid 11) := box36647_2_gram191_run0Rows.map Grid.ofRows
private theorem box36647_2_gram191_run0_eq : (box36647_2_gram189_right.bind (run row36647Orientation.signs 4 0x6254546265424251)) = box36647_2_gram191_run0 := by decide +kernel

private theorem box36647_2_gram191_run : box36647_2_gram189_right.bind (run row36647Orientation.signs 4 0x6254546265424251) = box36647_2_gram191_run0 :=
  box36647_2_gram191_run0_eq

def box36647_2_gram191 : Tree 11 := .close 4 0x6254546265424251
private theorem box36647_2_gram191_checked : box36647_2_gram191.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram189_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram191_run (by decide +kernel)

def box36647_2_gram189 : Tree 11 := .split 13 0x8095985490545062605285a9a964985421a5a465a26542659564 4 5 (1835086027362) box36647_2_gram190 box36647_2_gram191
private theorem box36647_2_gram189_checked : box36647_2_gram189.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram185_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram189_run box36647_2_gram189_left_eq box36647_2_gram189_right_eq box36647_2_gram190_checked box36647_2_gram191_checked

def box36647_2_gram185 : Tree 11 := .split 4 0x85a686a49864a465 5 6 (182595846254938) box36647_2_gram186 box36647_2_gram189
private theorem box36647_2_gram185_checked : box36647_2_gram185.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram177_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram185_run box36647_2_gram185_left_eq box36647_2_gram185_right_eq box36647_2_gram186_checked box36647_2_gram189_checked

def box36647_2_gram177 : Tree 11 := .split 2 0x42a6a465 4 6 (-156772880508143) box36647_2_gram178 box36647_2_gram185
private theorem box36647_2_gram177_checked : box36647_2_gram177.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram167_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram177_run box36647_2_gram177_left_eq box36647_2_gram177_right_eq box36647_2_gram178_checked box36647_2_gram185_checked

def box36647_2_gram167 : Tree 11 := .split 5 0x904140519154a4515041 4 6 (-169684363381541) box36647_2_gram168 box36647_2_gram177
private theorem box36647_2_gram167_checked : box36647_2_gram167.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram166_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram167_run box36647_2_gram167_left_eq box36647_2_gram167_right_eq box36647_2_gram168_checked box36647_2_gram177_checked

private def box36647_2_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram166_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_2_gram192_run0 : Option (Grid 11) := box36647_2_gram192_run0Rows.map Grid.ofRows
private theorem box36647_2_gram192_run0_eq : (box36647_2_gram166_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_2_gram192_run0 := by decide +kernel

private theorem box36647_2_gram192_run : box36647_2_gram166_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_2_gram192_run0 :=
  box36647_2_gram192_run0_eq

private def box36647_2_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram192_run0 0 0 4 6 (-169684363381541) false).map Grid.toRows)
private def box36647_2_gram192_left : Option (Grid 11) := box36647_2_gram192_leftRows.map Grid.ofRows
private theorem box36647_2_gram192_left_eq : splitChild? row36647Orientation.signs box36647_2_gram192_run0 0 0 4 6 (-169684363381541) false = box36647_2_gram192_left := by decide +kernel

private def box36647_2_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram192_run0 0 0 4 6 (-169684363381541) true).map Grid.toRows)
private def box36647_2_gram192_right : Option (Grid 11) := box36647_2_gram192_rightRows.map Grid.ofRows
private theorem box36647_2_gram192_right_eq : splitChild? row36647Orientation.signs box36647_2_gram192_run0 0 0 4 6 (-169684363381541) true = box36647_2_gram192_right := by decide +kernel

private def box36647_2_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram192_left.bind (run row36647Orientation.signs 8 0x429692549562429692549562429692549562429692549562429692549562429692549562429692544296925442969254429692a1a964915485a682a6a49686949564))).map Grid.toRows)
private def box36647_2_gram193_run0 : Option (Grid 11) := box36647_2_gram193_run0Rows.map Grid.ofRows
private theorem box36647_2_gram193_run0_eq : (box36647_2_gram192_left.bind (run row36647Orientation.signs 8 0x429692549562429692549562429692549562429692549562429692549562429692549562429692544296925442969254429692a1a964915485a682a6a49686949564)) = box36647_2_gram193_run0 := by decide +kernel

private def box36647_2_gram193_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram193_run0.bind (run row36647Orientation.signs 8 0x4296925495624296925495624296925495624296925495624296925495624296925495624296925442969254429692544296))).map Grid.toRows)
private def box36647_2_gram193_run8 : Option (Grid 11) := box36647_2_gram193_run8Rows.map Grid.ofRows
private theorem box36647_2_gram193_run8_eq : (box36647_2_gram193_run0.bind (run row36647Orientation.signs 8 0x4296925495624296925495624296925495624296925495624296925495624296925495624296925442969254429692544296)) = box36647_2_gram193_run8 := by decide +kernel

private def box36647_2_gram193_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram193_run8.bind (run row36647Orientation.signs 8 0x42969254956242969254956242969254956242969254956242969254956242969254))).map Grid.toRows)
private def box36647_2_gram193_run16 : Option (Grid 11) := box36647_2_gram193_run16Rows.map Grid.ofRows
private theorem box36647_2_gram193_run16_eq : (box36647_2_gram193_run8.bind (run row36647Orientation.signs 8 0x42969254956242969254956242969254956242969254956242969254956242969254)) = box36647_2_gram193_run16 := by decide +kernel

private def box36647_2_gram193_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram193_run16.bind (run row36647Orientation.signs 8 0x429692549562429692549562429692549562))).map Grid.toRows)
private def box36647_2_gram193_run24 : Option (Grid 11) := box36647_2_gram193_run24Rows.map Grid.ofRows
private theorem box36647_2_gram193_run24_eq : (box36647_2_gram193_run16.bind (run row36647Orientation.signs 8 0x429692549562429692549562429692549562)) = box36647_2_gram193_run24 := by decide +kernel

private def box36647_2_gram193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram193_run24.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_2_gram193_run32 : Option (Grid 11) := box36647_2_gram193_run32Rows.map Grid.ofRows
private theorem box36647_2_gram193_run32_eq : (box36647_2_gram193_run24.bind (run row36647Orientation.signs 1 0x4296)) = box36647_2_gram193_run32 := by decide +kernel

private theorem box36647_2_gram193_run : box36647_2_gram192_left.bind (run row36647Orientation.signs 33 0x429692549562429692549562429692549562429692549562429692549562429692549562429692544296925442969254429692a1a964915485a682a6a49686949564) = box36647_2_gram193_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x429692549562429692549562429692549562429692549562429692549562429692549562429692544296925442969254429692a1a964915485a682a6a49686949564 box36647_2_gram193_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x4296925495624296925495624296925495624296925495624296925495624296925495624296925442969254429692544296 box36647_2_gram193_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x42969254956242969254956242969254956242969254956242969254956242969254 box36647_2_gram193_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x429692549562429692549562429692549562 box36647_2_gram193_run24_eq (box36647_2_gram193_run32_eq))))

private def box36647_2_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram193_run32 0 0 4 5 (27658051774158) false).map Grid.toRows)
private def box36647_2_gram193_left : Option (Grid 11) := box36647_2_gram193_leftRows.map Grid.ofRows
private theorem box36647_2_gram193_left_eq : splitChild? row36647Orientation.signs box36647_2_gram193_run32 0 0 4 5 (27658051774158) false = box36647_2_gram193_left := by decide +kernel

private def box36647_2_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram193_run32 0 0 4 5 (27658051774158) true).map Grid.toRows)
private def box36647_2_gram193_right : Option (Grid 11) := box36647_2_gram193_rightRows.map Grid.ofRows
private theorem box36647_2_gram193_right_eq : splitChild? row36647Orientation.signs box36647_2_gram193_run32 0 0 4 5 (27658051774158) true = box36647_2_gram193_right := by decide +kernel

private def box36647_2_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram193_left.bind (run row36647Orientation.signs 8 0x40824052408180418120821082a942965084985492548054a96140518041502185a98195915421549562615221949854925491549562a96185a9429661949254915495626152a9614296619421949854925491549562429692549562429692549562425121949254956242514296219492549154956242514296219492549154956242969254956242514051))).map Grid.toRows)
private def box36647_2_gram194_run0 : Option (Grid 11) := box36647_2_gram194_run0Rows.map Grid.ofRows
private theorem box36647_2_gram194_run0_eq : (box36647_2_gram193_left.bind (run row36647Orientation.signs 8 0x40824052408180418120821082a942965084985492548054a96140518041502185a98195915421549562615221949854925491549562a96185a9429661949254915495626152a9614296619421949854925491549562429692549562429692549562425121949254956242514296219492549154956242514296219492549154956242969254956242514051)) = box36647_2_gram194_run0 := by decide +kernel

private def box36647_2_gram194_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram194_run0.bind (run row36647Orientation.signs 8 0x40824052408180418120821082a942965084985492548054a96140518041502185a98195915421549562615221949854925491549562a96185a9429661949254915495626152a96142966194219498549254915495624296925495624296925495624251219492549562425142962194925491549562425142962194))).map Grid.toRows)
private def box36647_2_gram194_run8 : Option (Grid 11) := box36647_2_gram194_run8Rows.map Grid.ofRows
private theorem box36647_2_gram194_run8_eq : (box36647_2_gram194_run0.bind (run row36647Orientation.signs 8 0x40824052408180418120821082a942965084985492548054a96140518041502185a98195915421549562615221949854925491549562a96185a9429661949254915495626152a96142966194219498549254915495624296925495624296925495624251219492549562425142962194925491549562425142962194)) = box36647_2_gram194_run8 := by decide +kernel

private def box36647_2_gram194_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram194_run8.bind (run row36647Orientation.signs 8 0x40824052408180418120821082a942965084985492548054a96140518041502185a98195915421549562615221949854925491549562a96185a9429661949254915495626152a961429661942194985492549154956242969254956242969254956242512194925495624251))).map Grid.toRows)
private def box36647_2_gram194_run16 : Option (Grid 11) := box36647_2_gram194_run16Rows.map Grid.ofRows
private theorem box36647_2_gram194_run16_eq : (box36647_2_gram194_run8.bind (run row36647Orientation.signs 8 0x40824052408180418120821082a942965084985492548054a96140518041502185a98195915421549562615221949854925491549562a96185a9429661949254915495626152a961429661942194985492549154956242969254956242969254956242512194925495624251)) = box36647_2_gram194_run16 := by decide +kernel

private def box36647_2_gram194_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram194_run16.bind (run row36647Orientation.signs 8 0x40824052408180418120821082a942965084985492548054a96140518041502185a98195915421549562615221949854925491549562a96185a9429661949254915495626152a9614296619421949854925491549562429692549562))).map Grid.toRows)
private def box36647_2_gram194_run24 : Option (Grid 11) := box36647_2_gram194_run24Rows.map Grid.ofRows
private theorem box36647_2_gram194_run24_eq : (box36647_2_gram194_run16.bind (run row36647Orientation.signs 8 0x40824052408180418120821082a942965084985492548054a96140518041502185a98195915421549562615221949854925491549562a96185a9429661949254915495626152a9614296619421949854925491549562429692549562)) = box36647_2_gram194_run24 := by decide +kernel

private def box36647_2_gram194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram194_run24.bind (run row36647Orientation.signs 8 0x40824052408180418120821082a942965084985492548054a96140518041502185a98195915421549562615221949854925491549562a96185a9429661949254915495626152a96142966194))).map Grid.toRows)
private def box36647_2_gram194_run32 : Option (Grid 11) := box36647_2_gram194_run32Rows.map Grid.ofRows
private theorem box36647_2_gram194_run32_eq : (box36647_2_gram194_run24.bind (run row36647Orientation.signs 8 0x40824052408180418120821082a942965084985492548054a96140518041502185a98195915421549562615221949854925491549562a96185a9429661949254915495626152a96142966194)) = box36647_2_gram194_run32 := by decide +kernel

private def box36647_2_gram194_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram194_run32.bind (run row36647Orientation.signs 8 0x40824052408180418120821082a942965084985492548054a96140518041502185a98195915421549562615221949854925491549562a96185a94296))).map Grid.toRows)
private def box36647_2_gram194_run40 : Option (Grid 11) := box36647_2_gram194_run40Rows.map Grid.ofRows
private theorem box36647_2_gram194_run40_eq : (box36647_2_gram194_run32.bind (run row36647Orientation.signs 8 0x40824052408180418120821082a942965084985492548054a96140518041502185a98195915421549562615221949854925491549562a96185a94296)) = box36647_2_gram194_run40 := by decide +kernel

private def box36647_2_gram194_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram194_run40.bind (run row36647Orientation.signs 8 0x40824052408180418120821082a942965084985492548054a96140518041502185a981959154215495626152))).map Grid.toRows)
private def box36647_2_gram194_run48 : Option (Grid 11) := box36647_2_gram194_run48Rows.map Grid.ofRows
private theorem box36647_2_gram194_run48_eq : (box36647_2_gram194_run40.bind (run row36647Orientation.signs 8 0x40824052408180418120821082a942965084985492548054a96140518041502185a981959154215495626152)) = box36647_2_gram194_run48 := by decide +kernel

private def box36647_2_gram194_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram194_run48.bind (run row36647Orientation.signs 8 0x40824052408180418120821082a942965084985492548054a9614051))).map Grid.toRows)
private def box36647_2_gram194_run56 : Option (Grid 11) := box36647_2_gram194_run56Rows.map Grid.ofRows
private theorem box36647_2_gram194_run56_eq : (box36647_2_gram194_run48.bind (run row36647Orientation.signs 8 0x40824052408180418120821082a942965084985492548054a9614051)) = box36647_2_gram194_run56 := by decide +kernel

private def box36647_2_gram194_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram194_run56.bind (run row36647Orientation.signs 6 0x408240524081804181208210))).map Grid.toRows)
private def box36647_2_gram194_run64 : Option (Grid 11) := box36647_2_gram194_run64Rows.map Grid.ofRows
private theorem box36647_2_gram194_run64_eq : (box36647_2_gram194_run56.bind (run row36647Orientation.signs 6 0x408240524081804181208210)) = box36647_2_gram194_run64 := by decide +kernel

private theorem box36647_2_gram194_run : box36647_2_gram193_left.bind (run row36647Orientation.signs 70 0x40824052408180418120821082a942965084985492548054a96140518041502185a98195915421549562615221949854925491549562a96185a9429661949254915495626152a9614296619421949854925491549562429692549562429692549562425121949254956242514296219492549154956242514296219492549154956242969254956242514051) = box36647_2_gram194_run64 :=
  run_from_eq row36647Orientation.signs 8 62 0x40824052408180418120821082a942965084985492548054a96140518041502185a98195915421549562615221949854925491549562a96185a9429661949254915495626152a9614296619421949854925491549562429692549562429692549562425121949254956242514296219492549154956242514296219492549154956242969254956242514051 box36647_2_gram194_run0_eq (run_from_eq row36647Orientation.signs 8 54 0x40824052408180418120821082a942965084985492548054a96140518041502185a98195915421549562615221949854925491549562a96185a9429661949254915495626152a96142966194219498549254915495624296925495624296925495624251219492549562425142962194925491549562425142962194 box36647_2_gram194_run8_eq (run_from_eq row36647Orientation.signs 8 46 0x40824052408180418120821082a942965084985492548054a96140518041502185a98195915421549562615221949854925491549562a96185a9429661949254915495626152a961429661942194985492549154956242969254956242969254956242512194925495624251 box36647_2_gram194_run16_eq (run_from_eq row36647Orientation.signs 8 38 0x40824052408180418120821082a942965084985492548054a96140518041502185a98195915421549562615221949854925491549562a96185a9429661949254915495626152a9614296619421949854925491549562429692549562 box36647_2_gram194_run24_eq (run_from_eq row36647Orientation.signs 8 30 0x40824052408180418120821082a942965084985492548054a96140518041502185a98195915421549562615221949854925491549562a96185a9429661949254915495626152a96142966194 box36647_2_gram194_run32_eq (run_from_eq row36647Orientation.signs 8 22 0x40824052408180418120821082a942965084985492548054a96140518041502185a98195915421549562615221949854925491549562a96185a94296 box36647_2_gram194_run40_eq (run_from_eq row36647Orientation.signs 8 14 0x40824052408180418120821082a942965084985492548054a96140518041502185a981959154215495626152 box36647_2_gram194_run48_eq (run_from_eq row36647Orientation.signs 8 6 0x40824052408180418120821082a942965084985492548054a9614051 box36647_2_gram194_run56_eq (box36647_2_gram194_run64_eq))))))))

def box36647_2_gram194 : Tree 11 := .close 70 0x40824052408180418120821082a942965084985492548054a96140518041502185a98195915421549562615221949854925491549562a96185a9429661949254915495626152a9614296619421949854925491549562429692549562429692549562425121949254956242514296219492549154956242514296219492549154956242969254956242514051
private theorem box36647_2_gram194_checked : box36647_2_gram194.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram193_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram194_run (by decide +kernel)

private def box36647_2_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram193_right.bind (run row36647Orientation.signs 8 0x40a8a495a0958095409590855084985490548054956240529542a96140518041a021502185a981a94296619498549254915421549562a0626152a9429542425121a94296925491549562a452a961904142966194925491546154956242514051))).map Grid.toRows)
private def box36647_2_gram195_run0 : Option (Grid 11) := box36647_2_gram195_run0Rows.map Grid.ofRows
private theorem box36647_2_gram195_run0_eq : (box36647_2_gram193_right.bind (run row36647Orientation.signs 8 0x40a8a495a0958095409590855084985490548054956240529542a96140518041a021502185a981a94296619498549254915421549562a0626152a9429542425121a94296925491549562a452a961904142966194925491546154956242514051)) = box36647_2_gram195_run0 := by decide +kernel

private def box36647_2_gram195_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram195_run0.bind (run row36647Orientation.signs 8 0x40a8a495a0958095409590855084985490548054956240529542a96140518041a021502185a981a94296619498549254915421549562a0626152a9429542425121a94296925491549562a452a9619041))).map Grid.toRows)
private def box36647_2_gram195_run8 : Option (Grid 11) := box36647_2_gram195_run8Rows.map Grid.ofRows
private theorem box36647_2_gram195_run8_eq : (box36647_2_gram195_run0.bind (run row36647Orientation.signs 8 0x40a8a495a0958095409590855084985490548054956240529542a96140518041a021502185a981a94296619498549254915421549562a0626152a9429542425121a94296925491549562a452a9619041)) = box36647_2_gram195_run8 := by decide +kernel

private def box36647_2_gram195_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram195_run8.bind (run row36647Orientation.signs 8 0x40a8a495a0958095409590855084985490548054956240529542a96140518041a021502185a981a94296619498549254915421549562a0626152a94295424251))).map Grid.toRows)
private def box36647_2_gram195_run16 : Option (Grid 11) := box36647_2_gram195_run16Rows.map Grid.ofRows
private theorem box36647_2_gram195_run16_eq : (box36647_2_gram195_run8.bind (run row36647Orientation.signs 8 0x40a8a495a0958095409590855084985490548054956240529542a96140518041a021502185a981a94296619498549254915421549562a0626152a94295424251)) = box36647_2_gram195_run16 := by decide +kernel

private def box36647_2_gram195_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram195_run16.bind (run row36647Orientation.signs 8 0x40a8a495a0958095409590855084985490548054956240529542a96140518041a021502185a981a94296619498549254))).map Grid.toRows)
private def box36647_2_gram195_run24 : Option (Grid 11) := box36647_2_gram195_run24Rows.map Grid.ofRows
private theorem box36647_2_gram195_run24_eq : (box36647_2_gram195_run16.bind (run row36647Orientation.signs 8 0x40a8a495a0958095409590855084985490548054956240529542a96140518041a021502185a981a94296619498549254)) = box36647_2_gram195_run24 := by decide +kernel

private def box36647_2_gram195_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram195_run24.bind (run row36647Orientation.signs 8 0x40a8a495a0958095409590855084985490548054956240529542a96140518041))).map Grid.toRows)
private def box36647_2_gram195_run32 : Option (Grid 11) := box36647_2_gram195_run32Rows.map Grid.ofRows
private theorem box36647_2_gram195_run32_eq : (box36647_2_gram195_run24.bind (run row36647Orientation.signs 8 0x40a8a495a0958095409590855084985490548054956240529542a96140518041)) = box36647_2_gram195_run32 := by decide +kernel

private def box36647_2_gram195_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram195_run32.bind (run row36647Orientation.signs 8 0x40a8a495a09580954095908550849854))).map Grid.toRows)
private def box36647_2_gram195_run40 : Option (Grid 11) := box36647_2_gram195_run40Rows.map Grid.ofRows
private theorem box36647_2_gram195_run40_eq : (box36647_2_gram195_run32.bind (run row36647Orientation.signs 8 0x40a8a495a09580954095908550849854)) = box36647_2_gram195_run40 := by decide +kernel

private theorem box36647_2_gram195_run : box36647_2_gram193_right.bind (run row36647Orientation.signs 48 0x40a8a495a0958095409590855084985490548054956240529542a96140518041a021502185a981a94296619498549254915421549562a0626152a9429542425121a94296925491549562a452a961904142966194925491546154956242514051) = box36647_2_gram195_run40 :=
  run_from_eq row36647Orientation.signs 8 40 0x40a8a495a0958095409590855084985490548054956240529542a96140518041a021502185a981a94296619498549254915421549562a0626152a9429542425121a94296925491549562a452a961904142966194925491546154956242514051 box36647_2_gram195_run0_eq (run_from_eq row36647Orientation.signs 8 32 0x40a8a495a0958095409590855084985490548054956240529542a96140518041a021502185a981a94296619498549254915421549562a0626152a9429542425121a94296925491549562a452a9619041 box36647_2_gram195_run8_eq (run_from_eq row36647Orientation.signs 8 24 0x40a8a495a0958095409590855084985490548054956240529542a96140518041a021502185a981a94296619498549254915421549562a0626152a94295424251 box36647_2_gram195_run16_eq (run_from_eq row36647Orientation.signs 8 16 0x40a8a495a0958095409590855084985490548054956240529542a96140518041a021502185a981a94296619498549254 box36647_2_gram195_run24_eq (run_from_eq row36647Orientation.signs 8 8 0x40a8a495a0958095409590855084985490548054956240529542a96140518041 box36647_2_gram195_run32_eq (box36647_2_gram195_run40_eq)))))

def box36647_2_gram195 : Tree 11 := .close 48 0x40a8a495a0958095409590855084985490548054956240529542a96140518041a021502185a981a94296619498549254915421549562a0626152a9429542425121a94296925491549562a452a961904142966194925491546154956242514051
private theorem box36647_2_gram195_checked : box36647_2_gram195.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram193_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram195_run (by decide +kernel)

def box36647_2_gram193 : Tree 11 := .split 33 0x429692549562429692549562429692549562429692549562429692549562429692549562429692544296925442969254429692a1a964915485a682a6a49686949564 4 5 (27658051774158) box36647_2_gram194 box36647_2_gram195
private theorem box36647_2_gram193_checked : box36647_2_gram193.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram192_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram193_run box36647_2_gram193_left_eq box36647_2_gram193_right_eq box36647_2_gram194_checked box36647_2_gram195_checked

private def box36647_2_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram192_right.bind (run row36647Orientation.signs 2 0xa9649564))).map Grid.toRows)
private def box36647_2_gram196_run0 : Option (Grid 11) := box36647_2_gram196_run0Rows.map Grid.ofRows
private theorem box36647_2_gram196_run0_eq : (box36647_2_gram192_right.bind (run row36647Orientation.signs 2 0xa9649564)) = box36647_2_gram196_run0 := by decide +kernel

private theorem box36647_2_gram196_run : box36647_2_gram192_right.bind (run row36647Orientation.signs 2 0xa9649564) = box36647_2_gram196_run0 :=
  box36647_2_gram196_run0_eq

private def box36647_2_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram196_run0 0 0 4 5 (27658051774158) false).map Grid.toRows)
private def box36647_2_gram196_left : Option (Grid 11) := box36647_2_gram196_leftRows.map Grid.ofRows
private theorem box36647_2_gram196_left_eq : splitChild? row36647Orientation.signs box36647_2_gram196_run0 0 0 4 5 (27658051774158) false = box36647_2_gram196_left := by decide +kernel

private def box36647_2_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram196_run0 0 0 4 5 (27658051774158) true).map Grid.toRows)
private def box36647_2_gram196_right : Option (Grid 11) := box36647_2_gram196_rightRows.map Grid.ofRows
private theorem box36647_2_gram196_right_eq : splitChild? row36647Orientation.signs box36647_2_gram196_run0 0 0 4 5 (27658051774158) true = box36647_2_gram196_right := by decide +kernel

private def box36647_2_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram196_left.bind (run row36647Orientation.signs 8 0x52414296216561949264915495626452654242514296219492649254429692544251429692a1a96495649154a451))).map Grid.toRows)
private def box36647_2_gram197_run0 : Option (Grid 11) := box36647_2_gram197_run0Rows.map Grid.ofRows
private theorem box36647_2_gram197_run0_eq : (box36647_2_gram196_left.bind (run row36647Orientation.signs 8 0x52414296216561949264915495626452654242514296219492649254429692544251429692a1a96495649154a451)) = box36647_2_gram197_run0 := by decide +kernel

private def box36647_2_gram197_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram197_run0.bind (run row36647Orientation.signs 8 0x524142962165619492649154956264526542425142962194926492544296))).map Grid.toRows)
private def box36647_2_gram197_run8 : Option (Grid 11) := box36647_2_gram197_run8Rows.map Grid.ofRows
private theorem box36647_2_gram197_run8_eq : (box36647_2_gram197_run0.bind (run row36647Orientation.signs 8 0x524142962165619492649154956264526542425142962194926492544296)) = box36647_2_gram197_run8 := by decide +kernel

private def box36647_2_gram197_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram197_run8.bind (run row36647Orientation.signs 7 0x5241429621656194926491549562))).map Grid.toRows)
private def box36647_2_gram197_run16 : Option (Grid 11) := box36647_2_gram197_run16Rows.map Grid.ofRows
private theorem box36647_2_gram197_run16_eq : (box36647_2_gram197_run8.bind (run row36647Orientation.signs 7 0x5241429621656194926491549562)) = box36647_2_gram197_run16 := by decide +kernel

private theorem box36647_2_gram197_run : box36647_2_gram196_left.bind (run row36647Orientation.signs 23 0x52414296216561949264915495626452654242514296219492649254429692544251429692a1a96495649154a451) = box36647_2_gram197_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x52414296216561949264915495626452654242514296219492649254429692544251429692a1a96495649154a451 box36647_2_gram197_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x524142962165619492649154956264526542425142962194926492544296 box36647_2_gram197_run8_eq (box36647_2_gram197_run16_eq))

def box36647_2_gram197 : Tree 11 := .close 23 0x52414296216561949264915495626452654242514296219492649254429692544251429692a1a96495649154a451
private theorem box36647_2_gram197_checked : box36647_2_gram197.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram196_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram197_run (by decide +kernel)

private def box36647_2_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram196_right.bind (run row36647Orientation.signs 8 0x429692646452425142969254429692a195649154))).map Grid.toRows)
private def box36647_2_gram198_run0 : Option (Grid 11) := box36647_2_gram198_run0Rows.map Grid.ofRows
private theorem box36647_2_gram198_run0_eq : (box36647_2_gram196_right.bind (run row36647Orientation.signs 8 0x429692646452425142969254429692a195649154)) = box36647_2_gram198_run0 := by decide +kernel

private def box36647_2_gram198_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram198_run0.bind (run row36647Orientation.signs 2 0x42969264))).map Grid.toRows)
private def box36647_2_gram198_run8 : Option (Grid 11) := box36647_2_gram198_run8Rows.map Grid.ofRows
private theorem box36647_2_gram198_run8_eq : (box36647_2_gram198_run0.bind (run row36647Orientation.signs 2 0x42969264)) = box36647_2_gram198_run8 := by decide +kernel

private theorem box36647_2_gram198_run : box36647_2_gram196_right.bind (run row36647Orientation.signs 10 0x429692646452425142969254429692a195649154) = box36647_2_gram198_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x429692646452425142969254429692a195649154 box36647_2_gram198_run0_eq (box36647_2_gram198_run8_eq)

def box36647_2_gram198 : Tree 11 := .close 10 0x429692646452425142969254429692a195649154
private theorem box36647_2_gram198_checked : box36647_2_gram198.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram196_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram198_run (by decide +kernel)

def box36647_2_gram196 : Tree 11 := .split 2 0xa9649564 4 5 (27658051774158) box36647_2_gram197 box36647_2_gram198
private theorem box36647_2_gram196_checked : box36647_2_gram196.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram192_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram196_run box36647_2_gram196_left_eq box36647_2_gram196_right_eq box36647_2_gram197_checked box36647_2_gram198_checked

def box36647_2_gram192 : Tree 11 := .split 1 0x4251 4 6 (-169684363381541) box36647_2_gram193 box36647_2_gram196
private theorem box36647_2_gram192_checked : box36647_2_gram192.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram166_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram192_run box36647_2_gram192_left_eq box36647_2_gram192_right_eq box36647_2_gram193_checked box36647_2_gram196_checked

def box36647_2_gram166 : Tree 11 := .split 5 0x927676a5a75221a5a265 4 5 (14746568900760) box36647_2_gram167 box36647_2_gram192
theorem box36647_2_gram166_checked : box36647_2_gram166.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram140_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram166_run box36647_2_gram166_left_eq box36647_2_gram166_right_eq box36647_2_gram167_checked box36647_2_gram192_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
