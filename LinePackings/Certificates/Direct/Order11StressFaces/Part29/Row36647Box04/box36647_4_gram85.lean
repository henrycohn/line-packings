module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.Bounds

/-! # Gram checks for row 36647 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_4_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram84_left.bind (run row36647Orientation.signs 2 0x21a5a265))).map Grid.toRows)
private def box36647_4_gram85_run0 : Option (Grid 11) := box36647_4_gram85_run0Rows.map Grid.ofRows
private theorem box36647_4_gram85_run0_eq : (box36647_4_gram84_left.bind (run row36647Orientation.signs 2 0x21a5a265)) = box36647_4_gram85_run0 := by decide +kernel

private theorem box36647_4_gram85_run : box36647_4_gram84_left.bind (run row36647Orientation.signs 2 0x21a5a265) = box36647_4_gram85_run0 :=
  box36647_4_gram85_run0_eq

private def box36647_4_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram85_run0 0 0 4 5 (16944069611682) false).map Grid.toRows)
private def box36647_4_gram85_left : Option (Grid 11) := box36647_4_gram85_leftRows.map Grid.ofRows
private theorem box36647_4_gram85_left_eq : splitChild? row36647Orientation.signs box36647_4_gram85_run0 0 0 4 5 (16944069611682) false = box36647_4_gram85_left := by decide +kernel

private def box36647_4_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram85_run0 0 0 4 5 (16944069611682) true).map Grid.toRows)
private def box36647_4_gram85_right : Option (Grid 11) := box36647_4_gram85_rightRows.map Grid.ofRows
private theorem box36647_4_gram85_right_eq : splitChild? row36647Orientation.signs box36647_4_gram85_run0 0 0 4 5 (16944069611682) true = box36647_4_gram85_right := by decide +kernel

private def box36647_4_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram85_left.bind (run row36647Orientation.signs 6 0x615242a621a661949154a451))).map Grid.toRows)
private def box36647_4_gram86_run0 : Option (Grid 11) := box36647_4_gram86_run0Rows.map Grid.ofRows
private theorem box36647_4_gram86_run0_eq : (box36647_4_gram85_left.bind (run row36647Orientation.signs 6 0x615242a621a661949154a451)) = box36647_4_gram86_run0 := by decide +kernel

private theorem box36647_4_gram86_run : box36647_4_gram85_left.bind (run row36647Orientation.signs 6 0x615242a621a661949154a451) = box36647_4_gram86_run0 :=
  box36647_4_gram86_run0_eq

private def box36647_4_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram86_run0 0 0 4 6 (-170735203596236) false).map Grid.toRows)
private def box36647_4_gram86_left : Option (Grid 11) := box36647_4_gram86_leftRows.map Grid.ofRows
private theorem box36647_4_gram86_left_eq : splitChild? row36647Orientation.signs box36647_4_gram86_run0 0 0 4 6 (-170735203596236) false = box36647_4_gram86_left := by decide +kernel

private def box36647_4_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram86_run0 0 0 4 6 (-170735203596236) true).map Grid.toRows)
private def box36647_4_gram86_right : Option (Grid 11) := box36647_4_gram86_rightRows.map Grid.ofRows
private theorem box36647_4_gram86_right_eq : splitChild? row36647Orientation.signs box36647_4_gram86_run0 0 0 4 6 (-170735203596236) true = box36647_4_gram86_right := by decide +kernel

private def box36647_4_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram86_left.bind (run row36647Orientation.signs 5 0x21a66194915486949564))).map Grid.toRows)
private def box36647_4_gram87_run0 : Option (Grid 11) := box36647_4_gram87_run0Rows.map Grid.ofRows
private theorem box36647_4_gram87_run0_eq : (box36647_4_gram86_left.bind (run row36647Orientation.signs 5 0x21a66194915486949564)) = box36647_4_gram87_run0 := by decide +kernel

private theorem box36647_4_gram87_run : box36647_4_gram86_left.bind (run row36647Orientation.signs 5 0x21a66194915486949564) = box36647_4_gram87_run0 :=
  box36647_4_gram87_run0_eq

private def box36647_4_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram87_run0 0 0 5 6 (119471492268051) false).map Grid.toRows)
private def box36647_4_gram87_left : Option (Grid 11) := box36647_4_gram87_leftRows.map Grid.ofRows
private theorem box36647_4_gram87_left_eq : splitChild? row36647Orientation.signs box36647_4_gram87_run0 0 0 5 6 (119471492268051) false = box36647_4_gram87_left := by decide +kernel

private def box36647_4_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram87_run0 0 0 5 6 (119471492268051) true).map Grid.toRows)
private def box36647_4_gram87_right : Option (Grid 11) := box36647_4_gram87_rightRows.map Grid.ofRows
private theorem box36647_4_gram87_right_eq : splitChild? row36647Orientation.signs box36647_4_gram87_run0 0 0 5 6 (119471492268051) true = box36647_4_gram87_right := by decide +kernel

private def box36647_4_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram87_left.bind (run row36647Orientation.signs 8 0x85a682a695869864865485a6865485a6865485a6865485a68654502185a642a686a5a465a265216585646152))).map Grid.toRows)
private def box36647_4_gram88_run0 : Option (Grid 11) := box36647_4_gram88_run0Rows.map Grid.ofRows
private theorem box36647_4_gram88_run0_eq : (box36647_4_gram87_left.bind (run row36647Orientation.signs 8 0x85a682a695869864865485a6865485a6865485a6865485a68654502185a642a686a5a465a265216585646152)) = box36647_4_gram88_run0 := by decide +kernel

private def box36647_4_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram88_run0.bind (run row36647Orientation.signs 8 0x85a682a695869864865485a6865485a6865485a6865485a686545021))).map Grid.toRows)
private def box36647_4_gram88_run8 : Option (Grid 11) := box36647_4_gram88_run8Rows.map Grid.ofRows
private theorem box36647_4_gram88_run8_eq : (box36647_4_gram88_run0.bind (run row36647Orientation.signs 8 0x85a682a695869864865485a6865485a6865485a6865485a686545021)) = box36647_4_gram88_run8 := by decide +kernel

private def box36647_4_gram88_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram88_run8.bind (run row36647Orientation.signs 6 0x85a682a695869864865485a6))).map Grid.toRows)
private def box36647_4_gram88_run16 : Option (Grid 11) := box36647_4_gram88_run16Rows.map Grid.ofRows
private theorem box36647_4_gram88_run16_eq : (box36647_4_gram88_run8.bind (run row36647Orientation.signs 6 0x85a682a695869864865485a6)) = box36647_4_gram88_run16 := by decide +kernel

private theorem box36647_4_gram88_run : box36647_4_gram87_left.bind (run row36647Orientation.signs 22 0x85a682a695869864865485a6865485a6865485a6865485a68654502185a642a686a5a465a265216585646152) = box36647_4_gram88_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x85a682a695869864865485a6865485a6865485a6865485a68654502185a642a686a5a465a265216585646152 box36647_4_gram88_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x85a682a695869864865485a6865485a6865485a6865485a686545021 box36647_4_gram88_run8_eq (box36647_4_gram88_run16_eq))

private def box36647_4_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram88_run16 0 0 4 5 (4128141779636) false).map Grid.toRows)
private def box36647_4_gram88_left : Option (Grid 11) := box36647_4_gram88_leftRows.map Grid.ofRows
private theorem box36647_4_gram88_left_eq : splitChild? row36647Orientation.signs box36647_4_gram88_run16 0 0 4 5 (4128141779636) false = box36647_4_gram88_left := by decide +kernel

private def box36647_4_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram88_run16 0 0 4 5 (4128141779636) true).map Grid.toRows)
private def box36647_4_gram88_right : Option (Grid 11) := box36647_4_gram88_rightRows.map Grid.ofRows
private theorem box36647_4_gram88_right_eq : splitChild? row36647Orientation.signs box36647_4_gram88_run16 0 0 4 5 (4128141779636) true = box36647_4_gram88_right := by decide +kernel

private def box36647_4_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram88_left.bind (run row36647Orientation.signs 8 0x8120821082a68165806585948194985486549154605295415041))).map Grid.toRows)
private def box36647_4_gram89_run0 : Option (Grid 11) := box36647_4_gram89_run0Rows.map Grid.ofRows
private theorem box36647_4_gram89_run0_eq : (box36647_4_gram88_left.bind (run row36647Orientation.signs 8 0x8120821082a68165806585948194985486549154605295415041)) = box36647_4_gram89_run0 := by decide +kernel

private def box36647_4_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram89_run0.bind (run row36647Orientation.signs 5 0x8120821082a681658065))).map Grid.toRows)
private def box36647_4_gram89_run8 : Option (Grid 11) := box36647_4_gram89_run8Rows.map Grid.ofRows
private theorem box36647_4_gram89_run8_eq : (box36647_4_gram89_run0.bind (run row36647Orientation.signs 5 0x8120821082a681658065)) = box36647_4_gram89_run8 := by decide +kernel

private theorem box36647_4_gram89_run : box36647_4_gram88_left.bind (run row36647Orientation.signs 13 0x8120821082a68165806585948194985486549154605295415041) = box36647_4_gram89_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x8120821082a68165806585948194985486549154605295415041 box36647_4_gram89_run0_eq (box36647_4_gram89_run8_eq)

def box36647_4_gram89 : Tree 11 := .close 13 0x8120821082a68165806585948194985486549154605295415041
private theorem box36647_4_gram89_checked : box36647_4_gram89.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram88_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram89_run (by decide +kernel)

private def box36647_4_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram88_right.bind (run row36647Orientation.signs 8 0x80738742704240818041812082108054405150217495816580658194825491542154605242515041))).map Grid.toRows)
private def box36647_4_gram90_run0 : Option (Grid 11) := box36647_4_gram90_run0Rows.map Grid.ofRows
private theorem box36647_4_gram90_run0_eq : (box36647_4_gram88_right.bind (run row36647Orientation.signs 8 0x80738742704240818041812082108054405150217495816580658194825491542154605242515041)) = box36647_4_gram90_run0 := by decide +kernel

private def box36647_4_gram90_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram90_run0.bind (run row36647Orientation.signs 8 0x807387427042408180418120821080544051502174958165))).map Grid.toRows)
private def box36647_4_gram90_run8 : Option (Grid 11) := box36647_4_gram90_run8Rows.map Grid.ofRows
private theorem box36647_4_gram90_run8_eq : (box36647_4_gram90_run0.bind (run row36647Orientation.signs 8 0x807387427042408180418120821080544051502174958165)) = box36647_4_gram90_run8 := by decide +kernel

private def box36647_4_gram90_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram90_run8.bind (run row36647Orientation.signs 4 0x8073874270424081))).map Grid.toRows)
private def box36647_4_gram90_run16 : Option (Grid 11) := box36647_4_gram90_run16Rows.map Grid.ofRows
private theorem box36647_4_gram90_run16_eq : (box36647_4_gram90_run8.bind (run row36647Orientation.signs 4 0x8073874270424081)) = box36647_4_gram90_run16 := by decide +kernel

private theorem box36647_4_gram90_run : box36647_4_gram88_right.bind (run row36647Orientation.signs 20 0x80738742704240818041812082108054405150217495816580658194825491542154605242515041) = box36647_4_gram90_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x80738742704240818041812082108054405150217495816580658194825491542154605242515041 box36647_4_gram90_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x807387427042408180418120821080544051502174958165 box36647_4_gram90_run8_eq (box36647_4_gram90_run16_eq))

def box36647_4_gram90 : Tree 11 := .close 20 0x80738742704240818041812082108054405150217495816580658194825491542154605242515041
private theorem box36647_4_gram90_checked : box36647_4_gram90.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram88_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram90_run (by decide +kernel)

def box36647_4_gram88 : Tree 11 := .split 22 0x85a682a695869864865485a6865485a6865485a6865485a68654502185a642a686a5a465a265216585646152 4 5 (4128141779636) box36647_4_gram89 box36647_4_gram90
private theorem box36647_4_gram88_checked : box36647_4_gram88.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram87_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram88_run box36647_4_gram88_left_eq box36647_4_gram88_right_eq box36647_4_gram89_checked box36647_4_gram90_checked

private def box36647_4_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram87_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a686a421a6a465a2655062))).map Grid.toRows)
private def box36647_4_gram91_run0 : Option (Grid 11) := box36647_4_gram91_run0Rows.map Grid.ofRows
private theorem box36647_4_gram91_run0_eq : (box36647_4_gram87_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a686a421a6a465a2655062)) = box36647_4_gram91_run0 := by decide +kernel

private def box36647_4_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram91_run0.bind (run row36647Orientation.signs 6 0x85a6865485a6865485a68654))).map Grid.toRows)
private def box36647_4_gram91_run8 : Option (Grid 11) := box36647_4_gram91_run8Rows.map Grid.ofRows
private theorem box36647_4_gram91_run8_eq : (box36647_4_gram91_run0.bind (run row36647Orientation.signs 6 0x85a6865485a6865485a68654)) = box36647_4_gram91_run8 := by decide +kernel

private theorem box36647_4_gram91_run : box36647_4_gram87_right.bind (run row36647Orientation.signs 14 0x85a6865485a6865485a6865485a6865485a686a421a6a465a2655062) = box36647_4_gram91_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x85a6865485a6865485a6865485a6865485a686a421a6a465a2655062 box36647_4_gram91_run0_eq (box36647_4_gram91_run8_eq)

private def box36647_4_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram91_run8 0 0 4 5 (4128141779636) false).map Grid.toRows)
private def box36647_4_gram91_left : Option (Grid 11) := box36647_4_gram91_leftRows.map Grid.ofRows
private theorem box36647_4_gram91_left_eq : splitChild? row36647Orientation.signs box36647_4_gram91_run8 0 0 4 5 (4128141779636) false = box36647_4_gram91_left := by decide +kernel

private def box36647_4_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram91_run8 0 0 4 5 (4128141779636) true).map Grid.toRows)
private def box36647_4_gram91_right : Option (Grid 11) := box36647_4_gram91_rightRows.map Grid.ofRows
private theorem box36647_4_gram91_right_eq : splitChild? row36647Orientation.signs box36647_4_gram91_run8 0 0 4 5 (4128141779636) true = box36647_4_gram91_right := by decide +kernel

private def box36647_4_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram91_left.bind (run row36647Orientation.signs 8 0x52a6a28686a585628652821085a682a681a68065859481946194986495648654915460525041))).map Grid.toRows)
private def box36647_4_gram92_run0 : Option (Grid 11) := box36647_4_gram92_run0Rows.map Grid.ofRows
private theorem box36647_4_gram92_run0_eq : (box36647_4_gram91_left.bind (run row36647Orientation.signs 8 0x52a6a28686a585628652821085a682a681a68065859481946194986495648654915460525041)) = box36647_4_gram92_run0 := by decide +kernel

private def box36647_4_gram92_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram92_run0.bind (run row36647Orientation.signs 8 0x52a6a28686a585628652821085a682a681a680658594))).map Grid.toRows)
private def box36647_4_gram92_run8 : Option (Grid 11) := box36647_4_gram92_run8Rows.map Grid.ofRows
private theorem box36647_4_gram92_run8_eq : (box36647_4_gram92_run0.bind (run row36647Orientation.signs 8 0x52a6a28686a585628652821085a682a681a680658594)) = box36647_4_gram92_run8 := by decide +kernel

private def box36647_4_gram92_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram92_run8.bind (run row36647Orientation.signs 3 0x52a6a28686a5))).map Grid.toRows)
private def box36647_4_gram92_run16 : Option (Grid 11) := box36647_4_gram92_run16Rows.map Grid.ofRows
private theorem box36647_4_gram92_run16_eq : (box36647_4_gram92_run8.bind (run row36647Orientation.signs 3 0x52a6a28686a5)) = box36647_4_gram92_run16 := by decide +kernel

private theorem box36647_4_gram92_run : box36647_4_gram91_left.bind (run row36647Orientation.signs 19 0x52a6a28686a585628652821085a682a681a68065859481946194986495648654915460525041) = box36647_4_gram92_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x52a6a28686a585628652821085a682a681a68065859481946194986495648654915460525041 box36647_4_gram92_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x52a6a28686a585628652821085a682a681a680658594 box36647_4_gram92_run8_eq (box36647_4_gram92_run16_eq))

def box36647_4_gram92 : Tree 11 := .close 19 0x52a6a28686a585628652821085a682a681a68065859481946194986495648654915460525041
private theorem box36647_4_gram92_checked : box36647_4_gram92.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram91_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram92_run (by decide +kernel)

private def box36647_4_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram91_right.bind (run row36647Orientation.signs 8 0x86546152426521656052425140515041))).map Grid.toRows)
private def box36647_4_gram93_run0 : Option (Grid 11) := box36647_4_gram93_run0Rows.map Grid.ofRows
private theorem box36647_4_gram93_run0_eq : (box36647_4_gram91_right.bind (run row36647Orientation.signs 8 0x86546152426521656052425140515041)) = box36647_4_gram93_run0 := by decide +kernel

private theorem box36647_4_gram93_run : box36647_4_gram91_right.bind (run row36647Orientation.signs 8 0x86546152426521656052425140515041) = box36647_4_gram93_run0 :=
  box36647_4_gram93_run0_eq

private def box36647_4_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram93_run0 0 0 4 6 (-183551131428282) false).map Grid.toRows)
private def box36647_4_gram93_left : Option (Grid 11) := box36647_4_gram93_leftRows.map Grid.ofRows
private theorem box36647_4_gram93_left_eq : splitChild? row36647Orientation.signs box36647_4_gram93_run0 0 0 4 6 (-183551131428282) false = box36647_4_gram93_left := by decide +kernel

private def box36647_4_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram93_run0 0 0 4 6 (-183551131428282) true).map Grid.toRows)
private def box36647_4_gram93_right : Option (Grid 11) := box36647_4_gram93_rightRows.map Grid.ofRows
private theorem box36647_4_gram93_right_eq : splitChild? row36647Orientation.signs box36647_4_gram93_run0 0 0 4 6 (-183551131428282) true = box36647_4_gram93_right := by decide +kernel

private def box36647_4_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram93_left.bind (run row36647Orientation.signs 8 0x1054504240818120821042a681a6a4868065819485648654825491546052506185a682a6a465869461949564))).map Grid.toRows)
private def box36647_4_gram94_run0 : Option (Grid 11) := box36647_4_gram94_run0Rows.map Grid.ofRows
private theorem box36647_4_gram94_run0_eq : (box36647_4_gram93_left.bind (run row36647Orientation.signs 8 0x1054504240818120821042a681a6a4868065819485648654825491546052506185a682a6a465869461949564)) = box36647_4_gram94_run0 := by decide +kernel

private def box36647_4_gram94_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram94_run0.bind (run row36647Orientation.signs 8 0x1054504240818120821042a681a6a486806581948564865482549154))).map Grid.toRows)
private def box36647_4_gram94_run8 : Option (Grid 11) := box36647_4_gram94_run8Rows.map Grid.ofRows
private theorem box36647_4_gram94_run8_eq : (box36647_4_gram94_run0.bind (run row36647Orientation.signs 8 0x1054504240818120821042a681a6a486806581948564865482549154)) = box36647_4_gram94_run8 := by decide +kernel

private def box36647_4_gram94_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram94_run8.bind (run row36647Orientation.signs 6 0x1054504240818120821042a6))).map Grid.toRows)
private def box36647_4_gram94_run16 : Option (Grid 11) := box36647_4_gram94_run16Rows.map Grid.ofRows
private theorem box36647_4_gram94_run16_eq : (box36647_4_gram94_run8.bind (run row36647Orientation.signs 6 0x1054504240818120821042a6)) = box36647_4_gram94_run16 := by decide +kernel

private theorem box36647_4_gram94_run : box36647_4_gram93_left.bind (run row36647Orientation.signs 22 0x1054504240818120821042a681a6a4868065819485648654825491546052506185a682a6a465869461949564) = box36647_4_gram94_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x1054504240818120821042a681a6a4868065819485648654825491546052506185a682a6a465869461949564 box36647_4_gram94_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x1054504240818120821042a681a6a486806581948564865482549154 box36647_4_gram94_run8_eq (box36647_4_gram94_run16_eq))

def box36647_4_gram94 : Tree 11 := .close 22 0x1054504240818120821042a681a6a4868065819485648654825491546052506185a682a6a465869461949564
private theorem box36647_4_gram94_checked : box36647_4_gram94.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram93_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram94_run (by decide +kernel)

private def box36647_4_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram93_right.bind (run row36647Orientation.signs 8 0x807387427042408180618120821082a681a6749542658065819461949864956491648654))).map Grid.toRows)
private def box36647_4_gram95_run0 : Option (Grid 11) := box36647_4_gram95_run0Rows.map Grid.ofRows
private theorem box36647_4_gram95_run0_eq : (box36647_4_gram93_right.bind (run row36647Orientation.signs 8 0x807387427042408180618120821082a681a6749542658065819461949864956491648654)) = box36647_4_gram95_run0 := by decide +kernel

private def box36647_4_gram95_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram95_run0.bind (run row36647Orientation.signs 8 0x807387427042408180618120821082a681a67495))).map Grid.toRows)
private def box36647_4_gram95_run8 : Option (Grid 11) := box36647_4_gram95_run8Rows.map Grid.ofRows
private theorem box36647_4_gram95_run8_eq : (box36647_4_gram95_run0.bind (run row36647Orientation.signs 8 0x807387427042408180618120821082a681a67495)) = box36647_4_gram95_run8 := by decide +kernel

private def box36647_4_gram95_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram95_run8.bind (run row36647Orientation.signs 2 0x80738742))).map Grid.toRows)
private def box36647_4_gram95_run16 : Option (Grid 11) := box36647_4_gram95_run16Rows.map Grid.ofRows
private theorem box36647_4_gram95_run16_eq : (box36647_4_gram95_run8.bind (run row36647Orientation.signs 2 0x80738742)) = box36647_4_gram95_run16 := by decide +kernel

private theorem box36647_4_gram95_run : box36647_4_gram93_right.bind (run row36647Orientation.signs 18 0x807387427042408180618120821082a681a6749542658065819461949864956491648654) = box36647_4_gram95_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x807387427042408180618120821082a681a6749542658065819461949864956491648654 box36647_4_gram95_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x807387427042408180618120821082a681a67495 box36647_4_gram95_run8_eq (box36647_4_gram95_run16_eq))

def box36647_4_gram95 : Tree 11 := .close 18 0x807387427042408180618120821082a681a6749542658065819461949864956491648654
private theorem box36647_4_gram95_checked : box36647_4_gram95.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram93_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram95_run (by decide +kernel)

def box36647_4_gram93 : Tree 11 := .split 8 0x86546152426521656052425140515041 4 6 (-183551131428282) box36647_4_gram94 box36647_4_gram95
private theorem box36647_4_gram93_checked : box36647_4_gram93.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram91_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram93_run box36647_4_gram93_left_eq box36647_4_gram93_right_eq box36647_4_gram94_checked box36647_4_gram95_checked

def box36647_4_gram91 : Tree 11 := .split 14 0x85a6865485a6865485a6865485a6865485a686a421a6a465a2655062 4 5 (4128141779636) box36647_4_gram92 box36647_4_gram93
private theorem box36647_4_gram91_checked : box36647_4_gram91.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram87_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram91_run box36647_4_gram91_left_eq box36647_4_gram91_right_eq box36647_4_gram92_checked box36647_4_gram93_checked

def box36647_4_gram87 : Tree 11 := .split 5 0x21a66194915486949564 5 6 (119471492268051) box36647_4_gram88 box36647_4_gram91
private theorem box36647_4_gram87_checked : box36647_4_gram87.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram86_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram87_run box36647_4_gram87_left_eq box36647_4_gram87_right_eq box36647_4_gram88_checked box36647_4_gram91_checked

private def box36647_4_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram86_right.bind (run row36647Orientation.signs 8 0x86a46194915421a6a465619498649564))).map Grid.toRows)
private def box36647_4_gram96_run0 : Option (Grid 11) := box36647_4_gram96_run0Rows.map Grid.ofRows
private theorem box36647_4_gram96_run0_eq : (box36647_4_gram86_right.bind (run row36647Orientation.signs 8 0x86a46194915421a6a465619498649564)) = box36647_4_gram96_run0 := by decide +kernel

private theorem box36647_4_gram96_run : box36647_4_gram86_right.bind (run row36647Orientation.signs 8 0x86a46194915421a6a465619498649564) = box36647_4_gram96_run0 :=
  box36647_4_gram96_run0_eq

private def box36647_4_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram96_run0 0 0 5 6 (119471492268051) false).map Grid.toRows)
private def box36647_4_gram96_left : Option (Grid 11) := box36647_4_gram96_leftRows.map Grid.ofRows
private theorem box36647_4_gram96_left_eq : splitChild? row36647Orientation.signs box36647_4_gram96_run0 0 0 5 6 (119471492268051) false = box36647_4_gram96_left := by decide +kernel

private def box36647_4_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram96_run0 0 0 5 6 (119471492268051) true).map Grid.toRows)
private def box36647_4_gram96_right : Option (Grid 11) := box36647_4_gram96_rightRows.map Grid.ofRows
private theorem box36647_4_gram96_right_eq : splitChild? row36647Orientation.signs box36647_4_gram96_run0 0 0 5 6 (119471492268051) true = box36647_4_gram96_right := by decide +kernel

private def box36647_4_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram96_left.bind (run row36647Orientation.signs 8 0x321031203210312032103120321086a180613120321082a681a6819498649254605286a190a1a06150619041a02131204210321080658194a9649864a052605286a1506140515021312085a642a6a465a265a165216581949564856491646152))).map Grid.toRows)
private def box36647_4_gram97_run0 : Option (Grid 11) := box36647_4_gram97_run0Rows.map Grid.ofRows
private theorem box36647_4_gram97_run0_eq : (box36647_4_gram96_left.bind (run row36647Orientation.signs 8 0x321031203210312032103120321086a180613120321082a681a6819498649254605286a190a1a06150619041a02131204210321080658194a9649864a052605286a1506140515021312085a642a6a465a265a165216581949564856491646152)) = box36647_4_gram97_run0 := by decide +kernel

private def box36647_4_gram97_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram97_run0.bind (run row36647Orientation.signs 8 0x321031203210312032103120321086a180613120321082a681a6819498649254605286a190a1a06150619041a02131204210321080658194a9649864a052605286a1506140515021312085a642a6a465))).map Grid.toRows)
private def box36647_4_gram97_run8 : Option (Grid 11) := box36647_4_gram97_run8Rows.map Grid.ofRows
private theorem box36647_4_gram97_run8_eq : (box36647_4_gram97_run0.bind (run row36647Orientation.signs 8 0x321031203210312032103120321086a180613120321082a681a6819498649254605286a190a1a06150619041a02131204210321080658194a9649864a052605286a1506140515021312085a642a6a465)) = box36647_4_gram97_run8 := by decide +kernel

private def box36647_4_gram97_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram97_run8.bind (run row36647Orientation.signs 8 0x321031203210312032103120321086a180613120321082a681a6819498649254605286a190a1a06150619041a02131204210321080658194a9649864a0526052))).map Grid.toRows)
private def box36647_4_gram97_run16 : Option (Grid 11) := box36647_4_gram97_run16Rows.map Grid.ofRows
private theorem box36647_4_gram97_run16_eq : (box36647_4_gram97_run8.bind (run row36647Orientation.signs 8 0x321031203210312032103120321086a180613120321082a681a6819498649254605286a190a1a06150619041a02131204210321080658194a9649864a0526052)) = box36647_4_gram97_run16 := by decide +kernel

private def box36647_4_gram97_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram97_run16.bind (run row36647Orientation.signs 8 0x321031203210312032103120321086a180613120321082a681a6819498649254605286a190a1a06150619041a0213120))).map Grid.toRows)
private def box36647_4_gram97_run24 : Option (Grid 11) := box36647_4_gram97_run24Rows.map Grid.ofRows
private theorem box36647_4_gram97_run24_eq : (box36647_4_gram97_run16.bind (run row36647Orientation.signs 8 0x321031203210312032103120321086a180613120321082a681a6819498649254605286a190a1a06150619041a0213120)) = box36647_4_gram97_run24 := by decide +kernel

private def box36647_4_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram97_run24.bind (run row36647Orientation.signs 8 0x321031203210312032103120321086a180613120321082a681a6819498649254))).map Grid.toRows)
private def box36647_4_gram97_run32 : Option (Grid 11) := box36647_4_gram97_run32Rows.map Grid.ofRows
private theorem box36647_4_gram97_run32_eq : (box36647_4_gram97_run24.bind (run row36647Orientation.signs 8 0x321031203210312032103120321086a180613120321082a681a6819498649254)) = box36647_4_gram97_run32 := by decide +kernel

private def box36647_4_gram97_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram97_run32.bind (run row36647Orientation.signs 8 0x321031203210312032103120321086a1))).map Grid.toRows)
private def box36647_4_gram97_run40 : Option (Grid 11) := box36647_4_gram97_run40Rows.map Grid.ofRows
private theorem box36647_4_gram97_run40_eq : (box36647_4_gram97_run32.bind (run row36647Orientation.signs 8 0x321031203210312032103120321086a1)) = box36647_4_gram97_run40 := by decide +kernel

private theorem box36647_4_gram97_run : box36647_4_gram96_left.bind (run row36647Orientation.signs 48 0x321031203210312032103120321086a180613120321082a681a6819498649254605286a190a1a06150619041a02131204210321080658194a9649864a052605286a1506140515021312085a642a6a465a265a165216581949564856491646152) = box36647_4_gram97_run40 :=
  run_from_eq row36647Orientation.signs 8 40 0x321031203210312032103120321086a180613120321082a681a6819498649254605286a190a1a06150619041a02131204210321080658194a9649864a052605286a1506140515021312085a642a6a465a265a165216581949564856491646152 box36647_4_gram97_run0_eq (run_from_eq row36647Orientation.signs 8 32 0x321031203210312032103120321086a180613120321082a681a6819498649254605286a190a1a06150619041a02131204210321080658194a9649864a052605286a1506140515021312085a642a6a465 box36647_4_gram97_run8_eq (run_from_eq row36647Orientation.signs 8 24 0x321031203210312032103120321086a180613120321082a681a6819498649254605286a190a1a06150619041a02131204210321080658194a9649864a0526052 box36647_4_gram97_run16_eq (run_from_eq row36647Orientation.signs 8 16 0x321031203210312032103120321086a180613120321082a681a6819498649254605286a190a1a06150619041a0213120 box36647_4_gram97_run24_eq (run_from_eq row36647Orientation.signs 8 8 0x321031203210312032103120321086a180613120321082a681a6819498649254 box36647_4_gram97_run32_eq (box36647_4_gram97_run40_eq)))))

private def box36647_4_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram97_run40 0 0 4 5 (4128141779636) false).map Grid.toRows)
private def box36647_4_gram97_left : Option (Grid 11) := box36647_4_gram97_leftRows.map Grid.ofRows
private theorem box36647_4_gram97_left_eq : splitChild? row36647Orientation.signs box36647_4_gram97_run40 0 0 4 5 (4128141779636) false = box36647_4_gram97_left := by decide +kernel

private def box36647_4_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram97_run40 0 0 4 5 (4128141779636) true).map Grid.toRows)
private def box36647_4_gram97_right : Option (Grid 11) := box36647_4_gram97_rightRows.map Grid.ofRows
private theorem box36647_4_gram97_right_eq : splitChild? row36647Orientation.signs box36647_4_gram97_run40 0 0 4 5 (4128141779636) true = box36647_4_gram97_right := by decide +kernel

private def box36647_4_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram97_left.bind (run row36647Orientation.signs 8 0x502121a02150a09850979075a0837083a0528742a3618290823031205097325470834382637290728742769043a85397a38470838273938243728742806190418210421082a981a943a892a6a984a96480615061406142a67495a46595646052405295415041))).map Grid.toRows)
private def box36647_4_gram98_run0 : Option (Grid 11) := box36647_4_gram98_run0Rows.map Grid.ofRows
private theorem box36647_4_gram98_run0_eq : (box36647_4_gram97_left.bind (run row36647Orientation.signs 8 0x502121a02150a09850979075a0837083a0528742a3618290823031205097325470834382637290728742769043a85397a38470838273938243728742806190418210421082a981a943a892a6a984a96480615061406142a67495a46595646052405295415041)) = box36647_4_gram98_run0 := by decide +kernel

private def box36647_4_gram98_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram98_run0.bind (run row36647Orientation.signs 8 0x502121a02150a09850979075a0837083a0528742a3618290823031205097325470834382637290728742769043a85397a38470838273938243728742806190418210421082a981a943a892a6a984a964806150614061))).map Grid.toRows)
private def box36647_4_gram98_run8 : Option (Grid 11) := box36647_4_gram98_run8Rows.map Grid.ofRows
private theorem box36647_4_gram98_run8_eq : (box36647_4_gram98_run0.bind (run row36647Orientation.signs 8 0x502121a02150a09850979075a0837083a0528742a3618290823031205097325470834382637290728742769043a85397a38470838273938243728742806190418210421082a981a943a892a6a984a964806150614061)) = box36647_4_gram98_run8 := by decide +kernel

private def box36647_4_gram98_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram98_run8.bind (run row36647Orientation.signs 8 0x502121a02150a09850979075a0837083a0528742a3618290823031205097325470834382637290728742769043a85397a38470838273938243728742806190418210421082a9))).map Grid.toRows)
private def box36647_4_gram98_run16 : Option (Grid 11) := box36647_4_gram98_run16Rows.map Grid.ofRows
private theorem box36647_4_gram98_run16_eq : (box36647_4_gram98_run8.bind (run row36647Orientation.signs 8 0x502121a02150a09850979075a0837083a0528742a3618290823031205097325470834382637290728742769043a85397a38470838273938243728742806190418210421082a9)) = box36647_4_gram98_run16 := by decide +kernel

private def box36647_4_gram98_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram98_run16.bind (run row36647Orientation.signs 8 0x502121a02150a09850979075a0837083a0528742a3618290823031205097325470834382637290728742769043a85397a38470838273))).map Grid.toRows)
private def box36647_4_gram98_run24 : Option (Grid 11) := box36647_4_gram98_run24Rows.map Grid.ofRows
private theorem box36647_4_gram98_run24_eq : (box36647_4_gram98_run16.bind (run row36647Orientation.signs 8 0x502121a02150a09850979075a0837083a0528742a3618290823031205097325470834382637290728742769043a85397a38470838273)) = box36647_4_gram98_run24 := by decide +kernel

private def box36647_4_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram98_run24.bind (run row36647Orientation.signs 8 0x502121a02150a09850979075a0837083a0528742a36182908230312050973254708343826372))).map Grid.toRows)
private def box36647_4_gram98_run32 : Option (Grid 11) := box36647_4_gram98_run32Rows.map Grid.ofRows
private theorem box36647_4_gram98_run32_eq : (box36647_4_gram98_run24.bind (run row36647Orientation.signs 8 0x502121a02150a09850979075a0837083a0528742a36182908230312050973254708343826372)) = box36647_4_gram98_run32 := by decide +kernel

private def box36647_4_gram98_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram98_run32.bind (run row36647Orientation.signs 8 0x502121a02150a09850979075a0837083a0528742a361))).map Grid.toRows)
private def box36647_4_gram98_run40 : Option (Grid 11) := box36647_4_gram98_run40Rows.map Grid.ofRows
private theorem box36647_4_gram98_run40_eq : (box36647_4_gram98_run32.bind (run row36647Orientation.signs 8 0x502121a02150a09850979075a0837083a0528742a361)) = box36647_4_gram98_run40 := by decide +kernel

private def box36647_4_gram98_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram98_run40.bind (run row36647Orientation.signs 3 0x502121a02150))).map Grid.toRows)
private def box36647_4_gram98_run48 : Option (Grid 11) := box36647_4_gram98_run48Rows.map Grid.ofRows
private theorem box36647_4_gram98_run48_eq : (box36647_4_gram98_run40.bind (run row36647Orientation.signs 3 0x502121a02150)) = box36647_4_gram98_run48 := by decide +kernel

private theorem box36647_4_gram98_run : box36647_4_gram97_left.bind (run row36647Orientation.signs 51 0x502121a02150a09850979075a0837083a0528742a3618290823031205097325470834382637290728742769043a85397a38470838273938243728742806190418210421082a981a943a892a6a984a96480615061406142a67495a46595646052405295415041) = box36647_4_gram98_run48 :=
  run_from_eq row36647Orientation.signs 8 43 0x502121a02150a09850979075a0837083a0528742a3618290823031205097325470834382637290728742769043a85397a38470838273938243728742806190418210421082a981a943a892a6a984a96480615061406142a67495a46595646052405295415041 box36647_4_gram98_run0_eq (run_from_eq row36647Orientation.signs 8 35 0x502121a02150a09850979075a0837083a0528742a3618290823031205097325470834382637290728742769043a85397a38470838273938243728742806190418210421082a981a943a892a6a984a964806150614061 box36647_4_gram98_run8_eq (run_from_eq row36647Orientation.signs 8 27 0x502121a02150a09850979075a0837083a0528742a3618290823031205097325470834382637290728742769043a85397a38470838273938243728742806190418210421082a9 box36647_4_gram98_run16_eq (run_from_eq row36647Orientation.signs 8 19 0x502121a02150a09850979075a0837083a0528742a3618290823031205097325470834382637290728742769043a85397a38470838273 box36647_4_gram98_run24_eq (run_from_eq row36647Orientation.signs 8 11 0x502121a02150a09850979075a0837083a0528742a36182908230312050973254708343826372 box36647_4_gram98_run32_eq (run_from_eq row36647Orientation.signs 8 3 0x502121a02150a09850979075a0837083a0528742a361 box36647_4_gram98_run40_eq (box36647_4_gram98_run48_eq))))))

def box36647_4_gram98 : Tree 11 := .close 51 0x502121a02150a09850979075a0837083a0528742a3618290823031205097325470834382637290728742769043a85397a38470838273938243728742806190418210421082a981a943a892a6a984a96480615061406142a67495a46595646052405295415041
private theorem box36647_4_gram98_checked : box36647_4_gram98.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram97_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram98_run (by decide +kernel)

private def box36647_4_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram97_right.bind (run row36647Orientation.signs 8 0x4275728382738742821080a982a642a681a6749586948194a984a964986495649164725461547492a45264524251))).map Grid.toRows)
private def box36647_4_gram99_run0 : Option (Grid 11) := box36647_4_gram99_run0Rows.map Grid.ofRows
private theorem box36647_4_gram99_run0_eq : (box36647_4_gram97_right.bind (run row36647Orientation.signs 8 0x4275728382738742821080a982a642a681a6749586948194a984a964986495649164725461547492a45264524251)) = box36647_4_gram99_run0 := by decide +kernel

private def box36647_4_gram99_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram99_run0.bind (run row36647Orientation.signs 8 0x4275728382738742821080a982a642a681a6749586948194a984a9649864))).map Grid.toRows)
private def box36647_4_gram99_run8 : Option (Grid 11) := box36647_4_gram99_run8Rows.map Grid.ofRows
private theorem box36647_4_gram99_run8_eq : (box36647_4_gram99_run0.bind (run row36647Orientation.signs 8 0x4275728382738742821080a982a642a681a6749586948194a984a9649864)) = box36647_4_gram99_run8 := by decide +kernel

private def box36647_4_gram99_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram99_run8.bind (run row36647Orientation.signs 7 0x4275728382738742821080a982a6))).map Grid.toRows)
private def box36647_4_gram99_run16 : Option (Grid 11) := box36647_4_gram99_run16Rows.map Grid.ofRows
private theorem box36647_4_gram99_run16_eq : (box36647_4_gram99_run8.bind (run row36647Orientation.signs 7 0x4275728382738742821080a982a6)) = box36647_4_gram99_run16 := by decide +kernel

private theorem box36647_4_gram99_run : box36647_4_gram97_right.bind (run row36647Orientation.signs 23 0x4275728382738742821080a982a642a681a6749586948194a984a964986495649164725461547492a45264524251) = box36647_4_gram99_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x4275728382738742821080a982a642a681a6749586948194a984a964986495649164725461547492a45264524251 box36647_4_gram99_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x4275728382738742821080a982a642a681a6749586948194a984a9649864 box36647_4_gram99_run8_eq (box36647_4_gram99_run16_eq))

def box36647_4_gram99 : Tree 11 := .close 23 0x4275728382738742821080a982a642a681a6749586948194a984a964986495649164725461547492a45264524251
private theorem box36647_4_gram99_checked : box36647_4_gram99.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram97_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram99_run (by decide +kernel)

def box36647_4_gram97 : Tree 11 := .split 48 0x321031203210312032103120321086a180613120321082a681a6819498649254605286a190a1a06150619041a02131204210321080658194a9649864a052605286a1506140515021312085a642a6a465a265a165216581949564856491646152 4 5 (4128141779636) box36647_4_gram98 box36647_4_gram99
private theorem box36647_4_gram97_checked : box36647_4_gram97.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram96_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram97_run box36647_4_gram97_left_eq box36647_4_gram97_right_eq box36647_4_gram98_checked box36647_4_gram99_checked

private def box36647_4_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram96_right.bind (run row36647Orientation.signs 7 0x91646152a0525021a26542652165))).map Grid.toRows)
private def box36647_4_gram100_run0 : Option (Grid 11) := box36647_4_gram100_run0Rows.map Grid.ofRows
private theorem box36647_4_gram100_run0_eq : (box36647_4_gram96_right.bind (run row36647Orientation.signs 7 0x91646152a0525021a26542652165)) = box36647_4_gram100_run0 := by decide +kernel

private theorem box36647_4_gram100_run : box36647_4_gram96_right.bind (run row36647Orientation.signs 7 0x91646152a0525021a26542652165) = box36647_4_gram100_run0 :=
  box36647_4_gram100_run0_eq

private def box36647_4_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram100_run0 0 0 4 5 (4128141779636) false).map Grid.toRows)
private def box36647_4_gram100_left : Option (Grid 11) := box36647_4_gram100_leftRows.map Grid.ofRows
private theorem box36647_4_gram100_left_eq : splitChild? row36647Orientation.signs box36647_4_gram100_run0 0 0 4 5 (4128141779636) false = box36647_4_gram100_left := by decide +kernel

private def box36647_4_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram100_run0 0 0 4 5 (4128141779636) true).map Grid.toRows)
private def box36647_4_gram100_right : Option (Grid 11) := box36647_4_gram100_rightRows.map Grid.ofRows
private theorem box36647_4_gram100_right_eq : splitChild? row36647Orientation.signs box36647_4_gram100_run0 0 0 4 5 (4128141779636) true = box36647_4_gram100_right := by decide +kernel

private def box36647_4_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram100_left.bind (run row36647Orientation.signs 8 0x652121a0a120a09880545042904142108594a0849864406185a6809686a4a9644052a06150619041a4654265605240515041))).map Grid.toRows)
private def box36647_4_gram101_run0 : Option (Grid 11) := box36647_4_gram101_run0Rows.map Grid.ofRows
private theorem box36647_4_gram101_run0_eq : (box36647_4_gram100_left.bind (run row36647Orientation.signs 8 0x652121a0a120a09880545042904142108594a0849864406185a6809686a4a9644052a06150619041a4654265605240515041)) = box36647_4_gram101_run0 := by decide +kernel

private def box36647_4_gram101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram101_run0.bind (run row36647Orientation.signs 8 0x652121a0a120a09880545042904142108594a0849864406185a6809686a4a9644052))).map Grid.toRows)
private def box36647_4_gram101_run8 : Option (Grid 11) := box36647_4_gram101_run8Rows.map Grid.ofRows
private theorem box36647_4_gram101_run8_eq : (box36647_4_gram101_run0.bind (run row36647Orientation.signs 8 0x652121a0a120a09880545042904142108594a0849864406185a6809686a4a9644052)) = box36647_4_gram101_run8 := by decide +kernel

private def box36647_4_gram101_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram101_run8.bind (run row36647Orientation.signs 8 0x652121a0a120a09880545042904142108594))).map Grid.toRows)
private def box36647_4_gram101_run16 : Option (Grid 11) := box36647_4_gram101_run16Rows.map Grid.ofRows
private theorem box36647_4_gram101_run16_eq : (box36647_4_gram101_run8.bind (run row36647Orientation.signs 8 0x652121a0a120a09880545042904142108594)) = box36647_4_gram101_run16 := by decide +kernel

private def box36647_4_gram101_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram101_run16.bind (run row36647Orientation.signs 1 0x6521))).map Grid.toRows)
private def box36647_4_gram101_run24 : Option (Grid 11) := box36647_4_gram101_run24Rows.map Grid.ofRows
private theorem box36647_4_gram101_run24_eq : (box36647_4_gram101_run16.bind (run row36647Orientation.signs 1 0x6521)) = box36647_4_gram101_run24 := by decide +kernel

private theorem box36647_4_gram101_run : box36647_4_gram100_left.bind (run row36647Orientation.signs 25 0x652121a0a120a09880545042904142108594a0849864406185a6809686a4a9644052a06150619041a4654265605240515041) = box36647_4_gram101_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x652121a0a120a09880545042904142108594a0849864406185a6809686a4a9644052a06150619041a4654265605240515041 box36647_4_gram101_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x652121a0a120a09880545042904142108594a0849864406185a6809686a4a9644052 box36647_4_gram101_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x652121a0a120a09880545042904142108594 box36647_4_gram101_run16_eq (box36647_4_gram101_run24_eq)))

def box36647_4_gram101 : Tree 11 := .close 25 0x652121a0a120a09880545042904142108594a0849864406185a6809686a4a9644052a06150619041a4654265605240515041
private theorem box36647_4_gram101_checked : box36647_4_gram101.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram100_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram101_run (by decide +kernel)

private def box36647_4_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram100_right.bind (run row36647Orientation.signs 8 0x81a6a165869481949164615454626452615265424251))).map Grid.toRows)
private def box36647_4_gram102_run0 : Option (Grid 11) := box36647_4_gram102_run0Rows.map Grid.ofRows
private theorem box36647_4_gram102_run0_eq : (box36647_4_gram100_right.bind (run row36647Orientation.signs 8 0x81a6a165869481949164615454626452615265424251)) = box36647_4_gram102_run0 := by decide +kernel

private def box36647_4_gram102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram102_run0.bind (run row36647Orientation.signs 3 0x81a6a1658694))).map Grid.toRows)
private def box36647_4_gram102_run8 : Option (Grid 11) := box36647_4_gram102_run8Rows.map Grid.ofRows
private theorem box36647_4_gram102_run8_eq : (box36647_4_gram102_run0.bind (run row36647Orientation.signs 3 0x81a6a1658694)) = box36647_4_gram102_run8 := by decide +kernel

private theorem box36647_4_gram102_run : box36647_4_gram100_right.bind (run row36647Orientation.signs 11 0x81a6a165869481949164615454626452615265424251) = box36647_4_gram102_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x81a6a165869481949164615454626452615265424251 box36647_4_gram102_run0_eq (box36647_4_gram102_run8_eq)

def box36647_4_gram102 : Tree 11 := .close 11 0x81a6a165869481949164615454626452615265424251
private theorem box36647_4_gram102_checked : box36647_4_gram102.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram100_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram102_run (by decide +kernel)

def box36647_4_gram100 : Tree 11 := .split 7 0x91646152a0525021a26542652165 4 5 (4128141779636) box36647_4_gram101 box36647_4_gram102
private theorem box36647_4_gram100_checked : box36647_4_gram100.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram96_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram100_run box36647_4_gram100_left_eq box36647_4_gram100_right_eq box36647_4_gram101_checked box36647_4_gram102_checked

def box36647_4_gram96 : Tree 11 := .split 8 0x86a46194915421a6a465619498649564 5 6 (119471492268051) box36647_4_gram97 box36647_4_gram100
private theorem box36647_4_gram96_checked : box36647_4_gram96.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram86_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram96_run box36647_4_gram96_left_eq box36647_4_gram96_right_eq box36647_4_gram97_checked box36647_4_gram100_checked

def box36647_4_gram86 : Tree 11 := .split 6 0x615242a621a661949154a451 4 6 (-170735203596236) box36647_4_gram87 box36647_4_gram96
private theorem box36647_4_gram86_checked : box36647_4_gram86.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram85_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram86_run box36647_4_gram86_left_eq box36647_4_gram86_right_eq box36647_4_gram87_checked box36647_4_gram96_checked

private theorem box36647_4_gram103_run : box36647_4_gram85_right.bind (run row36647Orientation.signs 0 0x0) = box36647_4_gram85_right :=
  run_from_zero row36647Orientation.signs 0 box36647_4_gram85_right

private def box36647_4_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram85_right 0 0 4 6 (-170735203596236) false).map Grid.toRows)
private def box36647_4_gram103_left : Option (Grid 11) := box36647_4_gram103_leftRows.map Grid.ofRows
private theorem box36647_4_gram103_left_eq : splitChild? row36647Orientation.signs box36647_4_gram85_right 0 0 4 6 (-170735203596236) false = box36647_4_gram103_left := by decide +kernel

private def box36647_4_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram85_right 0 0 4 6 (-170735203596236) true).map Grid.toRows)
private def box36647_4_gram103_right : Option (Grid 11) := box36647_4_gram103_rightRows.map Grid.ofRows
private theorem box36647_4_gram103_right_eq : splitChild? row36647Orientation.signs box36647_4_gram85_right 0 0 4 6 (-170735203596236) true = box36647_4_gram103_right := by decide +kernel

private def box36647_4_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram103_left.bind (run row36647Orientation.signs 4 0x61949154a4968694))).map Grid.toRows)
private def box36647_4_gram104_run0 : Option (Grid 11) := box36647_4_gram104_run0Rows.map Grid.ofRows
private theorem box36647_4_gram104_run0_eq : (box36647_4_gram103_left.bind (run row36647Orientation.signs 4 0x61949154a4968694)) = box36647_4_gram104_run0 := by decide +kernel

private theorem box36647_4_gram104_run : box36647_4_gram103_left.bind (run row36647Orientation.signs 4 0x61949154a4968694) = box36647_4_gram104_run0 :=
  box36647_4_gram104_run0_eq

private def box36647_4_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram104_run0 0 0 5 6 (119471492268051) false).map Grid.toRows)
private def box36647_4_gram104_left : Option (Grid 11) := box36647_4_gram104_leftRows.map Grid.ofRows
private theorem box36647_4_gram104_left_eq : splitChild? row36647Orientation.signs box36647_4_gram104_run0 0 0 5 6 (119471492268051) false = box36647_4_gram104_left := by decide +kernel

private def box36647_4_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram104_run0 0 0 5 6 (119471492268051) true).map Grid.toRows)
private def box36647_4_gram104_right : Option (Grid 11) := box36647_4_gram104_rightRows.map Grid.ofRows
private theorem box36647_4_gram104_right_eq : splitChild? row36647Orientation.signs box36647_4_gram104_run0 0 0 5 6 (119471492268051) true = box36647_4_gram104_right := by decide +kernel

private def box36647_4_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram104_left.bind (run row36647Orientation.signs 8 0x3120321031203210312021546152425185a6216586a461949154615242a621a6a465a2659564))).map Grid.toRows)
private def box36647_4_gram105_run0 : Option (Grid 11) := box36647_4_gram105_run0Rows.map Grid.ofRows
private theorem box36647_4_gram105_run0_eq : (box36647_4_gram104_left.bind (run row36647Orientation.signs 8 0x3120321031203210312021546152425185a6216586a461949154615242a621a6a465a2659564)) = box36647_4_gram105_run0 := by decide +kernel

private def box36647_4_gram105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram105_run0.bind (run row36647Orientation.signs 8 0x3120321031203210312021546152425185a6216586a4))).map Grid.toRows)
private def box36647_4_gram105_run8 : Option (Grid 11) := box36647_4_gram105_run8Rows.map Grid.ofRows
private theorem box36647_4_gram105_run8_eq : (box36647_4_gram105_run0.bind (run row36647Orientation.signs 8 0x3120321031203210312021546152425185a6216586a4)) = box36647_4_gram105_run8 := by decide +kernel

private def box36647_4_gram105_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram105_run8.bind (run row36647Orientation.signs 3 0x312032103120))).map Grid.toRows)
private def box36647_4_gram105_run16 : Option (Grid 11) := box36647_4_gram105_run16Rows.map Grid.ofRows
private theorem box36647_4_gram105_run16_eq : (box36647_4_gram105_run8.bind (run row36647Orientation.signs 3 0x312032103120)) = box36647_4_gram105_run16 := by decide +kernel

private theorem box36647_4_gram105_run : box36647_4_gram104_left.bind (run row36647Orientation.signs 19 0x3120321031203210312021546152425185a6216586a461949154615242a621a6a465a2659564) = box36647_4_gram105_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x3120321031203210312021546152425185a6216586a461949154615242a621a6a465a2659564 box36647_4_gram105_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x3120321031203210312021546152425185a6216586a4 box36647_4_gram105_run8_eq (box36647_4_gram105_run16_eq))

private def box36647_4_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram105_run16 0 0 4 5 (29759997443728) false).map Grid.toRows)
private def box36647_4_gram105_left : Option (Grid 11) := box36647_4_gram105_leftRows.map Grid.ofRows
private theorem box36647_4_gram105_left_eq : splitChild? row36647Orientation.signs box36647_4_gram105_run16 0 0 4 5 (29759997443728) false = box36647_4_gram105_left := by decide +kernel

private def box36647_4_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram105_run16 0 0 4 5 (29759997443728) true).map Grid.toRows)
private def box36647_4_gram105_right : Option (Grid 11) := box36647_4_gram105_rightRows.map Grid.ofRows
private theorem box36647_4_gram105_right_eq : splitChild? row36647Orientation.signs box36647_4_gram105_run16 0 0 4 5 (29759997443728) true = box36647_4_gram105_right := by decide +kernel

private def box36647_4_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram105_left.bind (run row36647Orientation.signs 8 0x6052502185a6865491546154215485a642a6869495648654645285a642a6a46586544251))).map Grid.toRows)
private def box36647_4_gram106_run0 : Option (Grid 11) := box36647_4_gram106_run0Rows.map Grid.ofRows
private theorem box36647_4_gram106_run0_eq : (box36647_4_gram105_left.bind (run row36647Orientation.signs 8 0x6052502185a6865491546154215485a642a6869495648654645285a642a6a46586544251)) = box36647_4_gram106_run0 := by decide +kernel

private def box36647_4_gram106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram106_run0.bind (run row36647Orientation.signs 8 0x6052502185a6865491546154215485a642a68694))).map Grid.toRows)
private def box36647_4_gram106_run8 : Option (Grid 11) := box36647_4_gram106_run8Rows.map Grid.ofRows
private theorem box36647_4_gram106_run8_eq : (box36647_4_gram106_run0.bind (run row36647Orientation.signs 8 0x6052502185a6865491546154215485a642a68694)) = box36647_4_gram106_run8 := by decide +kernel

private def box36647_4_gram106_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram106_run8.bind (run row36647Orientation.signs 2 0x60525021))).map Grid.toRows)
private def box36647_4_gram106_run16 : Option (Grid 11) := box36647_4_gram106_run16Rows.map Grid.ofRows
private theorem box36647_4_gram106_run16_eq : (box36647_4_gram106_run8.bind (run row36647Orientation.signs 2 0x60525021)) = box36647_4_gram106_run16 := by decide +kernel

private theorem box36647_4_gram106_run : box36647_4_gram105_left.bind (run row36647Orientation.signs 18 0x6052502185a6865491546154215485a642a6869495648654645285a642a6a46586544251) = box36647_4_gram106_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x6052502185a6865491546154215485a642a6869495648654645285a642a6a46586544251 box36647_4_gram106_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x6052502185a6865491546154215485a642a68694 box36647_4_gram106_run8_eq (box36647_4_gram106_run16_eq))

private def box36647_4_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram106_run16 0 0 5 6 (106655564436005) false).map Grid.toRows)
private def box36647_4_gram106_left : Option (Grid 11) := box36647_4_gram106_leftRows.map Grid.ofRows
private theorem box36647_4_gram106_left_eq : splitChild? row36647Orientation.signs box36647_4_gram106_run16 0 0 5 6 (106655564436005) false = box36647_4_gram106_left := by decide +kernel

private def box36647_4_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram106_run16 0 0 5 6 (106655564436005) true).map Grid.toRows)
private def box36647_4_gram106_right : Option (Grid 11) := box36647_4_gram106_rightRows.map Grid.ofRows
private theorem box36647_4_gram106_right_eq : splitChild? row36647Orientation.signs box36647_4_gram106_run16 0 0 5 6 (106655564436005) true = box36647_4_gram106_right := by decide +kernel

private def box36647_4_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram106_left.bind (run row36647Orientation.signs 8 0x20a5a085a065a08450848054854250424081405150218120821085a682a681a6a2654265216580658694819485649164865461546452615260525061))).map Grid.toRows)
private def box36647_4_gram107_run0 : Option (Grid 11) := box36647_4_gram107_run0Rows.map Grid.ofRows
private theorem box36647_4_gram107_run0_eq : (box36647_4_gram106_left.bind (run row36647Orientation.signs 8 0x20a5a085a065a08450848054854250424081405150218120821085a682a681a6a2654265216580658694819485649164865461546452615260525061)) = box36647_4_gram107_run0 := by decide +kernel

private def box36647_4_gram107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram107_run0.bind (run row36647Orientation.signs 8 0x20a5a085a065a08450848054854250424081405150218120821085a682a681a6a26542652165806586948194))).map Grid.toRows)
private def box36647_4_gram107_run8 : Option (Grid 11) := box36647_4_gram107_run8Rows.map Grid.ofRows
private theorem box36647_4_gram107_run8_eq : (box36647_4_gram107_run0.bind (run row36647Orientation.signs 8 0x20a5a085a065a08450848054854250424081405150218120821085a682a681a6a26542652165806586948194)) = box36647_4_gram107_run8 := by decide +kernel

private def box36647_4_gram107_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram107_run8.bind (run row36647Orientation.signs 8 0x20a5a085a065a08450848054854250424081405150218120821085a6))).map Grid.toRows)
private def box36647_4_gram107_run16 : Option (Grid 11) := box36647_4_gram107_run16Rows.map Grid.ofRows
private theorem box36647_4_gram107_run16_eq : (box36647_4_gram107_run8.bind (run row36647Orientation.signs 8 0x20a5a085a065a08450848054854250424081405150218120821085a6)) = box36647_4_gram107_run16 := by decide +kernel

private def box36647_4_gram107_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram107_run16.bind (run row36647Orientation.signs 6 0x20a5a085a065a08450848054))).map Grid.toRows)
private def box36647_4_gram107_run24 : Option (Grid 11) := box36647_4_gram107_run24Rows.map Grid.ofRows
private theorem box36647_4_gram107_run24_eq : (box36647_4_gram107_run16.bind (run row36647Orientation.signs 6 0x20a5a085a065a08450848054)) = box36647_4_gram107_run24 := by decide +kernel

private theorem box36647_4_gram107_run : box36647_4_gram106_left.bind (run row36647Orientation.signs 30 0x20a5a085a065a08450848054854250424081405150218120821085a682a681a6a2654265216580658694819485649164865461546452615260525061) = box36647_4_gram107_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x20a5a085a065a08450848054854250424081405150218120821085a682a681a6a2654265216580658694819485649164865461546452615260525061 box36647_4_gram107_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x20a5a085a065a08450848054854250424081405150218120821085a682a681a6a26542652165806586948194 box36647_4_gram107_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x20a5a085a065a08450848054854250424081405150218120821085a6 box36647_4_gram107_run16_eq (box36647_4_gram107_run24_eq)))

def box36647_4_gram107 : Tree 11 := .close 30 0x20a5a085a065a08450848054854250424081405150218120821085a682a681a6a2654265216580658694819485649164865461546452615260525061
private theorem box36647_4_gram107_checked : box36647_4_gram107.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram106_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram107_run (by decide +kernel)

private def box36647_4_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram106_right.bind (run row36647Orientation.signs 8 0x8073874280427042408140518120821082a681a67495a26542658065869481949564916486546452615260525061))).map Grid.toRows)
private def box36647_4_gram108_run0 : Option (Grid 11) := box36647_4_gram108_run0Rows.map Grid.ofRows
private theorem box36647_4_gram108_run0_eq : (box36647_4_gram106_right.bind (run row36647Orientation.signs 8 0x8073874280427042408140518120821082a681a67495a26542658065869481949564916486546452615260525061)) = box36647_4_gram108_run0 := by decide +kernel

private def box36647_4_gram108_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram108_run0.bind (run row36647Orientation.signs 8 0x8073874280427042408140518120821082a681a67495a265426580658694))).map Grid.toRows)
private def box36647_4_gram108_run8 : Option (Grid 11) := box36647_4_gram108_run8Rows.map Grid.ofRows
private theorem box36647_4_gram108_run8_eq : (box36647_4_gram108_run0.bind (run row36647Orientation.signs 8 0x8073874280427042408140518120821082a681a67495a265426580658694)) = box36647_4_gram108_run8 := by decide +kernel

private def box36647_4_gram108_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram108_run8.bind (run row36647Orientation.signs 7 0x8073874280427042408140518120))).map Grid.toRows)
private def box36647_4_gram108_run16 : Option (Grid 11) := box36647_4_gram108_run16Rows.map Grid.ofRows
private theorem box36647_4_gram108_run16_eq : (box36647_4_gram108_run8.bind (run row36647Orientation.signs 7 0x8073874280427042408140518120)) = box36647_4_gram108_run16 := by decide +kernel

private theorem box36647_4_gram108_run : box36647_4_gram106_right.bind (run row36647Orientation.signs 23 0x8073874280427042408140518120821082a681a67495a26542658065869481949564916486546452615260525061) = box36647_4_gram108_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x8073874280427042408140518120821082a681a67495a26542658065869481949564916486546452615260525061 box36647_4_gram108_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x8073874280427042408140518120821082a681a67495a265426580658694 box36647_4_gram108_run8_eq (box36647_4_gram108_run16_eq))

def box36647_4_gram108 : Tree 11 := .close 23 0x8073874280427042408140518120821082a681a67495a26542658065869481949564916486546452615260525061
private theorem box36647_4_gram108_checked : box36647_4_gram108.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram106_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram108_run (by decide +kernel)

def box36647_4_gram106 : Tree 11 := .split 18 0x6052502185a6865491546154215485a642a6869495648654645285a642a6a46586544251 5 6 (106655564436005) box36647_4_gram107 box36647_4_gram108
private theorem box36647_4_gram106_checked : box36647_4_gram106.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram105_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram106_run box36647_4_gram106_left_eq box36647_4_gram106_right_eq box36647_4_gram107_checked box36647_4_gram108_checked

private def box36647_4_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram105_right.bind (run row36647Orientation.signs 8 0x435131203210539795649354325443826452534231208210539742a6935432549382438295418041821043a8a498539782a6918498649564865481549382a9618041821085a682a6a165869491849864865492548154645240518041502185a642a6a4658694956486548154215464524051502185a642a6a4658694a96486542154645285a642a681a6a465869486546154645242513210))).map Grid.toRows)
private def box36647_4_gram109_run0 : Option (Grid 11) := box36647_4_gram109_run0Rows.map Grid.ofRows
private theorem box36647_4_gram109_run0_eq : (box36647_4_gram105_right.bind (run row36647Orientation.signs 8 0x435131203210539795649354325443826452534231208210539742a6935432549382438295418041821043a8a498539782a6918498649564865481549382a9618041821085a682a6a165869491849864865492548154645240518041502185a642a6a4658694956486548154215464524051502185a642a6a4658694a96486542154645285a642a681a6a465869486546154645242513210)) = box36647_4_gram109_run0 := by decide +kernel

private def box36647_4_gram109_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram109_run0.bind (run row36647Orientation.signs 8 0x435131203210539795649354325443826452534231208210539742a6935432549382438295418041821043a8a498539782a6918498649564865481549382a9618041821085a682a6a165869491849864865492548154645240518041502185a642a6a4658694956486548154215464524051502185a642a6a4658694a96486542154645285a642a6))).map Grid.toRows)
private def box36647_4_gram109_run8 : Option (Grid 11) := box36647_4_gram109_run8Rows.map Grid.ofRows
private theorem box36647_4_gram109_run8_eq : (box36647_4_gram109_run0.bind (run row36647Orientation.signs 8 0x435131203210539795649354325443826452534231208210539742a6935432549382438295418041821043a8a498539782a6918498649564865481549382a9618041821085a682a6a165869491849864865492548154645240518041502185a642a6a4658694956486548154215464524051502185a642a6a4658694a96486542154645285a642a6)) = box36647_4_gram109_run8 := by decide +kernel

private def box36647_4_gram109_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram109_run8.bind (run row36647Orientation.signs 8 0x435131203210539795649354325443826452534231208210539742a6935432549382438295418041821043a8a498539782a6918498649564865481549382a9618041821085a682a6a165869491849864865492548154645240518041502185a642a6a4658694956486548154215464524051502185a642a6))).map Grid.toRows)
private def box36647_4_gram109_run16 : Option (Grid 11) := box36647_4_gram109_run16Rows.map Grid.ofRows
private theorem box36647_4_gram109_run16_eq : (box36647_4_gram109_run8.bind (run row36647Orientation.signs 8 0x435131203210539795649354325443826452534231208210539742a6935432549382438295418041821043a8a498539782a6918498649564865481549382a9618041821085a682a6a165869491849864865492548154645240518041502185a642a6a4658694956486548154215464524051502185a642a6)) = box36647_4_gram109_run16 := by decide +kernel

private def box36647_4_gram109_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram109_run16.bind (run row36647Orientation.signs 8 0x435131203210539795649354325443826452534231208210539742a6935432549382438295418041821043a8a498539782a6918498649564865481549382a9618041821085a682a6a165869491849864865492548154645240518041502185a642a6a46586949564))).map Grid.toRows)
private def box36647_4_gram109_run24 : Option (Grid 11) := box36647_4_gram109_run24Rows.map Grid.ofRows
private theorem box36647_4_gram109_run24_eq : (box36647_4_gram109_run16.bind (run row36647Orientation.signs 8 0x435131203210539795649354325443826452534231208210539742a6935432549382438295418041821043a8a498539782a6918498649564865481549382a9618041821085a682a6a165869491849864865492548154645240518041502185a642a6a46586949564)) = box36647_4_gram109_run24 := by decide +kernel

private def box36647_4_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram109_run24.bind (run row36647Orientation.signs 8 0x435131203210539795649354325443826452534231208210539742a6935432549382438295418041821043a8a498539782a6918498649564865481549382a9618041821085a682a6a1658694918498648654925481546452))).map Grid.toRows)
private def box36647_4_gram109_run32 : Option (Grid 11) := box36647_4_gram109_run32Rows.map Grid.ofRows
private theorem box36647_4_gram109_run32_eq : (box36647_4_gram109_run24.bind (run row36647Orientation.signs 8 0x435131203210539795649354325443826452534231208210539742a6935432549382438295418041821043a8a498539782a6918498649564865481549382a9618041821085a682a6a1658694918498648654925481546452)) = box36647_4_gram109_run32 := by decide +kernel

private def box36647_4_gram109_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram109_run32.bind (run row36647Orientation.signs 8 0x435131203210539795649354325443826452534231208210539742a6935432549382438295418041821043a8a498539782a6918498649564865481549382a9618041821085a682a6))).map Grid.toRows)
private def box36647_4_gram109_run40 : Option (Grid 11) := box36647_4_gram109_run40Rows.map Grid.ofRows
private theorem box36647_4_gram109_run40_eq : (box36647_4_gram109_run32.bind (run row36647Orientation.signs 8 0x435131203210539795649354325443826452534231208210539742a6935432549382438295418041821043a8a498539782a6918498649564865481549382a9618041821085a682a6)) = box36647_4_gram109_run40 := by decide +kernel

private def box36647_4_gram109_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram109_run40.bind (run row36647Orientation.signs 8 0x435131203210539795649354325443826452534231208210539742a6935432549382438295418041821043a8a498539782a6918498649564))).map Grid.toRows)
private def box36647_4_gram109_run48 : Option (Grid 11) := box36647_4_gram109_run48Rows.map Grid.ofRows
private theorem box36647_4_gram109_run48_eq : (box36647_4_gram109_run40.bind (run row36647Orientation.signs 8 0x435131203210539795649354325443826452534231208210539742a6935432549382438295418041821043a8a498539782a6918498649564)) = box36647_4_gram109_run48 := by decide +kernel

private def box36647_4_gram109_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram109_run48.bind (run row36647Orientation.signs 8 0x435131203210539795649354325443826452534231208210539742a6935432549382438295418041))).map Grid.toRows)
private def box36647_4_gram109_run56 : Option (Grid 11) := box36647_4_gram109_run56Rows.map Grid.ofRows
private theorem box36647_4_gram109_run56_eq : (box36647_4_gram109_run48.bind (run row36647Orientation.signs 8 0x435131203210539795649354325443826452534231208210539742a6935432549382438295418041)) = box36647_4_gram109_run56 := by decide +kernel

private def box36647_4_gram109_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram109_run56.bind (run row36647Orientation.signs 8 0x435131203210539795649354325443826452534231208210))).map Grid.toRows)
private def box36647_4_gram109_run64 : Option (Grid 11) := box36647_4_gram109_run64Rows.map Grid.ofRows
private theorem box36647_4_gram109_run64_eq : (box36647_4_gram109_run56.bind (run row36647Orientation.signs 8 0x435131203210539795649354325443826452534231208210)) = box36647_4_gram109_run64 := by decide +kernel

private def box36647_4_gram109_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram109_run64.bind (run row36647Orientation.signs 4 0x4351312032105397))).map Grid.toRows)
private def box36647_4_gram109_run72 : Option (Grid 11) := box36647_4_gram109_run72Rows.map Grid.ofRows
private theorem box36647_4_gram109_run72_eq : (box36647_4_gram109_run64.bind (run row36647Orientation.signs 4 0x4351312032105397)) = box36647_4_gram109_run72 := by decide +kernel

private theorem box36647_4_gram109_run : box36647_4_gram105_right.bind (run row36647Orientation.signs 76 0x435131203210539795649354325443826452534231208210539742a6935432549382438295418041821043a8a498539782a6918498649564865481549382a9618041821085a682a6a165869491849864865492548154645240518041502185a642a6a4658694956486548154215464524051502185a642a6a4658694a96486542154645285a642a681a6a465869486546154645242513210) = box36647_4_gram109_run72 :=
  run_from_eq row36647Orientation.signs 8 68 0x435131203210539795649354325443826452534231208210539742a6935432549382438295418041821043a8a498539782a6918498649564865481549382a9618041821085a682a6a165869491849864865492548154645240518041502185a642a6a4658694956486548154215464524051502185a642a6a4658694a96486542154645285a642a681a6a465869486546154645242513210 box36647_4_gram109_run0_eq (run_from_eq row36647Orientation.signs 8 60 0x435131203210539795649354325443826452534231208210539742a6935432549382438295418041821043a8a498539782a6918498649564865481549382a9618041821085a682a6a165869491849864865492548154645240518041502185a642a6a4658694956486548154215464524051502185a642a6a4658694a96486542154645285a642a6 box36647_4_gram109_run8_eq (run_from_eq row36647Orientation.signs 8 52 0x435131203210539795649354325443826452534231208210539742a6935432549382438295418041821043a8a498539782a6918498649564865481549382a9618041821085a682a6a165869491849864865492548154645240518041502185a642a6a4658694956486548154215464524051502185a642a6 box36647_4_gram109_run16_eq (run_from_eq row36647Orientation.signs 8 44 0x435131203210539795649354325443826452534231208210539742a6935432549382438295418041821043a8a498539782a6918498649564865481549382a9618041821085a682a6a165869491849864865492548154645240518041502185a642a6a46586949564 box36647_4_gram109_run24_eq (run_from_eq row36647Orientation.signs 8 36 0x435131203210539795649354325443826452534231208210539742a6935432549382438295418041821043a8a498539782a6918498649564865481549382a9618041821085a682a6a1658694918498648654925481546452 box36647_4_gram109_run32_eq (run_from_eq row36647Orientation.signs 8 28 0x435131203210539795649354325443826452534231208210539742a6935432549382438295418041821043a8a498539782a6918498649564865481549382a9618041821085a682a6 box36647_4_gram109_run40_eq (run_from_eq row36647Orientation.signs 8 20 0x435131203210539795649354325443826452534231208210539742a6935432549382438295418041821043a8a498539782a6918498649564 box36647_4_gram109_run48_eq (run_from_eq row36647Orientation.signs 8 12 0x435131203210539795649354325443826452534231208210539742a6935432549382438295418041 box36647_4_gram109_run56_eq (run_from_eq row36647Orientation.signs 8 4 0x435131203210539795649354325443826452534231208210 box36647_4_gram109_run64_eq (box36647_4_gram109_run72_eq)))))))))

def box36647_4_gram109 : Tree 11 := .close 76 0x435131203210539795649354325443826452534231208210539742a6935432549382438295418041821043a8a498539782a6918498649564865481549382a9618041821085a682a6a165869491849864865492548154645240518041502185a642a6a4658694956486548154215464524051502185a642a6a4658694a96486542154645285a642a681a6a465869486546154645242513210
private theorem box36647_4_gram109_checked : box36647_4_gram109.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram105_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram109_run (by decide +kernel)

def box36647_4_gram105 : Tree 11 := .split 19 0x3120321031203210312021546152425185a6216586a461949154615242a621a6a465a2659564 4 5 (29759997443728) box36647_4_gram106 box36647_4_gram109
private theorem box36647_4_gram105_checked : box36647_4_gram105.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram104_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram105_run box36647_4_gram105_left_eq box36647_4_gram105_right_eq box36647_4_gram106_checked box36647_4_gram109_checked

private def box36647_4_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram104_right.bind (run row36647Orientation.signs 3 0x42a6a2655062))).map Grid.toRows)
private def box36647_4_gram110_run0 : Option (Grid 11) := box36647_4_gram110_run0Rows.map Grid.ofRows
private theorem box36647_4_gram110_run0_eq : (box36647_4_gram104_right.bind (run row36647Orientation.signs 3 0x42a6a2655062)) = box36647_4_gram110_run0 := by decide +kernel

private theorem box36647_4_gram110_run : box36647_4_gram104_right.bind (run row36647Orientation.signs 3 0x42a6a2655062) = box36647_4_gram110_run0 :=
  box36647_4_gram110_run0_eq

private def box36647_4_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram110_run0 0 0 4 5 (29759997443728) false).map Grid.toRows)
private def box36647_4_gram110_left : Option (Grid 11) := box36647_4_gram110_leftRows.map Grid.ofRows
private theorem box36647_4_gram110_left_eq : splitChild? row36647Orientation.signs box36647_4_gram110_run0 0 0 4 5 (29759997443728) false = box36647_4_gram110_left := by decide +kernel

private def box36647_4_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram110_run0 0 0 4 5 (29759997443728) true).map Grid.toRows)
private def box36647_4_gram110_right : Option (Grid 11) := box36647_4_gram110_rightRows.map Grid.ofRows
private theorem box36647_4_gram110_right_eq : splitChild? row36647Orientation.signs box36647_4_gram110_run0 0 0 4 5 (29759997443728) true = box36647_4_gram110_right := by decide +kernel

private def box36647_4_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram110_left.bind (run row36647Orientation.signs 8 0x85a686a4a465869421546452a05242512165615221a661949154426595644051))).map Grid.toRows)
private def box36647_4_gram111_run0 : Option (Grid 11) := box36647_4_gram111_run0Rows.map Grid.ofRows
private theorem box36647_4_gram111_run0_eq : (box36647_4_gram110_left.bind (run row36647Orientation.signs 8 0x85a686a4a465869421546452a05242512165615221a661949154426595644051)) = box36647_4_gram111_run0 := by decide +kernel

private def box36647_4_gram111_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram111_run0.bind (run row36647Orientation.signs 8 0x85a686a4a465869421546452a0524251))).map Grid.toRows)
private def box36647_4_gram111_run8 : Option (Grid 11) := box36647_4_gram111_run8Rows.map Grid.ofRows
private theorem box36647_4_gram111_run8_eq : (box36647_4_gram111_run0.bind (run row36647Orientation.signs 8 0x85a686a4a465869421546452a0524251)) = box36647_4_gram111_run8 := by decide +kernel

private theorem box36647_4_gram111_run : box36647_4_gram110_left.bind (run row36647Orientation.signs 16 0x85a686a4a465869421546452a05242512165615221a661949154426595644051) = box36647_4_gram111_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x85a686a4a465869421546452a05242512165615221a661949154426595644051 box36647_4_gram111_run0_eq (box36647_4_gram111_run8_eq)

private def box36647_4_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram111_run8 0 0 5 6 (132287420100097) false).map Grid.toRows)
private def box36647_4_gram111_left : Option (Grid 11) := box36647_4_gram111_leftRows.map Grid.ofRows
private theorem box36647_4_gram111_left_eq : splitChild? row36647Orientation.signs box36647_4_gram111_run8 0 0 5 6 (132287420100097) false = box36647_4_gram111_left := by decide +kernel

private def box36647_4_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram111_run8 0 0 5 6 (132287420100097) true).map Grid.toRows)
private def box36647_4_gram111_right : Option (Grid 11) := box36647_4_gram111_rightRows.map Grid.ofRows
private theorem box36647_4_gram111_right_eq : splitChild? row36647Orientation.signs box36647_4_gram111_run8 0 0 5 6 (132287420100097) true = box36647_4_gram111_right := by decide +kernel

private def box36647_4_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram111_left.bind (run row36647Orientation.signs 8 0x40a84085806550848654805460524081a061506140518041a021502185a681a6a165216586948654615464526152))).map Grid.toRows)
private def box36647_4_gram112_run0 : Option (Grid 11) := box36647_4_gram112_run0Rows.map Grid.ofRows
private theorem box36647_4_gram112_run0_eq : (box36647_4_gram111_left.bind (run row36647Orientation.signs 8 0x40a84085806550848654805460524081a061506140518041a021502185a681a6a165216586948654615464526152)) = box36647_4_gram112_run0 := by decide +kernel

private def box36647_4_gram112_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram112_run0.bind (run row36647Orientation.signs 8 0x40a84085806550848654805460524081a061506140518041a021502185a6))).map Grid.toRows)
private def box36647_4_gram112_run8 : Option (Grid 11) := box36647_4_gram112_run8Rows.map Grid.ofRows
private theorem box36647_4_gram112_run8_eq : (box36647_4_gram112_run0.bind (run row36647Orientation.signs 8 0x40a84085806550848654805460524081a061506140518041a021502185a6)) = box36647_4_gram112_run8 := by decide +kernel

private def box36647_4_gram112_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram112_run8.bind (run row36647Orientation.signs 7 0x40a8408580655084865480546052))).map Grid.toRows)
private def box36647_4_gram112_run16 : Option (Grid 11) := box36647_4_gram112_run16Rows.map Grid.ofRows
private theorem box36647_4_gram112_run16_eq : (box36647_4_gram112_run8.bind (run row36647Orientation.signs 7 0x40a8408580655084865480546052)) = box36647_4_gram112_run16 := by decide +kernel

private theorem box36647_4_gram112_run : box36647_4_gram111_left.bind (run row36647Orientation.signs 23 0x40a84085806550848654805460524081a061506140518041a021502185a681a6a165216586948654615464526152) = box36647_4_gram112_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x40a84085806550848654805460524081a061506140518041a021502185a681a6a165216586948654615464526152 box36647_4_gram112_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x40a84085806550848654805460524081a061506140518041a021502185a6 box36647_4_gram112_run8_eq (box36647_4_gram112_run16_eq))

def box36647_4_gram112 : Tree 11 := .close 23 0x40a84085806550848654805460524081a061506140518041a021502185a681a6a165216586948654615464526152
private theorem box36647_4_gram112_checked : box36647_4_gram112.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram111_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram112_run (by decide +kernel)

private def box36647_4_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram111_right.bind (run row36647Orientation.signs 8 0x40854065508450424081812085a682a681a68065869486546452605250614051502185a6a265426521658654615464526152))).map Grid.toRows)
private def box36647_4_gram113_run0 : Option (Grid 11) := box36647_4_gram113_run0Rows.map Grid.ofRows
private theorem box36647_4_gram113_run0_eq : (box36647_4_gram111_right.bind (run row36647Orientation.signs 8 0x40854065508450424081812085a682a681a68065869486546452605250614051502185a6a265426521658654615464526152)) = box36647_4_gram113_run0 := by decide +kernel

private def box36647_4_gram113_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram113_run0.bind (run row36647Orientation.signs 8 0x40854065508450424081812085a682a681a680658694865464526052506140515021))).map Grid.toRows)
private def box36647_4_gram113_run8 : Option (Grid 11) := box36647_4_gram113_run8Rows.map Grid.ofRows
private theorem box36647_4_gram113_run8_eq : (box36647_4_gram113_run0.bind (run row36647Orientation.signs 8 0x40854065508450424081812085a682a681a680658694865464526052506140515021)) = box36647_4_gram113_run8 := by decide +kernel

private def box36647_4_gram113_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram113_run8.bind (run row36647Orientation.signs 8 0x40854065508450424081812085a682a681a6))).map Grid.toRows)
private def box36647_4_gram113_run16 : Option (Grid 11) := box36647_4_gram113_run16Rows.map Grid.ofRows
private theorem box36647_4_gram113_run16_eq : (box36647_4_gram113_run8.bind (run row36647Orientation.signs 8 0x40854065508450424081812085a682a681a6)) = box36647_4_gram113_run16 := by decide +kernel

private def box36647_4_gram113_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram113_run16.bind (run row36647Orientation.signs 1 0x4085))).map Grid.toRows)
private def box36647_4_gram113_run24 : Option (Grid 11) := box36647_4_gram113_run24Rows.map Grid.ofRows
private theorem box36647_4_gram113_run24_eq : (box36647_4_gram113_run16.bind (run row36647Orientation.signs 1 0x4085)) = box36647_4_gram113_run24 := by decide +kernel

private theorem box36647_4_gram113_run : box36647_4_gram111_right.bind (run row36647Orientation.signs 25 0x40854065508450424081812085a682a681a68065869486546452605250614051502185a6a265426521658654615464526152) = box36647_4_gram113_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x40854065508450424081812085a682a681a68065869486546452605250614051502185a6a265426521658654615464526152 box36647_4_gram113_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x40854065508450424081812085a682a681a680658694865464526052506140515021 box36647_4_gram113_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x40854065508450424081812085a682a681a6 box36647_4_gram113_run16_eq (box36647_4_gram113_run24_eq)))

def box36647_4_gram113 : Tree 11 := .close 25 0x40854065508450424081812085a682a681a68065869486546452605250614051502185a6a265426521658654615464526152
private theorem box36647_4_gram113_checked : box36647_4_gram113.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram111_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram113_run (by decide +kernel)

def box36647_4_gram111 : Tree 11 := .split 16 0x85a686a4a465869421546452a05242512165615221a661949154426595644051 5 6 (132287420100097) box36647_4_gram112 box36647_4_gram113
private theorem box36647_4_gram111_checked : box36647_4_gram111.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram110_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram111_run box36647_4_gram111_left_eq box36647_4_gram111_right_eq box36647_4_gram112_checked box36647_4_gram113_checked

private def box36647_4_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram110_right.bind (run row36647Orientation.signs 8 0x21a66194915495646452425121a661949154426595644051))).map Grid.toRows)
private def box36647_4_gram114_run0 : Option (Grid 11) := box36647_4_gram114_run0Rows.map Grid.ofRows
private theorem box36647_4_gram114_run0_eq : (box36647_4_gram110_right.bind (run row36647Orientation.signs 8 0x21a66194915495646452425121a661949154426595644051)) = box36647_4_gram114_run0 := by decide +kernel

private def box36647_4_gram114_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram114_run0.bind (run row36647Orientation.signs 4 0x21a6619491549564))).map Grid.toRows)
private def box36647_4_gram114_run8 : Option (Grid 11) := box36647_4_gram114_run8Rows.map Grid.ofRows
private theorem box36647_4_gram114_run8_eq : (box36647_4_gram114_run0.bind (run row36647Orientation.signs 4 0x21a6619491549564)) = box36647_4_gram114_run8 := by decide +kernel

private theorem box36647_4_gram114_run : box36647_4_gram110_right.bind (run row36647Orientation.signs 12 0x21a66194915495646452425121a661949154426595644051) = box36647_4_gram114_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x21a66194915495646452425121a661949154426595644051 box36647_4_gram114_run0_eq (box36647_4_gram114_run8_eq)

private def box36647_4_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram114_run8 0 0 5 6 (132287420100097) false).map Grid.toRows)
private def box36647_4_gram114_left : Option (Grid 11) := box36647_4_gram114_leftRows.map Grid.ofRows
private theorem box36647_4_gram114_left_eq : splitChild? row36647Orientation.signs box36647_4_gram114_run8 0 0 5 6 (132287420100097) false = box36647_4_gram114_left := by decide +kernel

private def box36647_4_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram114_run8 0 0 5 6 (132287420100097) true).map Grid.toRows)
private def box36647_4_gram114_right : Option (Grid 11) := box36647_4_gram114_rightRows.map Grid.ofRows
private theorem box36647_4_gram114_right_eq : splitChild? row36647Orientation.signs box36647_4_gram114_run8 0 0 5 6 (132287420100097) true = box36647_4_gram114_right := by decide +kernel

private def box36647_4_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram114_left.bind (run row36647Orientation.signs 8 0x814040a881a6a1658694a0848054a452645261524081425140518041a021502185a681a6a465a2654265a16521658694615464526152a052))).map Grid.toRows)
private def box36647_4_gram115_run0 : Option (Grid 11) := box36647_4_gram115_run0Rows.map Grid.ofRows
private theorem box36647_4_gram115_run0_eq : (box36647_4_gram114_left.bind (run row36647Orientation.signs 8 0x814040a881a6a1658694a0848054a452645261524081425140518041a021502185a681a6a465a2654265a16521658694615464526152a052)) = box36647_4_gram115_run0 := by decide +kernel

private def box36647_4_gram115_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram115_run0.bind (run row36647Orientation.signs 8 0x814040a881a6a1658694a0848054a452645261524081425140518041a021502185a681a6a465a265))).map Grid.toRows)
private def box36647_4_gram115_run8 : Option (Grid 11) := box36647_4_gram115_run8Rows.map Grid.ofRows
private theorem box36647_4_gram115_run8_eq : (box36647_4_gram115_run0.bind (run row36647Orientation.signs 8 0x814040a881a6a1658694a0848054a452645261524081425140518041a021502185a681a6a465a265)) = box36647_4_gram115_run8 := by decide +kernel

private def box36647_4_gram115_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram115_run8.bind (run row36647Orientation.signs 8 0x814040a881a6a1658694a0848054a4526452615240814251))).map Grid.toRows)
private def box36647_4_gram115_run16 : Option (Grid 11) := box36647_4_gram115_run16Rows.map Grid.ofRows
private theorem box36647_4_gram115_run16_eq : (box36647_4_gram115_run8.bind (run row36647Orientation.signs 8 0x814040a881a6a1658694a0848054a4526452615240814251)) = box36647_4_gram115_run16 := by decide +kernel

private def box36647_4_gram115_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram115_run16.bind (run row36647Orientation.signs 4 0x814040a881a6a165))).map Grid.toRows)
private def box36647_4_gram115_run24 : Option (Grid 11) := box36647_4_gram115_run24Rows.map Grid.ofRows
private theorem box36647_4_gram115_run24_eq : (box36647_4_gram115_run16.bind (run row36647Orientation.signs 4 0x814040a881a6a165)) = box36647_4_gram115_run24 := by decide +kernel

private theorem box36647_4_gram115_run : box36647_4_gram114_left.bind (run row36647Orientation.signs 28 0x814040a881a6a1658694a0848054a452645261524081425140518041a021502185a681a6a465a2654265a16521658694615464526152a052) = box36647_4_gram115_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x814040a881a6a1658694a0848054a452645261524081425140518041a021502185a681a6a465a2654265a16521658694615464526152a052 box36647_4_gram115_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x814040a881a6a1658694a0848054a452645261524081425140518041a021502185a681a6a465a265 box36647_4_gram115_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x814040a881a6a1658694a0848054a4526452615240814251 box36647_4_gram115_run16_eq (box36647_4_gram115_run24_eq)))

def box36647_4_gram115 : Tree 11 := .close 28 0x814040a881a6a1658694a0848054a452645261524081425140518041a021502185a681a6a465a2654265a16521658694615464526152a052
private theorem box36647_4_gram115_checked : box36647_4_gram115.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram114_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram115_run (by decide +kernel)

private def box36647_4_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram114_right.bind (run row36647Orientation.signs 8 0x9420421090a840a8a084985490544081a9618041a02185a681a6a165865491546154615240519041502185a686a4869495642154a45264524251a465a265426521656152a052))).map Grid.toRows)
private def box36647_4_gram116_run0 : Option (Grid 11) := box36647_4_gram116_run0Rows.map Grid.ofRows
private theorem box36647_4_gram116_run0_eq : (box36647_4_gram114_right.bind (run row36647Orientation.signs 8 0x9420421090a840a8a084985490544081a9618041a02185a681a6a165865491546154615240519041502185a686a4869495642154a45264524251a465a265426521656152a052)) = box36647_4_gram116_run0 := by decide +kernel

private def box36647_4_gram116_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram116_run0.bind (run row36647Orientation.signs 8 0x9420421090a840a8a084985490544081a9618041a02185a681a6a165865491546154615240519041502185a686a4869495642154a452))).map Grid.toRows)
private def box36647_4_gram116_run8 : Option (Grid 11) := box36647_4_gram116_run8Rows.map Grid.ofRows
private theorem box36647_4_gram116_run8_eq : (box36647_4_gram116_run0.bind (run row36647Orientation.signs 8 0x9420421090a840a8a084985490544081a9618041a02185a681a6a165865491546154615240519041502185a686a4869495642154a452)) = box36647_4_gram116_run8 := by decide +kernel

private def box36647_4_gram116_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram116_run8.bind (run row36647Orientation.signs 8 0x9420421090a840a8a084985490544081a9618041a02185a681a6a16586549154615461524051))).map Grid.toRows)
private def box36647_4_gram116_run16 : Option (Grid 11) := box36647_4_gram116_run16Rows.map Grid.ofRows
private theorem box36647_4_gram116_run16_eq : (box36647_4_gram116_run8.bind (run row36647Orientation.signs 8 0x9420421090a840a8a084985490544081a9618041a02185a681a6a16586549154615461524051)) = box36647_4_gram116_run16 := by decide +kernel

private def box36647_4_gram116_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram116_run16.bind (run row36647Orientation.signs 8 0x9420421090a840a8a084985490544081a9618041a021))).map Grid.toRows)
private def box36647_4_gram116_run24 : Option (Grid 11) := box36647_4_gram116_run24Rows.map Grid.ofRows
private theorem box36647_4_gram116_run24_eq : (box36647_4_gram116_run16.bind (run row36647Orientation.signs 8 0x9420421090a840a8a084985490544081a9618041a021)) = box36647_4_gram116_run24 := by decide +kernel

private def box36647_4_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram116_run24.bind (run row36647Orientation.signs 3 0x9420421090a8))).map Grid.toRows)
private def box36647_4_gram116_run32 : Option (Grid 11) := box36647_4_gram116_run32Rows.map Grid.ofRows
private theorem box36647_4_gram116_run32_eq : (box36647_4_gram116_run24.bind (run row36647Orientation.signs 3 0x9420421090a8)) = box36647_4_gram116_run32 := by decide +kernel

private theorem box36647_4_gram116_run : box36647_4_gram114_right.bind (run row36647Orientation.signs 35 0x9420421090a840a8a084985490544081a9618041a02185a681a6a165865491546154615240519041502185a686a4869495642154a45264524251a465a265426521656152a052) = box36647_4_gram116_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x9420421090a840a8a084985490544081a9618041a02185a681a6a165865491546154615240519041502185a686a4869495642154a45264524251a465a265426521656152a052 box36647_4_gram116_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x9420421090a840a8a084985490544081a9618041a02185a681a6a165865491546154615240519041502185a686a4869495642154a452 box36647_4_gram116_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x9420421090a840a8a084985490544081a9618041a02185a681a6a16586549154615461524051 box36647_4_gram116_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x9420421090a840a8a084985490544081a9618041a021 box36647_4_gram116_run24_eq (box36647_4_gram116_run32_eq))))

def box36647_4_gram116 : Tree 11 := .close 35 0x9420421090a840a8a084985490544081a9618041a02185a681a6a165865491546154615240519041502185a686a4869495642154a45264524251a465a265426521656152a052
private theorem box36647_4_gram116_checked : box36647_4_gram116.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram114_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram116_run (by decide +kernel)

def box36647_4_gram114 : Tree 11 := .split 12 0x21a66194915495646452425121a661949154426595644051 5 6 (132287420100097) box36647_4_gram115 box36647_4_gram116
private theorem box36647_4_gram114_checked : box36647_4_gram114.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram110_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram114_run box36647_4_gram114_left_eq box36647_4_gram114_right_eq box36647_4_gram115_checked box36647_4_gram116_checked

def box36647_4_gram110 : Tree 11 := .split 3 0x42a6a2655062 4 5 (29759997443728) box36647_4_gram111 box36647_4_gram114
private theorem box36647_4_gram110_checked : box36647_4_gram110.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram104_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram110_run box36647_4_gram110_left_eq box36647_4_gram110_right_eq box36647_4_gram111_checked box36647_4_gram114_checked

def box36647_4_gram104 : Tree 11 := .split 4 0x61949154a4968694 5 6 (119471492268051) box36647_4_gram105 box36647_4_gram110
private theorem box36647_4_gram104_checked : box36647_4_gram104.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram103_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram104_run box36647_4_gram104_left_eq box36647_4_gram104_right_eq box36647_4_gram105_checked box36647_4_gram110_checked

private def box36647_4_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram103_right.bind (run row36647Orientation.signs 6 0x21a661949154615242a69564))).map Grid.toRows)
private def box36647_4_gram117_run0 : Option (Grid 11) := box36647_4_gram117_run0Rows.map Grid.ofRows
private theorem box36647_4_gram117_run0_eq : (box36647_4_gram103_right.bind (run row36647Orientation.signs 6 0x21a661949154615242a69564)) = box36647_4_gram117_run0 := by decide +kernel

private theorem box36647_4_gram117_run : box36647_4_gram103_right.bind (run row36647Orientation.signs 6 0x21a661949154615242a69564) = box36647_4_gram117_run0 :=
  box36647_4_gram117_run0_eq

private def box36647_4_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram117_run0 0 0 5 6 (119471492268051) false).map Grid.toRows)
private def box36647_4_gram117_left : Option (Grid 11) := box36647_4_gram117_leftRows.map Grid.ofRows
private theorem box36647_4_gram117_left_eq : splitChild? row36647Orientation.signs box36647_4_gram117_run0 0 0 5 6 (119471492268051) false = box36647_4_gram117_left := by decide +kernel

private def box36647_4_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram117_run0 0 0 5 6 (119471492268051) true).map Grid.toRows)
private def box36647_4_gram117_right : Option (Grid 11) := box36647_4_gram117_rightRows.map Grid.ofRows
private theorem box36647_4_gram117_right_eq : splitChild? row36647Orientation.signs box36647_4_gram117_run0 0 0 5 6 (119471492268051) true = box36647_4_gram117_right := by decide +kernel

private def box36647_4_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram117_left.bind (run row36647Orientation.signs 6 0x6542425142a6a46521656152))).map Grid.toRows)
private def box36647_4_gram118_run0 : Option (Grid 11) := box36647_4_gram118_run0Rows.map Grid.ofRows
private theorem box36647_4_gram118_run0_eq : (box36647_4_gram117_left.bind (run row36647Orientation.signs 6 0x6542425142a6a46521656152)) = box36647_4_gram118_run0 := by decide +kernel

private theorem box36647_4_gram118_run : box36647_4_gram117_left.bind (run row36647Orientation.signs 6 0x6542425142a6a46521656152) = box36647_4_gram118_run0 :=
  box36647_4_gram118_run0_eq

def box36647_4_gram118 : Tree 11 := .close 6 0x6542425142a6a46521656152
private theorem box36647_4_gram118_checked : box36647_4_gram118.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram117_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram118_run (by decide +kernel)

private def box36647_4_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram117_right.bind (run row36647Orientation.signs 5 0x6542425121a6a2654265))).map Grid.toRows)
private def box36647_4_gram119_run0 : Option (Grid 11) := box36647_4_gram119_run0Rows.map Grid.ofRows
private theorem box36647_4_gram119_run0_eq : (box36647_4_gram117_right.bind (run row36647Orientation.signs 5 0x6542425121a6a2654265)) = box36647_4_gram119_run0 := by decide +kernel

private theorem box36647_4_gram119_run : box36647_4_gram117_right.bind (run row36647Orientation.signs 5 0x6542425121a6a2654265) = box36647_4_gram119_run0 :=
  box36647_4_gram119_run0_eq

def box36647_4_gram119 : Tree 11 := .close 5 0x6542425121a6a2654265
private theorem box36647_4_gram119_checked : box36647_4_gram119.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram117_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram119_run (by decide +kernel)

def box36647_4_gram117 : Tree 11 := .split 6 0x21a661949154615242a69564 5 6 (119471492268051) box36647_4_gram118 box36647_4_gram119
private theorem box36647_4_gram117_checked : box36647_4_gram117.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram103_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram117_run box36647_4_gram117_left_eq box36647_4_gram117_right_eq box36647_4_gram118_checked box36647_4_gram119_checked

def box36647_4_gram103 : Tree 11 := .split 0 0x0 4 6 (-170735203596236) box36647_4_gram104 box36647_4_gram117
private theorem box36647_4_gram103_checked : box36647_4_gram103.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram85_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram103_run box36647_4_gram103_left_eq box36647_4_gram103_right_eq box36647_4_gram104_checked box36647_4_gram117_checked

def box36647_4_gram85 : Tree 11 := .split 2 0x21a5a265 4 5 (16944069611682) box36647_4_gram86 box36647_4_gram103
theorem box36647_4_gram85_checked : box36647_4_gram85.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram84_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram85_run box36647_4_gram85_left_eq box36647_4_gram85_right_eq box36647_4_gram86_checked box36647_4_gram103_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
