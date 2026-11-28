module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

/-! # Gram checks for row 36647 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_8_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram207_right.bind (run row36647Orientation.signs 1 0xa964))).map Grid.toRows)
private def box36647_8_gram237_run0 : Option (Grid 11) := box36647_8_gram237_run0Rows.map Grid.ofRows
private theorem box36647_8_gram237_run0_eq : (box36647_8_gram207_right.bind (run row36647Orientation.signs 1 0xa964)) = box36647_8_gram237_run0 := by decide +kernel

private theorem box36647_8_gram237_run : box36647_8_gram207_right.bind (run row36647Orientation.signs 1 0xa964) = box36647_8_gram237_run0 :=
  box36647_8_gram237_run0_eq

private def box36647_8_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram237_run0 0 0 5 6 (172840822932959) false).map Grid.toRows)
private def box36647_8_gram237_left : Option (Grid 11) := box36647_8_gram237_leftRows.map Grid.ofRows
private theorem box36647_8_gram237_left_eq : splitChild? row36647Orientation.signs box36647_8_gram237_run0 0 0 5 6 (172840822932959) false = box36647_8_gram237_left := by decide +kernel

private def box36647_8_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram237_run0 0 0 5 6 (172840822932959) true).map Grid.toRows)
private def box36647_8_gram237_right : Option (Grid 11) := box36647_8_gram237_rightRows.map Grid.ofRows
private theorem box36647_8_gram237_right_eq : splitChild? row36647Orientation.signs box36647_8_gram237_run0 0 0 5 6 (172840822932959) true = box36647_8_gram237_right := by decide +kernel

private def box36647_8_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram237_left.bind (run row36647Orientation.signs 3 0x82a642a6a265))).map Grid.toRows)
private def box36647_8_gram238_run0 : Option (Grid 11) := box36647_8_gram238_run0Rows.map Grid.ofRows
private theorem box36647_8_gram238_run0_eq : (box36647_8_gram237_left.bind (run row36647Orientation.signs 3 0x82a642a6a265)) = box36647_8_gram238_run0 := by decide +kernel

private theorem box36647_8_gram238_run : box36647_8_gram237_left.bind (run row36647Orientation.signs 3 0x82a642a6a265) = box36647_8_gram238_run0 :=
  box36647_8_gram238_run0_eq

private def box36647_8_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram238_run0 0 0 4 6 (-160217974637285) false).map Grid.toRows)
private def box36647_8_gram238_left : Option (Grid 11) := box36647_8_gram238_leftRows.map Grid.ofRows
private theorem box36647_8_gram238_left_eq : splitChild? row36647Orientation.signs box36647_8_gram238_run0 0 0 4 6 (-160217974637285) false = box36647_8_gram238_left := by decide +kernel

private def box36647_8_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram238_run0 0 0 4 6 (-160217974637285) true).map Grid.toRows)
private def box36647_8_gram238_right : Option (Grid 11) := box36647_8_gram238_rightRows.map Grid.ofRows
private theorem box36647_8_gram238_right_eq : splitChild? row36647Orientation.signs box36647_8_gram238_run0 0 0 4 6 (-160217974637285) true = box36647_8_gram238_right := by decide +kernel

private def box36647_8_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram238_left.bind (run row36647Orientation.signs 2 0x86949864))).map Grid.toRows)
private def box36647_8_gram239_run0 : Option (Grid 11) := box36647_8_gram239_run0Rows.map Grid.ofRows
private theorem box36647_8_gram239_run0_eq : (box36647_8_gram238_left.bind (run row36647Orientation.signs 2 0x86949864)) = box36647_8_gram239_run0 := by decide +kernel

private theorem box36647_8_gram239_run : box36647_8_gram238_left.bind (run row36647Orientation.signs 2 0x86949864) = box36647_8_gram239_run0 :=
  box36647_8_gram239_run0_eq

private def box36647_8_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram239_run0 0 0 4 5 (8743795089181) false).map Grid.toRows)
private def box36647_8_gram239_left : Option (Grid 11) := box36647_8_gram239_leftRows.map Grid.ofRows
private theorem box36647_8_gram239_left_eq : splitChild? row36647Orientation.signs box36647_8_gram239_run0 0 0 4 5 (8743795089181) false = box36647_8_gram239_left := by decide +kernel

private def box36647_8_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram239_run0 0 0 4 5 (8743795089181) true).map Grid.toRows)
private def box36647_8_gram239_right : Option (Grid 11) := box36647_8_gram239_rightRows.map Grid.ofRows
private theorem box36647_8_gram239_right_eq : splitChild? row36647Orientation.signs box36647_8_gram239_run0 0 0 4 5 (8743795089181) true = box36647_8_gram239_right := by decide +kernel

private def box36647_8_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram239_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a68065865460524052421085a686a48194a96491542154506260524052a4654265619495645041))).map Grid.toRows)
private def box36647_8_gram240_run0 : Option (Grid 11) := box36647_8_gram240_run0Rows.map Grid.ofRows
private theorem box36647_8_gram240_run0_eq : (box36647_8_gram239_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a68065865460524052421085a686a48194a96491542154506260524052a4654265619495645041)) = box36647_8_gram240_run0 := by decide +kernel

private def box36647_8_gram240_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram240_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a68065865460524052421085a686a48194a96491542154))).map Grid.toRows)
private def box36647_8_gram240_run8 : Option (Grid 11) := box36647_8_gram240_run8Rows.map Grid.ofRows
private theorem box36647_8_gram240_run8_eq : (box36647_8_gram240_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a68065865460524052421085a686a48194a96491542154)) = box36647_8_gram240_run8 := by decide +kernel

private def box36647_8_gram240_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram240_run8.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6806586546052))).map Grid.toRows)
private def box36647_8_gram240_run16 : Option (Grid 11) := box36647_8_gram240_run16Rows.map Grid.ofRows
private theorem box36647_8_gram240_run16_eq : (box36647_8_gram240_run8.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6806586546052)) = box36647_8_gram240_run16 := by decide +kernel

private def box36647_8_gram240_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram240_run16.bind (run row36647Orientation.signs 6 0x85a6865485a6865485a68654))).map Grid.toRows)
private def box36647_8_gram240_run24 : Option (Grid 11) := box36647_8_gram240_run24Rows.map Grid.ofRows
private theorem box36647_8_gram240_run24_eq : (box36647_8_gram240_run16.bind (run row36647Orientation.signs 6 0x85a6865485a6865485a68654)) = box36647_8_gram240_run24 := by decide +kernel

private theorem box36647_8_gram240_run : box36647_8_gram239_left.bind (run row36647Orientation.signs 30 0x85a6865485a6865485a6865485a6865485a6865485a68065865460524052421085a686a48194a96491542154506260524052a4654265619495645041) = box36647_8_gram240_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x85a6865485a6865485a6865485a6865485a6865485a68065865460524052421085a686a48194a96491542154506260524052a4654265619495645041 box36647_8_gram240_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x85a6865485a6865485a6865485a6865485a6865485a68065865460524052421085a686a48194a96491542154 box36647_8_gram240_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x85a6865485a6865485a6865485a6865485a6865485a6806586546052 box36647_8_gram240_run16_eq (box36647_8_gram240_run24_eq)))

private def box36647_8_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram240_run24 0 0 5 6 (160217974637284) false).map Grid.toRows)
private def box36647_8_gram240_left : Option (Grid 11) := box36647_8_gram240_leftRows.map Grid.ofRows
private theorem box36647_8_gram240_left_eq : splitChild? row36647Orientation.signs box36647_8_gram240_run24 0 0 5 6 (160217974637284) false = box36647_8_gram240_left := by decide +kernel

private def box36647_8_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram240_run24 0 0 5 6 (160217974637284) true).map Grid.toRows)
private def box36647_8_gram240_right : Option (Grid 11) := box36647_8_gram240_rightRows.map Grid.ofRows
private theorem box36647_8_gram240_right_eq : splitChild? row36647Orientation.signs box36647_8_gram240_run24 0 0 5 6 (160217974637284) true = box36647_8_gram240_right := by decide +kernel

private def box36647_8_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram240_left.bind (run row36647Orientation.signs 8 0x98a2a982821082a992a680658194a984a964985486549254915481545062605285a6a465a26542652165956485648654))).map Grid.toRows)
private def box36647_8_gram241_run0 : Option (Grid 11) := box36647_8_gram241_run0Rows.map Grid.ofRows
private theorem box36647_8_gram241_run0_eq : (box36647_8_gram240_left.bind (run row36647Orientation.signs 8 0x98a2a982821082a992a680658194a984a964985486549254915481545062605285a6a465a26542652165956485648654)) = box36647_8_gram241_run0 := by decide +kernel

private def box36647_8_gram241_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram241_run0.bind (run row36647Orientation.signs 8 0x98a2a982821082a992a680658194a984a9649854865492549154815450626052))).map Grid.toRows)
private def box36647_8_gram241_run8 : Option (Grid 11) := box36647_8_gram241_run8Rows.map Grid.ofRows
private theorem box36647_8_gram241_run8_eq : (box36647_8_gram241_run0.bind (run row36647Orientation.signs 8 0x98a2a982821082a992a680658194a984a9649854865492549154815450626052)) = box36647_8_gram241_run8 := by decide +kernel

private def box36647_8_gram241_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram241_run8.bind (run row36647Orientation.signs 8 0x98a2a982821082a992a680658194a984))).map Grid.toRows)
private def box36647_8_gram241_run16 : Option (Grid 11) := box36647_8_gram241_run16Rows.map Grid.ofRows
private theorem box36647_8_gram241_run16_eq : (box36647_8_gram241_run8.bind (run row36647Orientation.signs 8 0x98a2a982821082a992a680658194a984)) = box36647_8_gram241_run16 := by decide +kernel

private theorem box36647_8_gram241_run : box36647_8_gram240_left.bind (run row36647Orientation.signs 24 0x98a2a982821082a992a680658194a984a964985486549254915481545062605285a6a465a26542652165956485648654) = box36647_8_gram241_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x98a2a982821082a992a680658194a984a964985486549254915481545062605285a6a465a26542652165956485648654 box36647_8_gram241_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x98a2a982821082a992a680658194a984a9649854865492549154815450626052 box36647_8_gram241_run8_eq (box36647_8_gram241_run16_eq))

def box36647_8_gram241 : Tree 11 := .close 24 0x98a2a982821082a992a680658194a984a964985486549254915481545062605285a6a465a26542652165956485648654
private theorem box36647_8_gram241_checked : box36647_8_gram241.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram240_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram241_run (by decide +kernel)

private def box36647_8_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram240_right.bind (run row36647Orientation.signs 8 0x86a58694859498a2821082a992a6a984a964985492548154215480545062605240528542821082a985a6a465a26542659564985486548154805450626052))).map Grid.toRows)
private def box36647_8_gram242_run0 : Option (Grid 11) := box36647_8_gram242_run0Rows.map Grid.ofRows
private theorem box36647_8_gram242_run0_eq : (box36647_8_gram240_right.bind (run row36647Orientation.signs 8 0x86a58694859498a2821082a992a6a984a964985492548154215480545062605240528542821082a985a6a465a26542659564985486548154805450626052)) = box36647_8_gram242_run0 := by decide +kernel

private def box36647_8_gram242_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram242_run0.bind (run row36647Orientation.signs 8 0x86a58694859498a2821082a992a6a984a964985492548154215480545062605240528542821082a985a6a465a265))).map Grid.toRows)
private def box36647_8_gram242_run8 : Option (Grid 11) := box36647_8_gram242_run8Rows.map Grid.ofRows
private theorem box36647_8_gram242_run8_eq : (box36647_8_gram242_run0.bind (run row36647Orientation.signs 8 0x86a58694859498a2821082a992a6a984a964985492548154215480545062605240528542821082a985a6a465a265)) = box36647_8_gram242_run8 := by decide +kernel

private def box36647_8_gram242_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram242_run8.bind (run row36647Orientation.signs 8 0x86a58694859498a2821082a992a6a984a964985492548154215480545062))).map Grid.toRows)
private def box36647_8_gram242_run16 : Option (Grid 11) := box36647_8_gram242_run16Rows.map Grid.ofRows
private theorem box36647_8_gram242_run16_eq : (box36647_8_gram242_run8.bind (run row36647Orientation.signs 8 0x86a58694859498a2821082a992a6a984a964985492548154215480545062)) = box36647_8_gram242_run16 := by decide +kernel

private def box36647_8_gram242_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram242_run16.bind (run row36647Orientation.signs 7 0x86a58694859498a2821082a992a6))).map Grid.toRows)
private def box36647_8_gram242_run24 : Option (Grid 11) := box36647_8_gram242_run24Rows.map Grid.ofRows
private theorem box36647_8_gram242_run24_eq : (box36647_8_gram242_run16.bind (run row36647Orientation.signs 7 0x86a58694859498a2821082a992a6)) = box36647_8_gram242_run24 := by decide +kernel

private theorem box36647_8_gram242_run : box36647_8_gram240_right.bind (run row36647Orientation.signs 31 0x86a58694859498a2821082a992a6a984a964985492548154215480545062605240528542821082a985a6a465a26542659564985486548154805450626052) = box36647_8_gram242_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x86a58694859498a2821082a992a6a984a964985492548154215480545062605240528542821082a985a6a465a26542659564985486548154805450626052 box36647_8_gram242_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x86a58694859498a2821082a992a6a984a964985492548154215480545062605240528542821082a985a6a465a265 box36647_8_gram242_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x86a58694859498a2821082a992a6a984a964985492548154215480545062 box36647_8_gram242_run16_eq (box36647_8_gram242_run24_eq)))

def box36647_8_gram242 : Tree 11 := .close 31 0x86a58694859498a2821082a992a6a984a964985492548154215480545062605240528542821082a985a6a465a26542659564985486548154805450626052
private theorem box36647_8_gram242_checked : box36647_8_gram242.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram240_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram242_run (by decide +kernel)

def box36647_8_gram240 : Tree 11 := .split 30 0x85a6865485a6865485a6865485a6865485a6865485a68065865460524052421085a686a48194a96491542154506260524052a4654265619495645041 5 6 (160217974637284) box36647_8_gram241 box36647_8_gram242
private theorem box36647_8_gram240_checked : box36647_8_gram240.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram239_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram240_run box36647_8_gram240_left_eq box36647_8_gram240_right_eq box36647_8_gram241_checked box36647_8_gram242_checked

private def box36647_8_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram239_right.bind (run row36647Orientation.signs 8 0x61524051216550626052425185a621a686a461949154a4659564a052))).map Grid.toRows)
private def box36647_8_gram243_run0 : Option (Grid 11) := box36647_8_gram243_run0Rows.map Grid.ofRows
private theorem box36647_8_gram243_run0_eq : (box36647_8_gram239_right.bind (run row36647Orientation.signs 8 0x61524051216550626052425185a621a686a461949154a4659564a052)) = box36647_8_gram243_run0 := by decide +kernel

private def box36647_8_gram243_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram243_run0.bind (run row36647Orientation.signs 6 0x615240512165506260524251))).map Grid.toRows)
private def box36647_8_gram243_run8 : Option (Grid 11) := box36647_8_gram243_run8Rows.map Grid.ofRows
private theorem box36647_8_gram243_run8_eq : (box36647_8_gram243_run0.bind (run row36647Orientation.signs 6 0x615240512165506260524251)) = box36647_8_gram243_run8 := by decide +kernel

private theorem box36647_8_gram243_run : box36647_8_gram239_right.bind (run row36647Orientation.signs 14 0x61524051216550626052425185a621a686a461949154a4659564a052) = box36647_8_gram243_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x61524051216550626052425185a621a686a461949154a4659564a052 box36647_8_gram243_run0_eq (box36647_8_gram243_run8_eq)

private def box36647_8_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram243_run8 0 0 5 6 (160217974637284) false).map Grid.toRows)
private def box36647_8_gram243_left : Option (Grid 11) := box36647_8_gram243_leftRows.map Grid.ofRows
private theorem box36647_8_gram243_left_eq : splitChild? row36647Orientation.signs box36647_8_gram243_run8 0 0 5 6 (160217974637284) false = box36647_8_gram243_left := by decide +kernel

private def box36647_8_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram243_run8 0 0 5 6 (160217974637284) true).map Grid.toRows)
private def box36647_8_gram243_right : Option (Grid 11) := box36647_8_gram243_rightRows.map Grid.ofRows
private theorem box36647_8_gram243_right_eq : splitChild? row36647Orientation.signs box36647_8_gram243_run8 0 0 5 6 (160217974637284) true = box36647_8_gram243_right := by decide +kernel

private def box36647_8_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram243_left.bind (run row36647Orientation.signs 8 0x419090a840a8a084a96491649854905480546452615240518041a021502185a681a6a465a2654265a1652165865461546152))).map Grid.toRows)
private def box36647_8_gram244_run0 : Option (Grid 11) := box36647_8_gram244_run0Rows.map Grid.ofRows
private theorem box36647_8_gram244_run0_eq : (box36647_8_gram243_left.bind (run row36647Orientation.signs 8 0x419090a840a8a084a96491649854905480546452615240518041a021502185a681a6a465a2654265a1652165865461546152)) = box36647_8_gram244_run0 := by decide +kernel

private def box36647_8_gram244_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram244_run0.bind (run row36647Orientation.signs 8 0x419090a840a8a084a96491649854905480546452615240518041a021502185a681a6))).map Grid.toRows)
private def box36647_8_gram244_run8 : Option (Grid 11) := box36647_8_gram244_run8Rows.map Grid.ofRows
private theorem box36647_8_gram244_run8_eq : (box36647_8_gram244_run0.bind (run row36647Orientation.signs 8 0x419090a840a8a084a96491649854905480546452615240518041a021502185a681a6)) = box36647_8_gram244_run8 := by decide +kernel

private def box36647_8_gram244_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram244_run8.bind (run row36647Orientation.signs 8 0x419090a840a8a084a9649164985490548054))).map Grid.toRows)
private def box36647_8_gram244_run16 : Option (Grid 11) := box36647_8_gram244_run16Rows.map Grid.ofRows
private theorem box36647_8_gram244_run16_eq : (box36647_8_gram244_run8.bind (run row36647Orientation.signs 8 0x419090a840a8a084a9649164985490548054)) = box36647_8_gram244_run16 := by decide +kernel

private def box36647_8_gram244_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram244_run16.bind (run row36647Orientation.signs 1 0x4190))).map Grid.toRows)
private def box36647_8_gram244_run24 : Option (Grid 11) := box36647_8_gram244_run24Rows.map Grid.ofRows
private theorem box36647_8_gram244_run24_eq : (box36647_8_gram244_run16.bind (run row36647Orientation.signs 1 0x4190)) = box36647_8_gram244_run24 := by decide +kernel

private theorem box36647_8_gram244_run : box36647_8_gram243_left.bind (run row36647Orientation.signs 25 0x419090a840a8a084a96491649854905480546452615240518041a021502185a681a6a465a2654265a1652165865461546152) = box36647_8_gram244_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x419090a840a8a084a96491649854905480546452615240518041a021502185a681a6a465a2654265a1652165865461546152 box36647_8_gram244_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x419090a840a8a084a96491649854905480546452615240518041a021502185a681a6 box36647_8_gram244_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x419090a840a8a084a9649164985490548054 box36647_8_gram244_run16_eq (box36647_8_gram244_run24_eq)))

def box36647_8_gram244 : Tree 11 := .close 25 0x419090a840a8a084a96491649854905480546452615240518041a021502185a681a6a465a2654265a1652165865461546152
private theorem box36647_8_gram244_checked : box36647_8_gram244.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram243_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram244_run (by decide +kernel)

private def box36647_8_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram243_right.bind (run row36647Orientation.signs 8 0xa48282909240821082a981a990a840a8a0849854905480544051a021502185a6806586a4a9642154504285a6a465a26542652165956460525061))).map Grid.toRows)
private def box36647_8_gram245_run0 : Option (Grid 11) := box36647_8_gram245_run0Rows.map Grid.ofRows
private theorem box36647_8_gram245_run0_eq : (box36647_8_gram243_right.bind (run row36647Orientation.signs 8 0xa48282909240821082a981a990a840a8a0849854905480544051a021502185a6806586a4a9642154504285a6a465a26542652165956460525061)) = box36647_8_gram245_run0 := by decide +kernel

private def box36647_8_gram245_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram245_run0.bind (run row36647Orientation.signs 8 0xa48282909240821082a981a990a840a8a0849854905480544051a021502185a6806586a4a96421545042))).map Grid.toRows)
private def box36647_8_gram245_run8 : Option (Grid 11) := box36647_8_gram245_run8Rows.map Grid.ofRows
private theorem box36647_8_gram245_run8_eq : (box36647_8_gram245_run0.bind (run row36647Orientation.signs 8 0xa48282909240821082a981a990a840a8a0849854905480544051a021502185a6806586a4a96421545042)) = box36647_8_gram245_run8 := by decide +kernel

private def box36647_8_gram245_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram245_run8.bind (run row36647Orientation.signs 8 0xa48282909240821082a981a990a840a8a0849854905480544051))).map Grid.toRows)
private def box36647_8_gram245_run16 : Option (Grid 11) := box36647_8_gram245_run16Rows.map Grid.ofRows
private theorem box36647_8_gram245_run16_eq : (box36647_8_gram245_run8.bind (run row36647Orientation.signs 8 0xa48282909240821082a981a990a840a8a0849854905480544051)) = box36647_8_gram245_run16 := by decide +kernel

private def box36647_8_gram245_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram245_run16.bind (run row36647Orientation.signs 5 0xa48282909240821082a9))).map Grid.toRows)
private def box36647_8_gram245_run24 : Option (Grid 11) := box36647_8_gram245_run24Rows.map Grid.ofRows
private theorem box36647_8_gram245_run24_eq : (box36647_8_gram245_run16.bind (run row36647Orientation.signs 5 0xa48282909240821082a9)) = box36647_8_gram245_run24 := by decide +kernel

private theorem box36647_8_gram245_run : box36647_8_gram243_right.bind (run row36647Orientation.signs 29 0xa48282909240821082a981a990a840a8a0849854905480544051a021502185a6806586a4a9642154504285a6a465a26542652165956460525061) = box36647_8_gram245_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0xa48282909240821082a981a990a840a8a0849854905480544051a021502185a6806586a4a9642154504285a6a465a26542652165956460525061 box36647_8_gram245_run0_eq (run_from_eq row36647Orientation.signs 8 13 0xa48282909240821082a981a990a840a8a0849854905480544051a021502185a6806586a4a96421545042 box36647_8_gram245_run8_eq (run_from_eq row36647Orientation.signs 8 5 0xa48282909240821082a981a990a840a8a0849854905480544051 box36647_8_gram245_run16_eq (box36647_8_gram245_run24_eq)))

def box36647_8_gram245 : Tree 11 := .close 29 0xa48282909240821082a981a990a840a8a0849854905480544051a021502185a6806586a4a9642154504285a6a465a26542652165956460525061
private theorem box36647_8_gram245_checked : box36647_8_gram245.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram243_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram245_run (by decide +kernel)

def box36647_8_gram243 : Tree 11 := .split 14 0x61524051216550626052425185a621a686a461949154a4659564a052 5 6 (160217974637284) box36647_8_gram244 box36647_8_gram245
private theorem box36647_8_gram243_checked : box36647_8_gram243.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram239_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram243_run box36647_8_gram243_left_eq box36647_8_gram243_right_eq box36647_8_gram244_checked box36647_8_gram245_checked

def box36647_8_gram239 : Tree 11 := .split 2 0x86949864 4 5 (8743795089181) box36647_8_gram240 box36647_8_gram243
private theorem box36647_8_gram239_checked : box36647_8_gram239.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram238_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram239_run box36647_8_gram239_left_eq box36647_8_gram239_right_eq box36647_8_gram240_checked box36647_8_gram243_checked

private def box36647_8_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram238_right.bind (run row36647Orientation.signs 3 0x986421544265))).map Grid.toRows)
private def box36647_8_gram246_run0 : Option (Grid 11) := box36647_8_gram246_run0Rows.map Grid.ofRows
private theorem box36647_8_gram246_run0_eq : (box36647_8_gram238_right.bind (run row36647Orientation.signs 3 0x986421544265)) = box36647_8_gram246_run0 := by decide +kernel

private theorem box36647_8_gram246_run : box36647_8_gram238_right.bind (run row36647Orientation.signs 3 0x986421544265) = box36647_8_gram246_run0 :=
  box36647_8_gram246_run0_eq

private def box36647_8_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram246_run0 0 0 4 5 (8743795089181) false).map Grid.toRows)
private def box36647_8_gram246_left : Option (Grid 11) := box36647_8_gram246_leftRows.map Grid.ofRows
private theorem box36647_8_gram246_left_eq : splitChild? row36647Orientation.signs box36647_8_gram246_run0 0 0 4 5 (8743795089181) false = box36647_8_gram246_left := by decide +kernel

private def box36647_8_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram246_run0 0 0 4 5 (8743795089181) true).map Grid.toRows)
private def box36647_8_gram246_right : Option (Grid 11) := box36647_8_gram246_rightRows.map Grid.ofRows
private theorem box36647_8_gram246_right_eq : splitChild? row36647Orientation.signs box36647_8_gram246_run0 0 0 4 5 (8743795089181) true = box36647_8_gram246_right := by decide +kernel

private def box36647_8_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram246_left.bind (run row36647Orientation.signs 8 0x809686a4a96490545062605240524210a46542656194956491542154405242515041))).map Grid.toRows)
private def box36647_8_gram247_run0 : Option (Grid 11) := box36647_8_gram247_run0Rows.map Grid.ofRows
private theorem box36647_8_gram247_run0_eq : (box36647_8_gram246_left.bind (run row36647Orientation.signs 8 0x809686a4a96490545062605240524210a46542656194956491542154405242515041)) = box36647_8_gram247_run0 := by decide +kernel

private def box36647_8_gram247_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram247_run0.bind (run row36647Orientation.signs 8 0x809686a4a96490545062605240524210a465))).map Grid.toRows)
private def box36647_8_gram247_run8 : Option (Grid 11) := box36647_8_gram247_run8Rows.map Grid.ofRows
private theorem box36647_8_gram247_run8_eq : (box36647_8_gram247_run0.bind (run row36647Orientation.signs 8 0x809686a4a96490545062605240524210a465)) = box36647_8_gram247_run8 := by decide +kernel

private def box36647_8_gram247_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram247_run8.bind (run row36647Orientation.signs 1 0x8096))).map Grid.toRows)
private def box36647_8_gram247_run16 : Option (Grid 11) := box36647_8_gram247_run16Rows.map Grid.ofRows
private theorem box36647_8_gram247_run16_eq : (box36647_8_gram247_run8.bind (run row36647Orientation.signs 1 0x8096)) = box36647_8_gram247_run16 := by decide +kernel

private theorem box36647_8_gram247_run : box36647_8_gram246_left.bind (run row36647Orientation.signs 17 0x809686a4a96490545062605240524210a46542656194956491542154405242515041) = box36647_8_gram247_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x809686a4a96490545062605240524210a46542656194956491542154405242515041 box36647_8_gram247_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x809686a4a96490545062605240524210a465 box36647_8_gram247_run8_eq (box36647_8_gram247_run16_eq))

private def box36647_8_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram247_run16 0 0 5 6 (160217974637284) false).map Grid.toRows)
private def box36647_8_gram247_left : Option (Grid 11) := box36647_8_gram247_leftRows.map Grid.ofRows
private theorem box36647_8_gram247_left_eq : splitChild? row36647Orientation.signs box36647_8_gram247_run16 0 0 5 6 (160217974637284) false = box36647_8_gram247_left := by decide +kernel

private def box36647_8_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram247_run16 0 0 5 6 (160217974637284) true).map Grid.toRows)
private def box36647_8_gram247_right : Option (Grid 11) := box36647_8_gram247_rightRows.map Grid.ofRows
private theorem box36647_8_gram247_right_eq : splitChild? row36647Orientation.signs box36647_8_gram247_run16 0 0 5 6 (160217974637284) true = box36647_8_gram247_right := by decide +kernel

private def box36647_8_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram247_left.bind (run row36647Orientation.signs 8 0x90a8a0988096a06586a4a984a08498549054a052605250424061402185a6a465426521656152))).map Grid.toRows)
private def box36647_8_gram248_run0 : Option (Grid 11) := box36647_8_gram248_run0Rows.map Grid.ofRows
private theorem box36647_8_gram248_run0_eq : (box36647_8_gram247_left.bind (run row36647Orientation.signs 8 0x90a8a0988096a06586a4a984a08498549054a052605250424061402185a6a465426521656152)) = box36647_8_gram248_run0 := by decide +kernel

private def box36647_8_gram248_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram248_run0.bind (run row36647Orientation.signs 8 0x90a8a0988096a06586a4a984a08498549054a0526052))).map Grid.toRows)
private def box36647_8_gram248_run8 : Option (Grid 11) := box36647_8_gram248_run8Rows.map Grid.ofRows
private theorem box36647_8_gram248_run8_eq : (box36647_8_gram248_run0.bind (run row36647Orientation.signs 8 0x90a8a0988096a06586a4a984a08498549054a0526052)) = box36647_8_gram248_run8 := by decide +kernel

private def box36647_8_gram248_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram248_run8.bind (run row36647Orientation.signs 3 0x90a8a0988096))).map Grid.toRows)
private def box36647_8_gram248_run16 : Option (Grid 11) := box36647_8_gram248_run16Rows.map Grid.ofRows
private theorem box36647_8_gram248_run16_eq : (box36647_8_gram248_run8.bind (run row36647Orientation.signs 3 0x90a8a0988096)) = box36647_8_gram248_run16 := by decide +kernel

private theorem box36647_8_gram248_run : box36647_8_gram247_left.bind (run row36647Orientation.signs 19 0x90a8a0988096a06586a4a984a08498549054a052605250424061402185a6a465426521656152) = box36647_8_gram248_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x90a8a0988096a06586a4a984a08498549054a052605250424061402185a6a465426521656152 box36647_8_gram248_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x90a8a0988096a06586a4a984a08498549054a0526052 box36647_8_gram248_run8_eq (box36647_8_gram248_run16_eq))

def box36647_8_gram248 : Tree 11 := .close 19 0x90a8a0988096a06586a4a984a08498549054a052605250424061402185a6a465426521656152
private theorem box36647_8_gram248_checked : box36647_8_gram248.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram247_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram248_run (by decide +kernel)

private def box36647_8_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram247_right.bind (run row36647Orientation.signs 8 0x90a8a0988096a06586a4a084a96498549054a05260524052504285a985a6a46542659564))).map Grid.toRows)
private def box36647_8_gram249_run0 : Option (Grid 11) := box36647_8_gram249_run0Rows.map Grid.ofRows
private theorem box36647_8_gram249_run0_eq : (box36647_8_gram247_right.bind (run row36647Orientation.signs 8 0x90a8a0988096a06586a4a084a96498549054a05260524052504285a985a6a46542659564)) = box36647_8_gram249_run0 := by decide +kernel

private def box36647_8_gram249_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram249_run0.bind (run row36647Orientation.signs 8 0x90a8a0988096a06586a4a084a96498549054a052))).map Grid.toRows)
private def box36647_8_gram249_run8 : Option (Grid 11) := box36647_8_gram249_run8Rows.map Grid.ofRows
private theorem box36647_8_gram249_run8_eq : (box36647_8_gram249_run0.bind (run row36647Orientation.signs 8 0x90a8a0988096a06586a4a084a96498549054a052)) = box36647_8_gram249_run8 := by decide +kernel

private def box36647_8_gram249_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram249_run8.bind (run row36647Orientation.signs 2 0x90a8a098))).map Grid.toRows)
private def box36647_8_gram249_run16 : Option (Grid 11) := box36647_8_gram249_run16Rows.map Grid.ofRows
private theorem box36647_8_gram249_run16_eq : (box36647_8_gram249_run8.bind (run row36647Orientation.signs 2 0x90a8a098)) = box36647_8_gram249_run16 := by decide +kernel

private theorem box36647_8_gram249_run : box36647_8_gram247_right.bind (run row36647Orientation.signs 18 0x90a8a0988096a06586a4a084a96498549054a05260524052504285a985a6a46542659564) = box36647_8_gram249_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x90a8a0988096a06586a4a084a96498549054a05260524052504285a985a6a46542659564 box36647_8_gram249_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x90a8a0988096a06586a4a084a96498549054a052 box36647_8_gram249_run8_eq (box36647_8_gram249_run16_eq))

def box36647_8_gram249 : Tree 11 := .close 18 0x90a8a0988096a06586a4a084a96498549054a05260524052504285a985a6a46542659564
private theorem box36647_8_gram249_checked : box36647_8_gram249.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram247_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram249_run (by decide +kernel)

def box36647_8_gram247 : Tree 11 := .split 17 0x809686a4a96490545062605240524210a46542656194956491542154405242515041 5 6 (160217974637284) box36647_8_gram248 box36647_8_gram249
private theorem box36647_8_gram247_checked : box36647_8_gram247.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram246_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram247_run box36647_8_gram247_left_eq box36647_8_gram247_right_eq box36647_8_gram248_checked box36647_8_gram249_checked

private def box36647_8_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram246_right.bind (run row36647Orientation.signs 4 0x5264645265424251))).map Grid.toRows)
private def box36647_8_gram250_run0 : Option (Grid 11) := box36647_8_gram250_run0Rows.map Grid.ofRows
private theorem box36647_8_gram250_run0_eq : (box36647_8_gram246_right.bind (run row36647Orientation.signs 4 0x5264645265424251)) = box36647_8_gram250_run0 := by decide +kernel

private theorem box36647_8_gram250_run : box36647_8_gram246_right.bind (run row36647Orientation.signs 4 0x5264645265424251) = box36647_8_gram250_run0 :=
  box36647_8_gram250_run0_eq

def box36647_8_gram250 : Tree 11 := .close 4 0x5264645265424251
private theorem box36647_8_gram250_checked : box36647_8_gram250.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram246_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram250_run (by decide +kernel)

def box36647_8_gram246 : Tree 11 := .split 3 0x986421544265 4 5 (8743795089181) box36647_8_gram247 box36647_8_gram250
private theorem box36647_8_gram246_checked : box36647_8_gram246.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram238_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram246_run box36647_8_gram246_left_eq box36647_8_gram246_right_eq box36647_8_gram247_checked box36647_8_gram250_checked

def box36647_8_gram238 : Tree 11 := .split 3 0x82a642a6a265 4 6 (-160217974637285) box36647_8_gram239 box36647_8_gram246
private theorem box36647_8_gram238_checked : box36647_8_gram238.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram237_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram238_run box36647_8_gram238_left_eq box36647_8_gram238_right_eq box36647_8_gram239_checked box36647_8_gram246_checked

private def box36647_8_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram237_right.bind (run row36647Orientation.signs 3 0x429692a6a265))).map Grid.toRows)
private def box36647_8_gram251_run0 : Option (Grid 11) := box36647_8_gram251_run0Rows.map Grid.ofRows
private theorem box36647_8_gram251_run0_eq : (box36647_8_gram237_right.bind (run row36647Orientation.signs 3 0x429692a6a265)) = box36647_8_gram251_run0 := by decide +kernel

private theorem box36647_8_gram251_run : box36647_8_gram237_right.bind (run row36647Orientation.signs 3 0x429692a6a265) = box36647_8_gram251_run0 :=
  box36647_8_gram251_run0_eq

private def box36647_8_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram251_run0 0 0 4 6 (-160217974637285) false).map Grid.toRows)
private def box36647_8_gram251_left : Option (Grid 11) := box36647_8_gram251_leftRows.map Grid.ofRows
private theorem box36647_8_gram251_left_eq : splitChild? row36647Orientation.signs box36647_8_gram251_run0 0 0 4 6 (-160217974637285) false = box36647_8_gram251_left := by decide +kernel

private def box36647_8_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram251_run0 0 0 4 6 (-160217974637285) true).map Grid.toRows)
private def box36647_8_gram251_right : Option (Grid 11) := box36647_8_gram251_rightRows.map Grid.ofRows
private theorem box36647_8_gram251_right_eq : splitChild? row36647Orientation.signs box36647_8_gram251_run0 0 0 4 6 (-160217974637285) true = box36647_8_gram251_right := by decide +kernel

private def box36647_8_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram251_left.bind (run row36647Orientation.signs 4 0x8694619498649564))).map Grid.toRows)
private def box36647_8_gram252_run0 : Option (Grid 11) := box36647_8_gram252_run0Rows.map Grid.ofRows
private theorem box36647_8_gram252_run0_eq : (box36647_8_gram251_left.bind (run row36647Orientation.signs 4 0x8694619498649564)) = box36647_8_gram252_run0 := by decide +kernel

private theorem box36647_8_gram252_run : box36647_8_gram251_left.bind (run row36647Orientation.signs 4 0x8694619498649564) = box36647_8_gram252_run0 :=
  box36647_8_gram252_run0_eq

private def box36647_8_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram252_run0 0 0 5 6 (185463671228634) false).map Grid.toRows)
private def box36647_8_gram252_left : Option (Grid 11) := box36647_8_gram252_leftRows.map Grid.ofRows
private theorem box36647_8_gram252_left_eq : splitChild? row36647Orientation.signs box36647_8_gram252_run0 0 0 5 6 (185463671228634) false = box36647_8_gram252_left := by decide +kernel

private def box36647_8_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram252_run0 0 0 5 6 (185463671228634) true).map Grid.toRows)
private def box36647_8_gram252_right : Option (Grid 11) := box36647_8_gram252_rightRows.map Grid.ofRows
private theorem box36647_8_gram252_right_eq : splitChild? row36647Orientation.signs box36647_8_gram252_run0 0 0 5 6 (185463671228634) true = box36647_8_gram252_right := by decide +kernel

private def box36647_8_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram252_left.bind (run row36647Orientation.signs 8 0x85a686a4a96482a621a5a465a26550626052))).map Grid.toRows)
private def box36647_8_gram253_run0 : Option (Grid 11) := box36647_8_gram253_run0Rows.map Grid.ofRows
private theorem box36647_8_gram253_run0_eq : (box36647_8_gram252_left.bind (run row36647Orientation.signs 8 0x85a686a4a96482a621a5a465a26550626052)) = box36647_8_gram253_run0 := by decide +kernel

private def box36647_8_gram253_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram253_run0.bind (run row36647Orientation.signs 1 0x85a6))).map Grid.toRows)
private def box36647_8_gram253_run8 : Option (Grid 11) := box36647_8_gram253_run8Rows.map Grid.ofRows
private theorem box36647_8_gram253_run8_eq : (box36647_8_gram253_run0.bind (run row36647Orientation.signs 1 0x85a6)) = box36647_8_gram253_run8 := by decide +kernel

private theorem box36647_8_gram253_run : box36647_8_gram252_left.bind (run row36647Orientation.signs 9 0x85a686a4a96482a621a5a465a26550626052) = box36647_8_gram253_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x85a686a4a96482a621a5a465a26550626052 box36647_8_gram253_run0_eq (box36647_8_gram253_run8_eq)

private def box36647_8_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram253_run8 0 0 4 5 (8743795089181) false).map Grid.toRows)
private def box36647_8_gram253_left : Option (Grid 11) := box36647_8_gram253_leftRows.map Grid.ofRows
private theorem box36647_8_gram253_left_eq : splitChild? row36647Orientation.signs box36647_8_gram253_run8 0 0 4 5 (8743795089181) false = box36647_8_gram253_left := by decide +kernel

private def box36647_8_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram253_run8 0 0 4 5 (8743795089181) true).map Grid.toRows)
private def box36647_8_gram253_right : Option (Grid 11) := box36647_8_gram253_rightRows.map Grid.ofRows
private theorem box36647_8_gram253_right_eq : splitChild? row36647Orientation.signs box36647_8_gram253_run8 0 0 4 5 (8743795089181) true = box36647_8_gram253_right := by decide +kernel

private def box36647_8_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram253_left.bind (run row36647Orientation.signs 8 0x92a8a298928686a4a984a964a482821082a9985481542154805450626052405185a9809542659564985490545062605240515041))).map Grid.toRows)
private def box36647_8_gram254_run0 : Option (Grid 11) := box36647_8_gram254_run0Rows.map Grid.ofRows
private theorem box36647_8_gram254_run0_eq : (box36647_8_gram253_left.bind (run row36647Orientation.signs 8 0x92a8a298928686a4a984a964a482821082a9985481542154805450626052405185a9809542659564985490545062605240515041)) = box36647_8_gram254_run0 := by decide +kernel

private def box36647_8_gram254_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram254_run0.bind (run row36647Orientation.signs 8 0x92a8a298928686a4a984a964a482821082a9985481542154805450626052405185a98095))).map Grid.toRows)
private def box36647_8_gram254_run8 : Option (Grid 11) := box36647_8_gram254_run8Rows.map Grid.ofRows
private theorem box36647_8_gram254_run8_eq : (box36647_8_gram254_run0.bind (run row36647Orientation.signs 8 0x92a8a298928686a4a984a964a482821082a9985481542154805450626052405185a98095)) = box36647_8_gram254_run8 := by decide +kernel

private def box36647_8_gram254_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram254_run8.bind (run row36647Orientation.signs 8 0x92a8a298928686a4a984a964a482821082a99854))).map Grid.toRows)
private def box36647_8_gram254_run16 : Option (Grid 11) := box36647_8_gram254_run16Rows.map Grid.ofRows
private theorem box36647_8_gram254_run16_eq : (box36647_8_gram254_run8.bind (run row36647Orientation.signs 8 0x92a8a298928686a4a984a964a482821082a99854)) = box36647_8_gram254_run16 := by decide +kernel

private def box36647_8_gram254_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram254_run16.bind (run row36647Orientation.signs 2 0x92a8a298))).map Grid.toRows)
private def box36647_8_gram254_run24 : Option (Grid 11) := box36647_8_gram254_run24Rows.map Grid.ofRows
private theorem box36647_8_gram254_run24_eq : (box36647_8_gram254_run16.bind (run row36647Orientation.signs 2 0x92a8a298)) = box36647_8_gram254_run24 := by decide +kernel

private theorem box36647_8_gram254_run : box36647_8_gram253_left.bind (run row36647Orientation.signs 26 0x92a8a298928686a4a984a964a482821082a9985481542154805450626052405185a9809542659564985490545062605240515041) = box36647_8_gram254_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x92a8a298928686a4a984a964a482821082a9985481542154805450626052405185a9809542659564985490545062605240515041 box36647_8_gram254_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x92a8a298928686a4a984a964a482821082a9985481542154805450626052405185a98095 box36647_8_gram254_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x92a8a298928686a4a984a964a482821082a99854 box36647_8_gram254_run16_eq (box36647_8_gram254_run24_eq)))

def box36647_8_gram254 : Tree 11 := .close 26 0x92a8a298928686a4a984a964a482821082a9985481542154805450626052405185a9809542659564985490545062605240515041
private theorem box36647_8_gram254_checked : box36647_8_gram254.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram253_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram254_run (by decide +kernel)

private def box36647_8_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram253_right.bind (run row36647Orientation.signs 8 0x805450424081854181208210805440515021215485a982a981a9809521656194a96498549154506290a185a9a46542659564985491548154a052605242515041))).map Grid.toRows)
private def box36647_8_gram255_run0 : Option (Grid 11) := box36647_8_gram255_run0Rows.map Grid.ofRows
private theorem box36647_8_gram255_run0_eq : (box36647_8_gram253_right.bind (run row36647Orientation.signs 8 0x805450424081854181208210805440515021215485a982a981a9809521656194a96498549154506290a185a9a46542659564985491548154a052605242515041)) = box36647_8_gram255_run0 := by decide +kernel

private def box36647_8_gram255_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram255_run0.bind (run row36647Orientation.signs 8 0x805450424081854181208210805440515021215485a982a981a9809521656194a96498549154506290a185a9a4654265))).map Grid.toRows)
private def box36647_8_gram255_run8 : Option (Grid 11) := box36647_8_gram255_run8Rows.map Grid.ofRows
private theorem box36647_8_gram255_run8_eq : (box36647_8_gram255_run0.bind (run row36647Orientation.signs 8 0x805450424081854181208210805440515021215485a982a981a9809521656194a96498549154506290a185a9a4654265)) = box36647_8_gram255_run8 := by decide +kernel

private def box36647_8_gram255_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram255_run8.bind (run row36647Orientation.signs 8 0x805450424081854181208210805440515021215485a982a981a9809521656194))).map Grid.toRows)
private def box36647_8_gram255_run16 : Option (Grid 11) := box36647_8_gram255_run16Rows.map Grid.ofRows
private theorem box36647_8_gram255_run16_eq : (box36647_8_gram255_run8.bind (run row36647Orientation.signs 8 0x805450424081854181208210805440515021215485a982a981a9809521656194)) = box36647_8_gram255_run16 := by decide +kernel

private def box36647_8_gram255_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram255_run16.bind (run row36647Orientation.signs 8 0x80545042408185418120821080544051))).map Grid.toRows)
private def box36647_8_gram255_run24 : Option (Grid 11) := box36647_8_gram255_run24Rows.map Grid.ofRows
private theorem box36647_8_gram255_run24_eq : (box36647_8_gram255_run16.bind (run row36647Orientation.signs 8 0x80545042408185418120821080544051)) = box36647_8_gram255_run24 := by decide +kernel

private theorem box36647_8_gram255_run : box36647_8_gram253_right.bind (run row36647Orientation.signs 32 0x805450424081854181208210805440515021215485a982a981a9809521656194a96498549154506290a185a9a46542659564985491548154a052605242515041) = box36647_8_gram255_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x805450424081854181208210805440515021215485a982a981a9809521656194a96498549154506290a185a9a46542659564985491548154a052605242515041 box36647_8_gram255_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x805450424081854181208210805440515021215485a982a981a9809521656194a96498549154506290a185a9a4654265 box36647_8_gram255_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x805450424081854181208210805440515021215485a982a981a9809521656194 box36647_8_gram255_run16_eq (box36647_8_gram255_run24_eq)))

def box36647_8_gram255 : Tree 11 := .close 32 0x805450424081854181208210805440515021215485a982a981a9809521656194a96498549154506290a185a9a46542659564985491548154a052605242515041
private theorem box36647_8_gram255_checked : box36647_8_gram255.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram253_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram255_run (by decide +kernel)

def box36647_8_gram253 : Tree 11 := .split 9 0x85a686a4a96482a621a5a465a26550626052 4 5 (8743795089181) box36647_8_gram254 box36647_8_gram255
private theorem box36647_8_gram253_checked : box36647_8_gram253.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram252_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram253_run box36647_8_gram253_left_eq box36647_8_gram253_right_eq box36647_8_gram254_checked box36647_8_gram255_checked

private def box36647_8_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram252_right.bind (run row36647Orientation.signs 8 0xa321317632706372704132704051704185a974969276427676a521a5a1756194a964985491545062a7526052405185a682a67496a765a4657465a26571659564506276526052))).map Grid.toRows)
private def box36647_8_gram256_run0 : Option (Grid 11) := box36647_8_gram256_run0Rows.map Grid.ofRows
private theorem box36647_8_gram256_run0_eq : (box36647_8_gram252_right.bind (run row36647Orientation.signs 8 0xa321317632706372704132704051704185a974969276427676a521a5a1756194a964985491545062a7526052405185a682a67496a765a4657465a26571659564506276526052)) = box36647_8_gram256_run0 := by decide +kernel

private def box36647_8_gram256_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram256_run0.bind (run row36647Orientation.signs 8 0xa321317632706372704132704051704185a974969276427676a521a5a1756194a964985491545062a7526052405185a682a67496a765))).map Grid.toRows)
private def box36647_8_gram256_run8 : Option (Grid 11) := box36647_8_gram256_run8Rows.map Grid.ofRows
private theorem box36647_8_gram256_run8_eq : (box36647_8_gram256_run0.bind (run row36647Orientation.signs 8 0xa321317632706372704132704051704185a974969276427676a521a5a1756194a964985491545062a7526052405185a682a67496a765)) = box36647_8_gram256_run8 := by decide +kernel

private def box36647_8_gram256_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram256_run8.bind (run row36647Orientation.signs 8 0xa321317632706372704132704051704185a974969276427676a521a5a1756194a96498549154))).map Grid.toRows)
private def box36647_8_gram256_run16 : Option (Grid 11) := box36647_8_gram256_run16Rows.map Grid.ofRows
private theorem box36647_8_gram256_run16_eq : (box36647_8_gram256_run8.bind (run row36647Orientation.signs 8 0xa321317632706372704132704051704185a974969276427676a521a5a1756194a96498549154)) = box36647_8_gram256_run16 := by decide +kernel

private def box36647_8_gram256_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram256_run16.bind (run row36647Orientation.signs 8 0xa321317632706372704132704051704185a974969276))).map Grid.toRows)
private def box36647_8_gram256_run24 : Option (Grid 11) := box36647_8_gram256_run24Rows.map Grid.ofRows
private theorem box36647_8_gram256_run24_eq : (box36647_8_gram256_run16.bind (run row36647Orientation.signs 8 0xa321317632706372704132704051704185a974969276)) = box36647_8_gram256_run24 := by decide +kernel

private def box36647_8_gram256_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram256_run24.bind (run row36647Orientation.signs 3 0xa32131763270))).map Grid.toRows)
private def box36647_8_gram256_run32 : Option (Grid 11) := box36647_8_gram256_run32Rows.map Grid.ofRows
private theorem box36647_8_gram256_run32_eq : (box36647_8_gram256_run24.bind (run row36647Orientation.signs 3 0xa32131763270)) = box36647_8_gram256_run32 := by decide +kernel

private theorem box36647_8_gram256_run : box36647_8_gram252_right.bind (run row36647Orientation.signs 35 0xa321317632706372704132704051704185a974969276427676a521a5a1756194a964985491545062a7526052405185a682a67496a765a4657465a26571659564506276526052) = box36647_8_gram256_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0xa321317632706372704132704051704185a974969276427676a521a5a1756194a964985491545062a7526052405185a682a67496a765a4657465a26571659564506276526052 box36647_8_gram256_run0_eq (run_from_eq row36647Orientation.signs 8 19 0xa321317632706372704132704051704185a974969276427676a521a5a1756194a964985491545062a7526052405185a682a67496a765 box36647_8_gram256_run8_eq (run_from_eq row36647Orientation.signs 8 11 0xa321317632706372704132704051704185a974969276427676a521a5a1756194a96498549154 box36647_8_gram256_run16_eq (run_from_eq row36647Orientation.signs 8 3 0xa321317632706372704132704051704185a974969276 box36647_8_gram256_run24_eq (box36647_8_gram256_run32_eq))))

private def box36647_8_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram256_run32 0 0 4 5 (8743795089181) false).map Grid.toRows)
private def box36647_8_gram256_left : Option (Grid 11) := box36647_8_gram256_leftRows.map Grid.ofRows
private theorem box36647_8_gram256_left_eq : splitChild? row36647Orientation.signs box36647_8_gram256_run32 0 0 4 5 (8743795089181) false = box36647_8_gram256_left := by decide +kernel

private def box36647_8_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram256_run32 0 0 4 5 (8743795089181) true).map Grid.toRows)
private def box36647_8_gram256_right : Option (Grid 11) := box36647_8_gram256_rightRows.map Grid.ofRows
private theorem box36647_8_gram256_right_eq : splitChild? row36647Orientation.signs box36647_8_gram256_run32 0 0 4 5 (8743795089181) true = box36647_8_gram256_right := by decide +kernel

private def box36647_8_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram256_left.bind (run row36647Orientation.signs 8 0x60989086908586a49054a4824051821085a982a98095a465426595649854815490545062605240515041))).map Grid.toRows)
private def box36647_8_gram257_run0 : Option (Grid 11) := box36647_8_gram257_run0Rows.map Grid.ofRows
private theorem box36647_8_gram257_run0_eq : (box36647_8_gram256_left.bind (run row36647Orientation.signs 8 0x60989086908586a49054a4824051821085a982a98095a465426595649854815490545062605240515041)) = box36647_8_gram257_run0 := by decide +kernel

private def box36647_8_gram257_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram257_run0.bind (run row36647Orientation.signs 8 0x60989086908586a49054a4824051821085a982a98095a4654265))).map Grid.toRows)
private def box36647_8_gram257_run8 : Option (Grid 11) := box36647_8_gram257_run8Rows.map Grid.ofRows
private theorem box36647_8_gram257_run8_eq : (box36647_8_gram257_run0.bind (run row36647Orientation.signs 8 0x60989086908586a49054a4824051821085a982a98095a4654265)) = box36647_8_gram257_run8 := by decide +kernel

private def box36647_8_gram257_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram257_run8.bind (run row36647Orientation.signs 5 0x60989086908586a49054))).map Grid.toRows)
private def box36647_8_gram257_run16 : Option (Grid 11) := box36647_8_gram257_run16Rows.map Grid.ofRows
private theorem box36647_8_gram257_run16_eq : (box36647_8_gram257_run8.bind (run row36647Orientation.signs 5 0x60989086908586a49054)) = box36647_8_gram257_run16 := by decide +kernel

private theorem box36647_8_gram257_run : box36647_8_gram256_left.bind (run row36647Orientation.signs 21 0x60989086908586a49054a4824051821085a982a98095a465426595649854815490545062605240515041) = box36647_8_gram257_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x60989086908586a49054a4824051821085a982a98095a465426595649854815490545062605240515041 box36647_8_gram257_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x60989086908586a49054a4824051821085a982a98095a4654265 box36647_8_gram257_run8_eq (box36647_8_gram257_run16_eq))

def box36647_8_gram257 : Tree 11 := .close 21 0x60989086908586a49054a4824051821085a982a98095a465426595649854815490545062605240515041
private theorem box36647_8_gram257_checked : box36647_8_gram257.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram256_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram257_run (by decide +kernel)

private def box36647_8_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram256_right.bind (run row36647Orientation.signs 8 0x742121a042962176a1756194925491547154a083a34243a842968095a4657465956498549254a06250626052425190515041))).map Grid.toRows)
private def box36647_8_gram258_run0 : Option (Grid 11) := box36647_8_gram258_run0Rows.map Grid.ofRows
private theorem box36647_8_gram258_run0_eq : (box36647_8_gram256_right.bind (run row36647Orientation.signs 8 0x742121a042962176a1756194925491547154a083a34243a842968095a4657465956498549254a06250626052425190515041)) = box36647_8_gram258_run0 := by decide +kernel

private def box36647_8_gram258_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram258_run0.bind (run row36647Orientation.signs 8 0x742121a042962176a1756194925491547154a083a34243a842968095a46574659564))).map Grid.toRows)
private def box36647_8_gram258_run8 : Option (Grid 11) := box36647_8_gram258_run8Rows.map Grid.ofRows
private theorem box36647_8_gram258_run8_eq : (box36647_8_gram258_run0.bind (run row36647Orientation.signs 8 0x742121a042962176a1756194925491547154a083a34243a842968095a46574659564)) = box36647_8_gram258_run8 := by decide +kernel

private def box36647_8_gram258_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram258_run8.bind (run row36647Orientation.signs 8 0x742121a042962176a1756194925491547154))).map Grid.toRows)
private def box36647_8_gram258_run16 : Option (Grid 11) := box36647_8_gram258_run16Rows.map Grid.ofRows
private theorem box36647_8_gram258_run16_eq : (box36647_8_gram258_run8.bind (run row36647Orientation.signs 8 0x742121a042962176a1756194925491547154)) = box36647_8_gram258_run16 := by decide +kernel

private def box36647_8_gram258_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram258_run16.bind (run row36647Orientation.signs 1 0x7421))).map Grid.toRows)
private def box36647_8_gram258_run24 : Option (Grid 11) := box36647_8_gram258_run24Rows.map Grid.ofRows
private theorem box36647_8_gram258_run24_eq : (box36647_8_gram258_run16.bind (run row36647Orientation.signs 1 0x7421)) = box36647_8_gram258_run24 := by decide +kernel

private theorem box36647_8_gram258_run : box36647_8_gram256_right.bind (run row36647Orientation.signs 25 0x742121a042962176a1756194925491547154a083a34243a842968095a4657465956498549254a06250626052425190515041) = box36647_8_gram258_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x742121a042962176a1756194925491547154a083a34243a842968095a4657465956498549254a06250626052425190515041 box36647_8_gram258_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x742121a042962176a1756194925491547154a083a34243a842968095a46574659564 box36647_8_gram258_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x742121a042962176a1756194925491547154 box36647_8_gram258_run16_eq (box36647_8_gram258_run24_eq)))

def box36647_8_gram258 : Tree 11 := .close 25 0x742121a042962176a1756194925491547154a083a34243a842968095a4657465956498549254a06250626052425190515041
private theorem box36647_8_gram258_checked : box36647_8_gram258.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram256_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram258_run (by decide +kernel)

def box36647_8_gram256 : Tree 11 := .split 35 0xa321317632706372704132704051704185a974969276427676a521a5a1756194a964985491545062a7526052405185a682a67496a765a4657465a26571659564506276526052 4 5 (8743795089181) box36647_8_gram257 box36647_8_gram258
private theorem box36647_8_gram256_checked : box36647_8_gram256.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram252_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram256_run box36647_8_gram256_left_eq box36647_8_gram256_right_eq box36647_8_gram257_checked box36647_8_gram258_checked

def box36647_8_gram252 : Tree 11 := .split 4 0x8694619498649564 5 6 (185463671228634) box36647_8_gram253 box36647_8_gram256
private theorem box36647_8_gram252_checked : box36647_8_gram252.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram251_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram252_run box36647_8_gram252_left_eq box36647_8_gram252_right_eq box36647_8_gram253_checked box36647_8_gram256_checked

private def box36647_8_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram251_right.bind (run row36647Orientation.signs 2 0x98649564))).map Grid.toRows)
private def box36647_8_gram259_run0 : Option (Grid 11) := box36647_8_gram259_run0Rows.map Grid.ofRows
private theorem box36647_8_gram259_run0_eq : (box36647_8_gram251_right.bind (run row36647Orientation.signs 2 0x98649564)) = box36647_8_gram259_run0 := by decide +kernel

private theorem box36647_8_gram259_run : box36647_8_gram251_right.bind (run row36647Orientation.signs 2 0x98649564) = box36647_8_gram259_run0 :=
  box36647_8_gram259_run0_eq

private def box36647_8_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram259_run0 0 0 5 6 (185463671228634) false).map Grid.toRows)
private def box36647_8_gram259_left : Option (Grid 11) := box36647_8_gram259_leftRows.map Grid.ofRows
private theorem box36647_8_gram259_left_eq : splitChild? row36647Orientation.signs box36647_8_gram259_run0 0 0 5 6 (185463671228634) false = box36647_8_gram259_left := by decide +kernel

private def box36647_8_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram259_run0 0 0 5 6 (185463671228634) true).map Grid.toRows)
private def box36647_8_gram259_right : Option (Grid 11) := box36647_8_gram259_rightRows.map Grid.ofRows
private theorem box36647_8_gram259_right_eq : splitChild? row36647Orientation.signs box36647_8_gram259_run0 0 0 5 6 (185463671228634) true = box36647_8_gram259_right := by decide +kernel

private def box36647_8_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram259_left.bind (run row36647Orientation.signs 7 0x85a686a4a96421a5a465a2654265))).map Grid.toRows)
private def box36647_8_gram260_run0 : Option (Grid 11) := box36647_8_gram260_run0Rows.map Grid.ofRows
private theorem box36647_8_gram260_run0_eq : (box36647_8_gram259_left.bind (run row36647Orientation.signs 7 0x85a686a4a96421a5a465a2654265)) = box36647_8_gram260_run0 := by decide +kernel

private theorem box36647_8_gram260_run : box36647_8_gram259_left.bind (run row36647Orientation.signs 7 0x85a686a4a96421a5a465a2654265) = box36647_8_gram260_run0 :=
  box36647_8_gram260_run0_eq

private def box36647_8_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram260_run0 0 0 4 5 (8743795089181) false).map Grid.toRows)
private def box36647_8_gram260_left : Option (Grid 11) := box36647_8_gram260_leftRows.map Grid.ofRows
private theorem box36647_8_gram260_left_eq : splitChild? row36647Orientation.signs box36647_8_gram260_run0 0 0 4 5 (8743795089181) false = box36647_8_gram260_left := by decide +kernel

private def box36647_8_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram260_run0 0 0 4 5 (8743795089181) true).map Grid.toRows)
private def box36647_8_gram260_right : Option (Grid 11) := box36647_8_gram260_rightRows.map Grid.ofRows
private theorem box36647_8_gram260_right_eq : splitChild? row36647Orientation.signs box36647_8_gram260_run0 0 0 4 5 (8743795089181) true = box36647_8_gram260_right := by decide +kernel

private def box36647_8_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram260_left.bind (run row36647Orientation.signs 8 0xa210a098a084985421549054805440525042421085a980954265956498549054a06250626052405242515041))).map Grid.toRows)
private def box36647_8_gram261_run0 : Option (Grid 11) := box36647_8_gram261_run0Rows.map Grid.ofRows
private theorem box36647_8_gram261_run0_eq : (box36647_8_gram260_left.bind (run row36647Orientation.signs 8 0xa210a098a084985421549054805440525042421085a980954265956498549054a06250626052405242515041)) = box36647_8_gram261_run0 := by decide +kernel

private def box36647_8_gram261_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram261_run0.bind (run row36647Orientation.signs 8 0xa210a098a084985421549054805440525042421085a9809542659564))).map Grid.toRows)
private def box36647_8_gram261_run8 : Option (Grid 11) := box36647_8_gram261_run8Rows.map Grid.ofRows
private theorem box36647_8_gram261_run8_eq : (box36647_8_gram261_run0.bind (run row36647Orientation.signs 8 0xa210a098a084985421549054805440525042421085a9809542659564)) = box36647_8_gram261_run8 := by decide +kernel

private def box36647_8_gram261_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram261_run8.bind (run row36647Orientation.signs 6 0xa210a098a084985421549054))).map Grid.toRows)
private def box36647_8_gram261_run16 : Option (Grid 11) := box36647_8_gram261_run16Rows.map Grid.ofRows
private theorem box36647_8_gram261_run16_eq : (box36647_8_gram261_run8.bind (run row36647Orientation.signs 6 0xa210a098a084985421549054)) = box36647_8_gram261_run16 := by decide +kernel

private theorem box36647_8_gram261_run : box36647_8_gram260_left.bind (run row36647Orientation.signs 22 0xa210a098a084985421549054805440525042421085a980954265956498549054a06250626052405242515041) = box36647_8_gram261_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0xa210a098a084985421549054805440525042421085a980954265956498549054a06250626052405242515041 box36647_8_gram261_run0_eq (run_from_eq row36647Orientation.signs 8 6 0xa210a098a084985421549054805440525042421085a9809542659564 box36647_8_gram261_run8_eq (box36647_8_gram261_run16_eq))

def box36647_8_gram261 : Tree 11 := .close 22 0xa210a098a084985421549054805440525042421085a980954265956498549054a06250626052405242515041
private theorem box36647_8_gram261_checked : box36647_8_gram261.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram260_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram261_run (by decide +kernel)

private def box36647_8_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram260_right.bind (run row36647Orientation.signs 2 0x52644251))).map Grid.toRows)
private def box36647_8_gram262_run0 : Option (Grid 11) := box36647_8_gram262_run0Rows.map Grid.ofRows
private theorem box36647_8_gram262_run0_eq : (box36647_8_gram260_right.bind (run row36647Orientation.signs 2 0x52644251)) = box36647_8_gram262_run0 := by decide +kernel

private theorem box36647_8_gram262_run : box36647_8_gram260_right.bind (run row36647Orientation.signs 2 0x52644251) = box36647_8_gram262_run0 :=
  box36647_8_gram262_run0_eq

def box36647_8_gram262 : Tree 11 := .close 2 0x52644251
private theorem box36647_8_gram262_checked : box36647_8_gram262.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram260_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram262_run (by decide +kernel)

def box36647_8_gram260 : Tree 11 := .split 7 0x85a686a4a96421a5a465a2654265 4 5 (8743795089181) box36647_8_gram261 box36647_8_gram262
private theorem box36647_8_gram260_checked : box36647_8_gram260.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram259_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram260_run box36647_8_gram260_left_eq box36647_8_gram260_right_eq box36647_8_gram261_checked box36647_8_gram262_checked

private def box36647_8_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram259_right.bind (run row36647Orientation.signs 8 0x43a880959854506260529051a32185a9317698546372327085a99854506261526052704185a6749676a521a5a17586a46194a964915471a2a752405182a6a765a4657465a2654265956450626052))).map Grid.toRows)
private def box36647_8_gram263_run0 : Option (Grid 11) := box36647_8_gram263_run0Rows.map Grid.ofRows
private theorem box36647_8_gram263_run0_eq : (box36647_8_gram259_right.bind (run row36647Orientation.signs 8 0x43a880959854506260529051a32185a9317698546372327085a99854506261526052704185a6749676a521a5a17586a46194a964915471a2a752405182a6a765a4657465a2654265956450626052)) = box36647_8_gram263_run0 := by decide +kernel

private def box36647_8_gram263_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram263_run0.bind (run row36647Orientation.signs 8 0x43a880959854506260529051a32185a9317698546372327085a99854506261526052704185a6749676a521a5a17586a46194a964915471a2a752405182a6))).map Grid.toRows)
private def box36647_8_gram263_run8 : Option (Grid 11) := box36647_8_gram263_run8Rows.map Grid.ofRows
private theorem box36647_8_gram263_run8_eq : (box36647_8_gram263_run0.bind (run row36647Orientation.signs 8 0x43a880959854506260529051a32185a9317698546372327085a99854506261526052704185a6749676a521a5a17586a46194a964915471a2a752405182a6)) = box36647_8_gram263_run8 := by decide +kernel

private def box36647_8_gram263_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram263_run8.bind (run row36647Orientation.signs 8 0x43a880959854506260529051a32185a9317698546372327085a99854506261526052704185a6749676a521a5a175))).map Grid.toRows)
private def box36647_8_gram263_run16 : Option (Grid 11) := box36647_8_gram263_run16Rows.map Grid.ofRows
private theorem box36647_8_gram263_run16_eq : (box36647_8_gram263_run8.bind (run row36647Orientation.signs 8 0x43a880959854506260529051a32185a9317698546372327085a99854506261526052704185a6749676a521a5a175)) = box36647_8_gram263_run16 := by decide +kernel

private def box36647_8_gram263_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram263_run16.bind (run row36647Orientation.signs 8 0x43a880959854506260529051a32185a9317698546372327085a998545062))).map Grid.toRows)
private def box36647_8_gram263_run24 : Option (Grid 11) := box36647_8_gram263_run24Rows.map Grid.ofRows
private theorem box36647_8_gram263_run24_eq : (box36647_8_gram263_run16.bind (run row36647Orientation.signs 8 0x43a880959854506260529051a32185a9317698546372327085a998545062)) = box36647_8_gram263_run24 := by decide +kernel

private def box36647_8_gram263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram263_run24.bind (run row36647Orientation.signs 7 0x43a880959854506260529051a321))).map Grid.toRows)
private def box36647_8_gram263_run32 : Option (Grid 11) := box36647_8_gram263_run32Rows.map Grid.ofRows
private theorem box36647_8_gram263_run32_eq : (box36647_8_gram263_run24.bind (run row36647Orientation.signs 7 0x43a880959854506260529051a321)) = box36647_8_gram263_run32 := by decide +kernel

private theorem box36647_8_gram263_run : box36647_8_gram259_right.bind (run row36647Orientation.signs 39 0x43a880959854506260529051a32185a9317698546372327085a99854506261526052704185a6749676a521a5a17586a46194a964915471a2a752405182a6a765a4657465a2654265956450626052) = box36647_8_gram263_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x43a880959854506260529051a32185a9317698546372327085a99854506261526052704185a6749676a521a5a17586a46194a964915471a2a752405182a6a765a4657465a2654265956450626052 box36647_8_gram263_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x43a880959854506260529051a32185a9317698546372327085a99854506261526052704185a6749676a521a5a17586a46194a964915471a2a752405182a6 box36647_8_gram263_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x43a880959854506260529051a32185a9317698546372327085a99854506261526052704185a6749676a521a5a175 box36647_8_gram263_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x43a880959854506260529051a32185a9317698546372327085a998545062 box36647_8_gram263_run24_eq (box36647_8_gram263_run32_eq))))

private def box36647_8_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram263_run32 0 0 4 5 (8743795089181) false).map Grid.toRows)
private def box36647_8_gram263_left : Option (Grid 11) := box36647_8_gram263_leftRows.map Grid.ofRows
private theorem box36647_8_gram263_left_eq : splitChild? row36647Orientation.signs box36647_8_gram263_run32 0 0 4 5 (8743795089181) false = box36647_8_gram263_left := by decide +kernel

private def box36647_8_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram263_run32 0 0 4 5 (8743795089181) true).map Grid.toRows)
private def box36647_8_gram263_right : Option (Grid 11) := box36647_8_gram263_rightRows.map Grid.ofRows
private theorem box36647_8_gram263_right_eq : splitChild? row36647Orientation.signs box36647_8_gram263_run32 0 0 4 5 (8743795089181) true = box36647_8_gram263_right := by decide +kernel

private def box36647_8_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram263_left.bind (run row36647Orientation.signs 8 0x92a8928686a4a984a284a9649854a4828210421085a982a98095a465426595649854815490545062605240515041))).map Grid.toRows)
private def box36647_8_gram264_run0 : Option (Grid 11) := box36647_8_gram264_run0Rows.map Grid.ofRows
private theorem box36647_8_gram264_run0_eq : (box36647_8_gram263_left.bind (run row36647Orientation.signs 8 0x92a8928686a4a984a284a9649854a4828210421085a982a98095a465426595649854815490545062605240515041)) = box36647_8_gram264_run0 := by decide +kernel

private def box36647_8_gram264_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram264_run0.bind (run row36647Orientation.signs 8 0x92a8928686a4a984a284a9649854a4828210421085a982a98095a4654265))).map Grid.toRows)
private def box36647_8_gram264_run8 : Option (Grid 11) := box36647_8_gram264_run8Rows.map Grid.ofRows
private theorem box36647_8_gram264_run8_eq : (box36647_8_gram264_run0.bind (run row36647Orientation.signs 8 0x92a8928686a4a984a284a9649854a4828210421085a982a98095a4654265)) = box36647_8_gram264_run8 := by decide +kernel

private def box36647_8_gram264_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram264_run8.bind (run row36647Orientation.signs 7 0x92a8928686a4a984a284a9649854))).map Grid.toRows)
private def box36647_8_gram264_run16 : Option (Grid 11) := box36647_8_gram264_run16Rows.map Grid.ofRows
private theorem box36647_8_gram264_run16_eq : (box36647_8_gram264_run8.bind (run row36647Orientation.signs 7 0x92a8928686a4a984a284a9649854)) = box36647_8_gram264_run16 := by decide +kernel

private theorem box36647_8_gram264_run : box36647_8_gram263_left.bind (run row36647Orientation.signs 23 0x92a8928686a4a984a284a9649854a4828210421085a982a98095a465426595649854815490545062605240515041) = box36647_8_gram264_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x92a8928686a4a984a284a9649854a4828210421085a982a98095a465426595649854815490545062605240515041 box36647_8_gram264_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x92a8928686a4a984a284a9649854a4828210421085a982a98095a4654265 box36647_8_gram264_run8_eq (box36647_8_gram264_run16_eq))

def box36647_8_gram264 : Tree 11 := .close 23 0x92a8928686a4a984a284a9649854a4828210421085a982a98095a465426595649854815490545062605240515041
private theorem box36647_8_gram264_checked : box36647_8_gram264.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram263_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram264_run (by decide +kernel)

private def box36647_8_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram263_right.bind (run row36647Orientation.signs 8 0x50a660a5a0838092906250626052a342504260a19051504140318230a12082a943a8429631768095a1752165619495649264925491547154a0837462a06250626052a34242515041))).map Grid.toRows)
private def box36647_8_gram265_run0 : Option (Grid 11) := box36647_8_gram265_run0Rows.map Grid.ofRows
private theorem box36647_8_gram265_run0_eq : (box36647_8_gram263_right.bind (run row36647Orientation.signs 8 0x50a660a5a0838092906250626052a342504260a19051504140318230a12082a943a8429631768095a1752165619495649264925491547154a0837462a06250626052a34242515041)) = box36647_8_gram265_run0 := by decide +kernel

private def box36647_8_gram265_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram265_run0.bind (run row36647Orientation.signs 8 0x50a660a5a0838092906250626052a342504260a19051504140318230a12082a943a8429631768095a1752165619495649264925491547154))).map Grid.toRows)
private def box36647_8_gram265_run8 : Option (Grid 11) := box36647_8_gram265_run8Rows.map Grid.ofRows
private theorem box36647_8_gram265_run8_eq : (box36647_8_gram265_run0.bind (run row36647Orientation.signs 8 0x50a660a5a0838092906250626052a342504260a19051504140318230a12082a943a8429631768095a1752165619495649264925491547154)) = box36647_8_gram265_run8 := by decide +kernel

private def box36647_8_gram265_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram265_run8.bind (run row36647Orientation.signs 8 0x50a660a5a0838092906250626052a342504260a19051504140318230a12082a943a8429631768095))).map Grid.toRows)
private def box36647_8_gram265_run16 : Option (Grid 11) := box36647_8_gram265_run16Rows.map Grid.ofRows
private theorem box36647_8_gram265_run16_eq : (box36647_8_gram265_run8.bind (run row36647Orientation.signs 8 0x50a660a5a0838092906250626052a342504260a19051504140318230a12082a943a8429631768095)) = box36647_8_gram265_run16 := by decide +kernel

private def box36647_8_gram265_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram265_run16.bind (run row36647Orientation.signs 8 0x50a660a5a0838092906250626052a342504260a190515041))).map Grid.toRows)
private def box36647_8_gram265_run24 : Option (Grid 11) := box36647_8_gram265_run24Rows.map Grid.ofRows
private theorem box36647_8_gram265_run24_eq : (box36647_8_gram265_run16.bind (run row36647Orientation.signs 8 0x50a660a5a0838092906250626052a342504260a190515041)) = box36647_8_gram265_run24 := by decide +kernel

private def box36647_8_gram265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram265_run24.bind (run row36647Orientation.signs 4 0x50a660a5a0838092))).map Grid.toRows)
private def box36647_8_gram265_run32 : Option (Grid 11) := box36647_8_gram265_run32Rows.map Grid.ofRows
private theorem box36647_8_gram265_run32_eq : (box36647_8_gram265_run24.bind (run row36647Orientation.signs 4 0x50a660a5a0838092)) = box36647_8_gram265_run32 := by decide +kernel

private theorem box36647_8_gram265_run : box36647_8_gram263_right.bind (run row36647Orientation.signs 36 0x50a660a5a0838092906250626052a342504260a19051504140318230a12082a943a8429631768095a1752165619495649264925491547154a0837462a06250626052a34242515041) = box36647_8_gram265_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x50a660a5a0838092906250626052a342504260a19051504140318230a12082a943a8429631768095a1752165619495649264925491547154a0837462a06250626052a34242515041 box36647_8_gram265_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x50a660a5a0838092906250626052a342504260a19051504140318230a12082a943a8429631768095a1752165619495649264925491547154 box36647_8_gram265_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x50a660a5a0838092906250626052a342504260a19051504140318230a12082a943a8429631768095 box36647_8_gram265_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x50a660a5a0838092906250626052a342504260a190515041 box36647_8_gram265_run24_eq (box36647_8_gram265_run32_eq))))

def box36647_8_gram265 : Tree 11 := .close 36 0x50a660a5a0838092906250626052a342504260a19051504140318230a12082a943a8429631768095a1752165619495649264925491547154a0837462a06250626052a34242515041
private theorem box36647_8_gram265_checked : box36647_8_gram265.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram263_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram265_run (by decide +kernel)

def box36647_8_gram263 : Tree 11 := .split 39 0x43a880959854506260529051a32185a9317698546372327085a99854506261526052704185a6749676a521a5a17586a46194a964915471a2a752405182a6a765a4657465a2654265956450626052 4 5 (8743795089181) box36647_8_gram264 box36647_8_gram265
private theorem box36647_8_gram263_checked : box36647_8_gram263.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram259_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram263_run box36647_8_gram263_left_eq box36647_8_gram263_right_eq box36647_8_gram264_checked box36647_8_gram265_checked

def box36647_8_gram259 : Tree 11 := .split 2 0x98649564 5 6 (185463671228634) box36647_8_gram260 box36647_8_gram263
private theorem box36647_8_gram259_checked : box36647_8_gram259.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram251_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram259_run box36647_8_gram259_left_eq box36647_8_gram259_right_eq box36647_8_gram260_checked box36647_8_gram263_checked

def box36647_8_gram251 : Tree 11 := .split 3 0x429692a6a265 4 6 (-160217974637285) box36647_8_gram252 box36647_8_gram259
private theorem box36647_8_gram251_checked : box36647_8_gram251.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram237_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram251_run box36647_8_gram251_left_eq box36647_8_gram251_right_eq box36647_8_gram252_checked box36647_8_gram259_checked

def box36647_8_gram237 : Tree 11 := .split 1 0xa964 5 6 (172840822932959) box36647_8_gram238 box36647_8_gram251
theorem box36647_8_gram237_checked : box36647_8_gram237.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram207_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram237_run box36647_8_gram237_left_eq box36647_8_gram237_right_eq box36647_8_gram238_checked box36647_8_gram251_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
