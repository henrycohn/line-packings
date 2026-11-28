module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds

/-! # Gram checks for row 36647 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_7_gram358_run : box36647_7_gram250_right.bind (run row36647Orientation.signs 0 0x0) = box36647_7_gram250_right :=
  run_from_zero row36647Orientation.signs 0 box36647_7_gram250_right

private def box36647_7_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram250_right 0 0 4 6 (-146971197012410) false).map Grid.toRows)
private def box36647_7_gram358_left : Option (Grid 11) := box36647_7_gram358_leftRows.map Grid.ofRows
private theorem box36647_7_gram358_left_eq : splitChild? row36647Orientation.signs box36647_7_gram250_right 0 0 4 6 (-146971197012410) false = box36647_7_gram358_left := by decide +kernel

private def box36647_7_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram250_right 0 0 4 6 (-146971197012410) true).map Grid.toRows)
private def box36647_7_gram358_right : Option (Grid 11) := box36647_7_gram358_rightRows.map Grid.ofRows
private theorem box36647_7_gram358_right_eq : splitChild? row36647Orientation.signs box36647_7_gram250_right 0 0 4 6 (-146971197012410) true = box36647_7_gram358_right := by decide +kernel

private def box36647_7_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram358_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
private def box36647_7_gram359_run0 : Option (Grid 11) := box36647_7_gram359_run0Rows.map Grid.ofRows
private theorem box36647_7_gram359_run0_eq : (box36647_7_gram358_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_7_gram359_run0 := by decide +kernel

private theorem box36647_7_gram359_run : box36647_7_gram358_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_7_gram359_run0 :=
  box36647_7_gram359_run0_eq

private def box36647_7_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram359_run0 0 0 5 6 (172313925735362) false).map Grid.toRows)
private def box36647_7_gram359_left : Option (Grid 11) := box36647_7_gram359_leftRows.map Grid.ofRows
private theorem box36647_7_gram359_left_eq : splitChild? row36647Orientation.signs box36647_7_gram359_run0 0 0 5 6 (172313925735362) false = box36647_7_gram359_left := by decide +kernel

private def box36647_7_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram359_run0 0 0 5 6 (172313925735362) true).map Grid.toRows)
private def box36647_7_gram359_right : Option (Grid 11) := box36647_7_gram359_rightRows.map Grid.ofRows
private theorem box36647_7_gram359_right_eq : splitChild? row36647Orientation.signs box36647_7_gram359_run0 0 0 5 6 (172313925735362) true = box36647_7_gram359_right := by decide +kernel

private def box36647_7_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram359_left.bind (run row36647Orientation.signs 6 0x50626152605221a5a2655062))).map Grid.toRows)
private def box36647_7_gram360_run0 : Option (Grid 11) := box36647_7_gram360_run0Rows.map Grid.ofRows
private theorem box36647_7_gram360_run0_eq : (box36647_7_gram359_left.bind (run row36647Orientation.signs 6 0x50626152605221a5a2655062)) = box36647_7_gram360_run0 := by decide +kernel

private theorem box36647_7_gram360_run : box36647_7_gram359_left.bind (run row36647Orientation.signs 6 0x50626152605221a5a2655062) = box36647_7_gram360_run0 :=
  box36647_7_gram360_run0_eq

private def box36647_7_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram360_run0 0 0 4 5 (70943010843551) false).map Grid.toRows)
private def box36647_7_gram360_left : Option (Grid 11) := box36647_7_gram360_leftRows.map Grid.ofRows
private theorem box36647_7_gram360_left_eq : splitChild? row36647Orientation.signs box36647_7_gram360_run0 0 0 4 5 (70943010843551) false = box36647_7_gram360_left := by decide +kernel

private def box36647_7_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram360_run0 0 0 4 5 (70943010843551) true).map Grid.toRows)
private def box36647_7_gram360_right : Option (Grid 11) := box36647_7_gram360_rightRows.map Grid.ofRows
private theorem box36647_7_gram360_right_eq : splitChild? row36647Orientation.signs box36647_7_gram360_run0 0 0 4 5 (70943010843551) true = box36647_7_gram360_right := by decide +kernel

private def box36647_7_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram360_left.bind (run row36647Orientation.signs 2 0x42514051))).map Grid.toRows)
private def box36647_7_gram361_run0 : Option (Grid 11) := box36647_7_gram361_run0Rows.map Grid.ofRows
private theorem box36647_7_gram361_run0_eq : (box36647_7_gram360_left.bind (run row36647Orientation.signs 2 0x42514051)) = box36647_7_gram361_run0 := by decide +kernel

private theorem box36647_7_gram361_run : box36647_7_gram360_left.bind (run row36647Orientation.signs 2 0x42514051) = box36647_7_gram361_run0 :=
  box36647_7_gram361_run0_eq

private def box36647_7_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram361_run0 0 0 4 6 (-172313925735363) false).map Grid.toRows)
private def box36647_7_gram361_left : Option (Grid 11) := box36647_7_gram361_leftRows.map Grid.ofRows
private theorem box36647_7_gram361_left_eq : splitChild? row36647Orientation.signs box36647_7_gram361_run0 0 0 4 6 (-172313925735363) false = box36647_7_gram361_left := by decide +kernel

private def box36647_7_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram361_run0 0 0 4 6 (-172313925735363) true).map Grid.toRows)
private def box36647_7_gram361_right : Option (Grid 11) := box36647_7_gram361_rightRows.map Grid.ofRows
private theorem box36647_7_gram361_right_eq : splitChild? row36647Orientation.signs box36647_7_gram361_run0 0 0 4 6 (-172313925735363) true = box36647_7_gram361_right := by decide +kernel

private def box36647_7_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram361_left.bind (run row36647Orientation.signs 8 0xa964a452429692a16194a96498649154a49695648654))).map Grid.toRows)
private def box36647_7_gram362_run0 : Option (Grid 11) := box36647_7_gram362_run0Rows.map Grid.ofRows
private theorem box36647_7_gram362_run0_eq : (box36647_7_gram361_left.bind (run row36647Orientation.signs 8 0xa964a452429692a16194a96498649154a49695648654)) = box36647_7_gram362_run0 := by decide +kernel

private def box36647_7_gram362_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram362_run0.bind (run row36647Orientation.signs 3 0xa964a4524296))).map Grid.toRows)
private def box36647_7_gram362_run8 : Option (Grid 11) := box36647_7_gram362_run8Rows.map Grid.ofRows
private theorem box36647_7_gram362_run8_eq : (box36647_7_gram362_run0.bind (run row36647Orientation.signs 3 0xa964a4524296)) = box36647_7_gram362_run8 := by decide +kernel

private theorem box36647_7_gram362_run : box36647_7_gram361_left.bind (run row36647Orientation.signs 11 0xa964a452429692a16194a96498649154a49695648654) = box36647_7_gram362_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0xa964a452429692a16194a96498649154a49695648654 box36647_7_gram362_run0_eq (box36647_7_gram362_run8_eq)

private def box36647_7_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram362_run8 0 0 5 6 (159642561373885) false).map Grid.toRows)
private def box36647_7_gram362_left : Option (Grid 11) := box36647_7_gram362_leftRows.map Grid.ofRows
private theorem box36647_7_gram362_left_eq : splitChild? row36647Orientation.signs box36647_7_gram362_run8 0 0 5 6 (159642561373885) false = box36647_7_gram362_left := by decide +kernel

private def box36647_7_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram362_run8 0 0 5 6 (159642561373885) true).map Grid.toRows)
private def box36647_7_gram362_right : Option (Grid 11) := box36647_7_gram362_rightRows.map Grid.ofRows
private theorem box36647_7_gram362_right_eq : splitChild? row36647Orientation.signs box36647_7_gram362_run8 0 0 5 6 (159642561373885) true = box36647_7_gram362_right := by decide +kernel

private def box36647_7_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram362_left.bind (run row36647Orientation.signs 8 0xa120a2102154a083a3428041a02143a8429681542154a492a3929372a45292a1a96140515021321085a942969854915421549562615292a1a9613120321085a981a94296619498549154215491a29562615292a1a961312085a9429661949154215491a2956292a1a961425121a942966194915491a29562615292a1a96121a96194915491a29562a062615292a1a96185a621a5a2656152))).map Grid.toRows)
private def box36647_7_gram363_run0 : Option (Grid 11) := box36647_7_gram363_run0Rows.map Grid.ofRows
private theorem box36647_7_gram363_run0_eq : (box36647_7_gram362_left.bind (run row36647Orientation.signs 8 0xa120a2102154a083a3428041a02143a8429681542154a492a3929372a45292a1a96140515021321085a942969854915421549562615292a1a9613120321085a981a94296619498549154215491a29562615292a1a961312085a9429661949154215491a2956292a1a961425121a942966194915491a29562615292a1a96121a96194915491a29562a062615292a1a96185a621a5a2656152)) = box36647_7_gram363_run0 := by decide +kernel

private def box36647_7_gram363_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram363_run0.bind (run row36647Orientation.signs 8 0xa120a2102154a083a3428041a02143a8429681542154a492a3929372a45292a1a96140515021321085a942969854915421549562615292a1a9613120321085a981a94296619498549154215491a29562615292a1a961312085a9429661949154215491a2956292a1a961425121a942966194915491a29562615292a1a96121a96194915491a29562))).map Grid.toRows)
private def box36647_7_gram363_run8 : Option (Grid 11) := box36647_7_gram363_run8Rows.map Grid.ofRows
private theorem box36647_7_gram363_run8_eq : (box36647_7_gram363_run0.bind (run row36647Orientation.signs 8 0xa120a2102154a083a3428041a02143a8429681542154a492a3929372a45292a1a96140515021321085a942969854915421549562615292a1a9613120321085a981a94296619498549154215491a29562615292a1a961312085a9429661949154215491a2956292a1a961425121a942966194915491a29562615292a1a96121a96194915491a29562)) = box36647_7_gram363_run8 := by decide +kernel

private def box36647_7_gram363_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram363_run8.bind (run row36647Orientation.signs 8 0xa120a2102154a083a3428041a02143a8429681542154a492a3929372a45292a1a96140515021321085a942969854915421549562615292a1a9613120321085a981a94296619498549154215491a29562615292a1a961312085a9429661949154215491a2956292a1a961425121a942966194915491a29562))).map Grid.toRows)
private def box36647_7_gram363_run16 : Option (Grid 11) := box36647_7_gram363_run16Rows.map Grid.ofRows
private theorem box36647_7_gram363_run16_eq : (box36647_7_gram363_run8.bind (run row36647Orientation.signs 8 0xa120a2102154a083a3428041a02143a8429681542154a492a3929372a45292a1a96140515021321085a942969854915421549562615292a1a9613120321085a981a94296619498549154215491a29562615292a1a961312085a9429661949154215491a2956292a1a961425121a942966194915491a29562)) = box36647_7_gram363_run16 := by decide +kernel

private def box36647_7_gram363_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram363_run16.bind (run row36647Orientation.signs 8 0xa120a2102154a083a3428041a02143a8429681542154a492a3929372a45292a1a96140515021321085a942969854915421549562615292a1a9613120321085a981a94296619498549154215491a29562615292a1a961312085a9429661949154215491a2956292a1))).map Grid.toRows)
private def box36647_7_gram363_run24 : Option (Grid 11) := box36647_7_gram363_run24Rows.map Grid.ofRows
private theorem box36647_7_gram363_run24_eq : (box36647_7_gram363_run16.bind (run row36647Orientation.signs 8 0xa120a2102154a083a3428041a02143a8429681542154a492a3929372a45292a1a96140515021321085a942969854915421549562615292a1a9613120321085a981a94296619498549154215491a29562615292a1a961312085a9429661949154215491a2956292a1)) = box36647_7_gram363_run24 := by decide +kernel

private def box36647_7_gram363_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram363_run24.bind (run row36647Orientation.signs 8 0xa120a2102154a083a3428041a02143a8429681542154a492a3929372a45292a1a96140515021321085a942969854915421549562615292a1a9613120321085a981a94296619498549154215491a29562615292a1a9613120))).map Grid.toRows)
private def box36647_7_gram363_run32 : Option (Grid 11) := box36647_7_gram363_run32Rows.map Grid.ofRows
private theorem box36647_7_gram363_run32_eq : (box36647_7_gram363_run24.bind (run row36647Orientation.signs 8 0xa120a2102154a083a3428041a02143a8429681542154a492a3929372a45292a1a96140515021321085a942969854915421549562615292a1a9613120321085a981a94296619498549154215491a29562615292a1a9613120)) = box36647_7_gram363_run32 := by decide +kernel

private def box36647_7_gram363_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram363_run32.bind (run row36647Orientation.signs 8 0xa120a2102154a083a3428041a02143a8429681542154a492a3929372a45292a1a96140515021321085a942969854915421549562615292a1a9613120321085a981a9429661949854))).map Grid.toRows)
private def box36647_7_gram363_run40 : Option (Grid 11) := box36647_7_gram363_run40Rows.map Grid.ofRows
private theorem box36647_7_gram363_run40_eq : (box36647_7_gram363_run32.bind (run row36647Orientation.signs 8 0xa120a2102154a083a3428041a02143a8429681542154a492a3929372a45292a1a96140515021321085a942969854915421549562615292a1a9613120321085a981a9429661949854)) = box36647_7_gram363_run40 := by decide +kernel

private def box36647_7_gram363_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram363_run40.bind (run row36647Orientation.signs 8 0xa120a2102154a083a3428041a02143a8429681542154a492a3929372a45292a1a96140515021321085a942969854915421549562615292a1))).map Grid.toRows)
private def box36647_7_gram363_run48 : Option (Grid 11) := box36647_7_gram363_run48Rows.map Grid.ofRows
private theorem box36647_7_gram363_run48_eq : (box36647_7_gram363_run40.bind (run row36647Orientation.signs 8 0xa120a2102154a083a3428041a02143a8429681542154a492a3929372a45292a1a96140515021321085a942969854915421549562615292a1)) = box36647_7_gram363_run48 := by decide +kernel

private def box36647_7_gram363_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram363_run48.bind (run row36647Orientation.signs 8 0xa120a2102154a083a3428041a02143a8429681542154a492a3929372a45292a1a961405150213210))).map Grid.toRows)
private def box36647_7_gram363_run56 : Option (Grid 11) := box36647_7_gram363_run56Rows.map Grid.ofRows
private theorem box36647_7_gram363_run56_eq : (box36647_7_gram363_run48.bind (run row36647Orientation.signs 8 0xa120a2102154a083a3428041a02143a8429681542154a492a3929372a45292a1a961405150213210)) = box36647_7_gram363_run56 := by decide +kernel

private def box36647_7_gram363_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram363_run56.bind (run row36647Orientation.signs 8 0xa120a2102154a083a3428041a02143a8429681542154a492))).map Grid.toRows)
private def box36647_7_gram363_run64 : Option (Grid 11) := box36647_7_gram363_run64Rows.map Grid.ofRows
private theorem box36647_7_gram363_run64_eq : (box36647_7_gram363_run56.bind (run row36647Orientation.signs 8 0xa120a2102154a083a3428041a02143a8429681542154a492)) = box36647_7_gram363_run64 := by decide +kernel

private def box36647_7_gram363_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram363_run64.bind (run row36647Orientation.signs 4 0xa120a2102154a083))).map Grid.toRows)
private def box36647_7_gram363_run72 : Option (Grid 11) := box36647_7_gram363_run72Rows.map Grid.ofRows
private theorem box36647_7_gram363_run72_eq : (box36647_7_gram363_run64.bind (run row36647Orientation.signs 4 0xa120a2102154a083)) = box36647_7_gram363_run72 := by decide +kernel

private theorem box36647_7_gram363_run : box36647_7_gram362_left.bind (run row36647Orientation.signs 76 0xa120a2102154a083a3428041a02143a8429681542154a492a3929372a45292a1a96140515021321085a942969854915421549562615292a1a9613120321085a981a94296619498549154215491a29562615292a1a961312085a9429661949154215491a2956292a1a961425121a942966194915491a29562615292a1a96121a96194915491a29562a062615292a1a96185a621a5a2656152) = box36647_7_gram363_run72 :=
  run_from_eq row36647Orientation.signs 8 68 0xa120a2102154a083a3428041a02143a8429681542154a492a3929372a45292a1a96140515021321085a942969854915421549562615292a1a9613120321085a981a94296619498549154215491a29562615292a1a961312085a9429661949154215491a2956292a1a961425121a942966194915491a29562615292a1a96121a96194915491a29562a062615292a1a96185a621a5a2656152 box36647_7_gram363_run0_eq (run_from_eq row36647Orientation.signs 8 60 0xa120a2102154a083a3428041a02143a8429681542154a492a3929372a45292a1a96140515021321085a942969854915421549562615292a1a9613120321085a981a94296619498549154215491a29562615292a1a961312085a9429661949154215491a2956292a1a961425121a942966194915491a29562615292a1a96121a96194915491a29562 box36647_7_gram363_run8_eq (run_from_eq row36647Orientation.signs 8 52 0xa120a2102154a083a3428041a02143a8429681542154a492a3929372a45292a1a96140515021321085a942969854915421549562615292a1a9613120321085a981a94296619498549154215491a29562615292a1a961312085a9429661949154215491a2956292a1a961425121a942966194915491a29562 box36647_7_gram363_run16_eq (run_from_eq row36647Orientation.signs 8 44 0xa120a2102154a083a3428041a02143a8429681542154a492a3929372a45292a1a96140515021321085a942969854915421549562615292a1a9613120321085a981a94296619498549154215491a29562615292a1a961312085a9429661949154215491a2956292a1 box36647_7_gram363_run24_eq (run_from_eq row36647Orientation.signs 8 36 0xa120a2102154a083a3428041a02143a8429681542154a492a3929372a45292a1a96140515021321085a942969854915421549562615292a1a9613120321085a981a94296619498549154215491a29562615292a1a9613120 box36647_7_gram363_run32_eq (run_from_eq row36647Orientation.signs 8 28 0xa120a2102154a083a3428041a02143a8429681542154a492a3929372a45292a1a96140515021321085a942969854915421549562615292a1a9613120321085a981a9429661949854 box36647_7_gram363_run40_eq (run_from_eq row36647Orientation.signs 8 20 0xa120a2102154a083a3428041a02143a8429681542154a492a3929372a45292a1a96140515021321085a942969854915421549562615292a1 box36647_7_gram363_run48_eq (run_from_eq row36647Orientation.signs 8 12 0xa120a2102154a083a3428041a02143a8429681542154a492a3929372a45292a1a961405150213210 box36647_7_gram363_run56_eq (run_from_eq row36647Orientation.signs 8 4 0xa120a2102154a083a3428041a02143a8429681542154a492 box36647_7_gram363_run64_eq (box36647_7_gram363_run72_eq)))))))))

def box36647_7_gram363 : Tree 11 := .close 76 0xa120a2102154a083a3428041a02143a8429681542154a492a3929372a45292a1a96140515021321085a942969854915421549562615292a1a9613120321085a981a94296619498549154215491a29562615292a1a961312085a9429661949154215491a2956292a1a961425121a942966194915491a29562615292a1a96121a96194915491a29562a062615292a1a96185a621a5a2656152
private theorem box36647_7_gram363_checked : box36647_7_gram363.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram362_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram363_run (by decide +kernel)

private def box36647_7_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram362_right.bind (run row36647Orientation.signs 8 0xa120a21021a9a1959154a08395629542a34292a1a9618041a021321081a943a84296619498549154215491a2a4929562a45261529542a34292a1a961312085a94296619498549154215491a243729562a4526152a94292a1a961425121a985a64296927686a576a56194a9649254915491a2a492a752a4526152a05292a1a961425185a6429661a521a57465a265956486549154956292a1))).map Grid.toRows)
private def box36647_7_gram364_run0 : Option (Grid 11) := box36647_7_gram364_run0Rows.map Grid.ofRows
private theorem box36647_7_gram364_run0_eq : (box36647_7_gram362_right.bind (run row36647Orientation.signs 8 0xa120a21021a9a1959154a08395629542a34292a1a9618041a021321081a943a84296619498549154215491a2a4929562a45261529542a34292a1a961312085a94296619498549154215491a243729562a4526152a94292a1a961425121a985a64296927686a576a56194a9649254915491a2a492a752a4526152a05292a1a961425185a6429661a521a57465a265956486549154956292a1)) = box36647_7_gram364_run0 := by decide +kernel

private def box36647_7_gram364_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram364_run0.bind (run row36647Orientation.signs 8 0xa120a21021a9a1959154a08395629542a34292a1a9618041a021321081a943a84296619498549154215491a2a4929562a45261529542a34292a1a961312085a94296619498549154215491a243729562a4526152a94292a1a961425121a985a64296927686a576a56194a9649254915491a2a492a752a4526152a05292a1a961425185a6429661a5))).map Grid.toRows)
private def box36647_7_gram364_run8 : Option (Grid 11) := box36647_7_gram364_run8Rows.map Grid.ofRows
private theorem box36647_7_gram364_run8_eq : (box36647_7_gram364_run0.bind (run row36647Orientation.signs 8 0xa120a21021a9a1959154a08395629542a34292a1a9618041a021321081a943a84296619498549154215491a2a4929562a45261529542a34292a1a961312085a94296619498549154215491a243729562a4526152a94292a1a961425121a985a64296927686a576a56194a9649254915491a2a492a752a4526152a05292a1a961425185a6429661a5)) = box36647_7_gram364_run8 := by decide +kernel

private def box36647_7_gram364_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram364_run8.bind (run row36647Orientation.signs 8 0xa120a21021a9a1959154a08395629542a34292a1a9618041a021321081a943a84296619498549154215491a2a4929562a45261529542a34292a1a961312085a94296619498549154215491a243729562a4526152a94292a1a961425121a985a64296927686a576a56194a9649254915491a2a492a752a452))).map Grid.toRows)
private def box36647_7_gram364_run16 : Option (Grid 11) := box36647_7_gram364_run16Rows.map Grid.ofRows
private theorem box36647_7_gram364_run16_eq : (box36647_7_gram364_run8.bind (run row36647Orientation.signs 8 0xa120a21021a9a1959154a08395629542a34292a1a9618041a021321081a943a84296619498549154215491a2a4929562a45261529542a34292a1a961312085a94296619498549154215491a243729562a4526152a94292a1a961425121a985a64296927686a576a56194a9649254915491a2a492a752a452)) = box36647_7_gram364_run16 := by decide +kernel

private def box36647_7_gram364_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram364_run16.bind (run row36647Orientation.signs 8 0xa120a21021a9a1959154a08395629542a34292a1a9618041a021321081a943a84296619498549154215491a2a4929562a45261529542a34292a1a961312085a94296619498549154215491a243729562a4526152a94292a1a961425121a985a64296927686a576a5))).map Grid.toRows)
private def box36647_7_gram364_run24 : Option (Grid 11) := box36647_7_gram364_run24Rows.map Grid.ofRows
private theorem box36647_7_gram364_run24_eq : (box36647_7_gram364_run16.bind (run row36647Orientation.signs 8 0xa120a21021a9a1959154a08395629542a34292a1a9618041a021321081a943a84296619498549154215491a2a4929562a45261529542a34292a1a961312085a94296619498549154215491a243729562a4526152a94292a1a961425121a985a64296927686a576a5)) = box36647_7_gram364_run24 := by decide +kernel

private def box36647_7_gram364_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram364_run24.bind (run row36647Orientation.signs 8 0xa120a21021a9a1959154a08395629542a34292a1a9618041a021321081a943a84296619498549154215491a2a4929562a45261529542a34292a1a961312085a94296619498549154215491a243729562a4526152a94292a1))).map Grid.toRows)
private def box36647_7_gram364_run32 : Option (Grid 11) := box36647_7_gram364_run32Rows.map Grid.ofRows
private theorem box36647_7_gram364_run32_eq : (box36647_7_gram364_run24.bind (run row36647Orientation.signs 8 0xa120a21021a9a1959154a08395629542a34292a1a9618041a021321081a943a84296619498549154215491a2a4929562a45261529542a34292a1a961312085a94296619498549154215491a243729562a4526152a94292a1)) = box36647_7_gram364_run32 := by decide +kernel

private def box36647_7_gram364_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram364_run32.bind (run row36647Orientation.signs 8 0xa120a21021a9a1959154a08395629542a34292a1a9618041a021321081a943a84296619498549154215491a2a4929562a45261529542a34292a1a961312085a94296619498549154))).map Grid.toRows)
private def box36647_7_gram364_run40 : Option (Grid 11) := box36647_7_gram364_run40Rows.map Grid.ofRows
private theorem box36647_7_gram364_run40_eq : (box36647_7_gram364_run32.bind (run row36647Orientation.signs 8 0xa120a21021a9a1959154a08395629542a34292a1a9618041a021321081a943a84296619498549154215491a2a4929562a45261529542a34292a1a961312085a94296619498549154)) = box36647_7_gram364_run40 := by decide +kernel

private def box36647_7_gram364_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram364_run40.bind (run row36647Orientation.signs 8 0xa120a21021a9a1959154a08395629542a34292a1a9618041a021321081a943a84296619498549154215491a2a4929562a45261529542a342))).map Grid.toRows)
private def box36647_7_gram364_run48 : Option (Grid 11) := box36647_7_gram364_run48Rows.map Grid.ofRows
private theorem box36647_7_gram364_run48_eq : (box36647_7_gram364_run40.bind (run row36647Orientation.signs 8 0xa120a21021a9a1959154a08395629542a34292a1a9618041a021321081a943a84296619498549154215491a2a4929562a45261529542a342)) = box36647_7_gram364_run48 := by decide +kernel

private def box36647_7_gram364_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram364_run48.bind (run row36647Orientation.signs 8 0xa120a21021a9a1959154a08395629542a34292a1a9618041a021321081a943a84296619498549154))).map Grid.toRows)
private def box36647_7_gram364_run56 : Option (Grid 11) := box36647_7_gram364_run56Rows.map Grid.ofRows
private theorem box36647_7_gram364_run56_eq : (box36647_7_gram364_run48.bind (run row36647Orientation.signs 8 0xa120a21021a9a1959154a08395629542a34292a1a9618041a021321081a943a84296619498549154)) = box36647_7_gram364_run56 := by decide +kernel

private def box36647_7_gram364_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram364_run56.bind (run row36647Orientation.signs 8 0xa120a21021a9a1959154a08395629542a34292a1a9618041))).map Grid.toRows)
private def box36647_7_gram364_run64 : Option (Grid 11) := box36647_7_gram364_run64Rows.map Grid.ofRows
private theorem box36647_7_gram364_run64_eq : (box36647_7_gram364_run56.bind (run row36647Orientation.signs 8 0xa120a21021a9a1959154a08395629542a34292a1a9618041)) = box36647_7_gram364_run64 := by decide +kernel

private def box36647_7_gram364_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram364_run64.bind (run row36647Orientation.signs 4 0xa120a21021a9a195))).map Grid.toRows)
private def box36647_7_gram364_run72 : Option (Grid 11) := box36647_7_gram364_run72Rows.map Grid.ofRows
private theorem box36647_7_gram364_run72_eq : (box36647_7_gram364_run64.bind (run row36647Orientation.signs 4 0xa120a21021a9a195)) = box36647_7_gram364_run72 := by decide +kernel

private theorem box36647_7_gram364_run : box36647_7_gram362_right.bind (run row36647Orientation.signs 76 0xa120a21021a9a1959154a08395629542a34292a1a9618041a021321081a943a84296619498549154215491a2a4929562a45261529542a34292a1a961312085a94296619498549154215491a243729562a4526152a94292a1a961425121a985a64296927686a576a56194a9649254915491a2a492a752a4526152a05292a1a961425185a6429661a521a57465a265956486549154956292a1) = box36647_7_gram364_run72 :=
  run_from_eq row36647Orientation.signs 8 68 0xa120a21021a9a1959154a08395629542a34292a1a9618041a021321081a943a84296619498549154215491a2a4929562a45261529542a34292a1a961312085a94296619498549154215491a243729562a4526152a94292a1a961425121a985a64296927686a576a56194a9649254915491a2a492a752a4526152a05292a1a961425185a6429661a521a57465a265956486549154956292a1 box36647_7_gram364_run0_eq (run_from_eq row36647Orientation.signs 8 60 0xa120a21021a9a1959154a08395629542a34292a1a9618041a021321081a943a84296619498549154215491a2a4929562a45261529542a34292a1a961312085a94296619498549154215491a243729562a4526152a94292a1a961425121a985a64296927686a576a56194a9649254915491a2a492a752a4526152a05292a1a961425185a6429661a5 box36647_7_gram364_run8_eq (run_from_eq row36647Orientation.signs 8 52 0xa120a21021a9a1959154a08395629542a34292a1a9618041a021321081a943a84296619498549154215491a2a4929562a45261529542a34292a1a961312085a94296619498549154215491a243729562a4526152a94292a1a961425121a985a64296927686a576a56194a9649254915491a2a492a752a452 box36647_7_gram364_run16_eq (run_from_eq row36647Orientation.signs 8 44 0xa120a21021a9a1959154a08395629542a34292a1a9618041a021321081a943a84296619498549154215491a2a4929562a45261529542a34292a1a961312085a94296619498549154215491a243729562a4526152a94292a1a961425121a985a64296927686a576a5 box36647_7_gram364_run24_eq (run_from_eq row36647Orientation.signs 8 36 0xa120a21021a9a1959154a08395629542a34292a1a9618041a021321081a943a84296619498549154215491a2a4929562a45261529542a34292a1a961312085a94296619498549154215491a243729562a4526152a94292a1 box36647_7_gram364_run32_eq (run_from_eq row36647Orientation.signs 8 28 0xa120a21021a9a1959154a08395629542a34292a1a9618041a021321081a943a84296619498549154215491a2a4929562a45261529542a34292a1a961312085a94296619498549154 box36647_7_gram364_run40_eq (run_from_eq row36647Orientation.signs 8 20 0xa120a21021a9a1959154a08395629542a34292a1a9618041a021321081a943a84296619498549154215491a2a4929562a45261529542a342 box36647_7_gram364_run48_eq (run_from_eq row36647Orientation.signs 8 12 0xa120a21021a9a1959154a08395629542a34292a1a9618041a021321081a943a84296619498549154 box36647_7_gram364_run56_eq (run_from_eq row36647Orientation.signs 8 4 0xa120a21021a9a1959154a08395629542a34292a1a9618041 box36647_7_gram364_run64_eq (box36647_7_gram364_run72_eq)))))))))

def box36647_7_gram364 : Tree 11 := .close 76 0xa120a21021a9a1959154a08395629542a34292a1a9618041a021321081a943a84296619498549154215491a2a4929562a45261529542a34292a1a961312085a94296619498549154215491a243729562a4526152a94292a1a961425121a985a64296927686a576a56194a9649254915491a2a492a752a4526152a05292a1a961425185a6429661a521a57465a265956486549154956292a1
private theorem box36647_7_gram364_checked : box36647_7_gram364.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram362_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram364_run (by decide +kernel)

def box36647_7_gram362 : Tree 11 := .split 11 0xa964a452429692a16194a96498649154a49695648654 5 6 (159642561373885) box36647_7_gram363 box36647_7_gram364
private theorem box36647_7_gram362_checked : box36647_7_gram362.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram361_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram362_run box36647_7_gram362_left_eq box36647_7_gram362_right_eq box36647_7_gram363_checked box36647_7_gram364_checked

private def box36647_7_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram361_right.bind (run row36647Orientation.signs 8 0x42969254429692544296925442969254429692544296925442969254429692a19154a9649564))).map Grid.toRows)
private def box36647_7_gram365_run0 : Option (Grid 11) := box36647_7_gram365_run0Rows.map Grid.ofRows
private theorem box36647_7_gram365_run0_eq : (box36647_7_gram361_right.bind (run row36647Orientation.signs 8 0x42969254429692544296925442969254429692544296925442969254429692a19154a9649564)) = box36647_7_gram365_run0 := by decide +kernel

private def box36647_7_gram365_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram365_run0.bind (run row36647Orientation.signs 8 0x42969254429692544296925442969254429692544296))).map Grid.toRows)
private def box36647_7_gram365_run8 : Option (Grid 11) := box36647_7_gram365_run8Rows.map Grid.ofRows
private theorem box36647_7_gram365_run8_eq : (box36647_7_gram365_run0.bind (run row36647Orientation.signs 8 0x42969254429692544296925442969254429692544296)) = box36647_7_gram365_run8 := by decide +kernel

private def box36647_7_gram365_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram365_run8.bind (run row36647Orientation.signs 3 0x429692544296))).map Grid.toRows)
private def box36647_7_gram365_run16 : Option (Grid 11) := box36647_7_gram365_run16Rows.map Grid.ofRows
private theorem box36647_7_gram365_run16_eq : (box36647_7_gram365_run8.bind (run row36647Orientation.signs 3 0x429692544296)) = box36647_7_gram365_run16 := by decide +kernel

private theorem box36647_7_gram365_run : box36647_7_gram361_right.bind (run row36647Orientation.signs 19 0x42969254429692544296925442969254429692544296925442969254429692a19154a9649564) = box36647_7_gram365_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x42969254429692544296925442969254429692544296925442969254429692a19154a9649564 box36647_7_gram365_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x42969254429692544296925442969254429692544296 box36647_7_gram365_run8_eq (box36647_7_gram365_run16_eq))

private def box36647_7_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram365_run16 0 0 4 6 (-159642561373887) false).map Grid.toRows)
private def box36647_7_gram365_left : Option (Grid 11) := box36647_7_gram365_leftRows.map Grid.ofRows
private theorem box36647_7_gram365_left_eq : splitChild? row36647Orientation.signs box36647_7_gram365_run16 0 0 4 6 (-159642561373887) false = box36647_7_gram365_left := by decide +kernel

private def box36647_7_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram365_run16 0 0 4 6 (-159642561373887) true).map Grid.toRows)
private def box36647_7_gram365_right : Option (Grid 11) := box36647_7_gram365_rightRows.map Grid.ofRows
private theorem box36647_7_gram365_right_eq : splitChild? row36647Orientation.signs box36647_7_gram365_run16 0 0 4 6 (-159642561373887) true = box36647_7_gram365_right := by decide +kernel

private def box36647_7_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram365_left.bind (run row36647Orientation.signs 8 0x52414296926492542154425121a94296a96492549154a452a496429695649254))).map Grid.toRows)
private def box36647_7_gram366_run0 : Option (Grid 11) := box36647_7_gram366_run0Rows.map Grid.ofRows
private theorem box36647_7_gram366_run0_eq : (box36647_7_gram365_left.bind (run row36647Orientation.signs 8 0x52414296926492542154425121a94296a96492549154a452a496429695649254)) = box36647_7_gram366_run0 := by decide +kernel

private def box36647_7_gram366_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram366_run0.bind (run row36647Orientation.signs 8 0x52414296926492542154425121a94296))).map Grid.toRows)
private def box36647_7_gram366_run8 : Option (Grid 11) := box36647_7_gram366_run8Rows.map Grid.ofRows
private theorem box36647_7_gram366_run8_eq : (box36647_7_gram366_run0.bind (run row36647Orientation.signs 8 0x52414296926492542154425121a94296)) = box36647_7_gram366_run8 := by decide +kernel

private theorem box36647_7_gram366_run : box36647_7_gram365_left.bind (run row36647Orientation.signs 16 0x52414296926492542154425121a94296a96492549154a452a496429695649254) = box36647_7_gram366_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x52414296926492542154425121a94296a96492549154a452a496429695649254 box36647_7_gram366_run0_eq (box36647_7_gram366_run8_eq)

def box36647_7_gram366 : Tree 11 := .close 16 0x52414296926492542154425121a94296a96492549154a452a496429695649254
private theorem box36647_7_gram366_checked : box36647_7_gram366.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram365_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram366_run (by decide +kernel)

private def box36647_7_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram365_right.bind (run row36647Orientation.signs 8 0x52646542425121a9429692549154a9616194a9649564))).map Grid.toRows)
private def box36647_7_gram367_run0 : Option (Grid 11) := box36647_7_gram367_run0Rows.map Grid.ofRows
private theorem box36647_7_gram367_run0_eq : (box36647_7_gram365_right.bind (run row36647Orientation.signs 8 0x52646542425121a9429692549154a9616194a9649564)) = box36647_7_gram367_run0 := by decide +kernel

private def box36647_7_gram367_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram367_run0.bind (run row36647Orientation.signs 3 0x526465424251))).map Grid.toRows)
private def box36647_7_gram367_run8 : Option (Grid 11) := box36647_7_gram367_run8Rows.map Grid.ofRows
private theorem box36647_7_gram367_run8_eq : (box36647_7_gram367_run0.bind (run row36647Orientation.signs 3 0x526465424251)) = box36647_7_gram367_run8 := by decide +kernel

private theorem box36647_7_gram367_run : box36647_7_gram365_right.bind (run row36647Orientation.signs 11 0x52646542425121a9429692549154a9616194a9649564) = box36647_7_gram367_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x52646542425121a9429692549154a9616194a9649564 box36647_7_gram367_run0_eq (box36647_7_gram367_run8_eq)

def box36647_7_gram367 : Tree 11 := .close 11 0x52646542425121a9429692549154a9616194a9649564
private theorem box36647_7_gram367_checked : box36647_7_gram367.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram365_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram367_run (by decide +kernel)

def box36647_7_gram365 : Tree 11 := .split 19 0x42969254429692544296925442969254429692544296925442969254429692a19154a9649564 4 6 (-159642561373887) box36647_7_gram366 box36647_7_gram367
private theorem box36647_7_gram365_checked : box36647_7_gram365.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram361_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram365_run box36647_7_gram365_left_eq box36647_7_gram365_right_eq box36647_7_gram366_checked box36647_7_gram367_checked

def box36647_7_gram361 : Tree 11 := .split 2 0x42514051 4 6 (-172313925735363) box36647_7_gram362 box36647_7_gram365
private theorem box36647_7_gram361_checked : box36647_7_gram361.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram360_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram361_run box36647_7_gram361_left_eq box36647_7_gram361_right_eq box36647_7_gram362_checked box36647_7_gram365_checked

private def box36647_7_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram360_right.bind (run row36647Orientation.signs 4 0xa45242a591544251))).map Grid.toRows)
private def box36647_7_gram368_run0 : Option (Grid 11) := box36647_7_gram368_run0Rows.map Grid.ofRows
private theorem box36647_7_gram368_run0_eq : (box36647_7_gram360_right.bind (run row36647Orientation.signs 4 0xa45242a591544251)) = box36647_7_gram368_run0 := by decide +kernel

private theorem box36647_7_gram368_run : box36647_7_gram360_right.bind (run row36647Orientation.signs 4 0xa45242a591544251) = box36647_7_gram368_run0 :=
  box36647_7_gram368_run0_eq

private def box36647_7_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram368_run0 0 0 4 6 (-172313925735363) false).map Grid.toRows)
private def box36647_7_gram368_left : Option (Grid 11) := box36647_7_gram368_leftRows.map Grid.ofRows
private theorem box36647_7_gram368_left_eq : splitChild? row36647Orientation.signs box36647_7_gram368_run0 0 0 4 6 (-172313925735363) false = box36647_7_gram368_left := by decide +kernel

private def box36647_7_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram368_run0 0 0 4 6 (-172313925735363) true).map Grid.toRows)
private def box36647_7_gram368_right : Option (Grid 11) := box36647_7_gram368_rightRows.map Grid.ofRows
private theorem box36647_7_gram368_right_eq : splitChild? row36647Orientation.signs box36647_7_gram368_run0 0 0 4 6 (-172313925735363) true = box36647_7_gram368_right := by decide +kernel

private def box36647_7_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram368_left.bind (run row36647Orientation.signs 8 0x40828032403232a14351425154318031403182303120321082a921a980a943a8539731974296a1957195908532a498549154a08391a2a4929562a4529542a34292a1a9618031a0213120321085a981a921a993a843a842969276619532a47694a2549154a49274929562a0629062a452615298429542a34292a1a961312082a921a94296927661757694986482549154715443729562a452615292a1a961425121a982a674964296927686a561757694a96491547154a45292a1429785a6a4967496a9867465986495648654))).map Grid.toRows)
private def box36647_7_gram369_run0 : Option (Grid 11) := box36647_7_gram369_run0Rows.map Grid.ofRows
private theorem box36647_7_gram369_run0_eq : (box36647_7_gram368_left.bind (run row36647Orientation.signs 8 0x40828032403232a14351425154318031403182303120321082a921a980a943a8539731974296a1957195908532a498549154a08391a2a4929562a4529542a34292a1a9618031a0213120321085a981a921a993a843a842969276619532a47694a2549154a49274929562a0629062a452615298429542a34292a1a961312082a921a94296927661757694986482549154715443729562a452615292a1a961425121a982a674964296927686a561757694a96491547154a45292a1429785a6a4967496a9867465986495648654)) = box36647_7_gram369_run0 := by decide +kernel

private def box36647_7_gram369_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram369_run0.bind (run row36647Orientation.signs 8 0x40828032403232a14351425154318031403182303120321082a921a980a943a8539731974296a1957195908532a498549154a08391a2a4929562a4529542a34292a1a9618031a0213120321085a981a921a993a843a842969276619532a47694a2549154a49274929562a0629062a452615298429542a34292a1a961312082a921a94296927661757694986482549154715443729562a452615292a1a961425121a982a674964296927686a561757694a96491547154a45292a14297))).map Grid.toRows)
private def box36647_7_gram369_run8 : Option (Grid 11) := box36647_7_gram369_run8Rows.map Grid.ofRows
private theorem box36647_7_gram369_run8_eq : (box36647_7_gram369_run0.bind (run row36647Orientation.signs 8 0x40828032403232a14351425154318031403182303120321082a921a980a943a8539731974296a1957195908532a498549154a08391a2a4929562a4529542a34292a1a9618031a0213120321085a981a921a993a843a842969276619532a47694a2549154a49274929562a0629062a452615298429542a34292a1a961312082a921a94296927661757694986482549154715443729562a452615292a1a961425121a982a674964296927686a561757694a96491547154a45292a14297)) = box36647_7_gram369_run8 := by decide +kernel

private def box36647_7_gram369_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram369_run8.bind (run row36647Orientation.signs 8 0x40828032403232a14351425154318031403182303120321082a921a980a943a8539731974296a1957195908532a498549154a08391a2a4929562a4529542a34292a1a9618031a0213120321085a981a921a993a843a842969276619532a47694a2549154a49274929562a0629062a452615298429542a34292a1a961312082a921a94296927661757694986482549154715443729562a452615292a1a961425121a982a674964296927686a5))).map Grid.toRows)
private def box36647_7_gram369_run16 : Option (Grid 11) := box36647_7_gram369_run16Rows.map Grid.ofRows
private theorem box36647_7_gram369_run16_eq : (box36647_7_gram369_run8.bind (run row36647Orientation.signs 8 0x40828032403232a14351425154318031403182303120321082a921a980a943a8539731974296a1957195908532a498549154a08391a2a4929562a4529542a34292a1a9618031a0213120321085a981a921a993a843a842969276619532a47694a2549154a49274929562a0629062a452615298429542a34292a1a961312082a921a94296927661757694986482549154715443729562a452615292a1a961425121a982a674964296927686a5)) = box36647_7_gram369_run16 := by decide +kernel

private def box36647_7_gram369_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram369_run16.bind (run row36647Orientation.signs 8 0x40828032403232a14351425154318031403182303120321082a921a980a943a8539731974296a1957195908532a498549154a08391a2a4929562a4529542a34292a1a9618031a0213120321085a981a921a993a843a842969276619532a47694a2549154a49274929562a0629062a452615298429542a34292a1a961312082a921a94296927661757694986482549154715443729562a452615292a1))).map Grid.toRows)
private def box36647_7_gram369_run24 : Option (Grid 11) := box36647_7_gram369_run24Rows.map Grid.ofRows
private theorem box36647_7_gram369_run24_eq : (box36647_7_gram369_run16.bind (run row36647Orientation.signs 8 0x40828032403232a14351425154318031403182303120321082a921a980a943a8539731974296a1957195908532a498549154a08391a2a4929562a4529542a34292a1a9618031a0213120321085a981a921a993a843a842969276619532a47694a2549154a49274929562a0629062a452615298429542a34292a1a961312082a921a94296927661757694986482549154715443729562a452615292a1)) = box36647_7_gram369_run24 := by decide +kernel

private def box36647_7_gram369_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram369_run24.bind (run row36647Orientation.signs 8 0x40828032403232a14351425154318031403182303120321082a921a980a943a8539731974296a1957195908532a498549154a08391a2a4929562a4529542a34292a1a9618031a0213120321085a981a921a993a843a842969276619532a47694a2549154a49274929562a0629062a452615298429542a34292a1a961312082a921a942969276617576949864))).map Grid.toRows)
private def box36647_7_gram369_run32 : Option (Grid 11) := box36647_7_gram369_run32Rows.map Grid.ofRows
private theorem box36647_7_gram369_run32_eq : (box36647_7_gram369_run24.bind (run row36647Orientation.signs 8 0x40828032403232a14351425154318031403182303120321082a921a980a943a8539731974296a1957195908532a498549154a08391a2a4929562a4529542a34292a1a9618031a0213120321085a981a921a993a843a842969276619532a47694a2549154a49274929562a0629062a452615298429542a34292a1a961312082a921a942969276617576949864)) = box36647_7_gram369_run32 := by decide +kernel

private def box36647_7_gram369_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram369_run32.bind (run row36647Orientation.signs 8 0x40828032403232a14351425154318031403182303120321082a921a980a943a8539731974296a1957195908532a498549154a08391a2a4929562a4529542a34292a1a9618031a0213120321085a981a921a993a843a842969276619532a47694a2549154a49274929562a0629062a452615298429542a34292a1a961))).map Grid.toRows)
private def box36647_7_gram369_run40 : Option (Grid 11) := box36647_7_gram369_run40Rows.map Grid.ofRows
private theorem box36647_7_gram369_run40_eq : (box36647_7_gram369_run32.bind (run row36647Orientation.signs 8 0x40828032403232a14351425154318031403182303120321082a921a980a943a8539731974296a1957195908532a498549154a08391a2a4929562a4529542a34292a1a9618031a0213120321085a981a921a993a843a842969276619532a47694a2549154a49274929562a0629062a452615298429542a34292a1a961)) = box36647_7_gram369_run40 := by decide +kernel

private def box36647_7_gram369_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram369_run40.bind (run row36647Orientation.signs 8 0x40828032403232a14351425154318031403182303120321082a921a980a943a8539731974296a1957195908532a498549154a08391a2a4929562a4529542a34292a1a9618031a0213120321085a981a921a993a843a842969276619532a47694a2549154a49274929562a062))).map Grid.toRows)
private def box36647_7_gram369_run48 : Option (Grid 11) := box36647_7_gram369_run48Rows.map Grid.ofRows
private theorem box36647_7_gram369_run48_eq : (box36647_7_gram369_run40.bind (run row36647Orientation.signs 8 0x40828032403232a14351425154318031403182303120321082a921a980a943a8539731974296a1957195908532a498549154a08391a2a4929562a4529542a34292a1a9618031a0213120321085a981a921a993a843a842969276619532a47694a2549154a49274929562a062)) = box36647_7_gram369_run48 := by decide +kernel

private def box36647_7_gram369_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram369_run48.bind (run row36647Orientation.signs 8 0x40828032403232a14351425154318031403182303120321082a921a980a943a8539731974296a1957195908532a498549154a08391a2a4929562a4529542a34292a1a9618031a0213120321085a981a921a993a843a8429692766195))).map Grid.toRows)
private def box36647_7_gram369_run56 : Option (Grid 11) := box36647_7_gram369_run56Rows.map Grid.ofRows
private theorem box36647_7_gram369_run56_eq : (box36647_7_gram369_run48.bind (run row36647Orientation.signs 8 0x40828032403232a14351425154318031403182303120321082a921a980a943a8539731974296a1957195908532a498549154a08391a2a4929562a4529542a34292a1a9618031a0213120321085a981a921a993a843a8429692766195)) = box36647_7_gram369_run56 := by decide +kernel

private def box36647_7_gram369_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram369_run56.bind (run row36647Orientation.signs 8 0x40828032403232a14351425154318031403182303120321082a921a980a943a8539731974296a1957195908532a498549154a08391a2a4929562a4529542a34292a1a9618031a02131203210))).map Grid.toRows)
private def box36647_7_gram369_run64 : Option (Grid 11) := box36647_7_gram369_run64Rows.map Grid.ofRows
private theorem box36647_7_gram369_run64_eq : (box36647_7_gram369_run56.bind (run row36647Orientation.signs 8 0x40828032403232a14351425154318031403182303120321082a921a980a943a8539731974296a1957195908532a498549154a08391a2a4929562a4529542a34292a1a9618031a02131203210)) = box36647_7_gram369_run64 := by decide +kernel

private def box36647_7_gram369_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram369_run64.bind (run row36647Orientation.signs 8 0x40828032403232a14351425154318031403182303120321082a921a980a943a8539731974296a1957195908532a498549154a08391a2a4929562a452))).map Grid.toRows)
private def box36647_7_gram369_run72 : Option (Grid 11) := box36647_7_gram369_run72Rows.map Grid.ofRows
private theorem box36647_7_gram369_run72_eq : (box36647_7_gram369_run64.bind (run row36647Orientation.signs 8 0x40828032403232a14351425154318031403182303120321082a921a980a943a8539731974296a1957195908532a498549154a08391a2a4929562a452)) = box36647_7_gram369_run72 := by decide +kernel

private def box36647_7_gram369_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram369_run72.bind (run row36647Orientation.signs 8 0x40828032403232a14351425154318031403182303120321082a921a980a943a8539731974296a19571959085))).map Grid.toRows)
private def box36647_7_gram369_run80 : Option (Grid 11) := box36647_7_gram369_run80Rows.map Grid.ofRows
private theorem box36647_7_gram369_run80_eq : (box36647_7_gram369_run72.bind (run row36647Orientation.signs 8 0x40828032403232a14351425154318031403182303120321082a921a980a943a8539731974296a19571959085)) = box36647_7_gram369_run80 := by decide +kernel

private def box36647_7_gram369_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram369_run80.bind (run row36647Orientation.signs 8 0x40828032403232a14351425154318031403182303120321082a921a9))).map Grid.toRows)
private def box36647_7_gram369_run88 : Option (Grid 11) := box36647_7_gram369_run88Rows.map Grid.ofRows
private theorem box36647_7_gram369_run88_eq : (box36647_7_gram369_run80.bind (run row36647Orientation.signs 8 0x40828032403232a14351425154318031403182303120321082a921a9)) = box36647_7_gram369_run88 := by decide +kernel

private def box36647_7_gram369_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram369_run88.bind (run row36647Orientation.signs 6 0x40828032403232a143514251))).map Grid.toRows)
private def box36647_7_gram369_run96 : Option (Grid 11) := box36647_7_gram369_run96Rows.map Grid.ofRows
private theorem box36647_7_gram369_run96_eq : (box36647_7_gram369_run88.bind (run row36647Orientation.signs 6 0x40828032403232a143514251)) = box36647_7_gram369_run96 := by decide +kernel

private theorem box36647_7_gram369_run : box36647_7_gram368_left.bind (run row36647Orientation.signs 102 0x40828032403232a14351425154318031403182303120321082a921a980a943a8539731974296a1957195908532a498549154a08391a2a4929562a4529542a34292a1a9618031a0213120321085a981a921a993a843a842969276619532a47694a2549154a49274929562a0629062a452615298429542a34292a1a961312082a921a94296927661757694986482549154715443729562a452615292a1a961425121a982a674964296927686a561757694a96491547154a45292a1429785a6a4967496a9867465986495648654) = box36647_7_gram369_run96 :=
  run_from_eq row36647Orientation.signs 8 94 0x40828032403232a14351425154318031403182303120321082a921a980a943a8539731974296a1957195908532a498549154a08391a2a4929562a4529542a34292a1a9618031a0213120321085a981a921a993a843a842969276619532a47694a2549154a49274929562a0629062a452615298429542a34292a1a961312082a921a94296927661757694986482549154715443729562a452615292a1a961425121a982a674964296927686a561757694a96491547154a45292a1429785a6a4967496a9867465986495648654 box36647_7_gram369_run0_eq (run_from_eq row36647Orientation.signs 8 86 0x40828032403232a14351425154318031403182303120321082a921a980a943a8539731974296a1957195908532a498549154a08391a2a4929562a4529542a34292a1a9618031a0213120321085a981a921a993a843a842969276619532a47694a2549154a49274929562a0629062a452615298429542a34292a1a961312082a921a94296927661757694986482549154715443729562a452615292a1a961425121a982a674964296927686a561757694a96491547154a45292a14297 box36647_7_gram369_run8_eq (run_from_eq row36647Orientation.signs 8 78 0x40828032403232a14351425154318031403182303120321082a921a980a943a8539731974296a1957195908532a498549154a08391a2a4929562a4529542a34292a1a9618031a0213120321085a981a921a993a843a842969276619532a47694a2549154a49274929562a0629062a452615298429542a34292a1a961312082a921a94296927661757694986482549154715443729562a452615292a1a961425121a982a674964296927686a5 box36647_7_gram369_run16_eq (run_from_eq row36647Orientation.signs 8 70 0x40828032403232a14351425154318031403182303120321082a921a980a943a8539731974296a1957195908532a498549154a08391a2a4929562a4529542a34292a1a9618031a0213120321085a981a921a993a843a842969276619532a47694a2549154a49274929562a0629062a452615298429542a34292a1a961312082a921a94296927661757694986482549154715443729562a452615292a1 box36647_7_gram369_run24_eq (run_from_eq row36647Orientation.signs 8 62 0x40828032403232a14351425154318031403182303120321082a921a980a943a8539731974296a1957195908532a498549154a08391a2a4929562a4529542a34292a1a9618031a0213120321085a981a921a993a843a842969276619532a47694a2549154a49274929562a0629062a452615298429542a34292a1a961312082a921a942969276617576949864 box36647_7_gram369_run32_eq (run_from_eq row36647Orientation.signs 8 54 0x40828032403232a14351425154318031403182303120321082a921a980a943a8539731974296a1957195908532a498549154a08391a2a4929562a4529542a34292a1a9618031a0213120321085a981a921a993a843a842969276619532a47694a2549154a49274929562a0629062a452615298429542a34292a1a961 box36647_7_gram369_run40_eq (run_from_eq row36647Orientation.signs 8 46 0x40828032403232a14351425154318031403182303120321082a921a980a943a8539731974296a1957195908532a498549154a08391a2a4929562a4529542a34292a1a9618031a0213120321085a981a921a993a843a842969276619532a47694a2549154a49274929562a062 box36647_7_gram369_run48_eq (run_from_eq row36647Orientation.signs 8 38 0x40828032403232a14351425154318031403182303120321082a921a980a943a8539731974296a1957195908532a498549154a08391a2a4929562a4529542a34292a1a9618031a0213120321085a981a921a993a843a8429692766195 box36647_7_gram369_run56_eq (run_from_eq row36647Orientation.signs 8 30 0x40828032403232a14351425154318031403182303120321082a921a980a943a8539731974296a1957195908532a498549154a08391a2a4929562a4529542a34292a1a9618031a02131203210 box36647_7_gram369_run64_eq (run_from_eq row36647Orientation.signs 8 22 0x40828032403232a14351425154318031403182303120321082a921a980a943a8539731974296a1957195908532a498549154a08391a2a4929562a452 box36647_7_gram369_run72_eq (run_from_eq row36647Orientation.signs 8 14 0x40828032403232a14351425154318031403182303120321082a921a980a943a8539731974296a19571959085 box36647_7_gram369_run80_eq (run_from_eq row36647Orientation.signs 8 6 0x40828032403232a14351425154318031403182303120321082a921a9 box36647_7_gram369_run88_eq (box36647_7_gram369_run96_eq))))))))))))

def box36647_7_gram369 : Tree 11 := .close 102 0x40828032403232a14351425154318031403182303120321082a921a980a943a8539731974296a1957195908532a498549154a08391a2a4929562a4529542a34292a1a9618031a0213120321085a981a921a993a843a842969276619532a47694a2549154a49274929562a0629062a452615298429542a34292a1a961312082a921a94296927661757694986482549154715443729562a452615292a1a961425121a982a674964296927686a561757694a96491547154a45292a1429785a6a4967496a9867465986495648654
private theorem box36647_7_gram369_checked : box36647_7_gram369.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram368_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram369_run (by decide +kernel)

private def box36647_7_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram368_right.bind (run row36647Orientation.signs 8 0x4296926492a1a961425121a94296619491a2a9616194915492a1a9649564))).map Grid.toRows)
private def box36647_7_gram370_run0 : Option (Grid 11) := box36647_7_gram370_run0Rows.map Grid.ofRows
private theorem box36647_7_gram370_run0_eq : (box36647_7_gram368_right.bind (run row36647Orientation.signs 8 0x4296926492a1a961425121a94296619491a2a9616194915492a1a9649564)) = box36647_7_gram370_run0 := by decide +kernel

private def box36647_7_gram370_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram370_run0.bind (run row36647Orientation.signs 7 0x4296926492a1a961425121a94296))).map Grid.toRows)
private def box36647_7_gram370_run8 : Option (Grid 11) := box36647_7_gram370_run8Rows.map Grid.ofRows
private theorem box36647_7_gram370_run8_eq : (box36647_7_gram370_run0.bind (run row36647Orientation.signs 7 0x4296926492a1a961425121a94296)) = box36647_7_gram370_run8 := by decide +kernel

private theorem box36647_7_gram370_run : box36647_7_gram368_right.bind (run row36647Orientation.signs 15 0x4296926492a1a961425121a94296619491a2a9616194915492a1a9649564) = box36647_7_gram370_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x4296926492a1a961425121a94296619491a2a9616194915492a1a9649564 box36647_7_gram370_run0_eq (box36647_7_gram370_run8_eq)

def box36647_7_gram370 : Tree 11 := .close 15 0x4296926492a1a961425121a94296619491a2a9616194915492a1a9649564
private theorem box36647_7_gram370_checked : box36647_7_gram370.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram368_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram370_run (by decide +kernel)

def box36647_7_gram368 : Tree 11 := .split 4 0xa45242a591544251 4 6 (-172313925735363) box36647_7_gram369 box36647_7_gram370
private theorem box36647_7_gram368_checked : box36647_7_gram368.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram360_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram368_run box36647_7_gram368_left_eq box36647_7_gram368_right_eq box36647_7_gram369_checked box36647_7_gram370_checked

def box36647_7_gram360 : Tree 11 := .split 6 0x50626152605221a5a2655062 4 5 (70943010843551) box36647_7_gram361 box36647_7_gram368
private theorem box36647_7_gram360_checked : box36647_7_gram360.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram359_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram360_run box36647_7_gram360_left_eq box36647_7_gram360_right_eq box36647_7_gram361_checked box36647_7_gram368_checked

private def box36647_7_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram359_right.bind (run row36647Orientation.signs 8 0x7496927676a571a2a752615295a621a5a265))).map Grid.toRows)
private def box36647_7_gram371_run0 : Option (Grid 11) := box36647_7_gram371_run0Rows.map Grid.ofRows
private theorem box36647_7_gram371_run0_eq : (box36647_7_gram359_right.bind (run row36647Orientation.signs 8 0x7496927676a571a2a752615295a621a5a265)) = box36647_7_gram371_run0 := by decide +kernel

private def box36647_7_gram371_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram371_run0.bind (run row36647Orientation.signs 1 0x7496))).map Grid.toRows)
private def box36647_7_gram371_run8 : Option (Grid 11) := box36647_7_gram371_run8Rows.map Grid.ofRows
private theorem box36647_7_gram371_run8_eq : (box36647_7_gram371_run0.bind (run row36647Orientation.signs 1 0x7496)) = box36647_7_gram371_run8 := by decide +kernel

private theorem box36647_7_gram371_run : box36647_7_gram359_right.bind (run row36647Orientation.signs 9 0x7496927676a571a2a752615295a621a5a265) = box36647_7_gram371_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x7496927676a571a2a752615295a621a5a265 box36647_7_gram371_run0_eq (box36647_7_gram371_run8_eq)

private def box36647_7_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram371_run8 0 0 4 5 (70943010843551) false).map Grid.toRows)
private def box36647_7_gram371_left : Option (Grid 11) := box36647_7_gram371_leftRows.map Grid.ofRows
private theorem box36647_7_gram371_left_eq : splitChild? row36647Orientation.signs box36647_7_gram371_run8 0 0 4 5 (70943010843551) false = box36647_7_gram371_left := by decide +kernel

private def box36647_7_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram371_run8 0 0 4 5 (70943010843551) true).map Grid.toRows)
private def box36647_7_gram371_right : Option (Grid 11) := box36647_7_gram371_rightRows.map Grid.ofRows
private theorem box36647_7_gram371_right_eq : splitChild? row36647Orientation.signs box36647_7_gram371_run8 0 0 4 5 (70943010843551) true = box36647_7_gram371_right := by decide +kernel

private def box36647_7_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram371_left.bind (run row36647Orientation.signs 2 0x91544251))).map Grid.toRows)
private def box36647_7_gram372_run0 : Option (Grid 11) := box36647_7_gram372_run0Rows.map Grid.ofRows
private theorem box36647_7_gram372_run0_eq : (box36647_7_gram371_left.bind (run row36647Orientation.signs 2 0x91544251)) = box36647_7_gram372_run0 := by decide +kernel

private theorem box36647_7_gram372_run : box36647_7_gram371_left.bind (run row36647Orientation.signs 2 0x91544251) = box36647_7_gram372_run0 :=
  box36647_7_gram372_run0_eq

private def box36647_7_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram372_run0 0 0 4 6 (-172313925735363) false).map Grid.toRows)
private def box36647_7_gram372_left : Option (Grid 11) := box36647_7_gram372_leftRows.map Grid.ofRows
private theorem box36647_7_gram372_left_eq : splitChild? row36647Orientation.signs box36647_7_gram372_run0 0 0 4 6 (-172313925735363) false = box36647_7_gram372_left := by decide +kernel

private def box36647_7_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram372_run0 0 0 4 6 (-172313925735363) true).map Grid.toRows)
private def box36647_7_gram372_right : Option (Grid 11) := box36647_7_gram372_rightRows.map Grid.ofRows
private theorem box36647_7_gram372_right_eq : splitChild? row36647Orientation.signs box36647_7_gram372_run0 0 0 4 6 (-172313925735363) true = box36647_7_gram372_right := by decide +kernel

private def box36647_7_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram372_left.bind (run row36647Orientation.signs 8 0x21303276317676946354725471542154615263a15341312063a843a8649774964296617532a476946594925471542154a4924372a45261529542a34292a1a96142516497749642962176617576949254915471546154437242977496a9867465a2656594986495648654))).map Grid.toRows)
private def box36647_7_gram373_run0 : Option (Grid 11) := box36647_7_gram373_run0Rows.map Grid.ofRows
private theorem box36647_7_gram373_run0_eq : (box36647_7_gram372_left.bind (run row36647Orientation.signs 8 0x21303276317676946354725471542154615263a15341312063a843a8649774964296617532a476946594925471542154a4924372a45261529542a34292a1a96142516497749642962176617576949254915471546154437242977496a9867465a2656594986495648654)) = box36647_7_gram373_run0 := by decide +kernel

private def box36647_7_gram373_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram373_run0.bind (run row36647Orientation.signs 8 0x21303276317676946354725471542154615263a15341312063a843a8649774964296617532a476946594925471542154a4924372a45261529542a34292a1a9614251649774964296217661757694925491547154615443724297))).map Grid.toRows)
private def box36647_7_gram373_run8 : Option (Grid 11) := box36647_7_gram373_run8Rows.map Grid.ofRows
private theorem box36647_7_gram373_run8_eq : (box36647_7_gram373_run0.bind (run row36647Orientation.signs 8 0x21303276317676946354725471542154615263a15341312063a843a8649774964296617532a476946594925471542154a4924372a45261529542a34292a1a9614251649774964296217661757694925491547154615443724297)) = box36647_7_gram373_run8 := by decide +kernel

private def box36647_7_gram373_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram373_run8.bind (run row36647Orientation.signs 8 0x21303276317676946354725471542154615263a15341312063a843a8649774964296617532a476946594925471542154a4924372a45261529542a34292a1a96142516497749642962176))).map Grid.toRows)
private def box36647_7_gram373_run16 : Option (Grid 11) := box36647_7_gram373_run16Rows.map Grid.ofRows
private theorem box36647_7_gram373_run16_eq : (box36647_7_gram373_run8.bind (run row36647Orientation.signs 8 0x21303276317676946354725471542154615263a15341312063a843a8649774964296617532a476946594925471542154a4924372a45261529542a34292a1a96142516497749642962176)) = box36647_7_gram373_run16 := by decide +kernel

private def box36647_7_gram373_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram373_run16.bind (run row36647Orientation.signs 8 0x21303276317676946354725471542154615263a15341312063a843a8649774964296617532a476946594925471542154a4924372a45261529542))).map Grid.toRows)
private def box36647_7_gram373_run24 : Option (Grid 11) := box36647_7_gram373_run24Rows.map Grid.ofRows
private theorem box36647_7_gram373_run24_eq : (box36647_7_gram373_run16.bind (run row36647Orientation.signs 8 0x21303276317676946354725471542154615263a15341312063a843a8649774964296617532a476946594925471542154a4924372a45261529542)) = box36647_7_gram373_run24 := by decide +kernel

private def box36647_7_gram373_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram373_run24.bind (run row36647Orientation.signs 8 0x21303276317676946354725471542154615263a15341312063a843a8649774964296617532a476946594))).map Grid.toRows)
private def box36647_7_gram373_run32 : Option (Grid 11) := box36647_7_gram373_run32Rows.map Grid.ofRows
private theorem box36647_7_gram373_run32_eq : (box36647_7_gram373_run24.bind (run row36647Orientation.signs 8 0x21303276317676946354725471542154615263a15341312063a843a8649774964296617532a476946594)) = box36647_7_gram373_run32 := by decide +kernel

private def box36647_7_gram373_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram373_run32.bind (run row36647Orientation.signs 8 0x21303276317676946354725471542154615263a15341312063a8))).map Grid.toRows)
private def box36647_7_gram373_run40 : Option (Grid 11) := box36647_7_gram373_run40Rows.map Grid.ofRows
private theorem box36647_7_gram373_run40_eq : (box36647_7_gram373_run32.bind (run row36647Orientation.signs 8 0x21303276317676946354725471542154615263a15341312063a8)) = box36647_7_gram373_run40 := by decide +kernel

private def box36647_7_gram373_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram373_run40.bind (run row36647Orientation.signs 5 0x21303276317676946354))).map Grid.toRows)
private def box36647_7_gram373_run48 : Option (Grid 11) := box36647_7_gram373_run48Rows.map Grid.ofRows
private theorem box36647_7_gram373_run48_eq : (box36647_7_gram373_run40.bind (run row36647Orientation.signs 5 0x21303276317676946354)) = box36647_7_gram373_run48 := by decide +kernel

private theorem box36647_7_gram373_run : box36647_7_gram372_left.bind (run row36647Orientation.signs 53 0x21303276317676946354725471542154615263a15341312063a843a8649774964296617532a476946594925471542154a4924372a45261529542a34292a1a96142516497749642962176617576949254915471546154437242977496a9867465a2656594986495648654) = box36647_7_gram373_run48 :=
  run_from_eq row36647Orientation.signs 8 45 0x21303276317676946354725471542154615263a15341312063a843a8649774964296617532a476946594925471542154a4924372a45261529542a34292a1a96142516497749642962176617576949254915471546154437242977496a9867465a2656594986495648654 box36647_7_gram373_run0_eq (run_from_eq row36647Orientation.signs 8 37 0x21303276317676946354725471542154615263a15341312063a843a8649774964296617532a476946594925471542154a4924372a45261529542a34292a1a9614251649774964296217661757694925491547154615443724297 box36647_7_gram373_run8_eq (run_from_eq row36647Orientation.signs 8 29 0x21303276317676946354725471542154615263a15341312063a843a8649774964296617532a476946594925471542154a4924372a45261529542a34292a1a96142516497749642962176 box36647_7_gram373_run16_eq (run_from_eq row36647Orientation.signs 8 21 0x21303276317676946354725471542154615263a15341312063a843a8649774964296617532a476946594925471542154a4924372a45261529542 box36647_7_gram373_run24_eq (run_from_eq row36647Orientation.signs 8 13 0x21303276317676946354725471542154615263a15341312063a843a8649774964296617532a476946594 box36647_7_gram373_run32_eq (run_from_eq row36647Orientation.signs 8 5 0x21303276317676946354725471542154615263a15341312063a8 box36647_7_gram373_run40_eq (box36647_7_gram373_run48_eq))))))

def box36647_7_gram373 : Tree 11 := .close 53 0x21303276317676946354725471542154615263a15341312063a843a8649774964296617532a476946594925471542154a4924372a45261529542a34292a1a96142516497749642962176617576949254915471546154437242977496a9867465a2656594986495648654
private theorem box36647_7_gram373_checked : box36647_7_gram373.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram372_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram373_run (by decide +kernel)

private def box36647_7_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram372_right.bind (run row36647Orientation.signs 8 0x9642425121a992649254a9614296a9649254a45242966194915492a1a9649564))).map Grid.toRows)
private def box36647_7_gram374_run0 : Option (Grid 11) := box36647_7_gram374_run0Rows.map Grid.ofRows
private theorem box36647_7_gram374_run0_eq : (box36647_7_gram372_right.bind (run row36647Orientation.signs 8 0x9642425121a992649254a9614296a9649254a45242966194915492a1a9649564)) = box36647_7_gram374_run0 := by decide +kernel

private def box36647_7_gram374_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram374_run0.bind (run row36647Orientation.signs 8 0x9642425121a992649254a9614296a964))).map Grid.toRows)
private def box36647_7_gram374_run8 : Option (Grid 11) := box36647_7_gram374_run8Rows.map Grid.ofRows
private theorem box36647_7_gram374_run8_eq : (box36647_7_gram374_run0.bind (run row36647Orientation.signs 8 0x9642425121a992649254a9614296a964)) = box36647_7_gram374_run8 := by decide +kernel

private theorem box36647_7_gram374_run : box36647_7_gram372_right.bind (run row36647Orientation.signs 16 0x9642425121a992649254a9614296a9649254a45242966194915492a1a9649564) = box36647_7_gram374_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x9642425121a992649254a9614296a9649254a45242966194915492a1a9649564 box36647_7_gram374_run0_eq (box36647_7_gram374_run8_eq)

def box36647_7_gram374 : Tree 11 := .close 16 0x9642425121a992649254a9614296a9649254a45242966194915492a1a9649564
private theorem box36647_7_gram374_checked : box36647_7_gram374.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram372_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram374_run (by decide +kernel)

def box36647_7_gram372 : Tree 11 := .split 2 0x91544251 4 6 (-172313925735363) box36647_7_gram373 box36647_7_gram374
private theorem box36647_7_gram372_checked : box36647_7_gram372.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram371_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram372_run box36647_7_gram372_left_eq box36647_7_gram372_right_eq box36647_7_gram373_checked box36647_7_gram374_checked

private def box36647_7_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram371_right.bind (run row36647Orientation.signs 8 0x917591547163549295626152954263a192a163913120321021a993a84296927676a5a195619598a432a4915491a2a49263729562a4526152a942a7429542a34292a1a96142513120429632a4a964925421544372a452615292a142514297217661757465915471547451))).map Grid.toRows)
private def box36647_7_gram375_run0 : Option (Grid 11) := box36647_7_gram375_run0Rows.map Grid.ofRows
private theorem box36647_7_gram375_run0_eq : (box36647_7_gram371_right.bind (run row36647Orientation.signs 8 0x917591547163549295626152954263a192a163913120321021a993a84296927676a5a195619598a432a4915491a2a49263729562a4526152a942a7429542a34292a1a96142513120429632a4a964925421544372a452615292a142514297217661757465915471547451)) = box36647_7_gram375_run0 := by decide +kernel

private def box36647_7_gram375_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram375_run0.bind (run row36647Orientation.signs 8 0x917591547163549295626152954263a192a163913120321021a993a84296927676a5a195619598a432a4915491a2a49263729562a4526152a942a7429542a34292a1a96142513120429632a4a964925421544372a452615292a1))).map Grid.toRows)
private def box36647_7_gram375_run8 : Option (Grid 11) := box36647_7_gram375_run8Rows.map Grid.ofRows
private theorem box36647_7_gram375_run8_eq : (box36647_7_gram375_run0.bind (run row36647Orientation.signs 8 0x917591547163549295626152954263a192a163913120321021a993a84296927676a5a195619598a432a4915491a2a49263729562a4526152a942a7429542a34292a1a96142513120429632a4a964925421544372a452615292a1)) = box36647_7_gram375_run8 := by decide +kernel

private def box36647_7_gram375_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram375_run8.bind (run row36647Orientation.signs 8 0x917591547163549295626152954263a192a163913120321021a993a84296927676a5a195619598a432a4915491a2a49263729562a4526152a942a7429542a34292a1a961425131204296))).map Grid.toRows)
private def box36647_7_gram375_run16 : Option (Grid 11) := box36647_7_gram375_run16Rows.map Grid.ofRows
private theorem box36647_7_gram375_run16_eq : (box36647_7_gram375_run8.bind (run row36647Orientation.signs 8 0x917591547163549295626152954263a192a163913120321021a993a84296927676a5a195619598a432a4915491a2a49263729562a4526152a942a7429542a34292a1a961425131204296)) = box36647_7_gram375_run16 := by decide +kernel

private def box36647_7_gram375_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram375_run16.bind (run row36647Orientation.signs 8 0x917591547163549295626152954263a192a163913120321021a993a84296927676a5a195619598a432a4915491a2a49263729562a4526152a942))).map Grid.toRows)
private def box36647_7_gram375_run24 : Option (Grid 11) := box36647_7_gram375_run24Rows.map Grid.ofRows
private theorem box36647_7_gram375_run24_eq : (box36647_7_gram375_run16.bind (run row36647Orientation.signs 8 0x917591547163549295626152954263a192a163913120321021a993a84296927676a5a195619598a432a4915491a2a49263729562a4526152a942)) = box36647_7_gram375_run24 := by decide +kernel

private def box36647_7_gram375_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram375_run24.bind (run row36647Orientation.signs 8 0x917591547163549295626152954263a192a163913120321021a993a84296927676a5a195619598a432a4))).map Grid.toRows)
private def box36647_7_gram375_run32 : Option (Grid 11) := box36647_7_gram375_run32Rows.map Grid.ofRows
private theorem box36647_7_gram375_run32_eq : (box36647_7_gram375_run24.bind (run row36647Orientation.signs 8 0x917591547163549295626152954263a192a163913120321021a993a84296927676a5a195619598a432a4)) = box36647_7_gram375_run32 := by decide +kernel

private def box36647_7_gram375_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram375_run32.bind (run row36647Orientation.signs 8 0x917591547163549295626152954263a192a163913120321021a9))).map Grid.toRows)
private def box36647_7_gram375_run40 : Option (Grid 11) := box36647_7_gram375_run40Rows.map Grid.ofRows
private theorem box36647_7_gram375_run40_eq : (box36647_7_gram375_run32.bind (run row36647Orientation.signs 8 0x917591547163549295626152954263a192a163913120321021a9)) = box36647_7_gram375_run40 := by decide +kernel

private def box36647_7_gram375_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram375_run40.bind (run row36647Orientation.signs 5 0x91759154716354929562))).map Grid.toRows)
private def box36647_7_gram375_run48 : Option (Grid 11) := box36647_7_gram375_run48Rows.map Grid.ofRows
private theorem box36647_7_gram375_run48_eq : (box36647_7_gram375_run40.bind (run row36647Orientation.signs 5 0x91759154716354929562)) = box36647_7_gram375_run48 := by decide +kernel

private theorem box36647_7_gram375_run : box36647_7_gram371_right.bind (run row36647Orientation.signs 53 0x917591547163549295626152954263a192a163913120321021a993a84296927676a5a195619598a432a4915491a2a49263729562a4526152a942a7429542a34292a1a96142513120429632a4a964925421544372a452615292a142514297217661757465915471547451) = box36647_7_gram375_run48 :=
  run_from_eq row36647Orientation.signs 8 45 0x917591547163549295626152954263a192a163913120321021a993a84296927676a5a195619598a432a4915491a2a49263729562a4526152a942a7429542a34292a1a96142513120429632a4a964925421544372a452615292a142514297217661757465915471547451 box36647_7_gram375_run0_eq (run_from_eq row36647Orientation.signs 8 37 0x917591547163549295626152954263a192a163913120321021a993a84296927676a5a195619598a432a4915491a2a49263729562a4526152a942a7429542a34292a1a96142513120429632a4a964925421544372a452615292a1 box36647_7_gram375_run8_eq (run_from_eq row36647Orientation.signs 8 29 0x917591547163549295626152954263a192a163913120321021a993a84296927676a5a195619598a432a4915491a2a49263729562a4526152a942a7429542a34292a1a961425131204296 box36647_7_gram375_run16_eq (run_from_eq row36647Orientation.signs 8 21 0x917591547163549295626152954263a192a163913120321021a993a84296927676a5a195619598a432a4915491a2a49263729562a4526152a942 box36647_7_gram375_run24_eq (run_from_eq row36647Orientation.signs 8 13 0x917591547163549295626152954263a192a163913120321021a993a84296927676a5a195619598a432a4 box36647_7_gram375_run32_eq (run_from_eq row36647Orientation.signs 8 5 0x917591547163549295626152954263a192a163913120321021a9 box36647_7_gram375_run40_eq (box36647_7_gram375_run48_eq))))))

def box36647_7_gram375 : Tree 11 := .close 53 0x917591547163549295626152954263a192a163913120321021a993a84296927676a5a195619598a432a4915491a2a49263729562a4526152a942a7429542a34292a1a96142513120429632a4a964925421544372a452615292a142514297217661757465915471547451
private theorem box36647_7_gram375_checked : box36647_7_gram375.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram371_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram375_run (by decide +kernel)

def box36647_7_gram371 : Tree 11 := .split 9 0x7496927676a571a2a752615295a621a5a265 4 5 (70943010843551) box36647_7_gram372 box36647_7_gram375
private theorem box36647_7_gram371_checked : box36647_7_gram371.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram359_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram371_run box36647_7_gram371_left_eq box36647_7_gram371_right_eq box36647_7_gram372_checked box36647_7_gram375_checked

def box36647_7_gram359 : Tree 11 := .split 1 0xa496 5 6 (172313925735362) box36647_7_gram360 box36647_7_gram371
private theorem box36647_7_gram359_checked : box36647_7_gram359.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram358_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram359_run box36647_7_gram359_left_eq box36647_7_gram359_right_eq box36647_7_gram360_checked box36647_7_gram371_checked

private theorem box36647_7_gram376_run : box36647_7_gram358_right.bind (run row36647Orientation.signs 0 0x0) = box36647_7_gram358_right :=
  run_from_zero row36647Orientation.signs 0 box36647_7_gram358_right

private def box36647_7_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram358_right 0 0 5 6 (172313925735362) false).map Grid.toRows)
private def box36647_7_gram376_left : Option (Grid 11) := box36647_7_gram376_leftRows.map Grid.ofRows
private theorem box36647_7_gram376_left_eq : splitChild? row36647Orientation.signs box36647_7_gram358_right 0 0 5 6 (172313925735362) false = box36647_7_gram376_left := by decide +kernel

private def box36647_7_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram358_right 0 0 5 6 (172313925735362) true).map Grid.toRows)
private def box36647_7_gram376_right : Option (Grid 11) := box36647_7_gram376_rightRows.map Grid.ofRows
private theorem box36647_7_gram376_right_eq : splitChild? row36647Orientation.signs box36647_7_gram358_right 0 0 5 6 (172313925735362) true = box36647_7_gram376_right := by decide +kernel

private def box36647_7_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram376_left.bind (run row36647Orientation.signs 4 0x615242a621a5a265))).map Grid.toRows)
private def box36647_7_gram377_run0 : Option (Grid 11) := box36647_7_gram377_run0Rows.map Grid.ofRows
private theorem box36647_7_gram377_run0_eq : (box36647_7_gram376_left.bind (run row36647Orientation.signs 4 0x615242a621a5a265)) = box36647_7_gram377_run0 := by decide +kernel

private theorem box36647_7_gram377_run : box36647_7_gram376_left.bind (run row36647Orientation.signs 4 0x615242a621a5a265) = box36647_7_gram377_run0 :=
  box36647_7_gram377_run0_eq

private def box36647_7_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram377_run0 0 0 4 5 (70943010843551) false).map Grid.toRows)
private def box36647_7_gram377_left : Option (Grid 11) := box36647_7_gram377_leftRows.map Grid.ofRows
private theorem box36647_7_gram377_left_eq : splitChild? row36647Orientation.signs box36647_7_gram377_run0 0 0 4 5 (70943010843551) false = box36647_7_gram377_left := by decide +kernel

private def box36647_7_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram377_run0 0 0 4 5 (70943010843551) true).map Grid.toRows)
private def box36647_7_gram377_right : Option (Grid 11) := box36647_7_gram377_rightRows.map Grid.ofRows
private theorem box36647_7_gram377_right_eq : splitChild? row36647Orientation.signs box36647_7_gram377_run0 0 0 4 5 (70943010843551) true = box36647_7_gram377_right := by decide +kernel

private def box36647_7_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram377_left.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_7_gram378_run0 : Option (Grid 11) := box36647_7_gram378_run0Rows.map Grid.ofRows
private theorem box36647_7_gram378_run0_eq : (box36647_7_gram377_left.bind (run row36647Orientation.signs 1 0x4251)) = box36647_7_gram378_run0 := by decide +kernel

private theorem box36647_7_gram378_run : box36647_7_gram377_left.bind (run row36647Orientation.signs 1 0x4251) = box36647_7_gram378_run0 :=
  box36647_7_gram378_run0_eq

private def box36647_7_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram378_run0 0 0 4 6 (-121628468289458) false).map Grid.toRows)
private def box36647_7_gram378_left : Option (Grid 11) := box36647_7_gram378_leftRows.map Grid.ofRows
private theorem box36647_7_gram378_left_eq : splitChild? row36647Orientation.signs box36647_7_gram378_run0 0 0 4 6 (-121628468289458) false = box36647_7_gram378_left := by decide +kernel

private def box36647_7_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram378_run0 0 0 4 6 (-121628468289458) true).map Grid.toRows)
private def box36647_7_gram378_right : Option (Grid 11) := box36647_7_gram378_rightRows.map Grid.ofRows
private theorem box36647_7_gram378_right_eq : splitChild? row36647Orientation.signs box36647_7_gram378_run0 0 0 4 6 (-121628468289458) true = box36647_7_gram378_right := by decide +kernel

private def box36647_7_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram378_left.bind (run row36647Orientation.signs 7 0x65424265429692a19154a9649564))).map Grid.toRows)
private def box36647_7_gram379_run0 : Option (Grid 11) := box36647_7_gram379_run0Rows.map Grid.ofRows
private theorem box36647_7_gram379_run0_eq : (box36647_7_gram378_left.bind (run row36647Orientation.signs 7 0x65424265429692a19154a9649564)) = box36647_7_gram379_run0 := by decide +kernel

private theorem box36647_7_gram379_run : box36647_7_gram378_left.bind (run row36647Orientation.signs 7 0x65424265429692a19154a9649564) = box36647_7_gram379_run0 :=
  box36647_7_gram379_run0_eq

def box36647_7_gram379 : Tree 11 := .close 7 0x65424265429692a19154a9649564
private theorem box36647_7_gram379_checked : box36647_7_gram379.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram378_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram379_run (by decide +kernel)

private def box36647_7_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram378_right.bind (run row36647Orientation.signs 5 0x42964276426576947462))).map Grid.toRows)
private def box36647_7_gram380_run0 : Option (Grid 11) := box36647_7_gram380_run0Rows.map Grid.ofRows
private theorem box36647_7_gram380_run0_eq : (box36647_7_gram378_right.bind (run row36647Orientation.signs 5 0x42964276426576947462)) = box36647_7_gram380_run0 := by decide +kernel

private theorem box36647_7_gram380_run : box36647_7_gram378_right.bind (run row36647Orientation.signs 5 0x42964276426576947462) = box36647_7_gram380_run0 :=
  box36647_7_gram380_run0_eq

def box36647_7_gram380 : Tree 11 := .close 5 0x42964276426576947462
private theorem box36647_7_gram380_checked : box36647_7_gram380.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram378_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram380_run (by decide +kernel)

def box36647_7_gram378 : Tree 11 := .split 1 0x4251 4 6 (-121628468289458) box36647_7_gram379 box36647_7_gram380
private theorem box36647_7_gram378_checked : box36647_7_gram378.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram377_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram378_run box36647_7_gram378_left_eq box36647_7_gram378_right_eq box36647_7_gram379_checked box36647_7_gram380_checked

private def box36647_7_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram377_right.bind (run row36647Orientation.signs 8 0x425121a9429692a4a462a4526452a96142966194a964925491549562a452645292a142969154956292a1a9649154a4524251))).map Grid.toRows)
private def box36647_7_gram381_run0 : Option (Grid 11) := box36647_7_gram381_run0Rows.map Grid.ofRows
private theorem box36647_7_gram381_run0_eq : (box36647_7_gram377_right.bind (run row36647Orientation.signs 8 0x425121a9429692a4a462a4526452a96142966194a964925491549562a452645292a142969154956292a1a9649154a4524251)) = box36647_7_gram381_run0 := by decide +kernel

private def box36647_7_gram381_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram381_run0.bind (run row36647Orientation.signs 8 0x425121a9429692a4a462a4526452a96142966194a964925491549562a452645292a1))).map Grid.toRows)
private def box36647_7_gram381_run8 : Option (Grid 11) := box36647_7_gram381_run8Rows.map Grid.ofRows
private theorem box36647_7_gram381_run8_eq : (box36647_7_gram381_run0.bind (run row36647Orientation.signs 8 0x425121a9429692a4a462a4526452a96142966194a964925491549562a452645292a1)) = box36647_7_gram381_run8 := by decide +kernel

private def box36647_7_gram381_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram381_run8.bind (run row36647Orientation.signs 8 0x425121a9429692a4a462a4526452a9614296))).map Grid.toRows)
private def box36647_7_gram381_run16 : Option (Grid 11) := box36647_7_gram381_run16Rows.map Grid.ofRows
private theorem box36647_7_gram381_run16_eq : (box36647_7_gram381_run8.bind (run row36647Orientation.signs 8 0x425121a9429692a4a462a4526452a9614296)) = box36647_7_gram381_run16 := by decide +kernel

private def box36647_7_gram381_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram381_run16.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_7_gram381_run24 : Option (Grid 11) := box36647_7_gram381_run24Rows.map Grid.ofRows
private theorem box36647_7_gram381_run24_eq : (box36647_7_gram381_run16.bind (run row36647Orientation.signs 1 0x4251)) = box36647_7_gram381_run24 := by decide +kernel

private theorem box36647_7_gram381_run : box36647_7_gram377_right.bind (run row36647Orientation.signs 25 0x425121a9429692a4a462a4526452a96142966194a964925491549562a452645292a142969154956292a1a9649154a4524251) = box36647_7_gram381_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x425121a9429692a4a462a4526452a96142966194a964925491549562a452645292a142969154956292a1a9649154a4524251 box36647_7_gram381_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x425121a9429692a4a462a4526452a96142966194a964925491549562a452645292a1 box36647_7_gram381_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x425121a9429692a4a462a4526452a9614296 box36647_7_gram381_run16_eq (box36647_7_gram381_run24_eq)))

def box36647_7_gram381 : Tree 11 := .close 25 0x425121a9429692a4a462a4526452a96142966194a964925491549562a452645292a142969154956292a1a9649154a4524251
private theorem box36647_7_gram381_checked : box36647_7_gram381.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram377_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram381_run (by decide +kernel)

def box36647_7_gram377 : Tree 11 := .split 4 0x615242a621a5a265 4 5 (70943010843551) box36647_7_gram378 box36647_7_gram381
private theorem box36647_7_gram377_checked : box36647_7_gram377.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram376_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram377_run box36647_7_gram377_left_eq box36647_7_gram377_right_eq box36647_7_gram378_checked box36647_7_gram381_checked

private def box36647_7_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram376_right.bind (run row36647Orientation.signs 8 0x42969254956242969276925495629254956276424296925442764297746242977462927676a5a752425195a621a5a265))).map Grid.toRows)
private def box36647_7_gram382_run0 : Option (Grid 11) := box36647_7_gram382_run0Rows.map Grid.ofRows
private theorem box36647_7_gram382_run0_eq : (box36647_7_gram376_right.bind (run row36647Orientation.signs 8 0x42969254956242969276925495629254956276424296925442764297746242977462927676a5a752425195a621a5a265)) = box36647_7_gram382_run0 := by decide +kernel

private def box36647_7_gram382_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram382_run0.bind (run row36647Orientation.signs 8 0x4296925495624296927692549562925495627642429692544276429774624297))).map Grid.toRows)
private def box36647_7_gram382_run8 : Option (Grid 11) := box36647_7_gram382_run8Rows.map Grid.ofRows
private theorem box36647_7_gram382_run8_eq : (box36647_7_gram382_run0.bind (run row36647Orientation.signs 8 0x4296925495624296927692549562925495627642429692544276429774624297)) = box36647_7_gram382_run8 := by decide +kernel

private def box36647_7_gram382_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram382_run8.bind (run row36647Orientation.signs 8 0x42969254956242969276925495629254))).map Grid.toRows)
private def box36647_7_gram382_run16 : Option (Grid 11) := box36647_7_gram382_run16Rows.map Grid.ofRows
private theorem box36647_7_gram382_run16_eq : (box36647_7_gram382_run8.bind (run row36647Orientation.signs 8 0x42969254956242969276925495629254)) = box36647_7_gram382_run16 := by decide +kernel

private theorem box36647_7_gram382_run : box36647_7_gram376_right.bind (run row36647Orientation.signs 24 0x42969254956242969276925495629254956276424296925442764297746242977462927676a5a752425195a621a5a265) = box36647_7_gram382_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x42969254956242969276925495629254956276424296925442764297746242977462927676a5a752425195a621a5a265 box36647_7_gram382_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x4296925495624296927692549562925495627642429692544276429774624297 box36647_7_gram382_run8_eq (box36647_7_gram382_run16_eq))

private def box36647_7_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram382_run16 0 0 4 5 (70943010843551) false).map Grid.toRows)
private def box36647_7_gram382_left : Option (Grid 11) := box36647_7_gram382_leftRows.map Grid.ofRows
private theorem box36647_7_gram382_left_eq : splitChild? row36647Orientation.signs box36647_7_gram382_run16 0 0 4 5 (70943010843551) false = box36647_7_gram382_left := by decide +kernel

private def box36647_7_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram382_run16 0 0 4 5 (70943010843551) true).map Grid.toRows)
private def box36647_7_gram382_right : Option (Grid 11) := box36647_7_gram382_rightRows.map Grid.ofRows
private theorem box36647_7_gram382_right_eq : splitChild? row36647Orientation.signs box36647_7_gram382_run16 0 0 4 5 (70943010843551) true = box36647_7_gram382_right := by decide +kernel

private def box36647_7_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram382_left.bind (run row36647Orientation.signs 4 0x6294926464524251))).map Grid.toRows)
private def box36647_7_gram383_run0 : Option (Grid 11) := box36647_7_gram383_run0Rows.map Grid.ofRows
private theorem box36647_7_gram383_run0_eq : (box36647_7_gram382_left.bind (run row36647Orientation.signs 4 0x6294926464524251)) = box36647_7_gram383_run0 := by decide +kernel

private theorem box36647_7_gram383_run : box36647_7_gram382_left.bind (run row36647Orientation.signs 4 0x6294926464524251) = box36647_7_gram383_run0 :=
  box36647_7_gram383_run0_eq

def box36647_7_gram383 : Tree 11 := .close 4 0x6294926464524251
private theorem box36647_7_gram383_checked : box36647_7_gram383.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram382_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram383_run (by decide +kernel)

private def box36647_7_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram382_right.bind (run row36647Orientation.signs 5 0x62949264925464724251))).map Grid.toRows)
private def box36647_7_gram384_run0 : Option (Grid 11) := box36647_7_gram384_run0Rows.map Grid.ofRows
private theorem box36647_7_gram384_run0_eq : (box36647_7_gram382_right.bind (run row36647Orientation.signs 5 0x62949264925464724251)) = box36647_7_gram384_run0 := by decide +kernel

private theorem box36647_7_gram384_run : box36647_7_gram382_right.bind (run row36647Orientation.signs 5 0x62949264925464724251) = box36647_7_gram384_run0 :=
  box36647_7_gram384_run0_eq

def box36647_7_gram384 : Tree 11 := .close 5 0x62949264925464724251
private theorem box36647_7_gram384_checked : box36647_7_gram384.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram382_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram384_run (by decide +kernel)

def box36647_7_gram382 : Tree 11 := .split 24 0x42969254956242969276925495629254956276424296925442764297746242977462927676a5a752425195a621a5a265 4 5 (70943010843551) box36647_7_gram383 box36647_7_gram384
private theorem box36647_7_gram382_checked : box36647_7_gram382.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram376_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram382_run box36647_7_gram382_left_eq box36647_7_gram382_right_eq box36647_7_gram383_checked box36647_7_gram384_checked

def box36647_7_gram376 : Tree 11 := .split 0 0x0 5 6 (172313925735362) box36647_7_gram377 box36647_7_gram382
private theorem box36647_7_gram376_checked : box36647_7_gram376.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram358_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram376_run box36647_7_gram376_left_eq box36647_7_gram376_right_eq box36647_7_gram377_checked box36647_7_gram382_checked

def box36647_7_gram358 : Tree 11 := .split 0 0x0 4 6 (-146971197012410) box36647_7_gram359 box36647_7_gram376
theorem box36647_7_gram358_checked : box36647_7_gram358.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram250_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram358_run box36647_7_gram358_left_eq box36647_7_gram358_right_eq box36647_7_gram359_checked box36647_7_gram376_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
