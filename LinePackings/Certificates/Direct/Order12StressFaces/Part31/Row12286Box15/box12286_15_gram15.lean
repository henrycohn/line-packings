module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Box15.Bounds

/-! # Gram checks for row 12286 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12286_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram14_left.bind (run row12286Orientation.signs 22 0x21303210658260829052213032105082506232604296869564958295926565826082b0628295926560828652))).map Grid.toRows)
private def box12286_15_gram15_run0 : Option (Grid 12) := box12286_15_gram15_run0Rows.map Grid.ofRows
private theorem box12286_15_gram15_run0_eq : (box12286_15_gram14_left.bind (run row12286Orientation.signs 22 0x21303210658260829052213032105082506232604296869564958295926565826082b0628295926560828652)) = box12286_15_gram15_run0 := by decide +kernel

private theorem box12286_15_gram15_run : box12286_15_gram14_left.bind (run row12286Orientation.signs 22 0x21303210658260829052213032105082506232604296869564958295926565826082b0628295926560828652) = box12286_15_gram15_run0 :=
  box12286_15_gram15_run0_eq

private def box12286_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_15_gram15_run0 0 0 6 11 (-91220593733214) false).map Grid.toRows)
private def box12286_15_gram15_left : Option (Grid 12) := box12286_15_gram15_leftRows.map Grid.ofRows
private theorem box12286_15_gram15_left_eq : splitChild? row12286Orientation.signs box12286_15_gram15_run0 0 0 6 11 (-91220593733214) false = box12286_15_gram15_left := by decide +kernel

private def box12286_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_15_gram15_run0 0 0 6 11 (-91220593733214) true).map Grid.toRows)
private def box12286_15_gram15_right : Option (Grid 12) := box12286_15_gram15_rightRows.map Grid.ofRows
private theorem box12286_15_gram15_right_eq : splitChild? row12286Orientation.signs box12286_15_gram15_run0 0 0 6 11 (-91220593733214) true = box12286_15_gram15_right := by decide +kernel

private def box12286_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram15_left.bind (run row12286Orientation.signs 1 0xa7b6))).map Grid.toRows)
private def box12286_15_gram16_run0 : Option (Grid 12) := box12286_15_gram16_run0Rows.map Grid.ofRows
private theorem box12286_15_gram16_run0_eq : (box12286_15_gram15_left.bind (run row12286Orientation.signs 1 0xa7b6)) = box12286_15_gram16_run0 := by decide +kernel

private theorem box12286_15_gram16_run : box12286_15_gram15_left.bind (run row12286Orientation.signs 1 0xa7b6) = box12286_15_gram16_run0 :=
  box12286_15_gram16_run0_eq

private def box12286_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_15_gram16_run0 0 0 5 6 (78308232426740) false).map Grid.toRows)
private def box12286_15_gram16_left : Option (Grid 12) := box12286_15_gram16_leftRows.map Grid.ofRows
private theorem box12286_15_gram16_left_eq : splitChild? row12286Orientation.signs box12286_15_gram16_run0 0 0 5 6 (78308232426740) false = box12286_15_gram16_left := by decide +kernel

private def box12286_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_15_gram16_run0 0 0 5 6 (78308232426740) true).map Grid.toRows)
private def box12286_15_gram16_right : Option (Grid 12) := box12286_15_gram16_rightRows.map Grid.ofRows
private theorem box12286_15_gram16_right_eq : splitChild? row12286Orientation.signs box12286_15_gram16_run0 0 0 5 6 (78308232426740) true = box12286_15_gram16_right := by decide +kernel

private def box12286_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram16_left.bind (run row12286Orientation.signs 32 0x2196619491747453916275b151606130213063204310321074a6b1a640965386b176a1769165635461546582a14251426451425140315360326061302130632043103210409661946354b152915251424251403132602130512043103210635490526052514240315360326021304310321063546082508240315360326021304310321042964096649582959265635490526052403153603260431040966582608250829052403143104096649582959265658260825082905240215086829542959265506286526052))).map Grid.toRows)
private def box12286_15_gram17_run0 : Option (Grid 12) := box12286_15_gram17_run0Rows.map Grid.ofRows
private theorem box12286_15_gram17_run0_eq : (box12286_15_gram16_left.bind (run row12286Orientation.signs 32 0x2196619491747453916275b151606130213063204310321074a6b1a640965386b176a1769165635461546582a14251426451425140315360326061302130632043103210409661946354b152915251424251403132602130512043103210635490526052514240315360326021304310321063546082508240315360326021304310321042964096649582959265635490526052403153603260431040966582608250829052403143104096649582959265658260825082905240215086829542959265506286526052)) = box12286_15_gram17_run0 := by decide +kernel

private def box12286_15_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram17_run0.bind (run row12286Orientation.signs 32 0x2196619491747453916275b151606130213063204310321074a6b1a640965386b176a1769165635461546582a14251426451425140315360326061302130632043103210409661946354b1529152514242514031326021305120431032106354905260525142403153603260213043103210635460825082403153603260213043103210429640966495))).map Grid.toRows)
private def box12286_15_gram17_run32 : Option (Grid 12) := box12286_15_gram17_run32Rows.map Grid.ofRows
private theorem box12286_15_gram17_run32_eq : (box12286_15_gram17_run0.bind (run row12286Orientation.signs 32 0x2196619491747453916275b151606130213063204310321074a6b1a640965386b176a1769165635461546582a14251426451425140315360326061302130632043103210409661946354b1529152514242514031326021305120431032106354905260525142403153603260213043103210635460825082403153603260213043103210429640966495)) = box12286_15_gram17_run32 := by decide +kernel

private def box12286_15_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram17_run32.bind (run row12286Orientation.signs 32 0x2196619491747453916275b151606130213063204310321074a6b1a640965386b176a1769165635461546582a14251426451425140315360326061302130632043103210409661946354))).map Grid.toRows)
private def box12286_15_gram17_run64 : Option (Grid 12) := box12286_15_gram17_run64Rows.map Grid.ofRows
private theorem box12286_15_gram17_run64_eq : (box12286_15_gram17_run32.bind (run row12286Orientation.signs 32 0x2196619491747453916275b151606130213063204310321074a6b1a640965386b176a1769165635461546582a14251426451425140315360326061302130632043103210409661946354)) = box12286_15_gram17_run64 := by decide +kernel

private def box12286_15_gram17_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram17_run64.bind (run row12286Orientation.signs 5 0x21966194917474539162))).map Grid.toRows)
private def box12286_15_gram17_run96 : Option (Grid 12) := box12286_15_gram17_run96Rows.map Grid.ofRows
private theorem box12286_15_gram17_run96_eq : (box12286_15_gram17_run64.bind (run row12286Orientation.signs 5 0x21966194917474539162)) = box12286_15_gram17_run96 := by decide +kernel

private theorem box12286_15_gram17_run : box12286_15_gram16_left.bind (run row12286Orientation.signs 101 0x2196619491747453916275b151606130213063204310321074a6b1a640965386b176a1769165635461546582a14251426451425140315360326061302130632043103210409661946354b152915251424251403132602130512043103210635490526052514240315360326021304310321063546082508240315360326021304310321042964096649582959265635490526052403153603260431040966582608250829052403143104096649582959265658260825082905240215086829542959265506286526052) = box12286_15_gram17_run96 :=
  run_from_eq row12286Orientation.signs 32 69 0x2196619491747453916275b151606130213063204310321074a6b1a640965386b176a1769165635461546582a14251426451425140315360326061302130632043103210409661946354b152915251424251403132602130512043103210635490526052514240315360326021304310321063546082508240315360326021304310321042964096649582959265635490526052403153603260431040966582608250829052403143104096649582959265658260825082905240215086829542959265506286526052 box12286_15_gram17_run0_eq (run_from_eq row12286Orientation.signs 32 37 0x2196619491747453916275b151606130213063204310321074a6b1a640965386b176a1769165635461546582a14251426451425140315360326061302130632043103210409661946354b1529152514242514031326021305120431032106354905260525142403153603260213043103210635460825082403153603260213043103210429640966495 box12286_15_gram17_run32_eq (run_from_eq row12286Orientation.signs 32 5 0x2196619491747453916275b151606130213063204310321074a6b1a640965386b176a1769165635461546582a14251426451425140315360326061302130632043103210409661946354 box12286_15_gram17_run64_eq (box12286_15_gram17_run96_eq)))

def box12286_15_gram17 : Tree 12 := .close 101 0x2196619491747453916275b151606130213063204310321074a6b1a640965386b176a1769165635461546582a14251426451425140315360326061302130632043103210409661946354b152915251424251403132602130512043103210635490526052514240315360326021304310321063546082508240315360326021304310321042964096649582959265635490526052403153603260431040966582608250829052403143104096649582959265658260825082905240215086829542959265506286526052
private theorem box12286_15_gram17_checked : box12286_15_gram17.checkToFrom row12286Orientation.signs (fun _ => false) box12286_15_gram16_left = true :=
  Tree.checkToFrom_close_eq box12286_15_gram17_run (by decide +kernel)

private def box12286_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram16_right.bind (run row12286Orientation.signs 12 0x632032105142213032103260512060825082905282959265))).map Grid.toRows)
private def box12286_15_gram18_run0 : Option (Grid 12) := box12286_15_gram18_run0Rows.map Grid.ofRows
private theorem box12286_15_gram18_run0_eq : (box12286_15_gram16_right.bind (run row12286Orientation.signs 12 0x632032105142213032103260512060825082905282959265)) = box12286_15_gram18_run0 := by decide +kernel

private theorem box12286_15_gram18_run : box12286_15_gram16_right.bind (run row12286Orientation.signs 12 0x632032105142213032103260512060825082905282959265) = box12286_15_gram18_run0 :=
  box12286_15_gram18_run0_eq

private def box12286_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_15_gram18_run0 0 0 6 11 (-101444630696483) false).map Grid.toRows)
private def box12286_15_gram18_left : Option (Grid 12) := box12286_15_gram18_leftRows.map Grid.ofRows
private theorem box12286_15_gram18_left_eq : splitChild? row12286Orientation.signs box12286_15_gram18_run0 0 0 6 11 (-101444630696483) false = box12286_15_gram18_left := by decide +kernel

private def box12286_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_15_gram18_run0 0 0 6 11 (-101444630696483) true).map Grid.toRows)
private def box12286_15_gram18_right : Option (Grid 12) := box12286_15_gram18_rightRows.map Grid.ofRows
private theorem box12286_15_gram18_right_eq : splitChild? row12286Orientation.signs box12286_15_gram18_run0 0 0 6 11 (-101444630696483) true = box12286_15_gram18_right := by decide +kernel

private def box12286_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram18_left.bind (run row12286Orientation.signs 3 0xa7b697b672b6))).map Grid.toRows)
private def box12286_15_gram19_run0 : Option (Grid 12) := box12286_15_gram19_run0Rows.map Grid.ofRows
private theorem box12286_15_gram19_run0_eq : (box12286_15_gram18_left.bind (run row12286Orientation.signs 3 0xa7b697b672b6)) = box12286_15_gram19_run0 := by decide +kernel

private theorem box12286_15_gram19_run : box12286_15_gram18_left.bind (run row12286Orientation.signs 3 0xa7b697b672b6) = box12286_15_gram19_run0 :=
  box12286_15_gram19_run0_eq

private def box12286_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_15_gram19_run0 0 0 5 6 (86001847942120) false).map Grid.toRows)
private def box12286_15_gram19_left : Option (Grid 12) := box12286_15_gram19_leftRows.map Grid.ofRows
private theorem box12286_15_gram19_left_eq : splitChild? row12286Orientation.signs box12286_15_gram19_run0 0 0 5 6 (86001847942120) false = box12286_15_gram19_left := by decide +kernel

private def box12286_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_15_gram19_run0 0 0 5 6 (86001847942120) true).map Grid.toRows)
private def box12286_15_gram19_right : Option (Grid 12) := box12286_15_gram19_rightRows.map Grid.ofRows
private theorem box12286_15_gram19_right_eq : splitChild? row12286Orientation.signs box12286_15_gram19_run0 0 0 5 6 (86001847942120) true = box12286_15_gram19_right := by decide +kernel

private def box12286_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram19_left.bind (run row12286Orientation.signs 23 0x745342717261613021304310321040969052402153603260213084656082508275b674a686956495829542959265))).map Grid.toRows)
private def box12286_15_gram20_run0 : Option (Grid 12) := box12286_15_gram20_run0Rows.map Grid.ofRows
private theorem box12286_15_gram20_run0_eq : (box12286_15_gram19_left.bind (run row12286Orientation.signs 23 0x745342717261613021304310321040969052402153603260213084656082508275b674a686956495829542959265)) = box12286_15_gram20_run0 := by decide +kernel

private theorem box12286_15_gram20_run : box12286_15_gram19_left.bind (run row12286Orientation.signs 23 0x745342717261613021304310321040969052402153603260213084656082508275b674a686956495829542959265) = box12286_15_gram20_run0 :=
  box12286_15_gram20_run0_eq

private def box12286_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_15_gram20_run0 0 0 6 11 (-106556649178117) false).map Grid.toRows)
private def box12286_15_gram20_left : Option (Grid 12) := box12286_15_gram20_leftRows.map Grid.ofRows
private theorem box12286_15_gram20_left_eq : splitChild? row12286Orientation.signs box12286_15_gram20_run0 0 0 6 11 (-106556649178117) false = box12286_15_gram20_left := by decide +kernel

private def box12286_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_15_gram20_run0 0 0 6 11 (-106556649178117) true).map Grid.toRows)
private def box12286_15_gram20_right : Option (Grid 12) := box12286_15_gram20_rightRows.map Grid.ofRows
private theorem box12286_15_gram20_right_eq : splitChild? row12286Orientation.signs box12286_15_gram20_run0 0 0 6 11 (-106556649178117) true = box12286_15_gram20_right := by decide +kernel

private def box12286_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram20_left.bind (run row12286Orientation.signs 32 0x6054547340737543504240316480431074a64375709474536452405242714031431074a6409643754265745370624021431064baa7b697b675b672b642714021))).map Grid.toRows)
private def box12286_15_gram21_run0 : Option (Grid 12) := box12286_15_gram21_run0Rows.map Grid.ofRows
private theorem box12286_15_gram21_run0_eq : (box12286_15_gram20_left.bind (run row12286Orientation.signs 32 0x6054547340737543504240316480431074a64375709474536452405242714031431074a6409643754265745370624021431064baa7b697b675b672b642714021)) = box12286_15_gram21_run0 := by decide +kernel

private theorem box12286_15_gram21_run : box12286_15_gram20_left.bind (run row12286Orientation.signs 32 0x6054547340737543504240316480431074a64375709474536452405242714031431074a6409643754265745370624021431064baa7b697b675b672b642714021) = box12286_15_gram21_run0 :=
  box12286_15_gram21_run0_eq

def box12286_15_gram21 : Tree 12 := .close 32 0x6054547340737543504240316480431074a64375709474536452405242714031431074a6409643754265745370624021431064baa7b697b675b672b642714021
private theorem box12286_15_gram21_checked : box12286_15_gram21.checkToFrom row12286Orientation.signs (fun _ => false) box12286_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box12286_15_gram21_run (by decide +kernel)

private def box12286_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram20_right.bind (run row12286Orientation.signs 30 0x7043405242714031431074a6429640964375709490747453754340316480726043107094403143104375403174a64375a7b697b675b672b670b6b086))).map Grid.toRows)
private def box12286_15_gram22_run0 : Option (Grid 12) := box12286_15_gram22_run0Rows.map Grid.ofRows
private theorem box12286_15_gram22_run0_eq : (box12286_15_gram20_right.bind (run row12286Orientation.signs 30 0x7043405242714031431074a6429640964375709490747453754340316480726043107094403143104375403174a64375a7b697b675b672b670b6b086)) = box12286_15_gram22_run0 := by decide +kernel

private theorem box12286_15_gram22_run : box12286_15_gram20_right.bind (run row12286Orientation.signs 30 0x7043405242714031431074a6429640964375709490747453754340316480726043107094403143104375403174a64375a7b697b675b672b670b6b086) = box12286_15_gram22_run0 :=
  box12286_15_gram22_run0_eq

def box12286_15_gram22 : Tree 12 := .close 30 0x7043405242714031431074a6429640964375709490747453754340316480726043107094403143104375403174a64375a7b697b675b672b670b6b086
private theorem box12286_15_gram22_checked : box12286_15_gram22.checkToFrom row12286Orientation.signs (fun _ => false) box12286_15_gram20_right = true :=
  Tree.checkToFrom_close_eq box12286_15_gram22_run (by decide +kernel)

def box12286_15_gram20 : Tree 12 := .split 23 0x745342717261613021304310321040969052402153603260213084656082508275b674a686956495829542959265 6 11 (-106556649178117) box12286_15_gram21 box12286_15_gram22
private theorem box12286_15_gram20_checked : box12286_15_gram20.checkToFrom row12286Orientation.signs (fun _ => false) box12286_15_gram19_left = true :=
  Tree.checkToFrom_split_eq box12286_15_gram20_run box12286_15_gram20_left_eq box12286_15_gram20_right_eq box12286_15_gram21_checked box12286_15_gram22_checked

private def box12286_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram19_right.bind (run row12286Orientation.signs 32 0x7430431074a640967094609490747453645240524271425140312130431032104375745351424031213043105386437570629052403153603260632043104065517460825082405175b674a686956495829592654265))).map Grid.toRows)
private def box12286_15_gram23_run0 : Option (Grid 12) := box12286_15_gram23_run0Rows.map Grid.ofRows
private theorem box12286_15_gram23_run0_eq : (box12286_15_gram19_right.bind (run row12286Orientation.signs 32 0x7430431074a640967094609490747453645240524271425140312130431032104375745351424031213043105386437570629052403153603260632043104065517460825082405175b674a686956495829592654265)) = box12286_15_gram23_run0 := by decide +kernel

private def box12286_15_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram23_run0.bind (run row12286Orientation.signs 11 0x7430431074a640967094609490747453645240524271))).map Grid.toRows)
private def box12286_15_gram23_run32 : Option (Grid 12) := box12286_15_gram23_run32Rows.map Grid.ofRows
private theorem box12286_15_gram23_run32_eq : (box12286_15_gram23_run0.bind (run row12286Orientation.signs 11 0x7430431074a640967094609490747453645240524271)) = box12286_15_gram23_run32 := by decide +kernel

private theorem box12286_15_gram23_run : box12286_15_gram19_right.bind (run row12286Orientation.signs 43 0x7430431074a640967094609490747453645240524271425140312130431032104375745351424031213043105386437570629052403153603260632043104065517460825082405175b674a686956495829592654265) = box12286_15_gram23_run32 :=
  run_from_eq row12286Orientation.signs 32 11 0x7430431074a640967094609490747453645240524271425140312130431032104375745351424031213043105386437570629052403153603260632043104065517460825082405175b674a686956495829592654265 box12286_15_gram23_run0_eq (box12286_15_gram23_run32_eq)

def box12286_15_gram23 : Tree 12 := .close 43 0x7430431074a640967094609490747453645240524271425140312130431032104375745351424031213043105386437570629052403153603260632043104065517460825082405175b674a686956495829592654265
private theorem box12286_15_gram23_checked : box12286_15_gram23.checkToFrom row12286Orientation.signs (fun _ => false) box12286_15_gram19_right = true :=
  Tree.checkToFrom_close_eq box12286_15_gram23_run (by decide +kernel)

def box12286_15_gram19 : Tree 12 := .split 3 0xa7b697b672b6 5 6 (86001847942120) box12286_15_gram20 box12286_15_gram23
private theorem box12286_15_gram19_checked : box12286_15_gram19.checkToFrom row12286Orientation.signs (fun _ => false) box12286_15_gram18_left = true :=
  Tree.checkToFrom_split_eq box12286_15_gram19_run box12286_15_gram19_left_eq box12286_15_gram19_right_eq box12286_15_gram20_checked box12286_15_gram23_checked

private def box12286_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram18_right.bind (run row12286Orientation.signs 4 0xa9b7a7b697b672b6))).map Grid.toRows)
private def box12286_15_gram24_run0 : Option (Grid 12) := box12286_15_gram24_run0Rows.map Grid.ofRows
private theorem box12286_15_gram24_run0_eq : (box12286_15_gram18_right.bind (run row12286Orientation.signs 4 0xa9b7a7b697b672b6)) = box12286_15_gram24_run0 := by decide +kernel

private theorem box12286_15_gram24_run : box12286_15_gram18_right.bind (run row12286Orientation.signs 4 0xa9b7a7b697b672b6) = box12286_15_gram24_run0 :=
  box12286_15_gram24_run0_eq

private def box12286_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_15_gram24_run0 0 0 5 6 (86001847942120) false).map Grid.toRows)
private def box12286_15_gram24_left : Option (Grid 12) := box12286_15_gram24_leftRows.map Grid.ofRows
private theorem box12286_15_gram24_left_eq : splitChild? row12286Orientation.signs box12286_15_gram24_run0 0 0 5 6 (86001847942120) false = box12286_15_gram24_left := by decide +kernel

private def box12286_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_15_gram24_run0 0 0 5 6 (86001847942120) true).map Grid.toRows)
private def box12286_15_gram24_right : Option (Grid 12) := box12286_15_gram24_rightRows.map Grid.ofRows
private theorem box12286_15_gram24_right_eq : splitChild? row12286Orientation.signs box12286_15_gram24_run0 0 0 5 6 (86001847942120) true = box12286_15_gram24_right := by decide +kernel

private def box12286_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram24_left.bind (run row12286Orientation.signs 27 0xa17661a5a16561a4a1945164a1725142917061305120a5b964a942a9a9b697b672b670b6b296b086b89586956495b965926550626052))).map Grid.toRows)
private def box12286_15_gram25_run0 : Option (Grid 12) := box12286_15_gram25_run0Rows.map Grid.ofRows
private theorem box12286_15_gram25_run0_eq : (box12286_15_gram24_left.bind (run row12286Orientation.signs 27 0xa17661a5a16561a4a1945164a1725142917061305120a5b964a942a9a9b697b672b670b6b296b086b89586956495b965926550626052)) = box12286_15_gram25_run0 := by decide +kernel

private theorem box12286_15_gram25_run : box12286_15_gram24_left.bind (run row12286Orientation.signs 27 0xa17661a5a16561a4a1945164a1725142917061305120a5b964a942a9a9b697b672b670b6b296b086b89586956495b965926550626052) = box12286_15_gram25_run0 :=
  box12286_15_gram25_run0_eq

def box12286_15_gram25 : Tree 12 := .close 27 0xa17661a5a16561a4a1945164a1725142917061305120a5b964a942a9a9b697b672b670b6b296b086b89586956495b965926550626052
private theorem box12286_15_gram25_checked : box12286_15_gram25.checkToFrom row12286Orientation.signs (fun _ => false) box12286_15_gram24_left = true :=
  Tree.checkToFrom_close_eq box12286_15_gram25_run (by decide +kernel)

private def box12286_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram24_right.bind (run row12286Orientation.signs 32 0x974191b674a6b1a671a6b176a17661547453a1425142427164516130213063204310321074a64296538661945174745364529152405251424271726142514031213063204310321074a642964096538674536451514242514031613021306320431032105142403121304310538690524031536032606320b12051204310b08640656082508275b68695649582954295b26592654265))).map Grid.toRows)
private def box12286_15_gram26_run0 : Option (Grid 12) := box12286_15_gram26_run0Rows.map Grid.ofRows
private theorem box12286_15_gram26_run0_eq : (box12286_15_gram24_right.bind (run row12286Orientation.signs 32 0x974191b674a6b1a671a6b176a17661547453a1425142427164516130213063204310321074a64296538661945174745364529152405251424271726142514031213063204310321074a642964096538674536451514242514031613021306320431032105142403121304310538690524031536032606320b12051204310b08640656082508275b68695649582954295b26592654265)) = box12286_15_gram26_run0 := by decide +kernel

private def box12286_15_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram26_run0.bind (run row12286Orientation.signs 32 0x974191b674a6b1a671a6b176a17661547453a1425142427164516130213063204310321074a64296538661945174745364529152405251424271726142514031213063204310321074a6429640965386745364515142))).map Grid.toRows)
private def box12286_15_gram26_run32 : Option (Grid 12) := box12286_15_gram26_run32Rows.map Grid.ofRows
private theorem box12286_15_gram26_run32_eq : (box12286_15_gram26_run0.bind (run row12286Orientation.signs 32 0x974191b674a6b1a671a6b176a17661547453a1425142427164516130213063204310321074a64296538661945174745364529152405251424271726142514031213063204310321074a6429640965386745364515142)) = box12286_15_gram26_run32 := by decide +kernel

private def box12286_15_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram26_run32.bind (run row12286Orientation.signs 11 0x974191b674a6b1a671a6b176a17661547453a1425142))).map Grid.toRows)
private def box12286_15_gram26_run64 : Option (Grid 12) := box12286_15_gram26_run64Rows.map Grid.ofRows
private theorem box12286_15_gram26_run64_eq : (box12286_15_gram26_run32.bind (run row12286Orientation.signs 11 0x974191b674a6b1a671a6b176a17661547453a1425142)) = box12286_15_gram26_run64 := by decide +kernel

private theorem box12286_15_gram26_run : box12286_15_gram24_right.bind (run row12286Orientation.signs 75 0x974191b674a6b1a671a6b176a17661547453a1425142427164516130213063204310321074a64296538661945174745364529152405251424271726142514031213063204310321074a642964096538674536451514242514031613021306320431032105142403121304310538690524031536032606320b12051204310b08640656082508275b68695649582954295b26592654265) = box12286_15_gram26_run64 :=
  run_from_eq row12286Orientation.signs 32 43 0x974191b674a6b1a671a6b176a17661547453a1425142427164516130213063204310321074a64296538661945174745364529152405251424271726142514031213063204310321074a642964096538674536451514242514031613021306320431032105142403121304310538690524031536032606320b12051204310b08640656082508275b68695649582954295b26592654265 box12286_15_gram26_run0_eq (run_from_eq row12286Orientation.signs 32 11 0x974191b674a6b1a671a6b176a17661547453a1425142427164516130213063204310321074a64296538661945174745364529152405251424271726142514031213063204310321074a6429640965386745364515142 box12286_15_gram26_run32_eq (box12286_15_gram26_run64_eq))

def box12286_15_gram26 : Tree 12 := .close 75 0x974191b674a6b1a671a6b176a17661547453a1425142427164516130213063204310321074a64296538661945174745364529152405251424271726142514031213063204310321074a642964096538674536451514242514031613021306320431032105142403121304310538690524031536032606320b12051204310b08640656082508275b68695649582954295b26592654265
private theorem box12286_15_gram26_checked : box12286_15_gram26.checkToFrom row12286Orientation.signs (fun _ => false) box12286_15_gram24_right = true :=
  Tree.checkToFrom_close_eq box12286_15_gram26_run (by decide +kernel)

def box12286_15_gram24 : Tree 12 := .split 4 0xa9b7a7b697b672b6 5 6 (86001847942120) box12286_15_gram25 box12286_15_gram26
private theorem box12286_15_gram24_checked : box12286_15_gram24.checkToFrom row12286Orientation.signs (fun _ => false) box12286_15_gram18_right = true :=
  Tree.checkToFrom_split_eq box12286_15_gram24_run box12286_15_gram24_left_eq box12286_15_gram24_right_eq box12286_15_gram25_checked box12286_15_gram26_checked

def box12286_15_gram18 : Tree 12 := .split 12 0x632032105142213032103260512060825082905282959265 6 11 (-101444630696483) box12286_15_gram19 box12286_15_gram24
private theorem box12286_15_gram18_checked : box12286_15_gram18.checkToFrom row12286Orientation.signs (fun _ => false) box12286_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box12286_15_gram18_run box12286_15_gram18_left_eq box12286_15_gram18_right_eq box12286_15_gram19_checked box12286_15_gram24_checked

def box12286_15_gram16 : Tree 12 := .split 1 0xa7b6 5 6 (78308232426740) box12286_15_gram17 box12286_15_gram18
private theorem box12286_15_gram16_checked : box12286_15_gram16.checkToFrom row12286Orientation.signs (fun _ => false) box12286_15_gram15_left = true :=
  Tree.checkToFrom_split_eq box12286_15_gram16_run box12286_15_gram16_left_eq box12286_15_gram16_right_eq box12286_15_gram17_checked box12286_15_gram18_checked

private def box12286_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram15_right.bind (run row12286Orientation.signs 3 0xa7b640213210))).map Grid.toRows)
private def box12286_15_gram27_run0 : Option (Grid 12) := box12286_15_gram27_run0Rows.map Grid.ofRows
private theorem box12286_15_gram27_run0_eq : (box12286_15_gram15_right.bind (run row12286Orientation.signs 3 0xa7b640213210)) = box12286_15_gram27_run0 := by decide +kernel

private theorem box12286_15_gram27_run : box12286_15_gram15_right.bind (run row12286Orientation.signs 3 0xa7b640213210) = box12286_15_gram27_run0 :=
  box12286_15_gram27_run0_eq

private def box12286_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_15_gram27_run0 0 0 5 6 (78308232426740) false).map Grid.toRows)
private def box12286_15_gram27_left : Option (Grid 12) := box12286_15_gram27_leftRows.map Grid.ofRows
private theorem box12286_15_gram27_left_eq : splitChild? row12286Orientation.signs box12286_15_gram27_run0 0 0 5 6 (78308232426740) false = box12286_15_gram27_left := by decide +kernel

private def box12286_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_15_gram27_run0 0 0 5 6 (78308232426740) true).map Grid.toRows)
private def box12286_15_gram27_right : Option (Grid 12) := box12286_15_gram27_rightRows.map Grid.ofRows
private theorem box12286_15_gram27_right_eq : splitChild? row12286Orientation.signs box12286_15_gram27_run0 0 0 5 6 (78308232426740) true = box12286_15_gram27_right := by decide +kernel

private def box12286_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram27_left.bind (run row12286Orientation.signs 32 0x6094907464826082846290524052427140712170741074ba64ba70b9b498409797b672b670b6b4a674a64296b086508664958295b285b965b86584659265506286526052))).map Grid.toRows)
private def box12286_15_gram28_run0 : Option (Grid 12) := box12286_15_gram28_run0Rows.map Grid.ofRows
private theorem box12286_15_gram28_run0_eq : (box12286_15_gram27_left.bind (run row12286Orientation.signs 32 0x6094907464826082846290524052427140712170741074ba64ba70b9b498409797b672b670b6b4a674a64296b086508664958295b285b965b86584659265506286526052)) = box12286_15_gram28_run0 := by decide +kernel

private def box12286_15_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram28_run0.bind (run row12286Orientation.signs 2 0x60949074))).map Grid.toRows)
private def box12286_15_gram28_run32 : Option (Grid 12) := box12286_15_gram28_run32Rows.map Grid.ofRows
private theorem box12286_15_gram28_run32_eq : (box12286_15_gram28_run0.bind (run row12286Orientation.signs 2 0x60949074)) = box12286_15_gram28_run32 := by decide +kernel

private theorem box12286_15_gram28_run : box12286_15_gram27_left.bind (run row12286Orientation.signs 34 0x6094907464826082846290524052427140712170741074ba64ba70b9b498409797b672b670b6b4a674a64296b086508664958295b285b965b86584659265506286526052) = box12286_15_gram28_run32 :=
  run_from_eq row12286Orientation.signs 32 2 0x6094907464826082846290524052427140712170741074ba64ba70b9b498409797b672b670b6b4a674a64296b086508664958295b285b965b86584659265506286526052 box12286_15_gram28_run0_eq (box12286_15_gram28_run32_eq)

def box12286_15_gram28 : Tree 12 := .close 34 0x6094907464826082846290524052427140712170741074ba64ba70b9b498409797b672b670b6b4a674a64296b086508664958295b285b965b86584659265506286526052
private theorem box12286_15_gram28_checked : box12286_15_gram28.checkToFrom row12286Orientation.signs (fun _ => false) box12286_15_gram27_left = true :=
  Tree.checkToFrom_close_eq box12286_15_gram28_run (by decide +kernel)

private def box12286_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram27_right.bind (run row12286Orientation.signs 24 0x61bab19797a691a661a4a194917061306320b120a9b670b6b086b2a5b86560829052a9b797b6a5b686958295b9659265))).map Grid.toRows)
private def box12286_15_gram29_run0 : Option (Grid 12) := box12286_15_gram29_run0Rows.map Grid.ofRows
private theorem box12286_15_gram29_run0_eq : (box12286_15_gram27_right.bind (run row12286Orientation.signs 24 0x61bab19797a691a661a4a194917061306320b120a9b670b6b086b2a5b86560829052a9b797b6a5b686958295b9659265)) = box12286_15_gram29_run0 := by decide +kernel

private theorem box12286_15_gram29_run : box12286_15_gram27_right.bind (run row12286Orientation.signs 24 0x61bab19797a691a661a4a194917061306320b120a9b670b6b086b2a5b86560829052a9b797b6a5b686958295b9659265) = box12286_15_gram29_run0 :=
  box12286_15_gram29_run0_eq

def box12286_15_gram29 : Tree 12 := .close 24 0x61bab19797a691a661a4a194917061306320b120a9b670b6b086b2a5b86560829052a9b797b6a5b686958295b9659265
private theorem box12286_15_gram29_checked : box12286_15_gram29.checkToFrom row12286Orientation.signs (fun _ => false) box12286_15_gram27_right = true :=
  Tree.checkToFrom_close_eq box12286_15_gram29_run (by decide +kernel)

def box12286_15_gram27 : Tree 12 := .split 3 0xa7b640213210 5 6 (78308232426740) box12286_15_gram28 box12286_15_gram29
private theorem box12286_15_gram27_checked : box12286_15_gram27.checkToFrom row12286Orientation.signs (fun _ => false) box12286_15_gram15_right = true :=
  Tree.checkToFrom_split_eq box12286_15_gram27_run box12286_15_gram27_left_eq box12286_15_gram27_right_eq box12286_15_gram28_checked box12286_15_gram29_checked

def box12286_15_gram15 : Tree 12 := .split 22 0x21303210658260829052213032105082506232604296869564958295926565826082b0628295926560828652 6 11 (-91220593733214) box12286_15_gram16 box12286_15_gram27
theorem box12286_15_gram15_checked : box12286_15_gram15.checkToFrom row12286Orientation.signs (fun _ => false) box12286_15_gram14_left = true :=
  Tree.checkToFrom_split_eq box12286_15_gram15_run box12286_15_gram15_left_eq box12286_15_gram15_right_eq box12286_15_gram16_checked box12286_15_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
