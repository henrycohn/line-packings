module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

/-! # Gram checks for row 36647 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_10_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram240_left.bind (run row36647Orientation.signs 7 0x42a6615221a661949154a2659564))).map Grid.toRows)
private def box36647_10_gram241_run0 : Option (Grid 11) := box36647_10_gram241_run0Rows.map Grid.ofRows
private theorem box36647_10_gram241_run0_eq : (box36647_10_gram240_left.bind (run row36647Orientation.signs 7 0x42a6615221a661949154a2659564)) = box36647_10_gram241_run0 := by decide +kernel

private theorem box36647_10_gram241_run : box36647_10_gram240_left.bind (run row36647Orientation.signs 7 0x42a6615221a661949154a2659564) = box36647_10_gram241_run0 :=
  box36647_10_gram241_run0_eq

private def box36647_10_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram241_run0 0 0 4 5 (36117040247763) false).map Grid.toRows)
private def box36647_10_gram241_left : Option (Grid 11) := box36647_10_gram241_leftRows.map Grid.ofRows
private theorem box36647_10_gram241_left_eq : splitChild? row36647Orientation.signs box36647_10_gram241_run0 0 0 4 5 (36117040247763) false = box36647_10_gram241_left := by decide +kernel

private def box36647_10_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram241_run0 0 0 4 5 (36117040247763) true).map Grid.toRows)
private def box36647_10_gram241_right : Option (Grid 11) := box36647_10_gram241_rightRows.map Grid.ofRows
private theorem box36647_10_gram241_right_eq : splitChild? row36647Orientation.signs box36647_10_gram241_run0 0 0 4 5 (36117040247763) true = box36647_10_gram241_right := by decide +kernel

private def box36647_10_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram241_left.bind (run row36647Orientation.signs 8 0x3210312021546152425143a8a4654265216561949154))).map Grid.toRows)
private def box36647_10_gram242_run0 : Option (Grid 11) := box36647_10_gram242_run0Rows.map Grid.ofRows
private theorem box36647_10_gram242_run0_eq : (box36647_10_gram241_left.bind (run row36647Orientation.signs 8 0x3210312021546152425143a8a4654265216561949154)) = box36647_10_gram242_run0 := by decide +kernel

private def box36647_10_gram242_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram242_run0.bind (run row36647Orientation.signs 3 0x321031202154))).map Grid.toRows)
private def box36647_10_gram242_run8 : Option (Grid 11) := box36647_10_gram242_run8Rows.map Grid.ofRows
private theorem box36647_10_gram242_run8_eq : (box36647_10_gram242_run0.bind (run row36647Orientation.signs 3 0x321031202154)) = box36647_10_gram242_run8 := by decide +kernel

private theorem box36647_10_gram242_run : box36647_10_gram241_left.bind (run row36647Orientation.signs 11 0x3210312021546152425143a8a4654265216561949154) = box36647_10_gram242_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x3210312021546152425143a8a4654265216561949154 box36647_10_gram242_run0_eq (box36647_10_gram242_run8_eq)

private def box36647_10_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram242_run8 0 0 4 6 (-186420925855644) false).map Grid.toRows)
private def box36647_10_gram242_left : Option (Grid 11) := box36647_10_gram242_leftRows.map Grid.ofRows
private theorem box36647_10_gram242_left_eq : splitChild? row36647Orientation.signs box36647_10_gram242_run8 0 0 4 6 (-186420925855644) false = box36647_10_gram242_left := by decide +kernel

private def box36647_10_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram242_run8 0 0 4 6 (-186420925855644) true).map Grid.toRows)
private def box36647_10_gram242_right : Option (Grid 11) := box36647_10_gram242_rightRows.map Grid.ofRows
private theorem box36647_10_gram242_right_eq : splitChild? row36647Orientation.signs box36647_10_gram242_run8 0 0 4 6 (-186420925855644) true = box36647_10_gram242_right := by decide +kernel

private def box36647_10_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram242_left.bind (run row36647Orientation.signs 8 0x85a6865485a68654502185a681948654915485a686949564))).map Grid.toRows)
private def box36647_10_gram243_run0 : Option (Grid 11) := box36647_10_gram243_run0Rows.map Grid.ofRows
private theorem box36647_10_gram243_run0_eq : (box36647_10_gram242_left.bind (run row36647Orientation.signs 8 0x85a6865485a68654502185a681948654915485a686949564)) = box36647_10_gram243_run0 := by decide +kernel

private def box36647_10_gram243_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram243_run0.bind (run row36647Orientation.signs 4 0x85a6865485a68654))).map Grid.toRows)
private def box36647_10_gram243_run8 : Option (Grid 11) := box36647_10_gram243_run8Rows.map Grid.ofRows
private theorem box36647_10_gram243_run8_eq : (box36647_10_gram243_run0.bind (run row36647Orientation.signs 4 0x85a6865485a68654)) = box36647_10_gram243_run8 := by decide +kernel

private theorem box36647_10_gram243_run : box36647_10_gram242_left.bind (run row36647Orientation.signs 12 0x85a6865485a68654502185a681948654915485a686949564) = box36647_10_gram243_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x85a6865485a68654502185a681948654915485a686949564 box36647_10_gram243_run0_eq (box36647_10_gram243_run8_eq)

private def box36647_10_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram243_run8 0 0 5 6 (111268983051703) false).map Grid.toRows)
private def box36647_10_gram243_left : Option (Grid 11) := box36647_10_gram243_leftRows.map Grid.ofRows
private theorem box36647_10_gram243_left_eq : splitChild? row36647Orientation.signs box36647_10_gram243_run8 0 0 5 6 (111268983051703) false = box36647_10_gram243_left := by decide +kernel

private def box36647_10_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram243_run8 0 0 5 6 (111268983051703) true).map Grid.toRows)
private def box36647_10_gram243_right : Option (Grid 11) := box36647_10_gram243_rightRows.map Grid.ofRows
private theorem box36647_10_gram243_right_eq : splitChild? row36647Orientation.signs box36647_10_gram243_run8 0 0 5 6 (111268983051703) true = box36647_10_gram243_right := by decide +kernel

private def box36647_10_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram243_left.bind (run row36647Orientation.signs 8 0x807387427042408180418120821082a642a6a486806581948654725491548154605250614051502185a67495a465a26581652165956485648654615461526052))).map Grid.toRows)
private def box36647_10_gram244_run0 : Option (Grid 11) := box36647_10_gram244_run0Rows.map Grid.ofRows
private theorem box36647_10_gram244_run0_eq : (box36647_10_gram243_left.bind (run row36647Orientation.signs 8 0x807387427042408180418120821082a642a6a486806581948654725491548154605250614051502185a67495a465a26581652165956485648654615461526052)) = box36647_10_gram244_run0 := by decide +kernel

private def box36647_10_gram244_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram244_run0.bind (run row36647Orientation.signs 8 0x807387427042408180418120821082a642a6a486806581948654725491548154605250614051502185a67495a465a265))).map Grid.toRows)
private def box36647_10_gram244_run8 : Option (Grid 11) := box36647_10_gram244_run8Rows.map Grid.ofRows
private theorem box36647_10_gram244_run8_eq : (box36647_10_gram244_run0.bind (run row36647Orientation.signs 8 0x807387427042408180418120821082a642a6a486806581948654725491548154605250614051502185a67495a465a265)) = box36647_10_gram244_run8 := by decide +kernel

private def box36647_10_gram244_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram244_run8.bind (run row36647Orientation.signs 8 0x807387427042408180418120821082a642a6a486806581948654725491548154))).map Grid.toRows)
private def box36647_10_gram244_run16 : Option (Grid 11) := box36647_10_gram244_run16Rows.map Grid.ofRows
private theorem box36647_10_gram244_run16_eq : (box36647_10_gram244_run8.bind (run row36647Orientation.signs 8 0x807387427042408180418120821082a642a6a486806581948654725491548154)) = box36647_10_gram244_run16 := by decide +kernel

private def box36647_10_gram244_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram244_run16.bind (run row36647Orientation.signs 8 0x807387427042408180418120821082a6))).map Grid.toRows)
private def box36647_10_gram244_run24 : Option (Grid 11) := box36647_10_gram244_run24Rows.map Grid.ofRows
private theorem box36647_10_gram244_run24_eq : (box36647_10_gram244_run16.bind (run row36647Orientation.signs 8 0x807387427042408180418120821082a6)) = box36647_10_gram244_run24 := by decide +kernel

private theorem box36647_10_gram244_run : box36647_10_gram243_left.bind (run row36647Orientation.signs 32 0x807387427042408180418120821082a642a6a486806581948654725491548154605250614051502185a67495a465a26581652165956485648654615461526052) = box36647_10_gram244_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x807387427042408180418120821082a642a6a486806581948654725491548154605250614051502185a67495a465a26581652165956485648654615461526052 box36647_10_gram244_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x807387427042408180418120821082a642a6a486806581948654725491548154605250614051502185a67495a465a265 box36647_10_gram244_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x807387427042408180418120821082a642a6a486806581948654725491548154 box36647_10_gram244_run16_eq (box36647_10_gram244_run24_eq)))

def box36647_10_gram244 : Tree 11 := .close 32 0x807387427042408180418120821082a642a6a486806581948654725491548154605250614051502185a67495a465a26581652165956485648654615461526052
private theorem box36647_10_gram244_checked : box36647_10_gram244.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram243_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram244_run (by decide +kernel)

private def box36647_10_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram243_right.bind (run row36647Orientation.signs 8 0x541040a8a4984085a065a08450848054605250424081a9615061812085a682a6a98680659184986486548154605250614051502185a681a6a465a2654265a16521658654615461526052))).map Grid.toRows)
private def box36647_10_gram245_run0 : Option (Grid 11) := box36647_10_gram245_run0Rows.map Grid.ofRows
private theorem box36647_10_gram245_run0_eq : (box36647_10_gram243_right.bind (run row36647Orientation.signs 8 0x541040a8a4984085a065a08450848054605250424081a9615061812085a682a6a98680659184986486548154605250614051502185a681a6a465a2654265a16521658654615461526052)) = box36647_10_gram245_run0 := by decide +kernel

private def box36647_10_gram245_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram245_run0.bind (run row36647Orientation.signs 8 0x541040a8a4984085a065a08450848054605250424081a9615061812085a682a6a98680659184986486548154605250614051502185a681a6a465))).map Grid.toRows)
private def box36647_10_gram245_run8 : Option (Grid 11) := box36647_10_gram245_run8Rows.map Grid.ofRows
private theorem box36647_10_gram245_run8_eq : (box36647_10_gram245_run0.bind (run row36647Orientation.signs 8 0x541040a8a4984085a065a08450848054605250424081a9615061812085a682a6a98680659184986486548154605250614051502185a681a6a465)) = box36647_10_gram245_run8 := by decide +kernel

private def box36647_10_gram245_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram245_run8.bind (run row36647Orientation.signs 8 0x541040a8a4984085a065a08450848054605250424081a9615061812085a682a6a9868065918498648654))).map Grid.toRows)
private def box36647_10_gram245_run16 : Option (Grid 11) := box36647_10_gram245_run16Rows.map Grid.ofRows
private theorem box36647_10_gram245_run16_eq : (box36647_10_gram245_run8.bind (run row36647Orientation.signs 8 0x541040a8a4984085a065a08450848054605250424081a9615061812085a682a6a9868065918498648654)) = box36647_10_gram245_run16 := by decide +kernel

private def box36647_10_gram245_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram245_run16.bind (run row36647Orientation.signs 8 0x541040a8a4984085a065a08450848054605250424081a9615061))).map Grid.toRows)
private def box36647_10_gram245_run24 : Option (Grid 11) := box36647_10_gram245_run24Rows.map Grid.ofRows
private theorem box36647_10_gram245_run24_eq : (box36647_10_gram245_run16.bind (run row36647Orientation.signs 8 0x541040a8a4984085a065a08450848054605250424081a9615061)) = box36647_10_gram245_run24 := by decide +kernel

private def box36647_10_gram245_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram245_run24.bind (run row36647Orientation.signs 5 0x541040a8a4984085a065))).map Grid.toRows)
private def box36647_10_gram245_run32 : Option (Grid 11) := box36647_10_gram245_run32Rows.map Grid.ofRows
private theorem box36647_10_gram245_run32_eq : (box36647_10_gram245_run24.bind (run row36647Orientation.signs 5 0x541040a8a4984085a065)) = box36647_10_gram245_run32 := by decide +kernel

private theorem box36647_10_gram245_run : box36647_10_gram243_right.bind (run row36647Orientation.signs 37 0x541040a8a4984085a065a08450848054605250424081a9615061812085a682a6a98680659184986486548154605250614051502185a681a6a465a2654265a16521658654615461526052) = box36647_10_gram245_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x541040a8a4984085a065a08450848054605250424081a9615061812085a682a6a98680659184986486548154605250614051502185a681a6a465a2654265a16521658654615461526052 box36647_10_gram245_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x541040a8a4984085a065a08450848054605250424081a9615061812085a682a6a98680659184986486548154605250614051502185a681a6a465 box36647_10_gram245_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x541040a8a4984085a065a08450848054605250424081a9615061812085a682a6a9868065918498648654 box36647_10_gram245_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x541040a8a4984085a065a08450848054605250424081a9615061 box36647_10_gram245_run24_eq (box36647_10_gram245_run32_eq))))

def box36647_10_gram245 : Tree 11 := .close 37 0x541040a8a4984085a065a08450848054605250424081a9615061812085a682a6a98680659184986486548154605250614051502185a681a6a465a2654265a16521658654615461526052
private theorem box36647_10_gram245_checked : box36647_10_gram245.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram243_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram245_run (by decide +kernel)

def box36647_10_gram243 : Tree 11 := .split 12 0x85a6865485a68654502185a681948654915485a686949564 5 6 (111268983051703) box36647_10_gram244 box36647_10_gram245
private theorem box36647_10_gram243_checked : box36647_10_gram243.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram242_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram243_run box36647_10_gram243_left_eq box36647_10_gram243_right_eq box36647_10_gram244_checked box36647_10_gram245_checked

private def box36647_10_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram242_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a686546052502185a686549254215485a642a686a495646154))).map Grid.toRows)
private def box36647_10_gram246_run0 : Option (Grid 11) := box36647_10_gram246_run0Rows.map Grid.ofRows
private theorem box36647_10_gram246_run0_eq : (box36647_10_gram242_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a686546052502185a686549254215485a642a686a495646154)) = box36647_10_gram246_run0 := by decide +kernel

private def box36647_10_gram246_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram246_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a686546052502185a6))).map Grid.toRows)
private def box36647_10_gram246_run8 : Option (Grid 11) := box36647_10_gram246_run8Rows.map Grid.ofRows
private theorem box36647_10_gram246_run8_eq : (box36647_10_gram246_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a686546052502185a6)) = box36647_10_gram246_run8 := by decide +kernel

private def box36647_10_gram246_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram246_run8.bind (run row36647Orientation.signs 1 0x85a6))).map Grid.toRows)
private def box36647_10_gram246_run16 : Option (Grid 11) := box36647_10_gram246_run16Rows.map Grid.ofRows
private theorem box36647_10_gram246_run16_eq : (box36647_10_gram246_run8.bind (run row36647Orientation.signs 1 0x85a6)) = box36647_10_gram246_run16 := by decide +kernel

private theorem box36647_10_gram246_run : box36647_10_gram242_right.bind (run row36647Orientation.signs 17 0x85a6865485a6865485a686546052502185a686549254215485a642a686a495646154) = box36647_10_gram246_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x85a6865485a6865485a686546052502185a686549254215485a642a686a495646154 box36647_10_gram246_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x85a6865485a6865485a686546052502185a6 box36647_10_gram246_run8_eq (box36647_10_gram246_run16_eq))

private def box36647_10_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram246_run16 0 0 5 6 (111268983051703) false).map Grid.toRows)
private def box36647_10_gram246_left : Option (Grid 11) := box36647_10_gram246_leftRows.map Grid.ofRows
private theorem box36647_10_gram246_left_eq : splitChild? row36647Orientation.signs box36647_10_gram246_run16 0 0 5 6 (111268983051703) false = box36647_10_gram246_left := by decide +kernel

private def box36647_10_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram246_run16 0 0 5 6 (111268983051703) true).map Grid.toRows)
private def box36647_10_gram246_right : Option (Grid 11) := box36647_10_gram246_rightRows.map Grid.ofRows
private theorem box36647_10_gram246_right_eq : splitChild? row36647Orientation.signs box36647_10_gram246_run16 0 0 5 6 (111268983051703) true = box36647_10_gram246_right := by decide +kernel

private def box36647_10_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram246_left.bind (run row36647Orientation.signs 8 0x437174514351534171203120539732747254715470839382438287428021821082a681a67495a2654265a1658065819498649564856491648654615260525061))).map Grid.toRows)
private def box36647_10_gram247_run0 : Option (Grid 11) := box36647_10_gram247_run0Rows.map Grid.ofRows
private theorem box36647_10_gram247_run0_eq : (box36647_10_gram246_left.bind (run row36647Orientation.signs 8 0x437174514351534171203120539732747254715470839382438287428021821082a681a67495a2654265a1658065819498649564856491648654615260525061)) = box36647_10_gram247_run0 := by decide +kernel

private def box36647_10_gram247_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram247_run0.bind (run row36647Orientation.signs 8 0x437174514351534171203120539732747254715470839382438287428021821082a681a67495a2654265a16580658194))).map Grid.toRows)
private def box36647_10_gram247_run8 : Option (Grid 11) := box36647_10_gram247_run8Rows.map Grid.ofRows
private theorem box36647_10_gram247_run8_eq : (box36647_10_gram247_run0.bind (run row36647Orientation.signs 8 0x437174514351534171203120539732747254715470839382438287428021821082a681a67495a2654265a16580658194)) = box36647_10_gram247_run8 := by decide +kernel

private def box36647_10_gram247_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram247_run8.bind (run row36647Orientation.signs 8 0x4371745143515341712031205397327472547154708393824382874280218210))).map Grid.toRows)
private def box36647_10_gram247_run16 : Option (Grid 11) := box36647_10_gram247_run16Rows.map Grid.ofRows
private theorem box36647_10_gram247_run16_eq : (box36647_10_gram247_run8.bind (run row36647Orientation.signs 8 0x4371745143515341712031205397327472547154708393824382874280218210)) = box36647_10_gram247_run16 := by decide +kernel

private def box36647_10_gram247_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram247_run16.bind (run row36647Orientation.signs 8 0x43717451435153417120312053973274))).map Grid.toRows)
private def box36647_10_gram247_run24 : Option (Grid 11) := box36647_10_gram247_run24Rows.map Grid.ofRows
private theorem box36647_10_gram247_run24_eq : (box36647_10_gram247_run16.bind (run row36647Orientation.signs 8 0x43717451435153417120312053973274)) = box36647_10_gram247_run24 := by decide +kernel

private theorem box36647_10_gram247_run : box36647_10_gram246_left.bind (run row36647Orientation.signs 32 0x437174514351534171203120539732747254715470839382438287428021821082a681a67495a2654265a1658065819498649564856491648654615260525061) = box36647_10_gram247_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x437174514351534171203120539732747254715470839382438287428021821082a681a67495a2654265a1658065819498649564856491648654615260525061 box36647_10_gram247_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x437174514351534171203120539732747254715470839382438287428021821082a681a67495a2654265a16580658194 box36647_10_gram247_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x4371745143515341712031205397327472547154708393824382874280218210 box36647_10_gram247_run16_eq (box36647_10_gram247_run24_eq)))

def box36647_10_gram247 : Tree 11 := .close 32 0x437174514351534171203120539732747254715470839382438287428021821082a681a67495a2654265a1658065819498649564856491648654615260525061
private theorem box36647_10_gram247_checked : box36647_10_gram247.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram246_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram247_run (by decide +kernel)

private def box36647_10_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram246_right.bind (run row36647Orientation.signs 8 0xa8528542823085a682a63274865472544382821085a682a681a67495a265426580658194956491648654615260525061))).map Grid.toRows)
private def box36647_10_gram248_run0 : Option (Grid 11) := box36647_10_gram248_run0Rows.map Grid.ofRows
private theorem box36647_10_gram248_run0_eq : (box36647_10_gram246_right.bind (run row36647Orientation.signs 8 0xa8528542823085a682a63274865472544382821085a682a681a67495a265426580658194956491648654615260525061)) = box36647_10_gram248_run0 := by decide +kernel

private def box36647_10_gram248_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram248_run0.bind (run row36647Orientation.signs 8 0xa8528542823085a682a63274865472544382821085a682a681a67495a2654265))).map Grid.toRows)
private def box36647_10_gram248_run8 : Option (Grid 11) := box36647_10_gram248_run8Rows.map Grid.ofRows
private theorem box36647_10_gram248_run8_eq : (box36647_10_gram248_run0.bind (run row36647Orientation.signs 8 0xa8528542823085a682a63274865472544382821085a682a681a67495a2654265)) = box36647_10_gram248_run8 := by decide +kernel

private def box36647_10_gram248_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram248_run8.bind (run row36647Orientation.signs 8 0xa8528542823085a682a6327486547254))).map Grid.toRows)
private def box36647_10_gram248_run16 : Option (Grid 11) := box36647_10_gram248_run16Rows.map Grid.ofRows
private theorem box36647_10_gram248_run16_eq : (box36647_10_gram248_run8.bind (run row36647Orientation.signs 8 0xa8528542823085a682a6327486547254)) = box36647_10_gram248_run16 := by decide +kernel

private theorem box36647_10_gram248_run : box36647_10_gram246_right.bind (run row36647Orientation.signs 24 0xa8528542823085a682a63274865472544382821085a682a681a67495a265426580658194956491648654615260525061) = box36647_10_gram248_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0xa8528542823085a682a63274865472544382821085a682a681a67495a265426580658194956491648654615260525061 box36647_10_gram248_run0_eq (run_from_eq row36647Orientation.signs 8 8 0xa8528542823085a682a63274865472544382821085a682a681a67495a2654265 box36647_10_gram248_run8_eq (box36647_10_gram248_run16_eq))

def box36647_10_gram248 : Tree 11 := .close 24 0xa8528542823085a682a63274865472544382821085a682a681a67495a265426580658194956491648654615260525061
private theorem box36647_10_gram248_checked : box36647_10_gram248.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram246_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram248_run (by decide +kernel)

def box36647_10_gram246 : Tree 11 := .split 17 0x85a6865485a6865485a686546052502185a686549254215485a642a686a495646154 5 6 (111268983051703) box36647_10_gram247 box36647_10_gram248
private theorem box36647_10_gram246_checked : box36647_10_gram246.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram242_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram246_run box36647_10_gram246_left_eq box36647_10_gram246_right_eq box36647_10_gram247_checked box36647_10_gram248_checked

def box36647_10_gram242 : Tree 11 := .split 11 0x3210312021546152425143a8a4654265216561949154 4 6 (-186420925855644) box36647_10_gram243 box36647_10_gram246
private theorem box36647_10_gram242_checked : box36647_10_gram242.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram241_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram242_run box36647_10_gram242_left_eq box36647_10_gram242_right_eq box36647_10_gram243_checked box36647_10_gram246_checked

private def box36647_10_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram241_right.bind (run row36647Orientation.signs 8 0x31203210312021546152425121656194915442659564))).map Grid.toRows)
private def box36647_10_gram249_run0 : Option (Grid 11) := box36647_10_gram249_run0Rows.map Grid.ofRows
private theorem box36647_10_gram249_run0_eq : (box36647_10_gram241_right.bind (run row36647Orientation.signs 8 0x31203210312021546152425121656194915442659564)) = box36647_10_gram249_run0 := by decide +kernel

private def box36647_10_gram249_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram249_run0.bind (run row36647Orientation.signs 3 0x312032103120))).map Grid.toRows)
private def box36647_10_gram249_run8 : Option (Grid 11) := box36647_10_gram249_run8Rows.map Grid.ofRows
private theorem box36647_10_gram249_run8_eq : (box36647_10_gram249_run0.bind (run row36647Orientation.signs 3 0x312032103120)) = box36647_10_gram249_run8 := by decide +kernel

private theorem box36647_10_gram249_run : box36647_10_gram241_right.bind (run row36647Orientation.signs 11 0x31203210312021546152425121656194915442659564) = box36647_10_gram249_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x31203210312021546152425121656194915442659564 box36647_10_gram249_run0_eq (box36647_10_gram249_run8_eq)

private def box36647_10_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram249_run8 0 0 4 6 (-186420925855644) false).map Grid.toRows)
private def box36647_10_gram249_left : Option (Grid 11) := box36647_10_gram249_leftRows.map Grid.ofRows
private theorem box36647_10_gram249_left_eq : splitChild? row36647Orientation.signs box36647_10_gram249_run8 0 0 4 6 (-186420925855644) false = box36647_10_gram249_left := by decide +kernel

private def box36647_10_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram249_run8 0 0 4 6 (-186420925855644) true).map Grid.toRows)
private def box36647_10_gram249_right : Option (Grid 11) := box36647_10_gram249_rightRows.map Grid.ofRows
private theorem box36647_10_gram249_right_eq : splitChild? row36647Orientation.signs box36647_10_gram249_run8 0 0 4 6 (-186420925855644) true = box36647_10_gram249_right := by decide +kernel

private def box36647_10_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram249_left.bind (run row36647Orientation.signs 4 0x85a6869498643210))).map Grid.toRows)
private def box36647_10_gram250_run0 : Option (Grid 11) := box36647_10_gram250_run0Rows.map Grid.ofRows
private theorem box36647_10_gram250_run0_eq : (box36647_10_gram249_left.bind (run row36647Orientation.signs 4 0x85a6869498643210)) = box36647_10_gram250_run0 := by decide +kernel

private theorem box36647_10_gram250_run : box36647_10_gram249_left.bind (run row36647Orientation.signs 4 0x85a6869498643210) = box36647_10_gram250_run0 :=
  box36647_10_gram250_run0_eq

private def box36647_10_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram250_run0 0 0 5 6 (111268983051703) false).map Grid.toRows)
private def box36647_10_gram250_left : Option (Grid 11) := box36647_10_gram250_leftRows.map Grid.ofRows
private theorem box36647_10_gram250_left_eq : splitChild? row36647Orientation.signs box36647_10_gram250_run0 0 0 5 6 (111268983051703) false = box36647_10_gram250_left := by decide +kernel

private def box36647_10_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram250_run0 0 0 5 6 (111268983051703) true).map Grid.toRows)
private def box36647_10_gram250_right : Option (Grid 11) := box36647_10_gram250_rightRows.map Grid.ofRows
private theorem box36647_10_gram250_right_eq : splitChild? row36647Orientation.signs box36647_10_gram250_run0 0 0 5 6 (111268983051703) true = box36647_10_gram250_right := by decide +kernel

private def box36647_10_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram250_left.bind (run row36647Orientation.signs 8 0x4085407574658065769486547083508380738753607287428542534240817061765174518041502182307120539785a6438576948654935472543254815471542154708343824072605287425061745180417120821043a8539785a682a642a686547254815470839382a45260527451804150217120821085a682a642a698648754865492547254815421547083a452804185a642a6875486548154a45287424051502185a682a642a681a67495a465a26521659564865461546152))).map Grid.toRows)
private def box36647_10_gram251_run0 : Option (Grid 11) := box36647_10_gram251_run0Rows.map Grid.ofRows
private theorem box36647_10_gram251_run0_eq : (box36647_10_gram250_left.bind (run row36647Orientation.signs 8 0x4085407574658065769486547083508380738753607287428542534240817061765174518041502182307120539785a6438576948654935472543254815471542154708343824072605287425061745180417120821043a8539785a682a642a686547254815470839382a45260527451804150217120821085a682a642a698648754865492547254815421547083a452804185a642a6875486548154a45287424051502185a682a642a681a67495a465a26521659564865461546152)) = box36647_10_gram251_run0 := by decide +kernel

private def box36647_10_gram251_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram251_run0.bind (run row36647Orientation.signs 8 0x4085407574658065769486547083508380738753607287428542534240817061765174518041502182307120539785a6438576948654935472543254815471542154708343824072605287425061745180417120821043a8539785a682a642a686547254815470839382a45260527451804150217120821085a682a642a698648754865492547254815421547083a452804185a642a6875486548154a45287424051502185a682a642a681a6))).map Grid.toRows)
private def box36647_10_gram251_run8 : Option (Grid 11) := box36647_10_gram251_run8Rows.map Grid.ofRows
private theorem box36647_10_gram251_run8_eq : (box36647_10_gram251_run0.bind (run row36647Orientation.signs 8 0x4085407574658065769486547083508380738753607287428542534240817061765174518041502182307120539785a6438576948654935472543254815471542154708343824072605287425061745180417120821043a8539785a682a642a686547254815470839382a45260527451804150217120821085a682a642a698648754865492547254815421547083a452804185a642a6875486548154a45287424051502185a682a642a681a6)) = box36647_10_gram251_run8 := by decide +kernel

private def box36647_10_gram251_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram251_run8.bind (run row36647Orientation.signs 8 0x4085407574658065769486547083508380738753607287428542534240817061765174518041502182307120539785a6438576948654935472543254815471542154708343824072605287425061745180417120821043a8539785a682a642a686547254815470839382a45260527451804150217120821085a682a642a698648754865492547254815421547083a452804185a642a6875486548154))).map Grid.toRows)
private def box36647_10_gram251_run16 : Option (Grid 11) := box36647_10_gram251_run16Rows.map Grid.ofRows
private theorem box36647_10_gram251_run16_eq : (box36647_10_gram251_run8.bind (run row36647Orientation.signs 8 0x4085407574658065769486547083508380738753607287428542534240817061765174518041502182307120539785a6438576948654935472543254815471542154708343824072605287425061745180417120821043a8539785a682a642a686547254815470839382a45260527451804150217120821085a682a642a698648754865492547254815421547083a452804185a642a6875486548154)) = box36647_10_gram251_run16 := by decide +kernel

private def box36647_10_gram251_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram251_run16.bind (run row36647Orientation.signs 8 0x4085407574658065769486547083508380738753607287428542534240817061765174518041502182307120539785a6438576948654935472543254815471542154708343824072605287425061745180417120821043a8539785a682a642a686547254815470839382a45260527451804150217120821085a682a642a69864875486549254725481542154))).map Grid.toRows)
private def box36647_10_gram251_run24 : Option (Grid 11) := box36647_10_gram251_run24Rows.map Grid.ofRows
private theorem box36647_10_gram251_run24_eq : (box36647_10_gram251_run16.bind (run row36647Orientation.signs 8 0x4085407574658065769486547083508380738753607287428542534240817061765174518041502182307120539785a6438576948654935472543254815471542154708343824072605287425061745180417120821043a8539785a682a642a686547254815470839382a45260527451804150217120821085a682a642a69864875486549254725481542154)) = box36647_10_gram251_run24 := by decide +kernel

private def box36647_10_gram251_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram251_run24.bind (run row36647Orientation.signs 8 0x4085407574658065769486547083508380738753607287428542534240817061765174518041502182307120539785a6438576948654935472543254815471542154708343824072605287425061745180417120821043a8539785a682a642a686547254815470839382a45260527451804150217120821085a682a6))).map Grid.toRows)
private def box36647_10_gram251_run32 : Option (Grid 11) := box36647_10_gram251_run32Rows.map Grid.ofRows
private theorem box36647_10_gram251_run32_eq : (box36647_10_gram251_run24.bind (run row36647Orientation.signs 8 0x4085407574658065769486547083508380738753607287428542534240817061765174518041502182307120539785a6438576948654935472543254815471542154708343824072605287425061745180417120821043a8539785a682a642a686547254815470839382a45260527451804150217120821085a682a6)) = box36647_10_gram251_run32 := by decide +kernel

private def box36647_10_gram251_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram251_run32.bind (run row36647Orientation.signs 8 0x4085407574658065769486547083508380738753607287428542534240817061765174518041502182307120539785a6438576948654935472543254815471542154708343824072605287425061745180417120821043a8539785a682a642a686547254815470839382a452))).map Grid.toRows)
private def box36647_10_gram251_run40 : Option (Grid 11) := box36647_10_gram251_run40Rows.map Grid.ofRows
private theorem box36647_10_gram251_run40_eq : (box36647_10_gram251_run32.bind (run row36647Orientation.signs 8 0x4085407574658065769486547083508380738753607287428542534240817061765174518041502182307120539785a6438576948654935472543254815471542154708343824072605287425061745180417120821043a8539785a682a642a686547254815470839382a452)) = box36647_10_gram251_run40 := by decide +kernel

private def box36647_10_gram251_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram251_run40.bind (run row36647Orientation.signs 8 0x4085407574658065769486547083508380738753607287428542534240817061765174518041502182307120539785a6438576948654935472543254815471542154708343824072605287425061745180417120821043a8539785a6))).map Grid.toRows)
private def box36647_10_gram251_run48 : Option (Grid 11) := box36647_10_gram251_run48Rows.map Grid.ofRows
private theorem box36647_10_gram251_run48_eq : (box36647_10_gram251_run40.bind (run row36647Orientation.signs 8 0x4085407574658065769486547083508380738753607287428542534240817061765174518041502182307120539785a6438576948654935472543254815471542154708343824072605287425061745180417120821043a8539785a6)) = box36647_10_gram251_run48 := by decide +kernel

private def box36647_10_gram251_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram251_run48.bind (run row36647Orientation.signs 8 0x4085407574658065769486547083508380738753607287428542534240817061765174518041502182307120539785a643857694865493547254325481547154215470834382407260528742))).map Grid.toRows)
private def box36647_10_gram251_run56 : Option (Grid 11) := box36647_10_gram251_run56Rows.map Grid.ofRows
private theorem box36647_10_gram251_run56_eq : (box36647_10_gram251_run48.bind (run row36647Orientation.signs 8 0x4085407574658065769486547083508380738753607287428542534240817061765174518041502182307120539785a643857694865493547254325481547154215470834382407260528742)) = box36647_10_gram251_run56 := by decide +kernel

private def box36647_10_gram251_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram251_run56.bind (run row36647Orientation.signs 8 0x4085407574658065769486547083508380738753607287428542534240817061765174518041502182307120539785a6438576948654935472543254))).map Grid.toRows)
private def box36647_10_gram251_run64 : Option (Grid 11) := box36647_10_gram251_run64Rows.map Grid.ofRows
private theorem box36647_10_gram251_run64_eq : (box36647_10_gram251_run56.bind (run row36647Orientation.signs 8 0x4085407574658065769486547083508380738753607287428542534240817061765174518041502182307120539785a6438576948654935472543254)) = box36647_10_gram251_run64 := by decide +kernel

private def box36647_10_gram251_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram251_run64.bind (run row36647Orientation.signs 8 0x4085407574658065769486547083508380738753607287428542534240817061765174518041502182307120))).map Grid.toRows)
private def box36647_10_gram251_run72 : Option (Grid 11) := box36647_10_gram251_run72Rows.map Grid.ofRows
private theorem box36647_10_gram251_run72_eq : (box36647_10_gram251_run64.bind (run row36647Orientation.signs 8 0x4085407574658065769486547083508380738753607287428542534240817061765174518041502182307120)) = box36647_10_gram251_run72 := by decide +kernel

private def box36647_10_gram251_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram251_run72.bind (run row36647Orientation.signs 8 0x40854075746580657694865470835083807387536072874285425342))).map Grid.toRows)
private def box36647_10_gram251_run80 : Option (Grid 11) := box36647_10_gram251_run80Rows.map Grid.ofRows
private theorem box36647_10_gram251_run80_eq : (box36647_10_gram251_run72.bind (run row36647Orientation.signs 8 0x40854075746580657694865470835083807387536072874285425342)) = box36647_10_gram251_run80 := by decide +kernel

private def box36647_10_gram251_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram251_run80.bind (run row36647Orientation.signs 6 0x408540757465806576948654))).map Grid.toRows)
private def box36647_10_gram251_run88 : Option (Grid 11) := box36647_10_gram251_run88Rows.map Grid.ofRows
private theorem box36647_10_gram251_run88_eq : (box36647_10_gram251_run80.bind (run row36647Orientation.signs 6 0x408540757465806576948654)) = box36647_10_gram251_run88 := by decide +kernel

private theorem box36647_10_gram251_run : box36647_10_gram250_left.bind (run row36647Orientation.signs 94 0x4085407574658065769486547083508380738753607287428542534240817061765174518041502182307120539785a6438576948654935472543254815471542154708343824072605287425061745180417120821043a8539785a682a642a686547254815470839382a45260527451804150217120821085a682a642a698648754865492547254815421547083a452804185a642a6875486548154a45287424051502185a682a642a681a67495a465a26521659564865461546152) = box36647_10_gram251_run88 :=
  run_from_eq row36647Orientation.signs 8 86 0x4085407574658065769486547083508380738753607287428542534240817061765174518041502182307120539785a6438576948654935472543254815471542154708343824072605287425061745180417120821043a8539785a682a642a686547254815470839382a45260527451804150217120821085a682a642a698648754865492547254815421547083a452804185a642a6875486548154a45287424051502185a682a642a681a67495a465a26521659564865461546152 box36647_10_gram251_run0_eq (run_from_eq row36647Orientation.signs 8 78 0x4085407574658065769486547083508380738753607287428542534240817061765174518041502182307120539785a6438576948654935472543254815471542154708343824072605287425061745180417120821043a8539785a682a642a686547254815470839382a45260527451804150217120821085a682a642a698648754865492547254815421547083a452804185a642a6875486548154a45287424051502185a682a642a681a6 box36647_10_gram251_run8_eq (run_from_eq row36647Orientation.signs 8 70 0x4085407574658065769486547083508380738753607287428542534240817061765174518041502182307120539785a6438576948654935472543254815471542154708343824072605287425061745180417120821043a8539785a682a642a686547254815470839382a45260527451804150217120821085a682a642a698648754865492547254815421547083a452804185a642a6875486548154 box36647_10_gram251_run16_eq (run_from_eq row36647Orientation.signs 8 62 0x4085407574658065769486547083508380738753607287428542534240817061765174518041502182307120539785a6438576948654935472543254815471542154708343824072605287425061745180417120821043a8539785a682a642a686547254815470839382a45260527451804150217120821085a682a642a69864875486549254725481542154 box36647_10_gram251_run24_eq (run_from_eq row36647Orientation.signs 8 54 0x4085407574658065769486547083508380738753607287428542534240817061765174518041502182307120539785a6438576948654935472543254815471542154708343824072605287425061745180417120821043a8539785a682a642a686547254815470839382a45260527451804150217120821085a682a6 box36647_10_gram251_run32_eq (run_from_eq row36647Orientation.signs 8 46 0x4085407574658065769486547083508380738753607287428542534240817061765174518041502182307120539785a6438576948654935472543254815471542154708343824072605287425061745180417120821043a8539785a682a642a686547254815470839382a452 box36647_10_gram251_run40_eq (run_from_eq row36647Orientation.signs 8 38 0x4085407574658065769486547083508380738753607287428542534240817061765174518041502182307120539785a6438576948654935472543254815471542154708343824072605287425061745180417120821043a8539785a6 box36647_10_gram251_run48_eq (run_from_eq row36647Orientation.signs 8 30 0x4085407574658065769486547083508380738753607287428542534240817061765174518041502182307120539785a643857694865493547254325481547154215470834382407260528742 box36647_10_gram251_run56_eq (run_from_eq row36647Orientation.signs 8 22 0x4085407574658065769486547083508380738753607287428542534240817061765174518041502182307120539785a6438576948654935472543254 box36647_10_gram251_run64_eq (run_from_eq row36647Orientation.signs 8 14 0x4085407574658065769486547083508380738753607287428542534240817061765174518041502182307120 box36647_10_gram251_run72_eq (run_from_eq row36647Orientation.signs 8 6 0x40854075746580657694865470835083807387536072874285425342 box36647_10_gram251_run80_eq (box36647_10_gram251_run88_eq)))))))))))

def box36647_10_gram251 : Tree 11 := .close 94 0x4085407574658065769486547083508380738753607287428542534240817061765174518041502182307120539785a6438576948654935472543254815471542154708343824072605287425061745180417120821043a8539785a682a642a686547254815470839382a45260527451804150217120821085a682a642a698648754865492547254815421547083a452804185a642a6875486548154a45287424051502185a682a642a681a67495a465a26521659564865461546152
private theorem box36647_10_gram251_checked : box36647_10_gram251.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram250_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram251_run (by decide +kernel)

private def box36647_10_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram250_right.bind (run row36647Orientation.signs 8 0x53979385438553979385539793855397938553979385985443a8539785a686549382821085a682a642a6985486548154804185a68654815485a6865485a692768654405185a686547654502185a681a67495a465a265216595646154))).map Grid.toRows)
private def box36647_10_gram252_run0 : Option (Grid 11) := box36647_10_gram252_run0Rows.map Grid.ofRows
private theorem box36647_10_gram252_run0_eq : (box36647_10_gram250_right.bind (run row36647Orientation.signs 8 0x53979385438553979385539793855397938553979385985443a8539785a686549382821085a682a642a6985486548154804185a68654815485a6865485a692768654405185a686547654502185a681a67495a465a265216595646154)) = box36647_10_gram252_run0 := by decide +kernel

private def box36647_10_gram252_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram252_run0.bind (run row36647Orientation.signs 8 0x53979385438553979385539793855397938553979385985443a8539785a686549382821085a682a642a6985486548154804185a68654815485a6865485a692768654405185a6865476545021))).map Grid.toRows)
private def box36647_10_gram252_run8 : Option (Grid 11) := box36647_10_gram252_run8Rows.map Grid.ofRows
private theorem box36647_10_gram252_run8_eq : (box36647_10_gram252_run0.bind (run row36647Orientation.signs 8 0x53979385438553979385539793855397938553979385985443a8539785a686549382821085a682a642a6985486548154804185a68654815485a6865485a692768654405185a6865476545021)) = box36647_10_gram252_run8 := by decide +kernel

private def box36647_10_gram252_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram252_run8.bind (run row36647Orientation.signs 8 0x53979385438553979385539793855397938553979385985443a8539785a686549382821085a682a642a6985486548154804185a68654815485a68654))).map Grid.toRows)
private def box36647_10_gram252_run16 : Option (Grid 11) := box36647_10_gram252_run16Rows.map Grid.ofRows
private theorem box36647_10_gram252_run16_eq : (box36647_10_gram252_run8.bind (run row36647Orientation.signs 8 0x53979385438553979385539793855397938553979385985443a8539785a686549382821085a682a642a6985486548154804185a68654815485a68654)) = box36647_10_gram252_run16 := by decide +kernel

private def box36647_10_gram252_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram252_run16.bind (run row36647Orientation.signs 8 0x53979385438553979385539793855397938553979385985443a8539785a686549382821085a682a642a69854))).map Grid.toRows)
private def box36647_10_gram252_run24 : Option (Grid 11) := box36647_10_gram252_run24Rows.map Grid.ofRows
private theorem box36647_10_gram252_run24_eq : (box36647_10_gram252_run16.bind (run row36647Orientation.signs 8 0x53979385438553979385539793855397938553979385985443a8539785a686549382821085a682a642a69854)) = box36647_10_gram252_run24 := by decide +kernel

private def box36647_10_gram252_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram252_run24.bind (run row36647Orientation.signs 8 0x53979385438553979385539793855397938553979385985443a85397))).map Grid.toRows)
private def box36647_10_gram252_run32 : Option (Grid 11) := box36647_10_gram252_run32Rows.map Grid.ofRows
private theorem box36647_10_gram252_run32_eq : (box36647_10_gram252_run24.bind (run row36647Orientation.signs 8 0x53979385438553979385539793855397938553979385985443a85397)) = box36647_10_gram252_run32 := by decide +kernel

private def box36647_10_gram252_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram252_run32.bind (run row36647Orientation.signs 6 0x539793854385539793855397))).map Grid.toRows)
private def box36647_10_gram252_run40 : Option (Grid 11) := box36647_10_gram252_run40Rows.map Grid.ofRows
private theorem box36647_10_gram252_run40_eq : (box36647_10_gram252_run32.bind (run row36647Orientation.signs 6 0x539793854385539793855397)) = box36647_10_gram252_run40 := by decide +kernel

private theorem box36647_10_gram252_run : box36647_10_gram250_right.bind (run row36647Orientation.signs 46 0x53979385438553979385539793855397938553979385985443a8539785a686549382821085a682a642a6985486548154804185a68654815485a6865485a692768654405185a686547654502185a681a67495a465a265216595646154) = box36647_10_gram252_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x53979385438553979385539793855397938553979385985443a8539785a686549382821085a682a642a6985486548154804185a68654815485a6865485a692768654405185a686547654502185a681a67495a465a265216595646154 box36647_10_gram252_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x53979385438553979385539793855397938553979385985443a8539785a686549382821085a682a642a6985486548154804185a68654815485a6865485a692768654405185a6865476545021 box36647_10_gram252_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x53979385438553979385539793855397938553979385985443a8539785a686549382821085a682a642a6985486548154804185a68654815485a68654 box36647_10_gram252_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x53979385438553979385539793855397938553979385985443a8539785a686549382821085a682a642a69854 box36647_10_gram252_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x53979385438553979385539793855397938553979385985443a85397 box36647_10_gram252_run32_eq (box36647_10_gram252_run40_eq)))))

private def box36647_10_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram252_run40 0 0 4 5 (42379702148091) false).map Grid.toRows)
private def box36647_10_gram252_left : Option (Grid 11) := box36647_10_gram252_leftRows.map Grid.ofRows
private theorem box36647_10_gram252_left_eq : splitChild? row36647Orientation.signs box36647_10_gram252_run40 0 0 4 5 (42379702148091) false = box36647_10_gram252_left := by decide +kernel

private def box36647_10_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram252_run40 0 0 4 5 (42379702148091) true).map Grid.toRows)
private def box36647_10_gram252_right : Option (Grid 11) := box36647_10_gram252_rightRows.map Grid.ofRows
private theorem box36647_10_gram252_right_eq : splitChild? row36647Orientation.signs box36647_10_gram252_run40 0 0 4 5 (42379702148091) true = box36647_10_gram252_right := by decide +kernel

private def box36647_10_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram252_left.bind (run row36647Orientation.signs 6 0x8230321082a6865432543154))).map Grid.toRows)
private def box36647_10_gram253_run0 : Option (Grid 11) := box36647_10_gram253_run0Rows.map Grid.ofRows
private theorem box36647_10_gram253_run0_eq : (box36647_10_gram252_left.bind (run row36647Orientation.signs 6 0x8230321082a6865432543154)) = box36647_10_gram253_run0 := by decide +kernel

private theorem box36647_10_gram253_run : box36647_10_gram252_left.bind (run row36647Orientation.signs 6 0x8230321082a6865432543154) = box36647_10_gram253_run0 :=
  box36647_10_gram253_run0_eq

def box36647_10_gram253 : Tree 11 := .close 6 0x8230321082a6865432543154
private theorem box36647_10_gram253_checked : box36647_10_gram253.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram252_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram253_run (by decide +kernel)

private def box36647_10_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram252_right.bind (run row36647Orientation.signs 4 0x8230321032543154))).map Grid.toRows)
private def box36647_10_gram254_run0 : Option (Grid 11) := box36647_10_gram254_run0Rows.map Grid.ofRows
private theorem box36647_10_gram254_run0_eq : (box36647_10_gram252_right.bind (run row36647Orientation.signs 4 0x8230321032543154)) = box36647_10_gram254_run0 := by decide +kernel

private theorem box36647_10_gram254_run : box36647_10_gram252_right.bind (run row36647Orientation.signs 4 0x8230321032543154) = box36647_10_gram254_run0 :=
  box36647_10_gram254_run0_eq

def box36647_10_gram254 : Tree 11 := .close 4 0x8230321032543154
private theorem box36647_10_gram254_checked : box36647_10_gram254.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram252_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram254_run (by decide +kernel)

def box36647_10_gram252 : Tree 11 := .split 46 0x53979385438553979385539793855397938553979385985443a8539785a686549382821085a682a642a6985486548154804185a68654815485a6865485a692768654405185a686547654502185a681a67495a465a265216595646154 4 5 (42379702148091) box36647_10_gram253 box36647_10_gram254
private theorem box36647_10_gram252_checked : box36647_10_gram252.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram250_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram252_run box36647_10_gram252_left_eq box36647_10_gram252_right_eq box36647_10_gram253_checked box36647_10_gram254_checked

def box36647_10_gram250 : Tree 11 := .split 4 0x85a6869498643210 5 6 (111268983051703) box36647_10_gram251 box36647_10_gram252
private theorem box36647_10_gram250_checked : box36647_10_gram250.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram249_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram250_run box36647_10_gram250_left_eq box36647_10_gram250_right_eq box36647_10_gram251_checked box36647_10_gram252_checked

private def box36647_10_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram249_right.bind (run row36647Orientation.signs 8 0x107660757165769465946194957491747654715470838073749280728742706176517451712082a99864925472547154708382737492874270617651745180415021712042a67254715421547083827374924072a452605287429254725470838273749287425061804142a681a686a49254825472547492a452605240518541502142a6925472542154a45282a642a681a6749586a4a452954142a68194a96491649154a45242a6a465a165956461543210))).map Grid.toRows)
private def box36647_10_gram255_run0 : Option (Grid 11) := box36647_10_gram255_run0Rows.map Grid.ofRows
private theorem box36647_10_gram255_run0_eq : (box36647_10_gram249_right.bind (run row36647Orientation.signs 8 0x107660757165769465946194957491747654715470838073749280728742706176517451712082a99864925472547154708382737492874270617651745180415021712042a67254715421547083827374924072a452605287429254725470838273749287425061804142a681a686a49254825472547492a452605240518541502142a6925472542154a45282a642a681a6749586a4a452954142a68194a96491649154a45242a6a465a165956461543210)) = box36647_10_gram255_run0 := by decide +kernel

private def box36647_10_gram255_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram255_run0.bind (run row36647Orientation.signs 8 0x107660757165769465946194957491747654715470838073749280728742706176517451712082a99864925472547154708382737492874270617651745180415021712042a67254715421547083827374924072a452605287429254725470838273749287425061804142a681a686a49254825472547492a452605240518541502142a6925472542154a45282a642a681a6749586a4a452954142a68194a9649164))).map Grid.toRows)
private def box36647_10_gram255_run8 : Option (Grid 11) := box36647_10_gram255_run8Rows.map Grid.ofRows
private theorem box36647_10_gram255_run8_eq : (box36647_10_gram255_run0.bind (run row36647Orientation.signs 8 0x107660757165769465946194957491747654715470838073749280728742706176517451712082a99864925472547154708382737492874270617651745180415021712042a67254715421547083827374924072a452605287429254725470838273749287425061804142a681a686a49254825472547492a452605240518541502142a6925472542154a45282a642a681a6749586a4a452954142a68194a9649164)) = box36647_10_gram255_run8 := by decide +kernel

private def box36647_10_gram255_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram255_run8.bind (run row36647Orientation.signs 8 0x107660757165769465946194957491747654715470838073749280728742706176517451712082a99864925472547154708382737492874270617651745180415021712042a67254715421547083827374924072a452605287429254725470838273749287425061804142a681a686a49254825472547492a452605240518541502142a6925472542154a45282a642a681a6))).map Grid.toRows)
private def box36647_10_gram255_run16 : Option (Grid 11) := box36647_10_gram255_run16Rows.map Grid.ofRows
private theorem box36647_10_gram255_run16_eq : (box36647_10_gram255_run8.bind (run row36647Orientation.signs 8 0x107660757165769465946194957491747654715470838073749280728742706176517451712082a99864925472547154708382737492874270617651745180415021712042a67254715421547083827374924072a452605287429254725470838273749287425061804142a681a686a49254825472547492a452605240518541502142a6925472542154a45282a642a681a6)) = box36647_10_gram255_run16 := by decide +kernel

private def box36647_10_gram255_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram255_run16.bind (run row36647Orientation.signs 8 0x107660757165769465946194957491747654715470838073749280728742706176517451712082a99864925472547154708382737492874270617651745180415021712042a67254715421547083827374924072a452605287429254725470838273749287425061804142a681a686a49254825472547492a4526052405185415021))).map Grid.toRows)
private def box36647_10_gram255_run24 : Option (Grid 11) := box36647_10_gram255_run24Rows.map Grid.ofRows
private theorem box36647_10_gram255_run24_eq : (box36647_10_gram255_run16.bind (run row36647Orientation.signs 8 0x107660757165769465946194957491747654715470838073749280728742706176517451712082a99864925472547154708382737492874270617651745180415021712042a67254715421547083827374924072a452605287429254725470838273749287425061804142a681a686a49254825472547492a4526052405185415021)) = box36647_10_gram255_run24 := by decide +kernel

private def box36647_10_gram255_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram255_run24.bind (run row36647Orientation.signs 8 0x107660757165769465946194957491747654715470838073749280728742706176517451712082a99864925472547154708382737492874270617651745180415021712042a67254715421547083827374924072a452605287429254725470838273749287425061804142a681a686a49254))).map Grid.toRows)
private def box36647_10_gram255_run32 : Option (Grid 11) := box36647_10_gram255_run32Rows.map Grid.ofRows
private theorem box36647_10_gram255_run32_eq : (box36647_10_gram255_run24.bind (run row36647Orientation.signs 8 0x107660757165769465946194957491747654715470838073749280728742706176517451712082a99864925472547154708382737492874270617651745180415021712042a67254715421547083827374924072a452605287429254725470838273749287425061804142a681a686a49254)) = box36647_10_gram255_run32 := by decide +kernel

private def box36647_10_gram255_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram255_run32.bind (run row36647Orientation.signs 8 0x107660757165769465946194957491747654715470838073749280728742706176517451712082a99864925472547154708382737492874270617651745180415021712042a67254715421547083827374924072a452605287429254725470838273))).map Grid.toRows)
private def box36647_10_gram255_run40 : Option (Grid 11) := box36647_10_gram255_run40Rows.map Grid.ofRows
private theorem box36647_10_gram255_run40_eq : (box36647_10_gram255_run32.bind (run row36647Orientation.signs 8 0x107660757165769465946194957491747654715470838073749280728742706176517451712082a99864925472547154708382737492874270617651745180415021712042a67254715421547083827374924072a452605287429254725470838273)) = box36647_10_gram255_run40 := by decide +kernel

private def box36647_10_gram255_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram255_run40.bind (run row36647Orientation.signs 8 0x107660757165769465946194957491747654715470838073749280728742706176517451712082a99864925472547154708382737492874270617651745180415021712042a6725471542154708382737492))).map Grid.toRows)
private def box36647_10_gram255_run48 : Option (Grid 11) := box36647_10_gram255_run48Rows.map Grid.ofRows
private theorem box36647_10_gram255_run48_eq : (box36647_10_gram255_run40.bind (run row36647Orientation.signs 8 0x107660757165769465946194957491747654715470838073749280728742706176517451712082a99864925472547154708382737492874270617651745180415021712042a6725471542154708382737492)) = box36647_10_gram255_run48 := by decide +kernel

private def box36647_10_gram255_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram255_run48.bind (run row36647Orientation.signs 8 0x107660757165769465946194957491747654715470838073749280728742706176517451712082a99864925472547154708382737492874270617651745180415021))).map Grid.toRows)
private def box36647_10_gram255_run56 : Option (Grid 11) := box36647_10_gram255_run56Rows.map Grid.ofRows
private theorem box36647_10_gram255_run56_eq : (box36647_10_gram255_run48.bind (run row36647Orientation.signs 8 0x107660757165769465946194957491747654715470838073749280728742706176517451712082a99864925472547154708382737492874270617651745180415021)) = box36647_10_gram255_run56 := by decide +kernel

private def box36647_10_gram255_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram255_run56.bind (run row36647Orientation.signs 8 0x107660757165769465946194957491747654715470838073749280728742706176517451712082a998649254725471547083))).map Grid.toRows)
private def box36647_10_gram255_run64 : Option (Grid 11) := box36647_10_gram255_run64Rows.map Grid.ofRows
private theorem box36647_10_gram255_run64_eq : (box36647_10_gram255_run56.bind (run row36647Orientation.signs 8 0x107660757165769465946194957491747654715470838073749280728742706176517451712082a998649254725471547083)) = box36647_10_gram255_run64 := by decide +kernel

private def box36647_10_gram255_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram255_run64.bind (run row36647Orientation.signs 8 0x10766075716576946594619495749174765471547083807374928072874270617651))).map Grid.toRows)
private def box36647_10_gram255_run72 : Option (Grid 11) := box36647_10_gram255_run72Rows.map Grid.ofRows
private theorem box36647_10_gram255_run72_eq : (box36647_10_gram255_run64.bind (run row36647Orientation.signs 8 0x10766075716576946594619495749174765471547083807374928072874270617651)) = box36647_10_gram255_run72 := by decide +kernel

private def box36647_10_gram255_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram255_run72.bind (run row36647Orientation.signs 8 0x107660757165769465946194957491747654))).map Grid.toRows)
private def box36647_10_gram255_run80 : Option (Grid 11) := box36647_10_gram255_run80Rows.map Grid.ofRows
private theorem box36647_10_gram255_run80_eq : (box36647_10_gram255_run72.bind (run row36647Orientation.signs 8 0x107660757165769465946194957491747654)) = box36647_10_gram255_run80 := by decide +kernel

private def box36647_10_gram255_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram255_run80.bind (run row36647Orientation.signs 1 0x1076))).map Grid.toRows)
private def box36647_10_gram255_run88 : Option (Grid 11) := box36647_10_gram255_run88Rows.map Grid.ofRows
private theorem box36647_10_gram255_run88_eq : (box36647_10_gram255_run80.bind (run row36647Orientation.signs 1 0x1076)) = box36647_10_gram255_run88 := by decide +kernel

private theorem box36647_10_gram255_run : box36647_10_gram249_right.bind (run row36647Orientation.signs 89 0x107660757165769465946194957491747654715470838073749280728742706176517451712082a99864925472547154708382737492874270617651745180415021712042a67254715421547083827374924072a452605287429254725470838273749287425061804142a681a686a49254825472547492a452605240518541502142a6925472542154a45282a642a681a6749586a4a452954142a68194a96491649154a45242a6a465a165956461543210) = box36647_10_gram255_run88 :=
  run_from_eq row36647Orientation.signs 8 81 0x107660757165769465946194957491747654715470838073749280728742706176517451712082a99864925472547154708382737492874270617651745180415021712042a67254715421547083827374924072a452605287429254725470838273749287425061804142a681a686a49254825472547492a452605240518541502142a6925472542154a45282a642a681a6749586a4a452954142a68194a96491649154a45242a6a465a165956461543210 box36647_10_gram255_run0_eq (run_from_eq row36647Orientation.signs 8 73 0x107660757165769465946194957491747654715470838073749280728742706176517451712082a99864925472547154708382737492874270617651745180415021712042a67254715421547083827374924072a452605287429254725470838273749287425061804142a681a686a49254825472547492a452605240518541502142a6925472542154a45282a642a681a6749586a4a452954142a68194a9649164 box36647_10_gram255_run8_eq (run_from_eq row36647Orientation.signs 8 65 0x107660757165769465946194957491747654715470838073749280728742706176517451712082a99864925472547154708382737492874270617651745180415021712042a67254715421547083827374924072a452605287429254725470838273749287425061804142a681a686a49254825472547492a452605240518541502142a6925472542154a45282a642a681a6 box36647_10_gram255_run16_eq (run_from_eq row36647Orientation.signs 8 57 0x107660757165769465946194957491747654715470838073749280728742706176517451712082a99864925472547154708382737492874270617651745180415021712042a67254715421547083827374924072a452605287429254725470838273749287425061804142a681a686a49254825472547492a4526052405185415021 box36647_10_gram255_run24_eq (run_from_eq row36647Orientation.signs 8 49 0x107660757165769465946194957491747654715470838073749280728742706176517451712082a99864925472547154708382737492874270617651745180415021712042a67254715421547083827374924072a452605287429254725470838273749287425061804142a681a686a49254 box36647_10_gram255_run32_eq (run_from_eq row36647Orientation.signs 8 41 0x107660757165769465946194957491747654715470838073749280728742706176517451712082a99864925472547154708382737492874270617651745180415021712042a67254715421547083827374924072a452605287429254725470838273 box36647_10_gram255_run40_eq (run_from_eq row36647Orientation.signs 8 33 0x107660757165769465946194957491747654715470838073749280728742706176517451712082a99864925472547154708382737492874270617651745180415021712042a6725471542154708382737492 box36647_10_gram255_run48_eq (run_from_eq row36647Orientation.signs 8 25 0x107660757165769465946194957491747654715470838073749280728742706176517451712082a99864925472547154708382737492874270617651745180415021 box36647_10_gram255_run56_eq (run_from_eq row36647Orientation.signs 8 17 0x107660757165769465946194957491747654715470838073749280728742706176517451712082a998649254725471547083 box36647_10_gram255_run64_eq (run_from_eq row36647Orientation.signs 8 9 0x10766075716576946594619495749174765471547083807374928072874270617651 box36647_10_gram255_run72_eq (run_from_eq row36647Orientation.signs 8 1 0x107660757165769465946194957491747654 box36647_10_gram255_run80_eq (box36647_10_gram255_run88_eq)))))))))))

def box36647_10_gram255 : Tree 11 := .close 89 0x107660757165769465946194957491747654715470838073749280728742706176517451712082a99864925472547154708382737492874270617651745180415021712042a67254715421547083827374924072a452605287429254725470838273749287425061804142a681a686a49254825472547492a452605240518541502142a6925472542154a45282a642a681a6749586a4a452954142a68194a96491649154a45242a6a465a165956461543210
private theorem box36647_10_gram255_checked : box36647_10_gram255.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram249_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram255_run (by decide +kernel)

def box36647_10_gram249 : Tree 11 := .split 11 0x31203210312021546152425121656194915442659564 4 6 (-186420925855644) box36647_10_gram250 box36647_10_gram255
private theorem box36647_10_gram249_checked : box36647_10_gram249.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram241_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram249_run box36647_10_gram249_left_eq box36647_10_gram249_right_eq box36647_10_gram250_checked box36647_10_gram255_checked

def box36647_10_gram241 : Tree 11 := .split 7 0x42a6615221a661949154a2659564 4 5 (36117040247763) box36647_10_gram242 box36647_10_gram249
theorem box36647_10_gram241_checked : box36647_10_gram241.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram240_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram241_run box36647_10_gram241_left_eq box36647_10_gram241_right_eq box36647_10_gram242_checked box36647_10_gram249_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
