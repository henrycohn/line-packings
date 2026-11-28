module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_10_gram906_run : box17503_10_gram905_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram905_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram905_left

private def box17503_10_gram906_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram905_left 0 0 8 10 (-111268983051704) false).map Grid.toRows)
private def box17503_10_gram906_left : Option (Grid 11) := box17503_10_gram906_leftRows.map Grid.ofRows
private theorem box17503_10_gram906_left_eq : splitChild? row17503Orientation.signs box17503_10_gram905_left 0 0 8 10 (-111268983051704) false = box17503_10_gram906_left := by decide +kernel

private def box17503_10_gram906_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram905_left 0 0 8 10 (-111268983051704) true).map Grid.toRows)
private def box17503_10_gram906_right : Option (Grid 11) := box17503_10_gram906_rightRows.map Grid.ofRows
private theorem box17503_10_gram906_right_eq : splitChild? row17503Orientation.signs box17503_10_gram905_left 0 0 8 10 (-111268983051704) true = box17503_10_gram906_right := by decide +kernel

private def box17503_10_gram907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram906_left.bind (run row17503Orientation.signs 3 0x9031938191a8))).map Grid.toRows)
private def box17503_10_gram907_run0 : Option (Grid 11) := box17503_10_gram907_run0Rows.map Grid.ofRows
private theorem box17503_10_gram907_run0_eq : (box17503_10_gram906_left.bind (run row17503Orientation.signs 3 0x9031938191a8)) = box17503_10_gram907_run0 := by decide +kernel

private theorem box17503_10_gram907_run : box17503_10_gram906_left.bind (run row17503Orientation.signs 3 0x9031938191a8) = box17503_10_gram907_run0 :=
  box17503_10_gram907_run0_eq

private def box17503_10_gram907_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram907_run0 0 0 1 10 (111268983051703) false).map Grid.toRows)
private def box17503_10_gram907_left : Option (Grid 11) := box17503_10_gram907_leftRows.map Grid.ofRows
private theorem box17503_10_gram907_left_eq : splitChild? row17503Orientation.signs box17503_10_gram907_run0 0 0 1 10 (111268983051703) false = box17503_10_gram907_left := by decide +kernel

private def box17503_10_gram907_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram907_run0 0 0 1 10 (111268983051703) true).map Grid.toRows)
private def box17503_10_gram907_right : Option (Grid 11) := box17503_10_gram907_rightRows.map Grid.ofRows
private theorem box17503_10_gram907_right_eq : splitChild? row17503Orientation.signs box17503_10_gram907_run0 0 0 1 10 (111268983051703) true = box17503_10_gram907_right := by decide +kernel

private def box17503_10_gram908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram907_left.bind (run row17503Orientation.signs 3 0xa031a381a941))).map Grid.toRows)
private def box17503_10_gram908_run0 : Option (Grid 11) := box17503_10_gram908_run0Rows.map Grid.ofRows
private theorem box17503_10_gram908_run0_eq : (box17503_10_gram907_left.bind (run row17503Orientation.signs 3 0xa031a381a941)) = box17503_10_gram908_run0 := by decide +kernel

private theorem box17503_10_gram908_run : box17503_10_gram907_left.bind (run row17503Orientation.signs 3 0xa031a381a941) = box17503_10_gram908_run0 :=
  box17503_10_gram908_run0_eq

private def box17503_10_gram908_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram908_run0 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram908_left : Option (Grid 11) := box17503_10_gram908_leftRows.map Grid.ofRows
private theorem box17503_10_gram908_left_eq : splitChild? row17503Orientation.signs box17503_10_gram908_run0 0 0 1 8 (162490318342379) false = box17503_10_gram908_left := by decide +kernel

private def box17503_10_gram908_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram908_run0 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram908_right : Option (Grid 11) := box17503_10_gram908_rightRows.map Grid.ofRows
private theorem box17503_10_gram908_right_eq : splitChild? row17503Orientation.signs box17503_10_gram908_run0 0 0 1 8 (162490318342379) true = box17503_10_gram908_right := by decide +kernel

private def box17503_10_gram909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram908_left.bind (run row17503Orientation.signs 8 0x8094409390a2905292a19381a941927691a272a121a0a28582a097a14381a251a980215051a850a89184908484a190a140a1a0818031))).map Grid.toRows)
private def box17503_10_gram909_run0 : Option (Grid 11) := box17503_10_gram909_run0Rows.map Grid.ofRows
private theorem box17503_10_gram909_run0_eq : (box17503_10_gram908_left.bind (run row17503Orientation.signs 8 0x8094409390a2905292a19381a941927691a272a121a0a28582a097a14381a251a980215051a850a89184908484a190a140a1a0818031)) = box17503_10_gram909_run0 := by decide +kernel

private def box17503_10_gram909_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram909_run0.bind (run row17503Orientation.signs 8 0x8094409390a2905292a19381a941927691a272a121a0a28582a097a14381a251a980215051a8))).map Grid.toRows)
private def box17503_10_gram909_run8 : Option (Grid 11) := box17503_10_gram909_run8Rows.map Grid.ofRows
private theorem box17503_10_gram909_run8_eq : (box17503_10_gram909_run0.bind (run row17503Orientation.signs 8 0x8094409390a2905292a19381a941927691a272a121a0a28582a097a14381a251a980215051a8)) = box17503_10_gram909_run8 := by decide +kernel

private def box17503_10_gram909_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram909_run8.bind (run row17503Orientation.signs 8 0x8094409390a2905292a19381a941927691a272a121a0))).map Grid.toRows)
private def box17503_10_gram909_run16 : Option (Grid 11) := box17503_10_gram909_run16Rows.map Grid.ofRows
private theorem box17503_10_gram909_run16_eq : (box17503_10_gram909_run8.bind (run row17503Orientation.signs 8 0x8094409390a2905292a19381a941927691a272a121a0)) = box17503_10_gram909_run16 := by decide +kernel

private def box17503_10_gram909_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram909_run16.bind (run row17503Orientation.signs 3 0x8094409390a2))).map Grid.toRows)
private def box17503_10_gram909_run24 : Option (Grid 11) := box17503_10_gram909_run24Rows.map Grid.ofRows
private theorem box17503_10_gram909_run24_eq : (box17503_10_gram909_run16.bind (run row17503Orientation.signs 3 0x8094409390a2)) = box17503_10_gram909_run24 := by decide +kernel

private theorem box17503_10_gram909_run : box17503_10_gram908_left.bind (run row17503Orientation.signs 27 0x8094409390a2905292a19381a941927691a272a121a0a28582a097a14381a251a980215051a850a89184908484a190a140a1a0818031) = box17503_10_gram909_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x8094409390a2905292a19381a941927691a272a121a0a28582a097a14381a251a980215051a850a89184908484a190a140a1a0818031 box17503_10_gram909_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x8094409390a2905292a19381a941927691a272a121a0a28582a097a14381a251a980215051a8 box17503_10_gram909_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x8094409390a2905292a19381a941927691a272a121a0 box17503_10_gram909_run16_eq (box17503_10_gram909_run24_eq)))

def box17503_10_gram909 : Tree 11 := .close 27 0x8094409390a2905292a19381a941927691a272a121a0a28582a097a14381a251a980215051a850a89184908484a190a140a1a0818031
private theorem box17503_10_gram909_checked : box17503_10_gram909.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram908_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram909_run (by decide +kernel)

private def box17503_10_gram910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram908_right.bind (run row17503Orientation.signs 8 0x51a85198954397a154a193814381a941a03153a891a851a884a1a3818031))).map Grid.toRows)
private def box17503_10_gram910_run0 : Option (Grid 11) := box17503_10_gram910_run0Rows.map Grid.ofRows
private theorem box17503_10_gram910_run0_eq : (box17503_10_gram908_right.bind (run row17503Orientation.signs 8 0x51a85198954397a154a193814381a941a03153a891a851a884a1a3818031)) = box17503_10_gram910_run0 := by decide +kernel

private def box17503_10_gram910_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram910_run0.bind (run row17503Orientation.signs 7 0x51a85198954397a154a193814381))).map Grid.toRows)
private def box17503_10_gram910_run8 : Option (Grid 11) := box17503_10_gram910_run8Rows.map Grid.ofRows
private theorem box17503_10_gram910_run8_eq : (box17503_10_gram910_run0.bind (run row17503Orientation.signs 7 0x51a85198954397a154a193814381)) = box17503_10_gram910_run8 := by decide +kernel

private theorem box17503_10_gram910_run : box17503_10_gram908_right.bind (run row17503Orientation.signs 15 0x51a85198954397a154a193814381a941a03153a891a851a884a1a3818031) = box17503_10_gram910_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x51a85198954397a154a193814381a941a03153a891a851a884a1a3818031 box17503_10_gram910_run0_eq (box17503_10_gram910_run8_eq)

private def box17503_10_gram910_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram910_run8 0 0 8 10 (-117531644952033) false).map Grid.toRows)
private def box17503_10_gram910_left : Option (Grid 11) := box17503_10_gram910_leftRows.map Grid.ofRows
private theorem box17503_10_gram910_left_eq : splitChild? row17503Orientation.signs box17503_10_gram910_run8 0 0 8 10 (-117531644952033) false = box17503_10_gram910_left := by decide +kernel

private def box17503_10_gram910_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram910_run8 0 0 8 10 (-117531644952033) true).map Grid.toRows)
private def box17503_10_gram910_right : Option (Grid 11) := box17503_10_gram910_rightRows.map Grid.ofRows
private theorem box17503_10_gram910_right_eq : splitChild? row17503Orientation.signs box17503_10_gram910_run8 0 0 8 10 (-117531644952033) true = box17503_10_gram910_right := by decide +kernel

private def box17503_10_gram911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram910_left.bind (run row17503Orientation.signs 8 0x321021766194645391a26592637292a1a251725132512130612032107296927692a1a251725132512130321075a154a143813251a94121a053a891a851a884a1a381a081a251))).map Grid.toRows)
private def box17503_10_gram911_run0 : Option (Grid 11) := box17503_10_gram911_run0Rows.map Grid.ofRows
private theorem box17503_10_gram911_run0_eq : (box17503_10_gram910_left.bind (run row17503Orientation.signs 8 0x321021766194645391a26592637292a1a251725132512130612032107296927692a1a251725132512130321075a154a143813251a94121a053a891a851a884a1a381a081a251)) = box17503_10_gram911_run0 := by decide +kernel

private def box17503_10_gram911_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram911_run0.bind (run row17503Orientation.signs 8 0x321021766194645391a26592637292a1a251725132512130612032107296927692a1a251725132512130321075a154a143813251a941))).map Grid.toRows)
private def box17503_10_gram911_run8 : Option (Grid 11) := box17503_10_gram911_run8Rows.map Grid.ofRows
private theorem box17503_10_gram911_run8_eq : (box17503_10_gram911_run0.bind (run row17503Orientation.signs 8 0x321021766194645391a26592637292a1a251725132512130612032107296927692a1a251725132512130321075a154a143813251a941)) = box17503_10_gram911_run8 := by decide +kernel

private def box17503_10_gram911_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram911_run8.bind (run row17503Orientation.signs 8 0x321021766194645391a26592637292a1a251725132512130612032107296927692a1a2517251))).map Grid.toRows)
private def box17503_10_gram911_run16 : Option (Grid 11) := box17503_10_gram911_run16Rows.map Grid.ofRows
private theorem box17503_10_gram911_run16_eq : (box17503_10_gram911_run8.bind (run row17503Orientation.signs 8 0x321021766194645391a26592637292a1a251725132512130612032107296927692a1a2517251)) = box17503_10_gram911_run16 := by decide +kernel

private def box17503_10_gram911_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram911_run16.bind (run row17503Orientation.signs 8 0x321021766194645391a26592637292a1a25172513251))).map Grid.toRows)
private def box17503_10_gram911_run24 : Option (Grid 11) := box17503_10_gram911_run24Rows.map Grid.ofRows
private theorem box17503_10_gram911_run24_eq : (box17503_10_gram911_run16.bind (run row17503Orientation.signs 8 0x321021766194645391a26592637292a1a25172513251)) = box17503_10_gram911_run24 := by decide +kernel

private def box17503_10_gram911_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram911_run24.bind (run row17503Orientation.signs 3 0x321021766194))).map Grid.toRows)
private def box17503_10_gram911_run32 : Option (Grid 11) := box17503_10_gram911_run32Rows.map Grid.ofRows
private theorem box17503_10_gram911_run32_eq : (box17503_10_gram911_run24.bind (run row17503Orientation.signs 3 0x321021766194)) = box17503_10_gram911_run32 := by decide +kernel

private theorem box17503_10_gram911_run : box17503_10_gram910_left.bind (run row17503Orientation.signs 35 0x321021766194645391a26592637292a1a251725132512130612032107296927692a1a251725132512130321075a154a143813251a94121a053a891a851a884a1a381a081a251) = box17503_10_gram911_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x321021766194645391a26592637292a1a251725132512130612032107296927692a1a251725132512130321075a154a143813251a94121a053a891a851a884a1a381a081a251 box17503_10_gram911_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x321021766194645391a26592637292a1a251725132512130612032107296927692a1a251725132512130321075a154a143813251a941 box17503_10_gram911_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x321021766194645391a26592637292a1a251725132512130612032107296927692a1a2517251 box17503_10_gram911_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x321021766194645391a26592637292a1a25172513251 box17503_10_gram911_run24_eq (box17503_10_gram911_run32_eq))))

def box17503_10_gram911 : Tree 11 := .close 35 0x321021766194645391a26592637292a1a251725132512130612032107296927692a1a251725132512130321075a154a143813251a94121a053a891a851a884a1a381a081a251
private theorem box17503_10_gram911_checked : box17503_10_gram911.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram910_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram911_run (by decide +kernel)

private def box17503_10_gram912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram910_right.bind (run row17503Orientation.signs 8 0x321032a9a397927621766194645391a265926372976292a19381a2517251a9412130612032107296927691a292a1a251725132512130321092767251325121a075a154a1a251a94121a053a891a851a8a381a081a251))).map Grid.toRows)
private def box17503_10_gram912_run0 : Option (Grid 11) := box17503_10_gram912_run0Rows.map Grid.ofRows
private theorem box17503_10_gram912_run0_eq : (box17503_10_gram910_right.bind (run row17503Orientation.signs 8 0x321032a9a397927621766194645391a265926372976292a19381a2517251a9412130612032107296927691a292a1a251725132512130321092767251325121a075a154a1a251a94121a053a891a851a8a381a081a251)) = box17503_10_gram912_run0 := by decide +kernel

private def box17503_10_gram912_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram912_run0.bind (run row17503Orientation.signs 8 0x321032a9a397927621766194645391a265926372976292a19381a2517251a9412130612032107296927691a292a1a251725132512130321092767251325121a075a154a1a251))).map Grid.toRows)
private def box17503_10_gram912_run8 : Option (Grid 11) := box17503_10_gram912_run8Rows.map Grid.ofRows
private theorem box17503_10_gram912_run8_eq : (box17503_10_gram912_run0.bind (run row17503Orientation.signs 8 0x321032a9a397927621766194645391a265926372976292a19381a2517251a9412130612032107296927691a292a1a251725132512130321092767251325121a075a154a1a251)) = box17503_10_gram912_run8 := by decide +kernel

private def box17503_10_gram912_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram912_run8.bind (run row17503Orientation.signs 8 0x321032a9a397927621766194645391a265926372976292a19381a2517251a9412130612032107296927691a292a1a251725132512130))).map Grid.toRows)
private def box17503_10_gram912_run16 : Option (Grid 11) := box17503_10_gram912_run16Rows.map Grid.ofRows
private theorem box17503_10_gram912_run16_eq : (box17503_10_gram912_run8.bind (run row17503Orientation.signs 8 0x321032a9a397927621766194645391a265926372976292a19381a2517251a9412130612032107296927691a292a1a251725132512130)) = box17503_10_gram912_run16 := by decide +kernel

private def box17503_10_gram912_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram912_run16.bind (run row17503Orientation.signs 8 0x321032a9a397927621766194645391a265926372976292a19381a2517251a941213061203210))).map Grid.toRows)
private def box17503_10_gram912_run24 : Option (Grid 11) := box17503_10_gram912_run24Rows.map Grid.ofRows
private theorem box17503_10_gram912_run24_eq : (box17503_10_gram912_run16.bind (run row17503Orientation.signs 8 0x321032a9a397927621766194645391a265926372976292a19381a2517251a941213061203210)) = box17503_10_gram912_run24 := by decide +kernel

private def box17503_10_gram912_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram912_run24.bind (run row17503Orientation.signs 8 0x321032a9a397927621766194645391a2659263729762))).map Grid.toRows)
private def box17503_10_gram912_run32 : Option (Grid 11) := box17503_10_gram912_run32Rows.map Grid.ofRows
private theorem box17503_10_gram912_run32_eq : (box17503_10_gram912_run24.bind (run row17503Orientation.signs 8 0x321032a9a397927621766194645391a2659263729762)) = box17503_10_gram912_run32 := by decide +kernel

private def box17503_10_gram912_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram912_run32.bind (run row17503Orientation.signs 3 0x321032a9a397))).map Grid.toRows)
private def box17503_10_gram912_run40 : Option (Grid 11) := box17503_10_gram912_run40Rows.map Grid.ofRows
private theorem box17503_10_gram912_run40_eq : (box17503_10_gram912_run32.bind (run row17503Orientation.signs 3 0x321032a9a397)) = box17503_10_gram912_run40 := by decide +kernel

private theorem box17503_10_gram912_run : box17503_10_gram910_right.bind (run row17503Orientation.signs 43 0x321032a9a397927621766194645391a265926372976292a19381a2517251a9412130612032107296927691a292a1a251725132512130321092767251325121a075a154a1a251a94121a053a891a851a8a381a081a251) = box17503_10_gram912_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x321032a9a397927621766194645391a265926372976292a19381a2517251a9412130612032107296927691a292a1a251725132512130321092767251325121a075a154a1a251a94121a053a891a851a8a381a081a251 box17503_10_gram912_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x321032a9a397927621766194645391a265926372976292a19381a2517251a9412130612032107296927691a292a1a251725132512130321092767251325121a075a154a1a251 box17503_10_gram912_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x321032a9a397927621766194645391a265926372976292a19381a2517251a9412130612032107296927691a292a1a251725132512130 box17503_10_gram912_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x321032a9a397927621766194645391a265926372976292a19381a2517251a941213061203210 box17503_10_gram912_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a9a397927621766194645391a2659263729762 box17503_10_gram912_run32_eq (box17503_10_gram912_run40_eq)))))

def box17503_10_gram912 : Tree 11 := .close 43 0x321032a9a397927621766194645391a265926372976292a19381a2517251a9412130612032107296927691a292a1a251725132512130321092767251325121a075a154a1a251a94121a053a891a851a8a381a081a251
private theorem box17503_10_gram912_checked : box17503_10_gram912.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram910_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram912_run (by decide +kernel)

def box17503_10_gram910 : Tree 11 := .split 15 0x51a85198954397a154a193814381a941a03153a891a851a884a1a3818031 8 10 (-117531644952033) box17503_10_gram911 box17503_10_gram912
private theorem box17503_10_gram910_checked : box17503_10_gram910.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram908_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram910_run box17503_10_gram910_left_eq box17503_10_gram910_right_eq box17503_10_gram911_checked box17503_10_gram912_checked

def box17503_10_gram908 : Tree 11 := .split 3 0xa031a381a941 1 8 (162490318342379) box17503_10_gram909 box17503_10_gram910
private theorem box17503_10_gram908_checked : box17503_10_gram908.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram907_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram908_run box17503_10_gram908_left_eq box17503_10_gram908_right_eq box17503_10_gram909_checked box17503_10_gram910_checked

private def box17503_10_gram913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram907_right.bind (run row17503Orientation.signs 3 0x903191a891a4))).map Grid.toRows)
private def box17503_10_gram913_run0 : Option (Grid 11) := box17503_10_gram913_run0Rows.map Grid.ofRows
private theorem box17503_10_gram913_run0_eq : (box17503_10_gram907_right.bind (run row17503Orientation.signs 3 0x903191a891a4)) = box17503_10_gram913_run0 := by decide +kernel

private theorem box17503_10_gram913_run : box17503_10_gram907_right.bind (run row17503Orientation.signs 3 0x903191a891a4) = box17503_10_gram913_run0 :=
  box17503_10_gram913_run0_eq

private def box17503_10_gram913_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram913_run0 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram913_left : Option (Grid 11) := box17503_10_gram913_leftRows.map Grid.ofRows
private theorem box17503_10_gram913_left_eq : splitChild? row17503Orientation.signs box17503_10_gram913_run0 0 0 1 8 (162490318342379) false = box17503_10_gram913_left := by decide +kernel

private def box17503_10_gram913_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram913_run0 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram913_right : Option (Grid 11) := box17503_10_gram913_rightRows.map Grid.ofRows
private theorem box17503_10_gram913_right_eq : splitChild? row17503Orientation.signs box17503_10_gram913_run0 0 0 1 8 (162490318342379) true = box17503_10_gram913_right := by decide +kernel

private def box17503_10_gram914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram913_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a25151a85198954354a14381a081a03153a851a8718387a184a1a38193818031))).map Grid.toRows)
private def box17503_10_gram914_run0 : Option (Grid 11) := box17503_10_gram914_run0Rows.map Grid.ofRows
private theorem box17503_10_gram914_run0_eq : (box17503_10_gram913_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a25151a85198954354a14381a081a03153a851a8718387a184a1a38193818031)) = box17503_10_gram914_run0 := by decide +kernel

private def box17503_10_gram914_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram914_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a25151a85198954354a14381a081a031))).map Grid.toRows)
private def box17503_10_gram914_run8 : Option (Grid 11) := box17503_10_gram914_run8Rows.map Grid.ofRows
private theorem box17503_10_gram914_run8_eq : (box17503_10_gram914_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a25151a85198954354a14381a081a031)) = box17503_10_gram914_run8 := by decide +kernel

private def box17503_10_gram914_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram914_run8.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_10_gram914_run16 : Option (Grid 11) := box17503_10_gram914_run16Rows.map Grid.ofRows
private theorem box17503_10_gram914_run16_eq : (box17503_10_gram914_run8.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_10_gram914_run16 := by decide +kernel

private theorem box17503_10_gram914_run : box17503_10_gram913_left.bind (run row17503Orientation.signs 20 0xa28582a0a28582a0a25151a85198954354a14381a081a03153a851a8718387a184a1a38193818031) = box17503_10_gram914_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa28582a0a28582a0a25151a85198954354a14381a081a03153a851a8718387a184a1a38193818031 box17503_10_gram914_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a0a25151a85198954354a14381a081a031 box17503_10_gram914_run8_eq (box17503_10_gram914_run16_eq))

private def box17503_10_gram914_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram914_run16 0 0 1 10 (117531644952031) false).map Grid.toRows)
private def box17503_10_gram914_left : Option (Grid 11) := box17503_10_gram914_leftRows.map Grid.ofRows
private theorem box17503_10_gram914_left_eq : splitChild? row17503Orientation.signs box17503_10_gram914_run16 0 0 1 10 (117531644952031) false = box17503_10_gram914_left := by decide +kernel

private def box17503_10_gram914_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram914_run16 0 0 1 10 (117531644952031) true).map Grid.toRows)
private def box17503_10_gram914_right : Option (Grid 11) := box17503_10_gram914_rightRows.map Grid.ofRows
private theorem box17503_10_gram914_right_eq : splitChild? row17503Orientation.signs box17503_10_gram914_run16 0 0 1 10 (117531644952031) true = box17503_10_gram914_right := by decide +kernel

private def box17503_10_gram915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram914_left.bind (run row17503Orientation.signs 8 0x907390a270a2a09270929762905297a192a170a1a271725121a072969276a2857183a94397a187a175a192a14381a251725182a021a051a850a8908487a375a184a140a1a381a081a251a94121a0))).map Grid.toRows)
private def box17503_10_gram915_run0 : Option (Grid 11) := box17503_10_gram915_run0Rows.map Grid.ofRows
private theorem box17503_10_gram915_run0_eq : (box17503_10_gram914_left.bind (run row17503Orientation.signs 8 0x907390a270a2a09270929762905297a192a170a1a271725121a072969276a2857183a94397a187a175a192a14381a251725182a021a051a850a8908487a375a184a140a1a381a081a251a94121a0)) = box17503_10_gram915_run0 := by decide +kernel

private def box17503_10_gram915_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram915_run0.bind (run row17503Orientation.signs 8 0x907390a270a2a09270929762905297a192a170a1a271725121a072969276a2857183a94397a187a175a192a14381a251725182a021a051a850a8908487a3))).map Grid.toRows)
private def box17503_10_gram915_run8 : Option (Grid 11) := box17503_10_gram915_run8Rows.map Grid.ofRows
private theorem box17503_10_gram915_run8_eq : (box17503_10_gram915_run0.bind (run row17503Orientation.signs 8 0x907390a270a2a09270929762905297a192a170a1a271725121a072969276a2857183a94397a187a175a192a14381a251725182a021a051a850a8908487a3)) = box17503_10_gram915_run8 := by decide +kernel

private def box17503_10_gram915_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram915_run8.bind (run row17503Orientation.signs 8 0x907390a270a2a09270929762905297a192a170a1a271725121a072969276a2857183a94397a187a175a192a14381))).map Grid.toRows)
private def box17503_10_gram915_run16 : Option (Grid 11) := box17503_10_gram915_run16Rows.map Grid.ofRows
private theorem box17503_10_gram915_run16_eq : (box17503_10_gram915_run8.bind (run row17503Orientation.signs 8 0x907390a270a2a09270929762905297a192a170a1a271725121a072969276a2857183a94397a187a175a192a14381)) = box17503_10_gram915_run16 := by decide +kernel

private def box17503_10_gram915_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram915_run16.bind (run row17503Orientation.signs 8 0x907390a270a2a09270929762905297a192a170a1a271725121a072969276))).map Grid.toRows)
private def box17503_10_gram915_run24 : Option (Grid 11) := box17503_10_gram915_run24Rows.map Grid.ofRows
private theorem box17503_10_gram915_run24_eq : (box17503_10_gram915_run16.bind (run row17503Orientation.signs 8 0x907390a270a2a09270929762905297a192a170a1a271725121a072969276)) = box17503_10_gram915_run24 := by decide +kernel

private def box17503_10_gram915_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram915_run24.bind (run row17503Orientation.signs 7 0x907390a270a2a092709297629052))).map Grid.toRows)
private def box17503_10_gram915_run32 : Option (Grid 11) := box17503_10_gram915_run32Rows.map Grid.ofRows
private theorem box17503_10_gram915_run32_eq : (box17503_10_gram915_run24.bind (run row17503Orientation.signs 7 0x907390a270a2a092709297629052)) = box17503_10_gram915_run32 := by decide +kernel

private theorem box17503_10_gram915_run : box17503_10_gram914_left.bind (run row17503Orientation.signs 39 0x907390a270a2a09270929762905297a192a170a1a271725121a072969276a2857183a94397a187a175a192a14381a251725182a021a051a850a8908487a375a184a140a1a381a081a251a94121a0) = box17503_10_gram915_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x907390a270a2a09270929762905297a192a170a1a271725121a072969276a2857183a94397a187a175a192a14381a251725182a021a051a850a8908487a375a184a140a1a381a081a251a94121a0 box17503_10_gram915_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x907390a270a2a09270929762905297a192a170a1a271725121a072969276a2857183a94397a187a175a192a14381a251725182a021a051a850a8908487a3 box17503_10_gram915_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x907390a270a2a09270929762905297a192a170a1a271725121a072969276a2857183a94397a187a175a192a14381 box17503_10_gram915_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x907390a270a2a09270929762905297a192a170a1a271725121a072969276 box17503_10_gram915_run24_eq (box17503_10_gram915_run32_eq))))

def box17503_10_gram915 : Tree 11 := .close 39 0x907390a270a2a09270929762905297a192a170a1a271725121a072969276a2857183a94397a187a175a192a14381a251725182a021a051a850a8908487a375a184a140a1a381a081a251a94121a0
private theorem box17503_10_gram915_checked : box17503_10_gram915.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram914_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram915_run (by decide +kernel)

private def box17503_10_gram916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram914_right.bind (run row17503Orientation.signs 8 0xa291a251a92121305120a210321032a921a99276504397a154a193814381a2517251a94121a053a891a851a891a4718387a175a184a140a1a381a081))).map Grid.toRows)
private def box17503_10_gram916_run0 : Option (Grid 11) := box17503_10_gram916_run0Rows.map Grid.ofRows
private theorem box17503_10_gram916_run0_eq : (box17503_10_gram914_right.bind (run row17503Orientation.signs 8 0xa291a251a92121305120a210321032a921a99276504397a154a193814381a2517251a94121a053a891a851a891a4718387a175a184a140a1a381a081)) = box17503_10_gram916_run0 := by decide +kernel

private def box17503_10_gram916_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram916_run0.bind (run row17503Orientation.signs 8 0xa291a251a92121305120a210321032a921a99276504397a154a193814381a2517251a94121a053a891a851a8))).map Grid.toRows)
private def box17503_10_gram916_run8 : Option (Grid 11) := box17503_10_gram916_run8Rows.map Grid.ofRows
private theorem box17503_10_gram916_run8_eq : (box17503_10_gram916_run0.bind (run row17503Orientation.signs 8 0xa291a251a92121305120a210321032a921a99276504397a154a193814381a2517251a94121a053a891a851a8)) = box17503_10_gram916_run8 := by decide +kernel

private def box17503_10_gram916_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram916_run8.bind (run row17503Orientation.signs 8 0xa291a251a92121305120a210321032a921a99276504397a154a19381))).map Grid.toRows)
private def box17503_10_gram916_run16 : Option (Grid 11) := box17503_10_gram916_run16Rows.map Grid.ofRows
private theorem box17503_10_gram916_run16_eq : (box17503_10_gram916_run8.bind (run row17503Orientation.signs 8 0xa291a251a92121305120a210321032a921a99276504397a154a19381)) = box17503_10_gram916_run16 := by decide +kernel

private def box17503_10_gram916_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram916_run16.bind (run row17503Orientation.signs 6 0xa291a251a92121305120a210))).map Grid.toRows)
private def box17503_10_gram916_run24 : Option (Grid 11) := box17503_10_gram916_run24Rows.map Grid.ofRows
private theorem box17503_10_gram916_run24_eq : (box17503_10_gram916_run16.bind (run row17503Orientation.signs 6 0xa291a251a92121305120a210)) = box17503_10_gram916_run24 := by decide +kernel

private theorem box17503_10_gram916_run : box17503_10_gram914_right.bind (run row17503Orientation.signs 30 0xa291a251a92121305120a210321032a921a99276504397a154a193814381a2517251a94121a053a891a851a891a4718387a175a184a140a1a381a081) = box17503_10_gram916_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa291a251a92121305120a210321032a921a99276504397a154a193814381a2517251a94121a053a891a851a891a4718387a175a184a140a1a381a081 box17503_10_gram916_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa291a251a92121305120a210321032a921a99276504397a154a193814381a2517251a94121a053a891a851a8 box17503_10_gram916_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa291a251a92121305120a210321032a921a99276504397a154a19381 box17503_10_gram916_run16_eq (box17503_10_gram916_run24_eq)))

def box17503_10_gram916 : Tree 11 := .close 30 0xa291a251a92121305120a210321032a921a99276504397a154a193814381a2517251a94121a053a891a851a891a4718387a175a184a140a1a381a081
private theorem box17503_10_gram916_checked : box17503_10_gram916.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram914_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram916_run (by decide +kernel)

def box17503_10_gram914 : Tree 11 := .split 20 0xa28582a0a28582a0a25151a85198954354a14381a081a03153a851a8718387a184a1a38193818031 1 10 (117531644952031) box17503_10_gram915 box17503_10_gram916
private theorem box17503_10_gram914_checked : box17503_10_gram914.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram913_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram914_run box17503_10_gram914_left_eq box17503_10_gram914_right_eq box17503_10_gram915_checked box17503_10_gram916_checked

private def box17503_10_gram917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram913_right.bind (run row17503Orientation.signs 8 0x519895a8954354a193814381a94153a891a851a884a1a38184318031))).map Grid.toRows)
private def box17503_10_gram917_run0 : Option (Grid 11) := box17503_10_gram917_run0Rows.map Grid.ofRows
private theorem box17503_10_gram917_run0_eq : (box17503_10_gram913_right.bind (run row17503Orientation.signs 8 0x519895a8954354a193814381a94153a891a851a884a1a38184318031)) = box17503_10_gram917_run0 := by decide +kernel

private def box17503_10_gram917_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram917_run0.bind (run row17503Orientation.signs 6 0x519895a8954354a193814381))).map Grid.toRows)
private def box17503_10_gram917_run8 : Option (Grid 11) := box17503_10_gram917_run8Rows.map Grid.ofRows
private theorem box17503_10_gram917_run8_eq : (box17503_10_gram917_run0.bind (run row17503Orientation.signs 6 0x519895a8954354a193814381)) = box17503_10_gram917_run8 := by decide +kernel

private theorem box17503_10_gram917_run : box17503_10_gram913_right.bind (run row17503Orientation.signs 14 0x519895a8954354a193814381a94153a891a851a884a1a38184318031) = box17503_10_gram917_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x519895a8954354a193814381a94153a891a851a884a1a38184318031 box17503_10_gram917_run0_eq (box17503_10_gram917_run8_eq)

private def box17503_10_gram917_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram917_run8 0 0 1 10 (117531644952031) false).map Grid.toRows)
private def box17503_10_gram917_left : Option (Grid 11) := box17503_10_gram917_leftRows.map Grid.ofRows
private theorem box17503_10_gram917_left_eq : splitChild? row17503Orientation.signs box17503_10_gram917_run8 0 0 1 10 (117531644952031) false = box17503_10_gram917_left := by decide +kernel

private def box17503_10_gram917_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram917_run8 0 0 1 10 (117531644952031) true).map Grid.toRows)
private def box17503_10_gram917_right : Option (Grid 11) := box17503_10_gram917_rightRows.map Grid.ofRows
private theorem box17503_10_gram917_right_eq : splitChild? row17503Orientation.signs box17503_10_gram917_run8 0 0 1 10 (117531644952031) true = box17503_10_gram917_right := by decide +kernel

private def box17503_10_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram917_left.bind (run row17503Orientation.signs 8 0xa04140316194718364a987a1a251a941))).map Grid.toRows)
private def box17503_10_gram918_run0 : Option (Grid 11) := box17503_10_gram918_run0Rows.map Grid.ofRows
private theorem box17503_10_gram918_run0_eq : (box17503_10_gram917_left.bind (run row17503Orientation.signs 8 0xa04140316194718364a987a1a251a941)) = box17503_10_gram918_run0 := by decide +kernel

private theorem box17503_10_gram918_run : box17503_10_gram917_left.bind (run row17503Orientation.signs 8 0xa04140316194718364a987a1a251a941) = box17503_10_gram918_run0 :=
  box17503_10_gram918_run0_eq

private def box17503_10_gram918_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram918_run0 0 0 8 10 (-117531644952033) false).map Grid.toRows)
private def box17503_10_gram918_left : Option (Grid 11) := box17503_10_gram918_leftRows.map Grid.ofRows
private theorem box17503_10_gram918_left_eq : splitChild? row17503Orientation.signs box17503_10_gram918_run0 0 0 8 10 (-117531644952033) false = box17503_10_gram918_left := by decide +kernel

private def box17503_10_gram918_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram918_run0 0 0 8 10 (-117531644952033) true).map Grid.toRows)
private def box17503_10_gram918_right : Option (Grid 11) := box17503_10_gram918_rightRows.map Grid.ofRows
private theorem box17503_10_gram918_right_eq : splitChild? row17503Orientation.signs box17503_10_gram918_run0 0 0 8 10 (-117531644952033) true = box17503_10_gram918_right := by decide +kernel

private def box17503_10_gram919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram918_left.bind (run row17503Orientation.signs 8 0x312021763295619492a1a251725121a06480612095a89276605297a175a193816571a2517251a941a031503121a053a891a861a851a8718387a175a184a1a381a081))).map Grid.toRows)
private def box17503_10_gram919_run0 : Option (Grid 11) := box17503_10_gram919_run0Rows.map Grid.ofRows
private theorem box17503_10_gram919_run0_eq : (box17503_10_gram918_left.bind (run row17503Orientation.signs 8 0x312021763295619492a1a251725121a06480612095a89276605297a175a193816571a2517251a941a031503121a053a891a861a851a8718387a175a184a1a381a081)) = box17503_10_gram919_run0 := by decide +kernel

private def box17503_10_gram919_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram919_run0.bind (run row17503Orientation.signs 8 0x312021763295619492a1a251725121a06480612095a89276605297a175a193816571a2517251a941a031503121a053a891a8))).map Grid.toRows)
private def box17503_10_gram919_run8 : Option (Grid 11) := box17503_10_gram919_run8Rows.map Grid.ofRows
private theorem box17503_10_gram919_run8_eq : (box17503_10_gram919_run0.bind (run row17503Orientation.signs 8 0x312021763295619492a1a251725121a06480612095a89276605297a175a193816571a2517251a941a031503121a053a891a8)) = box17503_10_gram919_run8 := by decide +kernel

private def box17503_10_gram919_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram919_run8.bind (run row17503Orientation.signs 8 0x312021763295619492a1a251725121a06480612095a89276605297a175a193816571))).map Grid.toRows)
private def box17503_10_gram919_run16 : Option (Grid 11) := box17503_10_gram919_run16Rows.map Grid.ofRows
private theorem box17503_10_gram919_run16_eq : (box17503_10_gram919_run8.bind (run row17503Orientation.signs 8 0x312021763295619492a1a251725121a06480612095a89276605297a175a193816571)) = box17503_10_gram919_run16 := by decide +kernel

private def box17503_10_gram919_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram919_run16.bind (run row17503Orientation.signs 8 0x312021763295619492a1a251725121a06480))).map Grid.toRows)
private def box17503_10_gram919_run24 : Option (Grid 11) := box17503_10_gram919_run24Rows.map Grid.ofRows
private theorem box17503_10_gram919_run24_eq : (box17503_10_gram919_run16.bind (run row17503Orientation.signs 8 0x312021763295619492a1a251725121a06480)) = box17503_10_gram919_run24 := by decide +kernel

private def box17503_10_gram919_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram919_run24.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_10_gram919_run32 : Option (Grid 11) := box17503_10_gram919_run32Rows.map Grid.ofRows
private theorem box17503_10_gram919_run32_eq : (box17503_10_gram919_run24.bind (run row17503Orientation.signs 1 0x3120)) = box17503_10_gram919_run32 := by decide +kernel

private theorem box17503_10_gram919_run : box17503_10_gram918_left.bind (run row17503Orientation.signs 33 0x312021763295619492a1a251725121a06480612095a89276605297a175a193816571a2517251a941a031503121a053a891a861a851a8718387a175a184a1a381a081) = box17503_10_gram919_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x312021763295619492a1a251725121a06480612095a89276605297a175a193816571a2517251a941a031503121a053a891a861a851a8718387a175a184a1a381a081 box17503_10_gram919_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x312021763295619492a1a251725121a06480612095a89276605297a175a193816571a2517251a941a031503121a053a891a8 box17503_10_gram919_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x312021763295619492a1a251725121a06480612095a89276605297a175a193816571 box17503_10_gram919_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x312021763295619492a1a251725121a06480 box17503_10_gram919_run24_eq (box17503_10_gram919_run32_eq))))

def box17503_10_gram919 : Tree 11 := .close 33 0x312021763295619492a1a251725121a06480612095a89276605297a175a193816571a2517251a941a031503121a053a891a861a851a8718387a175a184a1a381a081
private theorem box17503_10_gram919_checked : box17503_10_gram919.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram918_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram919_run (by decide +kernel)

private def box17503_10_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram918_right.bind (run row17503Orientation.signs 8 0x312032a921a9927697a1a251725121a051a875a1a081))).map Grid.toRows)
private def box17503_10_gram920_run0 : Option (Grid 11) := box17503_10_gram920_run0Rows.map Grid.ofRows
private theorem box17503_10_gram920_run0_eq : (box17503_10_gram918_right.bind (run row17503Orientation.signs 8 0x312032a921a9927697a1a251725121a051a875a1a081)) = box17503_10_gram920_run0 := by decide +kernel

private def box17503_10_gram920_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram920_run0.bind (run row17503Orientation.signs 3 0x312032a921a9))).map Grid.toRows)
private def box17503_10_gram920_run8 : Option (Grid 11) := box17503_10_gram920_run8Rows.map Grid.ofRows
private theorem box17503_10_gram920_run8_eq : (box17503_10_gram920_run0.bind (run row17503Orientation.signs 3 0x312032a921a9)) = box17503_10_gram920_run8 := by decide +kernel

private theorem box17503_10_gram920_run : box17503_10_gram918_right.bind (run row17503Orientation.signs 11 0x312032a921a9927697a1a251725121a051a875a1a081) = box17503_10_gram920_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x312032a921a9927697a1a251725121a051a875a1a081 box17503_10_gram920_run0_eq (box17503_10_gram920_run8_eq)

def box17503_10_gram920 : Tree 11 := .close 11 0x312032a921a9927697a1a251725121a051a875a1a081
private theorem box17503_10_gram920_checked : box17503_10_gram920.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram918_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram920_run (by decide +kernel)

def box17503_10_gram918 : Tree 11 := .split 8 0xa04140316194718364a987a1a251a941 8 10 (-117531644952033) box17503_10_gram919 box17503_10_gram920
private theorem box17503_10_gram918_checked : box17503_10_gram918.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram917_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram918_run box17503_10_gram918_left_eq box17503_10_gram918_right_eq box17503_10_gram919_checked box17503_10_gram920_checked

private def box17503_10_gram921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram917_right.bind (run row17503Orientation.signs 8 0x806460526571869064806120509890766194605286716571403164a961a96194504397a175a154a170a19081a94164a953a891a851a8519891a4718387a184a140a1a381a081a941))).map Grid.toRows)
private def box17503_10_gram921_run0 : Option (Grid 11) := box17503_10_gram921_run0Rows.map Grid.ofRows
private theorem box17503_10_gram921_run0_eq : (box17503_10_gram917_right.bind (run row17503Orientation.signs 8 0x806460526571869064806120509890766194605286716571403164a961a96194504397a175a154a170a19081a94164a953a891a851a8519891a4718387a184a140a1a381a081a941)) = box17503_10_gram921_run0 := by decide +kernel

private def box17503_10_gram921_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram921_run0.bind (run row17503Orientation.signs 8 0x806460526571869064806120509890766194605286716571403164a961a96194504397a175a154a170a19081a94164a953a891a851a85198))).map Grid.toRows)
private def box17503_10_gram921_run8 : Option (Grid 11) := box17503_10_gram921_run8Rows.map Grid.ofRows
private theorem box17503_10_gram921_run8_eq : (box17503_10_gram921_run0.bind (run row17503Orientation.signs 8 0x806460526571869064806120509890766194605286716571403164a961a96194504397a175a154a170a19081a94164a953a891a851a85198)) = box17503_10_gram921_run8 := by decide +kernel

private def box17503_10_gram921_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram921_run8.bind (run row17503Orientation.signs 8 0x806460526571869064806120509890766194605286716571403164a961a96194504397a175a154a1))).map Grid.toRows)
private def box17503_10_gram921_run16 : Option (Grid 11) := box17503_10_gram921_run16Rows.map Grid.ofRows
private theorem box17503_10_gram921_run16_eq : (box17503_10_gram921_run8.bind (run row17503Orientation.signs 8 0x806460526571869064806120509890766194605286716571403164a961a96194504397a175a154a1)) = box17503_10_gram921_run16 := by decide +kernel

private def box17503_10_gram921_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram921_run16.bind (run row17503Orientation.signs 8 0x806460526571869064806120509890766194605286716571))).map Grid.toRows)
private def box17503_10_gram921_run24 : Option (Grid 11) := box17503_10_gram921_run24Rows.map Grid.ofRows
private theorem box17503_10_gram921_run24_eq : (box17503_10_gram921_run16.bind (run row17503Orientation.signs 8 0x806460526571869064806120509890766194605286716571)) = box17503_10_gram921_run24 := by decide +kernel

private def box17503_10_gram921_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram921_run24.bind (run row17503Orientation.signs 4 0x8064605265718690))).map Grid.toRows)
private def box17503_10_gram921_run32 : Option (Grid 11) := box17503_10_gram921_run32Rows.map Grid.ofRows
private theorem box17503_10_gram921_run32_eq : (box17503_10_gram921_run24.bind (run row17503Orientation.signs 4 0x8064605265718690)) = box17503_10_gram921_run32 := by decide +kernel

private theorem box17503_10_gram921_run : box17503_10_gram917_right.bind (run row17503Orientation.signs 36 0x806460526571869064806120509890766194605286716571403164a961a96194504397a175a154a170a19081a94164a953a891a851a8519891a4718387a184a140a1a381a081a941) = box17503_10_gram921_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x806460526571869064806120509890766194605286716571403164a961a96194504397a175a154a170a19081a94164a953a891a851a8519891a4718387a184a140a1a381a081a941 box17503_10_gram921_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x806460526571869064806120509890766194605286716571403164a961a96194504397a175a154a170a19081a94164a953a891a851a85198 box17503_10_gram921_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x806460526571869064806120509890766194605286716571403164a961a96194504397a175a154a1 box17503_10_gram921_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x806460526571869064806120509890766194605286716571 box17503_10_gram921_run24_eq (box17503_10_gram921_run32_eq))))

def box17503_10_gram921 : Tree 11 := .close 36 0x806460526571869064806120509890766194605286716571403164a961a96194504397a175a154a170a19081a94164a953a891a851a8519891a4718387a184a140a1a381a081a941
private theorem box17503_10_gram921_checked : box17503_10_gram921.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram917_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram921_run (by decide +kernel)

def box17503_10_gram917 : Tree 11 := .split 14 0x519895a8954354a193814381a94153a891a851a884a1a38184318031 1 10 (117531644952031) box17503_10_gram918 box17503_10_gram921
private theorem box17503_10_gram917_checked : box17503_10_gram917.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram913_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram917_run box17503_10_gram917_left_eq box17503_10_gram917_right_eq box17503_10_gram918_checked box17503_10_gram921_checked

def box17503_10_gram913 : Tree 11 := .split 3 0x903191a891a4 1 8 (162490318342379) box17503_10_gram914 box17503_10_gram917
private theorem box17503_10_gram913_checked : box17503_10_gram913.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram907_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram913_run box17503_10_gram913_left_eq box17503_10_gram913_right_eq box17503_10_gram914_checked box17503_10_gram917_checked

def box17503_10_gram907 : Tree 11 := .split 3 0x9031938191a8 1 10 (111268983051703) box17503_10_gram908 box17503_10_gram913
private theorem box17503_10_gram907_checked : box17503_10_gram907.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram906_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram907_run box17503_10_gram907_left_eq box17503_10_gram907_right_eq box17503_10_gram908_checked box17503_10_gram913_checked

private theorem box17503_10_gram922_run : box17503_10_gram906_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram906_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram906_right

private def box17503_10_gram922_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram906_right 0 0 1 10 (111268983051703) false).map Grid.toRows)
private def box17503_10_gram922_left : Option (Grid 11) := box17503_10_gram922_leftRows.map Grid.ofRows
private theorem box17503_10_gram922_left_eq : splitChild? row17503Orientation.signs box17503_10_gram906_right 0 0 1 10 (111268983051703) false = box17503_10_gram922_left := by decide +kernel

private def box17503_10_gram922_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram906_right 0 0 1 10 (111268983051703) true).map Grid.toRows)
private def box17503_10_gram922_right : Option (Grid 11) := box17503_10_gram922_rightRows.map Grid.ofRows
private theorem box17503_10_gram922_right_eq : splitChild? row17503Orientation.signs box17503_10_gram906_right 0 0 1 10 (111268983051703) true = box17503_10_gram922_right := by decide +kernel

private def box17503_10_gram923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram922_left.bind (run row17503Orientation.signs 2 0xa031a381))).map Grid.toRows)
private def box17503_10_gram923_run0 : Option (Grid 11) := box17503_10_gram923_run0Rows.map Grid.ofRows
private theorem box17503_10_gram923_run0_eq : (box17503_10_gram922_left.bind (run row17503Orientation.signs 2 0xa031a381)) = box17503_10_gram923_run0 := by decide +kernel

private theorem box17503_10_gram923_run : box17503_10_gram922_left.bind (run row17503Orientation.signs 2 0xa031a381) = box17503_10_gram923_run0 :=
  box17503_10_gram923_run0_eq

private def box17503_10_gram923_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram923_run0 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram923_left : Option (Grid 11) := box17503_10_gram923_leftRows.map Grid.ofRows
private theorem box17503_10_gram923_left_eq : splitChild? row17503Orientation.signs box17503_10_gram923_run0 0 0 1 8 (162490318342379) false = box17503_10_gram923_left := by decide +kernel

private def box17503_10_gram923_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram923_run0 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram923_right : Option (Grid 11) := box17503_10_gram923_rightRows.map Grid.ofRows
private theorem box17503_10_gram923_right_eq : splitChild? row17503Orientation.signs box17503_10_gram923_run0 0 0 1 8 (162490318342379) true = box17503_10_gram923_right := by decide +kernel

private def box17503_10_gram924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram923_left.bind (run row17503Orientation.signs 8 0x21a772969276a285928597a1725182a0a9809084954375a154a1938143814081a2519031215053a851a850a8918484a1a3819381a0818031))).map Grid.toRows)
private def box17503_10_gram924_run0 : Option (Grid 11) := box17503_10_gram924_run0Rows.map Grid.ofRows
private theorem box17503_10_gram924_run0_eq : (box17503_10_gram923_left.bind (run row17503Orientation.signs 8 0x21a772969276a285928597a1725182a0a9809084954375a154a1938143814081a2519031215053a851a850a8918484a1a3819381a0818031)) = box17503_10_gram924_run0 := by decide +kernel

private def box17503_10_gram924_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram924_run0.bind (run row17503Orientation.signs 8 0x21a772969276a285928597a1725182a0a9809084954375a154a1938143814081a2519031215053a8))).map Grid.toRows)
private def box17503_10_gram924_run8 : Option (Grid 11) := box17503_10_gram924_run8Rows.map Grid.ofRows
private theorem box17503_10_gram924_run8_eq : (box17503_10_gram924_run0.bind (run row17503Orientation.signs 8 0x21a772969276a285928597a1725182a0a9809084954375a154a1938143814081a2519031215053a8)) = box17503_10_gram924_run8 := by decide +kernel

private def box17503_10_gram924_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram924_run8.bind (run row17503Orientation.signs 8 0x21a772969276a285928597a1725182a0a9809084954375a1))).map Grid.toRows)
private def box17503_10_gram924_run16 : Option (Grid 11) := box17503_10_gram924_run16Rows.map Grid.ofRows
private theorem box17503_10_gram924_run16_eq : (box17503_10_gram924_run8.bind (run row17503Orientation.signs 8 0x21a772969276a285928597a1725182a0a9809084954375a1)) = box17503_10_gram924_run16 := by decide +kernel

private def box17503_10_gram924_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram924_run16.bind (run row17503Orientation.signs 4 0x21a772969276a285))).map Grid.toRows)
private def box17503_10_gram924_run24 : Option (Grid 11) := box17503_10_gram924_run24Rows.map Grid.ofRows
private theorem box17503_10_gram924_run24_eq : (box17503_10_gram924_run16.bind (run row17503Orientation.signs 4 0x21a772969276a285)) = box17503_10_gram924_run24 := by decide +kernel

private theorem box17503_10_gram924_run : box17503_10_gram923_left.bind (run row17503Orientation.signs 28 0x21a772969276a285928597a1725182a0a9809084954375a154a1938143814081a2519031215053a851a850a8918484a1a3819381a0818031) = box17503_10_gram924_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x21a772969276a285928597a1725182a0a9809084954375a154a1938143814081a2519031215053a851a850a8918484a1a3819381a0818031 box17503_10_gram924_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x21a772969276a285928597a1725182a0a9809084954375a154a1938143814081a2519031215053a8 box17503_10_gram924_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x21a772969276a285928597a1725182a0a9809084954375a1 box17503_10_gram924_run16_eq (box17503_10_gram924_run24_eq)))

def box17503_10_gram924 : Tree 11 := .close 28 0x21a772969276a285928597a1725182a0a9809084954375a154a1938143814081a2519031215053a851a850a8918484a1a3819381a0818031
private theorem box17503_10_gram924_checked : box17503_10_gram924.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram923_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram924_run (by decide +kernel)

private def box17503_10_gram925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram923_right.bind (run row17503Orientation.signs 8 0x82a0a28582a042a075a1a251a94191a851a8918487a384a140a1a381a0818031))).map Grid.toRows)
private def box17503_10_gram925_run0 : Option (Grid 11) := box17503_10_gram925_run0Rows.map Grid.ofRows
private theorem box17503_10_gram925_run0_eq : (box17503_10_gram923_right.bind (run row17503Orientation.signs 8 0x82a0a28582a042a075a1a251a94191a851a8918487a384a140a1a381a0818031)) = box17503_10_gram925_run0 := by decide +kernel

private def box17503_10_gram925_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram925_run0.bind (run row17503Orientation.signs 8 0x82a0a28582a042a075a1a251a94191a8))).map Grid.toRows)
private def box17503_10_gram925_run8 : Option (Grid 11) := box17503_10_gram925_run8Rows.map Grid.ofRows
private theorem box17503_10_gram925_run8_eq : (box17503_10_gram925_run0.bind (run row17503Orientation.signs 8 0x82a0a28582a042a075a1a251a94191a8)) = box17503_10_gram925_run8 := by decide +kernel

private theorem box17503_10_gram925_run : box17503_10_gram923_right.bind (run row17503Orientation.signs 16 0x82a0a28582a042a075a1a251a94191a851a8918487a384a140a1a381a0818031) = box17503_10_gram925_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x82a0a28582a042a075a1a251a94191a851a8918487a384a140a1a381a0818031 box17503_10_gram925_run0_eq (box17503_10_gram925_run8_eq)

private def box17503_10_gram925_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram925_run8 0 0 8 10 (-105006321151376) false).map Grid.toRows)
private def box17503_10_gram925_left : Option (Grid 11) := box17503_10_gram925_leftRows.map Grid.ofRows
private theorem box17503_10_gram925_left_eq : splitChild? row17503Orientation.signs box17503_10_gram925_run8 0 0 8 10 (-105006321151376) false = box17503_10_gram925_left := by decide +kernel

private def box17503_10_gram925_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram925_run8 0 0 8 10 (-105006321151376) true).map Grid.toRows)
private def box17503_10_gram925_right : Option (Grid 11) := box17503_10_gram925_rightRows.map Grid.ofRows
private theorem box17503_10_gram925_right_eq : splitChild? row17503Orientation.signs box17503_10_gram925_run8 0 0 8 10 (-105006321151376) true = box17503_10_gram925_right := by decide +kernel

private def box17503_10_gram926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram925_left.bind (run row17503Orientation.signs 8 0x542121305120321021a9429882a721a772969276a94397a154a192a19381438172513251a941502121a053a891a851a850a8a285918487a184a1a381a081))).map Grid.toRows)
private def box17503_10_gram926_run0 : Option (Grid 11) := box17503_10_gram926_run0Rows.map Grid.ofRows
private theorem box17503_10_gram926_run0_eq : (box17503_10_gram925_left.bind (run row17503Orientation.signs 8 0x542121305120321021a9429882a721a772969276a94397a154a192a19381438172513251a941502121a053a891a851a850a8a285918487a184a1a381a081)) = box17503_10_gram926_run0 := by decide +kernel

private def box17503_10_gram926_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram926_run0.bind (run row17503Orientation.signs 8 0x542121305120321021a9429882a721a772969276a94397a154a192a19381438172513251a941502121a053a891a8))).map Grid.toRows)
private def box17503_10_gram926_run8 : Option (Grid 11) := box17503_10_gram926_run8Rows.map Grid.ofRows
private theorem box17503_10_gram926_run8_eq : (box17503_10_gram926_run0.bind (run row17503Orientation.signs 8 0x542121305120321021a9429882a721a772969276a94397a154a192a19381438172513251a941502121a053a891a8)) = box17503_10_gram926_run8 := by decide +kernel

private def box17503_10_gram926_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram926_run8.bind (run row17503Orientation.signs 8 0x542121305120321021a9429882a721a772969276a94397a154a192a19381))).map Grid.toRows)
private def box17503_10_gram926_run16 : Option (Grid 11) := box17503_10_gram926_run16Rows.map Grid.ofRows
private theorem box17503_10_gram926_run16_eq : (box17503_10_gram926_run8.bind (run row17503Orientation.signs 8 0x542121305120321021a9429882a721a772969276a94397a154a192a19381)) = box17503_10_gram926_run16 := by decide +kernel

private def box17503_10_gram926_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram926_run16.bind (run row17503Orientation.signs 7 0x542121305120321021a9429882a7))).map Grid.toRows)
private def box17503_10_gram926_run24 : Option (Grid 11) := box17503_10_gram926_run24Rows.map Grid.ofRows
private theorem box17503_10_gram926_run24_eq : (box17503_10_gram926_run16.bind (run row17503Orientation.signs 7 0x542121305120321021a9429882a7)) = box17503_10_gram926_run24 := by decide +kernel

private theorem box17503_10_gram926_run : box17503_10_gram925_left.bind (run row17503Orientation.signs 31 0x542121305120321021a9429882a721a772969276a94397a154a192a19381438172513251a941502121a053a891a851a850a8a285918487a184a1a381a081) = box17503_10_gram926_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x542121305120321021a9429882a721a772969276a94397a154a192a19381438172513251a941502121a053a891a851a850a8a285918487a184a1a381a081 box17503_10_gram926_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x542121305120321021a9429882a721a772969276a94397a154a192a19381438172513251a941502121a053a891a8 box17503_10_gram926_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x542121305120321021a9429882a721a772969276a94397a154a192a19381 box17503_10_gram926_run16_eq (box17503_10_gram926_run24_eq)))

def box17503_10_gram926 : Tree 11 := .close 31 0x542121305120321021a9429882a721a772969276a94397a154a192a19381438172513251a941502121a053a891a851a850a8a285918487a184a1a381a081
private theorem box17503_10_gram926_checked : box17503_10_gram926.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram925_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram926_run (by decide +kernel)

private def box17503_10_gram927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram925_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a1725182a021a091a851a8a285918484a1a08182a0))).map Grid.toRows)
private def box17503_10_gram927_run0 : Option (Grid 11) := box17503_10_gram927_run0Rows.map Grid.ofRows
private theorem box17503_10_gram927_run0_eq : (box17503_10_gram925_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a1725182a021a091a851a8a285918484a1a08182a0)) = box17503_10_gram927_run0 := by decide +kernel

private def box17503_10_gram927_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram927_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a1725182a0))).map Grid.toRows)
private def box17503_10_gram927_run8 : Option (Grid 11) := box17503_10_gram927_run8Rows.map Grid.ofRows
private theorem box17503_10_gram927_run8_eq : (box17503_10_gram927_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a1725182a0)) = box17503_10_gram927_run8 := by decide +kernel

private def box17503_10_gram927_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram927_run8.bind (run row17503Orientation.signs 2 0x21a72197))).map Grid.toRows)
private def box17503_10_gram927_run16 : Option (Grid 11) := box17503_10_gram927_run16Rows.map Grid.ofRows
private theorem box17503_10_gram927_run16_eq : (box17503_10_gram927_run8.bind (run row17503Orientation.signs 2 0x21a72197)) = box17503_10_gram927_run16 := by decide +kernel

private theorem box17503_10_gram927_run : box17503_10_gram925_right.bind (run row17503Orientation.signs 18 0x21a7219772969276a285976297a192a1725182a021a091a851a8a285918484a1a08182a0) = box17503_10_gram927_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x21a7219772969276a285976297a192a1725182a021a091a851a8a285918484a1a08182a0 box17503_10_gram927_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x21a7219772969276a285976297a192a1725182a0 box17503_10_gram927_run8_eq (box17503_10_gram927_run16_eq))

def box17503_10_gram927 : Tree 11 := .close 18 0x21a7219772969276a285976297a192a1725182a021a091a851a8a285918484a1a08182a0
private theorem box17503_10_gram927_checked : box17503_10_gram927.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram925_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram927_run (by decide +kernel)

def box17503_10_gram925 : Tree 11 := .split 16 0x82a0a28582a042a075a1a251a94191a851a8918487a384a140a1a381a0818031 8 10 (-105006321151376) box17503_10_gram926 box17503_10_gram927
private theorem box17503_10_gram925_checked : box17503_10_gram925.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram923_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram925_run box17503_10_gram925_left_eq box17503_10_gram925_right_eq box17503_10_gram926_checked box17503_10_gram927_checked

def box17503_10_gram923 : Tree 11 := .split 2 0xa031a381 1 8 (162490318342379) box17503_10_gram924 box17503_10_gram925
private theorem box17503_10_gram923_checked : box17503_10_gram923.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram922_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram923_run box17503_10_gram923_left_eq box17503_10_gram923_right_eq box17503_10_gram924_checked box17503_10_gram925_checked

private def box17503_10_gram928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram922_right.bind (run row17503Orientation.signs 8 0x903175a154a19381a94175a891a851a891a451a487a1))).map Grid.toRows)
private def box17503_10_gram928_run0 : Option (Grid 11) := box17503_10_gram928_run0Rows.map Grid.ofRows
private theorem box17503_10_gram928_run0_eq : (box17503_10_gram922_right.bind (run row17503Orientation.signs 8 0x903175a154a19381a94175a891a851a891a451a487a1)) = box17503_10_gram928_run0 := by decide +kernel

private def box17503_10_gram928_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram928_run0.bind (run row17503Orientation.signs 3 0x903175a154a1))).map Grid.toRows)
private def box17503_10_gram928_run8 : Option (Grid 11) := box17503_10_gram928_run8Rows.map Grid.ofRows
private theorem box17503_10_gram928_run8_eq : (box17503_10_gram928_run0.bind (run row17503Orientation.signs 3 0x903175a154a1)) = box17503_10_gram928_run8 := by decide +kernel

private theorem box17503_10_gram928_run : box17503_10_gram922_right.bind (run row17503Orientation.signs 11 0x903175a154a19381a94175a891a851a891a451a487a1) = box17503_10_gram928_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x903175a154a19381a94175a891a851a891a451a487a1 box17503_10_gram928_run0_eq (box17503_10_gram928_run8_eq)

private def box17503_10_gram928_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram928_run8 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram928_left : Option (Grid 11) := box17503_10_gram928_leftRows.map Grid.ofRows
private theorem box17503_10_gram928_left_eq : splitChild? row17503Orientation.signs box17503_10_gram928_run8 0 0 1 8 (162490318342379) false = box17503_10_gram928_left := by decide +kernel

private def box17503_10_gram928_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram928_run8 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram928_right : Option (Grid 11) := box17503_10_gram928_rightRows.map Grid.ofRows
private theorem box17503_10_gram928_right_eq : splitChild? row17503Orientation.signs box17503_10_gram928_run8 0 0 1 8 (162490318342379) true = box17503_10_gram928_right := by decide +kernel

private def box17503_10_gram929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram928_left.bind (run row17503Orientation.signs 8 0xa04240a1a0414210409890a2905292a1a9419180a28591a2905292a182a042a021a0a28582a0a943954343819081a251215053a851a850a884a190a1a3819381a0818031))).map Grid.toRows)
private def box17503_10_gram929_run0 : Option (Grid 11) := box17503_10_gram929_run0Rows.map Grid.ofRows
private theorem box17503_10_gram929_run0_eq : (box17503_10_gram928_left.bind (run row17503Orientation.signs 8 0xa04240a1a0414210409890a2905292a1a9419180a28591a2905292a182a042a021a0a28582a0a943954343819081a251215053a851a850a884a190a1a3819381a0818031)) = box17503_10_gram929_run0 := by decide +kernel

private def box17503_10_gram929_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram929_run0.bind (run row17503Orientation.signs 8 0xa04240a1a0414210409890a2905292a1a9419180a28591a2905292a182a042a021a0a28582a0a943954343819081a251215053a8))).map Grid.toRows)
private def box17503_10_gram929_run8 : Option (Grid 11) := box17503_10_gram929_run8Rows.map Grid.ofRows
private theorem box17503_10_gram929_run8_eq : (box17503_10_gram929_run0.bind (run row17503Orientation.signs 8 0xa04240a1a0414210409890a2905292a1a9419180a28591a2905292a182a042a021a0a28582a0a943954343819081a251215053a8)) = box17503_10_gram929_run8 := by decide +kernel

private def box17503_10_gram929_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram929_run8.bind (run row17503Orientation.signs 8 0xa04240a1a0414210409890a2905292a1a9419180a28591a2905292a182a042a021a0a285))).map Grid.toRows)
private def box17503_10_gram929_run16 : Option (Grid 11) := box17503_10_gram929_run16Rows.map Grid.ofRows
private theorem box17503_10_gram929_run16_eq : (box17503_10_gram929_run8.bind (run row17503Orientation.signs 8 0xa04240a1a0414210409890a2905292a1a9419180a28591a2905292a182a042a021a0a285)) = box17503_10_gram929_run16 := by decide +kernel

private def box17503_10_gram929_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram929_run16.bind (run row17503Orientation.signs 8 0xa04240a1a0414210409890a2905292a1a9419180))).map Grid.toRows)
private def box17503_10_gram929_run24 : Option (Grid 11) := box17503_10_gram929_run24Rows.map Grid.ofRows
private theorem box17503_10_gram929_run24_eq : (box17503_10_gram929_run16.bind (run row17503Orientation.signs 8 0xa04240a1a0414210409890a2905292a1a9419180)) = box17503_10_gram929_run24 := by decide +kernel

private def box17503_10_gram929_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram929_run24.bind (run row17503Orientation.signs 2 0xa04240a1))).map Grid.toRows)
private def box17503_10_gram929_run32 : Option (Grid 11) := box17503_10_gram929_run32Rows.map Grid.ofRows
private theorem box17503_10_gram929_run32_eq : (box17503_10_gram929_run24.bind (run row17503Orientation.signs 2 0xa04240a1)) = box17503_10_gram929_run32 := by decide +kernel

private theorem box17503_10_gram929_run : box17503_10_gram928_left.bind (run row17503Orientation.signs 34 0xa04240a1a0414210409890a2905292a1a9419180a28591a2905292a182a042a021a0a28582a0a943954343819081a251215053a851a850a884a190a1a3819381a0818031) = box17503_10_gram929_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa04240a1a0414210409890a2905292a1a9419180a28591a2905292a182a042a021a0a28582a0a943954343819081a251215053a851a850a884a190a1a3819381a0818031 box17503_10_gram929_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa04240a1a0414210409890a2905292a1a9419180a28591a2905292a182a042a021a0a28582a0a943954343819081a251215053a8 box17503_10_gram929_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa04240a1a0414210409890a2905292a1a9419180a28591a2905292a182a042a021a0a285 box17503_10_gram929_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa04240a1a0414210409890a2905292a1a9419180 box17503_10_gram929_run24_eq (box17503_10_gram929_run32_eq))))

def box17503_10_gram929 : Tree 11 := .close 34 0xa04240a1a0414210409890a2905292a1a9419180a28591a2905292a182a042a021a0a28582a0a943954343819081a251215053a851a850a884a190a1a3819381a0818031
private theorem box17503_10_gram929_checked : box17503_10_gram929.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram928_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram929_run (by decide +kernel)

private def box17503_10_gram930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram928_right.bind (run row17503Orientation.signs 6 0x9381745191a851a8a3818031))).map Grid.toRows)
private def box17503_10_gram930_run0 : Option (Grid 11) := box17503_10_gram930_run0Rows.map Grid.ofRows
private theorem box17503_10_gram930_run0_eq : (box17503_10_gram928_right.bind (run row17503Orientation.signs 6 0x9381745191a851a8a3818031)) = box17503_10_gram930_run0 := by decide +kernel

private theorem box17503_10_gram930_run : box17503_10_gram928_right.bind (run row17503Orientation.signs 6 0x9381745191a851a8a3818031) = box17503_10_gram930_run0 :=
  box17503_10_gram930_run0_eq

private def box17503_10_gram930_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram930_run0 0 0 1 10 (117531644952031) false).map Grid.toRows)
private def box17503_10_gram930_left : Option (Grid 11) := box17503_10_gram930_leftRows.map Grid.ofRows
private theorem box17503_10_gram930_left_eq : splitChild? row17503Orientation.signs box17503_10_gram930_run0 0 0 1 10 (117531644952031) false = box17503_10_gram930_left := by decide +kernel

private def box17503_10_gram930_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram930_run0 0 0 1 10 (117531644952031) true).map Grid.toRows)
private def box17503_10_gram930_right : Option (Grid 11) := box17503_10_gram930_rightRows.map Grid.ofRows
private theorem box17503_10_gram930_right_eq : splitChild? row17503Orientation.signs box17503_10_gram930_run0 0 0 1 10 (117531644952031) true = box17503_10_gram930_right := by decide +kernel

private def box17503_10_gram931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram930_left.bind (run row17503Orientation.signs 8 0x321032a993a8a397217661947183976292a193817251a94121a09180612064977296927687a59762905292a1a2517251752121a07296927692a1a251725121a0a943954387a175a154a14381a25121a053a851a850a8908487a397a184a174a140a1a381a081a251a941a031))).map Grid.toRows)
private def box17503_10_gram931_run0 : Option (Grid 11) := box17503_10_gram931_run0Rows.map Grid.ofRows
private theorem box17503_10_gram931_run0_eq : (box17503_10_gram930_left.bind (run row17503Orientation.signs 8 0x321032a993a8a397217661947183976292a193817251a94121a09180612064977296927687a59762905292a1a2517251752121a07296927692a1a251725121a0a943954387a175a154a14381a25121a053a851a850a8908487a397a184a174a140a1a381a081a251a941a031)) = box17503_10_gram931_run0 := by decide +kernel

private def box17503_10_gram931_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram931_run0.bind (run row17503Orientation.signs 8 0x321032a993a8a397217661947183976292a193817251a94121a09180612064977296927687a59762905292a1a2517251752121a07296927692a1a251725121a0a943954387a175a154a14381a25121a053a851a850a8908487a397a1))).map Grid.toRows)
private def box17503_10_gram931_run8 : Option (Grid 11) := box17503_10_gram931_run8Rows.map Grid.ofRows
private theorem box17503_10_gram931_run8_eq : (box17503_10_gram931_run0.bind (run row17503Orientation.signs 8 0x321032a993a8a397217661947183976292a193817251a94121a09180612064977296927687a59762905292a1a2517251752121a07296927692a1a251725121a0a943954387a175a154a14381a25121a053a851a850a8908487a397a1)) = box17503_10_gram931_run8 := by decide +kernel

private def box17503_10_gram931_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram931_run8.bind (run row17503Orientation.signs 8 0x321032a993a8a397217661947183976292a193817251a94121a09180612064977296927687a59762905292a1a2517251752121a07296927692a1a251725121a0a943954387a175a154a14381))).map Grid.toRows)
private def box17503_10_gram931_run16 : Option (Grid 11) := box17503_10_gram931_run16Rows.map Grid.ofRows
private theorem box17503_10_gram931_run16_eq : (box17503_10_gram931_run8.bind (run row17503Orientation.signs 8 0x321032a993a8a397217661947183976292a193817251a94121a09180612064977296927687a59762905292a1a2517251752121a07296927692a1a251725121a0a943954387a175a154a14381)) = box17503_10_gram931_run16 := by decide +kernel

private def box17503_10_gram931_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram931_run16.bind (run row17503Orientation.signs 8 0x321032a993a8a397217661947183976292a193817251a94121a09180612064977296927687a59762905292a1a2517251752121a07296927692a1a251))).map Grid.toRows)
private def box17503_10_gram931_run24 : Option (Grid 11) := box17503_10_gram931_run24Rows.map Grid.ofRows
private theorem box17503_10_gram931_run24_eq : (box17503_10_gram931_run16.bind (run row17503Orientation.signs 8 0x321032a993a8a397217661947183976292a193817251a94121a09180612064977296927687a59762905292a1a2517251752121a07296927692a1a251)) = box17503_10_gram931_run24 := by decide +kernel

private def box17503_10_gram931_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram931_run24.bind (run row17503Orientation.signs 8 0x321032a993a8a397217661947183976292a193817251a94121a09180612064977296927687a59762905292a1))).map Grid.toRows)
private def box17503_10_gram931_run32 : Option (Grid 11) := box17503_10_gram931_run32Rows.map Grid.ofRows
private theorem box17503_10_gram931_run32_eq : (box17503_10_gram931_run24.bind (run row17503Orientation.signs 8 0x321032a993a8a397217661947183976292a193817251a94121a09180612064977296927687a59762905292a1)) = box17503_10_gram931_run32 := by decide +kernel

private def box17503_10_gram931_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram931_run32.bind (run row17503Orientation.signs 8 0x321032a993a8a397217661947183976292a193817251a94121a09180))).map Grid.toRows)
private def box17503_10_gram931_run40 : Option (Grid 11) := box17503_10_gram931_run40Rows.map Grid.ofRows
private theorem box17503_10_gram931_run40_eq : (box17503_10_gram931_run32.bind (run row17503Orientation.signs 8 0x321032a993a8a397217661947183976292a193817251a94121a09180)) = box17503_10_gram931_run40 := by decide +kernel

private def box17503_10_gram931_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram931_run40.bind (run row17503Orientation.signs 6 0x321032a993a8a39721766194))).map Grid.toRows)
private def box17503_10_gram931_run48 : Option (Grid 11) := box17503_10_gram931_run48Rows.map Grid.ofRows
private theorem box17503_10_gram931_run48_eq : (box17503_10_gram931_run40.bind (run row17503Orientation.signs 6 0x321032a993a8a39721766194)) = box17503_10_gram931_run48 := by decide +kernel

private theorem box17503_10_gram931_run : box17503_10_gram930_left.bind (run row17503Orientation.signs 54 0x321032a993a8a397217661947183976292a193817251a94121a09180612064977296927687a59762905292a1a2517251752121a07296927692a1a251725121a0a943954387a175a154a14381a25121a053a851a850a8908487a397a184a174a140a1a381a081a251a941a031) = box17503_10_gram931_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x321032a993a8a397217661947183976292a193817251a94121a09180612064977296927687a59762905292a1a2517251752121a07296927692a1a251725121a0a943954387a175a154a14381a25121a053a851a850a8908487a397a184a174a140a1a381a081a251a941a031 box17503_10_gram931_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x321032a993a8a397217661947183976292a193817251a94121a09180612064977296927687a59762905292a1a2517251752121a07296927692a1a251725121a0a943954387a175a154a14381a25121a053a851a850a8908487a397a1 box17503_10_gram931_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x321032a993a8a397217661947183976292a193817251a94121a09180612064977296927687a59762905292a1a2517251752121a07296927692a1a251725121a0a943954387a175a154a14381 box17503_10_gram931_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x321032a993a8a397217661947183976292a193817251a94121a09180612064977296927687a59762905292a1a2517251752121a07296927692a1a251 box17503_10_gram931_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x321032a993a8a397217661947183976292a193817251a94121a09180612064977296927687a59762905292a1 box17503_10_gram931_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a993a8a397217661947183976292a193817251a94121a09180 box17503_10_gram931_run40_eq (box17503_10_gram931_run48_eq))))))

def box17503_10_gram931 : Tree 11 := .close 54 0x321032a993a8a397217661947183976292a193817251a94121a09180612064977296927687a59762905292a1a2517251752121a07296927692a1a251725121a0a943954387a175a154a14381a25121a053a851a850a8908487a397a184a174a140a1a381a081a251a941a031
private theorem box17503_10_gram931_checked : box17503_10_gram931.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram930_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram931_run (by decide +kernel)

private def box17503_10_gram932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram930_right.bind (run row17503Orientation.signs 8 0xa25121a075a1a251a94191a851a891a4a081a031))).map Grid.toRows)
private def box17503_10_gram932_run0 : Option (Grid 11) := box17503_10_gram932_run0Rows.map Grid.ofRows
private theorem box17503_10_gram932_run0_eq : (box17503_10_gram930_right.bind (run row17503Orientation.signs 8 0xa25121a075a1a251a94191a851a891a4a081a031)) = box17503_10_gram932_run0 := by decide +kernel

private def box17503_10_gram932_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram932_run0.bind (run row17503Orientation.signs 2 0xa25121a0))).map Grid.toRows)
private def box17503_10_gram932_run8 : Option (Grid 11) := box17503_10_gram932_run8Rows.map Grid.ofRows
private theorem box17503_10_gram932_run8_eq : (box17503_10_gram932_run0.bind (run row17503Orientation.signs 2 0xa25121a0)) = box17503_10_gram932_run8 := by decide +kernel

private theorem box17503_10_gram932_run : box17503_10_gram930_right.bind (run row17503Orientation.signs 10 0xa25121a075a1a251a94191a851a891a4a081a031) = box17503_10_gram932_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa25121a075a1a251a94191a851a891a4a081a031 box17503_10_gram932_run0_eq (box17503_10_gram932_run8_eq)

private def box17503_10_gram932_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram932_run8 0 0 8 10 (-105006321151376) false).map Grid.toRows)
private def box17503_10_gram932_left : Option (Grid 11) := box17503_10_gram932_leftRows.map Grid.ofRows
private theorem box17503_10_gram932_left_eq : splitChild? row17503Orientation.signs box17503_10_gram932_run8 0 0 8 10 (-105006321151376) false = box17503_10_gram932_left := by decide +kernel

private def box17503_10_gram932_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram932_run8 0 0 8 10 (-105006321151376) true).map Grid.toRows)
private def box17503_10_gram932_right : Option (Grid 11) := box17503_10_gram932_rightRows.map Grid.ofRows
private theorem box17503_10_gram932_right_eq : splitChild? row17503Orientation.signs box17503_10_gram932_run8 0 0 8 10 (-105006321151376) true = box17503_10_gram932_right := by decide +kernel

private def box17503_10_gram933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram932_left.bind (run row17503Orientation.signs 8 0xa9212130321032a921a9927697a19381a2517251a94121a091a851a8718387a1a381a081a25121a0))).map Grid.toRows)
private def box17503_10_gram933_run0 : Option (Grid 11) := box17503_10_gram933_run0Rows.map Grid.ofRows
private theorem box17503_10_gram933_run0_eq : (box17503_10_gram932_left.bind (run row17503Orientation.signs 8 0xa9212130321032a921a9927697a19381a2517251a94121a091a851a8718387a1a381a081a25121a0)) = box17503_10_gram933_run0 := by decide +kernel

private def box17503_10_gram933_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram933_run0.bind (run row17503Orientation.signs 8 0xa9212130321032a921a9927697a19381a2517251a94121a0))).map Grid.toRows)
private def box17503_10_gram933_run8 : Option (Grid 11) := box17503_10_gram933_run8Rows.map Grid.ofRows
private theorem box17503_10_gram933_run8_eq : (box17503_10_gram933_run0.bind (run row17503Orientation.signs 8 0xa9212130321032a921a9927697a19381a2517251a94121a0)) = box17503_10_gram933_run8 := by decide +kernel

private def box17503_10_gram933_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram933_run8.bind (run row17503Orientation.signs 4 0xa9212130321032a9))).map Grid.toRows)
private def box17503_10_gram933_run16 : Option (Grid 11) := box17503_10_gram933_run16Rows.map Grid.ofRows
private theorem box17503_10_gram933_run16_eq : (box17503_10_gram933_run8.bind (run row17503Orientation.signs 4 0xa9212130321032a9)) = box17503_10_gram933_run16 := by decide +kernel

private theorem box17503_10_gram933_run : box17503_10_gram932_left.bind (run row17503Orientation.signs 20 0xa9212130321032a921a9927697a19381a2517251a94121a091a851a8718387a1a381a081a25121a0) = box17503_10_gram933_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa9212130321032a921a9927697a19381a2517251a94121a091a851a8718387a1a381a081a25121a0 box17503_10_gram933_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa9212130321032a921a9927697a19381a2517251a94121a0 box17503_10_gram933_run8_eq (box17503_10_gram933_run16_eq))

def box17503_10_gram933 : Tree 11 := .close 20 0xa9212130321032a921a9927697a19381a2517251a94121a091a851a8718387a1a381a081a25121a0
private theorem box17503_10_gram933_checked : box17503_10_gram933.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram932_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram933_run (by decide +kernel)

private def box17503_10_gram934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram932_right.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615292a1a25172513251213032107296a943954375a154a192a14381a251325121a093a853a851a884a1a381a081a25121a0))).map Grid.toRows)
private def box17503_10_gram934_run0 : Option (Grid 11) := box17503_10_gram934_run0Rows.map Grid.ofRows
private theorem box17503_10_gram934_run0_eq : (box17503_10_gram932_right.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615292a1a25172513251213032107296a943954375a154a192a14381a251325121a093a853a851a884a1a381a081a25121a0)) = box17503_10_gram934_run0 := by decide +kernel

private def box17503_10_gram934_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram934_run0.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615292a1a25172513251213032107296a943954375a154a192a14381a251325121a0))).map Grid.toRows)
private def box17503_10_gram934_run8 : Option (Grid 11) := box17503_10_gram934_run8Rows.map Grid.ofRows
private theorem box17503_10_gram934_run8_eq : (box17503_10_gram934_run0.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615292a1a25172513251213032107296a943954375a154a192a14381a251325121a0)) = box17503_10_gram934_run8 := by decide +kernel

private def box17503_10_gram934_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram934_run8.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615292a1a25172513251213032107296a943))).map Grid.toRows)
private def box17503_10_gram934_run16 : Option (Grid 11) := box17503_10_gram934_run16Rows.map Grid.ofRows
private theorem box17503_10_gram934_run16_eq : (box17503_10_gram934_run8.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615292a1a25172513251213032107296a943)) = box17503_10_gram934_run16 := by decide +kernel

private def box17503_10_gram934_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram934_run16.bind (run row17503Orientation.signs 7 0x21766194645391a2659263726152))).map Grid.toRows)
private def box17503_10_gram934_run24 : Option (Grid 11) := box17503_10_gram934_run24Rows.map Grid.ofRows
private theorem box17503_10_gram934_run24_eq : (box17503_10_gram934_run16.bind (run row17503Orientation.signs 7 0x21766194645391a2659263726152)) = box17503_10_gram934_run24 := by decide +kernel

private theorem box17503_10_gram934_run : box17503_10_gram932_right.bind (run row17503Orientation.signs 31 0x21766194645391a265926372615292a1a25172513251213032107296a943954375a154a192a14381a251325121a093a853a851a884a1a381a081a25121a0) = box17503_10_gram934_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x21766194645391a265926372615292a1a25172513251213032107296a943954375a154a192a14381a251325121a093a853a851a884a1a381a081a25121a0 box17503_10_gram934_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x21766194645391a265926372615292a1a25172513251213032107296a943954375a154a192a14381a251325121a0 box17503_10_gram934_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x21766194645391a265926372615292a1a25172513251213032107296a943 box17503_10_gram934_run16_eq (box17503_10_gram934_run24_eq)))

def box17503_10_gram934 : Tree 11 := .close 31 0x21766194645391a265926372615292a1a25172513251213032107296a943954375a154a192a14381a251325121a093a853a851a884a1a381a081a25121a0
private theorem box17503_10_gram934_checked : box17503_10_gram934.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram932_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram934_run (by decide +kernel)

def box17503_10_gram932 : Tree 11 := .split 10 0xa25121a075a1a251a94191a851a891a4a081a031 8 10 (-105006321151376) box17503_10_gram933 box17503_10_gram934
private theorem box17503_10_gram932_checked : box17503_10_gram932.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram930_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram932_run box17503_10_gram932_left_eq box17503_10_gram932_right_eq box17503_10_gram933_checked box17503_10_gram934_checked

def box17503_10_gram930 : Tree 11 := .split 6 0x9381745191a851a8a3818031 1 10 (117531644952031) box17503_10_gram931 box17503_10_gram932
private theorem box17503_10_gram930_checked : box17503_10_gram930.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram928_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram930_run box17503_10_gram930_left_eq box17503_10_gram930_right_eq box17503_10_gram931_checked box17503_10_gram932_checked

def box17503_10_gram928 : Tree 11 := .split 11 0x903175a154a19381a94175a891a851a891a451a487a1 1 8 (162490318342379) box17503_10_gram929 box17503_10_gram930
private theorem box17503_10_gram928_checked : box17503_10_gram928.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram922_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram928_run box17503_10_gram928_left_eq box17503_10_gram928_right_eq box17503_10_gram929_checked box17503_10_gram930_checked

def box17503_10_gram922 : Tree 11 := .split 0 0x0 1 10 (111268983051703) box17503_10_gram923 box17503_10_gram928
private theorem box17503_10_gram922_checked : box17503_10_gram922.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram906_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram922_run box17503_10_gram922_left_eq box17503_10_gram922_right_eq box17503_10_gram923_checked box17503_10_gram928_checked

def box17503_10_gram906 : Tree 11 := .split 0 0x0 8 10 (-111268983051704) box17503_10_gram907 box17503_10_gram922
theorem box17503_10_gram906_checked : box17503_10_gram906.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram905_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram906_run box17503_10_gram906_left_eq box17503_10_gram906_right_eq box17503_10_gram907_checked box17503_10_gram922_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
