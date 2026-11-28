module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_8_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram743_left.bind (run row17503Orientation.signs 6 0x903175a891a851a8a285a081))).map Grid.toRows)
private def box17503_8_gram744_run0 : Option (Grid 11) := box17503_8_gram744_run0Rows.map Grid.ofRows
private theorem box17503_8_gram744_run0_eq : (box17503_8_gram743_left.bind (run row17503Orientation.signs 6 0x903175a891a851a8a285a081)) = box17503_8_gram744_run0 := by decide +kernel

private theorem box17503_8_gram744_run : box17503_8_gram743_left.bind (run row17503Orientation.signs 6 0x903175a891a851a8a285a081) = box17503_8_gram744_run0 :=
  box17503_8_gram744_run0_eq

private def box17503_8_gram744_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram744_run0 0 0 1 10 (109726581454583) false).map Grid.toRows)
private def box17503_8_gram744_left : Option (Grid 11) := box17503_8_gram744_leftRows.map Grid.ofRows
private theorem box17503_8_gram744_left_eq : splitChild? row17503Orientation.signs box17503_8_gram744_run0 0 0 1 10 (109726581454583) false = box17503_8_gram744_left := by decide +kernel

private def box17503_8_gram744_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram744_run0 0 0 1 10 (109726581454583) true).map Grid.toRows)
private def box17503_8_gram744_right : Option (Grid 11) := box17503_8_gram744_rightRows.map Grid.ofRows
private theorem box17503_8_gram744_right_eq : splitChild? row17503Orientation.signs box17503_8_gram744_run0 0 0 1 10 (109726581454583) true = box17503_8_gram744_right := by decide +kernel

private def box17503_8_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram744_left.bind (run row17503Orientation.signs 8 0x90a1a041403153a854a143817451a31051a875a184a154a1a941))).map Grid.toRows)
private def box17503_8_gram745_run0 : Option (Grid 11) := box17503_8_gram745_run0Rows.map Grid.ofRows
private theorem box17503_8_gram745_run0_eq : (box17503_8_gram744_left.bind (run row17503Orientation.signs 8 0x90a1a041403153a854a143817451a31051a875a184a154a1a941)) = box17503_8_gram745_run0 := by decide +kernel

private def box17503_8_gram745_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram745_run0.bind (run row17503Orientation.signs 5 0x90a1a041403153a854a1))).map Grid.toRows)
private def box17503_8_gram745_run8 : Option (Grid 11) := box17503_8_gram745_run8Rows.map Grid.ofRows
private theorem box17503_8_gram745_run8_eq : (box17503_8_gram745_run0.bind (run row17503Orientation.signs 5 0x90a1a041403153a854a1)) = box17503_8_gram745_run8 := by decide +kernel

private theorem box17503_8_gram745_run : box17503_8_gram744_left.bind (run row17503Orientation.signs 13 0x90a1a041403153a854a143817451a31051a875a184a154a1a941) = box17503_8_gram745_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x90a1a041403153a854a143817451a31051a875a184a154a1a941 box17503_8_gram745_run0_eq (box17503_8_gram745_run8_eq)

private def box17503_8_gram745_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram745_run8 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram745_left : Option (Grid 11) := box17503_8_gram745_leftRows.map Grid.ofRows
private theorem box17503_8_gram745_left_eq : splitChild? row17503Orientation.signs box17503_8_gram745_run8 0 0 1 8 (185849149819938) false = box17503_8_gram745_left := by decide +kernel

private def box17503_8_gram745_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram745_run8 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram745_right : Option (Grid 11) := box17503_8_gram745_rightRows.map Grid.ofRows
private theorem box17503_8_gram745_right_eq : splitChild? row17503Orientation.signs box17503_8_gram745_run8 0 0 1 8 (185849149819938) true = box17503_8_gram745_right := by decide +kernel

private def box17503_8_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram745_left.bind (run row17503Orientation.signs 8 0xa25121a0a04140315198438195a8954384a193814381a08190818031))).map Grid.toRows)
private def box17503_8_gram746_run0 : Option (Grid 11) := box17503_8_gram746_run0Rows.map Grid.ofRows
private theorem box17503_8_gram746_run0_eq : (box17503_8_gram745_left.bind (run row17503Orientation.signs 8 0xa25121a0a04140315198438195a8954384a193814381a08190818031)) = box17503_8_gram746_run0 := by decide +kernel

private def box17503_8_gram746_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram746_run0.bind (run row17503Orientation.signs 6 0xa25121a0a041403151984381))).map Grid.toRows)
private def box17503_8_gram746_run8 : Option (Grid 11) := box17503_8_gram746_run8Rows.map Grid.ofRows
private theorem box17503_8_gram746_run8_eq : (box17503_8_gram746_run0.bind (run row17503Orientation.signs 6 0xa25121a0a041403151984381)) = box17503_8_gram746_run8 := by decide +kernel

private theorem box17503_8_gram746_run : box17503_8_gram745_left.bind (run row17503Orientation.signs 14 0xa25121a0a04140315198438195a8954384a193814381a08190818031) = box17503_8_gram746_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa25121a0a04140315198438195a8954384a193814381a08190818031 box17503_8_gram746_run0_eq (box17503_8_gram746_run8_eq)

private def box17503_8_gram746_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram746_run8 0 0 1 10 (103415157306745) false).map Grid.toRows)
private def box17503_8_gram746_left : Option (Grid 11) := box17503_8_gram746_leftRows.map Grid.ofRows
private theorem box17503_8_gram746_left_eq : splitChild? row17503Orientation.signs box17503_8_gram746_run8 0 0 1 10 (103415157306745) false = box17503_8_gram746_left := by decide +kernel

private def box17503_8_gram746_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram746_run8 0 0 1 10 (103415157306745) true).map Grid.toRows)
private def box17503_8_gram746_right : Option (Grid 11) := box17503_8_gram746_rightRows.map Grid.ofRows
private theorem box17503_8_gram746_right_eq : splitChild? row17503Orientation.signs box17503_8_gram746_run8 0 0 1 10 (103415157306745) true = box17503_8_gram746_right := by decide +kernel

private def box17503_8_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram746_left.bind (run row17503Orientation.signs 8 0xa9329381a2513251a941918021305120321021a9509892763295905292a1a251725121a09276504375a1a251725121a095a853a851a871a497a175a174a1a381a081a251a941a04121a0))).map Grid.toRows)
private def box17503_8_gram747_run0 : Option (Grid 11) := box17503_8_gram747_run0Rows.map Grid.ofRows
private theorem box17503_8_gram747_run0_eq : (box17503_8_gram746_left.bind (run row17503Orientation.signs 8 0xa9329381a2513251a941918021305120321021a9509892763295905292a1a251725121a09276504375a1a251725121a095a853a851a871a497a175a174a1a381a081a251a941a04121a0)) = box17503_8_gram747_run0 := by decide +kernel

private def box17503_8_gram747_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram747_run0.bind (run row17503Orientation.signs 8 0xa9329381a2513251a941918021305120321021a9509892763295905292a1a251725121a09276504375a1a251725121a095a853a851a871a497a1))).map Grid.toRows)
private def box17503_8_gram747_run8 : Option (Grid 11) := box17503_8_gram747_run8Rows.map Grid.ofRows
private theorem box17503_8_gram747_run8_eq : (box17503_8_gram747_run0.bind (run row17503Orientation.signs 8 0xa9329381a2513251a941918021305120321021a9509892763295905292a1a251725121a09276504375a1a251725121a095a853a851a871a497a1)) = box17503_8_gram747_run8 := by decide +kernel

private def box17503_8_gram747_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram747_run8.bind (run row17503Orientation.signs 8 0xa9329381a2513251a941918021305120321021a9509892763295905292a1a251725121a09276504375a1))).map Grid.toRows)
private def box17503_8_gram747_run16 : Option (Grid 11) := box17503_8_gram747_run16Rows.map Grid.ofRows
private theorem box17503_8_gram747_run16_eq : (box17503_8_gram747_run8.bind (run row17503Orientation.signs 8 0xa9329381a2513251a941918021305120321021a9509892763295905292a1a251725121a09276504375a1)) = box17503_8_gram747_run16 := by decide +kernel

private def box17503_8_gram747_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram747_run16.bind (run row17503Orientation.signs 8 0xa9329381a2513251a941918021305120321021a9509892763295))).map Grid.toRows)
private def box17503_8_gram747_run24 : Option (Grid 11) := box17503_8_gram747_run24Rows.map Grid.ofRows
private theorem box17503_8_gram747_run24_eq : (box17503_8_gram747_run16.bind (run row17503Orientation.signs 8 0xa9329381a2513251a941918021305120321021a9509892763295)) = box17503_8_gram747_run24 := by decide +kernel

private def box17503_8_gram747_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram747_run24.bind (run row17503Orientation.signs 5 0xa9329381a2513251a941))).map Grid.toRows)
private def box17503_8_gram747_run32 : Option (Grid 11) := box17503_8_gram747_run32Rows.map Grid.ofRows
private theorem box17503_8_gram747_run32_eq : (box17503_8_gram747_run24.bind (run row17503Orientation.signs 5 0xa9329381a2513251a941)) = box17503_8_gram747_run32 := by decide +kernel

private theorem box17503_8_gram747_run : box17503_8_gram746_left.bind (run row17503Orientation.signs 37 0xa9329381a2513251a941918021305120321021a9509892763295905292a1a251725121a09276504375a1a251725121a095a853a851a871a497a175a174a1a381a081a251a941a04121a0) = box17503_8_gram747_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0xa9329381a2513251a941918021305120321021a9509892763295905292a1a251725121a09276504375a1a251725121a095a853a851a871a497a175a174a1a381a081a251a941a04121a0 box17503_8_gram747_run0_eq (run_from_eq row17503Orientation.signs 8 21 0xa9329381a2513251a941918021305120321021a9509892763295905292a1a251725121a09276504375a1a251725121a095a853a851a871a497a1 box17503_8_gram747_run8_eq (run_from_eq row17503Orientation.signs 8 13 0xa9329381a2513251a941918021305120321021a9509892763295905292a1a251725121a09276504375a1 box17503_8_gram747_run16_eq (run_from_eq row17503Orientation.signs 8 5 0xa9329381a2513251a941918021305120321021a9509892763295 box17503_8_gram747_run24_eq (box17503_8_gram747_run32_eq))))

def box17503_8_gram747 : Tree 11 := .close 37 0xa9329381a2513251a941918021305120321021a9509892763295905292a1a251725121a09276504375a1a251725121a095a853a851a871a497a175a174a1a381a081a251a941a04121a0
private theorem box17503_8_gram747_checked : box17503_8_gram747.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram746_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram747_run (by decide +kernel)

private def box17503_8_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram746_right.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615292a16571a25172512130321072969276325492a1a251725121a053a8427661947251a341a041403121a064a9729697a175a174a154a192a14381a2514251a94121a091a851a8519891a484a1a381a081a25121a0))).map Grid.toRows)
private def box17503_8_gram748_run0 : Option (Grid 11) := box17503_8_gram748_run0Rows.map Grid.ofRows
private theorem box17503_8_gram748_run0_eq : (box17503_8_gram746_right.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615292a16571a25172512130321072969276325492a1a251725121a053a8427661947251a341a041403121a064a9729697a175a174a154a192a14381a2514251a94121a091a851a8519891a484a1a381a081a25121a0)) = box17503_8_gram748_run0 := by decide +kernel

private def box17503_8_gram748_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram748_run0.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615292a16571a25172512130321072969276325492a1a251725121a053a8427661947251a341a041403121a064a9729697a175a174a154a192a14381a2514251a94121a091a8))).map Grid.toRows)
private def box17503_8_gram748_run8 : Option (Grid 11) := box17503_8_gram748_run8Rows.map Grid.ofRows
private theorem box17503_8_gram748_run8_eq : (box17503_8_gram748_run0.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615292a16571a25172512130321072969276325492a1a251725121a053a8427661947251a341a041403121a064a9729697a175a174a154a192a14381a2514251a94121a091a8)) = box17503_8_gram748_run8 := by decide +kernel

private def box17503_8_gram748_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram748_run8.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615292a16571a25172512130321072969276325492a1a251725121a053a8427661947251a341a041403121a064a9729697a175a174a1))).map Grid.toRows)
private def box17503_8_gram748_run16 : Option (Grid 11) := box17503_8_gram748_run16Rows.map Grid.ofRows
private theorem box17503_8_gram748_run16_eq : (box17503_8_gram748_run8.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615292a16571a25172512130321072969276325492a1a251725121a053a8427661947251a341a041403121a064a9729697a175a174a1)) = box17503_8_gram748_run16 := by decide +kernel

private def box17503_8_gram748_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram748_run16.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615292a16571a25172512130321072969276325492a1a251725121a053a8427661947251a341))).map Grid.toRows)
private def box17503_8_gram748_run24 : Option (Grid 11) := box17503_8_gram748_run24Rows.map Grid.ofRows
private theorem box17503_8_gram748_run24_eq : (box17503_8_gram748_run16.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615292a16571a25172512130321072969276325492a1a251725121a053a8427661947251a341)) = box17503_8_gram748_run24 := by decide +kernel

private def box17503_8_gram748_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram748_run24.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615292a16571a25172512130321072969276325492a1))).map Grid.toRows)
private def box17503_8_gram748_run32 : Option (Grid 11) := box17503_8_gram748_run32Rows.map Grid.ofRows
private theorem box17503_8_gram748_run32_eq : (box17503_8_gram748_run24.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615292a16571a25172512130321072969276325492a1)) = box17503_8_gram748_run32 := by decide +kernel

private def box17503_8_gram748_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram748_run32.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615292a16571))).map Grid.toRows)
private def box17503_8_gram748_run40 : Option (Grid 11) := box17503_8_gram748_run40Rows.map Grid.ofRows
private theorem box17503_8_gram748_run40_eq : (box17503_8_gram748_run32.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615292a16571)) = box17503_8_gram748_run40 := by decide +kernel

private def box17503_8_gram748_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram748_run40.bind (run row17503Orientation.signs 1 0x2176))).map Grid.toRows)
private def box17503_8_gram748_run48 : Option (Grid 11) := box17503_8_gram748_run48Rows.map Grid.ofRows
private theorem box17503_8_gram748_run48_eq : (box17503_8_gram748_run40.bind (run row17503Orientation.signs 1 0x2176)) = box17503_8_gram748_run48 := by decide +kernel

private theorem box17503_8_gram748_run : box17503_8_gram746_right.bind (run row17503Orientation.signs 49 0x21766194645391a265926372615292a16571a25172512130321072969276325492a1a251725121a053a8427661947251a341a041403121a064a9729697a175a174a154a192a14381a2514251a94121a091a851a8519891a484a1a381a081a25121a0) = box17503_8_gram748_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x21766194645391a265926372615292a16571a25172512130321072969276325492a1a251725121a053a8427661947251a341a041403121a064a9729697a175a174a154a192a14381a2514251a94121a091a851a8519891a484a1a381a081a25121a0 box17503_8_gram748_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x21766194645391a265926372615292a16571a25172512130321072969276325492a1a251725121a053a8427661947251a341a041403121a064a9729697a175a174a154a192a14381a2514251a94121a091a8 box17503_8_gram748_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x21766194645391a265926372615292a16571a25172512130321072969276325492a1a251725121a053a8427661947251a341a041403121a064a9729697a175a174a1 box17503_8_gram748_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x21766194645391a265926372615292a16571a25172512130321072969276325492a1a251725121a053a8427661947251a341 box17503_8_gram748_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x21766194645391a265926372615292a16571a25172512130321072969276325492a1 box17503_8_gram748_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x21766194645391a265926372615292a16571 box17503_8_gram748_run40_eq (box17503_8_gram748_run48_eq))))))

def box17503_8_gram748 : Tree 11 := .close 49 0x21766194645391a265926372615292a16571a25172512130321072969276325492a1a251725121a053a8427661947251a341a041403121a064a9729697a175a174a154a192a14381a2514251a94121a091a851a8519891a484a1a381a081a25121a0
private theorem box17503_8_gram748_checked : box17503_8_gram748.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram746_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram748_run (by decide +kernel)

def box17503_8_gram746 : Tree 11 := .split 14 0xa25121a0a04140315198438195a8954384a193814381a08190818031 1 10 (103415157306745) box17503_8_gram747 box17503_8_gram748
private theorem box17503_8_gram746_checked : box17503_8_gram746.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram745_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram746_run box17503_8_gram746_left_eq box17503_8_gram746_right_eq box17503_8_gram747_checked box17503_8_gram748_checked

private def box17503_8_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram745_right.bind (run row17503Orientation.signs 8 0x206360436372607263426432703242a16351a25172516521328082302130321032a85198729642969276a285619475a192a1a25172514251a341823140312130321064a995a832a8519882a597a175a14381a251a941a34121a0a21095a891a851989184954384a140a1a38193814381a08184318031))).map Grid.toRows)
private def box17503_8_gram749_run0 : Option (Grid 11) := box17503_8_gram749_run0Rows.map Grid.ofRows
private theorem box17503_8_gram749_run0_eq : (box17503_8_gram745_right.bind (run row17503Orientation.signs 8 0x206360436372607263426432703242a16351a25172516521328082302130321032a85198729642969276a285619475a192a1a25172514251a341823140312130321064a995a832a8519882a597a175a14381a251a941a34121a0a21095a891a851989184954384a140a1a38193814381a08184318031)) = box17503_8_gram749_run0 := by decide +kernel

private def box17503_8_gram749_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram749_run0.bind (run row17503Orientation.signs 8 0x206360436372607263426432703242a16351a25172516521328082302130321032a85198729642969276a285619475a192a1a25172514251a341823140312130321064a995a832a8519882a597a175a14381a251a941a34121a0a21095a891a8519891849543))).map Grid.toRows)
private def box17503_8_gram749_run8 : Option (Grid 11) := box17503_8_gram749_run8Rows.map Grid.ofRows
private theorem box17503_8_gram749_run8_eq : (box17503_8_gram749_run0.bind (run row17503Orientation.signs 8 0x206360436372607263426432703242a16351a25172516521328082302130321032a85198729642969276a285619475a192a1a25172514251a341823140312130321064a995a832a8519882a597a175a14381a251a941a34121a0a21095a891a8519891849543)) = box17503_8_gram749_run8 := by decide +kernel

private def box17503_8_gram749_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram749_run8.bind (run row17503Orientation.signs 8 0x206360436372607263426432703242a16351a25172516521328082302130321032a85198729642969276a285619475a192a1a25172514251a341823140312130321064a995a832a8519882a597a175a14381a251a941))).map Grid.toRows)
private def box17503_8_gram749_run16 : Option (Grid 11) := box17503_8_gram749_run16Rows.map Grid.ofRows
private theorem box17503_8_gram749_run16_eq : (box17503_8_gram749_run8.bind (run row17503Orientation.signs 8 0x206360436372607263426432703242a16351a25172516521328082302130321032a85198729642969276a285619475a192a1a25172514251a341823140312130321064a995a832a8519882a597a175a14381a251a941)) = box17503_8_gram749_run16 := by decide +kernel

private def box17503_8_gram749_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram749_run16.bind (run row17503Orientation.signs 8 0x206360436372607263426432703242a16351a25172516521328082302130321032a85198729642969276a285619475a192a1a25172514251a341823140312130321064a995a8))).map Grid.toRows)
private def box17503_8_gram749_run24 : Option (Grid 11) := box17503_8_gram749_run24Rows.map Grid.ofRows
private theorem box17503_8_gram749_run24_eq : (box17503_8_gram749_run16.bind (run row17503Orientation.signs 8 0x206360436372607263426432703242a16351a25172516521328082302130321032a85198729642969276a285619475a192a1a25172514251a341823140312130321064a995a8)) = box17503_8_gram749_run24 := by decide +kernel

private def box17503_8_gram749_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram749_run24.bind (run row17503Orientation.signs 8 0x206360436372607263426432703242a16351a25172516521328082302130321032a85198729642969276a285619475a192a1a2517251))).map Grid.toRows)
private def box17503_8_gram749_run32 : Option (Grid 11) := box17503_8_gram749_run32Rows.map Grid.ofRows
private theorem box17503_8_gram749_run32_eq : (box17503_8_gram749_run24.bind (run row17503Orientation.signs 8 0x206360436372607263426432703242a16351a25172516521328082302130321032a85198729642969276a285619475a192a1a2517251)) = box17503_8_gram749_run32 := by decide +kernel

private def box17503_8_gram749_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram749_run32.bind (run row17503Orientation.signs 8 0x206360436372607263426432703242a16351a25172516521328082302130321032a851987296))).map Grid.toRows)
private def box17503_8_gram749_run40 : Option (Grid 11) := box17503_8_gram749_run40Rows.map Grid.ofRows
private theorem box17503_8_gram749_run40_eq : (box17503_8_gram749_run32.bind (run row17503Orientation.signs 8 0x206360436372607263426432703242a16351a25172516521328082302130321032a851987296)) = box17503_8_gram749_run40 := by decide +kernel

private def box17503_8_gram749_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram749_run40.bind (run row17503Orientation.signs 8 0x206360436372607263426432703242a16351a2517251))).map Grid.toRows)
private def box17503_8_gram749_run48 : Option (Grid 11) := box17503_8_gram749_run48Rows.map Grid.ofRows
private theorem box17503_8_gram749_run48_eq : (box17503_8_gram749_run40.bind (run row17503Orientation.signs 8 0x206360436372607263426432703242a16351a2517251)) = box17503_8_gram749_run48 := by decide +kernel

private def box17503_8_gram749_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram749_run48.bind (run row17503Orientation.signs 3 0x206360436372))).map Grid.toRows)
private def box17503_8_gram749_run56 : Option (Grid 11) := box17503_8_gram749_run56Rows.map Grid.ofRows
private theorem box17503_8_gram749_run56_eq : (box17503_8_gram749_run48.bind (run row17503Orientation.signs 3 0x206360436372)) = box17503_8_gram749_run56 := by decide +kernel

private theorem box17503_8_gram749_run : box17503_8_gram745_right.bind (run row17503Orientation.signs 59 0x206360436372607263426432703242a16351a25172516521328082302130321032a85198729642969276a285619475a192a1a25172514251a341823140312130321064a995a832a8519882a597a175a14381a251a941a34121a0a21095a891a851989184954384a140a1a38193814381a08184318031) = box17503_8_gram749_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x206360436372607263426432703242a16351a25172516521328082302130321032a85198729642969276a285619475a192a1a25172514251a341823140312130321064a995a832a8519882a597a175a14381a251a941a34121a0a21095a891a851989184954384a140a1a38193814381a08184318031 box17503_8_gram749_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x206360436372607263426432703242a16351a25172516521328082302130321032a85198729642969276a285619475a192a1a25172514251a341823140312130321064a995a832a8519882a597a175a14381a251a941a34121a0a21095a891a8519891849543 box17503_8_gram749_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x206360436372607263426432703242a16351a25172516521328082302130321032a85198729642969276a285619475a192a1a25172514251a341823140312130321064a995a832a8519882a597a175a14381a251a941 box17503_8_gram749_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x206360436372607263426432703242a16351a25172516521328082302130321032a85198729642969276a285619475a192a1a25172514251a341823140312130321064a995a8 box17503_8_gram749_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x206360436372607263426432703242a16351a25172516521328082302130321032a85198729642969276a285619475a192a1a2517251 box17503_8_gram749_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x206360436372607263426432703242a16351a25172516521328082302130321032a851987296 box17503_8_gram749_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x206360436372607263426432703242a16351a2517251 box17503_8_gram749_run48_eq (box17503_8_gram749_run56_eq)))))))

def box17503_8_gram749 : Tree 11 := .close 59 0x206360436372607263426432703242a16351a25172516521328082302130321032a85198729642969276a285619475a192a1a25172514251a341823140312130321064a995a832a8519882a597a175a14381a251a941a34121a0a21095a891a851989184954384a140a1a38193814381a08184318031
private theorem box17503_8_gram749_checked : box17503_8_gram749.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram745_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram749_run (by decide +kernel)

def box17503_8_gram745 : Tree 11 := .split 13 0x90a1a041403153a854a143817451a31051a875a184a154a1a941 1 8 (185849149819938) box17503_8_gram746 box17503_8_gram749
private theorem box17503_8_gram745_checked : box17503_8_gram745.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram744_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram745_run box17503_8_gram745_left_eq box17503_8_gram745_right_eq box17503_8_gram746_checked box17503_8_gram749_checked

private def box17503_8_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram744_right.bind (run row17503Orientation.signs 8 0x75a154a15198619464a995a8954354a190a193814381a94153a891a851a891a484a1))).map Grid.toRows)
private def box17503_8_gram750_run0 : Option (Grid 11) := box17503_8_gram750_run0Rows.map Grid.ofRows
private theorem box17503_8_gram750_run0_eq : (box17503_8_gram744_right.bind (run row17503Orientation.signs 8 0x75a154a15198619464a995a8954354a190a193814381a94153a891a851a891a484a1)) = box17503_8_gram750_run0 := by decide +kernel

private def box17503_8_gram750_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram750_run0.bind (run row17503Orientation.signs 8 0x75a154a15198619464a995a8954354a190a1))).map Grid.toRows)
private def box17503_8_gram750_run8 : Option (Grid 11) := box17503_8_gram750_run8Rows.map Grid.ofRows
private theorem box17503_8_gram750_run8_eq : (box17503_8_gram750_run0.bind (run row17503Orientation.signs 8 0x75a154a15198619464a995a8954354a190a1)) = box17503_8_gram750_run8 := by decide +kernel

private def box17503_8_gram750_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram750_run8.bind (run row17503Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box17503_8_gram750_run16 : Option (Grid 11) := box17503_8_gram750_run16Rows.map Grid.ofRows
private theorem box17503_8_gram750_run16_eq : (box17503_8_gram750_run8.bind (run row17503Orientation.signs 1 0x75a1)) = box17503_8_gram750_run16 := by decide +kernel

private theorem box17503_8_gram750_run : box17503_8_gram744_right.bind (run row17503Orientation.signs 17 0x75a154a15198619464a995a8954354a190a193814381a94153a891a851a891a484a1) = box17503_8_gram750_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x75a154a15198619464a995a8954354a190a193814381a94153a891a851a891a484a1 box17503_8_gram750_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x75a154a15198619464a995a8954354a190a1 box17503_8_gram750_run8_eq (box17503_8_gram750_run16_eq))

private def box17503_8_gram750_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram750_run16 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram750_left : Option (Grid 11) := box17503_8_gram750_leftRows.map Grid.ofRows
private theorem box17503_8_gram750_left_eq : splitChild? row17503Orientation.signs box17503_8_gram750_run16 0 0 1 8 (185849149819938) false = box17503_8_gram750_left := by decide +kernel

private def box17503_8_gram750_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram750_run16 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram750_right : Option (Grid 11) := box17503_8_gram750_rightRows.map Grid.ofRows
private theorem box17503_8_gram750_right_eq : splitChild? row17503Orientation.signs box17503_8_gram750_run16 0 0 1 8 (185849149819938) true = box17503_8_gram750_right := by decide +kernel

private def box17503_8_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram750_left.bind (run row17503Orientation.signs 8 0x5120509821766194806460527251869064802150612050989076605286716571403161205043605297a175a154a170a1438165715031403153a861a85198718387a184a140a1a3814381a08190818031))).map Grid.toRows)
private def box17503_8_gram751_run0 : Option (Grid 11) := box17503_8_gram751_run0Rows.map Grid.ofRows
private theorem box17503_8_gram751_run0_eq : (box17503_8_gram750_left.bind (run row17503Orientation.signs 8 0x5120509821766194806460527251869064802150612050989076605286716571403161205043605297a175a154a170a1438165715031403153a861a85198718387a184a140a1a3814381a08190818031)) = box17503_8_gram751_run0 := by decide +kernel

private def box17503_8_gram751_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram751_run0.bind (run row17503Orientation.signs 8 0x5120509821766194806460527251869064802150612050989076605286716571403161205043605297a175a154a170a1438165715031403153a861a851987183))).map Grid.toRows)
private def box17503_8_gram751_run8 : Option (Grid 11) := box17503_8_gram751_run8Rows.map Grid.ofRows
private theorem box17503_8_gram751_run8_eq : (box17503_8_gram751_run0.bind (run row17503Orientation.signs 8 0x5120509821766194806460527251869064802150612050989076605286716571403161205043605297a175a154a170a1438165715031403153a861a851987183)) = box17503_8_gram751_run8 := by decide +kernel

private def box17503_8_gram751_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram751_run8.bind (run row17503Orientation.signs 8 0x5120509821766194806460527251869064802150612050989076605286716571403161205043605297a175a154a170a1))).map Grid.toRows)
private def box17503_8_gram751_run16 : Option (Grid 11) := box17503_8_gram751_run16Rows.map Grid.ofRows
private theorem box17503_8_gram751_run16_eq : (box17503_8_gram751_run8.bind (run row17503Orientation.signs 8 0x5120509821766194806460527251869064802150612050989076605286716571403161205043605297a175a154a170a1)) = box17503_8_gram751_run16 := by decide +kernel

private def box17503_8_gram751_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram751_run16.bind (run row17503Orientation.signs 8 0x5120509821766194806460527251869064802150612050989076605286716571))).map Grid.toRows)
private def box17503_8_gram751_run24 : Option (Grid 11) := box17503_8_gram751_run24Rows.map Grid.ofRows
private theorem box17503_8_gram751_run24_eq : (box17503_8_gram751_run16.bind (run row17503Orientation.signs 8 0x5120509821766194806460527251869064802150612050989076605286716571)) = box17503_8_gram751_run24 := by decide +kernel

private def box17503_8_gram751_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram751_run24.bind (run row17503Orientation.signs 8 0x51205098217661948064605272518690))).map Grid.toRows)
private def box17503_8_gram751_run32 : Option (Grid 11) := box17503_8_gram751_run32Rows.map Grid.ofRows
private theorem box17503_8_gram751_run32_eq : (box17503_8_gram751_run24.bind (run row17503Orientation.signs 8 0x51205098217661948064605272518690)) = box17503_8_gram751_run32 := by decide +kernel

private theorem box17503_8_gram751_run : box17503_8_gram750_left.bind (run row17503Orientation.signs 40 0x5120509821766194806460527251869064802150612050989076605286716571403161205043605297a175a154a170a1438165715031403153a861a85198718387a184a140a1a3814381a08190818031) = box17503_8_gram751_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x5120509821766194806460527251869064802150612050989076605286716571403161205043605297a175a154a170a1438165715031403153a861a85198718387a184a140a1a3814381a08190818031 box17503_8_gram751_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x5120509821766194806460527251869064802150612050989076605286716571403161205043605297a175a154a170a1438165715031403153a861a851987183 box17503_8_gram751_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x5120509821766194806460527251869064802150612050989076605286716571403161205043605297a175a154a170a1 box17503_8_gram751_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x5120509821766194806460527251869064802150612050989076605286716571 box17503_8_gram751_run24_eq (box17503_8_gram751_run32_eq))))

def box17503_8_gram751 : Tree 11 := .close 40 0x5120509821766194806460527251869064802150612050989076605286716571403161205043605297a175a154a170a1438165715031403153a861a85198718387a184a140a1a3814381a08190818031
private theorem box17503_8_gram751_checked : box17503_8_gram751.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram750_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram751_run (by decide +kernel)

private def box17503_8_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram750_right.bind (run row17503Orientation.signs 8 0x321021a932a882a5a285824342a14351a251a94142a021a0a210421053a891a851a8519884a140a1a381a081))).map Grid.toRows)
private def box17503_8_gram752_run0 : Option (Grid 11) := box17503_8_gram752_run0Rows.map Grid.ofRows
private theorem box17503_8_gram752_run0_eq : (box17503_8_gram750_right.bind (run row17503Orientation.signs 8 0x321021a932a882a5a285824342a14351a251a94142a021a0a210421053a891a851a8519884a140a1a381a081)) = box17503_8_gram752_run0 := by decide +kernel

private def box17503_8_gram752_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram752_run0.bind (run row17503Orientation.signs 8 0x321021a932a882a5a285824342a14351a251a94142a021a0a2104210))).map Grid.toRows)
private def box17503_8_gram752_run8 : Option (Grid 11) := box17503_8_gram752_run8Rows.map Grid.ofRows
private theorem box17503_8_gram752_run8_eq : (box17503_8_gram752_run0.bind (run row17503Orientation.signs 8 0x321021a932a882a5a285824342a14351a251a94142a021a0a2104210)) = box17503_8_gram752_run8 := by decide +kernel

private def box17503_8_gram752_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram752_run8.bind (run row17503Orientation.signs 6 0x321021a932a882a5a2858243))).map Grid.toRows)
private def box17503_8_gram752_run16 : Option (Grid 11) := box17503_8_gram752_run16Rows.map Grid.ofRows
private theorem box17503_8_gram752_run16_eq : (box17503_8_gram752_run8.bind (run row17503Orientation.signs 6 0x321021a932a882a5a2858243)) = box17503_8_gram752_run16 := by decide +kernel

private theorem box17503_8_gram752_run : box17503_8_gram750_right.bind (run row17503Orientation.signs 22 0x321021a932a882a5a285824342a14351a251a94142a021a0a210421053a891a851a8519884a140a1a381a081) = box17503_8_gram752_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x321021a932a882a5a285824342a14351a251a94142a021a0a210421053a891a851a8519884a140a1a381a081 box17503_8_gram752_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x321021a932a882a5a285824342a14351a251a94142a021a0a2104210 box17503_8_gram752_run8_eq (box17503_8_gram752_run16_eq))

def box17503_8_gram752 : Tree 11 := .close 22 0x321021a932a882a5a285824342a14351a251a94142a021a0a210421053a891a851a8519884a140a1a381a081
private theorem box17503_8_gram752_checked : box17503_8_gram752.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram750_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram752_run (by decide +kernel)

def box17503_8_gram750 : Tree 11 := .split 17 0x75a154a15198619464a995a8954354a190a193814381a94153a891a851a891a484a1 1 8 (185849149819938) box17503_8_gram751 box17503_8_gram752
private theorem box17503_8_gram750_checked : box17503_8_gram750.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram744_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram750_run box17503_8_gram750_left_eq box17503_8_gram750_right_eq box17503_8_gram751_checked box17503_8_gram752_checked

def box17503_8_gram744 : Tree 11 := .split 6 0x903175a891a851a8a285a081 1 10 (109726581454583) box17503_8_gram745 box17503_8_gram750
theorem box17503_8_gram744_checked : box17503_8_gram744.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram743_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram744_run box17503_8_gram744_left_eq box17503_8_gram744_right_eq box17503_8_gram745_checked box17503_8_gram750_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
