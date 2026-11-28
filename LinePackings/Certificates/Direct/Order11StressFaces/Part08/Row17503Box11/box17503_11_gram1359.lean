module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_11_gram1359_run : box17503_11_gram1358_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1358_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1358_left

private def box17503_11_gram1359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1358_left 0 0 8 10 (-87089276379344) false).map Grid.toRows)
private def box17503_11_gram1359_left : Option (Grid 11) := box17503_11_gram1359_leftRows.map Grid.ofRows
private theorem box17503_11_gram1359_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1358_left 0 0 8 10 (-87089276379344) false = box17503_11_gram1359_left := by decide +kernel

private def box17503_11_gram1359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1358_left 0 0 8 10 (-87089276379344) true).map Grid.toRows)
private def box17503_11_gram1359_right : Option (Grid 11) := box17503_11_gram1359_rightRows.map Grid.ofRows
private theorem box17503_11_gram1359_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1358_left 0 0 8 10 (-87089276379344) true = box17503_11_gram1359_right := by decide +kernel

private def box17503_11_gram1360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1359_left.bind (run row17503Orientation.signs 4 0x90319381a94191a8))).map Grid.toRows)
private def box17503_11_gram1360_run0 : Option (Grid 11) := box17503_11_gram1360_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1360_run0_eq : (box17503_11_gram1359_left.bind (run row17503Orientation.signs 4 0x90319381a94191a8)) = box17503_11_gram1360_run0 := by decide +kernel

private theorem box17503_11_gram1360_run : box17503_11_gram1359_left.bind (run row17503Orientation.signs 4 0x90319381a94191a8) = box17503_11_gram1360_run0 :=
  box17503_11_gram1360_run0_eq

private def box17503_11_gram1360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1360_run0 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram1360_left : Option (Grid 11) := box17503_11_gram1360_leftRows.map Grid.ofRows
private theorem box17503_11_gram1360_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1360_run0 0 0 1 8 (163049309957412) false = box17503_11_gram1360_left := by decide +kernel

private def box17503_11_gram1360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1360_run0 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram1360_right : Option (Grid 11) := box17503_11_gram1360_rightRows.map Grid.ofRows
private theorem box17503_11_gram1360_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1360_run0 0 0 1 8 (163049309957412) true = box17503_11_gram1360_right := by decide +kernel

private def box17503_11_gram1361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1360_left.bind (run row17503Orientation.signs 8 0x21a0a28582a0a28582a0a943954354a14381a25153a851a850a884a1a3819381a0818031))).map Grid.toRows)
private def box17503_11_gram1361_run0 : Option (Grid 11) := box17503_11_gram1361_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1361_run0_eq : (box17503_11_gram1360_left.bind (run row17503Orientation.signs 8 0x21a0a28582a0a28582a0a943954354a14381a25153a851a850a884a1a3819381a0818031)) = box17503_11_gram1361_run0 := by decide +kernel

private def box17503_11_gram1361_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1361_run0.bind (run row17503Orientation.signs 8 0x21a0a28582a0a28582a0a943954354a14381a251))).map Grid.toRows)
private def box17503_11_gram1361_run8 : Option (Grid 11) := box17503_11_gram1361_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1361_run8_eq : (box17503_11_gram1361_run0.bind (run row17503Orientation.signs 8 0x21a0a28582a0a28582a0a943954354a14381a251)) = box17503_11_gram1361_run8 := by decide +kernel

private def box17503_11_gram1361_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1361_run8.bind (run row17503Orientation.signs 2 0x21a0a285))).map Grid.toRows)
private def box17503_11_gram1361_run16 : Option (Grid 11) := box17503_11_gram1361_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1361_run16_eq : (box17503_11_gram1361_run8.bind (run row17503Orientation.signs 2 0x21a0a285)) = box17503_11_gram1361_run16 := by decide +kernel

private theorem box17503_11_gram1361_run : box17503_11_gram1360_left.bind (run row17503Orientation.signs 18 0x21a0a28582a0a28582a0a943954354a14381a25153a851a850a884a1a3819381a0818031) = box17503_11_gram1361_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x21a0a28582a0a28582a0a943954354a14381a25153a851a850a884a1a3819381a0818031 box17503_11_gram1361_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x21a0a28582a0a28582a0a943954354a14381a251 box17503_11_gram1361_run8_eq (box17503_11_gram1361_run16_eq))

private def box17503_11_gram1361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1361_run16 0 0 1 10 (130756380179380) false).map Grid.toRows)
private def box17503_11_gram1361_left : Option (Grid 11) := box17503_11_gram1361_leftRows.map Grid.ofRows
private theorem box17503_11_gram1361_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1361_run16 0 0 1 10 (130756380179380) false = box17503_11_gram1361_left := by decide +kernel

private def box17503_11_gram1361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1361_run16 0 0 1 10 (130756380179380) true).map Grid.toRows)
private def box17503_11_gram1361_right : Option (Grid 11) := box17503_11_gram1361_rightRows.map Grid.ofRows
private theorem box17503_11_gram1361_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1361_run16 0 0 1 10 (130756380179380) true = box17503_11_gram1361_right := by decide +kernel

private def box17503_11_gram1362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1361_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94191809084905284a192a140a1a08121a0))).map Grid.toRows)
private def box17503_11_gram1362_run0 : Option (Grid 11) := box17503_11_gram1362_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1362_run0_eq : (box17503_11_gram1361_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94191809084905284a192a140a1a08121a0)) = box17503_11_gram1362_run0 := by decide +kernel

private def box17503_11_gram1362_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1362_run0.bind (run row17503Orientation.signs 5 0x809490a2905292a1a941))).map Grid.toRows)
private def box17503_11_gram1362_run8 : Option (Grid 11) := box17503_11_gram1362_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1362_run8_eq : (box17503_11_gram1362_run0.bind (run row17503Orientation.signs 5 0x809490a2905292a1a941)) = box17503_11_gram1362_run8 := by decide +kernel

private theorem box17503_11_gram1362_run : box17503_11_gram1361_left.bind (run row17503Orientation.signs 13 0x809490a2905292a1a94191809084905284a192a140a1a08121a0) = box17503_11_gram1362_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x809490a2905292a1a94191809084905284a192a140a1a08121a0 box17503_11_gram1362_run0_eq (box17503_11_gram1362_run8_eq)

def box17503_11_gram1362 : Tree 11 := .close 13 0x809490a2905292a1a94191809084905284a192a140a1a08121a0
private theorem box17503_11_gram1362_checked : box17503_11_gram1362.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1361_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1362_run (by decide +kernel)

private def box17503_11_gram1363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1361_right.bind (run row17503Orientation.signs 8 0x849090a2905292a1a94121a0918091a49084905284a192a140a1a081))).map Grid.toRows)
private def box17503_11_gram1363_run0 : Option (Grid 11) := box17503_11_gram1363_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1363_run0_eq : (box17503_11_gram1361_right.bind (run row17503Orientation.signs 8 0x849090a2905292a1a94121a0918091a49084905284a192a140a1a081)) = box17503_11_gram1363_run0 := by decide +kernel

private def box17503_11_gram1363_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1363_run0.bind (run row17503Orientation.signs 6 0x849090a2905292a1a94121a0))).map Grid.toRows)
private def box17503_11_gram1363_run8 : Option (Grid 11) := box17503_11_gram1363_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1363_run8_eq : (box17503_11_gram1363_run0.bind (run row17503Orientation.signs 6 0x849090a2905292a1a94121a0)) = box17503_11_gram1363_run8 := by decide +kernel

private theorem box17503_11_gram1363_run : box17503_11_gram1361_right.bind (run row17503Orientation.signs 14 0x849090a2905292a1a94121a0918091a49084905284a192a140a1a081) = box17503_11_gram1363_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x849090a2905292a1a94121a0918091a49084905284a192a140a1a081 box17503_11_gram1363_run0_eq (box17503_11_gram1363_run8_eq)

def box17503_11_gram1363 : Tree 11 := .close 14 0x849090a2905292a1a94121a0918091a49084905284a192a140a1a081
private theorem box17503_11_gram1363_checked : box17503_11_gram1363.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1361_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1363_run (by decide +kernel)

def box17503_11_gram1361 : Tree 11 := .split 18 0x21a0a28582a0a28582a0a943954354a14381a25153a851a850a884a1a3819381a0818031 1 10 (130756380179380) box17503_11_gram1362 box17503_11_gram1363
private theorem box17503_11_gram1361_checked : box17503_11_gram1361.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1360_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1361_run box17503_11_gram1361_left_eq box17503_11_gram1361_right_eq box17503_11_gram1362_checked box17503_11_gram1363_checked

private def box17503_11_gram1364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1360_right.bind (run row17503Orientation.signs 8 0x954354a1438153a851a8a38184318031))).map Grid.toRows)
private def box17503_11_gram1364_run0 : Option (Grid 11) := box17503_11_gram1364_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1364_run0_eq : (box17503_11_gram1360_right.bind (run row17503Orientation.signs 8 0x954354a1438153a851a8a38184318031)) = box17503_11_gram1364_run0 := by decide +kernel

private theorem box17503_11_gram1364_run : box17503_11_gram1360_right.bind (run row17503Orientation.signs 8 0x954354a1438153a851a8a38184318031) = box17503_11_gram1364_run0 :=
  box17503_11_gram1364_run0_eq

private def box17503_11_gram1364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1364_run0 0 0 1 10 (130756380179380) false).map Grid.toRows)
private def box17503_11_gram1364_left : Option (Grid 11) := box17503_11_gram1364_leftRows.map Grid.ofRows
private theorem box17503_11_gram1364_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1364_run0 0 0 1 10 (130756380179380) false = box17503_11_gram1364_left := by decide +kernel

private def box17503_11_gram1364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1364_run0 0 0 1 10 (130756380179380) true).map Grid.toRows)
private def box17503_11_gram1364_right : Option (Grid 11) := box17503_11_gram1364_rightRows.map Grid.ofRows
private theorem box17503_11_gram1364_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1364_run0 0 0 1 10 (130756380179380) true = box17503_11_gram1364_right := by decide +kernel

private def box17503_11_gram1365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1364_left.bind (run row17503Orientation.signs 8 0xa25121a093a8a943a25121a093a8a94375a1438151a887a184a1a381a081a251))).map Grid.toRows)
private def box17503_11_gram1365_run0 : Option (Grid 11) := box17503_11_gram1365_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1365_run0_eq : (box17503_11_gram1364_left.bind (run row17503Orientation.signs 8 0xa25121a093a8a943a25121a093a8a94375a1438151a887a184a1a381a081a251)) = box17503_11_gram1365_run0 := by decide +kernel

private def box17503_11_gram1365_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1365_run0.bind (run row17503Orientation.signs 8 0xa25121a093a8a943a25121a093a8a943))).map Grid.toRows)
private def box17503_11_gram1365_run8 : Option (Grid 11) := box17503_11_gram1365_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1365_run8_eq : (box17503_11_gram1365_run0.bind (run row17503Orientation.signs 8 0xa25121a093a8a943a25121a093a8a943)) = box17503_11_gram1365_run8 := by decide +kernel

private theorem box17503_11_gram1365_run : box17503_11_gram1364_left.bind (run row17503Orientation.signs 16 0xa25121a093a8a943a25121a093a8a94375a1438151a887a184a1a381a081a251) = box17503_11_gram1365_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa25121a093a8a943a25121a093a8a94375a1438151a887a184a1a381a081a251 box17503_11_gram1365_run0_eq (box17503_11_gram1365_run8_eq)

private def box17503_11_gram1365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1365_run8 0 0 8 10 (-93327434065064) false).map Grid.toRows)
private def box17503_11_gram1365_left : Option (Grid 11) := box17503_11_gram1365_leftRows.map Grid.ofRows
private theorem box17503_11_gram1365_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1365_run8 0 0 8 10 (-93327434065064) false = box17503_11_gram1365_left := by decide +kernel

private def box17503_11_gram1365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1365_run8 0 0 8 10 (-93327434065064) true).map Grid.toRows)
private def box17503_11_gram1365_right : Option (Grid 11) := box17503_11_gram1365_rightRows.map Grid.ofRows
private theorem box17503_11_gram1365_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1365_run8 0 0 8 10 (-93327434065064) true = box17503_11_gram1365_right := by decide +kernel

private def box17503_11_gram1366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1365_left.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a94397a1a25172512130321093a87183a94387a175a14381325193a853a851a887a37183a94387a184a1a381))).map Grid.toRows)
private def box17503_11_gram1366_run0 : Option (Grid 11) := box17503_11_gram1366_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1366_run0_eq : (box17503_11_gram1365_left.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a94397a1a25172512130321093a87183a94387a175a14381325193a853a851a887a37183a94387a184a1a381)) = box17503_11_gram1366_run0 := by decide +kernel

private def box17503_11_gram1366_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1366_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a94397a1a25172512130321093a87183a94387a175a14381325193a8))).map Grid.toRows)
private def box17503_11_gram1366_run8 : Option (Grid 11) := box17503_11_gram1366_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1366_run8_eq : (box17503_11_gram1366_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a94397a1a25172512130321093a87183a94387a175a14381325193a8)) = box17503_11_gram1366_run8 := by decide +kernel

private def box17503_11_gram1366_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1366_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a94397a1a251725121303210))).map Grid.toRows)
private def box17503_11_gram1366_run16 : Option (Grid 11) := box17503_11_gram1366_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1366_run16_eq : (box17503_11_gram1366_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a94397a1a251725121303210)) = box17503_11_gram1366_run16 := by decide +kernel

private def box17503_11_gram1366_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1366_run16.bind (run row17503Orientation.signs 3 0x321032a921a9))).map Grid.toRows)
private def box17503_11_gram1366_run24 : Option (Grid 11) := box17503_11_gram1366_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1366_run24_eq : (box17503_11_gram1366_run16.bind (run row17503Orientation.signs 3 0x321032a921a9)) = box17503_11_gram1366_run24 := by decide +kernel

private theorem box17503_11_gram1366_run : box17503_11_gram1365_left.bind (run row17503Orientation.signs 27 0x321032a921a993a89276a94397a1a25172512130321093a87183a94387a175a14381325193a853a851a887a37183a94387a184a1a381) = box17503_11_gram1366_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x321032a921a993a89276a94397a1a25172512130321093a87183a94387a175a14381325193a853a851a887a37183a94387a184a1a381 box17503_11_gram1366_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x321032a921a993a89276a94397a1a25172512130321093a87183a94387a175a14381325193a8 box17503_11_gram1366_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a921a993a89276a94397a1a251725121303210 box17503_11_gram1366_run16_eq (box17503_11_gram1366_run24_eq)))

def box17503_11_gram1366 : Tree 11 := .close 27 0x321032a921a993a89276a94397a1a25172512130321093a87183a94387a175a14381325193a853a851a887a37183a94387a184a1a381
private theorem box17503_11_gram1366_checked : box17503_11_gram1366.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1365_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1366_run (by decide +kernel)

private def box17503_11_gram1367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1365_right.bind (run row17503Orientation.signs 8 0x32a993a832a7a39772969276976292a1a2517251a94191802130321032a997a893a87296a2857183a9439762905275a192a14381a251725182a021a097a895a893a891a851a850a89184908487a3a94384a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_11_gram1367_run0 : Option (Grid 11) := box17503_11_gram1367_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1367_run0_eq : (box17503_11_gram1365_right.bind (run row17503Orientation.signs 8 0x32a993a832a7a39772969276976292a1a2517251a94191802130321032a997a893a87296a2857183a9439762905275a192a14381a251725182a021a097a895a893a891a851a850a89184908487a3a94384a140a1a381a081a25121a0)) = box17503_11_gram1367_run0 := by decide +kernel

private def box17503_11_gram1367_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1367_run0.bind (run row17503Orientation.signs 8 0x32a993a832a7a39772969276976292a1a2517251a94191802130321032a997a893a87296a2857183a9439762905275a192a14381a251725182a021a097a895a893a891a851a850a891849084))).map Grid.toRows)
private def box17503_11_gram1367_run8 : Option (Grid 11) := box17503_11_gram1367_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1367_run8_eq : (box17503_11_gram1367_run0.bind (run row17503Orientation.signs 8 0x32a993a832a7a39772969276976292a1a2517251a94191802130321032a997a893a87296a2857183a9439762905275a192a14381a251725182a021a097a895a893a891a851a850a891849084)) = box17503_11_gram1367_run8 := by decide +kernel

private def box17503_11_gram1367_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1367_run8.bind (run row17503Orientation.signs 8 0x32a993a832a7a39772969276976292a1a2517251a94191802130321032a997a893a87296a2857183a9439762905275a192a14381a251725182a021a0))).map Grid.toRows)
private def box17503_11_gram1367_run16 : Option (Grid 11) := box17503_11_gram1367_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1367_run16_eq : (box17503_11_gram1367_run8.bind (run row17503Orientation.signs 8 0x32a993a832a7a39772969276976292a1a2517251a94191802130321032a997a893a87296a2857183a9439762905275a192a14381a251725182a021a0)) = box17503_11_gram1367_run16 := by decide +kernel

private def box17503_11_gram1367_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1367_run16.bind (run row17503Orientation.signs 8 0x32a993a832a7a39772969276976292a1a2517251a94191802130321032a997a893a87296a2857183a9439762))).map Grid.toRows)
private def box17503_11_gram1367_run24 : Option (Grid 11) := box17503_11_gram1367_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1367_run24_eq : (box17503_11_gram1367_run16.bind (run row17503Orientation.signs 8 0x32a993a832a7a39772969276976292a1a2517251a94191802130321032a997a893a87296a2857183a9439762)) = box17503_11_gram1367_run24 := by decide +kernel

private def box17503_11_gram1367_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1367_run24.bind (run row17503Orientation.signs 8 0x32a993a832a7a39772969276976292a1a2517251a941918021303210))).map Grid.toRows)
private def box17503_11_gram1367_run32 : Option (Grid 11) := box17503_11_gram1367_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1367_run32_eq : (box17503_11_gram1367_run24.bind (run row17503Orientation.signs 8 0x32a993a832a7a39772969276976292a1a2517251a941918021303210)) = box17503_11_gram1367_run32 := by decide +kernel

private def box17503_11_gram1367_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1367_run32.bind (run row17503Orientation.signs 6 0x32a993a832a7a39772969276))).map Grid.toRows)
private def box17503_11_gram1367_run40 : Option (Grid 11) := box17503_11_gram1367_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1367_run40_eq : (box17503_11_gram1367_run32.bind (run row17503Orientation.signs 6 0x32a993a832a7a39772969276)) = box17503_11_gram1367_run40 := by decide +kernel

private theorem box17503_11_gram1367_run : box17503_11_gram1365_right.bind (run row17503Orientation.signs 46 0x32a993a832a7a39772969276976292a1a2517251a94191802130321032a997a893a87296a2857183a9439762905275a192a14381a251725182a021a097a895a893a891a851a850a89184908487a3a94384a140a1a381a081a25121a0) = box17503_11_gram1367_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x32a993a832a7a39772969276976292a1a2517251a94191802130321032a997a893a87296a2857183a9439762905275a192a14381a251725182a021a097a895a893a891a851a850a89184908487a3a94384a140a1a381a081a25121a0 box17503_11_gram1367_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x32a993a832a7a39772969276976292a1a2517251a94191802130321032a997a893a87296a2857183a9439762905275a192a14381a251725182a021a097a895a893a891a851a850a891849084 box17503_11_gram1367_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x32a993a832a7a39772969276976292a1a2517251a94191802130321032a997a893a87296a2857183a9439762905275a192a14381a251725182a021a0 box17503_11_gram1367_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x32a993a832a7a39772969276976292a1a2517251a94191802130321032a997a893a87296a2857183a9439762 box17503_11_gram1367_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x32a993a832a7a39772969276976292a1a2517251a941918021303210 box17503_11_gram1367_run32_eq (box17503_11_gram1367_run40_eq)))))

def box17503_11_gram1367 : Tree 11 := .close 46 0x32a993a832a7a39772969276976292a1a2517251a94191802130321032a997a893a87296a2857183a9439762905275a192a14381a251725182a021a097a895a893a891a851a850a89184908487a3a94384a140a1a381a081a25121a0
private theorem box17503_11_gram1367_checked : box17503_11_gram1367.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1365_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1367_run (by decide +kernel)

def box17503_11_gram1365 : Tree 11 := .split 16 0xa25121a093a8a943a25121a093a8a94375a1438151a887a184a1a381a081a251 8 10 (-93327434065064) box17503_11_gram1366 box17503_11_gram1367
private theorem box17503_11_gram1365_checked : box17503_11_gram1365.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1364_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1365_run box17503_11_gram1365_left_eq box17503_11_gram1365_right_eq box17503_11_gram1366_checked box17503_11_gram1367_checked

private def box17503_11_gram1368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1364_right.bind (run row17503Orientation.signs 8 0x93814381a25191a851a891a484a1a081a031))).map Grid.toRows)
private def box17503_11_gram1368_run0 : Option (Grid 11) := box17503_11_gram1368_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1368_run0_eq : (box17503_11_gram1364_right.bind (run row17503Orientation.signs 8 0x93814381a25191a851a891a484a1a081a031)) = box17503_11_gram1368_run0 := by decide +kernel

private def box17503_11_gram1368_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1368_run0.bind (run row17503Orientation.signs 1 0x9381))).map Grid.toRows)
private def box17503_11_gram1368_run8 : Option (Grid 11) := box17503_11_gram1368_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1368_run8_eq : (box17503_11_gram1368_run0.bind (run row17503Orientation.signs 1 0x9381)) = box17503_11_gram1368_run8 := by decide +kernel

private theorem box17503_11_gram1368_run : box17503_11_gram1364_right.bind (run row17503Orientation.signs 9 0x93814381a25191a851a891a484a1a081a031) = box17503_11_gram1368_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x93814381a25191a851a891a484a1a081a031 box17503_11_gram1368_run0_eq (box17503_11_gram1368_run8_eq)

private def box17503_11_gram1368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1368_run8 0 0 8 10 (-93327434065064) false).map Grid.toRows)
private def box17503_11_gram1368_left : Option (Grid 11) := box17503_11_gram1368_leftRows.map Grid.ofRows
private theorem box17503_11_gram1368_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1368_run8 0 0 8 10 (-93327434065064) false = box17503_11_gram1368_left := by decide +kernel

private def box17503_11_gram1368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1368_run8 0 0 8 10 (-93327434065064) true).map Grid.toRows)
private def box17503_11_gram1368_right : Option (Grid 11) := box17503_11_gram1368_rightRows.map Grid.ofRows
private theorem box17503_11_gram1368_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1368_run8 0 0 8 10 (-93327434065064) true = box17503_11_gram1368_right := by decide +kernel

private def box17503_11_gram1369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1368_left.bind (run row17503Orientation.signs 8 0x312032a8217682a58295619461526571a251725121306120321064a995a832a882a58295619475a192a1a251a94121a064a995a891a851a87183a94387a1a381a081a25121a0))).map Grid.toRows)
private def box17503_11_gram1369_run0 : Option (Grid 11) := box17503_11_gram1369_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1369_run0_eq : (box17503_11_gram1368_left.bind (run row17503Orientation.signs 8 0x312032a8217682a58295619461526571a251725121306120321064a995a832a882a58295619475a192a1a251a94121a064a995a891a851a87183a94387a1a381a081a25121a0)) = box17503_11_gram1369_run0 := by decide +kernel

private def box17503_11_gram1369_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1369_run0.bind (run row17503Orientation.signs 8 0x312032a8217682a58295619461526571a251725121306120321064a995a832a882a58295619475a192a1a251a94121a064a995a891a8))).map Grid.toRows)
private def box17503_11_gram1369_run8 : Option (Grid 11) := box17503_11_gram1369_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1369_run8_eq : (box17503_11_gram1369_run0.bind (run row17503Orientation.signs 8 0x312032a8217682a58295619461526571a251725121306120321064a995a832a882a58295619475a192a1a251a94121a064a995a891a8)) = box17503_11_gram1369_run8 := by decide +kernel

private def box17503_11_gram1369_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1369_run8.bind (run row17503Orientation.signs 8 0x312032a8217682a58295619461526571a251725121306120321064a995a832a882a582956194))).map Grid.toRows)
private def box17503_11_gram1369_run16 : Option (Grid 11) := box17503_11_gram1369_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1369_run16_eq : (box17503_11_gram1369_run8.bind (run row17503Orientation.signs 8 0x312032a8217682a58295619461526571a251725121306120321064a995a832a882a582956194)) = box17503_11_gram1369_run16 := by decide +kernel

private def box17503_11_gram1369_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1369_run16.bind (run row17503Orientation.signs 8 0x312032a8217682a58295619461526571a25172512130))).map Grid.toRows)
private def box17503_11_gram1369_run24 : Option (Grid 11) := box17503_11_gram1369_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1369_run24_eq : (box17503_11_gram1369_run16.bind (run row17503Orientation.signs 8 0x312032a8217682a58295619461526571a25172512130)) = box17503_11_gram1369_run24 := by decide +kernel

private def box17503_11_gram1369_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1369_run24.bind (run row17503Orientation.signs 3 0x312032a82176))).map Grid.toRows)
private def box17503_11_gram1369_run32 : Option (Grid 11) := box17503_11_gram1369_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1369_run32_eq : (box17503_11_gram1369_run24.bind (run row17503Orientation.signs 3 0x312032a82176)) = box17503_11_gram1369_run32 := by decide +kernel

private theorem box17503_11_gram1369_run : box17503_11_gram1368_left.bind (run row17503Orientation.signs 35 0x312032a8217682a58295619461526571a251725121306120321064a995a832a882a58295619475a192a1a251a94121a064a995a891a851a87183a94387a1a381a081a25121a0) = box17503_11_gram1369_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x312032a8217682a58295619461526571a251725121306120321064a995a832a882a58295619475a192a1a251a94121a064a995a891a851a87183a94387a1a381a081a25121a0 box17503_11_gram1369_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x312032a8217682a58295619461526571a251725121306120321064a995a832a882a58295619475a192a1a251a94121a064a995a891a8 box17503_11_gram1369_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x312032a8217682a58295619461526571a251725121306120321064a995a832a882a582956194 box17503_11_gram1369_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x312032a8217682a58295619461526571a25172512130 box17503_11_gram1369_run24_eq (box17503_11_gram1369_run32_eq))))

def box17503_11_gram1369 : Tree 11 := .close 35 0x312032a8217682a58295619461526571a251725121306120321064a995a832a882a58295619475a192a1a251a94121a064a995a891a851a87183a94387a1a381a081a25121a0
private theorem box17503_11_gram1369_checked : box17503_11_gram1369.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1368_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1369_run (by decide +kernel)

private def box17503_11_gram1370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1368_right.bind (run row17503Orientation.signs 8 0xa291a2717261a25191802130321032a882a5829561946152905292a19081a2512130321064a995a832a882a58295a94392a14381a25121a095a893a851a8a943504384a140a1a381a081))).map Grid.toRows)
private def box17503_11_gram1370_run0 : Option (Grid 11) := box17503_11_gram1370_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1370_run0_eq : (box17503_11_gram1368_right.bind (run row17503Orientation.signs 8 0xa291a2717261a25191802130321032a882a5829561946152905292a19081a2512130321064a995a832a882a58295a94392a14381a25121a095a893a851a8a943504384a140a1a381a081)) = box17503_11_gram1370_run0 := by decide +kernel

private def box17503_11_gram1370_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1370_run0.bind (run row17503Orientation.signs 8 0xa291a2717261a25191802130321032a882a5829561946152905292a19081a2512130321064a995a832a882a58295a94392a14381a25121a095a8))).map Grid.toRows)
private def box17503_11_gram1370_run8 : Option (Grid 11) := box17503_11_gram1370_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1370_run8_eq : (box17503_11_gram1370_run0.bind (run row17503Orientation.signs 8 0xa291a2717261a25191802130321032a882a5829561946152905292a19081a2512130321064a995a832a882a58295a94392a14381a25121a095a8)) = box17503_11_gram1370_run8 := by decide +kernel

private def box17503_11_gram1370_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1370_run8.bind (run row17503Orientation.signs 8 0xa291a2717261a25191802130321032a882a5829561946152905292a19081a2512130321064a995a832a8))).map Grid.toRows)
private def box17503_11_gram1370_run16 : Option (Grid 11) := box17503_11_gram1370_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1370_run16_eq : (box17503_11_gram1370_run8.bind (run row17503Orientation.signs 8 0xa291a2717261a25191802130321032a882a5829561946152905292a19081a2512130321064a995a832a8)) = box17503_11_gram1370_run16 := by decide +kernel

private def box17503_11_gram1370_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1370_run16.bind (run row17503Orientation.signs 8 0xa291a2717261a25191802130321032a882a58295619461529052))).map Grid.toRows)
private def box17503_11_gram1370_run24 : Option (Grid 11) := box17503_11_gram1370_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1370_run24_eq : (box17503_11_gram1370_run16.bind (run row17503Orientation.signs 8 0xa291a2717261a25191802130321032a882a58295619461529052)) = box17503_11_gram1370_run24 := by decide +kernel

private def box17503_11_gram1370_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1370_run24.bind (run row17503Orientation.signs 5 0xa291a2717261a2519180))).map Grid.toRows)
private def box17503_11_gram1370_run32 : Option (Grid 11) := box17503_11_gram1370_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1370_run32_eq : (box17503_11_gram1370_run24.bind (run row17503Orientation.signs 5 0xa291a2717261a2519180)) = box17503_11_gram1370_run32 := by decide +kernel

private theorem box17503_11_gram1370_run : box17503_11_gram1368_right.bind (run row17503Orientation.signs 37 0xa291a2717261a25191802130321032a882a5829561946152905292a19081a2512130321064a995a832a882a58295a94392a14381a25121a095a893a851a8a943504384a140a1a381a081) = box17503_11_gram1370_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0xa291a2717261a25191802130321032a882a5829561946152905292a19081a2512130321064a995a832a882a58295a94392a14381a25121a095a893a851a8a943504384a140a1a381a081 box17503_11_gram1370_run0_eq (run_from_eq row17503Orientation.signs 8 21 0xa291a2717261a25191802130321032a882a5829561946152905292a19081a2512130321064a995a832a882a58295a94392a14381a25121a095a8 box17503_11_gram1370_run8_eq (run_from_eq row17503Orientation.signs 8 13 0xa291a2717261a25191802130321032a882a5829561946152905292a19081a2512130321064a995a832a8 box17503_11_gram1370_run16_eq (run_from_eq row17503Orientation.signs 8 5 0xa291a2717261a25191802130321032a882a58295619461529052 box17503_11_gram1370_run24_eq (box17503_11_gram1370_run32_eq))))

def box17503_11_gram1370 : Tree 11 := .close 37 0xa291a2717261a25191802130321032a882a5829561946152905292a19081a2512130321064a995a832a882a58295a94392a14381a25121a095a893a851a8a943504384a140a1a381a081
private theorem box17503_11_gram1370_checked : box17503_11_gram1370.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1368_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1370_run (by decide +kernel)

def box17503_11_gram1368 : Tree 11 := .split 9 0x93814381a25191a851a891a484a1a081a031 8 10 (-93327434065064) box17503_11_gram1369 box17503_11_gram1370
private theorem box17503_11_gram1368_checked : box17503_11_gram1368.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1364_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1368_run box17503_11_gram1368_left_eq box17503_11_gram1368_right_eq box17503_11_gram1369_checked box17503_11_gram1370_checked

def box17503_11_gram1364 : Tree 11 := .split 8 0x954354a1438153a851a8a38184318031 1 10 (130756380179380) box17503_11_gram1365 box17503_11_gram1368
private theorem box17503_11_gram1364_checked : box17503_11_gram1364.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1360_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1364_run box17503_11_gram1364_left_eq box17503_11_gram1364_right_eq box17503_11_gram1365_checked box17503_11_gram1368_checked

def box17503_11_gram1360 : Tree 11 := .split 4 0x90319381a94191a8 1 8 (163049309957412) box17503_11_gram1361 box17503_11_gram1364
private theorem box17503_11_gram1360_checked : box17503_11_gram1360.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1359_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1360_run box17503_11_gram1360_left_eq box17503_11_gram1360_right_eq box17503_11_gram1361_checked box17503_11_gram1364_checked

private def box17503_11_gram1371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1359_right.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8))).map Grid.toRows)
private def box17503_11_gram1371_run0 : Option (Grid 11) := box17503_11_gram1371_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1371_run0_eq : (box17503_11_gram1359_right.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8)) = box17503_11_gram1371_run0 := by decide +kernel

private theorem box17503_11_gram1371_run : box17503_11_gram1359_right.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8) = box17503_11_gram1371_run0 :=
  box17503_11_gram1371_run0_eq

private def box17503_11_gram1371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1371_run0 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram1371_left : Option (Grid 11) := box17503_11_gram1371_leftRows.map Grid.ofRows
private theorem box17503_11_gram1371_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1371_run0 0 0 1 8 (163049309957412) false = box17503_11_gram1371_left := by decide +kernel

private def box17503_11_gram1371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1371_run0 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram1371_right : Option (Grid 11) := box17503_11_gram1371_rightRows.map Grid.ofRows
private theorem box17503_11_gram1371_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1371_run0 0 0 1 8 (163049309957412) true = box17503_11_gram1371_right := by decide +kernel

private def box17503_11_gram1372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1371_left.bind (run row17503Orientation.signs 8 0x9084409390a2a09292a190814081a9418490a980918091a2905292a121a0a28582a093a8a2859084a943954354a1a98193814381408182a053a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_11_gram1372_run0 : Option (Grid 11) := box17503_11_gram1372_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1372_run0_eq : (box17503_11_gram1371_left.bind (run row17503Orientation.signs 8 0x9084409390a2a09292a190814081a9418490a980918091a2905292a121a0a28582a093a8a2859084a943954354a1a98193814381408182a053a850a8918484a1a381a0818031)) = box17503_11_gram1372_run0 := by decide +kernel

private def box17503_11_gram1372_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1372_run0.bind (run row17503Orientation.signs 8 0x9084409390a2a09292a190814081a9418490a980918091a2905292a121a0a28582a093a8a2859084a943954354a1a981938143814081))).map Grid.toRows)
private def box17503_11_gram1372_run8 : Option (Grid 11) := box17503_11_gram1372_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1372_run8_eq : (box17503_11_gram1372_run0.bind (run row17503Orientation.signs 8 0x9084409390a2a09292a190814081a9418490a980918091a2905292a121a0a28582a093a8a2859084a943954354a1a981938143814081)) = box17503_11_gram1372_run8 := by decide +kernel

private def box17503_11_gram1372_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1372_run8.bind (run row17503Orientation.signs 8 0x9084409390a2a09292a190814081a9418490a980918091a2905292a121a0a28582a093a8a285))).map Grid.toRows)
private def box17503_11_gram1372_run16 : Option (Grid 11) := box17503_11_gram1372_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1372_run16_eq : (box17503_11_gram1372_run8.bind (run row17503Orientation.signs 8 0x9084409390a2a09292a190814081a9418490a980918091a2905292a121a0a28582a093a8a285)) = box17503_11_gram1372_run16 := by decide +kernel

private def box17503_11_gram1372_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1372_run16.bind (run row17503Orientation.signs 8 0x9084409390a2a09292a190814081a9418490a9809180))).map Grid.toRows)
private def box17503_11_gram1372_run24 : Option (Grid 11) := box17503_11_gram1372_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1372_run24_eq : (box17503_11_gram1372_run16.bind (run row17503Orientation.signs 8 0x9084409390a2a09292a190814081a9418490a9809180)) = box17503_11_gram1372_run24 := by decide +kernel

private def box17503_11_gram1372_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1372_run24.bind (run row17503Orientation.signs 3 0x9084409390a2))).map Grid.toRows)
private def box17503_11_gram1372_run32 : Option (Grid 11) := box17503_11_gram1372_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1372_run32_eq : (box17503_11_gram1372_run24.bind (run row17503Orientation.signs 3 0x9084409390a2)) = box17503_11_gram1372_run32 := by decide +kernel

private theorem box17503_11_gram1372_run : box17503_11_gram1371_left.bind (run row17503Orientation.signs 35 0x9084409390a2a09292a190814081a9418490a980918091a2905292a121a0a28582a093a8a2859084a943954354a1a98193814381408182a053a850a8918484a1a381a0818031) = box17503_11_gram1372_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x9084409390a2a09292a190814081a9418490a980918091a2905292a121a0a28582a093a8a2859084a943954354a1a98193814381408182a053a850a8918484a1a381a0818031 box17503_11_gram1372_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x9084409390a2a09292a190814081a9418490a980918091a2905292a121a0a28582a093a8a2859084a943954354a1a981938143814081 box17503_11_gram1372_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x9084409390a2a09292a190814081a9418490a980918091a2905292a121a0a28582a093a8a285 box17503_11_gram1372_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x9084409390a2a09292a190814081a9418490a9809180 box17503_11_gram1372_run24_eq (box17503_11_gram1372_run32_eq))))

def box17503_11_gram1372 : Tree 11 := .close 35 0x9084409390a2a09292a190814081a9418490a980918091a2905292a121a0a28582a093a8a2859084a943954354a1a98193814381408182a053a850a8918484a1a381a0818031
private theorem box17503_11_gram1372_checked : box17503_11_gram1372.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1371_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1372_run (by decide +kernel)

private def box17503_11_gram1373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1371_right.bind (run row17503Orientation.signs 8 0xa28582a0a285954354a19381438182a053a891a851a884a1a981a0818031))).map Grid.toRows)
private def box17503_11_gram1373_run0 : Option (Grid 11) := box17503_11_gram1373_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1373_run0_eq : (box17503_11_gram1371_right.bind (run row17503Orientation.signs 8 0xa28582a0a285954354a19381438182a053a891a851a884a1a981a0818031)) = box17503_11_gram1373_run0 := by decide +kernel

private def box17503_11_gram1373_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1373_run0.bind (run row17503Orientation.signs 7 0xa28582a0a285954354a193814381))).map Grid.toRows)
private def box17503_11_gram1373_run8 : Option (Grid 11) := box17503_11_gram1373_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1373_run8_eq : (box17503_11_gram1373_run0.bind (run row17503Orientation.signs 7 0xa28582a0a285954354a193814381)) = box17503_11_gram1373_run8 := by decide +kernel

private theorem box17503_11_gram1373_run : box17503_11_gram1371_right.bind (run row17503Orientation.signs 15 0xa28582a0a285954354a19381438182a053a891a851a884a1a981a0818031) = box17503_11_gram1373_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa28582a0a285954354a19381438182a053a891a851a884a1a981a0818031 box17503_11_gram1373_run0_eq (box17503_11_gram1373_run8_eq)

private def box17503_11_gram1373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1373_run8 0 0 1 10 (130756380179380) false).map Grid.toRows)
private def box17503_11_gram1373_left : Option (Grid 11) := box17503_11_gram1373_leftRows.map Grid.ofRows
private theorem box17503_11_gram1373_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1373_run8 0 0 1 10 (130756380179380) false = box17503_11_gram1373_left := by decide +kernel

private def box17503_11_gram1373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1373_run8 0 0 1 10 (130756380179380) true).map Grid.toRows)
private def box17503_11_gram1373_right : Option (Grid 11) := box17503_11_gram1373_rightRows.map Grid.ofRows
private theorem box17503_11_gram1373_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1373_run8 0 0 1 10 (130756380179380) true = box17503_11_gram1373_right := by decide +kernel

private def box17503_11_gram1374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1373_left.bind (run row17503Orientation.signs 8 0x809490a2a941a04191804098905292a121a0a285a94382a093a850a891849084a94384a140a1a381a081))).map Grid.toRows)
private def box17503_11_gram1374_run0 : Option (Grid 11) := box17503_11_gram1374_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1374_run0_eq : (box17503_11_gram1373_left.bind (run row17503Orientation.signs 8 0x809490a2a941a04191804098905292a121a0a285a94382a093a850a891849084a94384a140a1a381a081)) = box17503_11_gram1374_run0 := by decide +kernel

private def box17503_11_gram1374_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1374_run0.bind (run row17503Orientation.signs 8 0x809490a2a941a04191804098905292a121a0a285a94382a093a8))).map Grid.toRows)
private def box17503_11_gram1374_run8 : Option (Grid 11) := box17503_11_gram1374_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1374_run8_eq : (box17503_11_gram1374_run0.bind (run row17503Orientation.signs 8 0x809490a2a941a04191804098905292a121a0a285a94382a093a8)) = box17503_11_gram1374_run8 := by decide +kernel

private def box17503_11_gram1374_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1374_run8.bind (run row17503Orientation.signs 5 0x809490a2a941a0419180))).map Grid.toRows)
private def box17503_11_gram1374_run16 : Option (Grid 11) := box17503_11_gram1374_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1374_run16_eq : (box17503_11_gram1374_run8.bind (run row17503Orientation.signs 5 0x809490a2a941a0419180)) = box17503_11_gram1374_run16 := by decide +kernel

private theorem box17503_11_gram1374_run : box17503_11_gram1373_left.bind (run row17503Orientation.signs 21 0x809490a2a941a04191804098905292a121a0a285a94382a093a850a891849084a94384a140a1a381a081) = box17503_11_gram1374_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x809490a2a941a04191804098905292a121a0a285a94382a093a850a891849084a94384a140a1a381a081 box17503_11_gram1374_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x809490a2a941a04191804098905292a121a0a285a94382a093a8 box17503_11_gram1374_run8_eq (box17503_11_gram1374_run16_eq))

def box17503_11_gram1374 : Tree 11 := .close 21 0x809490a2a941a04191804098905292a121a0a285a94382a093a850a891849084a94384a140a1a381a081
private theorem box17503_11_gram1374_checked : box17503_11_gram1374.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1373_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1374_run (by decide +kernel)

private def box17503_11_gram1375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1373_right.bind (run row17503Orientation.signs 8 0x8094409390a2a28082a993a892a1a251a9419180213032a88295905295a892a1a941918032109043905292a121a095a893a8a285a943438182a093a891a851a850a891a4a94384a140a1a381a081))).map Grid.toRows)
private def box17503_11_gram1375_run0 : Option (Grid 11) := box17503_11_gram1375_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1375_run0_eq : (box17503_11_gram1373_right.bind (run row17503Orientation.signs 8 0x8094409390a2a28082a993a892a1a251a9419180213032a88295905295a892a1a941918032109043905292a121a095a893a8a285a943438182a093a891a851a850a891a4a94384a140a1a381a081)) = box17503_11_gram1375_run0 := by decide +kernel

private def box17503_11_gram1375_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1375_run0.bind (run row17503Orientation.signs 8 0x8094409390a2a28082a993a892a1a251a9419180213032a88295905295a892a1a941918032109043905292a121a095a893a8a285a943438182a093a891a8))).map Grid.toRows)
private def box17503_11_gram1375_run8 : Option (Grid 11) := box17503_11_gram1375_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1375_run8_eq : (box17503_11_gram1375_run0.bind (run row17503Orientation.signs 8 0x8094409390a2a28082a993a892a1a251a9419180213032a88295905295a892a1a941918032109043905292a121a095a893a8a285a943438182a093a891a8)) = box17503_11_gram1375_run8 := by decide +kernel

private def box17503_11_gram1375_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1375_run8.bind (run row17503Orientation.signs 8 0x8094409390a2a28082a993a892a1a251a9419180213032a88295905295a892a1a941918032109043905292a121a0))).map Grid.toRows)
private def box17503_11_gram1375_run16 : Option (Grid 11) := box17503_11_gram1375_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1375_run16_eq : (box17503_11_gram1375_run8.bind (run row17503Orientation.signs 8 0x8094409390a2a28082a993a892a1a251a9419180213032a88295905295a892a1a941918032109043905292a121a0)) = box17503_11_gram1375_run16 := by decide +kernel

private def box17503_11_gram1375_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1375_run16.bind (run row17503Orientation.signs 8 0x8094409390a2a28082a993a892a1a251a9419180213032a88295905295a8))).map Grid.toRows)
private def box17503_11_gram1375_run24 : Option (Grid 11) := box17503_11_gram1375_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1375_run24_eq : (box17503_11_gram1375_run16.bind (run row17503Orientation.signs 8 0x8094409390a2a28082a993a892a1a251a9419180213032a88295905295a8)) = box17503_11_gram1375_run24 := by decide +kernel

private def box17503_11_gram1375_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1375_run24.bind (run row17503Orientation.signs 7 0x8094409390a2a28082a993a892a1))).map Grid.toRows)
private def box17503_11_gram1375_run32 : Option (Grid 11) := box17503_11_gram1375_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1375_run32_eq : (box17503_11_gram1375_run24.bind (run row17503Orientation.signs 7 0x8094409390a2a28082a993a892a1)) = box17503_11_gram1375_run32 := by decide +kernel

private theorem box17503_11_gram1375_run : box17503_11_gram1373_right.bind (run row17503Orientation.signs 39 0x8094409390a2a28082a993a892a1a251a9419180213032a88295905295a892a1a941918032109043905292a121a095a893a8a285a943438182a093a891a851a850a891a4a94384a140a1a381a081) = box17503_11_gram1375_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x8094409390a2a28082a993a892a1a251a9419180213032a88295905295a892a1a941918032109043905292a121a095a893a8a285a943438182a093a891a851a850a891a4a94384a140a1a381a081 box17503_11_gram1375_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x8094409390a2a28082a993a892a1a251a9419180213032a88295905295a892a1a941918032109043905292a121a095a893a8a285a943438182a093a891a8 box17503_11_gram1375_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x8094409390a2a28082a993a892a1a251a9419180213032a88295905295a892a1a941918032109043905292a121a0 box17503_11_gram1375_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x8094409390a2a28082a993a892a1a251a9419180213032a88295905295a8 box17503_11_gram1375_run24_eq (box17503_11_gram1375_run32_eq))))

def box17503_11_gram1375 : Tree 11 := .close 39 0x8094409390a2a28082a993a892a1a251a9419180213032a88295905295a892a1a941918032109043905292a121a095a893a8a285a943438182a093a891a851a850a891a4a94384a140a1a381a081
private theorem box17503_11_gram1375_checked : box17503_11_gram1375.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1373_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1375_run (by decide +kernel)

def box17503_11_gram1373 : Tree 11 := .split 15 0xa28582a0a285954354a19381438182a053a891a851a884a1a981a0818031 1 10 (130756380179380) box17503_11_gram1374 box17503_11_gram1375
private theorem box17503_11_gram1373_checked : box17503_11_gram1373.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1371_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1373_run box17503_11_gram1373_left_eq box17503_11_gram1373_right_eq box17503_11_gram1374_checked box17503_11_gram1375_checked

def box17503_11_gram1371 : Tree 11 := .split 5 0x90319381a25191a851a8 1 8 (163049309957412) box17503_11_gram1372 box17503_11_gram1373
private theorem box17503_11_gram1371_checked : box17503_11_gram1371.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1359_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1371_run box17503_11_gram1371_left_eq box17503_11_gram1371_right_eq box17503_11_gram1372_checked box17503_11_gram1373_checked

def box17503_11_gram1359 : Tree 11 := .split 0 0x0 8 10 (-87089276379344) box17503_11_gram1360 box17503_11_gram1371
theorem box17503_11_gram1359_checked : box17503_11_gram1359.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1358_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1359_run box17503_11_gram1359_left_eq box17503_11_gram1359_right_eq box17503_11_gram1360_checked box17503_11_gram1371_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
