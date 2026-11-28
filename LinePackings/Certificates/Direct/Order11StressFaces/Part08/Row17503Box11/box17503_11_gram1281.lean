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
private def box17503_11_gram1281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1280_left.bind (run row17503Orientation.signs 8 0x745175a154a1a94175a853a891a851a884a1))).map Grid.toRows)
private def box17503_11_gram1281_run0 : Option (Grid 11) := box17503_11_gram1281_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1281_run0_eq : (box17503_11_gram1280_left.bind (run row17503Orientation.signs 8 0x745175a154a1a94175a853a891a851a884a1)) = box17503_11_gram1281_run0 := by decide +kernel

private def box17503_11_gram1281_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1281_run0.bind (run row17503Orientation.signs 1 0x7451))).map Grid.toRows)
private def box17503_11_gram1281_run8 : Option (Grid 11) := box17503_11_gram1281_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1281_run8_eq : (box17503_11_gram1281_run0.bind (run row17503Orientation.signs 1 0x7451)) = box17503_11_gram1281_run8 := by decide +kernel

private theorem box17503_11_gram1281_run : box17503_11_gram1280_left.bind (run row17503Orientation.signs 9 0x745175a154a1a94175a853a891a851a884a1) = box17503_11_gram1281_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x745175a154a1a94175a853a891a851a884a1 box17503_11_gram1281_run0_eq (box17503_11_gram1281_run8_eq)

private def box17503_11_gram1281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1281_run8 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram1281_left : Option (Grid 11) := box17503_11_gram1281_leftRows.map Grid.ofRows
private theorem box17503_11_gram1281_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1281_run8 0 0 1 8 (187267179800668) false = box17503_11_gram1281_left := by decide +kernel

private def box17503_11_gram1281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1281_run8 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram1281_right : Option (Grid 11) := box17503_11_gram1281_rightRows.map Grid.ofRows
private theorem box17503_11_gram1281_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1281_run8 0 0 1 8 (187267179800668) true = box17503_11_gram1281_right := by decide +kernel

private def box17503_11_gram1282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1281_left.bind (run row17503Orientation.signs 8 0x40315198438195a8954384a1938143818031))).map Grid.toRows)
private def box17503_11_gram1282_run0 : Option (Grid 11) := box17503_11_gram1282_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1282_run0_eq : (box17503_11_gram1281_left.bind (run row17503Orientation.signs 8 0x40315198438195a8954384a1938143818031)) = box17503_11_gram1282_run0 := by decide +kernel

private def box17503_11_gram1282_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1282_run0.bind (run row17503Orientation.signs 1 0x4031))).map Grid.toRows)
private def box17503_11_gram1282_run8 : Option (Grid 11) := box17503_11_gram1282_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1282_run8_eq : (box17503_11_gram1282_run0.bind (run row17503Orientation.signs 1 0x4031)) = box17503_11_gram1282_run8 := by decide +kernel

private theorem box17503_11_gram1282_run : box17503_11_gram1281_left.bind (run row17503Orientation.signs 9 0x40315198438195a8954384a1938143818031) = box17503_11_gram1282_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x40315198438195a8954384a1938143818031 box17503_11_gram1282_run0_eq (box17503_11_gram1282_run8_eq)

private def box17503_11_gram1282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1282_run8 0 0 1 10 (118280064807941) false).map Grid.toRows)
private def box17503_11_gram1282_left : Option (Grid 11) := box17503_11_gram1282_leftRows.map Grid.ofRows
private theorem box17503_11_gram1282_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1282_run8 0 0 1 10 (118280064807941) false = box17503_11_gram1282_left := by decide +kernel

private def box17503_11_gram1282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1282_run8 0 0 1 10 (118280064807941) true).map Grid.toRows)
private def box17503_11_gram1282_right : Option (Grid 11) := box17503_11_gram1282_rightRows.map Grid.ofRows
private theorem box17503_11_gram1282_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1282_run8 0 0 1 10 (118280064807941) true = box17503_11_gram1282_right := by decide +kernel

private def box17503_11_gram1283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1282_left.bind (run row17503Orientation.signs 7 0xa25121a0a25151a8a081a941a041))).map Grid.toRows)
private def box17503_11_gram1283_run0 : Option (Grid 11) := box17503_11_gram1283_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1283_run0_eq : (box17503_11_gram1282_left.bind (run row17503Orientation.signs 7 0xa25121a0a25151a8a081a941a041)) = box17503_11_gram1283_run0 := by decide +kernel

private theorem box17503_11_gram1283_run : box17503_11_gram1282_left.bind (run row17503Orientation.signs 7 0xa25121a0a25151a8a081a941a041) = box17503_11_gram1283_run0 :=
  box17503_11_gram1283_run0_eq

private def box17503_11_gram1283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1283_run0 0 0 8 10 (-93327434065064) false).map Grid.toRows)
private def box17503_11_gram1283_left : Option (Grid 11) := box17503_11_gram1283_leftRows.map Grid.ofRows
private theorem box17503_11_gram1283_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1283_run0 0 0 8 10 (-93327434065064) false = box17503_11_gram1283_left := by decide +kernel

private def box17503_11_gram1283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1283_run0 0 0 8 10 (-93327434065064) true).map Grid.toRows)
private def box17503_11_gram1283_right : Option (Grid 11) := box17503_11_gram1283_rightRows.map Grid.ofRows
private theorem box17503_11_gram1283_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1283_run0 0 0 8 10 (-93327434065064) true = box17503_11_gram1283_right := by decide +kernel

private def box17503_11_gram1284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1283_left.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615292a1a2517251213032107296976292a14351a25172513251213075a154a13251a94121a053a891a851a8a381a081))).map Grid.toRows)
private def box17503_11_gram1284_run0 : Option (Grid 11) := box17503_11_gram1284_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1284_run0_eq : (box17503_11_gram1283_left.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615292a1a2517251213032107296976292a14351a25172513251213075a154a13251a94121a053a891a851a8a381a081)) = box17503_11_gram1284_run0 := by decide +kernel

private def box17503_11_gram1284_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1284_run0.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615292a1a2517251213032107296976292a14351a25172513251213075a154a1))).map Grid.toRows)
private def box17503_11_gram1284_run8 : Option (Grid 11) := box17503_11_gram1284_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1284_run8_eq : (box17503_11_gram1284_run0.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615292a1a2517251213032107296976292a14351a25172513251213075a154a1)) = box17503_11_gram1284_run8 := by decide +kernel

private def box17503_11_gram1284_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1284_run8.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615292a1a25172512130321072969762))).map Grid.toRows)
private def box17503_11_gram1284_run16 : Option (Grid 11) := box17503_11_gram1284_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1284_run16_eq : (box17503_11_gram1284_run8.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615292a1a25172512130321072969762)) = box17503_11_gram1284_run16 := by decide +kernel

private def box17503_11_gram1284_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1284_run16.bind (run row17503Orientation.signs 6 0x21766194645391a265926372))).map Grid.toRows)
private def box17503_11_gram1284_run24 : Option (Grid 11) := box17503_11_gram1284_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1284_run24_eq : (box17503_11_gram1284_run16.bind (run row17503Orientation.signs 6 0x21766194645391a265926372)) = box17503_11_gram1284_run24 := by decide +kernel

private theorem box17503_11_gram1284_run : box17503_11_gram1283_left.bind (run row17503Orientation.signs 30 0x21766194645391a265926372615292a1a2517251213032107296976292a14351a25172513251213075a154a13251a94121a053a891a851a8a381a081) = box17503_11_gram1284_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x21766194645391a265926372615292a1a2517251213032107296976292a14351a25172513251213075a154a13251a94121a053a891a851a8a381a081 box17503_11_gram1284_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x21766194645391a265926372615292a1a2517251213032107296976292a14351a25172513251213075a154a1 box17503_11_gram1284_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x21766194645391a265926372615292a1a25172512130321072969762 box17503_11_gram1284_run16_eq (box17503_11_gram1284_run24_eq)))

def box17503_11_gram1284 : Tree 11 := .close 30 0x21766194645391a265926372615292a1a2517251213032107296976292a14351a25172513251213075a154a13251a94121a053a891a851a8a381a081
private theorem box17503_11_gram1284_checked : box17503_11_gram1284.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1283_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1284_run (by decide +kernel)

private def box17503_11_gram1285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1283_right.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a943a25172512130321097a893a8a94387a175a14381325121a093a853a851a8918487a384a1a381a081a25121a0))).map Grid.toRows)
private def box17503_11_gram1285_run0 : Option (Grid 11) := box17503_11_gram1285_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1285_run0_eq : (box17503_11_gram1283_right.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a943a25172512130321097a893a8a94387a175a14381325121a093a853a851a8918487a384a1a381a081a25121a0)) = box17503_11_gram1285_run0 := by decide +kernel

private def box17503_11_gram1285_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1285_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a943a25172512130321097a893a8a94387a175a14381325121a093a853a8))).map Grid.toRows)
private def box17503_11_gram1285_run8 : Option (Grid 11) := box17503_11_gram1285_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1285_run8_eq : (box17503_11_gram1285_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a943a25172512130321097a893a8a94387a175a14381325121a093a853a8)) = box17503_11_gram1285_run8 := by decide +kernel

private def box17503_11_gram1285_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1285_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a943a25172512130321097a893a8))).map Grid.toRows)
private def box17503_11_gram1285_run16 : Option (Grid 11) := box17503_11_gram1285_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1285_run16_eq : (box17503_11_gram1285_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a943a25172512130321097a893a8)) = box17503_11_gram1285_run16 := by decide +kernel

private def box17503_11_gram1285_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1285_run16.bind (run row17503Orientation.signs 4 0x321032a921a993a8))).map Grid.toRows)
private def box17503_11_gram1285_run24 : Option (Grid 11) := box17503_11_gram1285_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1285_run24_eq : (box17503_11_gram1285_run16.bind (run row17503Orientation.signs 4 0x321032a921a993a8)) = box17503_11_gram1285_run24 := by decide +kernel

private theorem box17503_11_gram1285_run : box17503_11_gram1283_right.bind (run row17503Orientation.signs 28 0x321032a921a993a89276a943a25172512130321097a893a8a94387a175a14381325121a093a853a851a8918487a384a1a381a081a25121a0) = box17503_11_gram1285_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x321032a921a993a89276a943a25172512130321097a893a8a94387a175a14381325121a093a853a851a8918487a384a1a381a081a25121a0 box17503_11_gram1285_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x321032a921a993a89276a943a25172512130321097a893a8a94387a175a14381325121a093a853a8 box17503_11_gram1285_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a921a993a89276a943a25172512130321097a893a8 box17503_11_gram1285_run16_eq (box17503_11_gram1285_run24_eq)))

def box17503_11_gram1285 : Tree 11 := .close 28 0x321032a921a993a89276a943a25172512130321097a893a8a94387a175a14381325121a093a853a851a8918487a384a1a381a081a25121a0
private theorem box17503_11_gram1285_checked : box17503_11_gram1285.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1283_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1285_run (by decide +kernel)

def box17503_11_gram1283 : Tree 11 := .split 7 0xa25121a0a25151a8a081a941a041 8 10 (-93327434065064) box17503_11_gram1284 box17503_11_gram1285
private theorem box17503_11_gram1283_checked : box17503_11_gram1283.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1282_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1283_run box17503_11_gram1283_left_eq box17503_11_gram1283_right_eq box17503_11_gram1284_checked box17503_11_gram1285_checked

private def box17503_11_gram1286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1282_right.bind (run row17503Orientation.signs 8 0xa251215050434381a941a031903153a891a851a891a484a174a154a140a1a381a081))).map Grid.toRows)
private def box17503_11_gram1286_run0 : Option (Grid 11) := box17503_11_gram1286_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1286_run0_eq : (box17503_11_gram1282_right.bind (run row17503Orientation.signs 8 0xa251215050434381a941a031903153a891a851a891a484a174a154a140a1a381a081)) = box17503_11_gram1286_run0 := by decide +kernel

private def box17503_11_gram1286_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1286_run0.bind (run row17503Orientation.signs 8 0xa251215050434381a941a031903153a891a8))).map Grid.toRows)
private def box17503_11_gram1286_run8 : Option (Grid 11) := box17503_11_gram1286_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1286_run8_eq : (box17503_11_gram1286_run0.bind (run row17503Orientation.signs 8 0xa251215050434381a941a031903153a891a8)) = box17503_11_gram1286_run8 := by decide +kernel

private def box17503_11_gram1286_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1286_run8.bind (run row17503Orientation.signs 1 0xa251))).map Grid.toRows)
private def box17503_11_gram1286_run16 : Option (Grid 11) := box17503_11_gram1286_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1286_run16_eq : (box17503_11_gram1286_run8.bind (run row17503Orientation.signs 1 0xa251)) = box17503_11_gram1286_run16 := by decide +kernel

private theorem box17503_11_gram1286_run : box17503_11_gram1282_right.bind (run row17503Orientation.signs 17 0xa251215050434381a941a031903153a891a851a891a484a174a154a140a1a381a081) = box17503_11_gram1286_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa251215050434381a941a031903153a891a851a891a484a174a154a140a1a381a081 box17503_11_gram1286_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa251215050434381a941a031903153a891a8 box17503_11_gram1286_run8_eq (box17503_11_gram1286_run16_eq))

private def box17503_11_gram1286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1286_run16 0 0 8 10 (-93327434065064) false).map Grid.toRows)
private def box17503_11_gram1286_left : Option (Grid 11) := box17503_11_gram1286_leftRows.map Grid.ofRows
private theorem box17503_11_gram1286_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1286_run16 0 0 8 10 (-93327434065064) false = box17503_11_gram1286_left := by decide +kernel

private def box17503_11_gram1286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1286_run16 0 0 8 10 (-93327434065064) true).map Grid.toRows)
private def box17503_11_gram1286_right : Option (Grid 11) := box17503_11_gram1286_rightRows.map Grid.ofRows
private theorem box17503_11_gram1286_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1286_run16 0 0 8 10 (-93327434065064) true = box17503_11_gram1286_right := by decide +kernel

private def box17503_11_gram1287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1286_left.bind (run row17503Orientation.signs 8 0x2164615442936492617292a142a19381a27172616451a25172514251a9416521918021306120321032a89052605292a1a251823150212130321032a8429682a5829592a1a2512130321032a8659882956194504392a14351a251215064a995a8504375a154a14351a94153a891a851a840a1a381a081))).map Grid.toRows)
private def box17503_11_gram1287_run0 : Option (Grid 11) := box17503_11_gram1287_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1287_run0_eq : (box17503_11_gram1286_left.bind (run row17503Orientation.signs 8 0x2164615442936492617292a142a19381a27172616451a25172514251a9416521918021306120321032a89052605292a1a251823150212130321032a8429682a5829592a1a2512130321032a8659882956194504392a14351a251215064a995a8504375a154a14351a94153a891a851a840a1a381a081)) = box17503_11_gram1287_run0 := by decide +kernel

private def box17503_11_gram1287_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1287_run0.bind (run row17503Orientation.signs 8 0x2164615442936492617292a142a19381a27172616451a25172514251a9416521918021306120321032a89052605292a1a251823150212130321032a8429682a5829592a1a2512130321032a8659882956194504392a14351a251215064a995a8504375a154a1))).map Grid.toRows)
private def box17503_11_gram1287_run8 : Option (Grid 11) := box17503_11_gram1287_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1287_run8_eq : (box17503_11_gram1287_run0.bind (run row17503Orientation.signs 8 0x2164615442936492617292a142a19381a27172616451a25172514251a9416521918021306120321032a89052605292a1a251823150212130321032a8429682a5829592a1a2512130321032a8659882956194504392a14351a251215064a995a8504375a154a1)) = box17503_11_gram1287_run8 := by decide +kernel

private def box17503_11_gram1287_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1287_run8.bind (run row17503Orientation.signs 8 0x2164615442936492617292a142a19381a27172616451a25172514251a9416521918021306120321032a89052605292a1a251823150212130321032a8429682a5829592a1a2512130321032a8659882956194504392a1))).map Grid.toRows)
private def box17503_11_gram1287_run16 : Option (Grid 11) := box17503_11_gram1287_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1287_run16_eq : (box17503_11_gram1287_run8.bind (run row17503Orientation.signs 8 0x2164615442936492617292a142a19381a27172616451a25172514251a9416521918021306120321032a89052605292a1a251823150212130321032a8429682a5829592a1a2512130321032a8659882956194504392a1)) = box17503_11_gram1287_run16 := by decide +kernel

private def box17503_11_gram1287_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1287_run16.bind (run row17503Orientation.signs 8 0x2164615442936492617292a142a19381a27172616451a25172514251a9416521918021306120321032a89052605292a1a251823150212130321032a8429682a5829592a1a251))).map Grid.toRows)
private def box17503_11_gram1287_run24 : Option (Grid 11) := box17503_11_gram1287_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1287_run24_eq : (box17503_11_gram1287_run16.bind (run row17503Orientation.signs 8 0x2164615442936492617292a142a19381a27172616451a25172514251a9416521918021306120321032a89052605292a1a251823150212130321032a8429682a5829592a1a251)) = box17503_11_gram1287_run24 := by decide +kernel

private def box17503_11_gram1287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1287_run24.bind (run row17503Orientation.signs 8 0x2164615442936492617292a142a19381a27172616451a25172514251a9416521918021306120321032a89052605292a1a25182315021))).map Grid.toRows)
private def box17503_11_gram1287_run32 : Option (Grid 11) := box17503_11_gram1287_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1287_run32_eq : (box17503_11_gram1287_run24.bind (run row17503Orientation.signs 8 0x2164615442936492617292a142a19381a27172616451a25172514251a9416521918021306120321032a89052605292a1a25182315021)) = box17503_11_gram1287_run32 := by decide +kernel

private def box17503_11_gram1287_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1287_run32.bind (run row17503Orientation.signs 8 0x2164615442936492617292a142a19381a27172616451a25172514251a9416521918021306120))).map Grid.toRows)
private def box17503_11_gram1287_run40 : Option (Grid 11) := box17503_11_gram1287_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1287_run40_eq : (box17503_11_gram1287_run32.bind (run row17503Orientation.signs 8 0x2164615442936492617292a142a19381a27172616451a25172514251a9416521918021306120)) = box17503_11_gram1287_run40 := by decide +kernel

private def box17503_11_gram1287_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1287_run40.bind (run row17503Orientation.signs 8 0x2164615442936492617292a142a19381a27172616451))).map Grid.toRows)
private def box17503_11_gram1287_run48 : Option (Grid 11) := box17503_11_gram1287_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1287_run48_eq : (box17503_11_gram1287_run40.bind (run row17503Orientation.signs 8 0x2164615442936492617292a142a19381a27172616451)) = box17503_11_gram1287_run48 := by decide +kernel

private def box17503_11_gram1287_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1287_run48.bind (run row17503Orientation.signs 3 0x216461544293))).map Grid.toRows)
private def box17503_11_gram1287_run56 : Option (Grid 11) := box17503_11_gram1287_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1287_run56_eq : (box17503_11_gram1287_run48.bind (run row17503Orientation.signs 3 0x216461544293)) = box17503_11_gram1287_run56 := by decide +kernel

private theorem box17503_11_gram1287_run : box17503_11_gram1286_left.bind (run row17503Orientation.signs 59 0x2164615442936492617292a142a19381a27172616451a25172514251a9416521918021306120321032a89052605292a1a251823150212130321032a8429682a5829592a1a2512130321032a8659882956194504392a14351a251215064a995a8504375a154a14351a94153a891a851a840a1a381a081) = box17503_11_gram1287_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x2164615442936492617292a142a19381a27172616451a25172514251a9416521918021306120321032a89052605292a1a251823150212130321032a8429682a5829592a1a2512130321032a8659882956194504392a14351a251215064a995a8504375a154a14351a94153a891a851a840a1a381a081 box17503_11_gram1287_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x2164615442936492617292a142a19381a27172616451a25172514251a9416521918021306120321032a89052605292a1a251823150212130321032a8429682a5829592a1a2512130321032a8659882956194504392a14351a251215064a995a8504375a154a1 box17503_11_gram1287_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x2164615442936492617292a142a19381a27172616451a25172514251a9416521918021306120321032a89052605292a1a251823150212130321032a8429682a5829592a1a2512130321032a8659882956194504392a1 box17503_11_gram1287_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x2164615442936492617292a142a19381a27172616451a25172514251a9416521918021306120321032a89052605292a1a251823150212130321032a8429682a5829592a1a251 box17503_11_gram1287_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x2164615442936492617292a142a19381a27172616451a25172514251a9416521918021306120321032a89052605292a1a25182315021 box17503_11_gram1287_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x2164615442936492617292a142a19381a27172616451a25172514251a9416521918021306120 box17503_11_gram1287_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x2164615442936492617292a142a19381a27172616451 box17503_11_gram1287_run48_eq (box17503_11_gram1287_run56_eq)))))))

def box17503_11_gram1287 : Tree 11 := .close 59 0x2164615442936492617292a142a19381a27172616451a25172514251a9416521918021306120321032a89052605292a1a251823150212130321032a8429682a5829592a1a2512130321032a8659882956194504392a14351a251215064a995a8504375a154a14351a94153a891a851a840a1a381a081
private theorem box17503_11_gram1287_checked : box17503_11_gram1287.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1286_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1287_run (by decide +kernel)

private def box17503_11_gram1288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1286_right.bind (run row17503Orientation.signs 8 0x604364924392609260826372865290526052634292a142a1328172616451a25172519041823165219180213061204310321082a993a8509840984276a285329461949052605292a142a1a25172514251a941502191802130321064a993a832a8729682a58295a943905292a14351a25150212130321095a893a8a943504375a154a143819081325121a093a853a851a884a140a1a381a081))).map Grid.toRows)
private def box17503_11_gram1288_run0 : Option (Grid 11) := box17503_11_gram1288_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1288_run0_eq : (box17503_11_gram1286_right.bind (run row17503Orientation.signs 8 0x604364924392609260826372865290526052634292a142a1328172616451a25172519041823165219180213061204310321082a993a8509840984276a285329461949052605292a142a1a25172514251a941502191802130321064a993a832a8729682a58295a943905292a14351a25150212130321095a893a8a943504375a154a143819081325121a093a853a851a884a140a1a381a081)) = box17503_11_gram1288_run0 := by decide +kernel

private def box17503_11_gram1288_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1288_run0.bind (run row17503Orientation.signs 8 0x604364924392609260826372865290526052634292a142a1328172616451a25172519041823165219180213061204310321082a993a8509840984276a285329461949052605292a142a1a25172514251a941502191802130321064a993a832a8729682a58295a943905292a14351a25150212130321095a893a8a943504375a154a1438190813251))).map Grid.toRows)
private def box17503_11_gram1288_run8 : Option (Grid 11) := box17503_11_gram1288_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1288_run8_eq : (box17503_11_gram1288_run0.bind (run row17503Orientation.signs 8 0x604364924392609260826372865290526052634292a142a1328172616451a25172519041823165219180213061204310321082a993a8509840984276a285329461949052605292a142a1a25172514251a941502191802130321064a993a832a8729682a58295a943905292a14351a25150212130321095a893a8a943504375a154a1438190813251)) = box17503_11_gram1288_run8 := by decide +kernel

private def box17503_11_gram1288_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1288_run8.bind (run row17503Orientation.signs 8 0x604364924392609260826372865290526052634292a142a1328172616451a25172519041823165219180213061204310321082a993a8509840984276a285329461949052605292a142a1a25172514251a941502191802130321064a993a832a8729682a58295a943905292a14351a25150212130321095a8))).map Grid.toRows)
private def box17503_11_gram1288_run16 : Option (Grid 11) := box17503_11_gram1288_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1288_run16_eq : (box17503_11_gram1288_run8.bind (run row17503Orientation.signs 8 0x604364924392609260826372865290526052634292a142a1328172616451a25172519041823165219180213061204310321082a993a8509840984276a285329461949052605292a142a1a25172514251a941502191802130321064a993a832a8729682a58295a943905292a14351a25150212130321095a8)) = box17503_11_gram1288_run16 := by decide +kernel

private def box17503_11_gram1288_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1288_run16.bind (run row17503Orientation.signs 8 0x604364924392609260826372865290526052634292a142a1328172616451a25172519041823165219180213061204310321082a993a8509840984276a285329461949052605292a142a1a25172514251a941502191802130321064a993a832a8729682a58295a943))).map Grid.toRows)
private def box17503_11_gram1288_run24 : Option (Grid 11) := box17503_11_gram1288_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1288_run24_eq : (box17503_11_gram1288_run16.bind (run row17503Orientation.signs 8 0x604364924392609260826372865290526052634292a142a1328172616451a25172519041823165219180213061204310321082a993a8509840984276a285329461949052605292a142a1a25172514251a941502191802130321064a993a832a8729682a58295a943)) = box17503_11_gram1288_run24 := by decide +kernel

private def box17503_11_gram1288_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1288_run24.bind (run row17503Orientation.signs 8 0x604364924392609260826372865290526052634292a142a1328172616451a25172519041823165219180213061204310321082a993a8509840984276a285329461949052605292a142a1a25172514251a941502191802130))).map Grid.toRows)
private def box17503_11_gram1288_run32 : Option (Grid 11) := box17503_11_gram1288_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1288_run32_eq : (box17503_11_gram1288_run24.bind (run row17503Orientation.signs 8 0x604364924392609260826372865290526052634292a142a1328172616451a25172519041823165219180213061204310321082a993a8509840984276a285329461949052605292a142a1a25172514251a941502191802130)) = box17503_11_gram1288_run32 := by decide +kernel

private def box17503_11_gram1288_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1288_run32.bind (run row17503Orientation.signs 8 0x604364924392609260826372865290526052634292a142a1328172616451a25172519041823165219180213061204310321082a993a8509840984276a285329461949052605292a1))).map Grid.toRows)
private def box17503_11_gram1288_run40 : Option (Grid 11) := box17503_11_gram1288_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1288_run40_eq : (box17503_11_gram1288_run32.bind (run row17503Orientation.signs 8 0x604364924392609260826372865290526052634292a142a1328172616451a25172519041823165219180213061204310321082a993a8509840984276a285329461949052605292a1)) = box17503_11_gram1288_run40 := by decide +kernel

private def box17503_11_gram1288_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1288_run40.bind (run row17503Orientation.signs 8 0x604364924392609260826372865290526052634292a142a1328172616451a25172519041823165219180213061204310321082a993a85098))).map Grid.toRows)
private def box17503_11_gram1288_run48 : Option (Grid 11) := box17503_11_gram1288_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1288_run48_eq : (box17503_11_gram1288_run40.bind (run row17503Orientation.signs 8 0x604364924392609260826372865290526052634292a142a1328172616451a25172519041823165219180213061204310321082a993a85098)) = box17503_11_gram1288_run48 := by decide +kernel

private def box17503_11_gram1288_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1288_run48.bind (run row17503Orientation.signs 8 0x604364924392609260826372865290526052634292a142a1328172616451a2517251904182316521))).map Grid.toRows)
private def box17503_11_gram1288_run56 : Option (Grid 11) := box17503_11_gram1288_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1288_run56_eq : (box17503_11_gram1288_run48.bind (run row17503Orientation.signs 8 0x604364924392609260826372865290526052634292a142a1328172616451a2517251904182316521)) = box17503_11_gram1288_run56 := by decide +kernel

private def box17503_11_gram1288_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1288_run56.bind (run row17503Orientation.signs 8 0x604364924392609260826372865290526052634292a142a1))).map Grid.toRows)
private def box17503_11_gram1288_run64 : Option (Grid 11) := box17503_11_gram1288_run64Rows.map Grid.ofRows
private theorem box17503_11_gram1288_run64_eq : (box17503_11_gram1288_run56.bind (run row17503Orientation.signs 8 0x604364924392609260826372865290526052634292a142a1)) = box17503_11_gram1288_run64 := by decide +kernel

private def box17503_11_gram1288_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1288_run64.bind (run row17503Orientation.signs 4 0x6043649243926092))).map Grid.toRows)
private def box17503_11_gram1288_run72 : Option (Grid 11) := box17503_11_gram1288_run72Rows.map Grid.ofRows
private theorem box17503_11_gram1288_run72_eq : (box17503_11_gram1288_run64.bind (run row17503Orientation.signs 4 0x6043649243926092)) = box17503_11_gram1288_run72 := by decide +kernel

private theorem box17503_11_gram1288_run : box17503_11_gram1286_right.bind (run row17503Orientation.signs 76 0x604364924392609260826372865290526052634292a142a1328172616451a25172519041823165219180213061204310321082a993a8509840984276a285329461949052605292a142a1a25172514251a941502191802130321064a993a832a8729682a58295a943905292a14351a25150212130321095a893a8a943504375a154a143819081325121a093a853a851a884a140a1a381a081) = box17503_11_gram1288_run72 :=
  run_from_eq row17503Orientation.signs 8 68 0x604364924392609260826372865290526052634292a142a1328172616451a25172519041823165219180213061204310321082a993a8509840984276a285329461949052605292a142a1a25172514251a941502191802130321064a993a832a8729682a58295a943905292a14351a25150212130321095a893a8a943504375a154a143819081325121a093a853a851a884a140a1a381a081 box17503_11_gram1288_run0_eq (run_from_eq row17503Orientation.signs 8 60 0x604364924392609260826372865290526052634292a142a1328172616451a25172519041823165219180213061204310321082a993a8509840984276a285329461949052605292a142a1a25172514251a941502191802130321064a993a832a8729682a58295a943905292a14351a25150212130321095a893a8a943504375a154a1438190813251 box17503_11_gram1288_run8_eq (run_from_eq row17503Orientation.signs 8 52 0x604364924392609260826372865290526052634292a142a1328172616451a25172519041823165219180213061204310321082a993a8509840984276a285329461949052605292a142a1a25172514251a941502191802130321064a993a832a8729682a58295a943905292a14351a25150212130321095a8 box17503_11_gram1288_run16_eq (run_from_eq row17503Orientation.signs 8 44 0x604364924392609260826372865290526052634292a142a1328172616451a25172519041823165219180213061204310321082a993a8509840984276a285329461949052605292a142a1a25172514251a941502191802130321064a993a832a8729682a58295a943 box17503_11_gram1288_run24_eq (run_from_eq row17503Orientation.signs 8 36 0x604364924392609260826372865290526052634292a142a1328172616451a25172519041823165219180213061204310321082a993a8509840984276a285329461949052605292a142a1a25172514251a941502191802130 box17503_11_gram1288_run32_eq (run_from_eq row17503Orientation.signs 8 28 0x604364924392609260826372865290526052634292a142a1328172616451a25172519041823165219180213061204310321082a993a8509840984276a285329461949052605292a1 box17503_11_gram1288_run40_eq (run_from_eq row17503Orientation.signs 8 20 0x604364924392609260826372865290526052634292a142a1328172616451a25172519041823165219180213061204310321082a993a85098 box17503_11_gram1288_run48_eq (run_from_eq row17503Orientation.signs 8 12 0x604364924392609260826372865290526052634292a142a1328172616451a2517251904182316521 box17503_11_gram1288_run56_eq (run_from_eq row17503Orientation.signs 8 4 0x604364924392609260826372865290526052634292a142a1 box17503_11_gram1288_run64_eq (box17503_11_gram1288_run72_eq)))))))))

def box17503_11_gram1288 : Tree 11 := .close 76 0x604364924392609260826372865290526052634292a142a1328172616451a25172519041823165219180213061204310321082a993a8509840984276a285329461949052605292a142a1a25172514251a941502191802130321064a993a832a8729682a58295a943905292a14351a25150212130321095a893a8a943504375a154a143819081325121a093a853a851a884a140a1a381a081
private theorem box17503_11_gram1288_checked : box17503_11_gram1288.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1286_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1288_run (by decide +kernel)

def box17503_11_gram1286 : Tree 11 := .split 17 0xa251215050434381a941a031903153a891a851a891a484a174a154a140a1a381a081 8 10 (-93327434065064) box17503_11_gram1287 box17503_11_gram1288
private theorem box17503_11_gram1286_checked : box17503_11_gram1286.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1282_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1286_run box17503_11_gram1286_left_eq box17503_11_gram1286_right_eq box17503_11_gram1287_checked box17503_11_gram1288_checked

def box17503_11_gram1282 : Tree 11 := .split 9 0x40315198438195a8954384a1938143818031 1 10 (118280064807941) box17503_11_gram1283 box17503_11_gram1286
private theorem box17503_11_gram1282_checked : box17503_11_gram1282.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1281_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1282_run box17503_11_gram1282_left_eq box17503_11_gram1282_right_eq box17503_11_gram1283_checked box17503_11_gram1286_checked

private def box17503_11_gram1289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1281_right.bind (run row17503Orientation.signs 8 0xa251215050a8a041403151984381904195a891a8954384a150a140a193814381a08184318031))).map Grid.toRows)
private def box17503_11_gram1289_run0 : Option (Grid 11) := box17503_11_gram1289_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1289_run0_eq : (box17503_11_gram1281_right.bind (run row17503Orientation.signs 8 0xa251215050a8a041403151984381904195a891a8954384a150a140a193814381a08184318031)) = box17503_11_gram1289_run0 := by decide +kernel

private def box17503_11_gram1289_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1289_run0.bind (run row17503Orientation.signs 8 0xa251215050a8a041403151984381904195a891a89543))).map Grid.toRows)
private def box17503_11_gram1289_run8 : Option (Grid 11) := box17503_11_gram1289_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1289_run8_eq : (box17503_11_gram1289_run0.bind (run row17503Orientation.signs 8 0xa251215050a8a041403151984381904195a891a89543)) = box17503_11_gram1289_run8 := by decide +kernel

private def box17503_11_gram1289_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1289_run8.bind (run row17503Orientation.signs 3 0xa251215050a8))).map Grid.toRows)
private def box17503_11_gram1289_run16 : Option (Grid 11) := box17503_11_gram1289_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1289_run16_eq : (box17503_11_gram1289_run8.bind (run row17503Orientation.signs 3 0xa251215050a8)) = box17503_11_gram1289_run16 := by decide +kernel

private theorem box17503_11_gram1289_run : box17503_11_gram1281_right.bind (run row17503Orientation.signs 19 0xa251215050a8a041403151984381904195a891a8954384a150a140a193814381a08184318031) = box17503_11_gram1289_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa251215050a8a041403151984381904195a891a8954384a150a140a193814381a08184318031 box17503_11_gram1289_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa251215050a8a041403151984381904195a891a89543 box17503_11_gram1289_run8_eq (box17503_11_gram1289_run16_eq))

private def box17503_11_gram1289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1289_run16 0 0 1 10 (118280064807941) false).map Grid.toRows)
private def box17503_11_gram1289_left : Option (Grid 11) := box17503_11_gram1289_leftRows.map Grid.ofRows
private theorem box17503_11_gram1289_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1289_run16 0 0 1 10 (118280064807941) false = box17503_11_gram1289_left := by decide +kernel

private def box17503_11_gram1289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1289_run16 0 0 1 10 (118280064807941) true).map Grid.toRows)
private def box17503_11_gram1289_right : Option (Grid 11) := box17503_11_gram1289_rightRows.map Grid.ofRows
private theorem box17503_11_gram1289_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1289_run16 0 0 1 10 (118280064807941) true = box17503_11_gram1289_right := by decide +kernel

private def box17503_11_gram1290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1289_left.bind (run row17503Orientation.signs 8 0xa25121a08295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a0829592a1a251a041403121a04351a25121a095a853a851a887a174a154a140a1a381a251a941a041))).map Grid.toRows)
private def box17503_11_gram1290_run0 : Option (Grid 11) := box17503_11_gram1290_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1290_run0_eq : (box17503_11_gram1289_left.bind (run row17503Orientation.signs 8 0xa25121a08295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a0829592a1a251a041403121a04351a25121a095a853a851a887a174a154a140a1a381a251a941a041)) = box17503_11_gram1290_run0 := by decide +kernel

private def box17503_11_gram1290_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1290_run0.bind (run row17503Orientation.signs 8 0xa25121a08295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a0829592a1a251a041403121a04351a25121a095a853a851a8))).map Grid.toRows)
private def box17503_11_gram1290_run8 : Option (Grid 11) := box17503_11_gram1290_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1290_run8_eq : (box17503_11_gram1290_run0.bind (run row17503Orientation.signs 8 0xa25121a08295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a0829592a1a251a041403121a04351a25121a095a853a851a8)) = box17503_11_gram1290_run8 := by decide +kernel

private def box17503_11_gram1290_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1290_run8.bind (run row17503Orientation.signs 8 0xa25121a08295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a0829592a1a251a041))).map Grid.toRows)
private def box17503_11_gram1290_run16 : Option (Grid 11) := box17503_11_gram1290_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1290_run16_eq : (box17503_11_gram1290_run8.bind (run row17503Orientation.signs 8 0xa25121a08295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a0829592a1a251a041)) = box17503_11_gram1290_run16 := by decide +kernel

private def box17503_11_gram1290_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1290_run16.bind (run row17503Orientation.signs 8 0xa25121a08295a28592a1a25121a08295a28592a1a25121a08295))).map Grid.toRows)
private def box17503_11_gram1290_run24 : Option (Grid 11) := box17503_11_gram1290_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1290_run24_eq : (box17503_11_gram1290_run16.bind (run row17503Orientation.signs 8 0xa25121a08295a28592a1a25121a08295a28592a1a25121a08295)) = box17503_11_gram1290_run24 := by decide +kernel

private def box17503_11_gram1290_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1290_run24.bind (run row17503Orientation.signs 5 0xa25121a08295a28592a1))).map Grid.toRows)
private def box17503_11_gram1290_run32 : Option (Grid 11) := box17503_11_gram1290_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1290_run32_eq : (box17503_11_gram1290_run24.bind (run row17503Orientation.signs 5 0xa25121a08295a28592a1)) = box17503_11_gram1290_run32 := by decide +kernel

private theorem box17503_11_gram1290_run : box17503_11_gram1289_left.bind (run row17503Orientation.signs 37 0xa25121a08295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a0829592a1a251a041403121a04351a25121a095a853a851a887a174a154a140a1a381a251a941a041) = box17503_11_gram1290_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0xa25121a08295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a0829592a1a251a041403121a04351a25121a095a853a851a887a174a154a140a1a381a251a941a041 box17503_11_gram1290_run0_eq (run_from_eq row17503Orientation.signs 8 21 0xa25121a08295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a0829592a1a251a041403121a04351a25121a095a853a851a8 box17503_11_gram1290_run8_eq (run_from_eq row17503Orientation.signs 8 13 0xa25121a08295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a0829592a1a251a041 box17503_11_gram1290_run16_eq (run_from_eq row17503Orientation.signs 8 5 0xa25121a08295a28592a1a25121a08295a28592a1a25121a08295 box17503_11_gram1290_run24_eq (box17503_11_gram1290_run32_eq))))

private def box17503_11_gram1290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1290_run32 0 0 8 10 (-93327434065064) false).map Grid.toRows)
private def box17503_11_gram1290_left : Option (Grid 11) := box17503_11_gram1290_leftRows.map Grid.ofRows
private theorem box17503_11_gram1290_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1290_run32 0 0 8 10 (-93327434065064) false = box17503_11_gram1290_left := by decide +kernel

private def box17503_11_gram1290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1290_run32 0 0 8 10 (-93327434065064) true).map Grid.toRows)
private def box17503_11_gram1290_right : Option (Grid 11) := box17503_11_gram1290_rightRows.map Grid.ofRows
private theorem box17503_11_gram1290_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1290_run32 0 0 8 10 (-93327434065064) true = box17503_11_gram1290_right := by decide +kernel

private def box17503_11_gram1291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1290_left.bind (run row17503Orientation.signs 8 0x64727462645254a172a142a165717261a2516521213061205120321032a850984296829561949052605275a192a1a251a341823150212130321064a995a832a86598519882a5504390814351a251a94121a0a21095a853a891a851a8a381a081))).map Grid.toRows)
private def box17503_11_gram1291_run0 : Option (Grid 11) := box17503_11_gram1291_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1291_run0_eq : (box17503_11_gram1290_left.bind (run row17503Orientation.signs 8 0x64727462645254a172a142a165717261a2516521213061205120321032a850984296829561949052605275a192a1a251a341823150212130321064a995a832a86598519882a5504390814351a251a94121a0a21095a853a891a851a8a381a081)) = box17503_11_gram1291_run0 := by decide +kernel

private def box17503_11_gram1291_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1291_run0.bind (run row17503Orientation.signs 8 0x64727462645254a172a142a165717261a2516521213061205120321032a850984296829561949052605275a192a1a251a341823150212130321064a995a832a86598519882a5504390814351a251a941))).map Grid.toRows)
private def box17503_11_gram1291_run8 : Option (Grid 11) := box17503_11_gram1291_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1291_run8_eq : (box17503_11_gram1291_run0.bind (run row17503Orientation.signs 8 0x64727462645254a172a142a165717261a2516521213061205120321032a850984296829561949052605275a192a1a251a341823150212130321064a995a832a86598519882a5504390814351a251a941)) = box17503_11_gram1291_run8 := by decide +kernel

private def box17503_11_gram1291_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1291_run8.bind (run row17503Orientation.signs 8 0x64727462645254a172a142a165717261a2516521213061205120321032a850984296829561949052605275a192a1a251a341823150212130321064a995a832a8))).map Grid.toRows)
private def box17503_11_gram1291_run16 : Option (Grid 11) := box17503_11_gram1291_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1291_run16_eq : (box17503_11_gram1291_run8.bind (run row17503Orientation.signs 8 0x64727462645254a172a142a165717261a2516521213061205120321032a850984296829561949052605275a192a1a251a341823150212130321064a995a832a8)) = box17503_11_gram1291_run16 := by decide +kernel

private def box17503_11_gram1291_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1291_run16.bind (run row17503Orientation.signs 8 0x64727462645254a172a142a165717261a2516521213061205120321032a850984296829561949052605275a192a1a251))).map Grid.toRows)
private def box17503_11_gram1291_run24 : Option (Grid 11) := box17503_11_gram1291_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1291_run24_eq : (box17503_11_gram1291_run16.bind (run row17503Orientation.signs 8 0x64727462645254a172a142a165717261a2516521213061205120321032a850984296829561949052605275a192a1a251)) = box17503_11_gram1291_run24 := by decide +kernel

private def box17503_11_gram1291_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1291_run24.bind (run row17503Orientation.signs 8 0x64727462645254a172a142a165717261a2516521213061205120321032a85098))).map Grid.toRows)
private def box17503_11_gram1291_run32 : Option (Grid 11) := box17503_11_gram1291_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1291_run32_eq : (box17503_11_gram1291_run24.bind (run row17503Orientation.signs 8 0x64727462645254a172a142a165717261a2516521213061205120321032a85098)) = box17503_11_gram1291_run32 := by decide +kernel

private def box17503_11_gram1291_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1291_run32.bind (run row17503Orientation.signs 8 0x64727462645254a172a142a165717261))).map Grid.toRows)
private def box17503_11_gram1291_run40 : Option (Grid 11) := box17503_11_gram1291_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1291_run40_eq : (box17503_11_gram1291_run32.bind (run row17503Orientation.signs 8 0x64727462645254a172a142a165717261)) = box17503_11_gram1291_run40 := by decide +kernel

private theorem box17503_11_gram1291_run : box17503_11_gram1290_left.bind (run row17503Orientation.signs 48 0x64727462645254a172a142a165717261a2516521213061205120321032a850984296829561949052605275a192a1a251a341823150212130321064a995a832a86598519882a5504390814351a251a94121a0a21095a853a891a851a8a381a081) = box17503_11_gram1291_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x64727462645254a172a142a165717261a2516521213061205120321032a850984296829561949052605275a192a1a251a341823150212130321064a995a832a86598519882a5504390814351a251a94121a0a21095a853a891a851a8a381a081 box17503_11_gram1291_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x64727462645254a172a142a165717261a2516521213061205120321032a850984296829561949052605275a192a1a251a341823150212130321064a995a832a86598519882a5504390814351a251a941 box17503_11_gram1291_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x64727462645254a172a142a165717261a2516521213061205120321032a850984296829561949052605275a192a1a251a341823150212130321064a995a832a8 box17503_11_gram1291_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x64727462645254a172a142a165717261a2516521213061205120321032a850984296829561949052605275a192a1a251 box17503_11_gram1291_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x64727462645254a172a142a165717261a2516521213061205120321032a85098 box17503_11_gram1291_run32_eq (box17503_11_gram1291_run40_eq)))))

def box17503_11_gram1291 : Tree 11 := .close 48 0x64727462645254a172a142a165717261a2516521213061205120321032a850984296829561949052605275a192a1a251a341823150212130321064a995a832a86598519882a5504390814351a251a94121a0a21095a853a891a851a8a381a081
private theorem box17503_11_gram1291_checked : box17503_11_gram1291.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1290_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1291_run (by decide +kernel)

private def box17503_11_gram1292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1290_right.bind (run row17503Orientation.signs 8 0x321032a82176a2856194645172518231652121306120321032a86052a251823150212130321032a8659882a58295a285619450434351a25140312130321064a995a832a882a5829575a154a192a14351a251a94121a095a853a891a851a886a7a285a381a25121a0))).map Grid.toRows)
private def box17503_11_gram1292_run0 : Option (Grid 11) := box17503_11_gram1292_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1292_run0_eq : (box17503_11_gram1290_right.bind (run row17503Orientation.signs 8 0x321032a82176a2856194645172518231652121306120321032a86052a251823150212130321032a8659882a58295a285619450434351a25140312130321064a995a832a882a5829575a154a192a14351a251a94121a095a853a891a851a886a7a285a381a25121a0)) = box17503_11_gram1292_run0 := by decide +kernel

private def box17503_11_gram1292_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1292_run0.bind (run row17503Orientation.signs 8 0x321032a82176a2856194645172518231652121306120321032a86052a251823150212130321032a8659882a58295a285619450434351a25140312130321064a995a832a882a5829575a154a192a14351a251a94121a095a8))).map Grid.toRows)
private def box17503_11_gram1292_run8 : Option (Grid 11) := box17503_11_gram1292_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1292_run8_eq : (box17503_11_gram1292_run0.bind (run row17503Orientation.signs 8 0x321032a82176a2856194645172518231652121306120321032a86052a251823150212130321032a8659882a58295a285619450434351a25140312130321064a995a832a882a5829575a154a192a14351a251a94121a095a8)) = box17503_11_gram1292_run8 := by decide +kernel

private def box17503_11_gram1292_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1292_run8.bind (run row17503Orientation.signs 8 0x321032a82176a2856194645172518231652121306120321032a86052a251823150212130321032a8659882a58295a285619450434351a25140312130321064a995a832a882a58295))).map Grid.toRows)
private def box17503_11_gram1292_run16 : Option (Grid 11) := box17503_11_gram1292_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1292_run16_eq : (box17503_11_gram1292_run8.bind (run row17503Orientation.signs 8 0x321032a82176a2856194645172518231652121306120321032a86052a251823150212130321032a8659882a58295a285619450434351a25140312130321064a995a832a882a58295)) = box17503_11_gram1292_run16 := by decide +kernel

private def box17503_11_gram1292_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1292_run16.bind (run row17503Orientation.signs 8 0x321032a82176a2856194645172518231652121306120321032a86052a251823150212130321032a8659882a58295a285619450434351a251))).map Grid.toRows)
private def box17503_11_gram1292_run24 : Option (Grid 11) := box17503_11_gram1292_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1292_run24_eq : (box17503_11_gram1292_run16.bind (run row17503Orientation.signs 8 0x321032a82176a2856194645172518231652121306120321032a86052a251823150212130321032a8659882a58295a285619450434351a251)) = box17503_11_gram1292_run24 := by decide +kernel

private def box17503_11_gram1292_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1292_run24.bind (run row17503Orientation.signs 8 0x321032a82176a2856194645172518231652121306120321032a86052a251823150212130321032a8))).map Grid.toRows)
private def box17503_11_gram1292_run32 : Option (Grid 11) := box17503_11_gram1292_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1292_run32_eq : (box17503_11_gram1292_run24.bind (run row17503Orientation.signs 8 0x321032a82176a2856194645172518231652121306120321032a86052a251823150212130321032a8)) = box17503_11_gram1292_run32 := by decide +kernel

private def box17503_11_gram1292_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1292_run32.bind (run row17503Orientation.signs 8 0x321032a82176a28561946451725182316521213061203210))).map Grid.toRows)
private def box17503_11_gram1292_run40 : Option (Grid 11) := box17503_11_gram1292_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1292_run40_eq : (box17503_11_gram1292_run32.bind (run row17503Orientation.signs 8 0x321032a82176a28561946451725182316521213061203210)) = box17503_11_gram1292_run40 := by decide +kernel

private def box17503_11_gram1292_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1292_run40.bind (run row17503Orientation.signs 4 0x321032a82176a285))).map Grid.toRows)
private def box17503_11_gram1292_run48 : Option (Grid 11) := box17503_11_gram1292_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1292_run48_eq : (box17503_11_gram1292_run40.bind (run row17503Orientation.signs 4 0x321032a82176a285)) = box17503_11_gram1292_run48 := by decide +kernel

private theorem box17503_11_gram1292_run : box17503_11_gram1290_right.bind (run row17503Orientation.signs 52 0x321032a82176a2856194645172518231652121306120321032a86052a251823150212130321032a8659882a58295a285619450434351a25140312130321064a995a832a882a5829575a154a192a14351a251a94121a095a853a891a851a886a7a285a381a25121a0) = box17503_11_gram1292_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x321032a82176a2856194645172518231652121306120321032a86052a251823150212130321032a8659882a58295a285619450434351a25140312130321064a995a832a882a5829575a154a192a14351a251a94121a095a853a891a851a886a7a285a381a25121a0 box17503_11_gram1292_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x321032a82176a2856194645172518231652121306120321032a86052a251823150212130321032a8659882a58295a285619450434351a25140312130321064a995a832a882a5829575a154a192a14351a251a94121a095a8 box17503_11_gram1292_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x321032a82176a2856194645172518231652121306120321032a86052a251823150212130321032a8659882a58295a285619450434351a25140312130321064a995a832a882a58295 box17503_11_gram1292_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x321032a82176a2856194645172518231652121306120321032a86052a251823150212130321032a8659882a58295a285619450434351a251 box17503_11_gram1292_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x321032a82176a2856194645172518231652121306120321032a86052a251823150212130321032a8 box17503_11_gram1292_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a82176a28561946451725182316521213061203210 box17503_11_gram1292_run40_eq (box17503_11_gram1292_run48_eq))))))

def box17503_11_gram1292 : Tree 11 := .close 52 0x321032a82176a2856194645172518231652121306120321032a86052a251823150212130321032a8659882a58295a285619450434351a25140312130321064a995a832a882a5829575a154a192a14351a251a94121a095a853a891a851a886a7a285a381a25121a0
private theorem box17503_11_gram1292_checked : box17503_11_gram1292.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1290_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1292_run (by decide +kernel)

def box17503_11_gram1290 : Tree 11 := .split 37 0xa25121a08295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a0829592a1a251a041403121a04351a25121a095a853a851a887a174a154a140a1a381a251a941a041 8 10 (-93327434065064) box17503_11_gram1291 box17503_11_gram1292
private theorem box17503_11_gram1290_checked : box17503_11_gram1290.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1289_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1290_run box17503_11_gram1290_left_eq box17503_11_gram1290_right_eq box17503_11_gram1291_checked box17503_11_gram1292_checked

private def box17503_11_gram1293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1289_right.bind (run row17503Orientation.signs 8 0x21a72176a2856194827387a264929172976292a142a1a27172616451a25172513251652121306120321032a842968243605292a142a165714351a251213032104296829532956194504375a154a192a1a25142512130321064a995a85198329592a19381a251a94121a0a21095a853a891a861a851a891a484a1a381a081a941))).map Grid.toRows)
private def box17503_11_gram1293_run0 : Option (Grid 11) := box17503_11_gram1293_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1293_run0_eq : (box17503_11_gram1289_right.bind (run row17503Orientation.signs 8 0x21a72176a2856194827387a264929172976292a142a1a27172616451a25172513251652121306120321032a842968243605292a142a165714351a251213032104296829532956194504375a154a192a1a25142512130321064a995a85198329592a19381a251a94121a0a21095a853a891a861a851a891a484a1a381a081a941)) = box17503_11_gram1293_run0 := by decide +kernel

private def box17503_11_gram1293_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1293_run0.bind (run row17503Orientation.signs 8 0x21a72176a2856194827387a264929172976292a142a1a27172616451a25172513251652121306120321032a842968243605292a142a165714351a251213032104296829532956194504375a154a192a1a25142512130321064a995a85198329592a19381a251a94121a0a21095a853a8))).map Grid.toRows)
private def box17503_11_gram1293_run8 : Option (Grid 11) := box17503_11_gram1293_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1293_run8_eq : (box17503_11_gram1293_run0.bind (run row17503Orientation.signs 8 0x21a72176a2856194827387a264929172976292a142a1a27172616451a25172513251652121306120321032a842968243605292a142a165714351a251213032104296829532956194504375a154a192a1a25142512130321064a995a85198329592a19381a251a94121a0a21095a853a8)) = box17503_11_gram1293_run8 := by decide +kernel

private def box17503_11_gram1293_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1293_run8.bind (run row17503Orientation.signs 8 0x21a72176a2856194827387a264929172976292a142a1a27172616451a25172513251652121306120321032a842968243605292a142a165714351a251213032104296829532956194504375a154a192a1a25142512130321064a995a851983295))).map Grid.toRows)
private def box17503_11_gram1293_run16 : Option (Grid 11) := box17503_11_gram1293_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1293_run16_eq : (box17503_11_gram1293_run8.bind (run row17503Orientation.signs 8 0x21a72176a2856194827387a264929172976292a142a1a27172616451a25172513251652121306120321032a842968243605292a142a165714351a251213032104296829532956194504375a154a192a1a25142512130321064a995a851983295)) = box17503_11_gram1293_run16 := by decide +kernel

private def box17503_11_gram1293_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1293_run16.bind (run row17503Orientation.signs 8 0x21a72176a2856194827387a264929172976292a142a1a27172616451a25172513251652121306120321032a842968243605292a142a165714351a251213032104296829532956194504375a154a192a1))).map Grid.toRows)
private def box17503_11_gram1293_run24 : Option (Grid 11) := box17503_11_gram1293_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1293_run24_eq : (box17503_11_gram1293_run16.bind (run row17503Orientation.signs 8 0x21a72176a2856194827387a264929172976292a142a1a27172616451a25172513251652121306120321032a842968243605292a142a165714351a251213032104296829532956194504375a154a192a1)) = box17503_11_gram1293_run24 := by decide +kernel

private def box17503_11_gram1293_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1293_run24.bind (run row17503Orientation.signs 8 0x21a72176a2856194827387a264929172976292a142a1a27172616451a25172513251652121306120321032a842968243605292a142a165714351a25121303210))).map Grid.toRows)
private def box17503_11_gram1293_run32 : Option (Grid 11) := box17503_11_gram1293_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1293_run32_eq : (box17503_11_gram1293_run24.bind (run row17503Orientation.signs 8 0x21a72176a2856194827387a264929172976292a142a1a27172616451a25172513251652121306120321032a842968243605292a142a165714351a25121303210)) = box17503_11_gram1293_run32 := by decide +kernel

private def box17503_11_gram1293_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1293_run32.bind (run row17503Orientation.signs 8 0x21a72176a2856194827387a264929172976292a142a1a27172616451a25172513251652121306120321032a842968243))).map Grid.toRows)
private def box17503_11_gram1293_run40 : Option (Grid 11) := box17503_11_gram1293_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1293_run40_eq : (box17503_11_gram1293_run32.bind (run row17503Orientation.signs 8 0x21a72176a2856194827387a264929172976292a142a1a27172616451a25172513251652121306120321032a842968243)) = box17503_11_gram1293_run40 := by decide +kernel

private def box17503_11_gram1293_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1293_run40.bind (run row17503Orientation.signs 8 0x21a72176a2856194827387a264929172976292a142a1a27172616451a2517251))).map Grid.toRows)
private def box17503_11_gram1293_run48 : Option (Grid 11) := box17503_11_gram1293_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1293_run48_eq : (box17503_11_gram1293_run40.bind (run row17503Orientation.signs 8 0x21a72176a2856194827387a264929172976292a142a1a27172616451a2517251)) = box17503_11_gram1293_run48 := by decide +kernel

private def box17503_11_gram1293_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1293_run48.bind (run row17503Orientation.signs 8 0x21a72176a2856194827387a264929172))).map Grid.toRows)
private def box17503_11_gram1293_run56 : Option (Grid 11) := box17503_11_gram1293_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1293_run56_eq : (box17503_11_gram1293_run48.bind (run row17503Orientation.signs 8 0x21a72176a2856194827387a264929172)) = box17503_11_gram1293_run56 := by decide +kernel

private theorem box17503_11_gram1293_run : box17503_11_gram1289_right.bind (run row17503Orientation.signs 64 0x21a72176a2856194827387a264929172976292a142a1a27172616451a25172513251652121306120321032a842968243605292a142a165714351a251213032104296829532956194504375a154a192a1a25142512130321064a995a85198329592a19381a251a94121a0a21095a853a891a861a851a891a484a1a381a081a941) = box17503_11_gram1293_run56 :=
  run_from_eq row17503Orientation.signs 8 56 0x21a72176a2856194827387a264929172976292a142a1a27172616451a25172513251652121306120321032a842968243605292a142a165714351a251213032104296829532956194504375a154a192a1a25142512130321064a995a85198329592a19381a251a94121a0a21095a853a891a861a851a891a484a1a381a081a941 box17503_11_gram1293_run0_eq (run_from_eq row17503Orientation.signs 8 48 0x21a72176a2856194827387a264929172976292a142a1a27172616451a25172513251652121306120321032a842968243605292a142a165714351a251213032104296829532956194504375a154a192a1a25142512130321064a995a85198329592a19381a251a94121a0a21095a853a8 box17503_11_gram1293_run8_eq (run_from_eq row17503Orientation.signs 8 40 0x21a72176a2856194827387a264929172976292a142a1a27172616451a25172513251652121306120321032a842968243605292a142a165714351a251213032104296829532956194504375a154a192a1a25142512130321064a995a851983295 box17503_11_gram1293_run16_eq (run_from_eq row17503Orientation.signs 8 32 0x21a72176a2856194827387a264929172976292a142a1a27172616451a25172513251652121306120321032a842968243605292a142a165714351a251213032104296829532956194504375a154a192a1 box17503_11_gram1293_run24_eq (run_from_eq row17503Orientation.signs 8 24 0x21a72176a2856194827387a264929172976292a142a1a27172616451a25172513251652121306120321032a842968243605292a142a165714351a25121303210 box17503_11_gram1293_run32_eq (run_from_eq row17503Orientation.signs 8 16 0x21a72176a2856194827387a264929172976292a142a1a27172616451a25172513251652121306120321032a842968243 box17503_11_gram1293_run40_eq (run_from_eq row17503Orientation.signs 8 8 0x21a72176a2856194827387a264929172976292a142a1a27172616451a2517251 box17503_11_gram1293_run48_eq (box17503_11_gram1293_run56_eq)))))))

def box17503_11_gram1293 : Tree 11 := .close 64 0x21a72176a2856194827387a264929172976292a142a1a27172616451a25172513251652121306120321032a842968243605292a142a165714351a251213032104296829532956194504375a154a192a1a25142512130321064a995a85198329592a19381a251a94121a0a21095a853a891a861a851a891a484a1a381a081a941
private theorem box17503_11_gram1293_checked : box17503_11_gram1293.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1289_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1293_run (by decide +kernel)

def box17503_11_gram1289 : Tree 11 := .split 19 0xa251215050a8a041403151984381904195a891a8954384a150a140a193814381a08184318031 1 10 (118280064807941) box17503_11_gram1290 box17503_11_gram1293
private theorem box17503_11_gram1289_checked : box17503_11_gram1289.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1281_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1289_run box17503_11_gram1289_left_eq box17503_11_gram1289_right_eq box17503_11_gram1290_checked box17503_11_gram1293_checked

def box17503_11_gram1281 : Tree 11 := .split 9 0x745175a154a1a94175a853a891a851a884a1 1 8 (187267179800668) box17503_11_gram1282 box17503_11_gram1289
theorem box17503_11_gram1281_checked : box17503_11_gram1281.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1280_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1281_run box17503_11_gram1281_left_eq box17503_11_gram1281_right_eq box17503_11_gram1282_checked box17503_11_gram1289_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
