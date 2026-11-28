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
private def box17503_10_gram1226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1204_right.bind (run row17503Orientation.signs 3 0x91a451a4a371))).map Grid.toRows)
private def box17503_10_gram1226_run0 : Option (Grid 11) := box17503_10_gram1226_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1226_run0_eq : (box17503_10_gram1204_right.bind (run row17503Orientation.signs 3 0x91a451a4a371)) = box17503_10_gram1226_run0 := by decide +kernel

private theorem box17503_10_gram1226_run : box17503_10_gram1204_right.bind (run row17503Orientation.signs 3 0x91a451a4a371) = box17503_10_gram1226_run0 :=
  box17503_10_gram1226_run0_eq

private def box17503_10_gram1226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1226_run0 0 0 8 10 (-86218335450391) false).map Grid.toRows)
private def box17503_10_gram1226_left : Option (Grid 11) := box17503_10_gram1226_leftRows.map Grid.ofRows
private theorem box17503_10_gram1226_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1226_run0 0 0 8 10 (-86218335450391) false = box17503_10_gram1226_left := by decide +kernel

private def box17503_10_gram1226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1226_run0 0 0 8 10 (-86218335450391) true).map Grid.toRows)
private def box17503_10_gram1226_right : Option (Grid 11) := box17503_10_gram1226_rightRows.map Grid.ofRows
private theorem box17503_10_gram1226_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1226_run0 0 0 8 10 (-86218335450391) true = box17503_10_gram1226_right := by decide +kernel

private def box17503_10_gram1227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1226_left.bind (run row17503Orientation.signs 8 0x745175a154a1a94175a853a891a851a884a1))).map Grid.toRows)
private def box17503_10_gram1227_run0 : Option (Grid 11) := box17503_10_gram1227_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1227_run0_eq : (box17503_10_gram1226_left.bind (run row17503Orientation.signs 8 0x745175a154a1a94175a853a891a851a884a1)) = box17503_10_gram1227_run0 := by decide +kernel

private def box17503_10_gram1227_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1227_run0.bind (run row17503Orientation.signs 1 0x7451))).map Grid.toRows)
private def box17503_10_gram1227_run8 : Option (Grid 11) := box17503_10_gram1227_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1227_run8_eq : (box17503_10_gram1227_run0.bind (run row17503Orientation.signs 1 0x7451)) = box17503_10_gram1227_run8 := by decide +kernel

private theorem box17503_10_gram1227_run : box17503_10_gram1226_left.bind (run row17503Orientation.signs 9 0x745175a154a1a94175a853a891a851a884a1) = box17503_10_gram1227_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x745175a154a1a94175a853a891a851a884a1 box17503_10_gram1227_run0_eq (box17503_10_gram1227_run8_eq)

private def box17503_10_gram1227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1227_run8 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram1227_left : Option (Grid 11) := box17503_10_gram1227_leftRows.map Grid.ofRows
private theorem box17503_10_gram1227_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1227_run8 0 0 1 8 (186794272551659) false = box17503_10_gram1227_left := by decide +kernel

private def box17503_10_gram1227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1227_run8 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram1227_right : Option (Grid 11) := box17503_10_gram1227_rightRows.map Grid.ofRows
private theorem box17503_10_gram1227_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1227_run8 0 0 1 8 (186794272551659) true = box17503_10_gram1227_right := by decide +kernel

private def box17503_10_gram1228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1227_left.bind (run row17503Orientation.signs 3 0xa38193818031))).map Grid.toRows)
private def box17503_10_gram1228_run0 : Option (Grid 11) := box17503_10_gram1228_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1228_run0_eq : (box17503_10_gram1227_left.bind (run row17503Orientation.signs 3 0xa38193818031)) = box17503_10_gram1228_run0 := by decide +kernel

private theorem box17503_10_gram1228_run : box17503_10_gram1227_left.bind (run row17503Orientation.signs 3 0xa38193818031) = box17503_10_gram1228_run0 :=
  box17503_10_gram1228_run0_eq

private def box17503_10_gram1228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1228_run0 0 0 1 10 (117531644952031) false).map Grid.toRows)
private def box17503_10_gram1228_left : Option (Grid 11) := box17503_10_gram1228_leftRows.map Grid.ofRows
private theorem box17503_10_gram1228_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1228_run0 0 0 1 10 (117531644952031) false = box17503_10_gram1228_left := by decide +kernel

private def box17503_10_gram1228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1228_run0 0 0 1 10 (117531644952031) true).map Grid.toRows)
private def box17503_10_gram1228_right : Option (Grid 11) := box17503_10_gram1228_rightRows.map Grid.ofRows
private theorem box17503_10_gram1228_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1228_run0 0 0 1 10 (117531644952031) true = box17503_10_gram1228_right := by decide +kernel

private def box17503_10_gram1229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1228_left.bind (run row17503Orientation.signs 8 0x75a14381a25151a897a187a184a1a081a031))).map Grid.toRows)
private def box17503_10_gram1229_run0 : Option (Grid 11) := box17503_10_gram1229_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1229_run0_eq : (box17503_10_gram1228_left.bind (run row17503Orientation.signs 8 0x75a14381a25151a897a187a184a1a081a031)) = box17503_10_gram1229_run0 := by decide +kernel

private def box17503_10_gram1229_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1229_run0.bind (run row17503Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box17503_10_gram1229_run8 : Option (Grid 11) := box17503_10_gram1229_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1229_run8_eq : (box17503_10_gram1229_run0.bind (run row17503Orientation.signs 1 0x75a1)) = box17503_10_gram1229_run8 := by decide +kernel

private theorem box17503_10_gram1229_run : box17503_10_gram1228_left.bind (run row17503Orientation.signs 9 0x75a14381a25151a897a187a184a1a081a031) = box17503_10_gram1229_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x75a14381a25151a897a187a184a1a081a031 box17503_10_gram1229_run0_eq (box17503_10_gram1229_run8_eq)

private def box17503_10_gram1229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1229_run8 0 0 8 10 (-92480997350719) false).map Grid.toRows)
private def box17503_10_gram1229_left : Option (Grid 11) := box17503_10_gram1229_leftRows.map Grid.ofRows
private theorem box17503_10_gram1229_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1229_run8 0 0 8 10 (-92480997350719) false = box17503_10_gram1229_left := by decide +kernel

private def box17503_10_gram1229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1229_run8 0 0 8 10 (-92480997350719) true).map Grid.toRows)
private def box17503_10_gram1229_right : Option (Grid 11) := box17503_10_gram1229_rightRows.map Grid.ofRows
private theorem box17503_10_gram1229_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1229_run8 0 0 8 10 (-92480997350719) true = box17503_10_gram1229_right := by decide +kernel

private def box17503_10_gram1230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1229_left.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a2517251213061203210729692769543605275a154a192a1a25172513251a94121a053a891a851a850a8a381a081a25121a0))).map Grid.toRows)
private def box17503_10_gram1230_run0 : Option (Grid 11) := box17503_10_gram1230_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1230_run0_eq : (box17503_10_gram1229_left.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a2517251213061203210729692769543605275a154a192a1a25172513251a94121a053a891a851a850a8a381a081a25121a0)) = box17503_10_gram1230_run0 := by decide +kernel

private def box17503_10_gram1230_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1230_run0.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a2517251213061203210729692769543605275a154a192a1a25172513251a94121a0))).map Grid.toRows)
private def box17503_10_gram1230_run8 : Option (Grid 11) := box17503_10_gram1230_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1230_run8_eq : (box17503_10_gram1230_run0.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a2517251213061203210729692769543605275a154a192a1a25172513251a94121a0)) = box17503_10_gram1230_run8 := by decide +kernel

private def box17503_10_gram1230_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1230_run8.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a25172512130612032107296927695436052))).map Grid.toRows)
private def box17503_10_gram1230_run16 : Option (Grid 11) := box17503_10_gram1230_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1230_run16_eq : (box17503_10_gram1230_run8.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a25172512130612032107296927695436052)) = box17503_10_gram1230_run16 := by decide +kernel

private def box17503_10_gram1230_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1230_run16.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a251))).map Grid.toRows)
private def box17503_10_gram1230_run24 : Option (Grid 11) := box17503_10_gram1230_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1230_run24_eq : (box17503_10_gram1230_run16.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a251)) = box17503_10_gram1230_run24 := by decide +kernel

private theorem box17503_10_gram1230_run : box17503_10_gram1229_left.bind (run row17503Orientation.signs 32 0x21766194645391a26592637292a1a2517251213061203210729692769543605275a154a192a1a25172513251a94121a053a891a851a850a8a381a081a25121a0) = box17503_10_gram1230_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x21766194645391a26592637292a1a2517251213061203210729692769543605275a154a192a1a25172513251a94121a053a891a851a850a8a381a081a25121a0 box17503_10_gram1230_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x21766194645391a26592637292a1a2517251213061203210729692769543605275a154a192a1a25172513251a94121a0 box17503_10_gram1230_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x21766194645391a26592637292a1a25172512130612032107296927695436052 box17503_10_gram1230_run16_eq (box17503_10_gram1230_run24_eq)))

def box17503_10_gram1230 : Tree 11 := .close 32 0x21766194645391a26592637292a1a2517251213061203210729692769543605275a154a192a1a25172513251a94121a053a891a851a850a8a381a081a25121a0
private theorem box17503_10_gram1230_checked : box17503_10_gram1230.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1229_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1230_run (by decide +kernel)

private def box17503_10_gram1231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1229_right.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a9434381a251725121a097a893a851a8918487a3a94384a1a381a081a25121a0))).map Grid.toRows)
private def box17503_10_gram1231_run0 : Option (Grid 11) := box17503_10_gram1231_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1231_run0_eq : (box17503_10_gram1229_right.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a9434381a251725121a097a893a851a8918487a3a94384a1a381a081a25121a0)) = box17503_10_gram1231_run0 := by decide +kernel

private def box17503_10_gram1231_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1231_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a9434381a251725121a097a893a851a8))).map Grid.toRows)
private def box17503_10_gram1231_run8 : Option (Grid 11) := box17503_10_gram1231_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1231_run8_eq : (box17503_10_gram1231_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a9434381a251725121a097a893a851a8)) = box17503_10_gram1231_run8 := by decide +kernel

private def box17503_10_gram1231_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1231_run8.bind (run row17503Orientation.signs 5 0x321032a921a993a89276))).map Grid.toRows)
private def box17503_10_gram1231_run16 : Option (Grid 11) := box17503_10_gram1231_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1231_run16_eq : (box17503_10_gram1231_run8.bind (run row17503Orientation.signs 5 0x321032a921a993a89276)) = box17503_10_gram1231_run16 := by decide +kernel

private theorem box17503_10_gram1231_run : box17503_10_gram1229_right.bind (run row17503Orientation.signs 21 0x321032a921a993a89276a9434381a251725121a097a893a851a8918487a3a94384a1a381a081a25121a0) = box17503_10_gram1231_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x321032a921a993a89276a9434381a251725121a097a893a851a8918487a3a94384a1a381a081a25121a0 box17503_10_gram1231_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x321032a921a993a89276a9434381a251725121a097a893a851a8 box17503_10_gram1231_run8_eq (box17503_10_gram1231_run16_eq))

def box17503_10_gram1231 : Tree 11 := .close 21 0x321032a921a993a89276a9434381a251725121a097a893a851a8918487a3a94384a1a381a081a25121a0
private theorem box17503_10_gram1231_checked : box17503_10_gram1231.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1229_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1231_run (by decide +kernel)

def box17503_10_gram1229 : Tree 11 := .split 9 0x75a14381a25151a897a187a184a1a081a031 8 10 (-92480997350719) box17503_10_gram1230 box17503_10_gram1231
private theorem box17503_10_gram1229_checked : box17503_10_gram1229.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1228_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1229_run box17503_10_gram1229_left_eq box17503_10_gram1229_right_eq box17503_10_gram1230_checked box17503_10_gram1231_checked

private def box17503_10_gram1232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1228_right.bind (run row17503Orientation.signs 8 0xa25195434381a081a941a03191a851a891a4a381))).map Grid.toRows)
private def box17503_10_gram1232_run0 : Option (Grid 11) := box17503_10_gram1232_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1232_run0_eq : (box17503_10_gram1228_right.bind (run row17503Orientation.signs 8 0xa25195434381a081a941a03191a851a891a4a381)) = box17503_10_gram1232_run0 := by decide +kernel

private def box17503_10_gram1232_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1232_run0.bind (run row17503Orientation.signs 2 0xa2519543))).map Grid.toRows)
private def box17503_10_gram1232_run8 : Option (Grid 11) := box17503_10_gram1232_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1232_run8_eq : (box17503_10_gram1232_run0.bind (run row17503Orientation.signs 2 0xa2519543)) = box17503_10_gram1232_run8 := by decide +kernel

private theorem box17503_10_gram1232_run : box17503_10_gram1228_right.bind (run row17503Orientation.signs 10 0xa25195434381a081a941a03191a851a891a4a381) = box17503_10_gram1232_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa25195434381a081a941a03191a851a891a4a381 box17503_10_gram1232_run0_eq (box17503_10_gram1232_run8_eq)

private def box17503_10_gram1232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1232_run8 0 0 8 10 (-92480997350719) false).map Grid.toRows)
private def box17503_10_gram1232_left : Option (Grid 11) := box17503_10_gram1232_leftRows.map Grid.ofRows
private theorem box17503_10_gram1232_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1232_run8 0 0 8 10 (-92480997350719) false = box17503_10_gram1232_left := by decide +kernel

private def box17503_10_gram1232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1232_run8 0 0 8 10 (-92480997350719) true).map Grid.toRows)
private def box17503_10_gram1232_right : Option (Grid 11) := box17503_10_gram1232_rightRows.map Grid.ofRows
private theorem box17503_10_gram1232_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1232_run8 0 0 8 10 (-92480997350719) true = box17503_10_gram1232_right := by decide +kernel

private def box17503_10_gram1233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1232_left.bind (run row17503Orientation.signs 8 0x21646154429364926482617286526452615292a142a1a2717261a251725142518231652121306120321032a87296429682a582956194605292a14351a2512130321064a995a893a875a154a13251a941503121a053a891a851a884a1a381a081a25121a0))).map Grid.toRows)
private def box17503_10_gram1233_run0 : Option (Grid 11) := box17503_10_gram1233_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1233_run0_eq : (box17503_10_gram1232_left.bind (run row17503Orientation.signs 8 0x21646154429364926482617286526452615292a142a1a2717261a251725142518231652121306120321032a87296429682a582956194605292a14351a2512130321064a995a893a875a154a13251a941503121a053a891a851a884a1a381a081a25121a0)) = box17503_10_gram1233_run0 := by decide +kernel

private def box17503_10_gram1233_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1233_run0.bind (run row17503Orientation.signs 8 0x21646154429364926482617286526452615292a142a1a2717261a251725142518231652121306120321032a87296429682a582956194605292a14351a2512130321064a995a893a875a154a13251a941503121a0))).map Grid.toRows)
private def box17503_10_gram1233_run8 : Option (Grid 11) := box17503_10_gram1233_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1233_run8_eq : (box17503_10_gram1233_run0.bind (run row17503Orientation.signs 8 0x21646154429364926482617286526452615292a142a1a2717261a251725142518231652121306120321032a87296429682a582956194605292a14351a2512130321064a995a893a875a154a13251a941503121a0)) = box17503_10_gram1233_run8 := by decide +kernel

private def box17503_10_gram1233_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1233_run8.bind (run row17503Orientation.signs 8 0x21646154429364926482617286526452615292a142a1a2717261a251725142518231652121306120321032a87296429682a582956194605292a14351a2512130321064a9))).map Grid.toRows)
private def box17503_10_gram1233_run16 : Option (Grid 11) := box17503_10_gram1233_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1233_run16_eq : (box17503_10_gram1233_run8.bind (run row17503Orientation.signs 8 0x21646154429364926482617286526452615292a142a1a2717261a251725142518231652121306120321032a87296429682a582956194605292a14351a2512130321064a9)) = box17503_10_gram1233_run16 := by decide +kernel

private def box17503_10_gram1233_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1233_run16.bind (run row17503Orientation.signs 8 0x21646154429364926482617286526452615292a142a1a2717261a251725142518231652121306120321032a87296429682a58295))).map Grid.toRows)
private def box17503_10_gram1233_run24 : Option (Grid 11) := box17503_10_gram1233_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1233_run24_eq : (box17503_10_gram1233_run16.bind (run row17503Orientation.signs 8 0x21646154429364926482617286526452615292a142a1a2717261a251725142518231652121306120321032a87296429682a58295)) = box17503_10_gram1233_run24 := by decide +kernel

private def box17503_10_gram1233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1233_run24.bind (run row17503Orientation.signs 8 0x21646154429364926482617286526452615292a142a1a2717261a2517251425182316521))).map Grid.toRows)
private def box17503_10_gram1233_run32 : Option (Grid 11) := box17503_10_gram1233_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1233_run32_eq : (box17503_10_gram1233_run24.bind (run row17503Orientation.signs 8 0x21646154429364926482617286526452615292a142a1a2717261a2517251425182316521)) = box17503_10_gram1233_run32 := by decide +kernel

private def box17503_10_gram1233_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1233_run32.bind (run row17503Orientation.signs 8 0x21646154429364926482617286526452615292a1))).map Grid.toRows)
private def box17503_10_gram1233_run40 : Option (Grid 11) := box17503_10_gram1233_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1233_run40_eq : (box17503_10_gram1233_run32.bind (run row17503Orientation.signs 8 0x21646154429364926482617286526452615292a1)) = box17503_10_gram1233_run40 := by decide +kernel

private def box17503_10_gram1233_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1233_run40.bind (run row17503Orientation.signs 2 0x21646154))).map Grid.toRows)
private def box17503_10_gram1233_run48 : Option (Grid 11) := box17503_10_gram1233_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1233_run48_eq : (box17503_10_gram1233_run40.bind (run row17503Orientation.signs 2 0x21646154)) = box17503_10_gram1233_run48 := by decide +kernel

private theorem box17503_10_gram1233_run : box17503_10_gram1232_left.bind (run row17503Orientation.signs 50 0x21646154429364926482617286526452615292a142a1a2717261a251725142518231652121306120321032a87296429682a582956194605292a14351a2512130321064a995a893a875a154a13251a941503121a053a891a851a884a1a381a081a25121a0) = box17503_10_gram1233_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x21646154429364926482617286526452615292a142a1a2717261a251725142518231652121306120321032a87296429682a582956194605292a14351a2512130321064a995a893a875a154a13251a941503121a053a891a851a884a1a381a081a25121a0 box17503_10_gram1233_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x21646154429364926482617286526452615292a142a1a2717261a251725142518231652121306120321032a87296429682a582956194605292a14351a2512130321064a995a893a875a154a13251a941503121a0 box17503_10_gram1233_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x21646154429364926482617286526452615292a142a1a2717261a251725142518231652121306120321032a87296429682a582956194605292a14351a2512130321064a9 box17503_10_gram1233_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x21646154429364926482617286526452615292a142a1a2717261a251725142518231652121306120321032a87296429682a58295 box17503_10_gram1233_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x21646154429364926482617286526452615292a142a1a2717261a2517251425182316521 box17503_10_gram1233_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x21646154429364926482617286526452615292a1 box17503_10_gram1233_run40_eq (box17503_10_gram1233_run48_eq))))))

def box17503_10_gram1233 : Tree 11 := .close 50 0x21646154429364926482617286526452615292a142a1a2717261a251725142518231652121306120321032a87296429682a582956194605292a14351a2512130321064a995a893a875a154a13251a941503121a053a891a851a884a1a381a081a25121a0
private theorem box17503_10_gram1233_checked : box17503_10_gram1233.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1232_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1233_run (by decide +kernel)

private def box17503_10_gram1234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1232_right.bind (run row17503Orientation.signs 8 0x21a4429392a1a2512130321093a832a8429882a5829592a1a2512130321095a8a9434381325121a093a853a851a884a1a381a081a25121a0))).map Grid.toRows)
private def box17503_10_gram1234_run0 : Option (Grid 11) := box17503_10_gram1234_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1234_run0_eq : (box17503_10_gram1232_right.bind (run row17503Orientation.signs 8 0x21a4429392a1a2512130321093a832a8429882a5829592a1a2512130321095a8a9434381325121a093a853a851a884a1a381a081a25121a0)) = box17503_10_gram1234_run0 := by decide +kernel

private def box17503_10_gram1234_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1234_run0.bind (run row17503Orientation.signs 8 0x21a4429392a1a2512130321093a832a8429882a5829592a1a2512130321095a8a9434381325121a0))).map Grid.toRows)
private def box17503_10_gram1234_run8 : Option (Grid 11) := box17503_10_gram1234_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1234_run8_eq : (box17503_10_gram1234_run0.bind (run row17503Orientation.signs 8 0x21a4429392a1a2512130321093a832a8429882a5829592a1a2512130321095a8a9434381325121a0)) = box17503_10_gram1234_run8 := by decide +kernel

private def box17503_10_gram1234_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1234_run8.bind (run row17503Orientation.signs 8 0x21a4429392a1a2512130321093a832a8429882a5829592a1))).map Grid.toRows)
private def box17503_10_gram1234_run16 : Option (Grid 11) := box17503_10_gram1234_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1234_run16_eq : (box17503_10_gram1234_run8.bind (run row17503Orientation.signs 8 0x21a4429392a1a2512130321093a832a8429882a5829592a1)) = box17503_10_gram1234_run16 := by decide +kernel

private def box17503_10_gram1234_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1234_run16.bind (run row17503Orientation.signs 4 0x21a4429392a1a251))).map Grid.toRows)
private def box17503_10_gram1234_run24 : Option (Grid 11) := box17503_10_gram1234_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1234_run24_eq : (box17503_10_gram1234_run16.bind (run row17503Orientation.signs 4 0x21a4429392a1a251)) = box17503_10_gram1234_run24 := by decide +kernel

private theorem box17503_10_gram1234_run : box17503_10_gram1232_right.bind (run row17503Orientation.signs 28 0x21a4429392a1a2512130321093a832a8429882a5829592a1a2512130321095a8a9434381325121a093a853a851a884a1a381a081a25121a0) = box17503_10_gram1234_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x21a4429392a1a2512130321093a832a8429882a5829592a1a2512130321095a8a9434381325121a093a853a851a884a1a381a081a25121a0 box17503_10_gram1234_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x21a4429392a1a2512130321093a832a8429882a5829592a1a2512130321095a8a9434381325121a0 box17503_10_gram1234_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x21a4429392a1a2512130321093a832a8429882a5829592a1 box17503_10_gram1234_run16_eq (box17503_10_gram1234_run24_eq)))

def box17503_10_gram1234 : Tree 11 := .close 28 0x21a4429392a1a2512130321093a832a8429882a5829592a1a2512130321095a8a9434381325121a093a853a851a884a1a381a081a25121a0
private theorem box17503_10_gram1234_checked : box17503_10_gram1234.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1232_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1234_run (by decide +kernel)

def box17503_10_gram1232 : Tree 11 := .split 10 0xa25195434381a081a941a03191a851a891a4a381 8 10 (-92480997350719) box17503_10_gram1233 box17503_10_gram1234
private theorem box17503_10_gram1232_checked : box17503_10_gram1232.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1228_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1232_run box17503_10_gram1232_left_eq box17503_10_gram1232_right_eq box17503_10_gram1233_checked box17503_10_gram1234_checked

def box17503_10_gram1228 : Tree 11 := .split 3 0xa38193818031 1 10 (117531644952031) box17503_10_gram1229 box17503_10_gram1232
private theorem box17503_10_gram1228_checked : box17503_10_gram1228.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1227_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1228_run box17503_10_gram1228_left_eq box17503_10_gram1228_right_eq box17503_10_gram1229_checked box17503_10_gram1232_checked

private def box17503_10_gram1235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1227_right.bind (run row17503Orientation.signs 8 0x40315198438195a891a8954384a193814381a08184318031))).map Grid.toRows)
private def box17503_10_gram1235_run0 : Option (Grid 11) := box17503_10_gram1235_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1235_run0_eq : (box17503_10_gram1227_right.bind (run row17503Orientation.signs 8 0x40315198438195a891a8954384a193814381a08184318031)) = box17503_10_gram1235_run0 := by decide +kernel

private def box17503_10_gram1235_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1235_run0.bind (run row17503Orientation.signs 4 0x40315198438195a8))).map Grid.toRows)
private def box17503_10_gram1235_run8 : Option (Grid 11) := box17503_10_gram1235_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1235_run8_eq : (box17503_10_gram1235_run0.bind (run row17503Orientation.signs 4 0x40315198438195a8)) = box17503_10_gram1235_run8 := by decide +kernel

private theorem box17503_10_gram1235_run : box17503_10_gram1227_right.bind (run row17503Orientation.signs 12 0x40315198438195a891a8954384a193814381a08184318031) = box17503_10_gram1235_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x40315198438195a891a8954384a193814381a08184318031 box17503_10_gram1235_run0_eq (box17503_10_gram1235_run8_eq)

private def box17503_10_gram1235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1235_run8 0 0 1 10 (117531644952031) false).map Grid.toRows)
private def box17503_10_gram1235_left : Option (Grid 11) := box17503_10_gram1235_leftRows.map Grid.ofRows
private theorem box17503_10_gram1235_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1235_run8 0 0 1 10 (117531644952031) false = box17503_10_gram1235_left := by decide +kernel

private def box17503_10_gram1235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1235_run8 0 0 1 10 (117531644952031) true).map Grid.toRows)
private def box17503_10_gram1235_right : Option (Grid 11) := box17503_10_gram1235_rightRows.map Grid.ofRows
private theorem box17503_10_gram1235_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1235_run8 0 0 1 10 (117531644952031) true = box17503_10_gram1235_right := by decide +kernel

private def box17503_10_gram1236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1235_left.bind (run row17503Orientation.signs 8 0x8295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a0829592a1a25121a0a285829592a1a25121a0a251a041403121505043435154a195a853a851a897a174a140a1a381a941))).map Grid.toRows)
private def box17503_10_gram1236_run0 : Option (Grid 11) := box17503_10_gram1236_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1236_run0_eq : (box17503_10_gram1235_left.bind (run row17503Orientation.signs 8 0x8295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a0829592a1a25121a0a285829592a1a25121a0a251a041403121505043435154a195a853a851a897a174a140a1a381a941)) = box17503_10_gram1236_run0 := by decide +kernel

private def box17503_10_gram1236_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1236_run0.bind (run row17503Orientation.signs 8 0x8295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a0829592a1a25121a0a285829592a1a25121a0a251a041403121505043435154a1))).map Grid.toRows)
private def box17503_10_gram1236_run8 : Option (Grid 11) := box17503_10_gram1236_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1236_run8_eq : (box17503_10_gram1236_run0.bind (run row17503Orientation.signs 8 0x8295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a0829592a1a25121a0a285829592a1a25121a0a251a041403121505043435154a1)) = box17503_10_gram1236_run8 := by decide +kernel

private def box17503_10_gram1236_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1236_run8.bind (run row17503Orientation.signs 8 0x8295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a0829592a1a25121a0a285829592a1a251))).map Grid.toRows)
private def box17503_10_gram1236_run16 : Option (Grid 11) := box17503_10_gram1236_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1236_run16_eq : (box17503_10_gram1236_run8.bind (run row17503Orientation.signs 8 0x8295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a0829592a1a25121a0a285829592a1a251)) = box17503_10_gram1236_run16 := by decide +kernel

private def box17503_10_gram1236_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1236_run16.bind (run row17503Orientation.signs 8 0x8295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a0))).map Grid.toRows)
private def box17503_10_gram1236_run24 : Option (Grid 11) := box17503_10_gram1236_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1236_run24_eq : (box17503_10_gram1236_run16.bind (run row17503Orientation.signs 8 0x8295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a0)) = box17503_10_gram1236_run24 := by decide +kernel

private def box17503_10_gram1236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1236_run24.bind (run row17503Orientation.signs 8 0x8295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a08295a285))).map Grid.toRows)
private def box17503_10_gram1236_run32 : Option (Grid 11) := box17503_10_gram1236_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1236_run32_eq : (box17503_10_gram1236_run24.bind (run row17503Orientation.signs 8 0x8295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a08295a285)) = box17503_10_gram1236_run32 := by decide +kernel

private def box17503_10_gram1236_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1236_run32.bind (run row17503Orientation.signs 8 0x8295a28592a1a25121a08295a28592a1a251))).map Grid.toRows)
private def box17503_10_gram1236_run40 : Option (Grid 11) := box17503_10_gram1236_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1236_run40_eq : (box17503_10_gram1236_run32.bind (run row17503Orientation.signs 8 0x8295a28592a1a25121a08295a28592a1a251)) = box17503_10_gram1236_run40 := by decide +kernel

private def box17503_10_gram1236_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1236_run40.bind (run row17503Orientation.signs 1 0x8295))).map Grid.toRows)
private def box17503_10_gram1236_run48 : Option (Grid 11) := box17503_10_gram1236_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1236_run48_eq : (box17503_10_gram1236_run40.bind (run row17503Orientation.signs 1 0x8295)) = box17503_10_gram1236_run48 := by decide +kernel

private theorem box17503_10_gram1236_run : box17503_10_gram1235_left.bind (run row17503Orientation.signs 49 0x8295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a0829592a1a25121a0a285829592a1a25121a0a251a041403121505043435154a195a853a851a897a174a140a1a381a941) = box17503_10_gram1236_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x8295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a0829592a1a25121a0a285829592a1a25121a0a251a041403121505043435154a195a853a851a897a174a140a1a381a941 box17503_10_gram1236_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x8295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a0829592a1a25121a0a285829592a1a25121a0a251a041403121505043435154a1 box17503_10_gram1236_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x8295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a0829592a1a25121a0a285829592a1a251 box17503_10_gram1236_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x8295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a0 box17503_10_gram1236_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x8295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a08295a285 box17503_10_gram1236_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x8295a28592a1a25121a08295a28592a1a251 box17503_10_gram1236_run40_eq (box17503_10_gram1236_run48_eq))))))

private def box17503_10_gram1236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1236_run48 0 0 8 10 (-92480997350719) false).map Grid.toRows)
private def box17503_10_gram1236_left : Option (Grid 11) := box17503_10_gram1236_leftRows.map Grid.ofRows
private theorem box17503_10_gram1236_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1236_run48 0 0 8 10 (-92480997350719) false = box17503_10_gram1236_left := by decide +kernel

private def box17503_10_gram1236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1236_run48 0 0 8 10 (-92480997350719) true).map Grid.toRows)
private def box17503_10_gram1236_right : Option (Grid 11) := box17503_10_gram1236_rightRows.map Grid.ofRows
private theorem box17503_10_gram1236_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1236_run48 0 0 8 10 (-92480997350719) true = box17503_10_gram1236_right := by decide +kernel

private def box17503_10_gram1237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1236_left.bind (run row17503Orientation.signs 8 0x21766194645343517251652121306120321032a882a582956194605275a154a1a2512130321064a995a8659851983295504354a192a193814351a94121a0a21095a853a891a851a8a381a081))).map Grid.toRows)
private def box17503_10_gram1237_run0 : Option (Grid 11) := box17503_10_gram1237_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1237_run0_eq : (box17503_10_gram1236_left.bind (run row17503Orientation.signs 8 0x21766194645343517251652121306120321032a882a582956194605275a154a1a2512130321064a995a8659851983295504354a192a193814351a94121a0a21095a853a891a851a8a381a081)) = box17503_10_gram1237_run0 := by decide +kernel

private def box17503_10_gram1237_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1237_run0.bind (run row17503Orientation.signs 8 0x21766194645343517251652121306120321032a882a582956194605275a154a1a2512130321064a995a8659851983295504354a192a193814351a941))).map Grid.toRows)
private def box17503_10_gram1237_run8 : Option (Grid 11) := box17503_10_gram1237_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1237_run8_eq : (box17503_10_gram1237_run0.bind (run row17503Orientation.signs 8 0x21766194645343517251652121306120321032a882a582956194605275a154a1a2512130321064a995a8659851983295504354a192a193814351a941)) = box17503_10_gram1237_run8 := by decide +kernel

private def box17503_10_gram1237_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1237_run8.bind (run row17503Orientation.signs 8 0x21766194645343517251652121306120321032a882a582956194605275a154a1a2512130321064a995a86598))).map Grid.toRows)
private def box17503_10_gram1237_run16 : Option (Grid 11) := box17503_10_gram1237_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1237_run16_eq : (box17503_10_gram1237_run8.bind (run row17503Orientation.signs 8 0x21766194645343517251652121306120321032a882a582956194605275a154a1a2512130321064a995a86598)) = box17503_10_gram1237_run16 := by decide +kernel

private def box17503_10_gram1237_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1237_run16.bind (run row17503Orientation.signs 8 0x21766194645343517251652121306120321032a882a5829561946052))).map Grid.toRows)
private def box17503_10_gram1237_run24 : Option (Grid 11) := box17503_10_gram1237_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1237_run24_eq : (box17503_10_gram1237_run16.bind (run row17503Orientation.signs 8 0x21766194645343517251652121306120321032a882a5829561946052)) = box17503_10_gram1237_run24 := by decide +kernel

private def box17503_10_gram1237_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1237_run24.bind (run row17503Orientation.signs 6 0x217661946453435172516521))).map Grid.toRows)
private def box17503_10_gram1237_run32 : Option (Grid 11) := box17503_10_gram1237_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1237_run32_eq : (box17503_10_gram1237_run24.bind (run row17503Orientation.signs 6 0x217661946453435172516521)) = box17503_10_gram1237_run32 := by decide +kernel

private theorem box17503_10_gram1237_run : box17503_10_gram1236_left.bind (run row17503Orientation.signs 38 0x21766194645343517251652121306120321032a882a582956194605275a154a1a2512130321064a995a8659851983295504354a192a193814351a94121a0a21095a853a891a851a8a381a081) = box17503_10_gram1237_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x21766194645343517251652121306120321032a882a582956194605275a154a1a2512130321064a995a8659851983295504354a192a193814351a94121a0a21095a853a891a851a8a381a081 box17503_10_gram1237_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x21766194645343517251652121306120321032a882a582956194605275a154a1a2512130321064a995a8659851983295504354a192a193814351a941 box17503_10_gram1237_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x21766194645343517251652121306120321032a882a582956194605275a154a1a2512130321064a995a86598 box17503_10_gram1237_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x21766194645343517251652121306120321032a882a5829561946052 box17503_10_gram1237_run24_eq (box17503_10_gram1237_run32_eq))))

def box17503_10_gram1237 : Tree 11 := .close 38 0x21766194645343517251652121306120321032a882a582956194605275a154a1a2512130321064a995a8659851983295504354a192a193814351a94121a0a21095a853a891a851a8a381a081
private theorem box17503_10_gram1237_checked : box17503_10_gram1237.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1236_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1237_run (by decide +kernel)

private def box17503_10_gram1238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1236_right.bind (run row17503Orientation.signs 8 0x842082a992764276a28564536592637292a17261a2517251425132518231403121306120321032a8729682a58295a2856194605292a14351a2512130321064a995a865988295329575a154a192a1a251a94121a095a893a853a891a851a8a28584a1a381a25121a0))).map Grid.toRows)
private def box17503_10_gram1238_run0 : Option (Grid 11) := box17503_10_gram1238_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1238_run0_eq : (box17503_10_gram1236_right.bind (run row17503Orientation.signs 8 0x842082a992764276a28564536592637292a17261a2517251425132518231403121306120321032a8729682a58295a2856194605292a14351a2512130321064a995a865988295329575a154a192a1a251a94121a095a893a853a891a851a8a28584a1a381a25121a0)) = box17503_10_gram1238_run0 := by decide +kernel

private def box17503_10_gram1238_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1238_run0.bind (run row17503Orientation.signs 8 0x842082a992764276a28564536592637292a17261a2517251425132518231403121306120321032a8729682a58295a2856194605292a14351a2512130321064a995a865988295329575a154a192a1a251a94121a095a893a8))).map Grid.toRows)
private def box17503_10_gram1238_run8 : Option (Grid 11) := box17503_10_gram1238_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1238_run8_eq : (box17503_10_gram1238_run0.bind (run row17503Orientation.signs 8 0x842082a992764276a28564536592637292a17261a2517251425132518231403121306120321032a8729682a58295a2856194605292a14351a2512130321064a995a865988295329575a154a192a1a251a94121a095a893a8)) = box17503_10_gram1238_run8 := by decide +kernel

private def box17503_10_gram1238_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1238_run8.bind (run row17503Orientation.signs 8 0x842082a992764276a28564536592637292a17261a2517251425132518231403121306120321032a8729682a58295a2856194605292a14351a2512130321064a995a8659882953295))).map Grid.toRows)
private def box17503_10_gram1238_run16 : Option (Grid 11) := box17503_10_gram1238_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1238_run16_eq : (box17503_10_gram1238_run8.bind (run row17503Orientation.signs 8 0x842082a992764276a28564536592637292a17261a2517251425132518231403121306120321032a8729682a58295a2856194605292a14351a2512130321064a995a8659882953295)) = box17503_10_gram1238_run16 := by decide +kernel

private def box17503_10_gram1238_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1238_run16.bind (run row17503Orientation.signs 8 0x842082a992764276a28564536592637292a17261a2517251425132518231403121306120321032a8729682a58295a2856194605292a14351))).map Grid.toRows)
private def box17503_10_gram1238_run24 : Option (Grid 11) := box17503_10_gram1238_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1238_run24_eq : (box17503_10_gram1238_run16.bind (run row17503Orientation.signs 8 0x842082a992764276a28564536592637292a17261a2517251425132518231403121306120321032a8729682a58295a2856194605292a14351)) = box17503_10_gram1238_run24 := by decide +kernel

private def box17503_10_gram1238_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1238_run24.bind (run row17503Orientation.signs 8 0x842082a992764276a28564536592637292a17261a2517251425132518231403121306120321032a8))).map Grid.toRows)
private def box17503_10_gram1238_run32 : Option (Grid 11) := box17503_10_gram1238_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1238_run32_eq : (box17503_10_gram1238_run24.bind (run row17503Orientation.signs 8 0x842082a992764276a28564536592637292a17261a2517251425132518231403121306120321032a8)) = box17503_10_gram1238_run32 := by decide +kernel

private def box17503_10_gram1238_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1238_run32.bind (run row17503Orientation.signs 8 0x842082a992764276a28564536592637292a17261a2517251))).map Grid.toRows)
private def box17503_10_gram1238_run40 : Option (Grid 11) := box17503_10_gram1238_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1238_run40_eq : (box17503_10_gram1238_run32.bind (run row17503Orientation.signs 8 0x842082a992764276a28564536592637292a17261a2517251)) = box17503_10_gram1238_run40 := by decide +kernel

private def box17503_10_gram1238_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1238_run40.bind (run row17503Orientation.signs 4 0x842082a992764276))).map Grid.toRows)
private def box17503_10_gram1238_run48 : Option (Grid 11) := box17503_10_gram1238_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1238_run48_eq : (box17503_10_gram1238_run40.bind (run row17503Orientation.signs 4 0x842082a992764276)) = box17503_10_gram1238_run48 := by decide +kernel

private theorem box17503_10_gram1238_run : box17503_10_gram1236_right.bind (run row17503Orientation.signs 52 0x842082a992764276a28564536592637292a17261a2517251425132518231403121306120321032a8729682a58295a2856194605292a14351a2512130321064a995a865988295329575a154a192a1a251a94121a095a893a853a891a851a8a28584a1a381a25121a0) = box17503_10_gram1238_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x842082a992764276a28564536592637292a17261a2517251425132518231403121306120321032a8729682a58295a2856194605292a14351a2512130321064a995a865988295329575a154a192a1a251a94121a095a893a853a891a851a8a28584a1a381a25121a0 box17503_10_gram1238_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x842082a992764276a28564536592637292a17261a2517251425132518231403121306120321032a8729682a58295a2856194605292a14351a2512130321064a995a865988295329575a154a192a1a251a94121a095a893a8 box17503_10_gram1238_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x842082a992764276a28564536592637292a17261a2517251425132518231403121306120321032a8729682a58295a2856194605292a14351a2512130321064a995a8659882953295 box17503_10_gram1238_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x842082a992764276a28564536592637292a17261a2517251425132518231403121306120321032a8729682a58295a2856194605292a14351 box17503_10_gram1238_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x842082a992764276a28564536592637292a17261a2517251425132518231403121306120321032a8 box17503_10_gram1238_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x842082a992764276a28564536592637292a17261a2517251 box17503_10_gram1238_run40_eq (box17503_10_gram1238_run48_eq))))))

def box17503_10_gram1238 : Tree 11 := .close 52 0x842082a992764276a28564536592637292a17261a2517251425132518231403121306120321032a8729682a58295a2856194605292a14351a2512130321064a995a865988295329575a154a192a1a251a94121a095a893a853a891a851a8a28584a1a381a25121a0
private theorem box17503_10_gram1238_checked : box17503_10_gram1238.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1236_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1238_run (by decide +kernel)

def box17503_10_gram1236 : Tree 11 := .split 49 0x8295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a08295a28592a1a25121a0829592a1a25121a0a285829592a1a25121a0a251a041403121505043435154a195a853a851a897a174a140a1a381a941 8 10 (-92480997350719) box17503_10_gram1237 box17503_10_gram1238
private theorem box17503_10_gram1236_checked : box17503_10_gram1236.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1235_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1236_run box17503_10_gram1236_left_eq box17503_10_gram1236_right_eq box17503_10_gram1237_checked box17503_10_gram1238_checked

private def box17503_10_gram1239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1235_right.bind (run row17503Orientation.signs 8 0x312032a8217682a56194a2717261a2517251648021306120321032a882a58295605292a186716571a25140312130321032956194504375a192a14351a251215064a995a85198504354a193814351a941a21053a891a861a851a891a451a487a184a154a140a1a381a081))).map Grid.toRows)
private def box17503_10_gram1239_run0 : Option (Grid 11) := box17503_10_gram1239_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1239_run0_eq : (box17503_10_gram1235_right.bind (run row17503Orientation.signs 8 0x312032a8217682a56194a2717261a2517251648021306120321032a882a58295605292a186716571a25140312130321032956194504375a192a14351a251215064a995a85198504354a193814351a941a21053a891a861a851a891a451a487a184a154a140a1a381a081)) = box17503_10_gram1239_run0 := by decide +kernel

private def box17503_10_gram1239_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1239_run0.bind (run row17503Orientation.signs 8 0x312032a8217682a56194a2717261a2517251648021306120321032a882a58295605292a186716571a25140312130321032956194504375a192a14351a251215064a995a85198504354a193814351a941a21053a891a861a851a8))).map Grid.toRows)
private def box17503_10_gram1239_run8 : Option (Grid 11) := box17503_10_gram1239_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1239_run8_eq : (box17503_10_gram1239_run0.bind (run row17503Orientation.signs 8 0x312032a8217682a56194a2717261a2517251648021306120321032a882a58295605292a186716571a25140312130321032956194504375a192a14351a251215064a995a85198504354a193814351a941a21053a891a861a851a8)) = box17503_10_gram1239_run8 := by decide +kernel

private def box17503_10_gram1239_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1239_run8.bind (run row17503Orientation.signs 8 0x312032a8217682a56194a2717261a2517251648021306120321032a882a58295605292a186716571a25140312130321032956194504375a192a14351a251215064a995a85198504354a1))).map Grid.toRows)
private def box17503_10_gram1239_run16 : Option (Grid 11) := box17503_10_gram1239_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1239_run16_eq : (box17503_10_gram1239_run8.bind (run row17503Orientation.signs 8 0x312032a8217682a56194a2717261a2517251648021306120321032a882a58295605292a186716571a25140312130321032956194504375a192a14351a251215064a995a85198504354a1)) = box17503_10_gram1239_run16 := by decide +kernel

private def box17503_10_gram1239_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1239_run16.bind (run row17503Orientation.signs 8 0x312032a8217682a56194a2717261a2517251648021306120321032a882a58295605292a186716571a25140312130321032956194504375a192a1))).map Grid.toRows)
private def box17503_10_gram1239_run24 : Option (Grid 11) := box17503_10_gram1239_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1239_run24_eq : (box17503_10_gram1239_run16.bind (run row17503Orientation.signs 8 0x312032a8217682a56194a2717261a2517251648021306120321032a882a58295605292a186716571a25140312130321032956194504375a192a1)) = box17503_10_gram1239_run24 := by decide +kernel

private def box17503_10_gram1239_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1239_run24.bind (run row17503Orientation.signs 8 0x312032a8217682a56194a2717261a2517251648021306120321032a882a58295605292a186716571a251))).map Grid.toRows)
private def box17503_10_gram1239_run32 : Option (Grid 11) := box17503_10_gram1239_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1239_run32_eq : (box17503_10_gram1239_run24.bind (run row17503Orientation.signs 8 0x312032a8217682a56194a2717261a2517251648021306120321032a882a58295605292a186716571a251)) = box17503_10_gram1239_run32 := by decide +kernel

private def box17503_10_gram1239_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1239_run32.bind (run row17503Orientation.signs 8 0x312032a8217682a56194a2717261a25172516480213061203210))).map Grid.toRows)
private def box17503_10_gram1239_run40 : Option (Grid 11) := box17503_10_gram1239_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1239_run40_eq : (box17503_10_gram1239_run32.bind (run row17503Orientation.signs 8 0x312032a8217682a56194a2717261a25172516480213061203210)) = box17503_10_gram1239_run40 := by decide +kernel

private def box17503_10_gram1239_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1239_run40.bind (run row17503Orientation.signs 5 0x312032a8217682a56194))).map Grid.toRows)
private def box17503_10_gram1239_run48 : Option (Grid 11) := box17503_10_gram1239_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1239_run48_eq : (box17503_10_gram1239_run40.bind (run row17503Orientation.signs 5 0x312032a8217682a56194)) = box17503_10_gram1239_run48 := by decide +kernel

private theorem box17503_10_gram1239_run : box17503_10_gram1235_right.bind (run row17503Orientation.signs 53 0x312032a8217682a56194a2717261a2517251648021306120321032a882a58295605292a186716571a25140312130321032956194504375a192a14351a251215064a995a85198504354a193814351a941a21053a891a861a851a891a451a487a184a154a140a1a381a081) = box17503_10_gram1239_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x312032a8217682a56194a2717261a2517251648021306120321032a882a58295605292a186716571a25140312130321032956194504375a192a14351a251215064a995a85198504354a193814351a941a21053a891a861a851a891a451a487a184a154a140a1a381a081 box17503_10_gram1239_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x312032a8217682a56194a2717261a2517251648021306120321032a882a58295605292a186716571a25140312130321032956194504375a192a14351a251215064a995a85198504354a193814351a941a21053a891a861a851a8 box17503_10_gram1239_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x312032a8217682a56194a2717261a2517251648021306120321032a882a58295605292a186716571a25140312130321032956194504375a192a14351a251215064a995a85198504354a1 box17503_10_gram1239_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x312032a8217682a56194a2717261a2517251648021306120321032a882a58295605292a186716571a25140312130321032956194504375a192a1 box17503_10_gram1239_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x312032a8217682a56194a2717261a2517251648021306120321032a882a58295605292a186716571a251 box17503_10_gram1239_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x312032a8217682a56194a2717261a25172516480213061203210 box17503_10_gram1239_run40_eq (box17503_10_gram1239_run48_eq))))))

def box17503_10_gram1239 : Tree 11 := .close 53 0x312032a8217682a56194a2717261a2517251648021306120321032a882a58295605292a186716571a25140312130321032956194504375a192a14351a251215064a995a85198504354a193814351a941a21053a891a861a851a891a451a487a184a154a140a1a381a081
private theorem box17503_10_gram1239_checked : box17503_10_gram1239.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1235_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1239_run (by decide +kernel)

def box17503_10_gram1235 : Tree 11 := .split 12 0x40315198438195a891a8954384a193814381a08184318031 1 10 (117531644952031) box17503_10_gram1236 box17503_10_gram1239
private theorem box17503_10_gram1235_checked : box17503_10_gram1235.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1227_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1235_run box17503_10_gram1235_left_eq box17503_10_gram1235_right_eq box17503_10_gram1236_checked box17503_10_gram1239_checked

def box17503_10_gram1227 : Tree 11 := .split 9 0x745175a154a1a94175a853a891a851a884a1 1 8 (186794272551659) box17503_10_gram1228 box17503_10_gram1235
private theorem box17503_10_gram1227_checked : box17503_10_gram1227.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1226_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1227_run box17503_10_gram1227_left_eq box17503_10_gram1227_right_eq box17503_10_gram1228_checked box17503_10_gram1235_checked

private def box17503_10_gram1240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1226_right.bind (run row17503Orientation.signs 4 0x54a1a94191a851a8))).map Grid.toRows)
private def box17503_10_gram1240_run0 : Option (Grid 11) := box17503_10_gram1240_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1240_run0_eq : (box17503_10_gram1226_right.bind (run row17503Orientation.signs 4 0x54a1a94191a851a8)) = box17503_10_gram1240_run0 := by decide +kernel

private theorem box17503_10_gram1240_run : box17503_10_gram1226_right.bind (run row17503Orientation.signs 4 0x54a1a94191a851a8) = box17503_10_gram1240_run0 :=
  box17503_10_gram1240_run0_eq

private def box17503_10_gram1240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1240_run0 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram1240_left : Option (Grid 11) := box17503_10_gram1240_leftRows.map Grid.ofRows
private theorem box17503_10_gram1240_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1240_run0 0 0 1 8 (186794272551659) false = box17503_10_gram1240_left := by decide +kernel

private def box17503_10_gram1240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1240_run0 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram1240_right : Option (Grid 11) := box17503_10_gram1240_rightRows.map Grid.ofRows
private theorem box17503_10_gram1240_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1240_run0 0 0 1 8 (186794272551659) true = box17503_10_gram1240_right := by decide +kernel

private def box17503_10_gram1241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1240_left.bind (run row17503Orientation.signs 8 0xa28582a093a8a285a94382a093a8a943a25121a0a25121a04381a081a25151a8a08384a1a38193818031))).map Grid.toRows)
private def box17503_10_gram1241_run0 : Option (Grid 11) := box17503_10_gram1241_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1241_run0_eq : (box17503_10_gram1240_left.bind (run row17503Orientation.signs 8 0xa28582a093a8a285a94382a093a8a943a25121a0a25121a04381a081a25151a8a08384a1a38193818031)) = box17503_10_gram1241_run0 := by decide +kernel

private def box17503_10_gram1241_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1241_run0.bind (run row17503Orientation.signs 8 0xa28582a093a8a285a94382a093a8a943a25121a0a25121a04381))).map Grid.toRows)
private def box17503_10_gram1241_run8 : Option (Grid 11) := box17503_10_gram1241_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1241_run8_eq : (box17503_10_gram1241_run0.bind (run row17503Orientation.signs 8 0xa28582a093a8a285a94382a093a8a943a25121a0a25121a04381)) = box17503_10_gram1241_run8 := by decide +kernel

private def box17503_10_gram1241_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1241_run8.bind (run row17503Orientation.signs 5 0xa28582a093a8a285a943))).map Grid.toRows)
private def box17503_10_gram1241_run16 : Option (Grid 11) := box17503_10_gram1241_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1241_run16_eq : (box17503_10_gram1241_run8.bind (run row17503Orientation.signs 5 0xa28582a093a8a285a943)) = box17503_10_gram1241_run16 := by decide +kernel

private theorem box17503_10_gram1241_run : box17503_10_gram1240_left.bind (run row17503Orientation.signs 21 0xa28582a093a8a285a94382a093a8a943a25121a0a25121a04381a081a25151a8a08384a1a38193818031) = box17503_10_gram1241_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa28582a093a8a285a94382a093a8a943a25121a0a25121a04381a081a25151a8a08384a1a38193818031 box17503_10_gram1241_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa28582a093a8a285a94382a093a8a943a25121a0a25121a04381 box17503_10_gram1241_run8_eq (box17503_10_gram1241_run16_eq))

private def box17503_10_gram1241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1241_run16 0 0 1 10 (117531644952031) false).map Grid.toRows)
private def box17503_10_gram1241_left : Option (Grid 11) := box17503_10_gram1241_leftRows.map Grid.ofRows
private theorem box17503_10_gram1241_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1241_run16 0 0 1 10 (117531644952031) false = box17503_10_gram1241_left := by decide +kernel

private def box17503_10_gram1241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1241_run16 0 0 1 10 (117531644952031) true).map Grid.toRows)
private def box17503_10_gram1241_right : Option (Grid 11) := box17503_10_gram1241_rightRows.map Grid.ofRows
private theorem box17503_10_gram1241_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1241_run16 0 0 1 10 (117531644952031) true = box17503_10_gram1241_right := by decide +kernel

private def box17503_10_gram1242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1241_left.bind (run row17503Orientation.signs 8 0xa52121305120a210321032a921a993a89276a285a94397a14381725182a021a093a851a850a89184a94375a184a1a381a081a25121a0))).map Grid.toRows)
private def box17503_10_gram1242_run0 : Option (Grid 11) := box17503_10_gram1242_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1242_run0_eq : (box17503_10_gram1241_left.bind (run row17503Orientation.signs 8 0xa52121305120a210321032a921a993a89276a285a94397a14381725182a021a093a851a850a89184a94375a184a1a381a081a25121a0)) = box17503_10_gram1242_run0 := by decide +kernel

private def box17503_10_gram1242_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1242_run0.bind (run row17503Orientation.signs 8 0xa52121305120a210321032a921a993a89276a285a94397a14381725182a021a093a851a850a8))).map Grid.toRows)
private def box17503_10_gram1242_run8 : Option (Grid 11) := box17503_10_gram1242_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1242_run8_eq : (box17503_10_gram1242_run0.bind (run row17503Orientation.signs 8 0xa52121305120a210321032a921a993a89276a285a94397a14381725182a021a093a851a850a8)) = box17503_10_gram1242_run8 := by decide +kernel

private def box17503_10_gram1242_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1242_run8.bind (run row17503Orientation.signs 8 0xa52121305120a210321032a921a993a89276a285a943))).map Grid.toRows)
private def box17503_10_gram1242_run16 : Option (Grid 11) := box17503_10_gram1242_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1242_run16_eq : (box17503_10_gram1242_run8.bind (run row17503Orientation.signs 8 0xa52121305120a210321032a921a993a89276a285a943)) = box17503_10_gram1242_run16 := by decide +kernel

private def box17503_10_gram1242_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1242_run16.bind (run row17503Orientation.signs 3 0xa52121305120))).map Grid.toRows)
private def box17503_10_gram1242_run24 : Option (Grid 11) := box17503_10_gram1242_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1242_run24_eq : (box17503_10_gram1242_run16.bind (run row17503Orientation.signs 3 0xa52121305120)) = box17503_10_gram1242_run24 := by decide +kernel

private theorem box17503_10_gram1242_run : box17503_10_gram1241_left.bind (run row17503Orientation.signs 27 0xa52121305120a210321032a921a993a89276a285a94397a14381725182a021a093a851a850a89184a94375a184a1a381a081a25121a0) = box17503_10_gram1242_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa52121305120a210321032a921a993a89276a285a94397a14381725182a021a093a851a850a89184a94375a184a1a381a081a25121a0 box17503_10_gram1242_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa52121305120a210321032a921a993a89276a285a94397a14381725182a021a093a851a850a8 box17503_10_gram1242_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa52121305120a210321032a921a993a89276a285a943 box17503_10_gram1242_run16_eq (box17503_10_gram1242_run24_eq)))

def box17503_10_gram1242 : Tree 11 := .close 27 0xa52121305120a210321032a921a993a89276a285a94397a14381725182a021a093a851a850a89184a94375a184a1a381a081a25121a0
private theorem box17503_10_gram1242_checked : box17503_10_gram1242.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1241_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1242_run (by decide +kernel)

private def box17503_10_gram1243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1241_right.bind (run row17503Orientation.signs 8 0x93a8a94375a14381a25121a093a891a851a891a4a94384a1a381a081))).map Grid.toRows)
private def box17503_10_gram1243_run0 : Option (Grid 11) := box17503_10_gram1243_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1243_run0_eq : (box17503_10_gram1241_right.bind (run row17503Orientation.signs 8 0x93a8a94375a14381a25121a093a891a851a891a4a94384a1a381a081)) = box17503_10_gram1243_run0 := by decide +kernel

private def box17503_10_gram1243_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1243_run0.bind (run row17503Orientation.signs 6 0x93a8a94375a14381a25121a0))).map Grid.toRows)
private def box17503_10_gram1243_run8 : Option (Grid 11) := box17503_10_gram1243_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1243_run8_eq : (box17503_10_gram1243_run0.bind (run row17503Orientation.signs 6 0x93a8a94375a14381a25121a0)) = box17503_10_gram1243_run8 := by decide +kernel

private theorem box17503_10_gram1243_run : box17503_10_gram1241_right.bind (run row17503Orientation.signs 14 0x93a8a94375a14381a25121a093a891a851a891a4a94384a1a381a081) = box17503_10_gram1243_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x93a8a94375a14381a25121a093a891a851a891a4a94384a1a381a081 box17503_10_gram1243_run0_eq (box17503_10_gram1243_run8_eq)

private def box17503_10_gram1243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1243_run8 0 0 8 10 (-79955673550063) false).map Grid.toRows)
private def box17503_10_gram1243_left : Option (Grid 11) := box17503_10_gram1243_leftRows.map Grid.ofRows
private theorem box17503_10_gram1243_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1243_run8 0 0 8 10 (-79955673550063) false = box17503_10_gram1243_left := by decide +kernel

private def box17503_10_gram1243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1243_run8 0 0 8 10 (-79955673550063) true).map Grid.toRows)
private def box17503_10_gram1243_right : Option (Grid 11) := box17503_10_gram1243_rightRows.map Grid.ofRows
private theorem box17503_10_gram1243_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1243_run8 0 0 8 10 (-79955673550063) true = box17503_10_gram1243_right := by decide +kernel

private def box17503_10_gram1244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1243_left.bind (run row17503Orientation.signs 8 0x321032a921a9a298927682a58295954354a192a1a251725121a097a893a853a851a887a3a94387a1a381a081))).map Grid.toRows)
private def box17503_10_gram1244_run0 : Option (Grid 11) := box17503_10_gram1244_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1244_run0_eq : (box17503_10_gram1243_left.bind (run row17503Orientation.signs 8 0x321032a921a9a298927682a58295954354a192a1a251725121a097a893a853a851a887a3a94387a1a381a081)) = box17503_10_gram1244_run0 := by decide +kernel

private def box17503_10_gram1244_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1244_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a298927682a58295954354a192a1a251725121a097a8))).map Grid.toRows)
private def box17503_10_gram1244_run8 : Option (Grid 11) := box17503_10_gram1244_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1244_run8_eq : (box17503_10_gram1244_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a298927682a58295954354a192a1a251725121a097a8)) = box17503_10_gram1244_run8 := by decide +kernel

private def box17503_10_gram1244_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1244_run8.bind (run row17503Orientation.signs 6 0x321032a921a9a298927682a5))).map Grid.toRows)
private def box17503_10_gram1244_run16 : Option (Grid 11) := box17503_10_gram1244_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1244_run16_eq : (box17503_10_gram1244_run8.bind (run row17503Orientation.signs 6 0x321032a921a9a298927682a5)) = box17503_10_gram1244_run16 := by decide +kernel

private theorem box17503_10_gram1244_run : box17503_10_gram1243_left.bind (run row17503Orientation.signs 22 0x321032a921a9a298927682a58295954354a192a1a251725121a097a893a853a851a887a3a94387a1a381a081) = box17503_10_gram1244_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x321032a921a9a298927682a58295954354a192a1a251725121a097a893a853a851a887a3a94387a1a381a081 box17503_10_gram1244_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a921a9a298927682a58295954354a192a1a251725121a097a8 box17503_10_gram1244_run8_eq (box17503_10_gram1244_run16_eq))

def box17503_10_gram1244 : Tree 11 := .close 22 0x321032a921a9a298927682a58295954354a192a1a251725121a097a893a853a851a887a3a94387a1a381a081
private theorem box17503_10_gram1244_checked : box17503_10_gram1244.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1243_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1244_run (by decide +kernel)

private def box17503_10_gram1245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1243_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a251725121a097a891a851a87296918487a3a94387a184a192a1a381a081a25121a0))).map Grid.toRows)
private def box17503_10_gram1245_run0 : Option (Grid 11) := box17503_10_gram1245_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1245_run0_eq : (box17503_10_gram1243_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a251725121a097a891a851a87296918487a3a94387a184a192a1a381a081a25121a0)) = box17503_10_gram1245_run0 := by decide +kernel

private def box17503_10_gram1245_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1245_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a251725121a097a891a851a87296918487a3))).map Grid.toRows)
private def box17503_10_gram1245_run8 : Option (Grid 11) := box17503_10_gram1245_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1245_run8_eq : (box17503_10_gram1245_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a251725121a097a891a851a87296918487a3)) = box17503_10_gram1245_run8 := by decide +kernel

private def box17503_10_gram1245_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1245_run8.bind (run row17503Orientation.signs 7 0x21a7219772969276976292a1a251))).map Grid.toRows)
private def box17503_10_gram1245_run16 : Option (Grid 11) := box17503_10_gram1245_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1245_run16_eq : (box17503_10_gram1245_run8.bind (run row17503Orientation.signs 7 0x21a7219772969276976292a1a251)) = box17503_10_gram1245_run16 := by decide +kernel

private theorem box17503_10_gram1245_run : box17503_10_gram1243_right.bind (run row17503Orientation.signs 23 0x21a7219772969276976292a1a251725121a097a891a851a87296918487a3a94387a184a192a1a381a081a25121a0) = box17503_10_gram1245_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x21a7219772969276976292a1a251725121a097a891a851a87296918487a3a94387a184a192a1a381a081a25121a0 box17503_10_gram1245_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x21a7219772969276976292a1a251725121a097a891a851a87296918487a3 box17503_10_gram1245_run8_eq (box17503_10_gram1245_run16_eq))

def box17503_10_gram1245 : Tree 11 := .close 23 0x21a7219772969276976292a1a251725121a097a891a851a87296918487a3a94387a184a192a1a381a081a25121a0
private theorem box17503_10_gram1245_checked : box17503_10_gram1245.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1243_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1245_run (by decide +kernel)

def box17503_10_gram1243 : Tree 11 := .split 14 0x93a8a94375a14381a25121a093a891a851a891a4a94384a1a381a081 8 10 (-79955673550063) box17503_10_gram1244 box17503_10_gram1245
private theorem box17503_10_gram1243_checked : box17503_10_gram1243.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1241_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1243_run box17503_10_gram1243_left_eq box17503_10_gram1243_right_eq box17503_10_gram1244_checked box17503_10_gram1245_checked

def box17503_10_gram1241 : Tree 11 := .split 21 0xa28582a093a8a285a94382a093a8a943a25121a0a25121a04381a081a25151a8a08384a1a38193818031 1 10 (117531644952031) box17503_10_gram1242 box17503_10_gram1243
private theorem box17503_10_gram1241_checked : box17503_10_gram1241.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1240_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1241_run box17503_10_gram1241_left_eq box17503_10_gram1241_right_eq box17503_10_gram1242_checked box17503_10_gram1243_checked

private def box17503_10_gram1246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1240_right.bind (run row17503Orientation.signs 8 0x4031954393814381745153a891a851a884a184318031))).map Grid.toRows)
private def box17503_10_gram1246_run0 : Option (Grid 11) := box17503_10_gram1246_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1246_run0_eq : (box17503_10_gram1240_right.bind (run row17503Orientation.signs 8 0x4031954393814381745153a891a851a884a184318031)) = box17503_10_gram1246_run0 := by decide +kernel

private def box17503_10_gram1246_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1246_run0.bind (run row17503Orientation.signs 3 0x403195439381))).map Grid.toRows)
private def box17503_10_gram1246_run8 : Option (Grid 11) := box17503_10_gram1246_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1246_run8_eq : (box17503_10_gram1246_run0.bind (run row17503Orientation.signs 3 0x403195439381)) = box17503_10_gram1246_run8 := by decide +kernel

private theorem box17503_10_gram1246_run : box17503_10_gram1240_right.bind (run row17503Orientation.signs 11 0x4031954393814381745153a891a851a884a184318031) = box17503_10_gram1246_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x4031954393814381745153a891a851a884a184318031 box17503_10_gram1246_run0_eq (box17503_10_gram1246_run8_eq)

private def box17503_10_gram1246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1246_run8 0 0 1 10 (117531644952031) false).map Grid.toRows)
private def box17503_10_gram1246_left : Option (Grid 11) := box17503_10_gram1246_leftRows.map Grid.ofRows
private theorem box17503_10_gram1246_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1246_run8 0 0 1 10 (117531644952031) false = box17503_10_gram1246_left := by decide +kernel

private def box17503_10_gram1246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1246_run8 0 0 1 10 (117531644952031) true).map Grid.toRows)
private def box17503_10_gram1246_right : Option (Grid 11) := box17503_10_gram1246_rightRows.map Grid.ofRows
private theorem box17503_10_gram1246_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1246_run8 0 0 1 10 (117531644952031) true = box17503_10_gram1246_right := by decide +kernel

private def box17503_10_gram1247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1246_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25151a897a174a1a081a941a041))).map Grid.toRows)
private def box17503_10_gram1247_run0 : Option (Grid 11) := box17503_10_gram1247_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1247_run0_eq : (box17503_10_gram1246_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25151a897a174a1a081a941a041)) = box17503_10_gram1247_run0 := by decide +kernel

private def box17503_10_gram1247_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1247_run0.bind (run row17503Orientation.signs 5 0xa25121a0a25121a0a251))).map Grid.toRows)
private def box17503_10_gram1247_run8 : Option (Grid 11) := box17503_10_gram1247_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1247_run8_eq : (box17503_10_gram1247_run0.bind (run row17503Orientation.signs 5 0xa25121a0a25121a0a251)) = box17503_10_gram1247_run8 := by decide +kernel

private theorem box17503_10_gram1247_run : box17503_10_gram1246_left.bind (run row17503Orientation.signs 13 0xa25121a0a25121a0a25121a0a25151a897a174a1a081a941a041) = box17503_10_gram1247_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa25121a0a25121a0a25121a0a25151a897a174a1a081a941a041 box17503_10_gram1247_run0_eq (box17503_10_gram1247_run8_eq)

private def box17503_10_gram1247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1247_run8 0 0 8 10 (-79955673550063) false).map Grid.toRows)
private def box17503_10_gram1247_left : Option (Grid 11) := box17503_10_gram1247_leftRows.map Grid.ofRows
private theorem box17503_10_gram1247_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1247_run8 0 0 8 10 (-79955673550063) false = box17503_10_gram1247_left := by decide +kernel

private def box17503_10_gram1247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1247_run8 0 0 8 10 (-79955673550063) true).map Grid.toRows)
private def box17503_10_gram1247_right : Option (Grid 11) := box17503_10_gram1247_rightRows.map Grid.ofRows
private theorem box17503_10_gram1247_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1247_run8 0 0 8 10 (-79955673550063) true = box17503_10_gram1247_right := by decide +kernel

private def box17503_10_gram1248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1247_left.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a2512130321093a832a8427682a58295a9434351a25172512130321064a995a893a8729675a154a192a1a2513251a94121a053a891a851a8a381a081a25121a0))).map Grid.toRows)
private def box17503_10_gram1248_run0 : Option (Grid 11) := box17503_10_gram1248_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1248_run0_eq : (box17503_10_gram1247_left.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a2512130321093a832a8427682a58295a9434351a25172512130321064a995a893a8729675a154a192a1a2513251a94121a053a891a851a8a381a081a25121a0)) = box17503_10_gram1248_run0 := by decide +kernel

private def box17503_10_gram1248_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1248_run0.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a2512130321093a832a8427682a58295a9434351a25172512130321064a995a893a8729675a154a192a1a2513251a941))).map Grid.toRows)
private def box17503_10_gram1248_run8 : Option (Grid 11) := box17503_10_gram1248_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1248_run8_eq : (box17503_10_gram1248_run0.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a2512130321093a832a8427682a58295a9434351a25172512130321064a995a893a8729675a154a192a1a2513251a941)) = box17503_10_gram1248_run8 := by decide +kernel

private def box17503_10_gram1248_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1248_run8.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a2512130321093a832a8427682a58295a9434351a25172512130321064a995a8))).map Grid.toRows)
private def box17503_10_gram1248_run16 : Option (Grid 11) := box17503_10_gram1248_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1248_run16_eq : (box17503_10_gram1248_run8.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a2512130321093a832a8427682a58295a9434351a25172512130321064a995a8)) = box17503_10_gram1248_run16 := by decide +kernel

private def box17503_10_gram1248_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1248_run16.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a2512130321093a832a8427682a58295))).map Grid.toRows)
private def box17503_10_gram1248_run24 : Option (Grid 11) := box17503_10_gram1248_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1248_run24_eq : (box17503_10_gram1248_run16.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a2512130321093a832a8427682a58295)) = box17503_10_gram1248_run24 := by decide +kernel

private def box17503_10_gram1248_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1248_run24.bind (run row17503Orientation.signs 5 0x321021a43254429392a1))).map Grid.toRows)
private def box17503_10_gram1248_run32 : Option (Grid 11) := box17503_10_gram1248_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1248_run32_eq : (box17503_10_gram1248_run24.bind (run row17503Orientation.signs 5 0x321021a43254429392a1)) = box17503_10_gram1248_run32 := by decide +kernel

private theorem box17503_10_gram1248_run : box17503_10_gram1247_left.bind (run row17503Orientation.signs 37 0x321021a43254429392a1a2512130321093a832a8427682a58295a9434351a25172512130321064a995a893a8729675a154a192a1a2513251a94121a053a891a851a8a381a081a25121a0) = box17503_10_gram1248_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x321021a43254429392a1a2512130321093a832a8427682a58295a9434351a25172512130321064a995a893a8729675a154a192a1a2513251a94121a053a891a851a8a381a081a25121a0 box17503_10_gram1248_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x321021a43254429392a1a2512130321093a832a8427682a58295a9434351a25172512130321064a995a893a8729675a154a192a1a2513251a941 box17503_10_gram1248_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x321021a43254429392a1a2512130321093a832a8427682a58295a9434351a25172512130321064a995a8 box17503_10_gram1248_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x321021a43254429392a1a2512130321093a832a8427682a58295 box17503_10_gram1248_run24_eq (box17503_10_gram1248_run32_eq))))

def box17503_10_gram1248 : Tree 11 := .close 37 0x321021a43254429392a1a2512130321093a832a8427682a58295a9434351a25172512130321064a995a893a8729675a154a192a1a2513251a94121a053a891a851a8a381a081a25121a0
private theorem box17503_10_gram1248_checked : box17503_10_gram1248.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1247_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1248_run (by decide +kernel)

private def box17503_10_gram1249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1247_right.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298927682a5829592a1a251725121a097a895a8a94387a175a14381a25193a851a887a384a1a381a081))).map Grid.toRows)
private def box17503_10_gram1249_run0 : Option (Grid 11) := box17503_10_gram1249_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1249_run0_eq : (box17503_10_gram1247_right.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298927682a5829592a1a251725121a097a895a8a94387a175a14381a25193a851a887a384a1a381a081)) = box17503_10_gram1249_run0 := by decide +kernel

private def box17503_10_gram1249_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1249_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298927682a5829592a1a251725121a097a895a8a94387a175a1))).map Grid.toRows)
private def box17503_10_gram1249_run8 : Option (Grid 11) := box17503_10_gram1249_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1249_run8_eq : (box17503_10_gram1249_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298927682a5829592a1a251725121a097a895a8a94387a175a1)) = box17503_10_gram1249_run8 := by decide +kernel

private def box17503_10_gram1249_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1249_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298927682a5829592a1))).map Grid.toRows)
private def box17503_10_gram1249_run16 : Option (Grid 11) := box17503_10_gram1249_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1249_run16_eq : (box17503_10_gram1249_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298927682a5829592a1)) = box17503_10_gram1249_run16 := by decide +kernel

private def box17503_10_gram1249_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1249_run16.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_10_gram1249_run24 : Option (Grid 11) := box17503_10_gram1249_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1249_run24_eq : (box17503_10_gram1249_run16.bind (run row17503Orientation.signs 1 0x3120)) = box17503_10_gram1249_run24 := by decide +kernel

private theorem box17503_10_gram1249_run : box17503_10_gram1247_right.bind (run row17503Orientation.signs 25 0x312032a921a993a8a298927682a5829592a1a251725121a097a895a8a94387a175a14381a25193a851a887a384a1a381a081) = box17503_10_gram1249_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x312032a921a993a8a298927682a5829592a1a251725121a097a895a8a94387a175a14381a25193a851a887a384a1a381a081 box17503_10_gram1249_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x312032a921a993a8a298927682a5829592a1a251725121a097a895a8a94387a175a1 box17503_10_gram1249_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x312032a921a993a8a298927682a5829592a1 box17503_10_gram1249_run16_eq (box17503_10_gram1249_run24_eq)))

def box17503_10_gram1249 : Tree 11 := .close 25 0x312032a921a993a8a298927682a5829592a1a251725121a097a895a8a94387a175a14381a25193a851a887a384a1a381a081
private theorem box17503_10_gram1249_checked : box17503_10_gram1249.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1247_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1249_run (by decide +kernel)

def box17503_10_gram1247 : Tree 11 := .split 13 0xa25121a0a25121a0a25121a0a25151a897a174a1a081a941a041 8 10 (-79955673550063) box17503_10_gram1248 box17503_10_gram1249
private theorem box17503_10_gram1247_checked : box17503_10_gram1247.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1246_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1247_run box17503_10_gram1247_left_eq box17503_10_gram1247_right_eq box17503_10_gram1248_checked box17503_10_gram1249_checked

private def box17503_10_gram1250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1246_right.bind (run row17503Orientation.signs 8 0x403154a14381a941903191a851a891a484a1))).map Grid.toRows)
private def box17503_10_gram1250_run0 : Option (Grid 11) := box17503_10_gram1250_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1250_run0_eq : (box17503_10_gram1246_right.bind (run row17503Orientation.signs 8 0x403154a14381a941903191a851a891a484a1)) = box17503_10_gram1250_run0 := by decide +kernel

private def box17503_10_gram1250_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1250_run0.bind (run row17503Orientation.signs 1 0x4031))).map Grid.toRows)
private def box17503_10_gram1250_run8 : Option (Grid 11) := box17503_10_gram1250_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1250_run8_eq : (box17503_10_gram1250_run0.bind (run row17503Orientation.signs 1 0x4031)) = box17503_10_gram1250_run8 := by decide +kernel

private theorem box17503_10_gram1250_run : box17503_10_gram1246_right.bind (run row17503Orientation.signs 9 0x403154a14381a941903191a851a891a484a1) = box17503_10_gram1250_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x403154a14381a941903191a851a891a484a1 box17503_10_gram1250_run0_eq (box17503_10_gram1250_run8_eq)

private def box17503_10_gram1250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1250_run8 0 0 8 10 (-79955673550063) false).map Grid.toRows)
private def box17503_10_gram1250_left : Option (Grid 11) := box17503_10_gram1250_leftRows.map Grid.ofRows
private theorem box17503_10_gram1250_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1250_run8 0 0 8 10 (-79955673550063) false = box17503_10_gram1250_left := by decide +kernel

private def box17503_10_gram1250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1250_run8 0 0 8 10 (-79955673550063) true).map Grid.toRows)
private def box17503_10_gram1250_right : Option (Grid 11) := box17503_10_gram1250_rightRows.map Grid.ofRows
private theorem box17503_10_gram1250_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1250_run8 0 0 8 10 (-79955673550063) true = box17503_10_gram1250_right := by decide +kernel

private def box17503_10_gram1251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1250_left.bind (run row17503Orientation.signs 8 0x71a271929762973292a1a2717261a2517251a941918021306120321032a882a561949052a25150212130321064a993a832a882a58295a285605292a1a2512130321095a882953295a94392a14351a251215095a893a8504375a154a190814351a94153a891a851a840a1a381a081))).map Grid.toRows)
private def box17503_10_gram1251_run0 : Option (Grid 11) := box17503_10_gram1251_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1251_run0_eq : (box17503_10_gram1250_left.bind (run row17503Orientation.signs 8 0x71a271929762973292a1a2717261a2517251a941918021306120321032a882a561949052a25150212130321064a993a832a882a58295a285605292a1a2512130321095a882953295a94392a14351a251215095a893a8504375a154a190814351a94153a891a851a840a1a381a081)) = box17503_10_gram1251_run0 := by decide +kernel

private def box17503_10_gram1251_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1251_run0.bind (run row17503Orientation.signs 8 0x71a271929762973292a1a2717261a2517251a941918021306120321032a882a561949052a25150212130321064a993a832a882a58295a285605292a1a2512130321095a882953295a94392a14351a251215095a893a8504375a154a19081))).map Grid.toRows)
private def box17503_10_gram1251_run8 : Option (Grid 11) := box17503_10_gram1251_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1251_run8_eq : (box17503_10_gram1251_run0.bind (run row17503Orientation.signs 8 0x71a271929762973292a1a2717261a2517251a941918021306120321032a882a561949052a25150212130321064a993a832a882a58295a285605292a1a2512130321095a882953295a94392a14351a251215095a893a8504375a154a19081)) = box17503_10_gram1251_run8 := by decide +kernel

private def box17503_10_gram1251_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1251_run8.bind (run row17503Orientation.signs 8 0x71a271929762973292a1a2717261a2517251a941918021306120321032a882a561949052a25150212130321064a993a832a882a58295a285605292a1a2512130321095a882953295a94392a14351))).map Grid.toRows)
private def box17503_10_gram1251_run16 : Option (Grid 11) := box17503_10_gram1251_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1251_run16_eq : (box17503_10_gram1251_run8.bind (run row17503Orientation.signs 8 0x71a271929762973292a1a2717261a2517251a941918021306120321032a882a561949052a25150212130321064a993a832a882a58295a285605292a1a2512130321095a882953295a94392a14351)) = box17503_10_gram1251_run16 := by decide +kernel

private def box17503_10_gram1251_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1251_run16.bind (run row17503Orientation.signs 8 0x71a271929762973292a1a2717261a2517251a941918021306120321032a882a561949052a25150212130321064a993a832a882a58295a285605292a1a251))).map Grid.toRows)
private def box17503_10_gram1251_run24 : Option (Grid 11) := box17503_10_gram1251_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1251_run24_eq : (box17503_10_gram1251_run16.bind (run row17503Orientation.signs 8 0x71a271929762973292a1a2717261a2517251a941918021306120321032a882a561949052a25150212130321064a993a832a882a58295a285605292a1a251)) = box17503_10_gram1251_run24 := by decide +kernel

private def box17503_10_gram1251_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1251_run24.bind (run row17503Orientation.signs 8 0x71a271929762973292a1a2717261a2517251a941918021306120321032a882a561949052a25150212130321064a9))).map Grid.toRows)
private def box17503_10_gram1251_run32 : Option (Grid 11) := box17503_10_gram1251_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1251_run32_eq : (box17503_10_gram1251_run24.bind (run row17503Orientation.signs 8 0x71a271929762973292a1a2717261a2517251a941918021306120321032a882a561949052a25150212130321064a9)) = box17503_10_gram1251_run32 := by decide +kernel

private def box17503_10_gram1251_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1251_run32.bind (run row17503Orientation.signs 8 0x71a271929762973292a1a2717261a2517251a941918021306120321032a8))).map Grid.toRows)
private def box17503_10_gram1251_run40 : Option (Grid 11) := box17503_10_gram1251_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1251_run40_eq : (box17503_10_gram1251_run32.bind (run row17503Orientation.signs 8 0x71a271929762973292a1a2717261a2517251a941918021306120321032a8)) = box17503_10_gram1251_run40 := by decide +kernel

private def box17503_10_gram1251_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1251_run40.bind (run row17503Orientation.signs 7 0x71a271929762973292a1a2717261))).map Grid.toRows)
private def box17503_10_gram1251_run48 : Option (Grid 11) := box17503_10_gram1251_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1251_run48_eq : (box17503_10_gram1251_run40.bind (run row17503Orientation.signs 7 0x71a271929762973292a1a2717261)) = box17503_10_gram1251_run48 := by decide +kernel

private theorem box17503_10_gram1251_run : box17503_10_gram1250_left.bind (run row17503Orientation.signs 55 0x71a271929762973292a1a2717261a2517251a941918021306120321032a882a561949052a25150212130321064a993a832a882a58295a285605292a1a2512130321095a882953295a94392a14351a251215095a893a8504375a154a190814351a94153a891a851a840a1a381a081) = box17503_10_gram1251_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x71a271929762973292a1a2717261a2517251a941918021306120321032a882a561949052a25150212130321064a993a832a882a58295a285605292a1a2512130321095a882953295a94392a14351a251215095a893a8504375a154a190814351a94153a891a851a840a1a381a081 box17503_10_gram1251_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x71a271929762973292a1a2717261a2517251a941918021306120321032a882a561949052a25150212130321064a993a832a882a58295a285605292a1a2512130321095a882953295a94392a14351a251215095a893a8504375a154a19081 box17503_10_gram1251_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x71a271929762973292a1a2717261a2517251a941918021306120321032a882a561949052a25150212130321064a993a832a882a58295a285605292a1a2512130321095a882953295a94392a14351 box17503_10_gram1251_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x71a271929762973292a1a2717261a2517251a941918021306120321032a882a561949052a25150212130321064a993a832a882a58295a285605292a1a251 box17503_10_gram1251_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x71a271929762973292a1a2717261a2517251a941918021306120321032a882a561949052a25150212130321064a9 box17503_10_gram1251_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x71a271929762973292a1a2717261a2517251a941918021306120321032a8 box17503_10_gram1251_run40_eq (box17503_10_gram1251_run48_eq))))))

def box17503_10_gram1251 : Tree 11 := .close 55 0x71a271929762973292a1a2717261a2517251a941918021306120321032a882a561949052a25150212130321064a993a832a882a58295a285605292a1a2512130321095a882953295a94392a14351a251215095a893a8504375a154a190814351a94153a891a851a840a1a381a081
private theorem box17503_10_gram1251_checked : box17503_10_gram1251.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1250_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1251_run (by decide +kernel)

private def box17503_10_gram1252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1250_right.bind (run row17503Orientation.signs 8 0x21a4429392a1a2512130321093a832a8429682a58295a2512130321064a995a832a882a58295a94392a14351a25121a095a8a94354a14351a251215093a853a851a850a8a381a081))).map Grid.toRows)
private def box17503_10_gram1252_run0 : Option (Grid 11) := box17503_10_gram1252_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1252_run0_eq : (box17503_10_gram1250_right.bind (run row17503Orientation.signs 8 0x21a4429392a1a2512130321093a832a8429682a58295a2512130321064a995a832a882a58295a94392a14351a25121a095a8a94354a14351a251215093a853a851a850a8a381a081)) = box17503_10_gram1252_run0 := by decide +kernel

private def box17503_10_gram1252_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1252_run0.bind (run row17503Orientation.signs 8 0x21a4429392a1a2512130321093a832a8429682a58295a2512130321064a995a832a882a58295a94392a14351a25121a095a8a94354a14351))).map Grid.toRows)
private def box17503_10_gram1252_run8 : Option (Grid 11) := box17503_10_gram1252_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1252_run8_eq : (box17503_10_gram1252_run0.bind (run row17503Orientation.signs 8 0x21a4429392a1a2512130321093a832a8429682a58295a2512130321064a995a832a882a58295a94392a14351a25121a095a8a94354a14351)) = box17503_10_gram1252_run8 := by decide +kernel

private def box17503_10_gram1252_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1252_run8.bind (run row17503Orientation.signs 8 0x21a4429392a1a2512130321093a832a8429682a58295a2512130321064a995a832a882a58295a943))).map Grid.toRows)
private def box17503_10_gram1252_run16 : Option (Grid 11) := box17503_10_gram1252_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1252_run16_eq : (box17503_10_gram1252_run8.bind (run row17503Orientation.signs 8 0x21a4429392a1a2512130321093a832a8429682a58295a2512130321064a995a832a882a58295a943)) = box17503_10_gram1252_run16 := by decide +kernel

private def box17503_10_gram1252_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1252_run16.bind (run row17503Orientation.signs 8 0x21a4429392a1a2512130321093a832a8429682a58295a251))).map Grid.toRows)
private def box17503_10_gram1252_run24 : Option (Grid 11) := box17503_10_gram1252_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1252_run24_eq : (box17503_10_gram1252_run16.bind (run row17503Orientation.signs 8 0x21a4429392a1a2512130321093a832a8429682a58295a251)) = box17503_10_gram1252_run24 := by decide +kernel

private def box17503_10_gram1252_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1252_run24.bind (run row17503Orientation.signs 4 0x21a4429392a1a251))).map Grid.toRows)
private def box17503_10_gram1252_run32 : Option (Grid 11) := box17503_10_gram1252_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1252_run32_eq : (box17503_10_gram1252_run24.bind (run row17503Orientation.signs 4 0x21a4429392a1a251)) = box17503_10_gram1252_run32 := by decide +kernel

private theorem box17503_10_gram1252_run : box17503_10_gram1250_right.bind (run row17503Orientation.signs 36 0x21a4429392a1a2512130321093a832a8429682a58295a2512130321064a995a832a882a58295a94392a14351a25121a095a8a94354a14351a251215093a853a851a850a8a381a081) = box17503_10_gram1252_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x21a4429392a1a2512130321093a832a8429682a58295a2512130321064a995a832a882a58295a94392a14351a25121a095a8a94354a14351a251215093a853a851a850a8a381a081 box17503_10_gram1252_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x21a4429392a1a2512130321093a832a8429682a58295a2512130321064a995a832a882a58295a94392a14351a25121a095a8a94354a14351 box17503_10_gram1252_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x21a4429392a1a2512130321093a832a8429682a58295a2512130321064a995a832a882a58295a943 box17503_10_gram1252_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x21a4429392a1a2512130321093a832a8429682a58295a251 box17503_10_gram1252_run24_eq (box17503_10_gram1252_run32_eq))))

def box17503_10_gram1252 : Tree 11 := .close 36 0x21a4429392a1a2512130321093a832a8429682a58295a2512130321064a995a832a882a58295a94392a14351a25121a095a8a94354a14351a251215093a853a851a850a8a381a081
private theorem box17503_10_gram1252_checked : box17503_10_gram1252.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1250_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1252_run (by decide +kernel)

def box17503_10_gram1250 : Tree 11 := .split 9 0x403154a14381a941903191a851a891a484a1 8 10 (-79955673550063) box17503_10_gram1251 box17503_10_gram1252
private theorem box17503_10_gram1250_checked : box17503_10_gram1250.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1246_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1250_run box17503_10_gram1250_left_eq box17503_10_gram1250_right_eq box17503_10_gram1251_checked box17503_10_gram1252_checked

def box17503_10_gram1246 : Tree 11 := .split 11 0x4031954393814381745153a891a851a884a184318031 1 10 (117531644952031) box17503_10_gram1247 box17503_10_gram1250
private theorem box17503_10_gram1246_checked : box17503_10_gram1246.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1240_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1246_run box17503_10_gram1246_left_eq box17503_10_gram1246_right_eq box17503_10_gram1247_checked box17503_10_gram1250_checked

def box17503_10_gram1240 : Tree 11 := .split 4 0x54a1a94191a851a8 1 8 (186794272551659) box17503_10_gram1241 box17503_10_gram1246
private theorem box17503_10_gram1240_checked : box17503_10_gram1240.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1226_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1240_run box17503_10_gram1240_left_eq box17503_10_gram1240_right_eq box17503_10_gram1241_checked box17503_10_gram1246_checked

def box17503_10_gram1226 : Tree 11 := .split 3 0x91a451a4a371 8 10 (-86218335450391) box17503_10_gram1227 box17503_10_gram1240
theorem box17503_10_gram1226_checked : box17503_10_gram1226.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1204_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1226_run box17503_10_gram1226_left_eq box17503_10_gram1226_right_eq box17503_10_gram1227_checked box17503_10_gram1240_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
