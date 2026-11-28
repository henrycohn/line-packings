module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram397_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_13_gram421_run0 : Option (Grid 11) := box17503_13_gram421_run0Rows.map Grid.ofRows
private theorem box17503_13_gram421_run0_eq : (box17503_13_gram397_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_13_gram421_run0 := by decide +kernel

private theorem box17503_13_gram421_run : box17503_13_gram397_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_13_gram421_run0 :=
  box17503_13_gram421_run0_eq

private def box17503_13_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram421_run0 0 0 1 10 (88835589508000) false).map Grid.toRows)
private def box17503_13_gram421_left : Option (Grid 11) := box17503_13_gram421_leftRows.map Grid.ofRows
private theorem box17503_13_gram421_left_eq : splitChild? row17503Orientation.signs box17503_13_gram421_run0 0 0 1 10 (88835589508000) false = box17503_13_gram421_left := by decide +kernel

private def box17503_13_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram421_run0 0 0 1 10 (88835589508000) true).map Grid.toRows)
private def box17503_13_gram421_right : Option (Grid 11) := box17503_13_gram421_rightRows.map Grid.ofRows
private theorem box17503_13_gram421_right_eq : splitChild? row17503Orientation.signs box17503_13_gram421_run0 0 0 1 10 (88835589508000) true = box17503_13_gram421_right := by decide +kernel

private def box17503_13_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram421_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_13_gram422_run0 : Option (Grid 11) := box17503_13_gram422_run0Rows.map Grid.ofRows
private theorem box17503_13_gram422_run0_eq : (box17503_13_gram421_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_13_gram422_run0 := by decide +kernel

private theorem box17503_13_gram422_run : box17503_13_gram421_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_13_gram422_run0 :=
  box17503_13_gram422_run0_eq

private def box17503_13_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram422_run0 0 0 8 10 (-138346814106351) false).map Grid.toRows)
private def box17503_13_gram422_left : Option (Grid 11) := box17503_13_gram422_leftRows.map Grid.ofRows
private theorem box17503_13_gram422_left_eq : splitChild? row17503Orientation.signs box17503_13_gram422_run0 0 0 8 10 (-138346814106351) false = box17503_13_gram422_left := by decide +kernel

private def box17503_13_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram422_run0 0 0 8 10 (-138346814106351) true).map Grid.toRows)
private def box17503_13_gram422_right : Option (Grid 11) := box17503_13_gram422_rightRows.map Grid.ofRows
private theorem box17503_13_gram422_right_eq : splitChild? row17503Orientation.signs box17503_13_gram422_run0 0 0 8 10 (-138346814106351) true = box17503_13_gram422_right := by decide +kernel

private def box17503_13_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram422_left.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a1a271a32172969276a285824392a172a142a14276a28572a1823142a021a032107296a28592a1823121a0a310a285a04182314031321064a997a174a14381a94121a091a8a285748387a184a1a081))).map Grid.toRows)
private def box17503_13_gram423_run0 : Option (Grid 11) := box17503_13_gram423_run0Rows.map Grid.ofRows
private theorem box17503_13_gram423_run0_eq : (box17503_13_gram422_left.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a1a271a32172969276a285824392a172a142a14276a28572a1823142a021a032107296a28592a1823121a0a310a285a04182314031321064a997a174a14381a94121a091a8a285748387a184a1a081)) = box17503_13_gram423_run0 := by decide +kernel

private def box17503_13_gram423_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram423_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a1a271a32172969276a285824392a172a142a14276a28572a1823142a021a032107296a28592a1823121a0a310a285a04182314031321064a997a174a14381))).map Grid.toRows)
private def box17503_13_gram423_run8 : Option (Grid 11) := box17503_13_gram423_run8Rows.map Grid.ofRows
private theorem box17503_13_gram423_run8_eq : (box17503_13_gram423_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a1a271a32172969276a285824392a172a142a14276a28572a1823142a021a032107296a28592a1823121a0a310a285a04182314031321064a997a174a14381)) = box17503_13_gram423_run8 := by decide +kernel

private def box17503_13_gram423_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram423_run8.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a1a271a32172969276a285824392a172a142a14276a28572a1823142a021a032107296a28592a1823121a0a310a285))).map Grid.toRows)
private def box17503_13_gram423_run16 : Option (Grid 11) := box17503_13_gram423_run16Rows.map Grid.ofRows
private theorem box17503_13_gram423_run16_eq : (box17503_13_gram423_run8.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a1a271a32172969276a285824392a172a142a14276a28572a1823142a021a032107296a28592a1823121a0a310a285)) = box17503_13_gram423_run16 := by decide +kernel

private def box17503_13_gram423_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram423_run16.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a1a271a32172969276a285824392a172a142a14276a28572a1823142a021a0))).map Grid.toRows)
private def box17503_13_gram423_run24 : Option (Grid 11) := box17503_13_gram423_run24Rows.map Grid.ofRows
private theorem box17503_13_gram423_run24_eq : (box17503_13_gram423_run16.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a1a271a32172969276a285824392a172a142a14276a28572a1823142a021a0)) = box17503_13_gram423_run24 := by decide +kernel

private def box17503_13_gram423_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram423_run24.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a1a271a32172969276a285824392a1))).map Grid.toRows)
private def box17503_13_gram423_run32 : Option (Grid 11) := box17503_13_gram423_run32Rows.map Grid.ofRows
private theorem box17503_13_gram423_run32_eq : (box17503_13_gram423_run24.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a1a271a32172969276a285824392a1)) = box17503_13_gram423_run32 := by decide +kernel

private def box17503_13_gram423_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram423_run32.bind (run row17503Orientation.signs 5 0x321021a932a8927682a5))).map Grid.toRows)
private def box17503_13_gram423_run40 : Option (Grid 11) := box17503_13_gram423_run40Rows.map Grid.ofRows
private theorem box17503_13_gram423_run40_eq : (box17503_13_gram423_run32.bind (run row17503Orientation.signs 5 0x321021a932a8927682a5)) = box17503_13_gram423_run40 := by decide +kernel

private theorem box17503_13_gram423_run : box17503_13_gram422_left.bind (run row17503Orientation.signs 45 0x321021a932a8927682a572a1a271a32172969276a285824392a172a142a14276a28572a1823142a021a032107296a28592a1823121a0a310a285a04182314031321064a997a174a14381a94121a091a8a285748387a184a1a081) = box17503_13_gram423_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x321021a932a8927682a572a1a271a32172969276a285824392a172a142a14276a28572a1823142a021a032107296a28592a1823121a0a310a285a04182314031321064a997a174a14381a94121a091a8a285748387a184a1a081 box17503_13_gram423_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x321021a932a8927682a572a1a271a32172969276a285824392a172a142a14276a28572a1823142a021a032107296a28592a1823121a0a310a285a04182314031321064a997a174a14381 box17503_13_gram423_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x321021a932a8927682a572a1a271a32172969276a285824392a172a142a14276a28572a1823142a021a032107296a28592a1823121a0a310a285 box17503_13_gram423_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x321021a932a8927682a572a1a271a32172969276a285824392a172a142a14276a28572a1823142a021a0 box17503_13_gram423_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x321021a932a8927682a572a1a271a32172969276a285824392a1 box17503_13_gram423_run32_eq (box17503_13_gram423_run40_eq)))))

def box17503_13_gram423 : Tree 11 := .close 45 0x321021a932a8927682a572a1a271a32172969276a285824392a172a142a14276a28572a1823142a021a032107296a28592a1823121a0a310a285a04182314031321064a997a174a14381a94121a091a8a285748387a184a1a081
private theorem box17503_13_gram423_checked : box17503_13_gram423.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram422_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram423_run (by decide +kernel)

private def box17503_13_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram422_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_13_gram424_run0 : Option (Grid 11) := box17503_13_gram424_run0Rows.map Grid.ofRows
private theorem box17503_13_gram424_run0_eq : (box17503_13_gram422_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_13_gram424_run0 := by decide +kernel

private theorem box17503_13_gram424_run : box17503_13_gram422_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_13_gram424_run0 :=
  box17503_13_gram424_run0_eq

private def box17503_13_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram424_run0 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram424_left : Option (Grid 11) := box17503_13_gram424_leftRows.map Grid.ofRows
private theorem box17503_13_gram424_left_eq : splitChild? row17503Orientation.signs box17503_13_gram424_run0 0 0 1 8 (188213684013902) false = box17503_13_gram424_left := by decide +kernel

private def box17503_13_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram424_run0 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram424_right : Option (Grid 11) := box17503_13_gram424_rightRows.map Grid.ofRows
private theorem box17503_13_gram424_right_eq : splitChild? row17503Orientation.signs box17503_13_gram424_run0 0 0 1 8 (188213684013902) true = box17503_13_gram424_right := by decide +kernel

private def box17503_13_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram424_left.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a151989543a041403153a854a14381a341512051a850a884a1a38193814381a0818031))).map Grid.toRows)
private def box17503_13_gram425_run0 : Option (Grid 11) := box17503_13_gram425_run0Rows.map Grid.ofRows
private theorem box17503_13_gram425_run0_eq : (box17503_13_gram424_left.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a151989543a041403153a854a14381a341512051a850a884a1a38193814381a0818031)) = box17503_13_gram425_run0 := by decide +kernel

private def box17503_13_gram425_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram425_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a151989543a041403153a854a14381a3415120))).map Grid.toRows)
private def box17503_13_gram425_run8 : Option (Grid 11) := box17503_13_gram425_run8Rows.map Grid.ofRows
private theorem box17503_13_gram425_run8_eq : (box17503_13_gram425_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a151989543a041403153a854a14381a3415120)) = box17503_13_gram425_run8 := by decide +kernel

private def box17503_13_gram425_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram425_run8.bind (run row17503Orientation.signs 7 0x5198954354a15198954354a15198))).map Grid.toRows)
private def box17503_13_gram425_run16 : Option (Grid 11) := box17503_13_gram425_run16Rows.map Grid.ofRows
private theorem box17503_13_gram425_run16_eq : (box17503_13_gram425_run8.bind (run row17503Orientation.signs 7 0x5198954354a15198954354a15198)) = box17503_13_gram425_run16 := by decide +kernel

private theorem box17503_13_gram425_run : box17503_13_gram424_left.bind (run row17503Orientation.signs 23 0x5198954354a15198954354a151989543a041403153a854a14381a341512051a850a884a1a38193814381a0818031) = box17503_13_gram425_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x5198954354a15198954354a151989543a041403153a854a14381a341512051a850a884a1a38193814381a0818031 box17503_13_gram425_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x5198954354a15198954354a151989543a041403153a854a14381a3415120 box17503_13_gram425_run8_eq (box17503_13_gram425_run16_eq))

private def box17503_13_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram425_run16 0 0 1 10 (82646686433206) false).map Grid.toRows)
private def box17503_13_gram425_left : Option (Grid 11) := box17503_13_gram425_leftRows.map Grid.ofRows
private theorem box17503_13_gram425_left_eq : splitChild? row17503Orientation.signs box17503_13_gram425_run16 0 0 1 10 (82646686433206) false = box17503_13_gram425_left := by decide +kernel

private def box17503_13_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram425_run16 0 0 1 10 (82646686433206) true).map Grid.toRows)
private def box17503_13_gram425_right : Option (Grid 11) := box17503_13_gram425_rightRows.map Grid.ofRows
private theorem box17503_13_gram425_right_eq : splitChild? row17503Orientation.signs box17503_13_gram425_run16 0 0 1 10 (82646686433206) true = box17503_13_gram425_right := by decide +kernel

private def box17503_13_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram425_left.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a271a251725121a0729675a192a1a25121a051a897a1a381a251a941a04121a0))).map Grid.toRows)
private def box17503_13_gram426_run0 : Option (Grid 11) := box17503_13_gram426_run0Rows.map Grid.ofRows
private theorem box17503_13_gram426_run0_eq : (box17503_13_gram425_left.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a271a251725121a0729675a192a1a25121a051a897a1a381a251a941a04121a0)) = box17503_13_gram426_run0 := by decide +kernel

private def box17503_13_gram426_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram426_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a271a251725121a0729675a192a1a251))).map Grid.toRows)
private def box17503_13_gram426_run8 : Option (Grid 11) := box17503_13_gram426_run8Rows.map Grid.ofRows
private theorem box17503_13_gram426_run8_eq : (box17503_13_gram426_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a271a251725121a0729675a192a1a251)) = box17503_13_gram426_run8 := by decide +kernel

private def box17503_13_gram426_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram426_run8.bind (run row17503Orientation.signs 5 0x321021a932a8927682a5))).map Grid.toRows)
private def box17503_13_gram426_run16 : Option (Grid 11) := box17503_13_gram426_run16Rows.map Grid.ofRows
private theorem box17503_13_gram426_run16_eq : (box17503_13_gram426_run8.bind (run row17503Orientation.signs 5 0x321021a932a8927682a5)) = box17503_13_gram426_run16 := by decide +kernel

private theorem box17503_13_gram426_run : box17503_13_gram425_left.bind (run row17503Orientation.signs 21 0x321021a932a8927682a5a271a251725121a0729675a192a1a25121a051a897a1a381a251a941a04121a0) = box17503_13_gram426_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x321021a932a8927682a5a271a251725121a0729675a192a1a25121a051a897a1a381a251a941a04121a0 box17503_13_gram426_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x321021a932a8927682a5a271a251725121a0729675a192a1a251 box17503_13_gram426_run8_eq (box17503_13_gram426_run16_eq))

def box17503_13_gram426 : Tree 11 := .close 21 0x321021a932a8927682a5a271a251725121a0729675a192a1a25121a051a897a1a381a251a941a04121a0
private theorem box17503_13_gram426_checked : box17503_13_gram426.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram425_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram426_run (by decide +kernel)

private def box17503_13_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram425_right.bind (run row17503Orientation.signs 8 0x4296927664536592637254a192a172a142a1a27132513210519821a772969276a285954354a192a172a1823121a0321053a85198a285954354a1a341a0418231403142a021a0321093844381a251a94121a091a851a85198954397a184a154a1a381a081a941))).map Grid.toRows)
private def box17503_13_gram427_run0 : Option (Grid 11) := box17503_13_gram427_run0Rows.map Grid.ofRows
private theorem box17503_13_gram427_run0_eq : (box17503_13_gram425_right.bind (run row17503Orientation.signs 8 0x4296927664536592637254a192a172a142a1a27132513210519821a772969276a285954354a192a172a1823121a0321053a85198a285954354a1a341a0418231403142a021a0321093844381a251a94121a091a851a85198954397a184a154a1a381a081a941)) = box17503_13_gram427_run0 := by decide +kernel

private def box17503_13_gram427_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram427_run0.bind (run row17503Orientation.signs 8 0x4296927664536592637254a192a172a142a1a27132513210519821a772969276a285954354a192a172a1823121a0321053a85198a285954354a1a341a0418231403142a021a0321093844381a251a94121a091a851a8))).map Grid.toRows)
private def box17503_13_gram427_run8 : Option (Grid 11) := box17503_13_gram427_run8Rows.map Grid.ofRows
private theorem box17503_13_gram427_run8_eq : (box17503_13_gram427_run0.bind (run row17503Orientation.signs 8 0x4296927664536592637254a192a172a142a1a27132513210519821a772969276a285954354a192a172a1823121a0321053a85198a285954354a1a341a0418231403142a021a0321093844381a251a94121a091a851a8)) = box17503_13_gram427_run8 := by decide +kernel

private def box17503_13_gram427_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram427_run8.bind (run row17503Orientation.signs 8 0x4296927664536592637254a192a172a142a1a27132513210519821a772969276a285954354a192a172a1823121a0321053a85198a285954354a1a341a0418231403142a021a0))).map Grid.toRows)
private def box17503_13_gram427_run16 : Option (Grid 11) := box17503_13_gram427_run16Rows.map Grid.ofRows
private theorem box17503_13_gram427_run16_eq : (box17503_13_gram427_run8.bind (run row17503Orientation.signs 8 0x4296927664536592637254a192a172a142a1a27132513210519821a772969276a285954354a192a172a1823121a0321053a85198a285954354a1a341a0418231403142a021a0)) = box17503_13_gram427_run16 := by decide +kernel

private def box17503_13_gram427_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram427_run16.bind (run row17503Orientation.signs 8 0x4296927664536592637254a192a172a142a1a27132513210519821a772969276a285954354a192a172a1823121a0321053a85198a285))).map Grid.toRows)
private def box17503_13_gram427_run24 : Option (Grid 11) := box17503_13_gram427_run24Rows.map Grid.ofRows
private theorem box17503_13_gram427_run24_eq : (box17503_13_gram427_run16.bind (run row17503Orientation.signs 8 0x4296927664536592637254a192a172a142a1a27132513210519821a772969276a285954354a192a172a1823121a0321053a85198a285)) = box17503_13_gram427_run24 := by decide +kernel

private def box17503_13_gram427_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram427_run24.bind (run row17503Orientation.signs 8 0x4296927664536592637254a192a172a142a1a27132513210519821a772969276a285954354a1))).map Grid.toRows)
private def box17503_13_gram427_run32 : Option (Grid 11) := box17503_13_gram427_run32Rows.map Grid.ofRows
private theorem box17503_13_gram427_run32_eq : (box17503_13_gram427_run24.bind (run row17503Orientation.signs 8 0x4296927664536592637254a192a172a142a1a27132513210519821a772969276a285954354a1)) = box17503_13_gram427_run32 := by decide +kernel

private def box17503_13_gram427_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram427_run32.bind (run row17503Orientation.signs 8 0x4296927664536592637254a192a172a142a1a2713251))).map Grid.toRows)
private def box17503_13_gram427_run40 : Option (Grid 11) := box17503_13_gram427_run40Rows.map Grid.ofRows
private theorem box17503_13_gram427_run40_eq : (box17503_13_gram427_run32.bind (run row17503Orientation.signs 8 0x4296927664536592637254a192a172a142a1a2713251)) = box17503_13_gram427_run40 := by decide +kernel

private def box17503_13_gram427_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram427_run40.bind (run row17503Orientation.signs 3 0x429692766453))).map Grid.toRows)
private def box17503_13_gram427_run48 : Option (Grid 11) := box17503_13_gram427_run48Rows.map Grid.ofRows
private theorem box17503_13_gram427_run48_eq : (box17503_13_gram427_run40.bind (run row17503Orientation.signs 3 0x429692766453)) = box17503_13_gram427_run48 := by decide +kernel

private theorem box17503_13_gram427_run : box17503_13_gram425_right.bind (run row17503Orientation.signs 51 0x4296927664536592637254a192a172a142a1a27132513210519821a772969276a285954354a192a172a1823121a0321053a85198a285954354a1a341a0418231403142a021a0321093844381a251a94121a091a851a85198954397a184a154a1a381a081a941) = box17503_13_gram427_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x4296927664536592637254a192a172a142a1a27132513210519821a772969276a285954354a192a172a1823121a0321053a85198a285954354a1a341a0418231403142a021a0321093844381a251a94121a091a851a85198954397a184a154a1a381a081a941 box17503_13_gram427_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x4296927664536592637254a192a172a142a1a27132513210519821a772969276a285954354a192a172a1823121a0321053a85198a285954354a1a341a0418231403142a021a0321093844381a251a94121a091a851a8 box17503_13_gram427_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x4296927664536592637254a192a172a142a1a27132513210519821a772969276a285954354a192a172a1823121a0321053a85198a285954354a1a341a0418231403142a021a0 box17503_13_gram427_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x4296927664536592637254a192a172a142a1a27132513210519821a772969276a285954354a192a172a1823121a0321053a85198a285 box17503_13_gram427_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x4296927664536592637254a192a172a142a1a27132513210519821a772969276a285954354a1 box17503_13_gram427_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x4296927664536592637254a192a172a142a1a2713251 box17503_13_gram427_run40_eq (box17503_13_gram427_run48_eq))))))

def box17503_13_gram427 : Tree 11 := .close 51 0x4296927664536592637254a192a172a142a1a27132513210519821a772969276a285954354a192a172a1823121a0321053a85198a285954354a1a341a0418231403142a021a0321093844381a251a94121a091a851a85198954397a184a154a1a381a081a941
private theorem box17503_13_gram427_checked : box17503_13_gram427.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram425_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram427_run (by decide +kernel)

def box17503_13_gram425 : Tree 11 := .split 23 0x5198954354a15198954354a151989543a041403153a854a14381a341512051a850a884a1a38193814381a0818031 1 10 (82646686433206) box17503_13_gram426 box17503_13_gram427
private theorem box17503_13_gram425_checked : box17503_13_gram425.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram424_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram425_run box17503_13_gram425_left_eq box17503_13_gram425_right_eq box17503_13_gram426_checked box17503_13_gram427_checked

private def box17503_13_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram424_right.bind (run row17503Orientation.signs 8 0x21a77296a285924382434280321082a5938497a14381a941403142a021a0a2104210918484a140a14381a08184318031))).map Grid.toRows)
private def box17503_13_gram428_run0 : Option (Grid 11) := box17503_13_gram428_run0Rows.map Grid.ofRows
private theorem box17503_13_gram428_run0_eq : (box17503_13_gram424_right.bind (run row17503Orientation.signs 8 0x21a77296a285924382434280321082a5938497a14381a941403142a021a0a2104210918484a140a14381a08184318031)) = box17503_13_gram428_run0 := by decide +kernel

private def box17503_13_gram428_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram428_run0.bind (run row17503Orientation.signs 8 0x21a77296a285924382434280321082a5938497a14381a941403142a021a0a210))).map Grid.toRows)
private def box17503_13_gram428_run8 : Option (Grid 11) := box17503_13_gram428_run8Rows.map Grid.ofRows
private theorem box17503_13_gram428_run8_eq : (box17503_13_gram428_run0.bind (run row17503Orientation.signs 8 0x21a77296a285924382434280321082a5938497a14381a941403142a021a0a210)) = box17503_13_gram428_run8 := by decide +kernel

private def box17503_13_gram428_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram428_run8.bind (run row17503Orientation.signs 8 0x21a77296a285924382434280321082a5))).map Grid.toRows)
private def box17503_13_gram428_run16 : Option (Grid 11) := box17503_13_gram428_run16Rows.map Grid.ofRows
private theorem box17503_13_gram428_run16_eq : (box17503_13_gram428_run8.bind (run row17503Orientation.signs 8 0x21a77296a285924382434280321082a5)) = box17503_13_gram428_run16 := by decide +kernel

private theorem box17503_13_gram428_run : box17503_13_gram424_right.bind (run row17503Orientation.signs 24 0x21a77296a285924382434280321082a5938497a14381a941403142a021a0a2104210918484a140a14381a08184318031) = box17503_13_gram428_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x21a77296a285924382434280321082a5938497a14381a941403142a021a0a2104210918484a140a14381a08184318031 box17503_13_gram428_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x21a77296a285924382434280321082a5938497a14381a941403142a021a0a210 box17503_13_gram428_run8_eq (box17503_13_gram428_run16_eq))

def box17503_13_gram428 : Tree 11 := .close 24 0x21a77296a285924382434280321082a5938497a14381a941403142a021a0a2104210918484a140a14381a08184318031
private theorem box17503_13_gram428_checked : box17503_13_gram428.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram424_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram428_run (by decide +kernel)

def box17503_13_gram424 : Tree 11 := .split 1 0x91a8 1 8 (188213684013902) box17503_13_gram425 box17503_13_gram428
private theorem box17503_13_gram424_checked : box17503_13_gram424.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram422_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram424_run box17503_13_gram424_left_eq box17503_13_gram424_right_eq box17503_13_gram425_checked box17503_13_gram428_checked

def box17503_13_gram422 : Tree 11 := .split 4 0xa0414031438184a1 8 10 (-138346814106351) box17503_13_gram423 box17503_13_gram424
private theorem box17503_13_gram422_checked : box17503_13_gram422.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram421_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram422_run box17503_13_gram422_left_eq box17503_13_gram422_right_eq box17503_13_gram423_checked box17503_13_gram424_checked

private def box17503_13_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram421_right.bind (run row17503Orientation.signs 8 0xa04140317483438191a451a487a184a1a381))).map Grid.toRows)
private def box17503_13_gram429_run0 : Option (Grid 11) := box17503_13_gram429_run0Rows.map Grid.ofRows
private theorem box17503_13_gram429_run0_eq : (box17503_13_gram421_right.bind (run row17503Orientation.signs 8 0xa04140317483438191a451a487a184a1a381)) = box17503_13_gram429_run0 := by decide +kernel

private def box17503_13_gram429_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram429_run0.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_13_gram429_run8 : Option (Grid 11) := box17503_13_gram429_run8Rows.map Grid.ofRows
private theorem box17503_13_gram429_run8_eq : (box17503_13_gram429_run0.bind (run row17503Orientation.signs 1 0xa041)) = box17503_13_gram429_run8 := by decide +kernel

private theorem box17503_13_gram429_run : box17503_13_gram421_right.bind (run row17503Orientation.signs 9 0xa04140317483438191a451a487a184a1a381) = box17503_13_gram429_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa04140317483438191a451a487a184a1a381 box17503_13_gram429_run0_eq (box17503_13_gram429_run8_eq)

private def box17503_13_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram429_run8 0 0 8 10 (-138346814106351) false).map Grid.toRows)
private def box17503_13_gram429_left : Option (Grid 11) := box17503_13_gram429_leftRows.map Grid.ofRows
private theorem box17503_13_gram429_left_eq : splitChild? row17503Orientation.signs box17503_13_gram429_run8 0 0 8 10 (-138346814106351) false = box17503_13_gram429_left := by decide +kernel

private def box17503_13_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram429_run8 0 0 8 10 (-138346814106351) true).map Grid.toRows)
private def box17503_13_gram429_right : Option (Grid 11) := box17503_13_gram429_rightRows.map Grid.ofRows
private theorem box17503_13_gram429_right_eq : splitChild? row17503Orientation.signs box17503_13_gram429_run8 0 0 8 10 (-138346814106351) true = box17503_13_gram429_right := by decide +kernel

private def box17503_13_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram429_left.bind (run row17503Orientation.signs 8 0x8420428686946482823142802130321064a932a882a5a285a94142a021a0a310a210421091a886a787a184a140a1a081))).map Grid.toRows)
private def box17503_13_gram430_run0 : Option (Grid 11) := box17503_13_gram430_run0Rows.map Grid.ofRows
private theorem box17503_13_gram430_run0_eq : (box17503_13_gram429_left.bind (run row17503Orientation.signs 8 0x8420428686946482823142802130321064a932a882a5a285a94142a021a0a310a210421091a886a787a184a140a1a081)) = box17503_13_gram430_run0 := by decide +kernel

private def box17503_13_gram430_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram430_run0.bind (run row17503Orientation.signs 8 0x8420428686946482823142802130321064a932a882a5a285a94142a021a0a310))).map Grid.toRows)
private def box17503_13_gram430_run8 : Option (Grid 11) := box17503_13_gram430_run8Rows.map Grid.ofRows
private theorem box17503_13_gram430_run8_eq : (box17503_13_gram430_run0.bind (run row17503Orientation.signs 8 0x8420428686946482823142802130321064a932a882a5a285a94142a021a0a310)) = box17503_13_gram430_run8 := by decide +kernel

private def box17503_13_gram430_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram430_run8.bind (run row17503Orientation.signs 8 0x84204286869464828231428021303210))).map Grid.toRows)
private def box17503_13_gram430_run16 : Option (Grid 11) := box17503_13_gram430_run16Rows.map Grid.ofRows
private theorem box17503_13_gram430_run16_eq : (box17503_13_gram430_run8.bind (run row17503Orientation.signs 8 0x84204286869464828231428021303210)) = box17503_13_gram430_run16 := by decide +kernel

private theorem box17503_13_gram430_run : box17503_13_gram429_left.bind (run row17503Orientation.signs 24 0x8420428686946482823142802130321064a932a882a5a285a94142a021a0a310a210421091a886a787a184a140a1a081) = box17503_13_gram430_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x8420428686946482823142802130321064a932a882a5a285a94142a021a0a310a210421091a886a787a184a140a1a081 box17503_13_gram430_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x8420428686946482823142802130321064a932a882a5a285a94142a021a0a310 box17503_13_gram430_run8_eq (box17503_13_gram430_run16_eq))

def box17503_13_gram430 : Tree 11 := .close 24 0x8420428686946482823142802130321064a932a882a5a285a94142a021a0a310a210421091a886a787a184a140a1a081
private theorem box17503_13_gram430_checked : box17503_13_gram430.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram429_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram430_run (by decide +kernel)

private def box17503_13_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram429_right.bind (run row17503Orientation.signs 6 0x64a954a1a94153a891a851a8))).map Grid.toRows)
private def box17503_13_gram431_run0 : Option (Grid 11) := box17503_13_gram431_run0Rows.map Grid.ofRows
private theorem box17503_13_gram431_run0_eq : (box17503_13_gram429_right.bind (run row17503Orientation.signs 6 0x64a954a1a94153a891a851a8)) = box17503_13_gram431_run0 := by decide +kernel

private theorem box17503_13_gram431_run : box17503_13_gram429_right.bind (run row17503Orientation.signs 6 0x64a954a1a94153a891a851a8) = box17503_13_gram431_run0 :=
  box17503_13_gram431_run0_eq

private def box17503_13_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram431_run0 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram431_left : Option (Grid 11) := box17503_13_gram431_leftRows.map Grid.ofRows
private theorem box17503_13_gram431_left_eq : splitChild? row17503Orientation.signs box17503_13_gram431_run0 0 0 1 8 (188213684013902) false = box17503_13_gram431_left := by decide +kernel

private def box17503_13_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram431_run0 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram431_right : Option (Grid 11) := box17503_13_gram431_rightRows.map Grid.ofRows
private theorem box17503_13_gram431_right_eq : splitChild? row17503Orientation.signs box17503_13_gram431_run0 0 0 1 8 (188213684013902) true = box17503_13_gram431_right := by decide +kernel

private def box17503_13_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram431_left.bind (run row17503Orientation.signs 8 0x4276a285824372a142a172964276a285824392a172a172964276a285824392a172964276a285824392a172a142a17296a285824392a142a13210a285823121a03210a285823121a0a2858231321042a021a0a251a041403121a05198954397a174a154a14381a0414031421053a851a851987183954384a140a1a38193814381a0818031))).map Grid.toRows)
private def box17503_13_gram432_run0 : Option (Grid 11) := box17503_13_gram432_run0Rows.map Grid.ofRows
private theorem box17503_13_gram432_run0_eq : (box17503_13_gram431_left.bind (run row17503Orientation.signs 8 0x4276a285824372a142a172964276a285824392a172a172964276a285824392a172964276a285824392a172a142a17296a285824392a142a13210a285823121a03210a285823121a0a2858231321042a021a0a251a041403121a05198954397a174a154a14381a0414031421053a851a851987183954384a140a1a38193814381a0818031)) = box17503_13_gram432_run0 := by decide +kernel

private def box17503_13_gram432_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram432_run0.bind (run row17503Orientation.signs 8 0x4276a285824372a142a172964276a285824392a172a172964276a285824392a172964276a285824392a172a142a17296a285824392a142a13210a285823121a03210a285823121a0a2858231321042a021a0a251a041403121a05198954397a174a154a14381a0414031421053a851a851987183))).map Grid.toRows)
private def box17503_13_gram432_run8 : Option (Grid 11) := box17503_13_gram432_run8Rows.map Grid.ofRows
private theorem box17503_13_gram432_run8_eq : (box17503_13_gram432_run0.bind (run row17503Orientation.signs 8 0x4276a285824372a142a172964276a285824392a172a172964276a285824392a172964276a285824392a172a142a17296a285824392a142a13210a285823121a03210a285823121a0a2858231321042a021a0a251a041403121a05198954397a174a154a14381a0414031421053a851a851987183)) = box17503_13_gram432_run8 := by decide +kernel

private def box17503_13_gram432_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram432_run8.bind (run row17503Orientation.signs 8 0x4276a285824372a142a172964276a285824392a172a172964276a285824392a172964276a285824392a172a142a17296a285824392a142a13210a285823121a03210a285823121a0a2858231321042a021a0a251a041403121a05198954397a174a154a1))).map Grid.toRows)
private def box17503_13_gram432_run16 : Option (Grid 11) := box17503_13_gram432_run16Rows.map Grid.ofRows
private theorem box17503_13_gram432_run16_eq : (box17503_13_gram432_run8.bind (run row17503Orientation.signs 8 0x4276a285824372a142a172964276a285824392a172a172964276a285824392a172964276a285824392a172a142a17296a285824392a142a13210a285823121a03210a285823121a0a2858231321042a021a0a251a041403121a05198954397a174a154a1)) = box17503_13_gram432_run16 := by decide +kernel

private def box17503_13_gram432_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram432_run16.bind (run row17503Orientation.signs 8 0x4276a285824372a142a172964276a285824392a172a172964276a285824392a172964276a285824392a172a142a17296a285824392a142a13210a285823121a03210a285823121a0a2858231321042a021a0a251))).map Grid.toRows)
private def box17503_13_gram432_run24 : Option (Grid 11) := box17503_13_gram432_run24Rows.map Grid.ofRows
private theorem box17503_13_gram432_run24_eq : (box17503_13_gram432_run16.bind (run row17503Orientation.signs 8 0x4276a285824372a142a172964276a285824392a172a172964276a285824392a172964276a285824392a172a142a17296a285824392a142a13210a285823121a03210a285823121a0a2858231321042a021a0a251)) = box17503_13_gram432_run24 := by decide +kernel

private def box17503_13_gram432_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram432_run24.bind (run row17503Orientation.signs 8 0x4276a285824372a142a172964276a285824392a172a172964276a285824392a172964276a285824392a172a142a17296a285824392a142a13210a285823121a03210a285))).map Grid.toRows)
private def box17503_13_gram432_run32 : Option (Grid 11) := box17503_13_gram432_run32Rows.map Grid.ofRows
private theorem box17503_13_gram432_run32_eq : (box17503_13_gram432_run24.bind (run row17503Orientation.signs 8 0x4276a285824372a142a172964276a285824392a172a172964276a285824392a172964276a285824392a172a142a17296a285824392a142a13210a285823121a03210a285)) = box17503_13_gram432_run32 := by decide +kernel

private def box17503_13_gram432_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram432_run32.bind (run row17503Orientation.signs 8 0x4276a285824372a142a172964276a285824392a172a172964276a285824392a172964276a285824392a172a142a17296a2858243))).map Grid.toRows)
private def box17503_13_gram432_run40 : Option (Grid 11) := box17503_13_gram432_run40Rows.map Grid.ofRows
private theorem box17503_13_gram432_run40_eq : (box17503_13_gram432_run32.bind (run row17503Orientation.signs 8 0x4276a285824372a142a172964276a285824392a172a172964276a285824392a172964276a285824392a172a142a17296a2858243)) = box17503_13_gram432_run40 := by decide +kernel

private def box17503_13_gram432_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram432_run40.bind (run row17503Orientation.signs 8 0x4276a285824372a142a172964276a285824392a172a172964276a285824392a172964276))).map Grid.toRows)
private def box17503_13_gram432_run48 : Option (Grid 11) := box17503_13_gram432_run48Rows.map Grid.ofRows
private theorem box17503_13_gram432_run48_eq : (box17503_13_gram432_run40.bind (run row17503Orientation.signs 8 0x4276a285824372a142a172964276a285824392a172a172964276a285824392a172964276)) = box17503_13_gram432_run48 := by decide +kernel

private def box17503_13_gram432_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram432_run48.bind (run row17503Orientation.signs 8 0x4276a285824372a142a172964276a285824392a1))).map Grid.toRows)
private def box17503_13_gram432_run56 : Option (Grid 11) := box17503_13_gram432_run56Rows.map Grid.ofRows
private theorem box17503_13_gram432_run56_eq : (box17503_13_gram432_run48.bind (run row17503Orientation.signs 8 0x4276a285824372a142a172964276a285824392a1)) = box17503_13_gram432_run56 := by decide +kernel

private def box17503_13_gram432_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram432_run56.bind (run row17503Orientation.signs 2 0x4276a285))).map Grid.toRows)
private def box17503_13_gram432_run64 : Option (Grid 11) := box17503_13_gram432_run64Rows.map Grid.ofRows
private theorem box17503_13_gram432_run64_eq : (box17503_13_gram432_run56.bind (run row17503Orientation.signs 2 0x4276a285)) = box17503_13_gram432_run64 := by decide +kernel

private theorem box17503_13_gram432_run : box17503_13_gram431_left.bind (run row17503Orientation.signs 66 0x4276a285824372a142a172964276a285824392a172a172964276a285824392a172964276a285824392a172a142a17296a285824392a142a13210a285823121a03210a285823121a0a2858231321042a021a0a251a041403121a05198954397a174a154a14381a0414031421053a851a851987183954384a140a1a38193814381a0818031) = box17503_13_gram432_run64 :=
  run_from_eq row17503Orientation.signs 8 58 0x4276a285824372a142a172964276a285824392a172a172964276a285824392a172964276a285824392a172a142a17296a285824392a142a13210a285823121a03210a285823121a0a2858231321042a021a0a251a041403121a05198954397a174a154a14381a0414031421053a851a851987183954384a140a1a38193814381a0818031 box17503_13_gram432_run0_eq (run_from_eq row17503Orientation.signs 8 50 0x4276a285824372a142a172964276a285824392a172a172964276a285824392a172964276a285824392a172a142a17296a285824392a142a13210a285823121a03210a285823121a0a2858231321042a021a0a251a041403121a05198954397a174a154a14381a0414031421053a851a851987183 box17503_13_gram432_run8_eq (run_from_eq row17503Orientation.signs 8 42 0x4276a285824372a142a172964276a285824392a172a172964276a285824392a172964276a285824392a172a142a17296a285824392a142a13210a285823121a03210a285823121a0a2858231321042a021a0a251a041403121a05198954397a174a154a1 box17503_13_gram432_run16_eq (run_from_eq row17503Orientation.signs 8 34 0x4276a285824372a142a172964276a285824392a172a172964276a285824392a172964276a285824392a172a142a17296a285824392a142a13210a285823121a03210a285823121a0a2858231321042a021a0a251 box17503_13_gram432_run24_eq (run_from_eq row17503Orientation.signs 8 26 0x4276a285824372a142a172964276a285824392a172a172964276a285824392a172964276a285824392a172a142a17296a285824392a142a13210a285823121a03210a285 box17503_13_gram432_run32_eq (run_from_eq row17503Orientation.signs 8 18 0x4276a285824372a142a172964276a285824392a172a172964276a285824392a172964276a285824392a172a142a17296a2858243 box17503_13_gram432_run40_eq (run_from_eq row17503Orientation.signs 8 10 0x4276a285824372a142a172964276a285824392a172a172964276a285824392a172964276 box17503_13_gram432_run48_eq (run_from_eq row17503Orientation.signs 8 2 0x4276a285824372a142a172964276a285824392a1 box17503_13_gram432_run56_eq (box17503_13_gram432_run64_eq))))))))

private def box17503_13_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram432_run64 0 0 1 10 (95024492582794) false).map Grid.toRows)
private def box17503_13_gram432_left : Option (Grid 11) := box17503_13_gram432_leftRows.map Grid.ofRows
private theorem box17503_13_gram432_left_eq : splitChild? row17503Orientation.signs box17503_13_gram432_run64 0 0 1 10 (95024492582794) false = box17503_13_gram432_left := by decide +kernel

private def box17503_13_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram432_run64 0 0 1 10 (95024492582794) true).map Grid.toRows)
private def box17503_13_gram432_right : Option (Grid 11) := box17503_13_gram432_rightRows.map Grid.ofRows
private theorem box17503_13_gram432_right_eq : splitChild? row17503Orientation.signs box17503_13_gram432_run64 0 0 1 10 (95024492582794) true = box17503_13_gram432_right := by decide +kernel

private def box17503_13_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram432_left.bind (run row17503Orientation.signs 8 0xa21021a99276a285824397a184a172a142a1a941a04121a0))).map Grid.toRows)
private def box17503_13_gram433_run0 : Option (Grid 11) := box17503_13_gram433_run0Rows.map Grid.ofRows
private theorem box17503_13_gram433_run0_eq : (box17503_13_gram432_left.bind (run row17503Orientation.signs 8 0xa21021a99276a285824397a184a172a142a1a941a04121a0)) = box17503_13_gram433_run0 := by decide +kernel

private def box17503_13_gram433_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram433_run0.bind (run row17503Orientation.signs 4 0xa21021a99276a285))).map Grid.toRows)
private def box17503_13_gram433_run8 : Option (Grid 11) := box17503_13_gram433_run8Rows.map Grid.ofRows
private theorem box17503_13_gram433_run8_eq : (box17503_13_gram433_run0.bind (run row17503Orientation.signs 4 0xa21021a99276a285)) = box17503_13_gram433_run8 := by decide +kernel

private theorem box17503_13_gram433_run : box17503_13_gram432_left.bind (run row17503Orientation.signs 12 0xa21021a99276a285824397a184a172a142a1a941a04121a0) = box17503_13_gram433_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa21021a99276a285824397a184a172a142a1a941a04121a0 box17503_13_gram433_run0_eq (box17503_13_gram433_run8_eq)

def box17503_13_gram433 : Tree 11 := .close 12 0xa21021a99276a285824397a184a172a142a1a941a04121a0
private theorem box17503_13_gram433_checked : box17503_13_gram433.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram432_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram433_run (by decide +kernel)

private def box17503_13_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram432_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976297a192a172a142a14381a94121a0a210321072969276a28591a47183824397a187a184a192a172a1a08121a0))).map Grid.toRows)
private def box17503_13_gram434_run0 : Option (Grid 11) := box17503_13_gram434_run0Rows.map Grid.ofRows
private theorem box17503_13_gram434_run0_eq : (box17503_13_gram432_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976297a192a172a142a14381a94121a0a210321072969276a28591a47183824397a187a184a192a172a1a08121a0)) = box17503_13_gram434_run0 := by decide +kernel

private def box17503_13_gram434_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram434_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976297a192a172a142a14381a94121a0a210321072969276a28591a47183))).map Grid.toRows)
private def box17503_13_gram434_run8 : Option (Grid 11) := box17503_13_gram434_run8Rows.map Grid.ofRows
private theorem box17503_13_gram434_run8_eq : (box17503_13_gram434_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976297a192a172a142a14381a94121a0a210321072969276a28591a47183)) = box17503_13_gram434_run8 := by decide +kernel

private def box17503_13_gram434_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram434_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976297a192a172a142a14381a941))).map Grid.toRows)
private def box17503_13_gram434_run16 : Option (Grid 11) := box17503_13_gram434_run16Rows.map Grid.ofRows
private theorem box17503_13_gram434_run16_eq : (box17503_13_gram434_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976297a192a172a142a14381a941)) = box17503_13_gram434_run16 := by decide +kernel

private def box17503_13_gram434_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram434_run16.bind (run row17503Orientation.signs 5 0x21a7219772969276a285))).map Grid.toRows)
private def box17503_13_gram434_run24 : Option (Grid 11) := box17503_13_gram434_run24Rows.map Grid.ofRows
private theorem box17503_13_gram434_run24_eq : (box17503_13_gram434_run16.bind (run row17503Orientation.signs 5 0x21a7219772969276a285)) = box17503_13_gram434_run24 := by decide +kernel

private theorem box17503_13_gram434_run : box17503_13_gram432_right.bind (run row17503Orientation.signs 29 0x21a7219772969276a2858243976297a192a172a142a14381a94121a0a210321072969276a28591a47183824397a187a184a192a172a1a08121a0) = box17503_13_gram434_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x21a7219772969276a2858243976297a192a172a142a14381a94121a0a210321072969276a28591a47183824397a187a184a192a172a1a08121a0 box17503_13_gram434_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x21a7219772969276a2858243976297a192a172a142a14381a94121a0a210321072969276a28591a47183 box17503_13_gram434_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x21a7219772969276a2858243976297a192a172a142a14381a941 box17503_13_gram434_run16_eq (box17503_13_gram434_run24_eq)))

def box17503_13_gram434 : Tree 11 := .close 29 0x21a7219772969276a2858243976297a192a172a142a14381a94121a0a210321072969276a28591a47183824397a187a184a192a172a1a08121a0
private theorem box17503_13_gram434_checked : box17503_13_gram434.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram432_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram434_run (by decide +kernel)

def box17503_13_gram432 : Tree 11 := .split 66 0x4276a285824372a142a172964276a285824392a172a172964276a285824392a172964276a285824392a172a142a17296a285824392a142a13210a285823121a03210a285823121a0a2858231321042a021a0a251a041403121a05198954397a174a154a14381a0414031421053a851a851987183954384a140a1a38193814381a0818031 1 10 (95024492582794) box17503_13_gram433 box17503_13_gram434
private theorem box17503_13_gram432_checked : box17503_13_gram432.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram431_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram432_run box17503_13_gram432_left_eq box17503_13_gram432_right_eq box17503_13_gram433_checked box17503_13_gram434_checked

private def box17503_13_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram431_right.bind (run row17503Orientation.signs 8 0x321032a882a5a285a384824342a14381a251425121a05120a310a21050a8a08484a1a08184318031))).map Grid.toRows)
private def box17503_13_gram435_run0 : Option (Grid 11) := box17503_13_gram435_run0Rows.map Grid.ofRows
private theorem box17503_13_gram435_run0_eq : (box17503_13_gram431_right.bind (run row17503Orientation.signs 8 0x321032a882a5a285a384824342a14381a251425121a05120a310a21050a8a08484a1a08184318031)) = box17503_13_gram435_run0 := by decide +kernel

private def box17503_13_gram435_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram435_run0.bind (run row17503Orientation.signs 8 0x321032a882a5a285a384824342a14381a251425121a05120))).map Grid.toRows)
private def box17503_13_gram435_run8 : Option (Grid 11) := box17503_13_gram435_run8Rows.map Grid.ofRows
private theorem box17503_13_gram435_run8_eq : (box17503_13_gram435_run0.bind (run row17503Orientation.signs 8 0x321032a882a5a285a384824342a14381a251425121a05120)) = box17503_13_gram435_run8 := by decide +kernel

private def box17503_13_gram435_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram435_run8.bind (run row17503Orientation.signs 4 0x321032a882a5a285))).map Grid.toRows)
private def box17503_13_gram435_run16 : Option (Grid 11) := box17503_13_gram435_run16Rows.map Grid.ofRows
private theorem box17503_13_gram435_run16_eq : (box17503_13_gram435_run8.bind (run row17503Orientation.signs 4 0x321032a882a5a285)) = box17503_13_gram435_run16 := by decide +kernel

private theorem box17503_13_gram435_run : box17503_13_gram431_right.bind (run row17503Orientation.signs 20 0x321032a882a5a285a384824342a14381a251425121a05120a310a21050a8a08484a1a08184318031) = box17503_13_gram435_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x321032a882a5a285a384824342a14381a251425121a05120a310a21050a8a08484a1a08184318031 box17503_13_gram435_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a882a5a285a384824342a14381a251425121a05120 box17503_13_gram435_run8_eq (box17503_13_gram435_run16_eq))

def box17503_13_gram435 : Tree 11 := .close 20 0x321032a882a5a285a384824342a14381a251425121a05120a310a21050a8a08484a1a08184318031
private theorem box17503_13_gram435_checked : box17503_13_gram435.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram431_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram435_run (by decide +kernel)

def box17503_13_gram431 : Tree 11 := .split 6 0x64a954a1a94153a891a851a8 1 8 (188213684013902) box17503_13_gram432 box17503_13_gram435
private theorem box17503_13_gram431_checked : box17503_13_gram431.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram429_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram431_run box17503_13_gram431_left_eq box17503_13_gram431_right_eq box17503_13_gram432_checked box17503_13_gram435_checked

def box17503_13_gram429 : Tree 11 := .split 9 0xa04140317483438191a451a487a184a1a381 8 10 (-138346814106351) box17503_13_gram430 box17503_13_gram431
private theorem box17503_13_gram429_checked : box17503_13_gram429.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram421_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram429_run box17503_13_gram429_left_eq box17503_13_gram429_right_eq box17503_13_gram430_checked box17503_13_gram431_checked

def box17503_13_gram421 : Tree 11 := .split 1 0x8431 1 10 (88835589508000) box17503_13_gram422 box17503_13_gram429
theorem box17503_13_gram421_checked : box17503_13_gram421.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram397_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram421_run box17503_13_gram421_left_eq box17503_13_gram421_right_eq box17503_13_gram422_checked box17503_13_gram429_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
