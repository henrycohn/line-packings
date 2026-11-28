module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram415_right.bind (run row17503Orientation.signs 4 0x438184a1a0818431))).map Grid.toRows)
private def box17503_14_gram439_run0 : Option (Grid 11) := box17503_14_gram439_run0Rows.map Grid.ofRows
private theorem box17503_14_gram439_run0_eq : (box17503_14_gram415_right.bind (run row17503Orientation.signs 4 0x438184a1a0818431)) = box17503_14_gram439_run0 := by decide +kernel

private theorem box17503_14_gram439_run : box17503_14_gram415_right.bind (run row17503Orientation.signs 4 0x438184a1a0818431) = box17503_14_gram439_run0 :=
  box17503_14_gram439_run0_eq

private def box17503_14_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram439_run0 0 0 1 10 (89710961707705) false).map Grid.toRows)
private def box17503_14_gram439_left : Option (Grid 11) := box17503_14_gram439_leftRows.map Grid.ofRows
private theorem box17503_14_gram439_left_eq : splitChild? row17503Orientation.signs box17503_14_gram439_run0 0 0 1 10 (89710961707705) false = box17503_14_gram439_left := by decide +kernel

private def box17503_14_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram439_run0 0 0 1 10 (89710961707705) true).map Grid.toRows)
private def box17503_14_gram439_right : Option (Grid 11) := box17503_14_gram439_rightRows.map Grid.ofRows
private theorem box17503_14_gram439_right_eq : splitChild? row17503Orientation.signs box17503_14_gram439_run0 0 0 1 10 (89710961707705) true = box17503_14_gram439_right := by decide +kernel

private def box17503_14_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram439_left.bind (run row17503Orientation.signs 6 0x321021a0a0414031438184a1))).map Grid.toRows)
private def box17503_14_gram440_run0 : Option (Grid 11) := box17503_14_gram440_run0Rows.map Grid.ofRows
private theorem box17503_14_gram440_run0_eq : (box17503_14_gram439_left.bind (run row17503Orientation.signs 6 0x321021a0a0414031438184a1)) = box17503_14_gram440_run0 := by decide +kernel

private theorem box17503_14_gram440_run : box17503_14_gram439_left.bind (run row17503Orientation.signs 6 0x321021a0a0414031438184a1) = box17503_14_gram440_run0 :=
  box17503_14_gram440_run0_eq

private def box17503_14_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram440_run0 0 0 8 10 (-139024183135517) false).map Grid.toRows)
private def box17503_14_gram440_left : Option (Grid 11) := box17503_14_gram440_leftRows.map Grid.ofRows
private theorem box17503_14_gram440_left_eq : splitChild? row17503Orientation.signs box17503_14_gram440_run0 0 0 8 10 (-139024183135517) false = box17503_14_gram440_left := by decide +kernel

private def box17503_14_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram440_run0 0 0 8 10 (-139024183135517) true).map Grid.toRows)
private def box17503_14_gram440_right : Option (Grid 11) := box17503_14_gram440_rightRows.map Grid.ofRows
private theorem box17503_14_gram440_right_eq : splitChild? row17503Orientation.signs box17503_14_gram440_run0 0 0 8 10 (-139024183135517) true = box17503_14_gram440_right := by decide +kernel

private def box17503_14_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram440_left.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372a142a1a2858243427672a142a132107296a28592a1823142a021a0a285a04182314031321064a997a174a14381a94121a091a8a285748387a184a1a081))).map Grid.toRows)
private def box17503_14_gram441_run0 : Option (Grid 11) := box17503_14_gram441_run0Rows.map Grid.ofRows
private theorem box17503_14_gram441_run0_eq : (box17503_14_gram440_left.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372a142a1a2858243427672a142a132107296a28592a1823142a021a0a285a04182314031321064a997a174a14381a94121a091a8a285748387a184a1a081)) = box17503_14_gram441_run0 := by decide +kernel

private def box17503_14_gram441_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram441_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372a142a1a2858243427672a142a132107296a28592a1823142a021a0a285a04182314031321064a997a174a14381))).map Grid.toRows)
private def box17503_14_gram441_run8 : Option (Grid 11) := box17503_14_gram441_run8Rows.map Grid.ofRows
private theorem box17503_14_gram441_run8_eq : (box17503_14_gram441_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372a142a1a2858243427672a142a132107296a28592a1823142a021a0a285a04182314031321064a997a174a14381)) = box17503_14_gram441_run8 := by decide +kernel

private def box17503_14_gram441_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram441_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372a142a1a2858243427672a142a132107296a28592a1823142a021a0a285))).map Grid.toRows)
private def box17503_14_gram441_run16 : Option (Grid 11) := box17503_14_gram441_run16Rows.map Grid.ofRows
private theorem box17503_14_gram441_run16_eq : (box17503_14_gram441_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372a142a1a2858243427672a142a132107296a28592a1823142a021a0a285)) = box17503_14_gram441_run16 := by decide +kernel

private def box17503_14_gram441_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram441_run16.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372a142a1a2858243427672a142a1))).map Grid.toRows)
private def box17503_14_gram441_run24 : Option (Grid 11) := box17503_14_gram441_run24Rows.map Grid.ofRows
private theorem box17503_14_gram441_run24_eq : (box17503_14_gram441_run16.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372a142a1a2858243427672a142a1)) = box17503_14_gram441_run24 := by decide +kernel

private def box17503_14_gram441_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram441_run24.bind (run row17503Orientation.signs 4 0xa21021a99276a285))).map Grid.toRows)
private def box17503_14_gram441_run32 : Option (Grid 11) := box17503_14_gram441_run32Rows.map Grid.ofRows
private theorem box17503_14_gram441_run32_eq : (box17503_14_gram441_run24.bind (run row17503Orientation.signs 4 0xa21021a99276a285)) = box17503_14_gram441_run32 := by decide +kernel

private theorem box17503_14_gram441_run : box17503_14_gram440_left.bind (run row17503Orientation.signs 36 0xa21021a99276a285824372a142a1a2858243427672a142a132107296a28592a1823142a021a0a285a04182314031321064a997a174a14381a94121a091a8a285748387a184a1a081) = box17503_14_gram441_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa21021a99276a285824372a142a1a2858243427672a142a132107296a28592a1823142a021a0a285a04182314031321064a997a174a14381a94121a091a8a285748387a184a1a081 box17503_14_gram441_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa21021a99276a285824372a142a1a2858243427672a142a132107296a28592a1823142a021a0a285a04182314031321064a997a174a14381 box17503_14_gram441_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa21021a99276a285824372a142a1a2858243427672a142a132107296a28592a1823142a021a0a285 box17503_14_gram441_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa21021a99276a285824372a142a1a2858243427672a142a1 box17503_14_gram441_run24_eq (box17503_14_gram441_run32_eq))))

def box17503_14_gram441 : Tree 11 := .close 36 0xa21021a99276a285824372a142a1a2858243427672a142a132107296a28592a1823142a021a0a285a04182314031321064a997a174a14381a94121a091a8a285748387a184a1a081
private theorem box17503_14_gram441_checked : box17503_14_gram441.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram440_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram441_run (by decide +kernel)

private def box17503_14_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram440_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_14_gram442_run0 : Option (Grid 11) := box17503_14_gram442_run0Rows.map Grid.ofRows
private theorem box17503_14_gram442_run0_eq : (box17503_14_gram440_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_14_gram442_run0 := by decide +kernel

private theorem box17503_14_gram442_run : box17503_14_gram440_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_14_gram442_run0 :=
  box17503_14_gram442_run0_eq

private def box17503_14_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram442_run0 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram442_left : Option (Grid 11) := box17503_14_gram442_leftRows.map Grid.ofRows
private theorem box17503_14_gram442_left_eq : splitChild? row17503Orientation.signs box17503_14_gram442_run0 0 0 1 8 (188687280159868) false = box17503_14_gram442_left := by decide +kernel

private def box17503_14_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram442_run0 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram442_right : Option (Grid 11) := box17503_14_gram442_rightRows.map Grid.ofRows
private theorem box17503_14_gram442_right_eq : splitChild? row17503Orientation.signs box17503_14_gram442_run0 0 0 1 8 (188687280159868) true = box17503_14_gram442_right := by decide +kernel

private def box17503_14_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram442_left.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a153a84381a341a0414031512051a850a884a1a38193814381a0818031))).map Grid.toRows)
private def box17503_14_gram443_run0 : Option (Grid 11) := box17503_14_gram443_run0Rows.map Grid.ofRows
private theorem box17503_14_gram443_run0_eq : (box17503_14_gram442_left.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a153a84381a341a0414031512051a850a884a1a38193814381a0818031)) = box17503_14_gram443_run0 := by decide +kernel

private def box17503_14_gram443_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram443_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a153a84381a341a04140315120))).map Grid.toRows)
private def box17503_14_gram443_run8 : Option (Grid 11) := box17503_14_gram443_run8Rows.map Grid.ofRows
private theorem box17503_14_gram443_run8_eq : (box17503_14_gram443_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a153a84381a341a04140315120)) = box17503_14_gram443_run8 := by decide +kernel

private def box17503_14_gram443_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram443_run8.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198))).map Grid.toRows)
private def box17503_14_gram443_run16 : Option (Grid 11) := box17503_14_gram443_run16Rows.map Grid.ofRows
private theorem box17503_14_gram443_run16_eq : (box17503_14_gram443_run8.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198)) = box17503_14_gram443_run16 := by decide +kernel

private def box17503_14_gram443_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram443_run16.bind (run row17503Orientation.signs 2 0x51989543))).map Grid.toRows)
private def box17503_14_gram443_run24 : Option (Grid 11) := box17503_14_gram443_run24Rows.map Grid.ofRows
private theorem box17503_14_gram443_run24_eq : (box17503_14_gram443_run16.bind (run row17503Orientation.signs 2 0x51989543)) = box17503_14_gram443_run24 := by decide +kernel

private theorem box17503_14_gram443_run : box17503_14_gram442_left.bind (run row17503Orientation.signs 26 0x5198954354a15198954354a15198954354a15198954354a153a84381a341a0414031512051a850a884a1a38193814381a0818031) = box17503_14_gram443_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x5198954354a15198954354a15198954354a15198954354a153a84381a341a0414031512051a850a884a1a38193814381a0818031 box17503_14_gram443_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x5198954354a15198954354a15198954354a15198954354a153a84381a341a04140315120 box17503_14_gram443_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x5198954354a15198954354a15198954354a15198 box17503_14_gram443_run16_eq (box17503_14_gram443_run24_eq)))

private def box17503_14_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram443_run24 0 0 1 10 (83546809029228) false).map Grid.toRows)
private def box17503_14_gram443_left : Option (Grid 11) := box17503_14_gram443_leftRows.map Grid.ofRows
private theorem box17503_14_gram443_left_eq : splitChild? row17503Orientation.signs box17503_14_gram443_run24 0 0 1 10 (83546809029228) false = box17503_14_gram443_left := by decide +kernel

private def box17503_14_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram443_run24 0 0 1 10 (83546809029228) true).map Grid.toRows)
private def box17503_14_gram443_right : Option (Grid 11) := box17503_14_gram443_rightRows.map Grid.ofRows
private theorem box17503_14_gram443_right_eq : splitChild? row17503Orientation.signs box17503_14_gram443_run24 0 0 1 10 (83546809029228) true = box17503_14_gram443_right := by decide +kernel

private def box17503_14_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram443_left.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a1a271a2517251823121a03210729675a192a1a251a341a041403121a051a85198954354a14381a25121a051a85198954397a184a154a1a381a251a941a04121a0))).map Grid.toRows)
private def box17503_14_gram444_run0 : Option (Grid 11) := box17503_14_gram444_run0Rows.map Grid.ofRows
private theorem box17503_14_gram444_run0_eq : (box17503_14_gram443_left.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a1a271a2517251823121a03210729675a192a1a251a341a041403121a051a85198954354a14381a25121a051a85198954397a184a154a1a381a251a941a04121a0)) = box17503_14_gram444_run0 := by decide +kernel

private def box17503_14_gram444_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram444_run0.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a1a271a2517251823121a03210729675a192a1a251a341a041403121a051a85198954354a14381a25121a051a851989543))).map Grid.toRows)
private def box17503_14_gram444_run8 : Option (Grid 11) := box17503_14_gram444_run8Rows.map Grid.ofRows
private theorem box17503_14_gram444_run8_eq : (box17503_14_gram444_run0.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a1a271a2517251823121a03210729675a192a1a251a341a041403121a051a85198954354a14381a25121a051a851989543)) = box17503_14_gram444_run8 := by decide +kernel

private def box17503_14_gram444_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram444_run8.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a1a271a2517251823121a03210729675a192a1a251a341a041403121a051a85198))).map Grid.toRows)
private def box17503_14_gram444_run16 : Option (Grid 11) := box17503_14_gram444_run16Rows.map Grid.ofRows
private theorem box17503_14_gram444_run16_eq : (box17503_14_gram444_run8.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a1a271a2517251823121a03210729675a192a1a251a341a041403121a051a85198)) = box17503_14_gram444_run16 := by decide +kernel

private def box17503_14_gram444_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram444_run16.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a1a271a2517251823121a03210729675a1))).map Grid.toRows)
private def box17503_14_gram444_run24 : Option (Grid 11) := box17503_14_gram444_run24Rows.map Grid.ofRows
private theorem box17503_14_gram444_run24_eq : (box17503_14_gram444_run16.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a1a271a2517251823121a03210729675a1)) = box17503_14_gram444_run24 := by decide +kernel

private def box17503_14_gram444_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram444_run24.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a1))).map Grid.toRows)
private def box17503_14_gram444_run32 : Option (Grid 11) := box17503_14_gram444_run32Rows.map Grid.ofRows
private theorem box17503_14_gram444_run32_eq : (box17503_14_gram444_run24.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a1)) = box17503_14_gram444_run32 := by decide +kernel

private def box17503_14_gram444_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram444_run32.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_14_gram444_run40 : Option (Grid 11) := box17503_14_gram444_run40Rows.map Grid.ofRows
private theorem box17503_14_gram444_run40_eq : (box17503_14_gram444_run32.bind (run row17503Orientation.signs 1 0x3210)) = box17503_14_gram444_run40 := by decide +kernel

private theorem box17503_14_gram444_run : box17503_14_gram443_left.bind (run row17503Orientation.signs 41 0x321021a932a821a77296927682a5a28592a1a271a2517251823121a03210729675a192a1a251a341a041403121a051a85198954354a14381a25121a051a85198954397a184a154a1a381a251a941a04121a0) = box17503_14_gram444_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x321021a932a821a77296927682a5a28592a1a271a2517251823121a03210729675a192a1a251a341a041403121a051a85198954354a14381a25121a051a85198954397a184a154a1a381a251a941a04121a0 box17503_14_gram444_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x321021a932a821a77296927682a5a28592a1a271a2517251823121a03210729675a192a1a251a341a041403121a051a85198954354a14381a25121a051a851989543 box17503_14_gram444_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x321021a932a821a77296927682a5a28592a1a271a2517251823121a03210729675a192a1a251a341a041403121a051a85198 box17503_14_gram444_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x321021a932a821a77296927682a5a28592a1a271a2517251823121a03210729675a1 box17503_14_gram444_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x321021a932a821a77296927682a5a28592a1 box17503_14_gram444_run32_eq (box17503_14_gram444_run40_eq)))))

def box17503_14_gram444 : Tree 11 := .close 41 0x321021a932a821a77296927682a5a28592a1a271a2517251823121a03210729675a192a1a251a341a041403121a051a85198954354a14381a25121a051a85198954397a184a154a1a381a251a941a04121a0
private theorem box17503_14_gram444_checked : box17503_14_gram444.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram443_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram444_run (by decide +kernel)

private def box17503_14_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram443_right.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a1a271a32172969276a28592a172a1823121a03210a285a0418231403121a032104381a251a94121a091a85198954397a184a154a1a381a081a941))).map Grid.toRows)
private def box17503_14_gram445_run0 : Option (Grid 11) := box17503_14_gram445_run0Rows.map Grid.ofRows
private theorem box17503_14_gram445_run0_eq : (box17503_14_gram443_right.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a1a271a32172969276a28592a172a1823121a03210a285a0418231403121a032104381a251a94121a091a85198954397a184a154a1a381a081a941)) = box17503_14_gram445_run0 := by decide +kernel

private def box17503_14_gram445_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram445_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a1a271a32172969276a28592a172a1823121a03210a285a0418231403121a032104381a251a94121a091a8))).map Grid.toRows)
private def box17503_14_gram445_run8 : Option (Grid 11) := box17503_14_gram445_run8Rows.map Grid.ofRows
private theorem box17503_14_gram445_run8_eq : (box17503_14_gram445_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a1a271a32172969276a28592a172a1823121a03210a285a0418231403121a032104381a251a94121a091a8)) = box17503_14_gram445_run8 := by decide +kernel

private def box17503_14_gram445_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram445_run8.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a1a271a32172969276a28592a172a1823121a03210a285a0418231))).map Grid.toRows)
private def box17503_14_gram445_run16 : Option (Grid 11) := box17503_14_gram445_run16Rows.map Grid.ofRows
private theorem box17503_14_gram445_run16_eq : (box17503_14_gram445_run8.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a1a271a32172969276a28592a172a1823121a03210a285a0418231)) = box17503_14_gram445_run16 := by decide +kernel

private def box17503_14_gram445_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram445_run16.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a1a271a32172969276a285))).map Grid.toRows)
private def box17503_14_gram445_run24 : Option (Grid 11) := box17503_14_gram445_run24Rows.map Grid.ofRows
private theorem box17503_14_gram445_run24_eq : (box17503_14_gram445_run16.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a1a271a32172969276a285)) = box17503_14_gram445_run24 := by decide +kernel

private def box17503_14_gram445_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram445_run24.bind (run row17503Orientation.signs 3 0x321021a932a8))).map Grid.toRows)
private def box17503_14_gram445_run32 : Option (Grid 11) := box17503_14_gram445_run32Rows.map Grid.ofRows
private theorem box17503_14_gram445_run32_eq : (box17503_14_gram445_run24.bind (run row17503Orientation.signs 3 0x321021a932a8)) = box17503_14_gram445_run32 := by decide +kernel

private theorem box17503_14_gram445_run : box17503_14_gram443_right.bind (run row17503Orientation.signs 35 0x321021a932a8927682a572a1a271a32172969276a28592a172a1823121a03210a285a0418231403121a032104381a251a94121a091a85198954397a184a154a1a381a081a941) = box17503_14_gram445_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x321021a932a8927682a572a1a271a32172969276a28592a172a1823121a03210a285a0418231403121a032104381a251a94121a091a85198954397a184a154a1a381a081a941 box17503_14_gram445_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x321021a932a8927682a572a1a271a32172969276a28592a172a1823121a03210a285a0418231403121a032104381a251a94121a091a8 box17503_14_gram445_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x321021a932a8927682a572a1a271a32172969276a28592a172a1823121a03210a285a0418231 box17503_14_gram445_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x321021a932a8927682a572a1a271a32172969276a285 box17503_14_gram445_run24_eq (box17503_14_gram445_run32_eq))))

def box17503_14_gram445 : Tree 11 := .close 35 0x321021a932a8927682a572a1a271a32172969276a28592a172a1823121a03210a285a0418231403121a032104381a251a94121a091a85198954397a184a154a1a381a081a941
private theorem box17503_14_gram445_checked : box17503_14_gram445.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram443_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram445_run (by decide +kernel)

def box17503_14_gram443 : Tree 11 := .split 26 0x5198954354a15198954354a15198954354a15198954354a153a84381a341a0414031512051a850a884a1a38193814381a0818031 1 10 (83546809029228) box17503_14_gram444 box17503_14_gram445
private theorem box17503_14_gram443_checked : box17503_14_gram443.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram442_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram443_run box17503_14_gram443_left_eq box17503_14_gram443_right_eq box17503_14_gram444_checked box17503_14_gram445_checked

private def box17503_14_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram442_right.bind (run row17503Orientation.signs 8 0x4296927664536592637254a192a172a13281a25142802130321053a832a85198729682a5a285a384954397a154a192a14381a251a9418231403142a021a05120a21053a891a851a850a89384918484a140a1a3814381a08184318031))).map Grid.toRows)
private def box17503_14_gram446_run0 : Option (Grid 11) := box17503_14_gram446_run0Rows.map Grid.ofRows
private theorem box17503_14_gram446_run0_eq : (box17503_14_gram442_right.bind (run row17503Orientation.signs 8 0x4296927664536592637254a192a172a13281a25142802130321053a832a85198729682a5a285a384954397a154a192a14381a251a9418231403142a021a05120a21053a891a851a850a89384918484a140a1a3814381a08184318031)) = box17503_14_gram446_run0 := by decide +kernel

private def box17503_14_gram446_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram446_run0.bind (run row17503Orientation.signs 8 0x4296927664536592637254a192a172a13281a25142802130321053a832a85198729682a5a285a384954397a154a192a14381a251a9418231403142a021a05120a21053a891a851a850a89384))).map Grid.toRows)
private def box17503_14_gram446_run8 : Option (Grid 11) := box17503_14_gram446_run8Rows.map Grid.ofRows
private theorem box17503_14_gram446_run8_eq : (box17503_14_gram446_run0.bind (run row17503Orientation.signs 8 0x4296927664536592637254a192a172a13281a25142802130321053a832a85198729682a5a285a384954397a154a192a14381a251a9418231403142a021a05120a21053a891a851a850a89384)) = box17503_14_gram446_run8 := by decide +kernel

private def box17503_14_gram446_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram446_run8.bind (run row17503Orientation.signs 8 0x4296927664536592637254a192a172a13281a25142802130321053a832a85198729682a5a285a384954397a154a192a14381a251a9418231403142a0))).map Grid.toRows)
private def box17503_14_gram446_run16 : Option (Grid 11) := box17503_14_gram446_run16Rows.map Grid.ofRows
private theorem box17503_14_gram446_run16_eq : (box17503_14_gram446_run8.bind (run row17503Orientation.signs 8 0x4296927664536592637254a192a172a13281a25142802130321053a832a85198729682a5a285a384954397a154a192a14381a251a9418231403142a0)) = box17503_14_gram446_run16 := by decide +kernel

private def box17503_14_gram446_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram446_run16.bind (run row17503Orientation.signs 8 0x4296927664536592637254a192a172a13281a25142802130321053a832a85198729682a5a285a384954397a1))).map Grid.toRows)
private def box17503_14_gram446_run24 : Option (Grid 11) := box17503_14_gram446_run24Rows.map Grid.ofRows
private theorem box17503_14_gram446_run24_eq : (box17503_14_gram446_run16.bind (run row17503Orientation.signs 8 0x4296927664536592637254a192a172a13281a25142802130321053a832a85198729682a5a285a384954397a1)) = box17503_14_gram446_run24 := by decide +kernel

private def box17503_14_gram446_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram446_run24.bind (run row17503Orientation.signs 8 0x4296927664536592637254a192a172a13281a25142802130321053a8))).map Grid.toRows)
private def box17503_14_gram446_run32 : Option (Grid 11) := box17503_14_gram446_run32Rows.map Grid.ofRows
private theorem box17503_14_gram446_run32_eq : (box17503_14_gram446_run24.bind (run row17503Orientation.signs 8 0x4296927664536592637254a192a172a13281a25142802130321053a8)) = box17503_14_gram446_run32 := by decide +kernel

private def box17503_14_gram446_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram446_run32.bind (run row17503Orientation.signs 6 0x4296927664536592637254a1))).map Grid.toRows)
private def box17503_14_gram446_run40 : Option (Grid 11) := box17503_14_gram446_run40Rows.map Grid.ofRows
private theorem box17503_14_gram446_run40_eq : (box17503_14_gram446_run32.bind (run row17503Orientation.signs 6 0x4296927664536592637254a1)) = box17503_14_gram446_run40 := by decide +kernel

private theorem box17503_14_gram446_run : box17503_14_gram442_right.bind (run row17503Orientation.signs 46 0x4296927664536592637254a192a172a13281a25142802130321053a832a85198729682a5a285a384954397a154a192a14381a251a9418231403142a021a05120a21053a891a851a850a89384918484a140a1a3814381a08184318031) = box17503_14_gram446_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x4296927664536592637254a192a172a13281a25142802130321053a832a85198729682a5a285a384954397a154a192a14381a251a9418231403142a021a05120a21053a891a851a850a89384918484a140a1a3814381a08184318031 box17503_14_gram446_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x4296927664536592637254a192a172a13281a25142802130321053a832a85198729682a5a285a384954397a154a192a14381a251a9418231403142a021a05120a21053a891a851a850a89384 box17503_14_gram446_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x4296927664536592637254a192a172a13281a25142802130321053a832a85198729682a5a285a384954397a154a192a14381a251a9418231403142a0 box17503_14_gram446_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x4296927664536592637254a192a172a13281a25142802130321053a832a85198729682a5a285a384954397a1 box17503_14_gram446_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x4296927664536592637254a192a172a13281a25142802130321053a8 box17503_14_gram446_run32_eq (box17503_14_gram446_run40_eq)))))

def box17503_14_gram446 : Tree 11 := .close 46 0x4296927664536592637254a192a172a13281a25142802130321053a832a85198729682a5a285a384954397a154a192a14381a251a9418231403142a021a05120a21053a891a851a850a89384918484a140a1a3814381a08184318031
private theorem box17503_14_gram446_checked : box17503_14_gram446.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram442_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram446_run (by decide +kernel)

def box17503_14_gram442 : Tree 11 := .split 1 0x91a8 1 8 (188687280159868) box17503_14_gram443 box17503_14_gram446
private theorem box17503_14_gram442_checked : box17503_14_gram442.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram440_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram442_run box17503_14_gram442_left_eq box17503_14_gram442_right_eq box17503_14_gram443_checked box17503_14_gram446_checked

def box17503_14_gram440 : Tree 11 := .split 6 0x321021a0a0414031438184a1 8 10 (-139024183135517) box17503_14_gram441 box17503_14_gram442
private theorem box17503_14_gram440_checked : box17503_14_gram440.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram439_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram440_run box17503_14_gram440_left_eq box17503_14_gram440_right_eq box17503_14_gram441_checked box17503_14_gram442_checked

private def box17503_14_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram439_right.bind (run row17503Orientation.signs 8 0x321021a0a310a041403164a94381a94191a891a451a4748387a184a1a081))).map Grid.toRows)
private def box17503_14_gram447_run0 : Option (Grid 11) := box17503_14_gram447_run0Rows.map Grid.ofRows
private theorem box17503_14_gram447_run0_eq : (box17503_14_gram439_right.bind (run row17503Orientation.signs 8 0x321021a0a310a041403164a94381a94191a891a451a4748387a184a1a081)) = box17503_14_gram447_run0 := by decide +kernel

private def box17503_14_gram447_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram447_run0.bind (run row17503Orientation.signs 7 0x321021a0a310a041403164a94381))).map Grid.toRows)
private def box17503_14_gram447_run8 : Option (Grid 11) := box17503_14_gram447_run8Rows.map Grid.ofRows
private theorem box17503_14_gram447_run8_eq : (box17503_14_gram447_run0.bind (run row17503Orientation.signs 7 0x321021a0a310a041403164a94381)) = box17503_14_gram447_run8 := by decide +kernel

private theorem box17503_14_gram447_run : box17503_14_gram439_right.bind (run row17503Orientation.signs 15 0x321021a0a310a041403164a94381a94191a891a451a4748387a184a1a081) = box17503_14_gram447_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x321021a0a310a041403164a94381a94191a891a451a4748387a184a1a081 box17503_14_gram447_run0_eq (box17503_14_gram447_run8_eq)

private def box17503_14_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram447_run8 0 0 8 10 (-139024183135517) false).map Grid.toRows)
private def box17503_14_gram447_left : Option (Grid 11) := box17503_14_gram447_leftRows.map Grid.ofRows
private theorem box17503_14_gram447_left_eq : splitChild? row17503Orientation.signs box17503_14_gram447_run8 0 0 8 10 (-139024183135517) false = box17503_14_gram447_left := by decide +kernel

private def box17503_14_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram447_run8 0 0 8 10 (-139024183135517) true).map Grid.toRows)
private def box17503_14_gram447_right : Option (Grid 11) := box17503_14_gram447_rightRows.map Grid.ofRows
private theorem box17503_14_gram447_right_eq : splitChild? row17503Orientation.signs box17503_14_gram447_run8 0 0 8 10 (-139024183135517) true = box17503_14_gram447_right := by decide +kernel

private def box17503_14_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram447_left.bind (run row17503Orientation.signs 8 0x813282312130321032a882a5a285a384824342a1438142a021a0a310a2104210a28584a140a1a081))).map Grid.toRows)
private def box17503_14_gram448_run0 : Option (Grid 11) := box17503_14_gram448_run0Rows.map Grid.ofRows
private theorem box17503_14_gram448_run0_eq : (box17503_14_gram447_left.bind (run row17503Orientation.signs 8 0x813282312130321032a882a5a285a384824342a1438142a021a0a310a2104210a28584a140a1a081)) = box17503_14_gram448_run0 := by decide +kernel

private def box17503_14_gram448_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram448_run0.bind (run row17503Orientation.signs 8 0x813282312130321032a882a5a285a384824342a1438142a0))).map Grid.toRows)
private def box17503_14_gram448_run8 : Option (Grid 11) := box17503_14_gram448_run8Rows.map Grid.ofRows
private theorem box17503_14_gram448_run8_eq : (box17503_14_gram448_run0.bind (run row17503Orientation.signs 8 0x813282312130321032a882a5a285a384824342a1438142a0)) = box17503_14_gram448_run8 := by decide +kernel

private def box17503_14_gram448_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram448_run8.bind (run row17503Orientation.signs 4 0x8132823121303210))).map Grid.toRows)
private def box17503_14_gram448_run16 : Option (Grid 11) := box17503_14_gram448_run16Rows.map Grid.ofRows
private theorem box17503_14_gram448_run16_eq : (box17503_14_gram448_run8.bind (run row17503Orientation.signs 4 0x8132823121303210)) = box17503_14_gram448_run16 := by decide +kernel

private theorem box17503_14_gram448_run : box17503_14_gram447_left.bind (run row17503Orientation.signs 20 0x813282312130321032a882a5a285a384824342a1438142a021a0a310a2104210a28584a140a1a081) = box17503_14_gram448_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x813282312130321032a882a5a285a384824342a1438142a021a0a310a2104210a28584a140a1a081 box17503_14_gram448_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x813282312130321032a882a5a285a384824342a1438142a0 box17503_14_gram448_run8_eq (box17503_14_gram448_run16_eq))

def box17503_14_gram448 : Tree 11 := .close 20 0x813282312130321032a882a5a285a384824342a1438142a021a0a310a2104210a28584a140a1a081
private theorem box17503_14_gram448_checked : box17503_14_gram448.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram447_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram448_run (by decide +kernel)

private def box17503_14_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram447_right.bind (run row17503Orientation.signs 3 0x54a153a851a8))).map Grid.toRows)
private def box17503_14_gram449_run0 : Option (Grid 11) := box17503_14_gram449_run0Rows.map Grid.ofRows
private theorem box17503_14_gram449_run0_eq : (box17503_14_gram447_right.bind (run row17503Orientation.signs 3 0x54a153a851a8)) = box17503_14_gram449_run0 := by decide +kernel

private theorem box17503_14_gram449_run : box17503_14_gram447_right.bind (run row17503Orientation.signs 3 0x54a153a851a8) = box17503_14_gram449_run0 :=
  box17503_14_gram449_run0_eq

private def box17503_14_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram449_run0 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram449_left : Option (Grid 11) := box17503_14_gram449_leftRows.map Grid.ofRows
private theorem box17503_14_gram449_left_eq : splitChild? row17503Orientation.signs box17503_14_gram449_run0 0 0 1 8 (188687280159868) false = box17503_14_gram449_left := by decide +kernel

private def box17503_14_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram449_run0 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram449_right : Option (Grid 11) := box17503_14_gram449_rightRows.map Grid.ofRows
private theorem box17503_14_gram449_right_eq : splitChild? row17503Orientation.signs box17503_14_gram449_run0 0 0 1 8 (188687280159868) true = box17503_14_gram449_right := by decide +kernel

private def box17503_14_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram449_left.bind (run row17503Orientation.signs 8 0x4276a285824372a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a132107296a28592a1823121a03210a285823121a03210a285823142a021a03210a251a041403121a095a85198954397a174a154a14381a0414031421051987183954384a140a193814381a0818031))).map Grid.toRows)
private def box17503_14_gram450_run0 : Option (Grid 11) := box17503_14_gram450_run0Rows.map Grid.ofRows
private theorem box17503_14_gram450_run0_eq : (box17503_14_gram449_left.bind (run row17503Orientation.signs 8 0x4276a285824372a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a132107296a28592a1823121a03210a285823121a03210a285823142a021a03210a251a041403121a095a85198954397a174a154a14381a0414031421051987183954384a140a193814381a0818031)) = box17503_14_gram450_run0 := by decide +kernel

private def box17503_14_gram450_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram450_run0.bind (run row17503Orientation.signs 8 0x4276a285824372a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a132107296a28592a1823121a03210a285823121a03210a285823142a021a03210a251a041403121a095a85198954397a174a154a14381a041403142105198))).map Grid.toRows)
private def box17503_14_gram450_run8 : Option (Grid 11) := box17503_14_gram450_run8Rows.map Grid.ofRows
private theorem box17503_14_gram450_run8_eq : (box17503_14_gram450_run0.bind (run row17503Orientation.signs 8 0x4276a285824372a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a132107296a28592a1823121a03210a285823121a03210a285823142a021a03210a251a041403121a095a85198954397a174a154a14381a041403142105198)) = box17503_14_gram450_run8 := by decide +kernel

private def box17503_14_gram450_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram450_run8.bind (run row17503Orientation.signs 8 0x4276a285824372a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a132107296a28592a1823121a03210a285823121a03210a285823142a021a03210a251a041403121a095a851989543))).map Grid.toRows)
private def box17503_14_gram450_run16 : Option (Grid 11) := box17503_14_gram450_run16Rows.map Grid.ofRows
private theorem box17503_14_gram450_run16_eq : (box17503_14_gram450_run8.bind (run row17503Orientation.signs 8 0x4276a285824372a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a132107296a28592a1823121a03210a285823121a03210a285823142a021a03210a251a041403121a095a851989543)) = box17503_14_gram450_run16 := by decide +kernel

private def box17503_14_gram450_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram450_run16.bind (run row17503Orientation.signs 8 0x4276a285824372a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a132107296a28592a1823121a03210a285823121a03210a285823142a021a0))).map Grid.toRows)
private def box17503_14_gram450_run24 : Option (Grid 11) := box17503_14_gram450_run24Rows.map Grid.ofRows
private theorem box17503_14_gram450_run24_eq : (box17503_14_gram450_run16.bind (run row17503Orientation.signs 8 0x4276a285824372a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a132107296a28592a1823121a03210a285823121a03210a285823142a021a0)) = box17503_14_gram450_run24 := by decide +kernel

private def box17503_14_gram450_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram450_run24.bind (run row17503Orientation.signs 8 0x4276a285824372a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a132107296a28592a1823121a03210))).map Grid.toRows)
private def box17503_14_gram450_run32 : Option (Grid 11) := box17503_14_gram450_run32Rows.map Grid.ofRows
private theorem box17503_14_gram450_run32_eq : (box17503_14_gram450_run24.bind (run row17503Orientation.signs 8 0x4276a285824372a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a132107296a28592a1823121a03210)) = box17503_14_gram450_run32 := by decide +kernel

private def box17503_14_gram450_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram450_run32.bind (run row17503Orientation.signs 8 0x4276a285824372a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a1))).map Grid.toRows)
private def box17503_14_gram450_run40 : Option (Grid 11) := box17503_14_gram450_run40Rows.map Grid.ofRows
private theorem box17503_14_gram450_run40_eq : (box17503_14_gram450_run32.bind (run row17503Orientation.signs 8 0x4276a285824372a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a1)) = box17503_14_gram450_run40 := by decide +kernel

private def box17503_14_gram450_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram450_run40.bind (run row17503Orientation.signs 8 0x4276a285824372a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a1))).map Grid.toRows)
private def box17503_14_gram450_run48 : Option (Grid 11) := box17503_14_gram450_run48Rows.map Grid.ofRows
private theorem box17503_14_gram450_run48_eq : (box17503_14_gram450_run40.bind (run row17503Orientation.signs 8 0x4276a285824372a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a1)) = box17503_14_gram450_run48 := by decide +kernel

private def box17503_14_gram450_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram450_run48.bind (run row17503Orientation.signs 8 0x4276a285824372a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a2858243))).map Grid.toRows)
private def box17503_14_gram450_run56 : Option (Grid 11) := box17503_14_gram450_run56Rows.map Grid.ofRows
private theorem box17503_14_gram450_run56_eq : (box17503_14_gram450_run48.bind (run row17503Orientation.signs 8 0x4276a285824372a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a2858243)) = box17503_14_gram450_run56 := by decide +kernel

private def box17503_14_gram450_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram450_run56.bind (run row17503Orientation.signs 8 0x4276a285824372a142a172964276a285824392a172a142a172964276a285))).map Grid.toRows)
private def box17503_14_gram450_run64 : Option (Grid 11) := box17503_14_gram450_run64Rows.map Grid.ofRows
private theorem box17503_14_gram450_run64_eq : (box17503_14_gram450_run56.bind (run row17503Orientation.signs 8 0x4276a285824372a142a172964276a285824392a172a142a172964276a285)) = box17503_14_gram450_run64 := by decide +kernel

private def box17503_14_gram450_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram450_run64.bind (run row17503Orientation.signs 7 0x4276a285824372a142a172964276))).map Grid.toRows)
private def box17503_14_gram450_run72 : Option (Grid 11) := box17503_14_gram450_run72Rows.map Grid.ofRows
private theorem box17503_14_gram450_run72_eq : (box17503_14_gram450_run64.bind (run row17503Orientation.signs 7 0x4276a285824372a142a172964276)) = box17503_14_gram450_run72 := by decide +kernel

private theorem box17503_14_gram450_run : box17503_14_gram449_left.bind (run row17503Orientation.signs 79 0x4276a285824372a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a132107296a28592a1823121a03210a285823121a03210a285823142a021a03210a251a041403121a095a85198954397a174a154a14381a0414031421051987183954384a140a193814381a0818031) = box17503_14_gram450_run72 :=
  run_from_eq row17503Orientation.signs 8 71 0x4276a285824372a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a132107296a28592a1823121a03210a285823121a03210a285823142a021a03210a251a041403121a095a85198954397a174a154a14381a0414031421051987183954384a140a193814381a0818031 box17503_14_gram450_run0_eq (run_from_eq row17503Orientation.signs 8 63 0x4276a285824372a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a132107296a28592a1823121a03210a285823121a03210a285823142a021a03210a251a041403121a095a85198954397a174a154a14381a041403142105198 box17503_14_gram450_run8_eq (run_from_eq row17503Orientation.signs 8 55 0x4276a285824372a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a132107296a28592a1823121a03210a285823121a03210a285823142a021a03210a251a041403121a095a851989543 box17503_14_gram450_run16_eq (run_from_eq row17503Orientation.signs 8 47 0x4276a285824372a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a132107296a28592a1823121a03210a285823121a03210a285823142a021a0 box17503_14_gram450_run24_eq (run_from_eq row17503Orientation.signs 8 39 0x4276a285824372a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a132107296a28592a1823121a03210 box17503_14_gram450_run32_eq (run_from_eq row17503Orientation.signs 8 31 0x4276a285824372a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a1 box17503_14_gram450_run40_eq (run_from_eq row17503Orientation.signs 8 23 0x4276a285824372a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a1 box17503_14_gram450_run48_eq (run_from_eq row17503Orientation.signs 8 15 0x4276a285824372a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a2858243 box17503_14_gram450_run56_eq (run_from_eq row17503Orientation.signs 8 7 0x4276a285824372a142a172964276a285824392a172a142a172964276a285 box17503_14_gram450_run64_eq (box17503_14_gram450_run72_eq)))))))))

private def box17503_14_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram450_run72 0 0 1 10 (95875114386181) false).map Grid.toRows)
private def box17503_14_gram450_left : Option (Grid 11) := box17503_14_gram450_leftRows.map Grid.ofRows
private theorem box17503_14_gram450_left_eq : splitChild? row17503Orientation.signs box17503_14_gram450_run72 0 0 1 10 (95875114386181) false = box17503_14_gram450_left := by decide +kernel

private def box17503_14_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram450_run72 0 0 1 10 (95875114386181) true).map Grid.toRows)
private def box17503_14_gram450_right : Option (Grid 11) := box17503_14_gram450_rightRows.map Grid.ofRows
private theorem box17503_14_gram450_right_eq : splitChild? row17503Orientation.signs box17503_14_gram450_run72 0 0 1 10 (95875114386181) true = box17503_14_gram450_right := by decide +kernel

private def box17503_14_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram450_left.bind (run row17503Orientation.signs 7 0x321032a921a9927697a172a1a381))).map Grid.toRows)
private def box17503_14_gram451_run0 : Option (Grid 11) := box17503_14_gram451_run0Rows.map Grid.ofRows
private theorem box17503_14_gram451_run0_eq : (box17503_14_gram450_left.bind (run row17503Orientation.signs 7 0x321032a921a9927697a172a1a381)) = box17503_14_gram451_run0 := by decide +kernel

private theorem box17503_14_gram451_run : box17503_14_gram450_left.bind (run row17503Orientation.signs 7 0x321032a921a9927697a172a1a381) = box17503_14_gram451_run0 :=
  box17503_14_gram451_run0_eq

def box17503_14_gram451 : Tree 11 := .close 7 0x321032a921a9927697a172a1a381
private theorem box17503_14_gram451_checked : box17503_14_gram451.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram450_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram451_run (by decide +kernel)

private def box17503_14_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram450_right.bind (run row17503Orientation.signs 8 0x2176619464536592637254a192a172a143813251a9412130a210321032a953a891a851a8519872969276a28591a493847183824397a187a184a192a172a142a1a381a081a941a32121a0))).map Grid.toRows)
private def box17503_14_gram452_run0 : Option (Grid 11) := box17503_14_gram452_run0Rows.map Grid.ofRows
private theorem box17503_14_gram452_run0_eq : (box17503_14_gram450_right.bind (run row17503Orientation.signs 8 0x2176619464536592637254a192a172a143813251a9412130a210321032a953a891a851a8519872969276a28591a493847183824397a187a184a192a172a142a1a381a081a941a32121a0)) = box17503_14_gram452_run0 := by decide +kernel

private def box17503_14_gram452_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram452_run0.bind (run row17503Orientation.signs 8 0x2176619464536592637254a192a172a143813251a9412130a210321032a953a891a851a8519872969276a28591a493847183824397a187a184a1))).map Grid.toRows)
private def box17503_14_gram452_run8 : Option (Grid 11) := box17503_14_gram452_run8Rows.map Grid.ofRows
private theorem box17503_14_gram452_run8_eq : (box17503_14_gram452_run0.bind (run row17503Orientation.signs 8 0x2176619464536592637254a192a172a143813251a9412130a210321032a953a891a851a8519872969276a28591a493847183824397a187a184a1)) = box17503_14_gram452_run8 := by decide +kernel

private def box17503_14_gram452_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram452_run8.bind (run row17503Orientation.signs 8 0x2176619464536592637254a192a172a143813251a9412130a210321032a953a891a851a8519872969276))).map Grid.toRows)
private def box17503_14_gram452_run16 : Option (Grid 11) := box17503_14_gram452_run16Rows.map Grid.ofRows
private theorem box17503_14_gram452_run16_eq : (box17503_14_gram452_run8.bind (run row17503Orientation.signs 8 0x2176619464536592637254a192a172a143813251a9412130a210321032a953a891a851a8519872969276)) = box17503_14_gram452_run16 := by decide +kernel

private def box17503_14_gram452_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram452_run16.bind (run row17503Orientation.signs 8 0x2176619464536592637254a192a172a143813251a9412130a210))).map Grid.toRows)
private def box17503_14_gram452_run24 : Option (Grid 11) := box17503_14_gram452_run24Rows.map Grid.ofRows
private theorem box17503_14_gram452_run24_eq : (box17503_14_gram452_run16.bind (run row17503Orientation.signs 8 0x2176619464536592637254a192a172a143813251a9412130a210)) = box17503_14_gram452_run24 := by decide +kernel

private def box17503_14_gram452_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram452_run24.bind (run row17503Orientation.signs 5 0x21766194645365926372))).map Grid.toRows)
private def box17503_14_gram452_run32 : Option (Grid 11) := box17503_14_gram452_run32Rows.map Grid.ofRows
private theorem box17503_14_gram452_run32_eq : (box17503_14_gram452_run24.bind (run row17503Orientation.signs 5 0x21766194645365926372)) = box17503_14_gram452_run32 := by decide +kernel

private theorem box17503_14_gram452_run : box17503_14_gram450_right.bind (run row17503Orientation.signs 37 0x2176619464536592637254a192a172a143813251a9412130a210321032a953a891a851a8519872969276a28591a493847183824397a187a184a192a172a142a1a381a081a941a32121a0) = box17503_14_gram452_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x2176619464536592637254a192a172a143813251a9412130a210321032a953a891a851a8519872969276a28591a493847183824397a187a184a192a172a142a1a381a081a941a32121a0 box17503_14_gram452_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x2176619464536592637254a192a172a143813251a9412130a210321032a953a891a851a8519872969276a28591a493847183824397a187a184a1 box17503_14_gram452_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x2176619464536592637254a192a172a143813251a9412130a210321032a953a891a851a8519872969276 box17503_14_gram452_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x2176619464536592637254a192a172a143813251a9412130a210 box17503_14_gram452_run24_eq (box17503_14_gram452_run32_eq))))

def box17503_14_gram452 : Tree 11 := .close 37 0x2176619464536592637254a192a172a143813251a9412130a210321032a953a891a851a8519872969276a28591a493847183824397a187a184a192a172a142a1a381a081a941a32121a0
private theorem box17503_14_gram452_checked : box17503_14_gram452.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram450_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram452_run (by decide +kernel)

def box17503_14_gram450 : Tree 11 := .split 79 0x4276a285824372a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a172964276a285824392a172a142a132107296a28592a1823121a03210a285823121a03210a285823142a021a03210a251a041403121a095a85198954397a174a154a14381a0414031421051987183954384a140a193814381a0818031 1 10 (95875114386181) box17503_14_gram451 box17503_14_gram452
private theorem box17503_14_gram450_checked : box17503_14_gram450.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram449_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram450_run box17503_14_gram450_left_eq box17503_14_gram450_right_eq box17503_14_gram451_checked box17503_14_gram452_checked

private def box17503_14_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram449_right.bind (run row17503Orientation.signs 2 0x41a88431))).map Grid.toRows)
private def box17503_14_gram453_run0 : Option (Grid 11) := box17503_14_gram453_run0Rows.map Grid.ofRows
private theorem box17503_14_gram453_run0_eq : (box17503_14_gram449_right.bind (run row17503Orientation.signs 2 0x41a88431)) = box17503_14_gram453_run0 := by decide +kernel

private theorem box17503_14_gram453_run : box17503_14_gram449_right.bind (run row17503Orientation.signs 2 0x41a88431) = box17503_14_gram453_run0 :=
  box17503_14_gram453_run0_eq

def box17503_14_gram453 : Tree 11 := .close 2 0x41a88431
private theorem box17503_14_gram453_checked : box17503_14_gram453.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram449_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram453_run (by decide +kernel)

def box17503_14_gram449 : Tree 11 := .split 3 0x54a153a851a8 1 8 (188687280159868) box17503_14_gram450 box17503_14_gram453
private theorem box17503_14_gram449_checked : box17503_14_gram449.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram447_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram449_run box17503_14_gram449_left_eq box17503_14_gram449_right_eq box17503_14_gram450_checked box17503_14_gram453_checked

def box17503_14_gram447 : Tree 11 := .split 15 0x321021a0a310a041403164a94381a94191a891a451a4748387a184a1a081 8 10 (-139024183135517) box17503_14_gram448 box17503_14_gram449
private theorem box17503_14_gram447_checked : box17503_14_gram447.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram439_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram447_run box17503_14_gram447_left_eq box17503_14_gram447_right_eq box17503_14_gram448_checked box17503_14_gram449_checked

def box17503_14_gram439 : Tree 11 := .split 4 0x438184a1a0818431 1 10 (89710961707705) box17503_14_gram440 box17503_14_gram447
theorem box17503_14_gram439_checked : box17503_14_gram439.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram415_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram439_run box17503_14_gram439_left_eq box17503_14_gram439_right_eq box17503_14_gram440_checked box17503_14_gram447_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
