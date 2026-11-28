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
private def box17503_11_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram373_right.bind (run row17503Orientation.signs 6 0x904140314381a08184318031))).map Grid.toRows)
private def box17503_11_gram395_run0 : Option (Grid 11) := box17503_11_gram395_run0Rows.map Grid.ofRows
private theorem box17503_11_gram395_run0_eq : (box17503_11_gram373_right.bind (run row17503Orientation.signs 6 0x904140314381a08184318031)) = box17503_11_gram395_run0 := by decide +kernel

private theorem box17503_11_gram395_run : box17503_11_gram373_right.bind (run row17503Orientation.signs 6 0x904140314381a08184318031) = box17503_11_gram395_run0 :=
  box17503_11_gram395_run0_eq

private def box17503_11_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram395_run0 0 0 1 10 (87089276379343) false).map Grid.toRows)
private def box17503_11_gram395_left : Option (Grid 11) := box17503_11_gram395_leftRows.map Grid.ofRows
private theorem box17503_11_gram395_left_eq : splitChild? row17503Orientation.signs box17503_11_gram395_run0 0 0 1 10 (87089276379343) false = box17503_11_gram395_left := by decide +kernel

private def box17503_11_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram395_run0 0 0 1 10 (87089276379343) true).map Grid.toRows)
private def box17503_11_gram395_right : Option (Grid 11) := box17503_11_gram395_rightRows.map Grid.ofRows
private theorem box17503_11_gram395_right_eq : splitChild? row17503Orientation.signs box17503_11_gram395_run0 0 0 1 10 (87089276379343) true = box17503_11_gram395_right := by decide +kernel

private def box17503_11_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram395_left.bind (run row17503Orientation.signs 5 0xa341a0414031438184a1))).map Grid.toRows)
private def box17503_11_gram396_run0 : Option (Grid 11) := box17503_11_gram396_run0Rows.map Grid.ofRows
private theorem box17503_11_gram396_run0_eq : (box17503_11_gram395_left.bind (run row17503Orientation.signs 5 0xa341a0414031438184a1)) = box17503_11_gram396_run0 := by decide +kernel

private theorem box17503_11_gram396_run : box17503_11_gram395_left.bind (run row17503Orientation.signs 5 0xa341a0414031438184a1) = box17503_11_gram396_run0 :=
  box17503_11_gram396_run0_eq

private def box17503_11_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram396_run0 0 0 8 10 (-136994537865101) false).map Grid.toRows)
private def box17503_11_gram396_left : Option (Grid 11) := box17503_11_gram396_leftRows.map Grid.ofRows
private theorem box17503_11_gram396_left_eq : splitChild? row17503Orientation.signs box17503_11_gram396_run0 0 0 8 10 (-136994537865101) false = box17503_11_gram396_left := by decide +kernel

private def box17503_11_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram396_run0 0 0 8 10 (-136994537865101) true).map Grid.toRows)
private def box17503_11_gram396_right : Option (Grid 11) := box17503_11_gram396_rightRows.map Grid.ofRows
private theorem box17503_11_gram396_right_eq : splitChild? row17503Orientation.signs box17503_11_gram396_run0 0 0 8 10 (-136994537865101) true = box17503_11_gram396_right := by decide +kernel

private def box17503_11_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram396_left.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a285824372a142a1a27172964276a28592a1823142a021a032107296a28592a172a1823121a0a2858231321021a0a310a041403164a997a174a14381a94191a8a285748387a184a1a081))).map Grid.toRows)
private def box17503_11_gram397_run0 : Option (Grid 11) := box17503_11_gram397_run0Rows.map Grid.ofRows
private theorem box17503_11_gram397_run0_eq : (box17503_11_gram396_left.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a285824372a142a1a27172964276a28592a1823142a021a032107296a28592a172a1823121a0a2858231321021a0a310a041403164a997a174a14381a94191a8a285748387a184a1a081)) = box17503_11_gram397_run0 := by decide +kernel

private def box17503_11_gram397_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram397_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a285824372a142a1a27172964276a28592a1823142a021a032107296a28592a172a1823121a0a2858231321021a0a310a041403164a997a174a1))).map Grid.toRows)
private def box17503_11_gram397_run8 : Option (Grid 11) := box17503_11_gram397_run8Rows.map Grid.ofRows
private theorem box17503_11_gram397_run8_eq : (box17503_11_gram397_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a285824372a142a1a27172964276a28592a1823142a021a032107296a28592a172a1823121a0a2858231321021a0a310a041403164a997a174a1)) = box17503_11_gram397_run8 := by decide +kernel

private def box17503_11_gram397_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram397_run8.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a285824372a142a1a27172964276a28592a1823142a021a032107296a28592a172a1823121a0a2858231))).map Grid.toRows)
private def box17503_11_gram397_run16 : Option (Grid 11) := box17503_11_gram397_run16Rows.map Grid.ofRows
private theorem box17503_11_gram397_run16_eq : (box17503_11_gram397_run8.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a285824372a142a1a27172964276a28592a1823142a021a032107296a28592a172a1823121a0a2858231)) = box17503_11_gram397_run16 := by decide +kernel

private def box17503_11_gram397_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram397_run16.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a285824372a142a1a27172964276a28592a1823142a021a03210))).map Grid.toRows)
private def box17503_11_gram397_run24 : Option (Grid 11) := box17503_11_gram397_run24Rows.map Grid.ofRows
private theorem box17503_11_gram397_run24_eq : (box17503_11_gram397_run16.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a285824372a142a1a27172964276a28592a1823142a021a03210)) = box17503_11_gram397_run24 := by decide +kernel

private def box17503_11_gram397_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram397_run24.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a285824372a142a1a271))).map Grid.toRows)
private def box17503_11_gram397_run32 : Option (Grid 11) := box17503_11_gram397_run32Rows.map Grid.ofRows
private theorem box17503_11_gram397_run32_eq : (box17503_11_gram397_run24.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a285824372a142a1a271)) = box17503_11_gram397_run32 := by decide +kernel

private def box17503_11_gram397_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram397_run32.bind (run row17503Orientation.signs 2 0x321021a9))).map Grid.toRows)
private def box17503_11_gram397_run40 : Option (Grid 11) := box17503_11_gram397_run40Rows.map Grid.ofRows
private theorem box17503_11_gram397_run40_eq : (box17503_11_gram397_run32.bind (run row17503Orientation.signs 2 0x321021a9)) = box17503_11_gram397_run40 := by decide +kernel

private theorem box17503_11_gram397_run : box17503_11_gram396_left.bind (run row17503Orientation.signs 42 0x321021a932a8927682a5a285824372a142a1a27172964276a28592a1823142a021a032107296a28592a172a1823121a0a2858231321021a0a310a041403164a997a174a14381a94191a8a285748387a184a1a081) = box17503_11_gram397_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x321021a932a8927682a5a285824372a142a1a27172964276a28592a1823142a021a032107296a28592a172a1823121a0a2858231321021a0a310a041403164a997a174a14381a94191a8a285748387a184a1a081 box17503_11_gram397_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x321021a932a8927682a5a285824372a142a1a27172964276a28592a1823142a021a032107296a28592a172a1823121a0a2858231321021a0a310a041403164a997a174a1 box17503_11_gram397_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x321021a932a8927682a5a285824372a142a1a27172964276a28592a1823142a021a032107296a28592a172a1823121a0a2858231 box17503_11_gram397_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x321021a932a8927682a5a285824372a142a1a27172964276a28592a1823142a021a03210 box17503_11_gram397_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x321021a932a8927682a5a285824372a142a1a271 box17503_11_gram397_run32_eq (box17503_11_gram397_run40_eq)))))

def box17503_11_gram397 : Tree 11 := .close 42 0x321021a932a8927682a5a285824372a142a1a27172964276a28592a1823142a021a032107296a28592a172a1823121a0a2858231321021a0a310a041403164a997a174a14381a94191a8a285748387a184a1a081
private theorem box17503_11_gram397_checked : box17503_11_gram397.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram396_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram397_run (by decide +kernel)

private def box17503_11_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram396_right.bind (run row17503Orientation.signs 4 0x97a190a1a94191a8))).map Grid.toRows)
private def box17503_11_gram398_run0 : Option (Grid 11) := box17503_11_gram398_run0Rows.map Grid.ofRows
private theorem box17503_11_gram398_run0_eq : (box17503_11_gram396_right.bind (run row17503Orientation.signs 4 0x97a190a1a94191a8)) = box17503_11_gram398_run0 := by decide +kernel

private theorem box17503_11_gram398_run : box17503_11_gram396_right.bind (run row17503Orientation.signs 4 0x97a190a1a94191a8) = box17503_11_gram398_run0 :=
  box17503_11_gram398_run0_eq

private def box17503_11_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram398_run0 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram398_left : Option (Grid 11) := box17503_11_gram398_leftRows.map Grid.ofRows
private theorem box17503_11_gram398_left_eq : splitChild? row17503Orientation.signs box17503_11_gram398_run0 0 0 1 8 (187267179800668) false = box17503_11_gram398_left := by decide +kernel

private def box17503_11_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram398_run0 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram398_right : Option (Grid 11) := box17503_11_gram398_rightRows.map Grid.ofRows
private theorem box17503_11_gram398_right_eq : splitChild? row17503Orientation.signs box17503_11_gram398_run0 0 0 1 8 (187267179800668) true = box17503_11_gram398_right := by decide +kernel

private def box17503_11_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram398_left.bind (run row17503Orientation.signs 8 0x50929582508292a1823150212130321021a932a8927682a5a285a2717251823121a03210729692a1a25121a075a1a25151a85198954354a15198954354a121a051989084954354a1a04140315198954354a14381512053a851a850a884a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_11_gram399_run0 : Option (Grid 11) := box17503_11_gram399_run0Rows.map Grid.ofRows
private theorem box17503_11_gram399_run0_eq : (box17503_11_gram398_left.bind (run row17503Orientation.signs 8 0x50929582508292a1823150212130321021a932a8927682a5a285a2717251823121a03210729692a1a25121a075a1a25151a85198954354a15198954354a121a051989084954354a1a04140315198954354a14381512053a851a850a884a140a1a3819381a0818031)) = box17503_11_gram399_run0 := by decide +kernel

private def box17503_11_gram399_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram399_run0.bind (run row17503Orientation.signs 8 0x50929582508292a1823150212130321021a932a8927682a5a285a2717251823121a03210729692a1a25121a075a1a25151a85198954354a15198954354a121a051989084954354a1a04140315198954354a14381512053a8))).map Grid.toRows)
private def box17503_11_gram399_run8 : Option (Grid 11) := box17503_11_gram399_run8Rows.map Grid.ofRows
private theorem box17503_11_gram399_run8_eq : (box17503_11_gram399_run0.bind (run row17503Orientation.signs 8 0x50929582508292a1823150212130321021a932a8927682a5a285a2717251823121a03210729692a1a25121a075a1a25151a85198954354a15198954354a121a051989084954354a1a04140315198954354a14381512053a8)) = box17503_11_gram399_run8 := by decide +kernel

private def box17503_11_gram399_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram399_run8.bind (run row17503Orientation.signs 8 0x50929582508292a1823150212130321021a932a8927682a5a285a2717251823121a03210729692a1a25121a075a1a25151a85198954354a15198954354a121a051989084954354a1))).map Grid.toRows)
private def box17503_11_gram399_run16 : Option (Grid 11) := box17503_11_gram399_run16Rows.map Grid.ofRows
private theorem box17503_11_gram399_run16_eq : (box17503_11_gram399_run8.bind (run row17503Orientation.signs 8 0x50929582508292a1823150212130321021a932a8927682a5a285a2717251823121a03210729692a1a25121a075a1a25151a85198954354a15198954354a121a051989084954354a1)) = box17503_11_gram399_run16 := by decide +kernel

private def box17503_11_gram399_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram399_run16.bind (run row17503Orientation.signs 8 0x50929582508292a1823150212130321021a932a8927682a5a285a2717251823121a03210729692a1a25121a075a1a25151a85198954354a1))).map Grid.toRows)
private def box17503_11_gram399_run24 : Option (Grid 11) := box17503_11_gram399_run24Rows.map Grid.ofRows
private theorem box17503_11_gram399_run24_eq : (box17503_11_gram399_run16.bind (run row17503Orientation.signs 8 0x50929582508292a1823150212130321021a932a8927682a5a285a2717251823121a03210729692a1a25121a075a1a25151a85198954354a1)) = box17503_11_gram399_run24 := by decide +kernel

private def box17503_11_gram399_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram399_run24.bind (run row17503Orientation.signs 8 0x50929582508292a1823150212130321021a932a8927682a5a285a2717251823121a03210729692a1))).map Grid.toRows)
private def box17503_11_gram399_run32 : Option (Grid 11) := box17503_11_gram399_run32Rows.map Grid.ofRows
private theorem box17503_11_gram399_run32_eq : (box17503_11_gram399_run24.bind (run row17503Orientation.signs 8 0x50929582508292a1823150212130321021a932a8927682a5a285a2717251823121a03210729692a1)) = box17503_11_gram399_run32 := by decide +kernel

private def box17503_11_gram399_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram399_run32.bind (run row17503Orientation.signs 8 0x50929582508292a1823150212130321021a932a8927682a5))).map Grid.toRows)
private def box17503_11_gram399_run40 : Option (Grid 11) := box17503_11_gram399_run40Rows.map Grid.ofRows
private theorem box17503_11_gram399_run40_eq : (box17503_11_gram399_run32.bind (run row17503Orientation.signs 8 0x50929582508292a1823150212130321021a932a8927682a5)) = box17503_11_gram399_run40 := by decide +kernel

private def box17503_11_gram399_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram399_run40.bind (run row17503Orientation.signs 4 0x50929582508292a1))).map Grid.toRows)
private def box17503_11_gram399_run48 : Option (Grid 11) := box17503_11_gram399_run48Rows.map Grid.ofRows
private theorem box17503_11_gram399_run48_eq : (box17503_11_gram399_run40.bind (run row17503Orientation.signs 4 0x50929582508292a1)) = box17503_11_gram399_run48 := by decide +kernel

private theorem box17503_11_gram399_run : box17503_11_gram398_left.bind (run row17503Orientation.signs 52 0x50929582508292a1823150212130321021a932a8927682a5a285a2717251823121a03210729692a1a25121a075a1a25151a85198954354a15198954354a121a051989084954354a1a04140315198954354a14381512053a851a850a884a140a1a3819381a0818031) = box17503_11_gram399_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x50929582508292a1823150212130321021a932a8927682a5a285a2717251823121a03210729692a1a25121a075a1a25151a85198954354a15198954354a121a051989084954354a1a04140315198954354a14381512053a851a850a884a140a1a3819381a0818031 box17503_11_gram399_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x50929582508292a1823150212130321021a932a8927682a5a285a2717251823121a03210729692a1a25121a075a1a25151a85198954354a15198954354a121a051989084954354a1a04140315198954354a14381512053a8 box17503_11_gram399_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x50929582508292a1823150212130321021a932a8927682a5a285a2717251823121a03210729692a1a25121a075a1a25151a85198954354a15198954354a121a051989084954354a1 box17503_11_gram399_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x50929582508292a1823150212130321021a932a8927682a5a285a2717251823121a03210729692a1a25121a075a1a25151a85198954354a1 box17503_11_gram399_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x50929582508292a1823150212130321021a932a8927682a5a285a2717251823121a03210729692a1 box17503_11_gram399_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x50929582508292a1823150212130321021a932a8927682a5 box17503_11_gram399_run40_eq (box17503_11_gram399_run48_eq))))))

def box17503_11_gram399 : Tree 11 := .close 52 0x50929582508292a1823150212130321021a932a8927682a5a285a2717251823121a03210729692a1a25121a075a1a25151a85198954354a15198954354a121a051989084954354a1a04140315198954354a14381512053a851a850a884a140a1a3819381a0818031
private theorem box17503_11_gram399_checked : box17503_11_gram399.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram398_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram399_run (by decide +kernel)

private def box17503_11_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram398_right.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a28592a172a1a271a251823121a0321051987296954397a154a192a1a251a941a041403121a05120a21053a891a851a850a89384918484a1a3814381a08184318031))).map Grid.toRows)
private def box17503_11_gram400_run0 : Option (Grid 11) := box17503_11_gram400_run0Rows.map Grid.ofRows
private theorem box17503_11_gram400_run0_eq : (box17503_11_gram398_right.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a28592a172a1a271a251823121a0321051987296954397a154a192a1a251a941a041403121a05120a21053a891a851a850a89384918484a1a3814381a08184318031)) = box17503_11_gram400_run0 := by decide +kernel

private def box17503_11_gram400_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram400_run0.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a28592a172a1a271a251823121a0321051987296954397a154a192a1a251a941a041403121a05120a21053a891a851a850a8))).map Grid.toRows)
private def box17503_11_gram400_run8 : Option (Grid 11) := box17503_11_gram400_run8Rows.map Grid.ofRows
private theorem box17503_11_gram400_run8_eq : (box17503_11_gram400_run0.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a28592a172a1a271a251823121a0321051987296954397a154a192a1a251a941a041403121a05120a21053a891a851a850a8)) = box17503_11_gram400_run8 := by decide +kernel

private def box17503_11_gram400_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram400_run8.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a28592a172a1a271a251823121a0321051987296954397a154a192a1a251a941a041))).map Grid.toRows)
private def box17503_11_gram400_run16 : Option (Grid 11) := box17503_11_gram400_run16Rows.map Grid.ofRows
private theorem box17503_11_gram400_run16_eq : (box17503_11_gram400_run8.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a28592a172a1a271a251823121a0321051987296954397a154a192a1a251a941a041)) = box17503_11_gram400_run16 := by decide +kernel

private def box17503_11_gram400_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram400_run16.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a28592a172a1a271a251823121a032105198))).map Grid.toRows)
private def box17503_11_gram400_run24 : Option (Grid 11) := box17503_11_gram400_run24Rows.map Grid.ofRows
private theorem box17503_11_gram400_run24_eq : (box17503_11_gram400_run16.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a28592a172a1a271a251823121a032105198)) = box17503_11_gram400_run24 := by decide +kernel

private def box17503_11_gram400_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram400_run24.bind (run row17503Orientation.signs 6 0x219821a77296927682a5a285))).map Grid.toRows)
private def box17503_11_gram400_run32 : Option (Grid 11) := box17503_11_gram400_run32Rows.map Grid.ofRows
private theorem box17503_11_gram400_run32_eq : (box17503_11_gram400_run24.bind (run row17503Orientation.signs 6 0x219821a77296927682a5a285)) = box17503_11_gram400_run32 := by decide +kernel

private theorem box17503_11_gram400_run : box17503_11_gram398_right.bind (run row17503Orientation.signs 38 0x219821a77296927682a5a28592a172a1a271a251823121a0321051987296954397a154a192a1a251a941a041403121a05120a21053a891a851a850a89384918484a1a3814381a08184318031) = box17503_11_gram400_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x219821a77296927682a5a28592a172a1a271a251823121a0321051987296954397a154a192a1a251a941a041403121a05120a21053a891a851a850a89384918484a1a3814381a08184318031 box17503_11_gram400_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x219821a77296927682a5a28592a172a1a271a251823121a0321051987296954397a154a192a1a251a941a041403121a05120a21053a891a851a850a8 box17503_11_gram400_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x219821a77296927682a5a28592a172a1a271a251823121a0321051987296954397a154a192a1a251a941a041 box17503_11_gram400_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x219821a77296927682a5a28592a172a1a271a251823121a032105198 box17503_11_gram400_run24_eq (box17503_11_gram400_run32_eq))))

def box17503_11_gram400 : Tree 11 := .close 38 0x219821a77296927682a5a28592a172a1a271a251823121a0321051987296954397a154a192a1a251a941a041403121a05120a21053a891a851a850a89384918484a1a3814381a08184318031
private theorem box17503_11_gram400_checked : box17503_11_gram400.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram398_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram400_run (by decide +kernel)

def box17503_11_gram398 : Tree 11 := .split 4 0x97a190a1a94191a8 1 8 (187267179800668) box17503_11_gram399 box17503_11_gram400
private theorem box17503_11_gram398_checked : box17503_11_gram398.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram396_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram398_run box17503_11_gram398_left_eq box17503_11_gram398_right_eq box17503_11_gram399_checked box17503_11_gram400_checked

def box17503_11_gram396 : Tree 11 := .split 5 0xa341a0414031438184a1 8 10 (-136994537865101) box17503_11_gram397 box17503_11_gram398
private theorem box17503_11_gram396_checked : box17503_11_gram396.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram395_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram396_run box17503_11_gram396_left_eq box17503_11_gram396_right_eq box17503_11_gram397_checked box17503_11_gram398_checked

private def box17503_11_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram395_right.bind (run row17503Orientation.signs 8 0xa310a041403197a14381a94191a891a451a484a1a081))).map Grid.toRows)
private def box17503_11_gram401_run0 : Option (Grid 11) := box17503_11_gram401_run0Rows.map Grid.ofRows
private theorem box17503_11_gram401_run0_eq : (box17503_11_gram395_right.bind (run row17503Orientation.signs 8 0xa310a041403197a14381a94191a891a451a484a1a081)) = box17503_11_gram401_run0 := by decide +kernel

private def box17503_11_gram401_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram401_run0.bind (run row17503Orientation.signs 3 0xa310a0414031))).map Grid.toRows)
private def box17503_11_gram401_run8 : Option (Grid 11) := box17503_11_gram401_run8Rows.map Grid.ofRows
private theorem box17503_11_gram401_run8_eq : (box17503_11_gram401_run0.bind (run row17503Orientation.signs 3 0xa310a0414031)) = box17503_11_gram401_run8 := by decide +kernel

private theorem box17503_11_gram401_run : box17503_11_gram395_right.bind (run row17503Orientation.signs 11 0xa310a041403197a14381a94191a891a451a484a1a081) = box17503_11_gram401_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa310a041403197a14381a94191a891a451a484a1a081 box17503_11_gram401_run0_eq (box17503_11_gram401_run8_eq)

private def box17503_11_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram401_run8 0 0 8 10 (-136994537865101) false).map Grid.toRows)
private def box17503_11_gram401_left : Option (Grid 11) := box17503_11_gram401_leftRows.map Grid.ofRows
private theorem box17503_11_gram401_left_eq : splitChild? row17503Orientation.signs box17503_11_gram401_run8 0 0 8 10 (-136994537865101) false = box17503_11_gram401_left := by decide +kernel

private def box17503_11_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram401_run8 0 0 8 10 (-136994537865101) true).map Grid.toRows)
private def box17503_11_gram401_right : Option (Grid 11) := box17503_11_gram401_rightRows.map Grid.ofRows
private theorem box17503_11_gram401_right_eq : splitChild? row17503Orientation.signs box17503_11_gram401_run8 0 0 8 10 (-136994537865101) true = box17503_11_gram401_right := by decide +kernel

private def box17503_11_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram401_left.bind (run row17503Orientation.signs 8 0x21a921a772969276a285976292a172a182312130321032a8a2858243a34142802130321032a882a5a3844381a94142a021a0a310a210421091a8a28584a140a1a081))).map Grid.toRows)
private def box17503_11_gram402_run0 : Option (Grid 11) := box17503_11_gram402_run0Rows.map Grid.ofRows
private theorem box17503_11_gram402_run0_eq : (box17503_11_gram401_left.bind (run row17503Orientation.signs 8 0x21a921a772969276a285976292a172a182312130321032a8a2858243a34142802130321032a882a5a3844381a94142a021a0a310a210421091a8a28584a140a1a081)) = box17503_11_gram402_run0 := by decide +kernel

private def box17503_11_gram402_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram402_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a285976292a172a182312130321032a8a2858243a34142802130321032a882a5a3844381a94142a021a0))).map Grid.toRows)
private def box17503_11_gram402_run8 : Option (Grid 11) := box17503_11_gram402_run8Rows.map Grid.ofRows
private theorem box17503_11_gram402_run8_eq : (box17503_11_gram402_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a285976292a172a182312130321032a8a2858243a34142802130321032a882a5a3844381a94142a021a0)) = box17503_11_gram402_run8 := by decide +kernel

private def box17503_11_gram402_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram402_run8.bind (run row17503Orientation.signs 8 0x21a921a772969276a285976292a172a182312130321032a8a2858243a34142802130))).map Grid.toRows)
private def box17503_11_gram402_run16 : Option (Grid 11) := box17503_11_gram402_run16Rows.map Grid.ofRows
private theorem box17503_11_gram402_run16_eq : (box17503_11_gram402_run8.bind (run row17503Orientation.signs 8 0x21a921a772969276a285976292a172a182312130321032a8a2858243a34142802130)) = box17503_11_gram402_run16 := by decide +kernel

private def box17503_11_gram402_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram402_run16.bind (run row17503Orientation.signs 8 0x21a921a772969276a285976292a172a18231))).map Grid.toRows)
private def box17503_11_gram402_run24 : Option (Grid 11) := box17503_11_gram402_run24Rows.map Grid.ofRows
private theorem box17503_11_gram402_run24_eq : (box17503_11_gram402_run16.bind (run row17503Orientation.signs 8 0x21a921a772969276a285976292a172a18231)) = box17503_11_gram402_run24 := by decide +kernel

private def box17503_11_gram402_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram402_run24.bind (run row17503Orientation.signs 1 0x21a9))).map Grid.toRows)
private def box17503_11_gram402_run32 : Option (Grid 11) := box17503_11_gram402_run32Rows.map Grid.ofRows
private theorem box17503_11_gram402_run32_eq : (box17503_11_gram402_run24.bind (run row17503Orientation.signs 1 0x21a9)) = box17503_11_gram402_run32 := by decide +kernel

private theorem box17503_11_gram402_run : box17503_11_gram401_left.bind (run row17503Orientation.signs 33 0x21a921a772969276a285976292a172a182312130321032a8a2858243a34142802130321032a882a5a3844381a94142a021a0a310a210421091a8a28584a140a1a081) = box17503_11_gram402_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x21a921a772969276a285976292a172a182312130321032a8a2858243a34142802130321032a882a5a3844381a94142a021a0a310a210421091a8a28584a140a1a081 box17503_11_gram402_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x21a921a772969276a285976292a172a182312130321032a8a2858243a34142802130321032a882a5a3844381a94142a021a0 box17503_11_gram402_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x21a921a772969276a285976292a172a182312130321032a8a2858243a34142802130 box17503_11_gram402_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x21a921a772969276a285976292a172a18231 box17503_11_gram402_run24_eq (box17503_11_gram402_run32_eq))))

def box17503_11_gram402 : Tree 11 := .close 33 0x21a921a772969276a285976292a172a182312130321032a8a2858243a34142802130321032a882a5a3844381a94142a021a0a310a210421091a8a28584a140a1a081
private theorem box17503_11_gram402_checked : box17503_11_gram402.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram401_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram402_run (by decide +kernel)

private def box17503_11_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram401_right.bind (run row17503Orientation.signs 6 0x64a954a1a94153a891a851a8))).map Grid.toRows)
private def box17503_11_gram403_run0 : Option (Grid 11) := box17503_11_gram403_run0Rows.map Grid.ofRows
private theorem box17503_11_gram403_run0_eq : (box17503_11_gram401_right.bind (run row17503Orientation.signs 6 0x64a954a1a94153a891a851a8)) = box17503_11_gram403_run0 := by decide +kernel

private theorem box17503_11_gram403_run : box17503_11_gram401_right.bind (run row17503Orientation.signs 6 0x64a954a1a94153a891a851a8) = box17503_11_gram403_run0 :=
  box17503_11_gram403_run0_eq

private def box17503_11_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram403_run0 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram403_left : Option (Grid 11) := box17503_11_gram403_leftRows.map Grid.ofRows
private theorem box17503_11_gram403_left_eq : splitChild? row17503Orientation.signs box17503_11_gram403_run0 0 0 1 8 (187267179800668) false = box17503_11_gram403_left := by decide +kernel

private def box17503_11_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram403_run0 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram403_right : Option (Grid 11) := box17503_11_gram403_rightRows.map Grid.ofRows
private theorem box17503_11_gram403_right_eq : splitChild? row17503Orientation.signs box17503_11_gram403_run0 0 0 1 8 (187267179800668) true = box17503_11_gram403_right := by decide +kernel

private def box17503_11_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram403_left.bind (run row17503Orientation.signs 8 0x4276a285824372a142a1729692764276a285824392a172a172964276a285824392a142a172964276a28592a172a1823132107296a28592a1823121a03210a285823121a03210a285823121a03210a285823121a03210a251425121a05198a251a041403121a095a85198954374a154a14381a041403153a851a851987483954387a184a1a38193814381a0818031))).map Grid.toRows)
private def box17503_11_gram404_run0 : Option (Grid 11) := box17503_11_gram404_run0Rows.map Grid.ofRows
private theorem box17503_11_gram404_run0_eq : (box17503_11_gram403_left.bind (run row17503Orientation.signs 8 0x4276a285824372a142a1729692764276a285824392a172a172964276a285824392a142a172964276a28592a172a1823132107296a28592a1823121a03210a285823121a03210a285823121a03210a285823121a03210a251425121a05198a251a041403121a095a85198954374a154a14381a041403153a851a851987483954387a184a1a38193814381a0818031)) = box17503_11_gram404_run0 := by decide +kernel

private def box17503_11_gram404_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram404_run0.bind (run row17503Orientation.signs 8 0x4276a285824372a142a1729692764276a285824392a172a172964276a285824392a142a172964276a28592a172a1823132107296a28592a1823121a03210a285823121a03210a285823121a03210a285823121a03210a251425121a05198a251a041403121a095a85198954374a154a14381a041403153a851a851987483))).map Grid.toRows)
private def box17503_11_gram404_run8 : Option (Grid 11) := box17503_11_gram404_run8Rows.map Grid.ofRows
private theorem box17503_11_gram404_run8_eq : (box17503_11_gram404_run0.bind (run row17503Orientation.signs 8 0x4276a285824372a142a1729692764276a285824392a172a172964276a285824392a142a172964276a28592a172a1823132107296a28592a1823121a03210a285823121a03210a285823121a03210a285823121a03210a251425121a05198a251a041403121a095a85198954374a154a14381a041403153a851a851987483)) = box17503_11_gram404_run8 := by decide +kernel

private def box17503_11_gram404_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram404_run8.bind (run row17503Orientation.signs 8 0x4276a285824372a142a1729692764276a285824392a172a172964276a285824392a142a172964276a28592a172a1823132107296a28592a1823121a03210a285823121a03210a285823121a03210a285823121a03210a251425121a05198a251a041403121a095a85198954374a1))).map Grid.toRows)
private def box17503_11_gram404_run16 : Option (Grid 11) := box17503_11_gram404_run16Rows.map Grid.ofRows
private theorem box17503_11_gram404_run16_eq : (box17503_11_gram404_run8.bind (run row17503Orientation.signs 8 0x4276a285824372a142a1729692764276a285824392a172a172964276a285824392a142a172964276a28592a172a1823132107296a28592a1823121a03210a285823121a03210a285823121a03210a285823121a03210a251425121a05198a251a041403121a095a85198954374a1)) = box17503_11_gram404_run16 := by decide +kernel

private def box17503_11_gram404_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram404_run16.bind (run row17503Orientation.signs 8 0x4276a285824372a142a1729692764276a285824392a172a172964276a285824392a142a172964276a28592a172a1823132107296a28592a1823121a03210a285823121a03210a285823121a03210a285823121a03210a251425121a05198))).map Grid.toRows)
private def box17503_11_gram404_run24 : Option (Grid 11) := box17503_11_gram404_run24Rows.map Grid.ofRows
private theorem box17503_11_gram404_run24_eq : (box17503_11_gram404_run16.bind (run row17503Orientation.signs 8 0x4276a285824372a142a1729692764276a285824392a172a172964276a285824392a142a172964276a28592a172a1823132107296a28592a1823121a03210a285823121a03210a285823121a03210a285823121a03210a251425121a05198)) = box17503_11_gram404_run24 := by decide +kernel

private def box17503_11_gram404_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram404_run24.bind (run row17503Orientation.signs 8 0x4276a285824372a142a1729692764276a285824392a172a172964276a285824392a142a172964276a28592a172a1823132107296a28592a1823121a03210a285823121a03210a285823121a03210))).map Grid.toRows)
private def box17503_11_gram404_run32 : Option (Grid 11) := box17503_11_gram404_run32Rows.map Grid.ofRows
private theorem box17503_11_gram404_run32_eq : (box17503_11_gram404_run24.bind (run row17503Orientation.signs 8 0x4276a285824372a142a1729692764276a285824392a172a172964276a285824392a142a172964276a28592a172a1823132107296a28592a1823121a03210a285823121a03210a285823121a03210)) = box17503_11_gram404_run32 := by decide +kernel

private def box17503_11_gram404_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram404_run32.bind (run row17503Orientation.signs 8 0x4276a285824372a142a1729692764276a285824392a172a172964276a285824392a142a172964276a28592a172a1823132107296a28592a1823121a03210))).map Grid.toRows)
private def box17503_11_gram404_run40 : Option (Grid 11) := box17503_11_gram404_run40Rows.map Grid.ofRows
private theorem box17503_11_gram404_run40_eq : (box17503_11_gram404_run32.bind (run row17503Orientation.signs 8 0x4276a285824372a142a1729692764276a285824392a172a172964276a285824392a142a172964276a28592a172a1823132107296a28592a1823121a03210)) = box17503_11_gram404_run40 := by decide +kernel

private def box17503_11_gram404_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram404_run40.bind (run row17503Orientation.signs 8 0x4276a285824372a142a1729692764276a285824392a172a172964276a285824392a142a172964276a28592a172a1))).map Grid.toRows)
private def box17503_11_gram404_run48 : Option (Grid 11) := box17503_11_gram404_run48Rows.map Grid.ofRows
private theorem box17503_11_gram404_run48_eq : (box17503_11_gram404_run40.bind (run row17503Orientation.signs 8 0x4276a285824372a142a1729692764276a285824392a172a172964276a285824392a142a172964276a28592a172a1)) = box17503_11_gram404_run48 := by decide +kernel

private def box17503_11_gram404_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram404_run48.bind (run row17503Orientation.signs 8 0x4276a285824372a142a1729692764276a285824392a172a172964276a285))).map Grid.toRows)
private def box17503_11_gram404_run56 : Option (Grid 11) := box17503_11_gram404_run56Rows.map Grid.ofRows
private theorem box17503_11_gram404_run56_eq : (box17503_11_gram404_run48.bind (run row17503Orientation.signs 8 0x4276a285824372a142a1729692764276a285824392a172a172964276a285)) = box17503_11_gram404_run56 := by decide +kernel

private def box17503_11_gram404_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram404_run56.bind (run row17503Orientation.signs 7 0x4276a285824372a142a172969276))).map Grid.toRows)
private def box17503_11_gram404_run64 : Option (Grid 11) := box17503_11_gram404_run64Rows.map Grid.ofRows
private theorem box17503_11_gram404_run64_eq : (box17503_11_gram404_run56.bind (run row17503Orientation.signs 7 0x4276a285824372a142a172969276)) = box17503_11_gram404_run64 := by decide +kernel

private theorem box17503_11_gram404_run : box17503_11_gram403_left.bind (run row17503Orientation.signs 71 0x4276a285824372a142a1729692764276a285824392a172a172964276a285824392a142a172964276a28592a172a1823132107296a28592a1823121a03210a285823121a03210a285823121a03210a285823121a03210a251425121a05198a251a041403121a095a85198954374a154a14381a041403153a851a851987483954387a184a1a38193814381a0818031) = box17503_11_gram404_run64 :=
  run_from_eq row17503Orientation.signs 8 63 0x4276a285824372a142a1729692764276a285824392a172a172964276a285824392a142a172964276a28592a172a1823132107296a28592a1823121a03210a285823121a03210a285823121a03210a285823121a03210a251425121a05198a251a041403121a095a85198954374a154a14381a041403153a851a851987483954387a184a1a38193814381a0818031 box17503_11_gram404_run0_eq (run_from_eq row17503Orientation.signs 8 55 0x4276a285824372a142a1729692764276a285824392a172a172964276a285824392a142a172964276a28592a172a1823132107296a28592a1823121a03210a285823121a03210a285823121a03210a285823121a03210a251425121a05198a251a041403121a095a85198954374a154a14381a041403153a851a851987483 box17503_11_gram404_run8_eq (run_from_eq row17503Orientation.signs 8 47 0x4276a285824372a142a1729692764276a285824392a172a172964276a285824392a142a172964276a28592a172a1823132107296a28592a1823121a03210a285823121a03210a285823121a03210a285823121a03210a251425121a05198a251a041403121a095a85198954374a1 box17503_11_gram404_run16_eq (run_from_eq row17503Orientation.signs 8 39 0x4276a285824372a142a1729692764276a285824392a172a172964276a285824392a142a172964276a28592a172a1823132107296a28592a1823121a03210a285823121a03210a285823121a03210a285823121a03210a251425121a05198 box17503_11_gram404_run24_eq (run_from_eq row17503Orientation.signs 8 31 0x4276a285824372a142a1729692764276a285824392a172a172964276a285824392a142a172964276a28592a172a1823132107296a28592a1823121a03210a285823121a03210a285823121a03210 box17503_11_gram404_run32_eq (run_from_eq row17503Orientation.signs 8 23 0x4276a285824372a142a1729692764276a285824392a172a172964276a285824392a142a172964276a28592a172a1823132107296a28592a1823121a03210 box17503_11_gram404_run40_eq (run_from_eq row17503Orientation.signs 8 15 0x4276a285824372a142a1729692764276a285824392a172a172964276a285824392a142a172964276a28592a172a1 box17503_11_gram404_run48_eq (run_from_eq row17503Orientation.signs 8 7 0x4276a285824372a142a1729692764276a285824392a172a172964276a285 box17503_11_gram404_run56_eq (box17503_11_gram404_run64_eq))))))))

private def box17503_11_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram404_run64 0 0 1 10 (93327434065063) false).map Grid.toRows)
private def box17503_11_gram404_left : Option (Grid 11) := box17503_11_gram404_leftRows.map Grid.ofRows
private theorem box17503_11_gram404_left_eq : splitChild? row17503Orientation.signs box17503_11_gram404_run64 0 0 1 10 (93327434065063) false = box17503_11_gram404_left := by decide +kernel

private def box17503_11_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram404_run64 0 0 1 10 (93327434065063) true).map Grid.toRows)
private def box17503_11_gram404_right : Option (Grid 11) := box17503_11_gram404_rightRows.map Grid.ofRows
private theorem box17503_11_gram404_right_eq : splitChild? row17503Orientation.signs box17503_11_gram404_run64 0 0 1 10 (93327434065063) true = box17503_11_gram404_right := by decide +kernel

private def box17503_11_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram404_left.bind (run row17503Orientation.signs 8 0x321032a921a921a772969276a285824397a184a192a172a1a941))).map Grid.toRows)
private def box17503_11_gram405_run0 : Option (Grid 11) := box17503_11_gram405_run0Rows.map Grid.ofRows
private theorem box17503_11_gram405_run0_eq : (box17503_11_gram404_left.bind (run row17503Orientation.signs 8 0x321032a921a921a772969276a285824397a184a192a172a1a941)) = box17503_11_gram405_run0 := by decide +kernel

private def box17503_11_gram405_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram405_run0.bind (run row17503Orientation.signs 5 0x321032a921a921a77296))).map Grid.toRows)
private def box17503_11_gram405_run8 : Option (Grid 11) := box17503_11_gram405_run8Rows.map Grid.ofRows
private theorem box17503_11_gram405_run8_eq : (box17503_11_gram405_run0.bind (run row17503Orientation.signs 5 0x321032a921a921a77296)) = box17503_11_gram405_run8 := by decide +kernel

private theorem box17503_11_gram405_run : box17503_11_gram404_left.bind (run row17503Orientation.signs 13 0x321032a921a921a772969276a285824397a184a192a172a1a941) = box17503_11_gram405_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x321032a921a921a772969276a285824397a184a192a172a1a941 box17503_11_gram405_run0_eq (box17503_11_gram405_run8_eq)

def box17503_11_gram405 : Tree 11 := .close 13 0x321032a921a921a772969276a285824397a184a192a172a1a941
private theorem box17503_11_gram405_checked : box17503_11_gram405.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram404_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram405_run (by decide +kernel)

private def box17503_11_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram404_right.bind (run row17503Orientation.signs 8 0x21766194645391a26592637254a192a172a143813251a9412130a210321032a953a851a8519872969276a28591a47183824397a187a184a192a172a142a1a381a081a941a32121a0))).map Grid.toRows)
private def box17503_11_gram406_run0 : Option (Grid 11) := box17503_11_gram406_run0Rows.map Grid.ofRows
private theorem box17503_11_gram406_run0_eq : (box17503_11_gram404_right.bind (run row17503Orientation.signs 8 0x21766194645391a26592637254a192a172a143813251a9412130a210321032a953a851a8519872969276a28591a47183824397a187a184a192a172a142a1a381a081a941a32121a0)) = box17503_11_gram406_run0 := by decide +kernel

private def box17503_11_gram406_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram406_run0.bind (run row17503Orientation.signs 8 0x21766194645391a26592637254a192a172a143813251a9412130a210321032a953a851a8519872969276a28591a47183824397a187a184a1))).map Grid.toRows)
private def box17503_11_gram406_run8 : Option (Grid 11) := box17503_11_gram406_run8Rows.map Grid.ofRows
private theorem box17503_11_gram406_run8_eq : (box17503_11_gram406_run0.bind (run row17503Orientation.signs 8 0x21766194645391a26592637254a192a172a143813251a9412130a210321032a953a851a8519872969276a28591a47183824397a187a184a1)) = box17503_11_gram406_run8 := by decide +kernel

private def box17503_11_gram406_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram406_run8.bind (run row17503Orientation.signs 8 0x21766194645391a26592637254a192a172a143813251a9412130a210321032a953a851a851987296))).map Grid.toRows)
private def box17503_11_gram406_run16 : Option (Grid 11) := box17503_11_gram406_run16Rows.map Grid.ofRows
private theorem box17503_11_gram406_run16_eq : (box17503_11_gram406_run8.bind (run row17503Orientation.signs 8 0x21766194645391a26592637254a192a172a143813251a9412130a210321032a953a851a851987296)) = box17503_11_gram406_run16 := by decide +kernel

private def box17503_11_gram406_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram406_run16.bind (run row17503Orientation.signs 8 0x21766194645391a26592637254a192a172a143813251a941))).map Grid.toRows)
private def box17503_11_gram406_run24 : Option (Grid 11) := box17503_11_gram406_run24Rows.map Grid.ofRows
private theorem box17503_11_gram406_run24_eq : (box17503_11_gram406_run16.bind (run row17503Orientation.signs 8 0x21766194645391a26592637254a192a172a143813251a941)) = box17503_11_gram406_run24 := by decide +kernel

private def box17503_11_gram406_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram406_run24.bind (run row17503Orientation.signs 4 0x21766194645391a2))).map Grid.toRows)
private def box17503_11_gram406_run32 : Option (Grid 11) := box17503_11_gram406_run32Rows.map Grid.ofRows
private theorem box17503_11_gram406_run32_eq : (box17503_11_gram406_run24.bind (run row17503Orientation.signs 4 0x21766194645391a2)) = box17503_11_gram406_run32 := by decide +kernel

private theorem box17503_11_gram406_run : box17503_11_gram404_right.bind (run row17503Orientation.signs 36 0x21766194645391a26592637254a192a172a143813251a9412130a210321032a953a851a8519872969276a28591a47183824397a187a184a192a172a142a1a381a081a941a32121a0) = box17503_11_gram406_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x21766194645391a26592637254a192a172a143813251a9412130a210321032a953a851a8519872969276a28591a47183824397a187a184a192a172a142a1a381a081a941a32121a0 box17503_11_gram406_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x21766194645391a26592637254a192a172a143813251a9412130a210321032a953a851a8519872969276a28591a47183824397a187a184a1 box17503_11_gram406_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x21766194645391a26592637254a192a172a143813251a9412130a210321032a953a851a851987296 box17503_11_gram406_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x21766194645391a26592637254a192a172a143813251a941 box17503_11_gram406_run24_eq (box17503_11_gram406_run32_eq))))

def box17503_11_gram406 : Tree 11 := .close 36 0x21766194645391a26592637254a192a172a143813251a9412130a210321032a953a851a8519872969276a28591a47183824397a187a184a192a172a142a1a381a081a941a32121a0
private theorem box17503_11_gram406_checked : box17503_11_gram406.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram404_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram406_run (by decide +kernel)

def box17503_11_gram404 : Tree 11 := .split 71 0x4276a285824372a142a1729692764276a285824392a172a172964276a285824392a142a172964276a28592a172a1823132107296a28592a1823121a03210a285823121a03210a285823121a03210a285823121a03210a251425121a05198a251a041403121a095a85198954374a154a14381a041403153a851a851987483954387a184a1a38193814381a0818031 1 10 (93327434065063) box17503_11_gram405 box17503_11_gram406
private theorem box17503_11_gram404_checked : box17503_11_gram404.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram403_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram404_run box17503_11_gram404_left_eq box17503_11_gram404_right_eq box17503_11_gram405_checked box17503_11_gram406_checked

private def box17503_11_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram403_right.bind (run row17503Orientation.signs 8 0x312032a882a5a285a384824342a14381a25142a021a0a21042105198954384a140a1a38193814381a0818431))).map Grid.toRows)
private def box17503_11_gram407_run0 : Option (Grid 11) := box17503_11_gram407_run0Rows.map Grid.ofRows
private theorem box17503_11_gram407_run0_eq : (box17503_11_gram403_right.bind (run row17503Orientation.signs 8 0x312032a882a5a285a384824342a14381a25142a021a0a21042105198954384a140a1a38193814381a0818431)) = box17503_11_gram407_run0 := by decide +kernel

private def box17503_11_gram407_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram407_run0.bind (run row17503Orientation.signs 8 0x312032a882a5a285a384824342a14381a25142a021a0a21042105198))).map Grid.toRows)
private def box17503_11_gram407_run8 : Option (Grid 11) := box17503_11_gram407_run8Rows.map Grid.ofRows
private theorem box17503_11_gram407_run8_eq : (box17503_11_gram407_run0.bind (run row17503Orientation.signs 8 0x312032a882a5a285a384824342a14381a25142a021a0a21042105198)) = box17503_11_gram407_run8 := by decide +kernel

private def box17503_11_gram407_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram407_run8.bind (run row17503Orientation.signs 6 0x312032a882a5a285a3848243))).map Grid.toRows)
private def box17503_11_gram407_run16 : Option (Grid 11) := box17503_11_gram407_run16Rows.map Grid.ofRows
private theorem box17503_11_gram407_run16_eq : (box17503_11_gram407_run8.bind (run row17503Orientation.signs 6 0x312032a882a5a285a3848243)) = box17503_11_gram407_run16 := by decide +kernel

private theorem box17503_11_gram407_run : box17503_11_gram403_right.bind (run row17503Orientation.signs 22 0x312032a882a5a285a384824342a14381a25142a021a0a21042105198954384a140a1a38193814381a0818431) = box17503_11_gram407_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x312032a882a5a285a384824342a14381a25142a021a0a21042105198954384a140a1a38193814381a0818431 box17503_11_gram407_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x312032a882a5a285a384824342a14381a25142a021a0a21042105198 box17503_11_gram407_run8_eq (box17503_11_gram407_run16_eq))

def box17503_11_gram407 : Tree 11 := .close 22 0x312032a882a5a285a384824342a14381a25142a021a0a21042105198954384a140a1a38193814381a0818431
private theorem box17503_11_gram407_checked : box17503_11_gram407.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram403_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram407_run (by decide +kernel)

def box17503_11_gram403 : Tree 11 := .split 6 0x64a954a1a94153a891a851a8 1 8 (187267179800668) box17503_11_gram404 box17503_11_gram407
private theorem box17503_11_gram403_checked : box17503_11_gram403.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram401_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram403_run box17503_11_gram403_left_eq box17503_11_gram403_right_eq box17503_11_gram404_checked box17503_11_gram407_checked

def box17503_11_gram401 : Tree 11 := .split 11 0xa310a041403197a14381a94191a891a451a484a1a081 8 10 (-136994537865101) box17503_11_gram402 box17503_11_gram403
private theorem box17503_11_gram401_checked : box17503_11_gram401.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram395_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram401_run box17503_11_gram401_left_eq box17503_11_gram401_right_eq box17503_11_gram402_checked box17503_11_gram403_checked

def box17503_11_gram395 : Tree 11 := .split 6 0x904140314381a08184318031 1 10 (87089276379343) box17503_11_gram396 box17503_11_gram401
theorem box17503_11_gram395_checked : box17503_11_gram395.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram373_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram395_run box17503_11_gram395_left_eq box17503_11_gram395_right_eq box17503_11_gram396_checked box17503_11_gram401_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
