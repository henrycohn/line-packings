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
private def box17503_10_gram936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram935_left.bind (run row17503Orientation.signs 4 0x75a891a8a285a381))).map Grid.toRows)
private def box17503_10_gram936_run0 : Option (Grid 11) := box17503_10_gram936_run0Rows.map Grid.ofRows
private theorem box17503_10_gram936_run0_eq : (box17503_10_gram935_left.bind (run row17503Orientation.signs 4 0x75a891a8a285a381)) = box17503_10_gram936_run0 := by decide +kernel

private theorem box17503_10_gram936_run : box17503_10_gram935_left.bind (run row17503Orientation.signs 4 0x75a891a8a285a381) = box17503_10_gram936_run0 :=
  box17503_10_gram936_run0_eq

private def box17503_10_gram936_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram936_run0 0 0 1 10 (111268983051703) false).map Grid.toRows)
private def box17503_10_gram936_left : Option (Grid 11) := box17503_10_gram936_leftRows.map Grid.ofRows
private theorem box17503_10_gram936_left_eq : splitChild? row17503Orientation.signs box17503_10_gram936_run0 0 0 1 10 (111268983051703) false = box17503_10_gram936_left := by decide +kernel

private def box17503_10_gram936_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram936_run0 0 0 1 10 (111268983051703) true).map Grid.toRows)
private def box17503_10_gram936_right : Option (Grid 11) := box17503_10_gram936_rightRows.map Grid.ofRows
private theorem box17503_10_gram936_right_eq : splitChild? row17503Orientation.signs box17503_10_gram936_run0 0 0 1 10 (111268983051703) true = box17503_10_gram936_right := by decide +kernel

private def box17503_10_gram937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram936_left.bind (run row17503Orientation.signs 7 0x53a8745175a154a151a884a1a941))).map Grid.toRows)
private def box17503_10_gram937_run0 : Option (Grid 11) := box17503_10_gram937_run0Rows.map Grid.ofRows
private theorem box17503_10_gram937_run0_eq : (box17503_10_gram936_left.bind (run row17503Orientation.signs 7 0x53a8745175a154a151a884a1a941)) = box17503_10_gram937_run0 := by decide +kernel

private theorem box17503_10_gram937_run : box17503_10_gram936_left.bind (run row17503Orientation.signs 7 0x53a8745175a154a151a884a1a941) = box17503_10_gram937_run0 :=
  box17503_10_gram937_run0_eq

private def box17503_10_gram937_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram937_run0 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram937_left : Option (Grid 11) := box17503_10_gram937_leftRows.map Grid.ofRows
private theorem box17503_10_gram937_left_eq : splitChild? row17503Orientation.signs box17503_10_gram937_run0 0 0 1 8 (186794272551659) false = box17503_10_gram937_left := by decide +kernel

private def box17503_10_gram937_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram937_run0 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram937_right : Option (Grid 11) := box17503_10_gram937_rightRows.map Grid.ofRows
private theorem box17503_10_gram937_right_eq : splitChild? row17503Orientation.signs box17503_10_gram937_run0 0 0 1 8 (186794272551659) true = box17503_10_gram937_right := by decide +kernel

private def box17503_10_gram938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram937_left.bind (run row17503Orientation.signs 8 0xa25121a0a04140315198438195a8954384a193814381a0818031))).map Grid.toRows)
private def box17503_10_gram938_run0 : Option (Grid 11) := box17503_10_gram938_run0Rows.map Grid.ofRows
private theorem box17503_10_gram938_run0_eq : (box17503_10_gram937_left.bind (run row17503Orientation.signs 8 0xa25121a0a04140315198438195a8954384a193814381a0818031)) = box17503_10_gram938_run0 := by decide +kernel

private def box17503_10_gram938_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram938_run0.bind (run row17503Orientation.signs 5 0xa25121a0a04140315198))).map Grid.toRows)
private def box17503_10_gram938_run8 : Option (Grid 11) := box17503_10_gram938_run8Rows.map Grid.ofRows
private theorem box17503_10_gram938_run8_eq : (box17503_10_gram938_run0.bind (run row17503Orientation.signs 5 0xa25121a0a04140315198)) = box17503_10_gram938_run8 := by decide +kernel

private theorem box17503_10_gram938_run : box17503_10_gram937_left.bind (run row17503Orientation.signs 13 0xa25121a0a04140315198438195a8954384a193814381a0818031) = box17503_10_gram938_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa25121a0a04140315198438195a8954384a193814381a0818031 box17503_10_gram938_run0_eq (box17503_10_gram938_run8_eq)

private def box17503_10_gram938_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram938_run8 0 0 8 10 (-117531644952033) false).map Grid.toRows)
private def box17503_10_gram938_left : Option (Grid 11) := box17503_10_gram938_leftRows.map Grid.ofRows
private theorem box17503_10_gram938_left_eq : splitChild? row17503Orientation.signs box17503_10_gram938_run8 0 0 8 10 (-117531644952033) false = box17503_10_gram938_left := by decide +kernel

private def box17503_10_gram938_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram938_run8 0 0 8 10 (-117531644952033) true).map Grid.toRows)
private def box17503_10_gram938_right : Option (Grid 11) := box17503_10_gram938_rightRows.map Grid.ofRows
private theorem box17503_10_gram938_right_eq : splitChild? row17503Orientation.signs box17503_10_gram938_run8 0 0 8 10 (-117531644952033) true = box17503_10_gram938_right := by decide +kernel

private def box17503_10_gram939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram938_left.bind (run row17503Orientation.signs 8 0x72964276a2854253824392a1725121a0321072964276a2854253824392a1725121a0321072964296a2854253824392a121a032104296a2854253824392a121a032104296a28542539243824321a032104296a28542539243824321a032104296a28542539243824321a03210429642539243a25121a032104296425392a1a25121a0321053a842a1a2514251a341a041403121a064a997a175a174a154a193814381a251a94121a091a851a8718387a184a1a381a081a25121a0))).map Grid.toRows)
private def box17503_10_gram939_run0 : Option (Grid 11) := box17503_10_gram939_run0Rows.map Grid.ofRows
private theorem box17503_10_gram939_run0_eq : (box17503_10_gram938_left.bind (run row17503Orientation.signs 8 0x72964276a2854253824392a1725121a0321072964276a2854253824392a1725121a0321072964296a2854253824392a121a032104296a2854253824392a121a032104296a28542539243824321a032104296a28542539243824321a032104296a28542539243824321a03210429642539243a25121a032104296425392a1a25121a0321053a842a1a2514251a341a041403121a064a997a175a174a154a193814381a251a94121a091a851a8718387a184a1a381a081a25121a0)) = box17503_10_gram939_run0 := by decide +kernel

private def box17503_10_gram939_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram939_run0.bind (run row17503Orientation.signs 8 0x72964276a2854253824392a1725121a0321072964276a2854253824392a1725121a0321072964296a2854253824392a121a032104296a2854253824392a121a032104296a28542539243824321a032104296a28542539243824321a032104296a28542539243824321a03210429642539243a25121a032104296425392a1a25121a0321053a842a1a2514251a341a041403121a064a997a175a174a154a193814381a251a94121a091a8))).map Grid.toRows)
private def box17503_10_gram939_run8 : Option (Grid 11) := box17503_10_gram939_run8Rows.map Grid.ofRows
private theorem box17503_10_gram939_run8_eq : (box17503_10_gram939_run0.bind (run row17503Orientation.signs 8 0x72964276a2854253824392a1725121a0321072964276a2854253824392a1725121a0321072964296a2854253824392a121a032104296a2854253824392a121a032104296a28542539243824321a032104296a28542539243824321a032104296a28542539243824321a03210429642539243a25121a032104296425392a1a25121a0321053a842a1a2514251a341a041403121a064a997a175a174a154a193814381a251a94121a091a8)) = box17503_10_gram939_run8 := by decide +kernel

private def box17503_10_gram939_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram939_run8.bind (run row17503Orientation.signs 8 0x72964276a2854253824392a1725121a0321072964276a2854253824392a1725121a0321072964296a2854253824392a121a032104296a2854253824392a121a032104296a28542539243824321a032104296a28542539243824321a032104296a28542539243824321a03210429642539243a25121a032104296425392a1a25121a0321053a842a1a2514251a341a041403121a064a997a175a1))).map Grid.toRows)
private def box17503_10_gram939_run16 : Option (Grid 11) := box17503_10_gram939_run16Rows.map Grid.ofRows
private theorem box17503_10_gram939_run16_eq : (box17503_10_gram939_run8.bind (run row17503Orientation.signs 8 0x72964276a2854253824392a1725121a0321072964276a2854253824392a1725121a0321072964296a2854253824392a121a032104296a2854253824392a121a032104296a28542539243824321a032104296a28542539243824321a032104296a28542539243824321a03210429642539243a25121a032104296425392a1a25121a0321053a842a1a2514251a341a041403121a064a997a175a1)) = box17503_10_gram939_run16 := by decide +kernel

private def box17503_10_gram939_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram939_run16.bind (run row17503Orientation.signs 8 0x72964276a2854253824392a1725121a0321072964276a2854253824392a1725121a0321072964296a2854253824392a121a032104296a2854253824392a121a032104296a28542539243824321a032104296a28542539243824321a032104296a28542539243824321a03210429642539243a25121a032104296425392a1a25121a0321053a842a1a251))).map Grid.toRows)
private def box17503_10_gram939_run24 : Option (Grid 11) := box17503_10_gram939_run24Rows.map Grid.ofRows
private theorem box17503_10_gram939_run24_eq : (box17503_10_gram939_run16.bind (run row17503Orientation.signs 8 0x72964276a2854253824392a1725121a0321072964276a2854253824392a1725121a0321072964296a2854253824392a121a032104296a2854253824392a121a032104296a28542539243824321a032104296a28542539243824321a032104296a28542539243824321a03210429642539243a25121a032104296425392a1a25121a0321053a842a1a251)) = box17503_10_gram939_run24 := by decide +kernel

private def box17503_10_gram939_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram939_run24.bind (run row17503Orientation.signs 8 0x72964276a2854253824392a1725121a0321072964276a2854253824392a1725121a0321072964296a2854253824392a121a032104296a2854253824392a121a032104296a28542539243824321a032104296a28542539243824321a032104296a28542539243824321a03210429642539243a25121a032104296))).map Grid.toRows)
private def box17503_10_gram939_run32 : Option (Grid 11) := box17503_10_gram939_run32Rows.map Grid.ofRows
private theorem box17503_10_gram939_run32_eq : (box17503_10_gram939_run24.bind (run row17503Orientation.signs 8 0x72964276a2854253824392a1725121a0321072964276a2854253824392a1725121a0321072964296a2854253824392a121a032104296a2854253824392a121a032104296a28542539243824321a032104296a28542539243824321a032104296a28542539243824321a03210429642539243a25121a032104296)) = box17503_10_gram939_run32 := by decide +kernel

private def box17503_10_gram939_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram939_run32.bind (run row17503Orientation.signs 8 0x72964276a2854253824392a1725121a0321072964276a2854253824392a1725121a0321072964296a2854253824392a121a032104296a2854253824392a121a032104296a28542539243824321a032104296a28542539243824321a032104296a28542539243824321a0))).map Grid.toRows)
private def box17503_10_gram939_run40 : Option (Grid 11) := box17503_10_gram939_run40Rows.map Grid.ofRows
private theorem box17503_10_gram939_run40_eq : (box17503_10_gram939_run32.bind (run row17503Orientation.signs 8 0x72964276a2854253824392a1725121a0321072964276a2854253824392a1725121a0321072964296a2854253824392a121a032104296a2854253824392a121a032104296a28542539243824321a032104296a28542539243824321a032104296a28542539243824321a0)) = box17503_10_gram939_run40 := by decide +kernel

private def box17503_10_gram939_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram939_run40.bind (run row17503Orientation.signs 8 0x72964276a2854253824392a1725121a0321072964276a2854253824392a1725121a0321072964296a2854253824392a121a032104296a2854253824392a121a032104296a28542539243824321a032104296a285425392438243))).map Grid.toRows)
private def box17503_10_gram939_run48 : Option (Grid 11) := box17503_10_gram939_run48Rows.map Grid.ofRows
private theorem box17503_10_gram939_run48_eq : (box17503_10_gram939_run40.bind (run row17503Orientation.signs 8 0x72964276a2854253824392a1725121a0321072964276a2854253824392a1725121a0321072964296a2854253824392a121a032104296a2854253824392a121a032104296a28542539243824321a032104296a285425392438243)) = box17503_10_gram939_run48 := by decide +kernel

private def box17503_10_gram939_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram939_run48.bind (run row17503Orientation.signs 8 0x72964276a2854253824392a1725121a0321072964276a2854253824392a1725121a0321072964296a2854253824392a121a032104296a2854253824392a121a032104296a28542539243))).map Grid.toRows)
private def box17503_10_gram939_run56 : Option (Grid 11) := box17503_10_gram939_run56Rows.map Grid.ofRows
private theorem box17503_10_gram939_run56_eq : (box17503_10_gram939_run48.bind (run row17503Orientation.signs 8 0x72964276a2854253824392a1725121a0321072964276a2854253824392a1725121a0321072964296a2854253824392a121a032104296a2854253824392a121a032104296a28542539243)) = box17503_10_gram939_run56 := by decide +kernel

private def box17503_10_gram939_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram939_run56.bind (run row17503Orientation.signs 8 0x72964276a2854253824392a1725121a0321072964276a2854253824392a1725121a0321072964296a2854253824392a121a032104296a2854253))).map Grid.toRows)
private def box17503_10_gram939_run64 : Option (Grid 11) := box17503_10_gram939_run64Rows.map Grid.ofRows
private theorem box17503_10_gram939_run64_eq : (box17503_10_gram939_run56.bind (run row17503Orientation.signs 8 0x72964276a2854253824392a1725121a0321072964276a2854253824392a1725121a0321072964296a2854253824392a121a032104296a2854253)) = box17503_10_gram939_run64 := by decide +kernel

private def box17503_10_gram939_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram939_run64.bind (run row17503Orientation.signs 8 0x72964276a2854253824392a1725121a0321072964276a2854253824392a1725121a0321072964296a285))).map Grid.toRows)
private def box17503_10_gram939_run72 : Option (Grid 11) := box17503_10_gram939_run72Rows.map Grid.ofRows
private theorem box17503_10_gram939_run72_eq : (box17503_10_gram939_run64.bind (run row17503Orientation.signs 8 0x72964276a2854253824392a1725121a0321072964276a2854253824392a1725121a0321072964296a285)) = box17503_10_gram939_run72 := by decide +kernel

private def box17503_10_gram939_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram939_run72.bind (run row17503Orientation.signs 8 0x72964276a2854253824392a1725121a0321072964276a2854253))).map Grid.toRows)
private def box17503_10_gram939_run80 : Option (Grid 11) := box17503_10_gram939_run80Rows.map Grid.ofRows
private theorem box17503_10_gram939_run80_eq : (box17503_10_gram939_run72.bind (run row17503Orientation.signs 8 0x72964276a2854253824392a1725121a0321072964276a2854253)) = box17503_10_gram939_run80 := by decide +kernel

private def box17503_10_gram939_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram939_run80.bind (run row17503Orientation.signs 5 0x72964276a28542538243))).map Grid.toRows)
private def box17503_10_gram939_run88 : Option (Grid 11) := box17503_10_gram939_run88Rows.map Grid.ofRows
private theorem box17503_10_gram939_run88_eq : (box17503_10_gram939_run80.bind (run row17503Orientation.signs 5 0x72964276a28542538243)) = box17503_10_gram939_run88 := by decide +kernel

private theorem box17503_10_gram939_run : box17503_10_gram938_left.bind (run row17503Orientation.signs 93 0x72964276a2854253824392a1725121a0321072964276a2854253824392a1725121a0321072964296a2854253824392a121a032104296a2854253824392a121a032104296a28542539243824321a032104296a28542539243824321a032104296a28542539243824321a03210429642539243a25121a032104296425392a1a25121a0321053a842a1a2514251a341a041403121a064a997a175a174a154a193814381a251a94121a091a851a8718387a184a1a381a081a25121a0) = box17503_10_gram939_run88 :=
  run_from_eq row17503Orientation.signs 8 85 0x72964276a2854253824392a1725121a0321072964276a2854253824392a1725121a0321072964296a2854253824392a121a032104296a2854253824392a121a032104296a28542539243824321a032104296a28542539243824321a032104296a28542539243824321a03210429642539243a25121a032104296425392a1a25121a0321053a842a1a2514251a341a041403121a064a997a175a174a154a193814381a251a94121a091a851a8718387a184a1a381a081a25121a0 box17503_10_gram939_run0_eq (run_from_eq row17503Orientation.signs 8 77 0x72964276a2854253824392a1725121a0321072964276a2854253824392a1725121a0321072964296a2854253824392a121a032104296a2854253824392a121a032104296a28542539243824321a032104296a28542539243824321a032104296a28542539243824321a03210429642539243a25121a032104296425392a1a25121a0321053a842a1a2514251a341a041403121a064a997a175a174a154a193814381a251a94121a091a8 box17503_10_gram939_run8_eq (run_from_eq row17503Orientation.signs 8 69 0x72964276a2854253824392a1725121a0321072964276a2854253824392a1725121a0321072964296a2854253824392a121a032104296a2854253824392a121a032104296a28542539243824321a032104296a28542539243824321a032104296a28542539243824321a03210429642539243a25121a032104296425392a1a25121a0321053a842a1a2514251a341a041403121a064a997a175a1 box17503_10_gram939_run16_eq (run_from_eq row17503Orientation.signs 8 61 0x72964276a2854253824392a1725121a0321072964276a2854253824392a1725121a0321072964296a2854253824392a121a032104296a2854253824392a121a032104296a28542539243824321a032104296a28542539243824321a032104296a28542539243824321a03210429642539243a25121a032104296425392a1a25121a0321053a842a1a251 box17503_10_gram939_run24_eq (run_from_eq row17503Orientation.signs 8 53 0x72964276a2854253824392a1725121a0321072964276a2854253824392a1725121a0321072964296a2854253824392a121a032104296a2854253824392a121a032104296a28542539243824321a032104296a28542539243824321a032104296a28542539243824321a03210429642539243a25121a032104296 box17503_10_gram939_run32_eq (run_from_eq row17503Orientation.signs 8 45 0x72964276a2854253824392a1725121a0321072964276a2854253824392a1725121a0321072964296a2854253824392a121a032104296a2854253824392a121a032104296a28542539243824321a032104296a28542539243824321a032104296a28542539243824321a0 box17503_10_gram939_run40_eq (run_from_eq row17503Orientation.signs 8 37 0x72964276a2854253824392a1725121a0321072964276a2854253824392a1725121a0321072964296a2854253824392a121a032104296a2854253824392a121a032104296a28542539243824321a032104296a285425392438243 box17503_10_gram939_run48_eq (run_from_eq row17503Orientation.signs 8 29 0x72964276a2854253824392a1725121a0321072964276a2854253824392a1725121a0321072964296a2854253824392a121a032104296a2854253824392a121a032104296a28542539243 box17503_10_gram939_run56_eq (run_from_eq row17503Orientation.signs 8 21 0x72964276a2854253824392a1725121a0321072964276a2854253824392a1725121a0321072964296a2854253824392a121a032104296a2854253 box17503_10_gram939_run64_eq (run_from_eq row17503Orientation.signs 8 13 0x72964276a2854253824392a1725121a0321072964276a2854253824392a1725121a0321072964296a285 box17503_10_gram939_run72_eq (run_from_eq row17503Orientation.signs 8 5 0x72964276a2854253824392a1725121a0321072964276a2854253 box17503_10_gram939_run80_eq (box17503_10_gram939_run88_eq)))))))))))

private def box17503_10_gram939_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram939_run88 0 0 1 10 (105006321151375) false).map Grid.toRows)
private def box17503_10_gram939_left : Option (Grid 11) := box17503_10_gram939_leftRows.map Grid.ofRows
private theorem box17503_10_gram939_left_eq : splitChild? row17503Orientation.signs box17503_10_gram939_run88 0 0 1 10 (105006321151375) false = box17503_10_gram939_left := by decide +kernel

private def box17503_10_gram939_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram939_run88 0 0 1 10 (105006321151375) true).map Grid.toRows)
private def box17503_10_gram939_right : Option (Grid 11) := box17503_10_gram939_rightRows.map Grid.ofRows
private theorem box17503_10_gram939_right_eq : splitChild? row17503Orientation.signs box17503_10_gram939_run88 0 0 1 10 (105006321151375) true = box17503_10_gram939_right := by decide +kernel

private def box17503_10_gram940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram939_left.bind (run row17503Orientation.signs 8 0x312032a921a99276a285824397a142a14351725121a0321075a184a154a1a381a941a04121a0))).map Grid.toRows)
private def box17503_10_gram940_run0 : Option (Grid 11) := box17503_10_gram940_run0Rows.map Grid.ofRows
private theorem box17503_10_gram940_run0_eq : (box17503_10_gram939_left.bind (run row17503Orientation.signs 8 0x312032a921a99276a285824397a142a14351725121a0321075a184a154a1a381a941a04121a0)) = box17503_10_gram940_run0 := by decide +kernel

private def box17503_10_gram940_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram940_run0.bind (run row17503Orientation.signs 8 0x312032a921a99276a285824397a142a14351725121a0))).map Grid.toRows)
private def box17503_10_gram940_run8 : Option (Grid 11) := box17503_10_gram940_run8Rows.map Grid.ofRows
private theorem box17503_10_gram940_run8_eq : (box17503_10_gram940_run0.bind (run row17503Orientation.signs 8 0x312032a921a99276a285824397a142a14351725121a0)) = box17503_10_gram940_run8 := by decide +kernel

private def box17503_10_gram940_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram940_run8.bind (run row17503Orientation.signs 3 0x312032a921a9))).map Grid.toRows)
private def box17503_10_gram940_run16 : Option (Grid 11) := box17503_10_gram940_run16Rows.map Grid.ofRows
private theorem box17503_10_gram940_run16_eq : (box17503_10_gram940_run8.bind (run row17503Orientation.signs 3 0x312032a921a9)) = box17503_10_gram940_run16 := by decide +kernel

private theorem box17503_10_gram940_run : box17503_10_gram939_left.bind (run row17503Orientation.signs 19 0x312032a921a99276a285824397a142a14351725121a0321075a184a154a1a381a941a04121a0) = box17503_10_gram940_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x312032a921a99276a285824397a142a14351725121a0321075a184a154a1a381a941a04121a0 box17503_10_gram940_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x312032a921a99276a285824397a142a14351725121a0 box17503_10_gram940_run8_eq (box17503_10_gram940_run16_eq))

def box17503_10_gram940 : Tree 11 := .close 19 0x312032a921a99276a285824397a142a14351725121a0321075a184a154a1a381a941a04121a0
private theorem box17503_10_gram940_checked : box17503_10_gram940.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram939_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram940_run (by decide +kernel)

private def box17503_10_gram941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram939_right.bind (run row17503Orientation.signs 8 0x42a7729642969276a285824397a174a192a142a1435172512130a210321064a932a953a851a851984276a28591a47183824387a184a154a1a381a0817251a94121a03210))).map Grid.toRows)
private def box17503_10_gram941_run0 : Option (Grid 11) := box17503_10_gram941_run0Rows.map Grid.ofRows
private theorem box17503_10_gram941_run0_eq : (box17503_10_gram939_right.bind (run row17503Orientation.signs 8 0x42a7729642969276a285824397a174a192a142a1435172512130a210321064a932a953a851a851984276a28591a47183824387a184a154a1a381a0817251a94121a03210)) = box17503_10_gram941_run0 := by decide +kernel

private def box17503_10_gram941_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram941_run0.bind (run row17503Orientation.signs 8 0x42a7729642969276a285824397a174a192a142a1435172512130a210321064a932a953a851a851984276a28591a47183824387a1))).map Grid.toRows)
private def box17503_10_gram941_run8 : Option (Grid 11) := box17503_10_gram941_run8Rows.map Grid.ofRows
private theorem box17503_10_gram941_run8_eq : (box17503_10_gram941_run0.bind (run row17503Orientation.signs 8 0x42a7729642969276a285824397a174a192a142a1435172512130a210321064a932a953a851a851984276a28591a47183824387a1)) = box17503_10_gram941_run8 := by decide +kernel

private def box17503_10_gram941_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram941_run8.bind (run row17503Orientation.signs 8 0x42a7729642969276a285824397a174a192a142a1435172512130a210321064a932a953a8))).map Grid.toRows)
private def box17503_10_gram941_run16 : Option (Grid 11) := box17503_10_gram941_run16Rows.map Grid.ofRows
private theorem box17503_10_gram941_run16_eq : (box17503_10_gram941_run8.bind (run row17503Orientation.signs 8 0x42a7729642969276a285824397a174a192a142a1435172512130a210321064a932a953a8)) = box17503_10_gram941_run16 := by decide +kernel

private def box17503_10_gram941_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram941_run16.bind (run row17503Orientation.signs 8 0x42a7729642969276a285824397a174a192a142a1))).map Grid.toRows)
private def box17503_10_gram941_run24 : Option (Grid 11) := box17503_10_gram941_run24Rows.map Grid.ofRows
private theorem box17503_10_gram941_run24_eq : (box17503_10_gram941_run16.bind (run row17503Orientation.signs 8 0x42a7729642969276a285824397a174a192a142a1)) = box17503_10_gram941_run24 := by decide +kernel

private def box17503_10_gram941_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram941_run24.bind (run row17503Orientation.signs 2 0x42a77296))).map Grid.toRows)
private def box17503_10_gram941_run32 : Option (Grid 11) := box17503_10_gram941_run32Rows.map Grid.ofRows
private theorem box17503_10_gram941_run32_eq : (box17503_10_gram941_run24.bind (run row17503Orientation.signs 2 0x42a77296)) = box17503_10_gram941_run32 := by decide +kernel

private theorem box17503_10_gram941_run : box17503_10_gram939_right.bind (run row17503Orientation.signs 34 0x42a7729642969276a285824397a174a192a142a1435172512130a210321064a932a953a851a851984276a28591a47183824387a184a154a1a381a0817251a94121a03210) = box17503_10_gram941_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x42a7729642969276a285824397a174a192a142a1435172512130a210321064a932a953a851a851984276a28591a47183824387a184a154a1a381a0817251a94121a03210 box17503_10_gram941_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x42a7729642969276a285824397a174a192a142a1435172512130a210321064a932a953a851a851984276a28591a47183824387a1 box17503_10_gram941_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x42a7729642969276a285824397a174a192a142a1435172512130a210321064a932a953a8 box17503_10_gram941_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x42a7729642969276a285824397a174a192a142a1 box17503_10_gram941_run24_eq (box17503_10_gram941_run32_eq))))

def box17503_10_gram941 : Tree 11 := .close 34 0x42a7729642969276a285824397a174a192a142a1435172512130a210321064a932a953a851a851984276a28591a47183824387a184a154a1a381a0817251a94121a03210
private theorem box17503_10_gram941_checked : box17503_10_gram941.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram939_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram941_run (by decide +kernel)

def box17503_10_gram939 : Tree 11 := .split 93 0x72964276a2854253824392a1725121a0321072964276a2854253824392a1725121a0321072964296a2854253824392a121a032104296a2854253824392a121a032104296a28542539243824321a032104296a28542539243824321a032104296a28542539243824321a03210429642539243a25121a032104296425392a1a25121a0321053a842a1a2514251a341a041403121a064a997a175a174a154a193814381a251a94121a091a851a8718387a184a1a381a081a25121a0 1 10 (105006321151375) box17503_10_gram940 box17503_10_gram941
private theorem box17503_10_gram939_checked : box17503_10_gram939.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram938_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram939_run box17503_10_gram939_left_eq box17503_10_gram939_right_eq box17503_10_gram940_checked box17503_10_gram941_checked

private theorem box17503_10_gram942_run : box17503_10_gram938_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram938_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram938_right

private def box17503_10_gram942_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram938_right 0 0 1 10 (105006321151375) false).map Grid.toRows)
private def box17503_10_gram942_left : Option (Grid 11) := box17503_10_gram942_leftRows.map Grid.ofRows
private theorem box17503_10_gram942_left_eq : splitChild? row17503Orientation.signs box17503_10_gram938_right 0 0 1 10 (105006321151375) false = box17503_10_gram942_left := by decide +kernel

private def box17503_10_gram942_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram938_right 0 0 1 10 (105006321151375) true).map Grid.toRows)
private def box17503_10_gram942_right : Option (Grid 11) := box17503_10_gram942_rightRows.map Grid.ofRows
private theorem box17503_10_gram942_right_eq : splitChild? row17503Orientation.signs box17503_10_gram938_right 0 0 1 10 (105006321151375) true = box17503_10_gram942_right := by decide +kernel

private def box17503_10_gram943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram942_left.bind (run row17503Orientation.signs 8 0x21766194645365926372615292a17251325121303210729675a154a192a1a251325121a053a851a897a1a381a081a251))).map Grid.toRows)
private def box17503_10_gram943_run0 : Option (Grid 11) := box17503_10_gram943_run0Rows.map Grid.ofRows
private theorem box17503_10_gram943_run0_eq : (box17503_10_gram942_left.bind (run row17503Orientation.signs 8 0x21766194645365926372615292a17251325121303210729675a154a192a1a251325121a053a851a897a1a381a081a251)) = box17503_10_gram943_run0 := by decide +kernel

private def box17503_10_gram943_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram943_run0.bind (run row17503Orientation.signs 8 0x21766194645365926372615292a17251325121303210729675a154a192a1a251))).map Grid.toRows)
private def box17503_10_gram943_run8 : Option (Grid 11) := box17503_10_gram943_run8Rows.map Grid.ofRows
private theorem box17503_10_gram943_run8_eq : (box17503_10_gram943_run0.bind (run row17503Orientation.signs 8 0x21766194645365926372615292a17251325121303210729675a154a192a1a251)) = box17503_10_gram943_run8 := by decide +kernel

private def box17503_10_gram943_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram943_run8.bind (run row17503Orientation.signs 8 0x21766194645365926372615292a17251))).map Grid.toRows)
private def box17503_10_gram943_run16 : Option (Grid 11) := box17503_10_gram943_run16Rows.map Grid.ofRows
private theorem box17503_10_gram943_run16_eq : (box17503_10_gram943_run8.bind (run row17503Orientation.signs 8 0x21766194645365926372615292a17251)) = box17503_10_gram943_run16 := by decide +kernel

private theorem box17503_10_gram943_run : box17503_10_gram942_left.bind (run row17503Orientation.signs 24 0x21766194645365926372615292a17251325121303210729675a154a192a1a251325121a053a851a897a1a381a081a251) = box17503_10_gram943_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x21766194645365926372615292a17251325121303210729675a154a192a1a251325121a053a851a897a1a381a081a251 box17503_10_gram943_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x21766194645365926372615292a17251325121303210729675a154a192a1a251 box17503_10_gram943_run8_eq (box17503_10_gram943_run16_eq))

def box17503_10_gram943 : Tree 11 := .close 24 0x21766194645365926372615292a17251325121303210729675a154a192a1a251325121a053a851a897a1a381a081a251
private theorem box17503_10_gram943_checked : box17503_10_gram943.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram942_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram943_run (by decide +kernel)

private def box17503_10_gram944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram942_right.bind (run row17503Orientation.signs 8 0x321032a921a99276a2858243725142802130321032a842768295a25121a064a995a87296425397a175a174a192a142a193814351a25172514251a94121a053a891a851a8519891a4718387a175a154a140a1a381a081))).map Grid.toRows)
private def box17503_10_gram944_run0 : Option (Grid 11) := box17503_10_gram944_run0Rows.map Grid.ofRows
private theorem box17503_10_gram944_run0_eq : (box17503_10_gram942_right.bind (run row17503Orientation.signs 8 0x321032a921a99276a2858243725142802130321032a842768295a25121a064a995a87296425397a175a174a192a142a193814351a25172514251a94121a053a891a851a8519891a4718387a175a154a140a1a381a081)) = box17503_10_gram944_run0 := by decide +kernel

private def box17503_10_gram944_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram944_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a2858243725142802130321032a842768295a25121a064a995a87296425397a175a174a192a142a193814351a25172514251a94121a053a891a851a85198))).map Grid.toRows)
private def box17503_10_gram944_run8 : Option (Grid 11) := box17503_10_gram944_run8Rows.map Grid.ofRows
private theorem box17503_10_gram944_run8_eq : (box17503_10_gram944_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a2858243725142802130321032a842768295a25121a064a995a87296425397a175a174a192a142a193814351a25172514251a94121a053a891a851a85198)) = box17503_10_gram944_run8 := by decide +kernel

private def box17503_10_gram944_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram944_run8.bind (run row17503Orientation.signs 8 0x321032a921a99276a2858243725142802130321032a842768295a25121a064a995a87296425397a175a174a192a142a193814351a251))).map Grid.toRows)
private def box17503_10_gram944_run16 : Option (Grid 11) := box17503_10_gram944_run16Rows.map Grid.ofRows
private theorem box17503_10_gram944_run16_eq : (box17503_10_gram944_run8.bind (run row17503Orientation.signs 8 0x321032a921a99276a2858243725142802130321032a842768295a25121a064a995a87296425397a175a174a192a142a193814351a251)) = box17503_10_gram944_run16 := by decide +kernel

private def box17503_10_gram944_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram944_run16.bind (run row17503Orientation.signs 8 0x321032a921a99276a2858243725142802130321032a842768295a25121a064a995a872964253))).map Grid.toRows)
private def box17503_10_gram944_run24 : Option (Grid 11) := box17503_10_gram944_run24Rows.map Grid.ofRows
private theorem box17503_10_gram944_run24_eq : (box17503_10_gram944_run16.bind (run row17503Orientation.signs 8 0x321032a921a99276a2858243725142802130321032a842768295a25121a064a995a872964253)) = box17503_10_gram944_run24 := by decide +kernel

private def box17503_10_gram944_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram944_run24.bind (run row17503Orientation.signs 8 0x321032a921a99276a2858243725142802130321032a8))).map Grid.toRows)
private def box17503_10_gram944_run32 : Option (Grid 11) := box17503_10_gram944_run32Rows.map Grid.ofRows
private theorem box17503_10_gram944_run32_eq : (box17503_10_gram944_run24.bind (run row17503Orientation.signs 8 0x321032a921a99276a2858243725142802130321032a8)) = box17503_10_gram944_run32 := by decide +kernel

private def box17503_10_gram944_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram944_run32.bind (run row17503Orientation.signs 3 0x321032a921a9))).map Grid.toRows)
private def box17503_10_gram944_run40 : Option (Grid 11) := box17503_10_gram944_run40Rows.map Grid.ofRows
private theorem box17503_10_gram944_run40_eq : (box17503_10_gram944_run32.bind (run row17503Orientation.signs 3 0x321032a921a9)) = box17503_10_gram944_run40 := by decide +kernel

private theorem box17503_10_gram944_run : box17503_10_gram942_right.bind (run row17503Orientation.signs 43 0x321032a921a99276a2858243725142802130321032a842768295a25121a064a995a87296425397a175a174a192a142a193814351a25172514251a94121a053a891a851a8519891a4718387a175a154a140a1a381a081) = box17503_10_gram944_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x321032a921a99276a2858243725142802130321032a842768295a25121a064a995a87296425397a175a174a192a142a193814351a25172514251a94121a053a891a851a8519891a4718387a175a154a140a1a381a081 box17503_10_gram944_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x321032a921a99276a2858243725142802130321032a842768295a25121a064a995a87296425397a175a174a192a142a193814351a25172514251a94121a053a891a851a85198 box17503_10_gram944_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x321032a921a99276a2858243725142802130321032a842768295a25121a064a995a87296425397a175a174a192a142a193814351a251 box17503_10_gram944_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x321032a921a99276a2858243725142802130321032a842768295a25121a064a995a872964253 box17503_10_gram944_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a921a99276a2858243725142802130321032a8 box17503_10_gram944_run32_eq (box17503_10_gram944_run40_eq)))))

def box17503_10_gram944 : Tree 11 := .close 43 0x321032a921a99276a2858243725142802130321032a842768295a25121a064a995a87296425397a175a174a192a142a193814351a25172514251a94121a053a891a851a8519891a4718387a175a154a140a1a381a081
private theorem box17503_10_gram944_checked : box17503_10_gram944.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram942_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram944_run (by decide +kernel)

def box17503_10_gram942 : Tree 11 := .split 0 0x0 1 10 (105006321151375) box17503_10_gram943 box17503_10_gram944
private theorem box17503_10_gram942_checked : box17503_10_gram942.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram938_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram942_run box17503_10_gram942_left_eq box17503_10_gram942_right_eq box17503_10_gram943_checked box17503_10_gram944_checked

def box17503_10_gram938 : Tree 11 := .split 13 0xa25121a0a04140315198438195a8954384a193814381a0818031 8 10 (-117531644952033) box17503_10_gram939 box17503_10_gram942
private theorem box17503_10_gram938_checked : box17503_10_gram938.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram937_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram938_run box17503_10_gram938_left_eq box17503_10_gram938_right_eq box17503_10_gram939_checked box17503_10_gram942_checked

private def box17503_10_gram945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram937_right.bind (run row17503Orientation.signs 8 0x312032a8a285a34182312130321032a882a54381a25121a0a21051989184954384a1a38193814381a0818431))).map Grid.toRows)
private def box17503_10_gram945_run0 : Option (Grid 11) := box17503_10_gram945_run0Rows.map Grid.ofRows
private theorem box17503_10_gram945_run0_eq : (box17503_10_gram937_right.bind (run row17503Orientation.signs 8 0x312032a8a285a34182312130321032a882a54381a25121a0a21051989184954384a1a38193814381a0818431)) = box17503_10_gram945_run0 := by decide +kernel

private def box17503_10_gram945_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram945_run0.bind (run row17503Orientation.signs 8 0x312032a8a285a34182312130321032a882a54381a25121a0a2105198))).map Grid.toRows)
private def box17503_10_gram945_run8 : Option (Grid 11) := box17503_10_gram945_run8Rows.map Grid.ofRows
private theorem box17503_10_gram945_run8_eq : (box17503_10_gram945_run0.bind (run row17503Orientation.signs 8 0x312032a8a285a34182312130321032a882a54381a25121a0a2105198)) = box17503_10_gram945_run8 := by decide +kernel

private def box17503_10_gram945_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram945_run8.bind (run row17503Orientation.signs 6 0x312032a8a285a34182312130))).map Grid.toRows)
private def box17503_10_gram945_run16 : Option (Grid 11) := box17503_10_gram945_run16Rows.map Grid.ofRows
private theorem box17503_10_gram945_run16_eq : (box17503_10_gram945_run8.bind (run row17503Orientation.signs 6 0x312032a8a285a34182312130)) = box17503_10_gram945_run16 := by decide +kernel

private theorem box17503_10_gram945_run : box17503_10_gram937_right.bind (run row17503Orientation.signs 22 0x312032a8a285a34182312130321032a882a54381a25121a0a21051989184954384a1a38193814381a0818431) = box17503_10_gram945_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x312032a8a285a34182312130321032a882a54381a25121a0a21051989184954384a1a38193814381a0818431 box17503_10_gram945_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x312032a8a285a34182312130321032a882a54381a25121a0a2105198 box17503_10_gram945_run8_eq (box17503_10_gram945_run16_eq))

def box17503_10_gram945 : Tree 11 := .close 22 0x312032a8a285a34182312130321032a882a54381a25121a0a21051989184954384a1a38193814381a0818431
private theorem box17503_10_gram945_checked : box17503_10_gram945.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram937_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram945_run (by decide +kernel)

def box17503_10_gram937 : Tree 11 := .split 7 0x53a8745175a154a151a884a1a941 1 8 (186794272551659) box17503_10_gram938 box17503_10_gram945
private theorem box17503_10_gram937_checked : box17503_10_gram937.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram936_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram937_run box17503_10_gram937_left_eq box17503_10_gram937_right_eq box17503_10_gram938_checked box17503_10_gram945_checked

private def box17503_10_gram946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram936_right.bind (run row17503Orientation.signs 8 0x619464a961a995a8954354a193814381a94153a891a851a891a484a1))).map Grid.toRows)
private def box17503_10_gram946_run0 : Option (Grid 11) := box17503_10_gram946_run0Rows.map Grid.ofRows
private theorem box17503_10_gram946_run0_eq : (box17503_10_gram936_right.bind (run row17503Orientation.signs 8 0x619464a961a995a8954354a193814381a94153a891a851a891a484a1)) = box17503_10_gram946_run0 := by decide +kernel

private def box17503_10_gram946_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram946_run0.bind (run row17503Orientation.signs 6 0x619464a961a995a8954354a1))).map Grid.toRows)
private def box17503_10_gram946_run8 : Option (Grid 11) := box17503_10_gram946_run8Rows.map Grid.ofRows
private theorem box17503_10_gram946_run8_eq : (box17503_10_gram946_run0.bind (run row17503Orientation.signs 6 0x619464a961a995a8954354a1)) = box17503_10_gram946_run8 := by decide +kernel

private theorem box17503_10_gram946_run : box17503_10_gram936_right.bind (run row17503Orientation.signs 14 0x619464a961a995a8954354a193814381a94153a891a851a891a484a1) = box17503_10_gram946_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x619464a961a995a8954354a193814381a94153a891a851a891a484a1 box17503_10_gram946_run0_eq (box17503_10_gram946_run8_eq)

private def box17503_10_gram946_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram946_run8 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram946_left : Option (Grid 11) := box17503_10_gram946_leftRows.map Grid.ofRows
private theorem box17503_10_gram946_left_eq : splitChild? row17503Orientation.signs box17503_10_gram946_run8 0 0 1 8 (186794272551659) false = box17503_10_gram946_left := by decide +kernel

private def box17503_10_gram946_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram946_run8 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram946_right : Option (Grid 11) := box17503_10_gram946_rightRows.map Grid.ofRows
private theorem box17503_10_gram946_right_eq : splitChild? row17503Orientation.signs box17503_10_gram946_run8 0 0 1 8 (186794272551659) true = box17503_10_gram946_right := by decide +kernel

private def box17503_10_gram947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram946_left.bind (run row17503Orientation.signs 8 0x8460864086306310619460526571403164805043605275a154a14381867165715031403175a853a85198718387a184a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_10_gram947_run0 : Option (Grid 11) := box17503_10_gram947_run0Rows.map Grid.ofRows
private theorem box17503_10_gram947_run0_eq : (box17503_10_gram946_left.bind (run row17503Orientation.signs 8 0x8460864086306310619460526571403164805043605275a154a14381867165715031403175a853a85198718387a184a140a1a3814381a0818031)) = box17503_10_gram947_run0 := by decide +kernel

private def box17503_10_gram947_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram947_run0.bind (run row17503Orientation.signs 8 0x8460864086306310619460526571403164805043605275a154a14381867165715031403175a853a85198))).map Grid.toRows)
private def box17503_10_gram947_run8 : Option (Grid 11) := box17503_10_gram947_run8Rows.map Grid.ofRows
private theorem box17503_10_gram947_run8_eq : (box17503_10_gram947_run0.bind (run row17503Orientation.signs 8 0x8460864086306310619460526571403164805043605275a154a14381867165715031403175a853a85198)) = box17503_10_gram947_run8 := by decide +kernel

private def box17503_10_gram947_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram947_run8.bind (run row17503Orientation.signs 8 0x8460864086306310619460526571403164805043605275a154a1))).map Grid.toRows)
private def box17503_10_gram947_run16 : Option (Grid 11) := box17503_10_gram947_run16Rows.map Grid.ofRows
private theorem box17503_10_gram947_run16_eq : (box17503_10_gram947_run8.bind (run row17503Orientation.signs 8 0x8460864086306310619460526571403164805043605275a154a1)) = box17503_10_gram947_run16 := by decide +kernel

private def box17503_10_gram947_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram947_run16.bind (run row17503Orientation.signs 5 0x84608640863063106194))).map Grid.toRows)
private def box17503_10_gram947_run24 : Option (Grid 11) := box17503_10_gram947_run24Rows.map Grid.ofRows
private theorem box17503_10_gram947_run24_eq : (box17503_10_gram947_run16.bind (run row17503Orientation.signs 5 0x84608640863063106194)) = box17503_10_gram947_run24 := by decide +kernel

private theorem box17503_10_gram947_run : box17503_10_gram946_left.bind (run row17503Orientation.signs 29 0x8460864086306310619460526571403164805043605275a154a14381867165715031403175a853a85198718387a184a140a1a3814381a0818031) = box17503_10_gram947_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x8460864086306310619460526571403164805043605275a154a14381867165715031403175a853a85198718387a184a140a1a3814381a0818031 box17503_10_gram947_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x8460864086306310619460526571403164805043605275a154a14381867165715031403175a853a85198 box17503_10_gram947_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x8460864086306310619460526571403164805043605275a154a1 box17503_10_gram947_run16_eq (box17503_10_gram947_run24_eq)))

def box17503_10_gram947 : Tree 11 := .close 29 0x8460864086306310619460526571403164805043605275a154a14381867165715031403175a853a85198718387a184a140a1a3814381a0818031
private theorem box17503_10_gram947_checked : box17503_10_gram947.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram946_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram947_run (by decide +kernel)

private def box17503_10_gram948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram946_right.bind (run row17503Orientation.signs 8 0x208682a56084865454a386736453605254a16571635150314031652121a0a21075a853a861a851a8519887a184a1a3814381a0818431))).map Grid.toRows)
private def box17503_10_gram948_run0 : Option (Grid 11) := box17503_10_gram948_run0Rows.map Grid.ofRows
private theorem box17503_10_gram948_run0_eq : (box17503_10_gram946_right.bind (run row17503Orientation.signs 8 0x208682a56084865454a386736453605254a16571635150314031652121a0a21075a853a861a851a8519887a184a1a3814381a0818431)) = box17503_10_gram948_run0 := by decide +kernel

private def box17503_10_gram948_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram948_run0.bind (run row17503Orientation.signs 8 0x208682a56084865454a386736453605254a16571635150314031652121a0a21075a853a861a8))).map Grid.toRows)
private def box17503_10_gram948_run8 : Option (Grid 11) := box17503_10_gram948_run8Rows.map Grid.ofRows
private theorem box17503_10_gram948_run8_eq : (box17503_10_gram948_run0.bind (run row17503Orientation.signs 8 0x208682a56084865454a386736453605254a16571635150314031652121a0a21075a853a861a8)) = box17503_10_gram948_run8 := by decide +kernel

private def box17503_10_gram948_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram948_run8.bind (run row17503Orientation.signs 8 0x208682a56084865454a386736453605254a165716351))).map Grid.toRows)
private def box17503_10_gram948_run16 : Option (Grid 11) := box17503_10_gram948_run16Rows.map Grid.ofRows
private theorem box17503_10_gram948_run16_eq : (box17503_10_gram948_run8.bind (run row17503Orientation.signs 8 0x208682a56084865454a386736453605254a165716351)) = box17503_10_gram948_run16 := by decide +kernel

private def box17503_10_gram948_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram948_run16.bind (run row17503Orientation.signs 3 0x208682a56084))).map Grid.toRows)
private def box17503_10_gram948_run24 : Option (Grid 11) := box17503_10_gram948_run24Rows.map Grid.ofRows
private theorem box17503_10_gram948_run24_eq : (box17503_10_gram948_run16.bind (run row17503Orientation.signs 3 0x208682a56084)) = box17503_10_gram948_run24 := by decide +kernel

private theorem box17503_10_gram948_run : box17503_10_gram946_right.bind (run row17503Orientation.signs 27 0x208682a56084865454a386736453605254a16571635150314031652121a0a21075a853a861a851a8519887a184a1a3814381a0818431) = box17503_10_gram948_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x208682a56084865454a386736453605254a16571635150314031652121a0a21075a853a861a851a8519887a184a1a3814381a0818431 box17503_10_gram948_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x208682a56084865454a386736453605254a16571635150314031652121a0a21075a853a861a8 box17503_10_gram948_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x208682a56084865454a386736453605254a165716351 box17503_10_gram948_run16_eq (box17503_10_gram948_run24_eq)))

def box17503_10_gram948 : Tree 11 := .close 27 0x208682a56084865454a386736453605254a16571635150314031652121a0a21075a853a861a851a8519887a184a1a3814381a0818431
private theorem box17503_10_gram948_checked : box17503_10_gram948.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram946_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram948_run (by decide +kernel)

def box17503_10_gram946 : Tree 11 := .split 14 0x619464a961a995a8954354a193814381a94153a891a851a891a484a1 1 8 (186794272551659) box17503_10_gram947 box17503_10_gram948
private theorem box17503_10_gram946_checked : box17503_10_gram946.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram936_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram946_run box17503_10_gram946_left_eq box17503_10_gram946_right_eq box17503_10_gram947_checked box17503_10_gram948_checked

def box17503_10_gram936 : Tree 11 := .split 4 0x75a891a8a285a381 1 10 (111268983051703) box17503_10_gram937 box17503_10_gram946
theorem box17503_10_gram936_checked : box17503_10_gram936.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram935_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram936_run box17503_10_gram936_left_eq box17503_10_gram936_right_eq box17503_10_gram937_checked box17503_10_gram946_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
