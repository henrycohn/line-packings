module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_9_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram807_right.bind (run row17503Orientation.signs 7 0x9031938175a891a851a887a18431))).map Grid.toRows)
private def box17503_9_gram835_run0 : Option (Grid 11) := box17503_9_gram835_run0Rows.map Grid.ofRows
private theorem box17503_9_gram835_run0_eq : (box17503_9_gram807_right.bind (run row17503Orientation.signs 7 0x9031938175a891a851a887a18431)) = box17503_9_gram835_run0 := by decide +kernel

private theorem box17503_9_gram835_run : box17503_9_gram807_right.bind (run row17503Orientation.signs 7 0x9031938175a891a851a887a18431) = box17503_9_gram835_run0 :=
  box17503_9_gram835_run0_eq

private def box17503_9_gram835_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram835_run0 0 0 1 10 (110497207829156) false).map Grid.toRows)
private def box17503_9_gram835_left : Option (Grid 11) := box17503_9_gram835_leftRows.map Grid.ofRows
private theorem box17503_9_gram835_left_eq : splitChild? row17503Orientation.signs box17503_9_gram835_run0 0 0 1 10 (110497207829156) false = box17503_9_gram835_left := by decide +kernel

private def box17503_9_gram835_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram835_run0 0 0 1 10 (110497207829156) true).map Grid.toRows)
private def box17503_9_gram835_right : Option (Grid 11) := box17503_9_gram835_rightRows.map Grid.ofRows
private theorem box17503_9_gram835_right_eq : splitChild? row17503Orientation.signs box17503_9_gram835_run0 0 0 1 10 (110497207829156) true = box17503_9_gram835_right := by decide +kernel

private def box17503_9_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram835_left.bind (run row17503Orientation.signs 3 0x97a175a1a941))).map Grid.toRows)
private def box17503_9_gram836_run0 : Option (Grid 11) := box17503_9_gram836_run0Rows.map Grid.ofRows
private theorem box17503_9_gram836_run0_eq : (box17503_9_gram835_left.bind (run row17503Orientation.signs 3 0x97a175a1a941)) = box17503_9_gram836_run0 := by decide +kernel

private theorem box17503_9_gram836_run : box17503_9_gram835_left.bind (run row17503Orientation.signs 3 0x97a175a1a941) = box17503_9_gram836_run0 :=
  box17503_9_gram836_run0_eq

private def box17503_9_gram836_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram836_run0 0 0 8 10 (-110497207829158) false).map Grid.toRows)
private def box17503_9_gram836_left : Option (Grid 11) := box17503_9_gram836_leftRows.map Grid.ofRows
private theorem box17503_9_gram836_left_eq : splitChild? row17503Orientation.signs box17503_9_gram836_run0 0 0 8 10 (-110497207829158) false = box17503_9_gram836_left := by decide +kernel

private def box17503_9_gram836_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram836_run0 0 0 8 10 (-110497207829158) true).map Grid.toRows)
private def box17503_9_gram836_right : Option (Grid 11) := box17503_9_gram836_rightRows.map Grid.ofRows
private theorem box17503_9_gram836_right_eq : splitChild? row17503Orientation.signs box17503_9_gram836_run0 0 0 8 10 (-110497207829158) true = box17503_9_gram836_right := by decide +kernel

private def box17503_9_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram836_left.bind (run row17503Orientation.signs 8 0x7451a041403154a14381a94153a891a851a8a28584a1a381))).map Grid.toRows)
private def box17503_9_gram837_run0 : Option (Grid 11) := box17503_9_gram837_run0Rows.map Grid.ofRows
private theorem box17503_9_gram837_run0_eq : (box17503_9_gram836_left.bind (run row17503Orientation.signs 8 0x7451a041403154a14381a94153a891a851a8a28584a1a381)) = box17503_9_gram837_run0 := by decide +kernel

private def box17503_9_gram837_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram837_run0.bind (run row17503Orientation.signs 4 0x7451a041403154a1))).map Grid.toRows)
private def box17503_9_gram837_run8 : Option (Grid 11) := box17503_9_gram837_run8Rows.map Grid.ofRows
private theorem box17503_9_gram837_run8_eq : (box17503_9_gram837_run0.bind (run row17503Orientation.signs 4 0x7451a041403154a1)) = box17503_9_gram837_run8 := by decide +kernel

private theorem box17503_9_gram837_run : box17503_9_gram836_left.bind (run row17503Orientation.signs 12 0x7451a041403154a14381a94153a891a851a8a28584a1a381) = box17503_9_gram837_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x7451a041403154a14381a94153a891a851a8a28584a1a381 box17503_9_gram837_run0_eq (box17503_9_gram837_run8_eq)

private def box17503_9_gram837_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram837_run8 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram837_left : Option (Grid 11) := box17503_9_gram837_leftRows.map Grid.ofRows
private theorem box17503_9_gram837_left_eq : splitChild? row17503Orientation.signs box17503_9_gram837_run8 0 0 1 8 (186321595754437) false = box17503_9_gram837_left := by decide +kernel

private def box17503_9_gram837_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram837_run8 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram837_right : Option (Grid 11) := box17503_9_gram837_rightRows.map Grid.ofRows
private theorem box17503_9_gram837_right_eq : splitChild? row17503Orientation.signs box17503_9_gram837_run8 0 0 1 8 (186321595754437) true = box17503_9_gram837_right := by decide +kernel

private def box17503_9_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram837_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a251a04140315198438195a8954384a193814381a0818031))).map Grid.toRows)
private def box17503_9_gram838_run0 : Option (Grid 11) := box17503_9_gram838_run0Rows.map Grid.ofRows
private theorem box17503_9_gram838_run0_eq : (box17503_9_gram837_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a251a04140315198438195a8954384a193814381a0818031)) = box17503_9_gram838_run0 := by decide +kernel

private def box17503_9_gram838_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram838_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a251a04140315198))).map Grid.toRows)
private def box17503_9_gram838_run8 : Option (Grid 11) := box17503_9_gram838_run8Rows.map Grid.ofRows
private theorem box17503_9_gram838_run8_eq : (box17503_9_gram838_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a251a04140315198)) = box17503_9_gram838_run8 := by decide +kernel

private theorem box17503_9_gram838_run : box17503_9_gram837_left.bind (run row17503Orientation.signs 16 0xa25121a0a25121a0a251a04140315198438195a8954384a193814381a0818031) = box17503_9_gram838_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa25121a0a25121a0a251a04140315198438195a8954384a193814381a0818031 box17503_9_gram838_run0_eq (box17503_9_gram838_run8_eq)

private def box17503_9_gram838_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram838_run8 0 0 1 10 (104210123774788) false).map Grid.toRows)
private def box17503_9_gram838_left : Option (Grid 11) := box17503_9_gram838_leftRows.map Grid.ofRows
private theorem box17503_9_gram838_left_eq : splitChild? row17503Orientation.signs box17503_9_gram838_run8 0 0 1 10 (104210123774788) false = box17503_9_gram838_left := by decide +kernel

private def box17503_9_gram838_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram838_run8 0 0 1 10 (104210123774788) true).map Grid.toRows)
private def box17503_9_gram838_right : Option (Grid 11) := box17503_9_gram838_rightRows.map Grid.ofRows
private theorem box17503_9_gram838_right_eq : splitChild? row17503Orientation.signs box17503_9_gram838_run8 0 0 1 10 (104210123774788) true = box17503_9_gram838_right := by decide +kernel

private def box17503_9_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram838_left.bind (run row17503Orientation.signs 8 0xa9212130321021a932a8927682a5a285824342a1a271725121a0321072964276a285824392a142a1725121a0321072964276a285824392a1a251725121a0321072964276425392a142a1a2517251a041403121a03210729675a154a192a14381a251425121a064a953a851a897a184a174a154a1a381a251a941a04121a0))).map Grid.toRows)
private def box17503_9_gram839_run0 : Option (Grid 11) := box17503_9_gram839_run0Rows.map Grid.ofRows
private theorem box17503_9_gram839_run0_eq : (box17503_9_gram838_left.bind (run row17503Orientation.signs 8 0xa9212130321021a932a8927682a5a285824342a1a271725121a0321072964276a285824392a142a1725121a0321072964276a285824392a1a251725121a0321072964276425392a142a1a2517251a041403121a03210729675a154a192a14381a251425121a064a953a851a897a184a174a154a1a381a251a941a04121a0)) = box17503_9_gram839_run0 := by decide +kernel

private def box17503_9_gram839_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram839_run0.bind (run row17503Orientation.signs 8 0xa9212130321021a932a8927682a5a285824342a1a271725121a0321072964276a285824392a142a1725121a0321072964276a285824392a1a251725121a0321072964276425392a142a1a2517251a041403121a03210729675a154a192a14381a251425121a064a953a851a897a1))).map Grid.toRows)
private def box17503_9_gram839_run8 : Option (Grid 11) := box17503_9_gram839_run8Rows.map Grid.ofRows
private theorem box17503_9_gram839_run8_eq : (box17503_9_gram839_run0.bind (run row17503Orientation.signs 8 0xa9212130321021a932a8927682a5a285824342a1a271725121a0321072964276a285824392a142a1725121a0321072964276a285824392a1a251725121a0321072964276425392a142a1a2517251a041403121a03210729675a154a192a14381a251425121a064a953a851a897a1)) = box17503_9_gram839_run8 := by decide +kernel

private def box17503_9_gram839_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram839_run8.bind (run row17503Orientation.signs 8 0xa9212130321021a932a8927682a5a285824342a1a271725121a0321072964276a285824392a142a1725121a0321072964276a285824392a1a251725121a0321072964276425392a142a1a2517251a041403121a03210729675a154a192a1))).map Grid.toRows)
private def box17503_9_gram839_run16 : Option (Grid 11) := box17503_9_gram839_run16Rows.map Grid.ofRows
private theorem box17503_9_gram839_run16_eq : (box17503_9_gram839_run8.bind (run row17503Orientation.signs 8 0xa9212130321021a932a8927682a5a285824342a1a271725121a0321072964276a285824392a142a1725121a0321072964276a285824392a1a251725121a0321072964276425392a142a1a2517251a041403121a03210729675a154a192a1)) = box17503_9_gram839_run16 := by decide +kernel

private def box17503_9_gram839_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram839_run16.bind (run row17503Orientation.signs 8 0xa9212130321021a932a8927682a5a285824342a1a271725121a0321072964276a285824392a142a1725121a0321072964276a285824392a1a251725121a0321072964276425392a142a1a2517251))).map Grid.toRows)
private def box17503_9_gram839_run24 : Option (Grid 11) := box17503_9_gram839_run24Rows.map Grid.ofRows
private theorem box17503_9_gram839_run24_eq : (box17503_9_gram839_run16.bind (run row17503Orientation.signs 8 0xa9212130321021a932a8927682a5a285824342a1a271725121a0321072964276a285824392a142a1725121a0321072964276a285824392a1a251725121a0321072964276425392a142a1a2517251)) = box17503_9_gram839_run24 := by decide +kernel

private def box17503_9_gram839_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram839_run24.bind (run row17503Orientation.signs 8 0xa9212130321021a932a8927682a5a285824342a1a271725121a0321072964276a285824392a142a1725121a0321072964276a285824392a1a251725121a0))).map Grid.toRows)
private def box17503_9_gram839_run32 : Option (Grid 11) := box17503_9_gram839_run32Rows.map Grid.ofRows
private theorem box17503_9_gram839_run32_eq : (box17503_9_gram839_run24.bind (run row17503Orientation.signs 8 0xa9212130321021a932a8927682a5a285824342a1a271725121a0321072964276a285824392a142a1725121a0321072964276a285824392a1a251725121a0)) = box17503_9_gram839_run32 := by decide +kernel

private def box17503_9_gram839_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram839_run32.bind (run row17503Orientation.signs 8 0xa9212130321021a932a8927682a5a285824342a1a271725121a0321072964276a285824392a142a1725121a03210))).map Grid.toRows)
private def box17503_9_gram839_run40 : Option (Grid 11) := box17503_9_gram839_run40Rows.map Grid.ofRows
private theorem box17503_9_gram839_run40_eq : (box17503_9_gram839_run32.bind (run row17503Orientation.signs 8 0xa9212130321021a932a8927682a5a285824342a1a271725121a0321072964276a285824392a142a1725121a03210)) = box17503_9_gram839_run40 := by decide +kernel

private def box17503_9_gram839_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram839_run40.bind (run row17503Orientation.signs 8 0xa9212130321021a932a8927682a5a285824342a1a271725121a032107296))).map Grid.toRows)
private def box17503_9_gram839_run48 : Option (Grid 11) := box17503_9_gram839_run48Rows.map Grid.ofRows
private theorem box17503_9_gram839_run48_eq : (box17503_9_gram839_run40.bind (run row17503Orientation.signs 8 0xa9212130321021a932a8927682a5a285824342a1a271725121a032107296)) = box17503_9_gram839_run48 := by decide +kernel

private def box17503_9_gram839_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram839_run48.bind (run row17503Orientation.signs 7 0xa9212130321021a932a8927682a5))).map Grid.toRows)
private def box17503_9_gram839_run56 : Option (Grid 11) := box17503_9_gram839_run56Rows.map Grid.ofRows
private theorem box17503_9_gram839_run56_eq : (box17503_9_gram839_run48.bind (run row17503Orientation.signs 7 0xa9212130321021a932a8927682a5)) = box17503_9_gram839_run56 := by decide +kernel

private theorem box17503_9_gram839_run : box17503_9_gram838_left.bind (run row17503Orientation.signs 63 0xa9212130321021a932a8927682a5a285824342a1a271725121a0321072964276a285824392a142a1725121a0321072964276a285824392a1a251725121a0321072964276425392a142a1a2517251a041403121a03210729675a154a192a14381a251425121a064a953a851a897a184a174a154a1a381a251a941a04121a0) = box17503_9_gram839_run56 :=
  run_from_eq row17503Orientation.signs 8 55 0xa9212130321021a932a8927682a5a285824342a1a271725121a0321072964276a285824392a142a1725121a0321072964276a285824392a1a251725121a0321072964276425392a142a1a2517251a041403121a03210729675a154a192a14381a251425121a064a953a851a897a184a174a154a1a381a251a941a04121a0 box17503_9_gram839_run0_eq (run_from_eq row17503Orientation.signs 8 47 0xa9212130321021a932a8927682a5a285824342a1a271725121a0321072964276a285824392a142a1725121a0321072964276a285824392a1a251725121a0321072964276425392a142a1a2517251a041403121a03210729675a154a192a14381a251425121a064a953a851a897a1 box17503_9_gram839_run8_eq (run_from_eq row17503Orientation.signs 8 39 0xa9212130321021a932a8927682a5a285824342a1a271725121a0321072964276a285824392a142a1725121a0321072964276a285824392a1a251725121a0321072964276425392a142a1a2517251a041403121a03210729675a154a192a1 box17503_9_gram839_run16_eq (run_from_eq row17503Orientation.signs 8 31 0xa9212130321021a932a8927682a5a285824342a1a271725121a0321072964276a285824392a142a1725121a0321072964276a285824392a1a251725121a0321072964276425392a142a1a2517251 box17503_9_gram839_run24_eq (run_from_eq row17503Orientation.signs 8 23 0xa9212130321021a932a8927682a5a285824342a1a271725121a0321072964276a285824392a142a1725121a0321072964276a285824392a1a251725121a0 box17503_9_gram839_run32_eq (run_from_eq row17503Orientation.signs 8 15 0xa9212130321021a932a8927682a5a285824342a1a271725121a0321072964276a285824392a142a1725121a03210 box17503_9_gram839_run40_eq (run_from_eq row17503Orientation.signs 8 7 0xa9212130321021a932a8927682a5a285824342a1a271725121a032107296 box17503_9_gram839_run48_eq (box17503_9_gram839_run56_eq)))))))

def box17503_9_gram839 : Tree 11 := .close 63 0xa9212130321021a932a8927682a5a285824342a1a271725121a0321072964276a285824392a142a1725121a0321072964276a285824392a1a251725121a0321072964276425392a142a1a2517251a041403121a03210729675a154a192a14381a251425121a064a953a851a897a184a174a154a1a381a251a941a04121a0
private theorem box17503_9_gram839_checked : box17503_9_gram839.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram838_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram839_run (by decide +kernel)

private def box17503_9_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram838_right.bind (run row17503Orientation.signs 8 0x321032a992762176a2856194824342a1a2517251648021306120321032546052657121a0612053a8427661947251a34164a97296504397a175a154a192a193814381a2514251a94121a053a891a851a8519891a484a174a140a1a381a081))).map Grid.toRows)
private def box17503_9_gram840_run0 : Option (Grid 11) := box17503_9_gram840_run0Rows.map Grid.ofRows
private theorem box17503_9_gram840_run0_eq : (box17503_9_gram838_right.bind (run row17503Orientation.signs 8 0x321032a992762176a2856194824342a1a2517251648021306120321032546052657121a0612053a8427661947251a34164a97296504397a175a154a192a193814381a2514251a94121a053a891a851a8519891a484a174a140a1a381a081)) = box17503_9_gram840_run0 := by decide +kernel

private def box17503_9_gram840_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram840_run0.bind (run row17503Orientation.signs 8 0x321032a992762176a2856194824342a1a2517251648021306120321032546052657121a0612053a8427661947251a34164a97296504397a175a154a192a193814381a2514251a94121a053a891a8))).map Grid.toRows)
private def box17503_9_gram840_run8 : Option (Grid 11) := box17503_9_gram840_run8Rows.map Grid.ofRows
private theorem box17503_9_gram840_run8_eq : (box17503_9_gram840_run0.bind (run row17503Orientation.signs 8 0x321032a992762176a2856194824342a1a2517251648021306120321032546052657121a0612053a8427661947251a34164a97296504397a175a154a192a193814381a2514251a94121a053a891a8)) = box17503_9_gram840_run8 := by decide +kernel

private def box17503_9_gram840_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram840_run8.bind (run row17503Orientation.signs 8 0x321032a992762176a2856194824342a1a2517251648021306120321032546052657121a0612053a8427661947251a34164a97296504397a175a154a192a1))).map Grid.toRows)
private def box17503_9_gram840_run16 : Option (Grid 11) := box17503_9_gram840_run16Rows.map Grid.ofRows
private theorem box17503_9_gram840_run16_eq : (box17503_9_gram840_run8.bind (run row17503Orientation.signs 8 0x321032a992762176a2856194824342a1a2517251648021306120321032546052657121a0612053a8427661947251a34164a97296504397a175a154a192a1)) = box17503_9_gram840_run16 := by decide +kernel

private def box17503_9_gram840_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram840_run16.bind (run row17503Orientation.signs 8 0x321032a992762176a2856194824342a1a2517251648021306120321032546052657121a0612053a8427661947251))).map Grid.toRows)
private def box17503_9_gram840_run24 : Option (Grid 11) := box17503_9_gram840_run24Rows.map Grid.ofRows
private theorem box17503_9_gram840_run24_eq : (box17503_9_gram840_run16.bind (run row17503Orientation.signs 8 0x321032a992762176a2856194824342a1a2517251648021306120321032546052657121a0612053a8427661947251)) = box17503_9_gram840_run24 := by decide +kernel

private def box17503_9_gram840_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram840_run24.bind (run row17503Orientation.signs 8 0x321032a992762176a2856194824342a1a251725164802130612032103254))).map Grid.toRows)
private def box17503_9_gram840_run32 : Option (Grid 11) := box17503_9_gram840_run32Rows.map Grid.ofRows
private theorem box17503_9_gram840_run32_eq : (box17503_9_gram840_run24.bind (run row17503Orientation.signs 8 0x321032a992762176a2856194824342a1a251725164802130612032103254)) = box17503_9_gram840_run32 := by decide +kernel

private def box17503_9_gram840_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram840_run32.bind (run row17503Orientation.signs 7 0x321032a992762176a28561948243))).map Grid.toRows)
private def box17503_9_gram840_run40 : Option (Grid 11) := box17503_9_gram840_run40Rows.map Grid.ofRows
private theorem box17503_9_gram840_run40_eq : (box17503_9_gram840_run32.bind (run row17503Orientation.signs 7 0x321032a992762176a28561948243)) = box17503_9_gram840_run40 := by decide +kernel

private theorem box17503_9_gram840_run : box17503_9_gram838_right.bind (run row17503Orientation.signs 47 0x321032a992762176a2856194824342a1a2517251648021306120321032546052657121a0612053a8427661947251a34164a97296504397a175a154a192a193814381a2514251a94121a053a891a851a8519891a484a174a140a1a381a081) = box17503_9_gram840_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x321032a992762176a2856194824342a1a2517251648021306120321032546052657121a0612053a8427661947251a34164a97296504397a175a154a192a193814381a2514251a94121a053a891a851a8519891a484a174a140a1a381a081 box17503_9_gram840_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x321032a992762176a2856194824342a1a2517251648021306120321032546052657121a0612053a8427661947251a34164a97296504397a175a154a192a193814381a2514251a94121a053a891a8 box17503_9_gram840_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x321032a992762176a2856194824342a1a2517251648021306120321032546052657121a0612053a8427661947251a34164a97296504397a175a154a192a1 box17503_9_gram840_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x321032a992762176a2856194824342a1a2517251648021306120321032546052657121a0612053a8427661947251 box17503_9_gram840_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a992762176a2856194824342a1a251725164802130612032103254 box17503_9_gram840_run32_eq (box17503_9_gram840_run40_eq)))))

def box17503_9_gram840 : Tree 11 := .close 47 0x321032a992762176a2856194824342a1a2517251648021306120321032546052657121a0612053a8427661947251a34164a97296504397a175a154a192a193814381a2514251a94121a053a891a851a8519891a484a174a140a1a381a081
private theorem box17503_9_gram840_checked : box17503_9_gram840.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram838_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram840_run (by decide +kernel)

def box17503_9_gram838 : Tree 11 := .split 16 0xa25121a0a25121a0a251a04140315198438195a8954384a193814381a0818031 1 10 (104210123774788) box17503_9_gram839 box17503_9_gram840
private theorem box17503_9_gram838_checked : box17503_9_gram838.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram837_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram838_run box17503_9_gram838_left_eq box17503_9_gram838_right_eq box17503_9_gram839_checked box17503_9_gram840_checked

private def box17503_9_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram837_right.bind (run row17503Orientation.signs 8 0xa2919281a2717261a251a92121306120321032a89276a28561947251a34182312130321064a932a8519882a575a14381a251a941a34121a0a21095a891a851989184954384a1a38193814381a0818431))).map Grid.toRows)
private def box17503_9_gram841_run0 : Option (Grid 11) := box17503_9_gram841_run0Rows.map Grid.ofRows
private theorem box17503_9_gram841_run0_eq : (box17503_9_gram837_right.bind (run row17503Orientation.signs 8 0xa2919281a2717261a251a92121306120321032a89276a28561947251a34182312130321064a932a8519882a575a14381a251a941a34121a0a21095a891a851989184954384a1a38193814381a0818431)) = box17503_9_gram841_run0 := by decide +kernel

private def box17503_9_gram841_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram841_run0.bind (run row17503Orientation.signs 8 0xa2919281a2717261a251a92121306120321032a89276a28561947251a34182312130321064a932a8519882a575a14381a251a941a34121a0a21095a891a85198))).map Grid.toRows)
private def box17503_9_gram841_run8 : Option (Grid 11) := box17503_9_gram841_run8Rows.map Grid.ofRows
private theorem box17503_9_gram841_run8_eq : (box17503_9_gram841_run0.bind (run row17503Orientation.signs 8 0xa2919281a2717261a251a92121306120321032a89276a28561947251a34182312130321064a932a8519882a575a14381a251a941a34121a0a21095a891a85198)) = box17503_9_gram841_run8 := by decide +kernel

private def box17503_9_gram841_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram841_run8.bind (run row17503Orientation.signs 8 0xa2919281a2717261a251a92121306120321032a89276a28561947251a34182312130321064a932a8519882a575a14381))).map Grid.toRows)
private def box17503_9_gram841_run16 : Option (Grid 11) := box17503_9_gram841_run16Rows.map Grid.ofRows
private theorem box17503_9_gram841_run16_eq : (box17503_9_gram841_run8.bind (run row17503Orientation.signs 8 0xa2919281a2717261a251a92121306120321032a89276a28561947251a34182312130321064a932a8519882a575a14381)) = box17503_9_gram841_run16 := by decide +kernel

private def box17503_9_gram841_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram841_run16.bind (run row17503Orientation.signs 8 0xa2919281a2717261a251a92121306120321032a89276a28561947251a3418231))).map Grid.toRows)
private def box17503_9_gram841_run24 : Option (Grid 11) := box17503_9_gram841_run24Rows.map Grid.ofRows
private theorem box17503_9_gram841_run24_eq : (box17503_9_gram841_run16.bind (run row17503Orientation.signs 8 0xa2919281a2717261a251a92121306120321032a89276a28561947251a3418231)) = box17503_9_gram841_run24 := by decide +kernel

private def box17503_9_gram841_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram841_run24.bind (run row17503Orientation.signs 8 0xa2919281a2717261a251a92121306120))).map Grid.toRows)
private def box17503_9_gram841_run32 : Option (Grid 11) := box17503_9_gram841_run32Rows.map Grid.ofRows
private theorem box17503_9_gram841_run32_eq : (box17503_9_gram841_run24.bind (run row17503Orientation.signs 8 0xa2919281a2717261a251a92121306120)) = box17503_9_gram841_run32 := by decide +kernel

private theorem box17503_9_gram841_run : box17503_9_gram837_right.bind (run row17503Orientation.signs 40 0xa2919281a2717261a251a92121306120321032a89276a28561947251a34182312130321064a932a8519882a575a14381a251a941a34121a0a21095a891a851989184954384a1a38193814381a0818431) = box17503_9_gram841_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0xa2919281a2717261a251a92121306120321032a89276a28561947251a34182312130321064a932a8519882a575a14381a251a941a34121a0a21095a891a851989184954384a1a38193814381a0818431 box17503_9_gram841_run0_eq (run_from_eq row17503Orientation.signs 8 24 0xa2919281a2717261a251a92121306120321032a89276a28561947251a34182312130321064a932a8519882a575a14381a251a941a34121a0a21095a891a85198 box17503_9_gram841_run8_eq (run_from_eq row17503Orientation.signs 8 16 0xa2919281a2717261a251a92121306120321032a89276a28561947251a34182312130321064a932a8519882a575a14381 box17503_9_gram841_run16_eq (run_from_eq row17503Orientation.signs 8 8 0xa2919281a2717261a251a92121306120321032a89276a28561947251a3418231 box17503_9_gram841_run24_eq (box17503_9_gram841_run32_eq))))

def box17503_9_gram841 : Tree 11 := .close 40 0xa2919281a2717261a251a92121306120321032a89276a28561947251a34182312130321064a932a8519882a575a14381a251a941a34121a0a21095a891a851989184954384a1a38193814381a0818431
private theorem box17503_9_gram841_checked : box17503_9_gram841.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram837_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram841_run (by decide +kernel)

def box17503_9_gram837 : Tree 11 := .split 12 0x7451a041403154a14381a94153a891a851a8a28584a1a381 1 8 (186321595754437) box17503_9_gram838 box17503_9_gram841
private theorem box17503_9_gram837_checked : box17503_9_gram837.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram836_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram837_run box17503_9_gram837_left_eq box17503_9_gram837_right_eq box17503_9_gram838_checked box17503_9_gram841_checked

private def box17503_9_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram836_right.bind (run row17503Orientation.signs 2 0x54a151a8))).map Grid.toRows)
private def box17503_9_gram842_run0 : Option (Grid 11) := box17503_9_gram842_run0Rows.map Grid.ofRows
private theorem box17503_9_gram842_run0_eq : (box17503_9_gram836_right.bind (run row17503Orientation.signs 2 0x54a151a8)) = box17503_9_gram842_run0 := by decide +kernel

private theorem box17503_9_gram842_run : box17503_9_gram836_right.bind (run row17503Orientation.signs 2 0x54a151a8) = box17503_9_gram842_run0 :=
  box17503_9_gram842_run0_eq

private def box17503_9_gram842_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram842_run0 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram842_left : Option (Grid 11) := box17503_9_gram842_leftRows.map Grid.ofRows
private theorem box17503_9_gram842_left_eq : splitChild? row17503Orientation.signs box17503_9_gram842_run0 0 0 1 8 (186321595754437) false = box17503_9_gram842_left := by decide +kernel

private def box17503_9_gram842_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram842_run0 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram842_right : Option (Grid 11) := box17503_9_gram842_rightRows.map Grid.ofRows
private theorem box17503_9_gram842_right_eq : splitChild? row17503Orientation.signs box17503_9_gram842_run0 0 0 1 8 (186321595754437) true = box17503_9_gram842_right := by decide +kernel

private def box17503_9_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram842_left.bind (run row17503Orientation.signs 8 0xa251a041403151a851989543438153a884a1a38193818031))).map Grid.toRows)
private def box17503_9_gram843_run0 : Option (Grid 11) := box17503_9_gram843_run0Rows.map Grid.ofRows
private theorem box17503_9_gram843_run0_eq : (box17503_9_gram842_left.bind (run row17503Orientation.signs 8 0xa251a041403151a851989543438153a884a1a38193818031)) = box17503_9_gram843_run0 := by decide +kernel

private def box17503_9_gram843_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram843_run0.bind (run row17503Orientation.signs 4 0xa251a041403151a8))).map Grid.toRows)
private def box17503_9_gram843_run8 : Option (Grid 11) := box17503_9_gram843_run8Rows.map Grid.ofRows
private theorem box17503_9_gram843_run8_eq : (box17503_9_gram843_run0.bind (run row17503Orientation.signs 4 0xa251a041403151a8)) = box17503_9_gram843_run8 := by decide +kernel

private theorem box17503_9_gram843_run : box17503_9_gram842_left.bind (run row17503Orientation.signs 12 0xa251a041403151a851989543438153a884a1a38193818031) = box17503_9_gram843_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa251a041403151a851989543438153a884a1a38193818031 box17503_9_gram843_run0_eq (box17503_9_gram843_run8_eq)

private def box17503_9_gram843_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram843_run8 0 0 8 10 (-104210123774790) false).map Grid.toRows)
private def box17503_9_gram843_left : Option (Grid 11) := box17503_9_gram843_leftRows.map Grid.ofRows
private theorem box17503_9_gram843_left_eq : splitChild? row17503Orientation.signs box17503_9_gram843_run8 0 0 8 10 (-104210123774790) false = box17503_9_gram843_left := by decide +kernel

private def box17503_9_gram843_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram843_run8 0 0 8 10 (-104210123774790) true).map Grid.toRows)
private def box17503_9_gram843_right : Option (Grid 11) := box17503_9_gram843_rightRows.map Grid.ofRows
private theorem box17503_9_gram843_right_eq : splitChild? row17503Orientation.signs box17503_9_gram843_run8 0 0 8 10 (-104210123774790) true = box17503_9_gram843_right := by decide +kernel

private def box17503_9_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram843_left.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a25172512130612032107296927692a1a2517251325121303210325121a0605275a154a1a251a94121a053a891a851a850a8a381a081))).map Grid.toRows)
private def box17503_9_gram844_run0 : Option (Grid 11) := box17503_9_gram844_run0Rows.map Grid.ofRows
private theorem box17503_9_gram844_run0_eq : (box17503_9_gram843_left.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a25172512130612032107296927692a1a2517251325121303210325121a0605275a154a1a251a94121a053a891a851a850a8a381a081)) = box17503_9_gram844_run0 := by decide +kernel

private def box17503_9_gram844_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram844_run0.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a25172512130612032107296927692a1a2517251325121303210325121a0605275a154a1a251))).map Grid.toRows)
private def box17503_9_gram844_run8 : Option (Grid 11) := box17503_9_gram844_run8Rows.map Grid.ofRows
private theorem box17503_9_gram844_run8_eq : (box17503_9_gram844_run0.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a25172512130612032107296927692a1a2517251325121303210325121a0605275a154a1a251)) = box17503_9_gram844_run8 := by decide +kernel

private def box17503_9_gram844_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram844_run8.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a25172512130612032107296927692a1a25172513251))).map Grid.toRows)
private def box17503_9_gram844_run16 : Option (Grid 11) := box17503_9_gram844_run16Rows.map Grid.ofRows
private theorem box17503_9_gram844_run16_eq : (box17503_9_gram844_run8.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a25172512130612032107296927692a1a25172513251)) = box17503_9_gram844_run16 := by decide +kernel

private def box17503_9_gram844_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram844_run16.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a25172512130))).map Grid.toRows)
private def box17503_9_gram844_run24 : Option (Grid 11) := box17503_9_gram844_run24Rows.map Grid.ofRows
private theorem box17503_9_gram844_run24_eq : (box17503_9_gram844_run16.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a25172512130)) = box17503_9_gram844_run24 := by decide +kernel

private def box17503_9_gram844_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram844_run24.bind (run row17503Orientation.signs 2 0x21766194))).map Grid.toRows)
private def box17503_9_gram844_run32 : Option (Grid 11) := box17503_9_gram844_run32Rows.map Grid.ofRows
private theorem box17503_9_gram844_run32_eq : (box17503_9_gram844_run24.bind (run row17503Orientation.signs 2 0x21766194)) = box17503_9_gram844_run32 := by decide +kernel

private theorem box17503_9_gram844_run : box17503_9_gram843_left.bind (run row17503Orientation.signs 34 0x21766194645391a26592637292a1a25172512130612032107296927692a1a2517251325121303210325121a0605275a154a1a251a94121a053a891a851a850a8a381a081) = box17503_9_gram844_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x21766194645391a26592637292a1a25172512130612032107296927692a1a2517251325121303210325121a0605275a154a1a251a94121a053a891a851a850a8a381a081 box17503_9_gram844_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x21766194645391a26592637292a1a25172512130612032107296927692a1a2517251325121303210325121a0605275a154a1a251 box17503_9_gram844_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x21766194645391a26592637292a1a25172512130612032107296927692a1a25172513251 box17503_9_gram844_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x21766194645391a26592637292a1a25172512130 box17503_9_gram844_run24_eq (box17503_9_gram844_run32_eq))))

def box17503_9_gram844 : Tree 11 := .close 34 0x21766194645391a26592637292a1a25172512130612032107296927692a1a2517251325121303210325121a0605275a154a1a251a94121a053a891a851a850a8a381a081
private theorem box17503_9_gram844_checked : box17503_9_gram844.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram843_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram844_run (by decide +kernel)

private def box17503_9_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram843_right.bind (run row17503Orientation.signs 8 0x312021a9927632949384918442a14381a2517251a9418490213032104298329491a2905292a142a1a2514251502121a04298927682a592a1a251725121a0954375a154a193814381a251a94121a091a851a850a884a190a140a1a081))).map Grid.toRows)
private def box17503_9_gram845_run0 : Option (Grid 11) := box17503_9_gram845_run0Rows.map Grid.ofRows
private theorem box17503_9_gram845_run0_eq : (box17503_9_gram843_right.bind (run row17503Orientation.signs 8 0x312021a9927632949384918442a14381a2517251a9418490213032104298329491a2905292a142a1a2514251502121a04298927682a592a1a251725121a0954375a154a193814381a251a94121a091a851a850a884a190a140a1a081)) = box17503_9_gram845_run0 := by decide +kernel

private def box17503_9_gram845_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram845_run0.bind (run row17503Orientation.signs 8 0x312021a9927632949384918442a14381a2517251a9418490213032104298329491a2905292a142a1a2514251502121a04298927682a592a1a251725121a0954375a154a193814381a251a941))).map Grid.toRows)
private def box17503_9_gram845_run8 : Option (Grid 11) := box17503_9_gram845_run8Rows.map Grid.ofRows
private theorem box17503_9_gram845_run8_eq : (box17503_9_gram845_run0.bind (run row17503Orientation.signs 8 0x312021a9927632949384918442a14381a2517251a9418490213032104298329491a2905292a142a1a2514251502121a04298927682a592a1a251725121a0954375a154a193814381a251a941)) = box17503_9_gram845_run8 := by decide +kernel

private def box17503_9_gram845_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram845_run8.bind (run row17503Orientation.signs 8 0x312021a9927632949384918442a14381a2517251a9418490213032104298329491a2905292a142a1a2514251502121a04298927682a592a1a2517251))).map Grid.toRows)
private def box17503_9_gram845_run16 : Option (Grid 11) := box17503_9_gram845_run16Rows.map Grid.ofRows
private theorem box17503_9_gram845_run16_eq : (box17503_9_gram845_run8.bind (run row17503Orientation.signs 8 0x312021a9927632949384918442a14381a2517251a9418490213032104298329491a2905292a142a1a2514251502121a04298927682a592a1a2517251)) = box17503_9_gram845_run16 := by decide +kernel

private def box17503_9_gram845_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram845_run16.bind (run row17503Orientation.signs 8 0x312021a9927632949384918442a14381a2517251a9418490213032104298329491a2905292a142a1a2514251))).map Grid.toRows)
private def box17503_9_gram845_run24 : Option (Grid 11) := box17503_9_gram845_run24Rows.map Grid.ofRows
private theorem box17503_9_gram845_run24_eq : (box17503_9_gram845_run16.bind (run row17503Orientation.signs 8 0x312021a9927632949384918442a14381a2517251a9418490213032104298329491a2905292a142a1a2514251)) = box17503_9_gram845_run24 := by decide +kernel

private def box17503_9_gram845_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram845_run24.bind (run row17503Orientation.signs 8 0x312021a9927632949384918442a14381a2517251a941849021303210))).map Grid.toRows)
private def box17503_9_gram845_run32 : Option (Grid 11) := box17503_9_gram845_run32Rows.map Grid.ofRows
private theorem box17503_9_gram845_run32_eq : (box17503_9_gram845_run24.bind (run row17503Orientation.signs 8 0x312021a9927632949384918442a14381a2517251a941849021303210)) = box17503_9_gram845_run32 := by decide +kernel

private def box17503_9_gram845_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram845_run32.bind (run row17503Orientation.signs 6 0x312021a99276329493849184))).map Grid.toRows)
private def box17503_9_gram845_run40 : Option (Grid 11) := box17503_9_gram845_run40Rows.map Grid.ofRows
private theorem box17503_9_gram845_run40_eq : (box17503_9_gram845_run32.bind (run row17503Orientation.signs 6 0x312021a99276329493849184)) = box17503_9_gram845_run40 := by decide +kernel

private theorem box17503_9_gram845_run : box17503_9_gram843_right.bind (run row17503Orientation.signs 46 0x312021a9927632949384918442a14381a2517251a9418490213032104298329491a2905292a142a1a2514251502121a04298927682a592a1a251725121a0954375a154a193814381a251a94121a091a851a850a884a190a140a1a081) = box17503_9_gram845_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x312021a9927632949384918442a14381a2517251a9418490213032104298329491a2905292a142a1a2514251502121a04298927682a592a1a251725121a0954375a154a193814381a251a94121a091a851a850a884a190a140a1a081 box17503_9_gram845_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x312021a9927632949384918442a14381a2517251a9418490213032104298329491a2905292a142a1a2514251502121a04298927682a592a1a251725121a0954375a154a193814381a251a941 box17503_9_gram845_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x312021a9927632949384918442a14381a2517251a9418490213032104298329491a2905292a142a1a2514251502121a04298927682a592a1a2517251 box17503_9_gram845_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x312021a9927632949384918442a14381a2517251a9418490213032104298329491a2905292a142a1a2514251 box17503_9_gram845_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x312021a9927632949384918442a14381a2517251a941849021303210 box17503_9_gram845_run32_eq (box17503_9_gram845_run40_eq)))))

def box17503_9_gram845 : Tree 11 := .close 46 0x312021a9927632949384918442a14381a2517251a9418490213032104298329491a2905292a142a1a2514251502121a04298927682a592a1a251725121a0954375a154a193814381a251a94121a091a851a850a884a190a140a1a081
private theorem box17503_9_gram845_checked : box17503_9_gram845.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram843_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram845_run (by decide +kernel)

def box17503_9_gram843 : Tree 11 := .split 12 0xa251a041403151a851989543438153a884a1a38193818031 8 10 (-104210123774790) box17503_9_gram844 box17503_9_gram845
private theorem box17503_9_gram843_checked : box17503_9_gram843.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram842_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram843_run box17503_9_gram843_left_eq box17503_9_gram843_right_eq box17503_9_gram844_checked box17503_9_gram845_checked

private def box17503_9_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram842_right.bind (run row17503Orientation.signs 8 0xa251a341a04140315198954374a154a193814381745153a891a851a884a1a381a08184318031))).map Grid.toRows)
private def box17503_9_gram846_run0 : Option (Grid 11) := box17503_9_gram846_run0Rows.map Grid.ofRows
private theorem box17503_9_gram846_run0_eq : (box17503_9_gram842_right.bind (run row17503Orientation.signs 8 0xa251a341a04140315198954374a154a193814381745153a891a851a884a1a381a08184318031)) = box17503_9_gram846_run0 := by decide +kernel

private def box17503_9_gram846_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram846_run0.bind (run row17503Orientation.signs 8 0xa251a341a04140315198954374a154a1938143817451))).map Grid.toRows)
private def box17503_9_gram846_run8 : Option (Grid 11) := box17503_9_gram846_run8Rows.map Grid.ofRows
private theorem box17503_9_gram846_run8_eq : (box17503_9_gram846_run0.bind (run row17503Orientation.signs 8 0xa251a341a04140315198954374a154a1938143817451)) = box17503_9_gram846_run8 := by decide +kernel

private def box17503_9_gram846_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram846_run8.bind (run row17503Orientation.signs 3 0xa251a341a041))).map Grid.toRows)
private def box17503_9_gram846_run16 : Option (Grid 11) := box17503_9_gram846_run16Rows.map Grid.ofRows
private theorem box17503_9_gram846_run16_eq : (box17503_9_gram846_run8.bind (run row17503Orientation.signs 3 0xa251a341a041)) = box17503_9_gram846_run16 := by decide +kernel

private theorem box17503_9_gram846_run : box17503_9_gram842_right.bind (run row17503Orientation.signs 19 0xa251a341a04140315198954374a154a193814381745153a891a851a884a1a381a08184318031) = box17503_9_gram846_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa251a341a04140315198954374a154a193814381745153a891a851a884a1a381a08184318031 box17503_9_gram846_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa251a341a04140315198954374a154a1938143817451 box17503_9_gram846_run8_eq (box17503_9_gram846_run16_eq))

private def box17503_9_gram846_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram846_run16 0 0 8 10 (-104210123774790) false).map Grid.toRows)
private def box17503_9_gram846_left : Option (Grid 11) := box17503_9_gram846_leftRows.map Grid.ofRows
private theorem box17503_9_gram846_left_eq : splitChild? row17503Orientation.signs box17503_9_gram846_run16 0 0 8 10 (-104210123774790) false = box17503_9_gram846_left := by decide +kernel

private def box17503_9_gram846_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram846_run16 0 0 8 10 (-104210123774790) true).map Grid.toRows)
private def box17503_9_gram846_right : Option (Grid 11) := box17503_9_gram846_rightRows.map Grid.ofRows
private theorem box17503_9_gram846_right_eq : splitChild? row17503Orientation.signs box17503_9_gram846_run16 0 0 8 10 (-104210123774790) true = box17503_9_gram846_right := by decide +kernel

private def box17503_9_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram846_left.bind (run row17503Orientation.signs 8 0x842082a992764276a2857251823121303210729692a1a25132512130321032a8a285824321a0428032104296a2858254924321a04280321053a842968295425392a142a1a2514251a341a041403121a0321064a995a875a154a193814381a251a94121a0a21053a891a851a884a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_9_gram847_run0 : Option (Grid 11) := box17503_9_gram847_run0Rows.map Grid.ofRows
private theorem box17503_9_gram847_run0_eq : (box17503_9_gram846_left.bind (run row17503Orientation.signs 8 0x842082a992764276a2857251823121303210729692a1a25132512130321032a8a285824321a0428032104296a2858254924321a04280321053a842968295425392a142a1a2514251a341a041403121a0321064a995a875a154a193814381a251a94121a0a21053a891a851a884a140a1a381a081a25121a0)) = box17503_9_gram847_run0 := by decide +kernel

private def box17503_9_gram847_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram847_run0.bind (run row17503Orientation.signs 8 0x842082a992764276a2857251823121303210729692a1a25132512130321032a8a285824321a0428032104296a2858254924321a04280321053a842968295425392a142a1a2514251a341a041403121a0321064a995a875a154a193814381a251a94121a0a21053a8))).map Grid.toRows)
private def box17503_9_gram847_run8 : Option (Grid 11) := box17503_9_gram847_run8Rows.map Grid.ofRows
private theorem box17503_9_gram847_run8_eq : (box17503_9_gram847_run0.bind (run row17503Orientation.signs 8 0x842082a992764276a2857251823121303210729692a1a25132512130321032a8a285824321a0428032104296a2858254924321a04280321053a842968295425392a142a1a2514251a341a041403121a0321064a995a875a154a193814381a251a94121a0a21053a8)) = box17503_9_gram847_run8 := by decide +kernel

private def box17503_9_gram847_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram847_run8.bind (run row17503Orientation.signs 8 0x842082a992764276a2857251823121303210729692a1a25132512130321032a8a285824321a0428032104296a2858254924321a04280321053a842968295425392a142a1a2514251a341a041403121a0321064a995a875a1))).map Grid.toRows)
private def box17503_9_gram847_run16 : Option (Grid 11) := box17503_9_gram847_run16Rows.map Grid.ofRows
private theorem box17503_9_gram847_run16_eq : (box17503_9_gram847_run8.bind (run row17503Orientation.signs 8 0x842082a992764276a2857251823121303210729692a1a25132512130321032a8a285824321a0428032104296a2858254924321a04280321053a842968295425392a142a1a2514251a341a041403121a0321064a995a875a1)) = box17503_9_gram847_run16 := by decide +kernel

private def box17503_9_gram847_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram847_run16.bind (run row17503Orientation.signs 8 0x842082a992764276a2857251823121303210729692a1a25132512130321032a8a285824321a0428032104296a2858254924321a04280321053a842968295425392a142a1a2514251))).map Grid.toRows)
private def box17503_9_gram847_run24 : Option (Grid 11) := box17503_9_gram847_run24Rows.map Grid.ofRows
private theorem box17503_9_gram847_run24_eq : (box17503_9_gram847_run16.bind (run row17503Orientation.signs 8 0x842082a992764276a2857251823121303210729692a1a25132512130321032a8a285824321a0428032104296a2858254924321a04280321053a842968295425392a142a1a2514251)) = box17503_9_gram847_run24 := by decide +kernel

private def box17503_9_gram847_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram847_run24.bind (run row17503Orientation.signs 8 0x842082a992764276a2857251823121303210729692a1a25132512130321032a8a285824321a0428032104296a2858254924321a042803210))).map Grid.toRows)
private def box17503_9_gram847_run32 : Option (Grid 11) := box17503_9_gram847_run32Rows.map Grid.ofRows
private theorem box17503_9_gram847_run32_eq : (box17503_9_gram847_run24.bind (run row17503Orientation.signs 8 0x842082a992764276a2857251823121303210729692a1a25132512130321032a8a285824321a0428032104296a2858254924321a042803210)) = box17503_9_gram847_run32 := by decide +kernel

private def box17503_9_gram847_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram847_run32.bind (run row17503Orientation.signs 8 0x842082a992764276a2857251823121303210729692a1a25132512130321032a8a285824321a04280))).map Grid.toRows)
private def box17503_9_gram847_run40 : Option (Grid 11) := box17503_9_gram847_run40Rows.map Grid.ofRows
private theorem box17503_9_gram847_run40_eq : (box17503_9_gram847_run32.bind (run row17503Orientation.signs 8 0x842082a992764276a2857251823121303210729692a1a25132512130321032a8a285824321a04280)) = box17503_9_gram847_run40 := by decide +kernel

private def box17503_9_gram847_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram847_run40.bind (run row17503Orientation.signs 8 0x842082a992764276a2857251823121303210729692a1a251))).map Grid.toRows)
private def box17503_9_gram847_run48 : Option (Grid 11) := box17503_9_gram847_run48Rows.map Grid.ofRows
private theorem box17503_9_gram847_run48_eq : (box17503_9_gram847_run40.bind (run row17503Orientation.signs 8 0x842082a992764276a2857251823121303210729692a1a251)) = box17503_9_gram847_run48 := by decide +kernel

private def box17503_9_gram847_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram847_run48.bind (run row17503Orientation.signs 4 0x842082a992764276))).map Grid.toRows)
private def box17503_9_gram847_run56 : Option (Grid 11) := box17503_9_gram847_run56Rows.map Grid.ofRows
private theorem box17503_9_gram847_run56_eq : (box17503_9_gram847_run48.bind (run row17503Orientation.signs 4 0x842082a992764276)) = box17503_9_gram847_run56 := by decide +kernel

private theorem box17503_9_gram847_run : box17503_9_gram846_left.bind (run row17503Orientation.signs 60 0x842082a992764276a2857251823121303210729692a1a25132512130321032a8a285824321a0428032104296a2858254924321a04280321053a842968295425392a142a1a2514251a341a041403121a0321064a995a875a154a193814381a251a94121a0a21053a891a851a884a140a1a381a081a25121a0) = box17503_9_gram847_run56 :=
  run_from_eq row17503Orientation.signs 8 52 0x842082a992764276a2857251823121303210729692a1a25132512130321032a8a285824321a0428032104296a2858254924321a04280321053a842968295425392a142a1a2514251a341a041403121a0321064a995a875a154a193814381a251a94121a0a21053a891a851a884a140a1a381a081a25121a0 box17503_9_gram847_run0_eq (run_from_eq row17503Orientation.signs 8 44 0x842082a992764276a2857251823121303210729692a1a25132512130321032a8a285824321a0428032104296a2858254924321a04280321053a842968295425392a142a1a2514251a341a041403121a0321064a995a875a154a193814381a251a94121a0a21053a8 box17503_9_gram847_run8_eq (run_from_eq row17503Orientation.signs 8 36 0x842082a992764276a2857251823121303210729692a1a25132512130321032a8a285824321a0428032104296a2858254924321a04280321053a842968295425392a142a1a2514251a341a041403121a0321064a995a875a1 box17503_9_gram847_run16_eq (run_from_eq row17503Orientation.signs 8 28 0x842082a992764276a2857251823121303210729692a1a25132512130321032a8a285824321a0428032104296a2858254924321a04280321053a842968295425392a142a1a2514251 box17503_9_gram847_run24_eq (run_from_eq row17503Orientation.signs 8 20 0x842082a992764276a2857251823121303210729692a1a25132512130321032a8a285824321a0428032104296a2858254924321a042803210 box17503_9_gram847_run32_eq (run_from_eq row17503Orientation.signs 8 12 0x842082a992764276a2857251823121303210729692a1a25132512130321032a8a285824321a04280 box17503_9_gram847_run40_eq (run_from_eq row17503Orientation.signs 8 4 0x842082a992764276a2857251823121303210729692a1a251 box17503_9_gram847_run48_eq (box17503_9_gram847_run56_eq)))))))

def box17503_9_gram847 : Tree 11 := .close 60 0x842082a992764276a2857251823121303210729692a1a25132512130321032a8a285824321a0428032104296a2858254924321a04280321053a842968295425392a142a1a2514251a341a041403121a0321064a995a875a154a193814381a251a94121a0a21053a891a851a884a140a1a381a081a25121a0
private theorem box17503_9_gram847_checked : box17503_9_gram847.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram846_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram847_run (by decide +kernel)

private def box17503_9_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram846_right.bind (run row17503Orientation.signs 7 0xa25121a03210a25121a091a851a8))).map Grid.toRows)
private def box17503_9_gram848_run0 : Option (Grid 11) := box17503_9_gram848_run0Rows.map Grid.ofRows
private theorem box17503_9_gram848_run0_eq : (box17503_9_gram846_right.bind (run row17503Orientation.signs 7 0xa25121a03210a25121a091a851a8)) = box17503_9_gram848_run0 := by decide +kernel

private theorem box17503_9_gram848_run : box17503_9_gram846_right.bind (run row17503Orientation.signs 7 0xa25121a03210a25121a091a851a8) = box17503_9_gram848_run0 :=
  box17503_9_gram848_run0_eq

private def box17503_9_gram848_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram848_run0 0 0 1 10 (104210123774788) false).map Grid.toRows)
private def box17503_9_gram848_left : Option (Grid 11) := box17503_9_gram848_leftRows.map Grid.ofRows
private theorem box17503_9_gram848_left_eq : splitChild? row17503Orientation.signs box17503_9_gram848_run0 0 0 1 10 (104210123774788) false = box17503_9_gram848_left := by decide +kernel

private def box17503_9_gram848_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram848_run0 0 0 1 10 (104210123774788) true).map Grid.toRows)
private def box17503_9_gram848_right : Option (Grid 11) := box17503_9_gram848_rightRows.map Grid.ofRows
private theorem box17503_9_gram848_right_eq : splitChild? row17503Orientation.signs box17503_9_gram848_run0 0 0 1 10 (104210123774788) true = box17503_9_gram848_right := by decide +kernel

private def box17503_9_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram848_left.bind (run row17503Orientation.signs 8 0x217661946453659263729172976292a1a2517251213032107296927675a154a192a1a2517251325121a053a851a897a175a1a381a251a941a04121a0))).map Grid.toRows)
private def box17503_9_gram849_run0 : Option (Grid 11) := box17503_9_gram849_run0Rows.map Grid.ofRows
private theorem box17503_9_gram849_run0_eq : (box17503_9_gram848_left.bind (run row17503Orientation.signs 8 0x217661946453659263729172976292a1a2517251213032107296927675a154a192a1a2517251325121a053a851a897a175a1a381a251a941a04121a0)) = box17503_9_gram849_run0 := by decide +kernel

private def box17503_9_gram849_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram849_run0.bind (run row17503Orientation.signs 8 0x217661946453659263729172976292a1a2517251213032107296927675a154a192a1a2517251325121a053a8))).map Grid.toRows)
private def box17503_9_gram849_run8 : Option (Grid 11) := box17503_9_gram849_run8Rows.map Grid.ofRows
private theorem box17503_9_gram849_run8_eq : (box17503_9_gram849_run0.bind (run row17503Orientation.signs 8 0x217661946453659263729172976292a1a2517251213032107296927675a154a192a1a2517251325121a053a8)) = box17503_9_gram849_run8 := by decide +kernel

private def box17503_9_gram849_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram849_run8.bind (run row17503Orientation.signs 8 0x217661946453659263729172976292a1a25172512130321072969276))).map Grid.toRows)
private def box17503_9_gram849_run16 : Option (Grid 11) := box17503_9_gram849_run16Rows.map Grid.ofRows
private theorem box17503_9_gram849_run16_eq : (box17503_9_gram849_run8.bind (run row17503Orientation.signs 8 0x217661946453659263729172976292a1a25172512130321072969276)) = box17503_9_gram849_run16 := by decide +kernel

private def box17503_9_gram849_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram849_run16.bind (run row17503Orientation.signs 6 0x217661946453659263729172))).map Grid.toRows)
private def box17503_9_gram849_run24 : Option (Grid 11) := box17503_9_gram849_run24Rows.map Grid.ofRows
private theorem box17503_9_gram849_run24_eq : (box17503_9_gram849_run16.bind (run row17503Orientation.signs 6 0x217661946453659263729172)) = box17503_9_gram849_run24 := by decide +kernel

private theorem box17503_9_gram849_run : box17503_9_gram848_left.bind (run row17503Orientation.signs 30 0x217661946453659263729172976292a1a2517251213032107296927675a154a192a1a2517251325121a053a851a897a175a1a381a251a941a04121a0) = box17503_9_gram849_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x217661946453659263729172976292a1a2517251213032107296927675a154a192a1a2517251325121a053a851a897a175a1a381a251a941a04121a0 box17503_9_gram849_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x217661946453659263729172976292a1a2517251213032107296927675a154a192a1a2517251325121a053a8 box17503_9_gram849_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x217661946453659263729172976292a1a25172512130321072969276 box17503_9_gram849_run16_eq (box17503_9_gram849_run24_eq)))

def box17503_9_gram849 : Tree 11 := .close 30 0x217661946453659263729172976292a1a2517251213032107296927675a154a192a1a2517251325121a053a851a897a175a1a381a251a941a04121a0
private theorem box17503_9_gram849_checked : box17503_9_gram849.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram848_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram849_run (by decide +kernel)

private def box17503_9_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram848_right.bind (run row17503Orientation.signs 8 0x107670a5a085619460547093976264526152905260529142a042504292a142a165717261a2517251a24140317521652121306120321093a832a87296927642768295a2856194924382435043605275a143517251a341403142802130321064a995a832a85198729682a582954253504397a175a154a192a142a193814351a2514251a94121a0a210421095a853a891a851a8519891a484a154a170a140a1a381a081a941))).map Grid.toRows)
private def box17503_9_gram850_run0 : Option (Grid 11) := box17503_9_gram850_run0Rows.map Grid.ofRows
private theorem box17503_9_gram850_run0_eq : (box17503_9_gram848_right.bind (run row17503Orientation.signs 8 0x107670a5a085619460547093976264526152905260529142a042504292a142a165717261a2517251a24140317521652121306120321093a832a87296927642768295a2856194924382435043605275a143517251a341403142802130321064a995a832a85198729682a582954253504397a175a154a192a142a193814351a2514251a94121a0a210421095a853a891a851a8519891a484a154a170a140a1a381a081a941)) = box17503_9_gram850_run0 := by decide +kernel

private def box17503_9_gram850_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram850_run0.bind (run row17503Orientation.signs 8 0x107670a5a085619460547093976264526152905260529142a042504292a142a165717261a2517251a24140317521652121306120321093a832a87296927642768295a2856194924382435043605275a143517251a341403142802130321064a995a832a85198729682a582954253504397a175a154a192a142a193814351a2514251a94121a0a210421095a853a891a851a85198))).map Grid.toRows)
private def box17503_9_gram850_run8 : Option (Grid 11) := box17503_9_gram850_run8Rows.map Grid.ofRows
private theorem box17503_9_gram850_run8_eq : (box17503_9_gram850_run0.bind (run row17503Orientation.signs 8 0x107670a5a085619460547093976264526152905260529142a042504292a142a165717261a2517251a24140317521652121306120321093a832a87296927642768295a2856194924382435043605275a143517251a341403142802130321064a995a832a85198729682a582954253504397a175a154a192a142a193814351a2514251a94121a0a210421095a853a891a851a85198)) = box17503_9_gram850_run8 := by decide +kernel

private def box17503_9_gram850_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram850_run8.bind (run row17503Orientation.signs 8 0x107670a5a085619460547093976264526152905260529142a042504292a142a165717261a2517251a24140317521652121306120321093a832a87296927642768295a2856194924382435043605275a143517251a341403142802130321064a995a832a85198729682a582954253504397a175a154a192a142a193814351a2514251a941))).map Grid.toRows)
private def box17503_9_gram850_run16 : Option (Grid 11) := box17503_9_gram850_run16Rows.map Grid.ofRows
private theorem box17503_9_gram850_run16_eq : (box17503_9_gram850_run8.bind (run row17503Orientation.signs 8 0x107670a5a085619460547093976264526152905260529142a042504292a142a165717261a2517251a24140317521652121306120321093a832a87296927642768295a2856194924382435043605275a143517251a341403142802130321064a995a832a85198729682a582954253504397a175a154a192a142a193814351a2514251a941)) = box17503_9_gram850_run16 := by decide +kernel

private def box17503_9_gram850_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram850_run16.bind (run row17503Orientation.signs 8 0x107670a5a085619460547093976264526152905260529142a042504292a142a165717261a2517251a24140317521652121306120321093a832a87296927642768295a2856194924382435043605275a143517251a341403142802130321064a995a832a85198729682a582954253504397a175a1))).map Grid.toRows)
private def box17503_9_gram850_run24 : Option (Grid 11) := box17503_9_gram850_run24Rows.map Grid.ofRows
private theorem box17503_9_gram850_run24_eq : (box17503_9_gram850_run16.bind (run row17503Orientation.signs 8 0x107670a5a085619460547093976264526152905260529142a042504292a142a165717261a2517251a24140317521652121306120321093a832a87296927642768295a2856194924382435043605275a143517251a341403142802130321064a995a832a85198729682a582954253504397a175a1)) = box17503_9_gram850_run24 := by decide +kernel

private def box17503_9_gram850_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram850_run24.bind (run row17503Orientation.signs 8 0x107670a5a085619460547093976264526152905260529142a042504292a142a165717261a2517251a24140317521652121306120321093a832a87296927642768295a2856194924382435043605275a143517251a341403142802130321064a995a832a8))).map Grid.toRows)
private def box17503_9_gram850_run32 : Option (Grid 11) := box17503_9_gram850_run32Rows.map Grid.ofRows
private theorem box17503_9_gram850_run32_eq : (box17503_9_gram850_run24.bind (run row17503Orientation.signs 8 0x107670a5a085619460547093976264526152905260529142a042504292a142a165717261a2517251a24140317521652121306120321093a832a87296927642768295a2856194924382435043605275a143517251a341403142802130321064a995a832a8)) = box17503_9_gram850_run32 := by decide +kernel

private def box17503_9_gram850_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram850_run32.bind (run row17503Orientation.signs 8 0x107670a5a085619460547093976264526152905260529142a042504292a142a165717261a2517251a24140317521652121306120321093a832a87296927642768295a2856194924382435043605275a143517251))).map Grid.toRows)
private def box17503_9_gram850_run40 : Option (Grid 11) := box17503_9_gram850_run40Rows.map Grid.ofRows
private theorem box17503_9_gram850_run40_eq : (box17503_9_gram850_run32.bind (run row17503Orientation.signs 8 0x107670a5a085619460547093976264526152905260529142a042504292a142a165717261a2517251a24140317521652121306120321093a832a87296927642768295a2856194924382435043605275a143517251)) = box17503_9_gram850_run40 := by decide +kernel

private def box17503_9_gram850_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram850_run40.bind (run row17503Orientation.signs 8 0x107670a5a085619460547093976264526152905260529142a042504292a142a165717261a2517251a24140317521652121306120321093a832a87296927642768295a285))).map Grid.toRows)
private def box17503_9_gram850_run48 : Option (Grid 11) := box17503_9_gram850_run48Rows.map Grid.ofRows
private theorem box17503_9_gram850_run48_eq : (box17503_9_gram850_run40.bind (run row17503Orientation.signs 8 0x107670a5a085619460547093976264526152905260529142a042504292a142a165717261a2517251a24140317521652121306120321093a832a87296927642768295a285)) = box17503_9_gram850_run48 := by decide +kernel

private def box17503_9_gram850_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram850_run48.bind (run row17503Orientation.signs 8 0x107670a5a085619460547093976264526152905260529142a042504292a142a165717261a2517251a24140317521652121306120))).map Grid.toRows)
private def box17503_9_gram850_run56 : Option (Grid 11) := box17503_9_gram850_run56Rows.map Grid.ofRows
private theorem box17503_9_gram850_run56_eq : (box17503_9_gram850_run48.bind (run row17503Orientation.signs 8 0x107670a5a085619460547093976264526152905260529142a042504292a142a165717261a2517251a24140317521652121306120)) = box17503_9_gram850_run56 := by decide +kernel

private def box17503_9_gram850_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram850_run56.bind (run row17503Orientation.signs 8 0x107670a5a085619460547093976264526152905260529142a042504292a142a165717261))).map Grid.toRows)
private def box17503_9_gram850_run64 : Option (Grid 11) := box17503_9_gram850_run64Rows.map Grid.ofRows
private theorem box17503_9_gram850_run64_eq : (box17503_9_gram850_run56.bind (run row17503Orientation.signs 8 0x107670a5a085619460547093976264526152905260529142a042504292a142a165717261)) = box17503_9_gram850_run64 := by decide +kernel

private def box17503_9_gram850_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram850_run64.bind (run row17503Orientation.signs 8 0x107670a5a0856194605470939762645261529052))).map Grid.toRows)
private def box17503_9_gram850_run72 : Option (Grid 11) := box17503_9_gram850_run72Rows.map Grid.ofRows
private theorem box17503_9_gram850_run72_eq : (box17503_9_gram850_run64.bind (run row17503Orientation.signs 8 0x107670a5a0856194605470939762645261529052)) = box17503_9_gram850_run72 := by decide +kernel

private def box17503_9_gram850_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram850_run72.bind (run row17503Orientation.signs 2 0x107670a5))).map Grid.toRows)
private def box17503_9_gram850_run80 : Option (Grid 11) := box17503_9_gram850_run80Rows.map Grid.ofRows
private theorem box17503_9_gram850_run80_eq : (box17503_9_gram850_run72.bind (run row17503Orientation.signs 2 0x107670a5)) = box17503_9_gram850_run80 := by decide +kernel

private theorem box17503_9_gram850_run : box17503_9_gram848_right.bind (run row17503Orientation.signs 82 0x107670a5a085619460547093976264526152905260529142a042504292a142a165717261a2517251a24140317521652121306120321093a832a87296927642768295a2856194924382435043605275a143517251a341403142802130321064a995a832a85198729682a582954253504397a175a154a192a142a193814351a2514251a94121a0a210421095a853a891a851a8519891a484a154a170a140a1a381a081a941) = box17503_9_gram850_run80 :=
  run_from_eq row17503Orientation.signs 8 74 0x107670a5a085619460547093976264526152905260529142a042504292a142a165717261a2517251a24140317521652121306120321093a832a87296927642768295a2856194924382435043605275a143517251a341403142802130321064a995a832a85198729682a582954253504397a175a154a192a142a193814351a2514251a94121a0a210421095a853a891a851a8519891a484a154a170a140a1a381a081a941 box17503_9_gram850_run0_eq (run_from_eq row17503Orientation.signs 8 66 0x107670a5a085619460547093976264526152905260529142a042504292a142a165717261a2517251a24140317521652121306120321093a832a87296927642768295a2856194924382435043605275a143517251a341403142802130321064a995a832a85198729682a582954253504397a175a154a192a142a193814351a2514251a94121a0a210421095a853a891a851a85198 box17503_9_gram850_run8_eq (run_from_eq row17503Orientation.signs 8 58 0x107670a5a085619460547093976264526152905260529142a042504292a142a165717261a2517251a24140317521652121306120321093a832a87296927642768295a2856194924382435043605275a143517251a341403142802130321064a995a832a85198729682a582954253504397a175a154a192a142a193814351a2514251a941 box17503_9_gram850_run16_eq (run_from_eq row17503Orientation.signs 8 50 0x107670a5a085619460547093976264526152905260529142a042504292a142a165717261a2517251a24140317521652121306120321093a832a87296927642768295a2856194924382435043605275a143517251a341403142802130321064a995a832a85198729682a582954253504397a175a1 box17503_9_gram850_run24_eq (run_from_eq row17503Orientation.signs 8 42 0x107670a5a085619460547093976264526152905260529142a042504292a142a165717261a2517251a24140317521652121306120321093a832a87296927642768295a2856194924382435043605275a143517251a341403142802130321064a995a832a8 box17503_9_gram850_run32_eq (run_from_eq row17503Orientation.signs 8 34 0x107670a5a085619460547093976264526152905260529142a042504292a142a165717261a2517251a24140317521652121306120321093a832a87296927642768295a2856194924382435043605275a143517251 box17503_9_gram850_run40_eq (run_from_eq row17503Orientation.signs 8 26 0x107670a5a085619460547093976264526152905260529142a042504292a142a165717261a2517251a24140317521652121306120321093a832a87296927642768295a285 box17503_9_gram850_run48_eq (run_from_eq row17503Orientation.signs 8 18 0x107670a5a085619460547093976264526152905260529142a042504292a142a165717261a2517251a24140317521652121306120 box17503_9_gram850_run56_eq (run_from_eq row17503Orientation.signs 8 10 0x107670a5a085619460547093976264526152905260529142a042504292a142a165717261 box17503_9_gram850_run64_eq (run_from_eq row17503Orientation.signs 8 2 0x107670a5a0856194605470939762645261529052 box17503_9_gram850_run72_eq (box17503_9_gram850_run80_eq))))))))))

def box17503_9_gram850 : Tree 11 := .close 82 0x107670a5a085619460547093976264526152905260529142a042504292a142a165717261a2517251a24140317521652121306120321093a832a87296927642768295a2856194924382435043605275a143517251a341403142802130321064a995a832a85198729682a582954253504397a175a154a192a142a193814351a2514251a94121a0a210421095a853a891a851a8519891a484a154a170a140a1a381a081a941
private theorem box17503_9_gram850_checked : box17503_9_gram850.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram848_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram850_run (by decide +kernel)

def box17503_9_gram848 : Tree 11 := .split 7 0xa25121a03210a25121a091a851a8 1 10 (104210123774788) box17503_9_gram849 box17503_9_gram850
private theorem box17503_9_gram848_checked : box17503_9_gram848.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram846_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram848_run box17503_9_gram848_left_eq box17503_9_gram848_right_eq box17503_9_gram849_checked box17503_9_gram850_checked

def box17503_9_gram846 : Tree 11 := .split 19 0xa251a341a04140315198954374a154a193814381745153a891a851a884a1a381a08184318031 8 10 (-104210123774790) box17503_9_gram847 box17503_9_gram848
private theorem box17503_9_gram846_checked : box17503_9_gram846.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram842_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram846_run box17503_9_gram846_left_eq box17503_9_gram846_right_eq box17503_9_gram847_checked box17503_9_gram848_checked

def box17503_9_gram842 : Tree 11 := .split 2 0x54a151a8 1 8 (186321595754437) box17503_9_gram843 box17503_9_gram846
private theorem box17503_9_gram842_checked : box17503_9_gram842.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram836_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram842_run box17503_9_gram842_left_eq box17503_9_gram842_right_eq box17503_9_gram843_checked box17503_9_gram846_checked

def box17503_9_gram836 : Tree 11 := .split 3 0x97a175a1a941 8 10 (-110497207829158) box17503_9_gram837 box17503_9_gram842
private theorem box17503_9_gram836_checked : box17503_9_gram836.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram835_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram836_run box17503_9_gram836_left_eq box17503_9_gram836_right_eq box17503_9_gram837_checked box17503_9_gram842_checked

private def box17503_9_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram835_right.bind (run row17503Orientation.signs 8 0x53a85198954354a193814381a31053a891a851a891a451a484a1a081a371))).map Grid.toRows)
private def box17503_9_gram851_run0 : Option (Grid 11) := box17503_9_gram851_run0Rows.map Grid.ofRows
private theorem box17503_9_gram851_run0_eq : (box17503_9_gram835_right.bind (run row17503Orientation.signs 8 0x53a85198954354a193814381a31053a891a851a891a451a484a1a081a371)) = box17503_9_gram851_run0 := by decide +kernel

private def box17503_9_gram851_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram851_run0.bind (run row17503Orientation.signs 7 0x53a85198954354a193814381a310))).map Grid.toRows)
private def box17503_9_gram851_run8 : Option (Grid 11) := box17503_9_gram851_run8Rows.map Grid.ofRows
private theorem box17503_9_gram851_run8_eq : (box17503_9_gram851_run0.bind (run row17503Orientation.signs 7 0x53a85198954354a193814381a310)) = box17503_9_gram851_run8 := by decide +kernel

private theorem box17503_9_gram851_run : box17503_9_gram835_right.bind (run row17503Orientation.signs 15 0x53a85198954354a193814381a31053a891a851a891a451a484a1a081a371) = box17503_9_gram851_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x53a85198954354a193814381a31053a891a851a891a451a484a1a081a371 box17503_9_gram851_run0_eq (box17503_9_gram851_run8_eq)

private def box17503_9_gram851_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram851_run8 0 0 8 10 (-110497207829158) false).map Grid.toRows)
private def box17503_9_gram851_left : Option (Grid 11) := box17503_9_gram851_leftRows.map Grid.ofRows
private theorem box17503_9_gram851_left_eq : splitChild? row17503Orientation.signs box17503_9_gram851_run8 0 0 8 10 (-110497207829158) false = box17503_9_gram851_left := by decide +kernel

private def box17503_9_gram851_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram851_run8 0 0 8 10 (-110497207829158) true).map Grid.toRows)
private def box17503_9_gram851_right : Option (Grid 11) := box17503_9_gram851_rightRows.map Grid.ofRows
private theorem box17503_9_gram851_right_eq : splitChild? row17503Orientation.signs box17503_9_gram851_run8 0 0 8 10 (-110497207829158) true = box17503_9_gram851_right := by decide +kernel

private def box17503_9_gram852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram851_left.bind (run row17503Orientation.signs 6 0x619464a995a890a1a94191a8))).map Grid.toRows)
private def box17503_9_gram852_run0 : Option (Grid 11) := box17503_9_gram852_run0Rows.map Grid.ofRows
private theorem box17503_9_gram852_run0_eq : (box17503_9_gram851_left.bind (run row17503Orientation.signs 6 0x619464a995a890a1a94191a8)) = box17503_9_gram852_run0 := by decide +kernel

private theorem box17503_9_gram852_run : box17503_9_gram851_left.bind (run row17503Orientation.signs 6 0x619464a995a890a1a94191a8) = box17503_9_gram852_run0 :=
  box17503_9_gram852_run0_eq

private def box17503_9_gram852_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram852_run0 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram852_left : Option (Grid 11) := box17503_9_gram852_leftRows.map Grid.ofRows
private theorem box17503_9_gram852_left_eq : splitChild? row17503Orientation.signs box17503_9_gram852_run0 0 0 1 8 (186321595754437) false = box17503_9_gram852_left := by decide +kernel

private def box17503_9_gram852_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram852_run0 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram852_right : Option (Grid 11) := box17503_9_gram852_rightRows.map Grid.ofRows
private theorem box17503_9_gram852_right_eq : splitChild? row17503Orientation.signs box17503_9_gram852_run0 0 0 1 8 (186321595754437) true = box17503_9_gram852_right := by decide +kernel

private def box17503_9_gram853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram852_left.bind (run row17503Orientation.signs 8 0x80646052657140318690648061205098907660528671657161205043605297a175a154a143815031403153a865985198718387a184a170a140a1a3814381a08190818031))).map Grid.toRows)
private def box17503_9_gram853_run0 : Option (Grid 11) := box17503_9_gram853_run0Rows.map Grid.ofRows
private theorem box17503_9_gram853_run0_eq : (box17503_9_gram852_left.bind (run row17503Orientation.signs 8 0x80646052657140318690648061205098907660528671657161205043605297a175a154a143815031403153a865985198718387a184a170a140a1a3814381a08190818031)) = box17503_9_gram853_run0 := by decide +kernel

private def box17503_9_gram853_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram853_run0.bind (run row17503Orientation.signs 8 0x80646052657140318690648061205098907660528671657161205043605297a175a154a143815031403153a865985198718387a1))).map Grid.toRows)
private def box17503_9_gram853_run8 : Option (Grid 11) := box17503_9_gram853_run8Rows.map Grid.ofRows
private theorem box17503_9_gram853_run8_eq : (box17503_9_gram853_run0.bind (run row17503Orientation.signs 8 0x80646052657140318690648061205098907660528671657161205043605297a175a154a143815031403153a865985198718387a1)) = box17503_9_gram853_run8 := by decide +kernel

private def box17503_9_gram853_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram853_run8.bind (run row17503Orientation.signs 8 0x80646052657140318690648061205098907660528671657161205043605297a175a154a1))).map Grid.toRows)
private def box17503_9_gram853_run16 : Option (Grid 11) := box17503_9_gram853_run16Rows.map Grid.ofRows
private theorem box17503_9_gram853_run16_eq : (box17503_9_gram853_run8.bind (run row17503Orientation.signs 8 0x80646052657140318690648061205098907660528671657161205043605297a175a154a1)) = box17503_9_gram853_run16 := by decide +kernel

private def box17503_9_gram853_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram853_run16.bind (run row17503Orientation.signs 8 0x8064605265714031869064806120509890766052))).map Grid.toRows)
private def box17503_9_gram853_run24 : Option (Grid 11) := box17503_9_gram853_run24Rows.map Grid.ofRows
private theorem box17503_9_gram853_run24_eq : (box17503_9_gram853_run16.bind (run row17503Orientation.signs 8 0x8064605265714031869064806120509890766052)) = box17503_9_gram853_run24 := by decide +kernel

private def box17503_9_gram853_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram853_run24.bind (run row17503Orientation.signs 2 0x80646052))).map Grid.toRows)
private def box17503_9_gram853_run32 : Option (Grid 11) := box17503_9_gram853_run32Rows.map Grid.ofRows
private theorem box17503_9_gram853_run32_eq : (box17503_9_gram853_run24.bind (run row17503Orientation.signs 2 0x80646052)) = box17503_9_gram853_run32 := by decide +kernel

private theorem box17503_9_gram853_run : box17503_9_gram852_left.bind (run row17503Orientation.signs 34 0x80646052657140318690648061205098907660528671657161205043605297a175a154a143815031403153a865985198718387a184a170a140a1a3814381a08190818031) = box17503_9_gram853_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x80646052657140318690648061205098907660528671657161205043605297a175a154a143815031403153a865985198718387a184a170a140a1a3814381a08190818031 box17503_9_gram853_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x80646052657140318690648061205098907660528671657161205043605297a175a154a143815031403153a865985198718387a1 box17503_9_gram853_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x80646052657140318690648061205098907660528671657161205043605297a175a154a1 box17503_9_gram853_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x8064605265714031869064806120509890766052 box17503_9_gram853_run24_eq (box17503_9_gram853_run32_eq))))

def box17503_9_gram853 : Tree 11 := .close 34 0x80646052657140318690648061205098907660528671657161205043605297a175a154a143815031403153a865985198718387a184a170a140a1a3814381a08190818031
private theorem box17503_9_gram853_checked : box17503_9_gram853.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram852_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram853_run (by decide +kernel)

private def box17503_9_gram854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram852_right.bind (run row17503Orientation.signs 8 0x321021a932a8928682a5a251a94121a0a21091a8519886a787a1a381a081))).map Grid.toRows)
private def box17503_9_gram854_run0 : Option (Grid 11) := box17503_9_gram854_run0Rows.map Grid.ofRows
private theorem box17503_9_gram854_run0_eq : (box17503_9_gram852_right.bind (run row17503Orientation.signs 8 0x321021a932a8928682a5a251a94121a0a21091a8519886a787a1a381a081)) = box17503_9_gram854_run0 := by decide +kernel

private def box17503_9_gram854_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram854_run0.bind (run row17503Orientation.signs 7 0x321021a932a8928682a5a251a941))).map Grid.toRows)
private def box17503_9_gram854_run8 : Option (Grid 11) := box17503_9_gram854_run8Rows.map Grid.ofRows
private theorem box17503_9_gram854_run8_eq : (box17503_9_gram854_run0.bind (run row17503Orientation.signs 7 0x321021a932a8928682a5a251a941)) = box17503_9_gram854_run8 := by decide +kernel

private theorem box17503_9_gram854_run : box17503_9_gram852_right.bind (run row17503Orientation.signs 15 0x321021a932a8928682a5a251a94121a0a21091a8519886a787a1a381a081) = box17503_9_gram854_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x321021a932a8928682a5a251a94121a0a21091a8519886a787a1a381a081 box17503_9_gram854_run0_eq (box17503_9_gram854_run8_eq)

def box17503_9_gram854 : Tree 11 := .close 15 0x321021a932a8928682a5a251a94121a0a21091a8519886a787a1a381a081
private theorem box17503_9_gram854_checked : box17503_9_gram854.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram852_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram854_run (by decide +kernel)

def box17503_9_gram852 : Tree 11 := .split 6 0x619464a995a890a1a94191a8 1 8 (186321595754437) box17503_9_gram853 box17503_9_gram854
private theorem box17503_9_gram852_checked : box17503_9_gram852.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram851_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram852_run box17503_9_gram852_left_eq box17503_9_gram852_right_eq box17503_9_gram853_checked box17503_9_gram854_checked

private def box17503_9_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram851_right.bind (run row17503Orientation.signs 5 0x95a8a94191a8954354a1))).map Grid.toRows)
private def box17503_9_gram855_run0 : Option (Grid 11) := box17503_9_gram855_run0Rows.map Grid.ofRows
private theorem box17503_9_gram855_run0_eq : (box17503_9_gram851_right.bind (run row17503Orientation.signs 5 0x95a8a94191a8954354a1)) = box17503_9_gram855_run0 := by decide +kernel

private theorem box17503_9_gram855_run : box17503_9_gram851_right.bind (run row17503Orientation.signs 5 0x95a8a94191a8954354a1) = box17503_9_gram855_run0 :=
  box17503_9_gram855_run0_eq

private def box17503_9_gram855_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram855_run0 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram855_left : Option (Grid 11) := box17503_9_gram855_leftRows.map Grid.ofRows
private theorem box17503_9_gram855_left_eq : splitChild? row17503Orientation.signs box17503_9_gram855_run0 0 0 1 8 (186321595754437) false = box17503_9_gram855_left := by decide +kernel

private def box17503_9_gram855_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram855_run0 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram855_right : Option (Grid 11) := box17503_9_gram855_rightRows.map Grid.ofRows
private theorem box17503_9_gram855_right_eq : splitChild? row17503Orientation.signs box17503_9_gram855_run0 0 0 1 8 (186321595754437) true = box17503_9_gram855_right := by decide +kernel

private def box17503_9_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram855_left.bind (run row17503Orientation.signs 2 0x51988031))).map Grid.toRows)
private def box17503_9_gram856_run0 : Option (Grid 11) := box17503_9_gram856_run0Rows.map Grid.ofRows
private theorem box17503_9_gram856_run0_eq : (box17503_9_gram855_left.bind (run row17503Orientation.signs 2 0x51988031)) = box17503_9_gram856_run0 := by decide +kernel

private theorem box17503_9_gram856_run : box17503_9_gram855_left.bind (run row17503Orientation.signs 2 0x51988031) = box17503_9_gram856_run0 :=
  box17503_9_gram856_run0_eq

private def box17503_9_gram856_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram856_run0 0 0 1 10 (116784291883524) false).map Grid.toRows)
private def box17503_9_gram856_left : Option (Grid 11) := box17503_9_gram856_leftRows.map Grid.ofRows
private theorem box17503_9_gram856_left_eq : splitChild? row17503Orientation.signs box17503_9_gram856_run0 0 0 1 10 (116784291883524) false = box17503_9_gram856_left := by decide +kernel

private def box17503_9_gram856_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram856_run0 0 0 1 10 (116784291883524) true).map Grid.toRows)
private def box17503_9_gram856_right : Option (Grid 11) := box17503_9_gram856_rightRows.map Grid.ofRows
private theorem box17503_9_gram856_right_eq : splitChild? row17503Orientation.signs box17503_9_gram856_run0 0 0 1 10 (116784291883524) true = box17503_9_gram856_right := by decide +kernel

private def box17503_9_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram856_left.bind (run row17503Orientation.signs 6 0xa041403154a14381a25197a1))).map Grid.toRows)
private def box17503_9_gram857_run0 : Option (Grid 11) := box17503_9_gram857_run0Rows.map Grid.ofRows
private theorem box17503_9_gram857_run0_eq : (box17503_9_gram856_left.bind (run row17503Orientation.signs 6 0xa041403154a14381a25197a1)) = box17503_9_gram857_run0 := by decide +kernel

private theorem box17503_9_gram857_run : box17503_9_gram856_left.bind (run row17503Orientation.signs 6 0xa041403154a14381a25197a1) = box17503_9_gram857_run0 :=
  box17503_9_gram857_run0_eq

private def box17503_9_gram857_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram857_run0 0 0 8 10 (-104210123774790) false).map Grid.toRows)
private def box17503_9_gram857_left : Option (Grid 11) := box17503_9_gram857_leftRows.map Grid.ofRows
private theorem box17503_9_gram857_left_eq : splitChild? row17503Orientation.signs box17503_9_gram857_run0 0 0 8 10 (-104210123774790) false = box17503_9_gram857_left := by decide +kernel

private def box17503_9_gram857_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram857_run0 0 0 8 10 (-104210123774790) true).map Grid.toRows)
private def box17503_9_gram857_right : Option (Grid 11) := box17503_9_gram857_rightRows.map Grid.ofRows
private theorem box17503_9_gram857_right_eq : splitChild? row17503Orientation.signs box17503_9_gram857_run0 0 0 8 10 (-104210123774790) true = box17503_9_gram857_right := by decide +kernel

private def box17503_9_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram857_left.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a28597a1a25172512130321032a88295718392a1a251215095a8519887a5504375a154a14351a94153a891a851a8718387a140a1a381a081))).map Grid.toRows)
private def box17503_9_gram858_run0 : Option (Grid 11) := box17503_9_gram858_run0Rows.map Grid.ofRows
private theorem box17503_9_gram858_run0_eq : (box17503_9_gram857_left.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a28597a1a25172512130321032a88295718392a1a251215095a8519887a5504375a154a14351a94153a891a851a8718387a140a1a381a081)) = box17503_9_gram858_run0 := by decide +kernel

private def box17503_9_gram858_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram858_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a28597a1a25172512130321032a88295718392a1a251215095a8519887a5504375a154a14351a941))).map Grid.toRows)
private def box17503_9_gram858_run8 : Option (Grid 11) := box17503_9_gram858_run8Rows.map Grid.ofRows
private theorem box17503_9_gram858_run8_eq : (box17503_9_gram858_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a28597a1a25172512130321032a88295718392a1a251215095a8519887a5504375a154a14351a941)) = box17503_9_gram858_run8 := by decide +kernel

private def box17503_9_gram858_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram858_run8.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a28597a1a25172512130321032a88295718392a1a2512150))).map Grid.toRows)
private def box17503_9_gram858_run16 : Option (Grid 11) := box17503_9_gram858_run16Rows.map Grid.ofRows
private theorem box17503_9_gram858_run16_eq : (box17503_9_gram858_run8.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a28597a1a25172512130321032a88295718392a1a2512150)) = box17503_9_gram858_run16 := by decide +kernel

private def box17503_9_gram858_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram858_run16.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a28597a1a2517251))).map Grid.toRows)
private def box17503_9_gram858_run24 : Option (Grid 11) := box17503_9_gram858_run24Rows.map Grid.ofRows
private theorem box17503_9_gram858_run24_eq : (box17503_9_gram858_run16.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a28597a1a2517251)) = box17503_9_gram858_run24 := by decide +kernel

private def box17503_9_gram858_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram858_run24.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_9_gram858_run32 : Option (Grid 11) := box17503_9_gram858_run32Rows.map Grid.ofRows
private theorem box17503_9_gram858_run32_eq : (box17503_9_gram858_run24.bind (run row17503Orientation.signs 1 0x3120)) = box17503_9_gram858_run32 := by decide +kernel

private theorem box17503_9_gram858_run : box17503_9_gram857_left.bind (run row17503Orientation.signs 33 0x312021a932a8927682a5a28597a1a25172512130321032a88295718392a1a251215095a8519887a5504375a154a14351a94153a891a851a8718387a140a1a381a081) = box17503_9_gram858_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x312021a932a8927682a5a28597a1a25172512130321032a88295718392a1a251215095a8519887a5504375a154a14351a94153a891a851a8718387a140a1a381a081 box17503_9_gram858_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x312021a932a8927682a5a28597a1a25172512130321032a88295718392a1a251215095a8519887a5504375a154a14351a941 box17503_9_gram858_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x312021a932a8927682a5a28597a1a25172512130321032a88295718392a1a2512150 box17503_9_gram858_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x312021a932a8927682a5a28597a1a2517251 box17503_9_gram858_run24_eq (box17503_9_gram858_run32_eq))))

def box17503_9_gram858 : Tree 11 := .close 33 0x312021a932a8927682a5a28597a1a25172512130321032a88295718392a1a251215095a8519887a5504375a154a14351a94153a891a851a8718387a140a1a381a081
private theorem box17503_9_gram858_checked : box17503_9_gram858.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram857_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram858_run (by decide +kernel)

private def box17503_9_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram857_right.bind (run row17503Orientation.signs 8 0x21766194645365926372615292a14351a2517251325121303210729675a154a192a1a251325121a053a851a8a381a081))).map Grid.toRows)
private def box17503_9_gram859_run0 : Option (Grid 11) := box17503_9_gram859_run0Rows.map Grid.ofRows
private theorem box17503_9_gram859_run0_eq : (box17503_9_gram857_right.bind (run row17503Orientation.signs 8 0x21766194645365926372615292a14351a2517251325121303210729675a154a192a1a251325121a053a851a8a381a081)) = box17503_9_gram859_run0 := by decide +kernel

private def box17503_9_gram859_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram859_run0.bind (run row17503Orientation.signs 8 0x21766194645365926372615292a14351a2517251325121303210729675a154a1))).map Grid.toRows)
private def box17503_9_gram859_run8 : Option (Grid 11) := box17503_9_gram859_run8Rows.map Grid.ofRows
private theorem box17503_9_gram859_run8_eq : (box17503_9_gram859_run0.bind (run row17503Orientation.signs 8 0x21766194645365926372615292a14351a2517251325121303210729675a154a1)) = box17503_9_gram859_run8 := by decide +kernel

private def box17503_9_gram859_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram859_run8.bind (run row17503Orientation.signs 8 0x21766194645365926372615292a14351))).map Grid.toRows)
private def box17503_9_gram859_run16 : Option (Grid 11) := box17503_9_gram859_run16Rows.map Grid.ofRows
private theorem box17503_9_gram859_run16_eq : (box17503_9_gram859_run8.bind (run row17503Orientation.signs 8 0x21766194645365926372615292a14351)) = box17503_9_gram859_run16 := by decide +kernel

private theorem box17503_9_gram859_run : box17503_9_gram857_right.bind (run row17503Orientation.signs 24 0x21766194645365926372615292a14351a2517251325121303210729675a154a192a1a251325121a053a851a8a381a081) = box17503_9_gram859_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x21766194645365926372615292a14351a2517251325121303210729675a154a192a1a251325121a053a851a8a381a081 box17503_9_gram859_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x21766194645365926372615292a14351a2517251325121303210729675a154a1 box17503_9_gram859_run8_eq (box17503_9_gram859_run16_eq))

def box17503_9_gram859 : Tree 11 := .close 24 0x21766194645365926372615292a14351a2517251325121303210729675a154a192a1a251325121a053a851a8a381a081
private theorem box17503_9_gram859_checked : box17503_9_gram859.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram857_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram859_run (by decide +kernel)

def box17503_9_gram857 : Tree 11 := .split 6 0xa041403154a14381a25197a1 8 10 (-104210123774790) box17503_9_gram858 box17503_9_gram859
private theorem box17503_9_gram857_checked : box17503_9_gram857.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram856_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram857_run box17503_9_gram857_left_eq box17503_9_gram857_right_eq box17503_9_gram858_checked box17503_9_gram859_checked

private def box17503_9_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram856_right.bind (run row17503Orientation.signs 8 0x31202176619432547251425164802130612042963295869492a1648021303295605292a16571a25121506194504375a154a1403164a995a8519893814381a94153a891a861a851a891a4718387a184a140a1a381a081))).map Grid.toRows)
private def box17503_9_gram860_run0 : Option (Grid 11) := box17503_9_gram860_run0Rows.map Grid.ofRows
private theorem box17503_9_gram860_run0_eq : (box17503_9_gram856_right.bind (run row17503Orientation.signs 8 0x31202176619432547251425164802130612042963295869492a1648021303295605292a16571a25121506194504375a154a1403164a995a8519893814381a94153a891a861a851a891a4718387a184a140a1a381a081)) = box17503_9_gram860_run0 := by decide +kernel

private def box17503_9_gram860_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram860_run0.bind (run row17503Orientation.signs 8 0x31202176619432547251425164802130612042963295869492a1648021303295605292a16571a25121506194504375a154a1403164a995a8519893814381a94153a891a861a8))).map Grid.toRows)
private def box17503_9_gram860_run8 : Option (Grid 11) := box17503_9_gram860_run8Rows.map Grid.ofRows
private theorem box17503_9_gram860_run8_eq : (box17503_9_gram860_run0.bind (run row17503Orientation.signs 8 0x31202176619432547251425164802130612042963295869492a1648021303295605292a16571a25121506194504375a154a1403164a995a8519893814381a94153a891a861a8)) = box17503_9_gram860_run8 := by decide +kernel

private def box17503_9_gram860_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram860_run8.bind (run row17503Orientation.signs 8 0x31202176619432547251425164802130612042963295869492a1648021303295605292a16571a25121506194504375a154a1403164a9))).map Grid.toRows)
private def box17503_9_gram860_run16 : Option (Grid 11) := box17503_9_gram860_run16Rows.map Grid.ofRows
private theorem box17503_9_gram860_run16_eq : (box17503_9_gram860_run8.bind (run row17503Orientation.signs 8 0x31202176619432547251425164802130612042963295869492a1648021303295605292a16571a25121506194504375a154a1403164a9)) = box17503_9_gram860_run16 := by decide +kernel

private def box17503_9_gram860_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram860_run16.bind (run row17503Orientation.signs 8 0x31202176619432547251425164802130612042963295869492a1648021303295605292a16571))).map Grid.toRows)
private def box17503_9_gram860_run24 : Option (Grid 11) := box17503_9_gram860_run24Rows.map Grid.ofRows
private theorem box17503_9_gram860_run24_eq : (box17503_9_gram860_run16.bind (run row17503Orientation.signs 8 0x31202176619432547251425164802130612042963295869492a1648021303295605292a16571)) = box17503_9_gram860_run24 := by decide +kernel

private def box17503_9_gram860_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram860_run24.bind (run row17503Orientation.signs 8 0x31202176619432547251425164802130612042963295))).map Grid.toRows)
private def box17503_9_gram860_run32 : Option (Grid 11) := box17503_9_gram860_run32Rows.map Grid.ofRows
private theorem box17503_9_gram860_run32_eq : (box17503_9_gram860_run24.bind (run row17503Orientation.signs 8 0x31202176619432547251425164802130612042963295)) = box17503_9_gram860_run32 := by decide +kernel

private def box17503_9_gram860_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram860_run32.bind (run row17503Orientation.signs 3 0x312021766194))).map Grid.toRows)
private def box17503_9_gram860_run40 : Option (Grid 11) := box17503_9_gram860_run40Rows.map Grid.ofRows
private theorem box17503_9_gram860_run40_eq : (box17503_9_gram860_run32.bind (run row17503Orientation.signs 3 0x312021766194)) = box17503_9_gram860_run40 := by decide +kernel

private theorem box17503_9_gram860_run : box17503_9_gram856_right.bind (run row17503Orientation.signs 43 0x31202176619432547251425164802130612042963295869492a1648021303295605292a16571a25121506194504375a154a1403164a995a8519893814381a94153a891a861a851a891a4718387a184a140a1a381a081) = box17503_9_gram860_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x31202176619432547251425164802130612042963295869492a1648021303295605292a16571a25121506194504375a154a1403164a995a8519893814381a94153a891a861a851a891a4718387a184a140a1a381a081 box17503_9_gram860_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x31202176619432547251425164802130612042963295869492a1648021303295605292a16571a25121506194504375a154a1403164a995a8519893814381a94153a891a861a8 box17503_9_gram860_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x31202176619432547251425164802130612042963295869492a1648021303295605292a16571a25121506194504375a154a1403164a9 box17503_9_gram860_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x31202176619432547251425164802130612042963295869492a1648021303295605292a16571 box17503_9_gram860_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x31202176619432547251425164802130612042963295 box17503_9_gram860_run32_eq (box17503_9_gram860_run40_eq)))))

def box17503_9_gram860 : Tree 11 := .close 43 0x31202176619432547251425164802130612042963295869492a1648021303295605292a16571a25121506194504375a154a1403164a995a8519893814381a94153a891a861a851a891a4718387a184a140a1a381a081
private theorem box17503_9_gram860_checked : box17503_9_gram860.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram856_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram860_run (by decide +kernel)

def box17503_9_gram856 : Tree 11 := .split 2 0x51988031 1 10 (116784291883524) box17503_9_gram857 box17503_9_gram860
private theorem box17503_9_gram856_checked : box17503_9_gram856.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram855_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram856_run box17503_9_gram856_left_eq box17503_9_gram856_right_eq box17503_9_gram857_checked box17503_9_gram860_checked

private def box17503_9_gram861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram855_right.bind (run row17503Orientation.signs 8 0x32103276217663546154615254a16571725165212130321032a8619475a14351a2512130321064a932a8519882a5a251a94121a0a21053a891a861a851a85198a381a081))).map Grid.toRows)
private def box17503_9_gram861_run0 : Option (Grid 11) := box17503_9_gram861_run0Rows.map Grid.ofRows
private theorem box17503_9_gram861_run0_eq : (box17503_9_gram855_right.bind (run row17503Orientation.signs 8 0x32103276217663546154615254a16571725165212130321032a8619475a14351a2512130321064a932a8519882a5a251a94121a0a21053a891a861a851a85198a381a081)) = box17503_9_gram861_run0 := by decide +kernel

private def box17503_9_gram861_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram861_run0.bind (run row17503Orientation.signs 8 0x32103276217663546154615254a16571725165212130321032a8619475a14351a2512130321064a932a8519882a5a251a94121a0))).map Grid.toRows)
private def box17503_9_gram861_run8 : Option (Grid 11) := box17503_9_gram861_run8Rows.map Grid.ofRows
private theorem box17503_9_gram861_run8_eq : (box17503_9_gram861_run0.bind (run row17503Orientation.signs 8 0x32103276217663546154615254a16571725165212130321032a8619475a14351a2512130321064a932a8519882a5a251a94121a0)) = box17503_9_gram861_run8 := by decide +kernel

private def box17503_9_gram861_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram861_run8.bind (run row17503Orientation.signs 8 0x32103276217663546154615254a16571725165212130321032a8619475a14351a2512130))).map Grid.toRows)
private def box17503_9_gram861_run16 : Option (Grid 11) := box17503_9_gram861_run16Rows.map Grid.ofRows
private theorem box17503_9_gram861_run16_eq : (box17503_9_gram861_run8.bind (run row17503Orientation.signs 8 0x32103276217663546154615254a16571725165212130321032a8619475a14351a2512130)) = box17503_9_gram861_run16 := by decide +kernel

private def box17503_9_gram861_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram861_run16.bind (run row17503Orientation.signs 8 0x32103276217663546154615254a1657172516521))).map Grid.toRows)
private def box17503_9_gram861_run24 : Option (Grid 11) := box17503_9_gram861_run24Rows.map Grid.ofRows
private theorem box17503_9_gram861_run24_eq : (box17503_9_gram861_run16.bind (run row17503Orientation.signs 8 0x32103276217663546154615254a1657172516521)) = box17503_9_gram861_run24 := by decide +kernel

private def box17503_9_gram861_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram861_run24.bind (run row17503Orientation.signs 2 0x32103276))).map Grid.toRows)
private def box17503_9_gram861_run32 : Option (Grid 11) := box17503_9_gram861_run32Rows.map Grid.ofRows
private theorem box17503_9_gram861_run32_eq : (box17503_9_gram861_run24.bind (run row17503Orientation.signs 2 0x32103276)) = box17503_9_gram861_run32 := by decide +kernel

private theorem box17503_9_gram861_run : box17503_9_gram855_right.bind (run row17503Orientation.signs 34 0x32103276217663546154615254a16571725165212130321032a8619475a14351a2512130321064a932a8519882a5a251a94121a0a21053a891a861a851a85198a381a081) = box17503_9_gram861_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x32103276217663546154615254a16571725165212130321032a8619475a14351a2512130321064a932a8519882a5a251a94121a0a21053a891a861a851a85198a381a081 box17503_9_gram861_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x32103276217663546154615254a16571725165212130321032a8619475a14351a2512130321064a932a8519882a5a251a94121a0 box17503_9_gram861_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x32103276217663546154615254a16571725165212130321032a8619475a14351a2512130 box17503_9_gram861_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x32103276217663546154615254a1657172516521 box17503_9_gram861_run24_eq (box17503_9_gram861_run32_eq))))

def box17503_9_gram861 : Tree 11 := .close 34 0x32103276217663546154615254a16571725165212130321032a8619475a14351a2512130321064a932a8519882a5a251a94121a0a21053a891a861a851a85198a381a081
private theorem box17503_9_gram861_checked : box17503_9_gram861.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram855_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram861_run (by decide +kernel)

def box17503_9_gram855 : Tree 11 := .split 5 0x95a8a94191a8954354a1 1 8 (186321595754437) box17503_9_gram856 box17503_9_gram861
private theorem box17503_9_gram855_checked : box17503_9_gram855.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram851_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram855_run box17503_9_gram855_left_eq box17503_9_gram855_right_eq box17503_9_gram856_checked box17503_9_gram861_checked

def box17503_9_gram851 : Tree 11 := .split 15 0x53a85198954354a193814381a31053a891a851a891a451a484a1a081a371 8 10 (-110497207829158) box17503_9_gram852 box17503_9_gram855
private theorem box17503_9_gram851_checked : box17503_9_gram851.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram835_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram851_run box17503_9_gram851_left_eq box17503_9_gram851_right_eq box17503_9_gram852_checked box17503_9_gram855_checked

def box17503_9_gram835 : Tree 11 := .split 7 0x9031938175a891a851a887a18431 1 10 (110497207829156) box17503_9_gram836 box17503_9_gram851
theorem box17503_9_gram835_checked : box17503_9_gram835.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram807_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram835_run box17503_9_gram835_left_eq box17503_9_gram835_right_eq box17503_9_gram836_checked box17503_9_gram851_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
