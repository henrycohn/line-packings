module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_15_gram1256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1232_right.bind (run row17503Orientation.signs 5 0x903191a891a451a4a081))).map Grid.toRows)
private def box17503_15_gram1256_run0 : Option (Grid 11) := box17503_15_gram1256_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1256_run0_eq : (box17503_15_gram1232_right.bind (run row17503Orientation.signs 5 0x903191a891a451a4a081)) = box17503_15_gram1256_run0 := by decide +kernel

private theorem box17503_15_gram1256_run : box17503_15_gram1232_right.bind (run row17503Orientation.signs 5 0x903191a891a451a4a081) = box17503_15_gram1256_run0 :=
  box17503_15_gram1256_run0_eq

private def box17503_15_gram1256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1256_run0 0 0 8 10 (-115145091884018) false).map Grid.toRows)
private def box17503_15_gram1256_left : Option (Grid 11) := box17503_15_gram1256_leftRows.map Grid.ofRows
private theorem box17503_15_gram1256_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1256_run0 0 0 8 10 (-115145091884018) false = box17503_15_gram1256_left := by decide +kernel

private def box17503_15_gram1256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1256_run0 0 0 8 10 (-115145091884018) true).map Grid.toRows)
private def box17503_15_gram1256_right : Option (Grid 11) := box17503_15_gram1256_rightRows.map Grid.ofRows
private theorem box17503_15_gram1256_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1256_run0 0 0 8 10 (-115145091884018) true = box17503_15_gram1256_right := by decide +kernel

private def box17503_15_gram1257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1256_left.bind (run row17503Orientation.signs 5 0x90a1a94191a887a184a1))).map Grid.toRows)
private def box17503_15_gram1257_run0 : Option (Grid 11) := box17503_15_gram1257_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1257_run0_eq : (box17503_15_gram1256_left.bind (run row17503Orientation.signs 5 0x90a1a94191a887a184a1)) = box17503_15_gram1257_run0 := by decide +kernel

private theorem box17503_15_gram1257_run : box17503_15_gram1256_left.bind (run row17503Orientation.signs 5 0x90a1a94191a887a184a1) = box17503_15_gram1257_run0 :=
  box17503_15_gram1257_run0_eq

private def box17503_15_gram1257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1257_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram1257_left : Option (Grid 11) := box17503_15_gram1257_leftRows.map Grid.ofRows
private theorem box17503_15_gram1257_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1257_run0 0 0 1 8 (165292165390749) false = box17503_15_gram1257_left := by decide +kernel

private def box17503_15_gram1257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1257_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram1257_right : Option (Grid 11) := box17503_15_gram1257_rightRows.map Grid.ofRows
private theorem box17503_15_gram1257_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1257_run0 0 0 1 8 (165292165390749) true = box17503_15_gram1257_right := by decide +kernel

private def box17503_15_gram1258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1257_left.bind (run row17503Orientation.signs 8 0x95a8954354a15198954354a15198954354a1438153a851a87483718384a1a381938143818031))).map Grid.toRows)
private def box17503_15_gram1258_run0 : Option (Grid 11) := box17503_15_gram1258_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1258_run0_eq : (box17503_15_gram1257_left.bind (run row17503Orientation.signs 8 0x95a8954354a15198954354a15198954354a1438153a851a87483718384a1a381938143818031)) = box17503_15_gram1258_run0 := by decide +kernel

private def box17503_15_gram1258_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1258_run0.bind (run row17503Orientation.signs 8 0x95a8954354a15198954354a15198954354a1438153a8))).map Grid.toRows)
private def box17503_15_gram1258_run8 : Option (Grid 11) := box17503_15_gram1258_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1258_run8_eq : (box17503_15_gram1258_run0.bind (run row17503Orientation.signs 8 0x95a8954354a15198954354a15198954354a1438153a8)) = box17503_15_gram1258_run8 := by decide +kernel

private def box17503_15_gram1258_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1258_run8.bind (run row17503Orientation.signs 3 0x95a8954354a1))).map Grid.toRows)
private def box17503_15_gram1258_run16 : Option (Grid 11) := box17503_15_gram1258_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1258_run16_eq : (box17503_15_gram1258_run8.bind (run row17503Orientation.signs 3 0x95a8954354a1)) = box17503_15_gram1258_run16 := by decide +kernel

private theorem box17503_15_gram1258_run : box17503_15_gram1257_left.bind (run row17503Orientation.signs 19 0x95a8954354a15198954354a15198954354a1438153a851a87483718384a1a381938143818031) = box17503_15_gram1258_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x95a8954354a15198954354a15198954354a1438153a851a87483718384a1a381938143818031 box17503_15_gram1258_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x95a8954354a15198954354a15198954354a1438153a8 box17503_15_gram1258_run8_eq (box17503_15_gram1258_run16_eq))

private def box17503_15_gram1258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1258_run16 0 0 1 10 (121284412105608) false).map Grid.toRows)
private def box17503_15_gram1258_left : Option (Grid 11) := box17503_15_gram1258_leftRows.map Grid.ofRows
private theorem box17503_15_gram1258_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1258_run16 0 0 1 10 (121284412105608) false = box17503_15_gram1258_left := by decide +kernel

private def box17503_15_gram1258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1258_run16 0 0 1 10 (121284412105608) true).map Grid.toRows)
private def box17503_15_gram1258_right : Option (Grid 11) := box17503_15_gram1258_rightRows.map Grid.ofRows
private theorem box17503_15_gram1258_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1258_run16 0 0 1 10 (121284412105608) true = box17503_15_gram1258_right := by decide +kernel

private def box17503_15_gram1259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1258_left.bind (run row17503Orientation.signs 8 0x97212130321032a921a921a772969276a285976292a17251824021303210729692764276a285325497a175a192a142a1a251725121a0824072964276718392a142a1a251725121a0729687a597a175a174a192a1a251425121a07183a25121a087a575a154a140a14381a081a251a03164a953a851a884a1a381a941))).map Grid.toRows)
private def box17503_15_gram1259_run0 : Option (Grid 11) := box17503_15_gram1259_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1259_run0_eq : (box17503_15_gram1258_left.bind (run row17503Orientation.signs 8 0x97212130321032a921a921a772969276a285976292a17251824021303210729692764276a285325497a175a192a142a1a251725121a0824072964276718392a142a1a251725121a0729687a597a175a174a192a1a251425121a07183a25121a087a575a154a140a14381a081a251a03164a953a851a884a1a381a941)) = box17503_15_gram1259_run0 := by decide +kernel

private def box17503_15_gram1259_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1259_run0.bind (run row17503Orientation.signs 8 0x97212130321032a921a921a772969276a285976292a17251824021303210729692764276a285325497a175a192a142a1a251725121a0824072964276718392a142a1a251725121a0729687a597a175a174a192a1a251425121a07183a25121a087a575a154a140a14381a081))).map Grid.toRows)
private def box17503_15_gram1259_run8 : Option (Grid 11) := box17503_15_gram1259_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1259_run8_eq : (box17503_15_gram1259_run0.bind (run row17503Orientation.signs 8 0x97212130321032a921a921a772969276a285976292a17251824021303210729692764276a285325497a175a192a142a1a251725121a0824072964276718392a142a1a251725121a0729687a597a175a174a192a1a251425121a07183a25121a087a575a154a140a14381a081)) = box17503_15_gram1259_run8 := by decide +kernel

private def box17503_15_gram1259_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1259_run8.bind (run row17503Orientation.signs 8 0x97212130321032a921a921a772969276a285976292a17251824021303210729692764276a285325497a175a192a142a1a251725121a0824072964276718392a142a1a251725121a0729687a597a175a174a192a1a251425121a07183))).map Grid.toRows)
private def box17503_15_gram1259_run16 : Option (Grid 11) := box17503_15_gram1259_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1259_run16_eq : (box17503_15_gram1259_run8.bind (run row17503Orientation.signs 8 0x97212130321032a921a921a772969276a285976292a17251824021303210729692764276a285325497a175a192a142a1a251725121a0824072964276718392a142a1a251725121a0729687a597a175a174a192a1a251425121a07183)) = box17503_15_gram1259_run16 := by decide +kernel

private def box17503_15_gram1259_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1259_run16.bind (run row17503Orientation.signs 8 0x97212130321032a921a921a772969276a285976292a17251824021303210729692764276a285325497a175a192a142a1a251725121a0824072964276718392a142a1a251725121a0729687a5))).map Grid.toRows)
private def box17503_15_gram1259_run24 : Option (Grid 11) := box17503_15_gram1259_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1259_run24_eq : (box17503_15_gram1259_run16.bind (run row17503Orientation.signs 8 0x97212130321032a921a921a772969276a285976292a17251824021303210729692764276a285325497a175a192a142a1a251725121a0824072964276718392a142a1a251725121a0729687a5)) = box17503_15_gram1259_run24 := by decide +kernel

private def box17503_15_gram1259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1259_run24.bind (run row17503Orientation.signs 8 0x97212130321032a921a921a772969276a285976292a17251824021303210729692764276a285325497a175a192a142a1a251725121a0824072964276))).map Grid.toRows)
private def box17503_15_gram1259_run32 : Option (Grid 11) := box17503_15_gram1259_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1259_run32_eq : (box17503_15_gram1259_run24.bind (run row17503Orientation.signs 8 0x97212130321032a921a921a772969276a285976292a17251824021303210729692764276a285325497a175a192a142a1a251725121a0824072964276)) = box17503_15_gram1259_run32 := by decide +kernel

private def box17503_15_gram1259_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1259_run32.bind (run row17503Orientation.signs 8 0x97212130321032a921a921a772969276a285976292a17251824021303210729692764276a285325497a175a1))).map Grid.toRows)
private def box17503_15_gram1259_run40 : Option (Grid 11) := box17503_15_gram1259_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1259_run40_eq : (box17503_15_gram1259_run32.bind (run row17503Orientation.signs 8 0x97212130321032a921a921a772969276a285976292a17251824021303210729692764276a285325497a175a1)) = box17503_15_gram1259_run40 := by decide +kernel

private def box17503_15_gram1259_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1259_run40.bind (run row17503Orientation.signs 8 0x97212130321032a921a921a772969276a285976292a1725182402130))).map Grid.toRows)
private def box17503_15_gram1259_run48 : Option (Grid 11) := box17503_15_gram1259_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1259_run48_eq : (box17503_15_gram1259_run40.bind (run row17503Orientation.signs 8 0x97212130321032a921a921a772969276a285976292a1725182402130)) = box17503_15_gram1259_run48 := by decide +kernel

private def box17503_15_gram1259_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1259_run48.bind (run row17503Orientation.signs 6 0x97212130321032a921a921a7))).map Grid.toRows)
private def box17503_15_gram1259_run56 : Option (Grid 11) := box17503_15_gram1259_run56Rows.map Grid.ofRows
private theorem box17503_15_gram1259_run56_eq : (box17503_15_gram1259_run48.bind (run row17503Orientation.signs 6 0x97212130321032a921a921a7)) = box17503_15_gram1259_run56 := by decide +kernel

private theorem box17503_15_gram1259_run : box17503_15_gram1258_left.bind (run row17503Orientation.signs 62 0x97212130321032a921a921a772969276a285976292a17251824021303210729692764276a285325497a175a192a142a1a251725121a0824072964276718392a142a1a251725121a0729687a597a175a174a192a1a251425121a07183a25121a087a575a154a140a14381a081a251a03164a953a851a884a1a381a941) = box17503_15_gram1259_run56 :=
  run_from_eq row17503Orientation.signs 8 54 0x97212130321032a921a921a772969276a285976292a17251824021303210729692764276a285325497a175a192a142a1a251725121a0824072964276718392a142a1a251725121a0729687a597a175a174a192a1a251425121a07183a25121a087a575a154a140a14381a081a251a03164a953a851a884a1a381a941 box17503_15_gram1259_run0_eq (run_from_eq row17503Orientation.signs 8 46 0x97212130321032a921a921a772969276a285976292a17251824021303210729692764276a285325497a175a192a142a1a251725121a0824072964276718392a142a1a251725121a0729687a597a175a174a192a1a251425121a07183a25121a087a575a154a140a14381a081 box17503_15_gram1259_run8_eq (run_from_eq row17503Orientation.signs 8 38 0x97212130321032a921a921a772969276a285976292a17251824021303210729692764276a285325497a175a192a142a1a251725121a0824072964276718392a142a1a251725121a0729687a597a175a174a192a1a251425121a07183 box17503_15_gram1259_run16_eq (run_from_eq row17503Orientation.signs 8 30 0x97212130321032a921a921a772969276a285976292a17251824021303210729692764276a285325497a175a192a142a1a251725121a0824072964276718392a142a1a251725121a0729687a5 box17503_15_gram1259_run24_eq (run_from_eq row17503Orientation.signs 8 22 0x97212130321032a921a921a772969276a285976292a17251824021303210729692764276a285325497a175a192a142a1a251725121a0824072964276 box17503_15_gram1259_run32_eq (run_from_eq row17503Orientation.signs 8 14 0x97212130321032a921a921a772969276a285976292a17251824021303210729692764276a285325497a175a1 box17503_15_gram1259_run40_eq (run_from_eq row17503Orientation.signs 8 6 0x97212130321032a921a921a772969276a285976292a1725182402130 box17503_15_gram1259_run48_eq (box17503_15_gram1259_run56_eq)))))))

def box17503_15_gram1259 : Tree 11 := .close 62 0x97212130321032a921a921a772969276a285976292a17251824021303210729692764276a285325497a175a192a142a1a251725121a0824072964276718392a142a1a251725121a0729687a597a175a174a192a1a251425121a07183a25121a087a575a154a140a14381a081a251a03164a953a851a884a1a381a941
private theorem box17503_15_gram1259_checked : box17503_15_gram1259.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1258_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1259_run (by decide +kernel)

private def box17503_15_gram1260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1258_right.bind (run row17503Orientation.signs 8 0x60526081657161806130639461946084605265718690648061209076605286716571519861945043403164a961a995a897a175a154a170a143819081a94153a891a851a8519891a4718387a184a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram1260_run0 : Option (Grid 11) := box17503_15_gram1260_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1260_run0_eq : (box17503_15_gram1258_right.bind (run row17503Orientation.signs 8 0x60526081657161806130639461946084605265718690648061209076605286716571519861945043403164a961a995a897a175a154a170a143819081a94153a891a851a8519891a4718387a184a140a1a381a081)) = box17503_15_gram1260_run0 := by decide +kernel

private def box17503_15_gram1260_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1260_run0.bind (run row17503Orientation.signs 8 0x60526081657161806130639461946084605265718690648061209076605286716571519861945043403164a961a995a897a175a154a170a143819081a94153a891a851a8))).map Grid.toRows)
private def box17503_15_gram1260_run8 : Option (Grid 11) := box17503_15_gram1260_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1260_run8_eq : (box17503_15_gram1260_run0.bind (run row17503Orientation.signs 8 0x60526081657161806130639461946084605265718690648061209076605286716571519861945043403164a961a995a897a175a154a170a143819081a94153a891a851a8)) = box17503_15_gram1260_run8 := by decide +kernel

private def box17503_15_gram1260_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1260_run8.bind (run row17503Orientation.signs 8 0x60526081657161806130639461946084605265718690648061209076605286716571519861945043403164a961a995a897a175a1))).map Grid.toRows)
private def box17503_15_gram1260_run16 : Option (Grid 11) := box17503_15_gram1260_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1260_run16_eq : (box17503_15_gram1260_run8.bind (run row17503Orientation.signs 8 0x60526081657161806130639461946084605265718690648061209076605286716571519861945043403164a961a995a897a175a1)) = box17503_15_gram1260_run16 := by decide +kernel

private def box17503_15_gram1260_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1260_run16.bind (run row17503Orientation.signs 8 0x605260816571618061306394619460846052657186906480612090766052867165715198))).map Grid.toRows)
private def box17503_15_gram1260_run24 : Option (Grid 11) := box17503_15_gram1260_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1260_run24_eq : (box17503_15_gram1260_run16.bind (run row17503Orientation.signs 8 0x605260816571618061306394619460846052657186906480612090766052867165715198)) = box17503_15_gram1260_run24 := by decide +kernel

private def box17503_15_gram1260_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1260_run24.bind (run row17503Orientation.signs 8 0x6052608165716180613063946194608460526571))).map Grid.toRows)
private def box17503_15_gram1260_run32 : Option (Grid 11) := box17503_15_gram1260_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1260_run32_eq : (box17503_15_gram1260_run24.bind (run row17503Orientation.signs 8 0x6052608165716180613063946194608460526571)) = box17503_15_gram1260_run32 := by decide +kernel

private def box17503_15_gram1260_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1260_run32.bind (run row17503Orientation.signs 2 0x60526081))).map Grid.toRows)
private def box17503_15_gram1260_run40 : Option (Grid 11) := box17503_15_gram1260_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1260_run40_eq : (box17503_15_gram1260_run32.bind (run row17503Orientation.signs 2 0x60526081)) = box17503_15_gram1260_run40 := by decide +kernel

private theorem box17503_15_gram1260_run : box17503_15_gram1258_right.bind (run row17503Orientation.signs 42 0x60526081657161806130639461946084605265718690648061209076605286716571519861945043403164a961a995a897a175a154a170a143819081a94153a891a851a8519891a4718387a184a140a1a381a081) = box17503_15_gram1260_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x60526081657161806130639461946084605265718690648061209076605286716571519861945043403164a961a995a897a175a154a170a143819081a94153a891a851a8519891a4718387a184a140a1a381a081 box17503_15_gram1260_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x60526081657161806130639461946084605265718690648061209076605286716571519861945043403164a961a995a897a175a154a170a143819081a94153a891a851a8 box17503_15_gram1260_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x60526081657161806130639461946084605265718690648061209076605286716571519861945043403164a961a995a897a175a1 box17503_15_gram1260_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x605260816571618061306394619460846052657186906480612090766052867165715198 box17503_15_gram1260_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x6052608165716180613063946194608460526571 box17503_15_gram1260_run32_eq (box17503_15_gram1260_run40_eq)))))

def box17503_15_gram1260 : Tree 11 := .close 42 0x60526081657161806130639461946084605265718690648061209076605286716571519861945043403164a961a995a897a175a154a170a143819081a94153a891a851a8519891a4718387a184a140a1a381a081
private theorem box17503_15_gram1260_checked : box17503_15_gram1260.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1258_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1260_run (by decide +kernel)

def box17503_15_gram1258 : Tree 11 := .split 19 0x95a8954354a15198954354a15198954354a1438153a851a87483718384a1a381938143818031 1 10 (121284412105608) box17503_15_gram1259 box17503_15_gram1260
private theorem box17503_15_gram1258_checked : box17503_15_gram1258.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1257_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1258_run box17503_15_gram1258_left_eq box17503_15_gram1258_right_eq box17503_15_gram1259_checked box17503_15_gram1260_checked

private def box17503_15_gram1261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1257_right.bind (run row17503Orientation.signs 8 0x4085405350626081657161806130619460846052657186906480638061206052867165716194504343516480605254a18671657151986194504375a154a1403164a961a995a8519895a393814381a94153a891a851a890a8718387a184a140a1a381a081908184318031))).map Grid.toRows)
private def box17503_15_gram1261_run0 : Option (Grid 11) := box17503_15_gram1261_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1261_run0_eq : (box17503_15_gram1257_right.bind (run row17503Orientation.signs 8 0x4085405350626081657161806130619460846052657186906480638061206052867165716194504343516480605254a18671657151986194504375a154a1403164a961a995a8519895a393814381a94153a891a851a890a8718387a184a140a1a381a081908184318031)) = box17503_15_gram1261_run0 := by decide +kernel

private def box17503_15_gram1261_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1261_run0.bind (run row17503Orientation.signs 8 0x4085405350626081657161806130619460846052657186906480638061206052867165716194504343516480605254a18671657151986194504375a154a1403164a961a995a8519895a393814381a94153a891a851a890a87183))).map Grid.toRows)
private def box17503_15_gram1261_run8 : Option (Grid 11) := box17503_15_gram1261_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1261_run8_eq : (box17503_15_gram1261_run0.bind (run row17503Orientation.signs 8 0x4085405350626081657161806130619460846052657186906480638061206052867165716194504343516480605254a18671657151986194504375a154a1403164a961a995a8519895a393814381a94153a891a851a890a87183)) = box17503_15_gram1261_run8 := by decide +kernel

private def box17503_15_gram1261_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1261_run8.bind (run row17503Orientation.signs 8 0x4085405350626081657161806130619460846052657186906480638061206052867165716194504343516480605254a18671657151986194504375a154a1403164a961a995a8519895a3))).map Grid.toRows)
private def box17503_15_gram1261_run16 : Option (Grid 11) := box17503_15_gram1261_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1261_run16_eq : (box17503_15_gram1261_run8.bind (run row17503Orientation.signs 8 0x4085405350626081657161806130619460846052657186906480638061206052867165716194504343516480605254a18671657151986194504375a154a1403164a961a995a8519895a3)) = box17503_15_gram1261_run16 := by decide +kernel

private def box17503_15_gram1261_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1261_run16.bind (run row17503Orientation.signs 8 0x4085405350626081657161806130619460846052657186906480638061206052867165716194504343516480605254a186716571519861945043))).map Grid.toRows)
private def box17503_15_gram1261_run24 : Option (Grid 11) := box17503_15_gram1261_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1261_run24_eq : (box17503_15_gram1261_run16.bind (run row17503Orientation.signs 8 0x4085405350626081657161806130619460846052657186906480638061206052867165716194504343516480605254a186716571519861945043)) = box17503_15_gram1261_run24 := by decide +kernel

private def box17503_15_gram1261_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1261_run24.bind (run row17503Orientation.signs 8 0x408540535062608165716180613061946084605265718690648063806120605286716571619450434351))).map Grid.toRows)
private def box17503_15_gram1261_run32 : Option (Grid 11) := box17503_15_gram1261_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1261_run32_eq : (box17503_15_gram1261_run24.bind (run row17503Orientation.signs 8 0x408540535062608165716180613061946084605265718690648063806120605286716571619450434351)) = box17503_15_gram1261_run32 := by decide +kernel

private def box17503_15_gram1261_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1261_run32.bind (run row17503Orientation.signs 8 0x4085405350626081657161806130619460846052657186906480))).map Grid.toRows)
private def box17503_15_gram1261_run40 : Option (Grid 11) := box17503_15_gram1261_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1261_run40_eq : (box17503_15_gram1261_run32.bind (run row17503Orientation.signs 8 0x4085405350626081657161806130619460846052657186906480)) = box17503_15_gram1261_run40 := by decide +kernel

private def box17503_15_gram1261_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1261_run40.bind (run row17503Orientation.signs 5 0x40854053506260816571))).map Grid.toRows)
private def box17503_15_gram1261_run48 : Option (Grid 11) := box17503_15_gram1261_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1261_run48_eq : (box17503_15_gram1261_run40.bind (run row17503Orientation.signs 5 0x40854053506260816571)) = box17503_15_gram1261_run48 := by decide +kernel

private theorem box17503_15_gram1261_run : box17503_15_gram1257_right.bind (run row17503Orientation.signs 53 0x4085405350626081657161806130619460846052657186906480638061206052867165716194504343516480605254a18671657151986194504375a154a1403164a961a995a8519895a393814381a94153a891a851a890a8718387a184a140a1a381a081908184318031) = box17503_15_gram1261_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x4085405350626081657161806130619460846052657186906480638061206052867165716194504343516480605254a18671657151986194504375a154a1403164a961a995a8519895a393814381a94153a891a851a890a8718387a184a140a1a381a081908184318031 box17503_15_gram1261_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x4085405350626081657161806130619460846052657186906480638061206052867165716194504343516480605254a18671657151986194504375a154a1403164a961a995a8519895a393814381a94153a891a851a890a87183 box17503_15_gram1261_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x4085405350626081657161806130619460846052657186906480638061206052867165716194504343516480605254a18671657151986194504375a154a1403164a961a995a8519895a3 box17503_15_gram1261_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x4085405350626081657161806130619460846052657186906480638061206052867165716194504343516480605254a186716571519861945043 box17503_15_gram1261_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x408540535062608165716180613061946084605265718690648063806120605286716571619450434351 box17503_15_gram1261_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x4085405350626081657161806130619460846052657186906480 box17503_15_gram1261_run40_eq (box17503_15_gram1261_run48_eq))))))

def box17503_15_gram1261 : Tree 11 := .close 53 0x4085405350626081657161806130619460846052657186906480638061206052867165716194504343516480605254a18671657151986194504375a154a1403164a961a995a8519895a393814381a94153a891a851a890a8718387a184a140a1a381a081908184318031
private theorem box17503_15_gram1261_checked : box17503_15_gram1261.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1257_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1261_run (by decide +kernel)

def box17503_15_gram1257 : Tree 11 := .split 5 0x90a1a94191a887a184a1 1 8 (165292165390749) box17503_15_gram1258 box17503_15_gram1261
private theorem box17503_15_gram1257_checked : box17503_15_gram1257.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1256_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1257_run box17503_15_gram1257_left_eq box17503_15_gram1257_right_eq box17503_15_gram1258_checked box17503_15_gram1261_checked

private def box17503_15_gram1262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1256_right.bind (run row17503Orientation.signs 2 0x90a1a941))).map Grid.toRows)
private def box17503_15_gram1262_run0 : Option (Grid 11) := box17503_15_gram1262_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1262_run0_eq : (box17503_15_gram1256_right.bind (run row17503Orientation.signs 2 0x90a1a941)) = box17503_15_gram1262_run0 := by decide +kernel

private theorem box17503_15_gram1262_run : box17503_15_gram1256_right.bind (run row17503Orientation.signs 2 0x90a1a941) = box17503_15_gram1262_run0 :=
  box17503_15_gram1262_run0_eq

private def box17503_15_gram1262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1262_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram1262_left : Option (Grid 11) := box17503_15_gram1262_leftRows.map Grid.ofRows
private theorem box17503_15_gram1262_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1262_run0 0 0 1 8 (165292165390749) false = box17503_15_gram1262_left := by decide +kernel

private def box17503_15_gram1262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1262_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram1262_right : Option (Grid 11) := box17503_15_gram1262_rightRows.map Grid.ofRows
private theorem box17503_15_gram1262_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1262_run0 0 0 1 8 (165292165390749) true = box17503_15_gram1262_right := by decide +kernel

private def box17503_15_gram1263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1262_left.bind (run row17503Orientation.signs 6 0xa081a251a03151a8a3818031))).map Grid.toRows)
private def box17503_15_gram1263_run0 : Option (Grid 11) := box17503_15_gram1263_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1263_run0_eq : (box17503_15_gram1262_left.bind (run row17503Orientation.signs 6 0xa081a251a03151a8a3818031)) = box17503_15_gram1263_run0 := by decide +kernel

private theorem box17503_15_gram1263_run : box17503_15_gram1262_left.bind (run row17503Orientation.signs 6 0xa081a251a03151a8a3818031) = box17503_15_gram1263_run0 :=
  box17503_15_gram1263_run0_eq

private def box17503_15_gram1263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1263_run0 0 0 1 10 (121284412105608) false).map Grid.toRows)
private def box17503_15_gram1263_left : Option (Grid 11) := box17503_15_gram1263_leftRows.map Grid.ofRows
private theorem box17503_15_gram1263_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1263_run0 0 0 1 10 (121284412105608) false = box17503_15_gram1263_left := by decide +kernel

private def box17503_15_gram1263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1263_run0 0 0 1 10 (121284412105608) true).map Grid.toRows)
private def box17503_15_gram1263_right : Option (Grid 11) := box17503_15_gram1263_rightRows.map Grid.ofRows
private theorem box17503_15_gram1263_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1263_run0 0 0 1 10 (121284412105608) true = box17503_15_gram1263_right := by decide +kernel

private def box17503_15_gram1264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1263_left.bind (run row17503Orientation.signs 8 0x75a1718387a1718387a1718387a182a051a887a3a381a081a25121a0))).map Grid.toRows)
private def box17503_15_gram1264_run0 : Option (Grid 11) := box17503_15_gram1264_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1264_run0_eq : (box17503_15_gram1263_left.bind (run row17503Orientation.signs 8 0x75a1718387a1718387a1718387a182a051a887a3a381a081a25121a0)) = box17503_15_gram1264_run0 := by decide +kernel

private def box17503_15_gram1264_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1264_run0.bind (run row17503Orientation.signs 6 0x75a1718387a1718387a17183))).map Grid.toRows)
private def box17503_15_gram1264_run8 : Option (Grid 11) := box17503_15_gram1264_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1264_run8_eq : (box17503_15_gram1264_run0.bind (run row17503Orientation.signs 6 0x75a1718387a1718387a17183)) = box17503_15_gram1264_run8 := by decide +kernel

private theorem box17503_15_gram1264_run : box17503_15_gram1263_left.bind (run row17503Orientation.signs 14 0x75a1718387a1718387a1718387a182a051a887a3a381a081a25121a0) = box17503_15_gram1264_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x75a1718387a1718387a1718387a182a051a887a3a381a081a25121a0 box17503_15_gram1264_run0_eq (box17503_15_gram1264_run8_eq)

private def box17503_15_gram1264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1264_run8 0 0 8 10 (-109005771662428) false).map Grid.toRows)
private def box17503_15_gram1264_left : Option (Grid 11) := box17503_15_gram1264_leftRows.map Grid.ofRows
private theorem box17503_15_gram1264_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1264_run8 0 0 8 10 (-109005771662428) false = box17503_15_gram1264_left := by decide +kernel

private def box17503_15_gram1264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1264_run8 0 0 8 10 (-109005771662428) true).map Grid.toRows)
private def box17503_15_gram1264_right : Option (Grid 11) := box17503_15_gram1264_rightRows.map Grid.ofRows
private theorem box17503_15_gram1264_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1264_run8 0 0 8 10 (-109005771662428) true = box17503_15_gram1264_right := by decide +kernel

private def box17503_15_gram1265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1264_left.bind (run row17503Orientation.signs 8 0x312032a921a99276a28597a193817251a94182a021a091a851a8a2859184718387a184a1a381a081))).map Grid.toRows)
private def box17503_15_gram1265_run0 : Option (Grid 11) := box17503_15_gram1265_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1265_run0_eq : (box17503_15_gram1264_left.bind (run row17503Orientation.signs 8 0x312032a921a99276a28597a193817251a94182a021a091a851a8a2859184718387a184a1a381a081)) = box17503_15_gram1265_run0 := by decide +kernel

private def box17503_15_gram1265_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1265_run0.bind (run row17503Orientation.signs 8 0x312032a921a99276a28597a193817251a94182a021a091a8))).map Grid.toRows)
private def box17503_15_gram1265_run8 : Option (Grid 11) := box17503_15_gram1265_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1265_run8_eq : (box17503_15_gram1265_run0.bind (run row17503Orientation.signs 8 0x312032a921a99276a28597a193817251a94182a021a091a8)) = box17503_15_gram1265_run8 := by decide +kernel

private def box17503_15_gram1265_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1265_run8.bind (run row17503Orientation.signs 4 0x312032a921a99276))).map Grid.toRows)
private def box17503_15_gram1265_run16 : Option (Grid 11) := box17503_15_gram1265_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1265_run16_eq : (box17503_15_gram1265_run8.bind (run row17503Orientation.signs 4 0x312032a921a99276)) = box17503_15_gram1265_run16 := by decide +kernel

private theorem box17503_15_gram1265_run : box17503_15_gram1264_left.bind (run row17503Orientation.signs 20 0x312032a921a99276a28597a193817251a94182a021a091a851a8a2859184718387a184a1a381a081) = box17503_15_gram1265_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x312032a921a99276a28597a193817251a94182a021a091a851a8a2859184718387a184a1a381a081 box17503_15_gram1265_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x312032a921a99276a28597a193817251a94182a021a091a8 box17503_15_gram1265_run8_eq (box17503_15_gram1265_run16_eq))

def box17503_15_gram1265 : Tree 11 := .close 20 0x312032a921a99276a28597a193817251a94182a021a091a851a8a2859184718387a184a1a381a081
private theorem box17503_15_gram1265_checked : box17503_15_gram1265.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1264_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1265_run (by decide +kernel)

private def box17503_15_gram1266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1264_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a1a2517251a94182a021a091a851a8a2859184718387a184a1a081))).map Grid.toRows)
private def box17503_15_gram1266_run0 : Option (Grid 11) := box17503_15_gram1266_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1266_run0_eq : (box17503_15_gram1264_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a1a2517251a94182a021a091a851a8a2859184718387a184a1a081)) = box17503_15_gram1266_run0 := by decide +kernel

private def box17503_15_gram1266_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1266_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a1a2517251a94182a021a0))).map Grid.toRows)
private def box17503_15_gram1266_run8 : Option (Grid 11) := box17503_15_gram1266_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1266_run8_eq : (box17503_15_gram1266_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a1a2517251a94182a021a0)) = box17503_15_gram1266_run8 := by decide +kernel

private def box17503_15_gram1266_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1266_run8.bind (run row17503Orientation.signs 5 0x21a7219772969276a285))).map Grid.toRows)
private def box17503_15_gram1266_run16 : Option (Grid 11) := box17503_15_gram1266_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1266_run16_eq : (box17503_15_gram1266_run8.bind (run row17503Orientation.signs 5 0x21a7219772969276a285)) = box17503_15_gram1266_run16 := by decide +kernel

private theorem box17503_15_gram1266_run : box17503_15_gram1264_right.bind (run row17503Orientation.signs 21 0x21a7219772969276a285976297a192a1a2517251a94182a021a091a851a8a2859184718387a184a1a081) = box17503_15_gram1266_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x21a7219772969276a285976297a192a1a2517251a94182a021a091a851a8a2859184718387a184a1a081 box17503_15_gram1266_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x21a7219772969276a285976297a192a1a2517251a94182a021a0 box17503_15_gram1266_run8_eq (box17503_15_gram1266_run16_eq))

def box17503_15_gram1266 : Tree 11 := .close 21 0x21a7219772969276a285976297a192a1a2517251a94182a021a091a851a8a2859184718387a184a1a081
private theorem box17503_15_gram1266_checked : box17503_15_gram1266.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1264_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1266_run (by decide +kernel)

def box17503_15_gram1264 : Tree 11 := .split 14 0x75a1718387a1718387a1718387a182a051a887a3a381a081a25121a0 8 10 (-109005771662428) box17503_15_gram1265 box17503_15_gram1266
private theorem box17503_15_gram1264_checked : box17503_15_gram1264.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1263_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1264_run box17503_15_gram1264_left_eq box17503_15_gram1264_right_eq box17503_15_gram1265_checked box17503_15_gram1266_checked

private def box17503_15_gram1267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1263_right.bind (run row17503Orientation.signs 8 0x75a17183a25121a087a575a1a25121a07183a25121a087a575a1718387a575a151a891a4718387a1a081))).map Grid.toRows)
private def box17503_15_gram1267_run0 : Option (Grid 11) := box17503_15_gram1267_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1267_run0_eq : (box17503_15_gram1263_right.bind (run row17503Orientation.signs 8 0x75a17183a25121a087a575a1a25121a07183a25121a087a575a1718387a575a151a891a4718387a1a081)) = box17503_15_gram1267_run0 := by decide +kernel

private def box17503_15_gram1267_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1267_run0.bind (run row17503Orientation.signs 8 0x75a17183a25121a087a575a1a25121a07183a25121a087a575a1))).map Grid.toRows)
private def box17503_15_gram1267_run8 : Option (Grid 11) := box17503_15_gram1267_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1267_run8_eq : (box17503_15_gram1267_run0.bind (run row17503Orientation.signs 8 0x75a17183a25121a087a575a1a25121a07183a25121a087a575a1)) = box17503_15_gram1267_run8 := by decide +kernel

private def box17503_15_gram1267_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1267_run8.bind (run row17503Orientation.signs 5 0x75a17183a25121a087a5))).map Grid.toRows)
private def box17503_15_gram1267_run16 : Option (Grid 11) := box17503_15_gram1267_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1267_run16_eq : (box17503_15_gram1267_run8.bind (run row17503Orientation.signs 5 0x75a17183a25121a087a5)) = box17503_15_gram1267_run16 := by decide +kernel

private theorem box17503_15_gram1267_run : box17503_15_gram1263_right.bind (run row17503Orientation.signs 21 0x75a17183a25121a087a575a1a25121a07183a25121a087a575a1718387a575a151a891a4718387a1a081) = box17503_15_gram1267_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x75a17183a25121a087a575a1a25121a07183a25121a087a575a1718387a575a151a891a4718387a1a081 box17503_15_gram1267_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x75a17183a25121a087a575a1a25121a07183a25121a087a575a1 box17503_15_gram1267_run8_eq (box17503_15_gram1267_run16_eq))

private def box17503_15_gram1267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1267_run16 0 0 8 10 (-109005771662428) false).map Grid.toRows)
private def box17503_15_gram1267_left : Option (Grid 11) := box17503_15_gram1267_leftRows.map Grid.ofRows
private theorem box17503_15_gram1267_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1267_run16 0 0 8 10 (-109005771662428) false = box17503_15_gram1267_left := by decide +kernel

private def box17503_15_gram1267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1267_run16 0 0 8 10 (-109005771662428) true).map Grid.toRows)
private def box17503_15_gram1267_right : Option (Grid 11) := box17503_15_gram1267_rightRows.map Grid.ofRows
private theorem box17503_15_gram1267_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1267_run16 0 0 8 10 (-109005771662428) true = box17503_15_gram1267_right := by decide +kernel

private def box17503_15_gram1268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1267_left.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a94121a091a851a8718387a1a381a081))).map Grid.toRows)
private def box17503_15_gram1268_run0 : Option (Grid 11) := box17503_15_gram1268_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1268_run0_eq : (box17503_15_gram1267_left.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a94121a091a851a8718387a1a381a081)) = box17503_15_gram1268_run0 := by decide +kernel

private def box17503_15_gram1268_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1268_run0.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251))).map Grid.toRows)
private def box17503_15_gram1268_run8 : Option (Grid 11) := box17503_15_gram1268_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1268_run8_eq : (box17503_15_gram1268_run0.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251)) = box17503_15_gram1268_run8 := by decide +kernel

private theorem box17503_15_gram1268_run : box17503_15_gram1267_left.bind (run row17503Orientation.signs 16 0x312032a921a9927697a19381a2517251a94121a091a851a8718387a1a381a081) = box17503_15_gram1268_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x312032a921a9927697a19381a2517251a94121a091a851a8718387a1a381a081 box17503_15_gram1268_run0_eq (box17503_15_gram1268_run8_eq)

def box17503_15_gram1268 : Tree 11 := .close 16 0x312032a921a9927697a19381a2517251a94121a091a851a8718387a1a381a081
private theorem box17503_15_gram1268_checked : box17503_15_gram1268.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1267_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1268_run (by decide +kernel)

private def box17503_15_gram1269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1267_right.bind (run row17503Orientation.signs 8 0x709390a2a092709293729072976297a192a1a2717251325121a0321070a872969276a2857183a94397a187a175a192a193814381a2517251a94182a021a053a891a851a890a8a2859084718387a184a140a1a381a08182a0))).map Grid.toRows)
private def box17503_15_gram1269_run0 : Option (Grid 11) := box17503_15_gram1269_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1269_run0_eq : (box17503_15_gram1267_right.bind (run row17503Orientation.signs 8 0x709390a2a092709293729072976297a192a1a2717251325121a0321070a872969276a2857183a94397a187a175a192a193814381a2517251a94182a021a053a891a851a890a8a2859084718387a184a140a1a381a08182a0)) = box17503_15_gram1269_run0 := by decide +kernel

private def box17503_15_gram1269_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1269_run0.bind (run row17503Orientation.signs 8 0x709390a2a092709293729072976297a192a1a2717251325121a0321070a872969276a2857183a94397a187a175a192a193814381a2517251a94182a021a053a891a851a890a8a285))).map Grid.toRows)
private def box17503_15_gram1269_run8 : Option (Grid 11) := box17503_15_gram1269_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1269_run8_eq : (box17503_15_gram1269_run0.bind (run row17503Orientation.signs 8 0x709390a2a092709293729072976297a192a1a2717251325121a0321070a872969276a2857183a94397a187a175a192a193814381a2517251a94182a021a053a891a851a890a8a285)) = box17503_15_gram1269_run8 := by decide +kernel

private def box17503_15_gram1269_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1269_run8.bind (run row17503Orientation.signs 8 0x709390a2a092709293729072976297a192a1a2717251325121a0321070a872969276a2857183a94397a187a175a192a193814381a2517251))).map Grid.toRows)
private def box17503_15_gram1269_run16 : Option (Grid 11) := box17503_15_gram1269_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1269_run16_eq : (box17503_15_gram1269_run8.bind (run row17503Orientation.signs 8 0x709390a2a092709293729072976297a192a1a2717251325121a0321070a872969276a2857183a94397a187a175a192a193814381a2517251)) = box17503_15_gram1269_run16 := by decide +kernel

private def box17503_15_gram1269_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1269_run16.bind (run row17503Orientation.signs 8 0x709390a2a092709293729072976297a192a1a2717251325121a0321070a872969276a2857183a943))).map Grid.toRows)
private def box17503_15_gram1269_run24 : Option (Grid 11) := box17503_15_gram1269_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1269_run24_eq : (box17503_15_gram1269_run16.bind (run row17503Orientation.signs 8 0x709390a2a092709293729072976297a192a1a2717251325121a0321070a872969276a2857183a943)) = box17503_15_gram1269_run24 := by decide +kernel

private def box17503_15_gram1269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1269_run24.bind (run row17503Orientation.signs 8 0x709390a2a092709293729072976297a192a1a27172513251))).map Grid.toRows)
private def box17503_15_gram1269_run32 : Option (Grid 11) := box17503_15_gram1269_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1269_run32_eq : (box17503_15_gram1269_run24.bind (run row17503Orientation.signs 8 0x709390a2a092709293729072976297a192a1a27172513251)) = box17503_15_gram1269_run32 := by decide +kernel

private def box17503_15_gram1269_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1269_run32.bind (run row17503Orientation.signs 4 0x709390a2a0927092))).map Grid.toRows)
private def box17503_15_gram1269_run40 : Option (Grid 11) := box17503_15_gram1269_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1269_run40_eq : (box17503_15_gram1269_run32.bind (run row17503Orientation.signs 4 0x709390a2a0927092)) = box17503_15_gram1269_run40 := by decide +kernel

private theorem box17503_15_gram1269_run : box17503_15_gram1267_right.bind (run row17503Orientation.signs 44 0x709390a2a092709293729072976297a192a1a2717251325121a0321070a872969276a2857183a94397a187a175a192a193814381a2517251a94182a021a053a891a851a890a8a2859084718387a184a140a1a381a08182a0) = box17503_15_gram1269_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x709390a2a092709293729072976297a192a1a2717251325121a0321070a872969276a2857183a94397a187a175a192a193814381a2517251a94182a021a053a891a851a890a8a2859084718387a184a140a1a381a08182a0 box17503_15_gram1269_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x709390a2a092709293729072976297a192a1a2717251325121a0321070a872969276a2857183a94397a187a175a192a193814381a2517251a94182a021a053a891a851a890a8a285 box17503_15_gram1269_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x709390a2a092709293729072976297a192a1a2717251325121a0321070a872969276a2857183a94397a187a175a192a193814381a2517251 box17503_15_gram1269_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x709390a2a092709293729072976297a192a1a2717251325121a0321070a872969276a2857183a943 box17503_15_gram1269_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x709390a2a092709293729072976297a192a1a27172513251 box17503_15_gram1269_run32_eq (box17503_15_gram1269_run40_eq)))))

def box17503_15_gram1269 : Tree 11 := .close 44 0x709390a2a092709293729072976297a192a1a2717251325121a0321070a872969276a2857183a94397a187a175a192a193814381a2517251a94182a021a053a891a851a890a8a2859084718387a184a140a1a381a08182a0
private theorem box17503_15_gram1269_checked : box17503_15_gram1269.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1267_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1269_run (by decide +kernel)

def box17503_15_gram1267 : Tree 11 := .split 21 0x75a17183a25121a087a575a1a25121a07183a25121a087a575a1718387a575a151a891a4718387a1a081 8 10 (-109005771662428) box17503_15_gram1268 box17503_15_gram1269
private theorem box17503_15_gram1267_checked : box17503_15_gram1267.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1263_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1267_run box17503_15_gram1267_left_eq box17503_15_gram1267_right_eq box17503_15_gram1268_checked box17503_15_gram1269_checked

def box17503_15_gram1263 : Tree 11 := .split 6 0xa081a251a03151a8a3818031 1 10 (121284412105608) box17503_15_gram1264 box17503_15_gram1267
private theorem box17503_15_gram1263_checked : box17503_15_gram1263.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1262_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1263_run box17503_15_gram1263_left_eq box17503_15_gram1263_right_eq box17503_15_gram1264_checked box17503_15_gram1267_checked

private def box17503_15_gram1270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1262_right.bind (run row17503Orientation.signs 8 0x519895a8954354a193814381a94153a891a851a8718387a184a1a381a08184318031))).map Grid.toRows)
private def box17503_15_gram1270_run0 : Option (Grid 11) := box17503_15_gram1270_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1270_run0_eq : (box17503_15_gram1262_right.bind (run row17503Orientation.signs 8 0x519895a8954354a193814381a94153a891a851a8718387a184a1a381a08184318031)) = box17503_15_gram1270_run0 := by decide +kernel

private def box17503_15_gram1270_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1270_run0.bind (run row17503Orientation.signs 8 0x519895a8954354a193814381a94153a891a8))).map Grid.toRows)
private def box17503_15_gram1270_run8 : Option (Grid 11) := box17503_15_gram1270_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1270_run8_eq : (box17503_15_gram1270_run0.bind (run row17503Orientation.signs 8 0x519895a8954354a193814381a94153a891a8)) = box17503_15_gram1270_run8 := by decide +kernel

private def box17503_15_gram1270_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1270_run8.bind (run row17503Orientation.signs 1 0x5198))).map Grid.toRows)
private def box17503_15_gram1270_run16 : Option (Grid 11) := box17503_15_gram1270_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1270_run16_eq : (box17503_15_gram1270_run8.bind (run row17503Orientation.signs 1 0x5198)) = box17503_15_gram1270_run16 := by decide +kernel

private theorem box17503_15_gram1270_run : box17503_15_gram1262_right.bind (run row17503Orientation.signs 17 0x519895a8954354a193814381a94153a891a851a8718387a184a1a381a08184318031) = box17503_15_gram1270_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x519895a8954354a193814381a94153a891a851a8718387a184a1a381a08184318031 box17503_15_gram1270_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x519895a8954354a193814381a94153a891a8 box17503_15_gram1270_run8_eq (box17503_15_gram1270_run16_eq))

private def box17503_15_gram1270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1270_run16 0 0 1 10 (121284412105608) false).map Grid.toRows)
private def box17503_15_gram1270_left : Option (Grid 11) := box17503_15_gram1270_leftRows.map Grid.ofRows
private theorem box17503_15_gram1270_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1270_run16 0 0 1 10 (121284412105608) false = box17503_15_gram1270_left := by decide +kernel

private def box17503_15_gram1270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1270_run16 0 0 1 10 (121284412105608) true).map Grid.toRows)
private def box17503_15_gram1270_right : Option (Grid 11) := box17503_15_gram1270_rightRows.map Grid.ofRows
private theorem box17503_15_gram1270_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1270_run16 0 0 1 10 (121284412105608) true = box17503_15_gram1270_right := by decide +kernel

private def box17503_15_gram1271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1270_left.bind (run row17503Orientation.signs 8 0xa2512150504340314381a03153a851a884a154a140a1a381))).map Grid.toRows)
private def box17503_15_gram1271_run0 : Option (Grid 11) := box17503_15_gram1271_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1271_run0_eq : (box17503_15_gram1270_left.bind (run row17503Orientation.signs 8 0xa2512150504340314381a03153a851a884a154a140a1a381)) = box17503_15_gram1271_run0 := by decide +kernel

private def box17503_15_gram1271_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1271_run0.bind (run row17503Orientation.signs 4 0xa251215050434031))).map Grid.toRows)
private def box17503_15_gram1271_run8 : Option (Grid 11) := box17503_15_gram1271_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1271_run8_eq : (box17503_15_gram1271_run0.bind (run row17503Orientation.signs 4 0xa251215050434031)) = box17503_15_gram1271_run8 := by decide +kernel

private theorem box17503_15_gram1271_run : box17503_15_gram1270_left.bind (run row17503Orientation.signs 12 0xa2512150504340314381a03153a851a884a154a140a1a381) = box17503_15_gram1271_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa2512150504340314381a03153a851a884a154a140a1a381 box17503_15_gram1271_run0_eq (box17503_15_gram1271_run8_eq)

private def box17503_15_gram1271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1271_run8 0 0 8 10 (-109005771662428) false).map Grid.toRows)
private def box17503_15_gram1271_left : Option (Grid 11) := box17503_15_gram1271_leftRows.map Grid.ofRows
private theorem box17503_15_gram1271_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1271_run8 0 0 8 10 (-109005771662428) false = box17503_15_gram1271_left := by decide +kernel

private def box17503_15_gram1271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1271_run8 0 0 8 10 (-109005771662428) true).map Grid.toRows)
private def box17503_15_gram1271_right : Option (Grid 11) := box17503_15_gram1271_rightRows.map Grid.ofRows
private theorem box17503_15_gram1271_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1271_run8 0 0 8 10 (-109005771662428) true = box17503_15_gram1271_right := by decide +kernel

private def box17503_15_gram1272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1271_left.bind (run row17503Orientation.signs 8 0x2176619472516480213061203210605275a1867165713251502121303210619471835043325121a064a987a575a154a140a1a0814351a251a941a03153a891a861a851a8718387a1a381))).map Grid.toRows)
private def box17503_15_gram1272_run0 : Option (Grid 11) := box17503_15_gram1272_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1272_run0_eq : (box17503_15_gram1271_left.bind (run row17503Orientation.signs 8 0x2176619472516480213061203210605275a1867165713251502121303210619471835043325121a064a987a575a154a140a1a0814351a251a941a03153a891a861a851a8718387a1a381)) = box17503_15_gram1272_run0 := by decide +kernel

private def box17503_15_gram1272_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1272_run0.bind (run row17503Orientation.signs 8 0x2176619472516480213061203210605275a1867165713251502121303210619471835043325121a064a987a575a154a140a1a0814351a251a941))).map Grid.toRows)
private def box17503_15_gram1272_run8 : Option (Grid 11) := box17503_15_gram1272_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1272_run8_eq : (box17503_15_gram1272_run0.bind (run row17503Orientation.signs 8 0x2176619472516480213061203210605275a1867165713251502121303210619471835043325121a064a987a575a154a140a1a0814351a251a941)) = box17503_15_gram1272_run8 := by decide +kernel

private def box17503_15_gram1272_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1272_run8.bind (run row17503Orientation.signs 8 0x2176619472516480213061203210605275a1867165713251502121303210619471835043325121a064a9))).map Grid.toRows)
private def box17503_15_gram1272_run16 : Option (Grid 11) := box17503_15_gram1272_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1272_run16_eq : (box17503_15_gram1272_run8.bind (run row17503Orientation.signs 8 0x2176619472516480213061203210605275a1867165713251502121303210619471835043325121a064a9)) = box17503_15_gram1272_run16 := by decide +kernel

private def box17503_15_gram1272_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1272_run16.bind (run row17503Orientation.signs 8 0x2176619472516480213061203210605275a18671657132515021))).map Grid.toRows)
private def box17503_15_gram1272_run24 : Option (Grid 11) := box17503_15_gram1272_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1272_run24_eq : (box17503_15_gram1272_run16.bind (run row17503Orientation.signs 8 0x2176619472516480213061203210605275a18671657132515021)) = box17503_15_gram1272_run24 := by decide +kernel

private def box17503_15_gram1272_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1272_run24.bind (run row17503Orientation.signs 5 0x21766194725164802130))).map Grid.toRows)
private def box17503_15_gram1272_run32 : Option (Grid 11) := box17503_15_gram1272_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1272_run32_eq : (box17503_15_gram1272_run24.bind (run row17503Orientation.signs 5 0x21766194725164802130)) = box17503_15_gram1272_run32 := by decide +kernel

private theorem box17503_15_gram1272_run : box17503_15_gram1271_left.bind (run row17503Orientation.signs 37 0x2176619472516480213061203210605275a1867165713251502121303210619471835043325121a064a987a575a154a140a1a0814351a251a941a03153a891a861a851a8718387a1a381) = box17503_15_gram1272_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x2176619472516480213061203210605275a1867165713251502121303210619471835043325121a064a987a575a154a140a1a0814351a251a941a03153a891a861a851a8718387a1a381 box17503_15_gram1272_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x2176619472516480213061203210605275a1867165713251502121303210619471835043325121a064a987a575a154a140a1a0814351a251a941 box17503_15_gram1272_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x2176619472516480213061203210605275a1867165713251502121303210619471835043325121a064a9 box17503_15_gram1272_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x2176619472516480213061203210605275a18671657132515021 box17503_15_gram1272_run24_eq (box17503_15_gram1272_run32_eq))))

def box17503_15_gram1272 : Tree 11 := .close 37 0x2176619472516480213061203210605275a1867165713251502121303210619471835043325121a064a987a575a154a140a1a0814351a251a941a03153a891a861a851a8718387a1a381
private theorem box17503_15_gram1272_checked : box17503_15_gram1272.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1271_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1272_run (by decide +kernel)

private def box17503_15_gram1273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1271_right.bind (run row17503Orientation.signs 8 0x21766194718364536592637287a192a1a25172513251213061203210729692767183976297a187a175a192a1a25172513251213032107183605275a132512130321095a887a57183504375a154a143813251a94121a053a891a851a887a384a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram1273_run0 : Option (Grid 11) := box17503_15_gram1273_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1273_run0_eq : (box17503_15_gram1271_right.bind (run row17503Orientation.signs 8 0x21766194718364536592637287a192a1a25172513251213061203210729692767183976297a187a175a192a1a25172513251213032107183605275a132512130321095a887a57183504375a154a143813251a94121a053a891a851a887a384a140a1a381a081)) = box17503_15_gram1273_run0 := by decide +kernel

private def box17503_15_gram1273_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1273_run0.bind (run row17503Orientation.signs 8 0x21766194718364536592637287a192a1a25172513251213061203210729692767183976297a187a175a192a1a25172513251213032107183605275a132512130321095a887a57183504375a154a143813251a94121a0))).map Grid.toRows)
private def box17503_15_gram1273_run8 : Option (Grid 11) := box17503_15_gram1273_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1273_run8_eq : (box17503_15_gram1273_run0.bind (run row17503Orientation.signs 8 0x21766194718364536592637287a192a1a25172513251213061203210729692767183976297a187a175a192a1a25172513251213032107183605275a132512130321095a887a57183504375a154a143813251a94121a0)) = box17503_15_gram1273_run8 := by decide +kernel

private def box17503_15_gram1273_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1273_run8.bind (run row17503Orientation.signs 8 0x21766194718364536592637287a192a1a25172513251213061203210729692767183976297a187a175a192a1a25172513251213032107183605275a132512130321095a887a5))).map Grid.toRows)
private def box17503_15_gram1273_run16 : Option (Grid 11) := box17503_15_gram1273_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1273_run16_eq : (box17503_15_gram1273_run8.bind (run row17503Orientation.signs 8 0x21766194718364536592637287a192a1a25172513251213061203210729692767183976297a187a175a192a1a25172513251213032107183605275a132512130321095a887a5)) = box17503_15_gram1273_run16 := by decide +kernel

private def box17503_15_gram1273_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1273_run16.bind (run row17503Orientation.signs 8 0x21766194718364536592637287a192a1a25172513251213061203210729692767183976297a187a175a192a1a2517251325121303210))).map Grid.toRows)
private def box17503_15_gram1273_run24 : Option (Grid 11) := box17503_15_gram1273_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1273_run24_eq : (box17503_15_gram1273_run16.bind (run row17503Orientation.signs 8 0x21766194718364536592637287a192a1a25172513251213061203210729692767183976297a187a175a192a1a2517251325121303210)) = box17503_15_gram1273_run24 := by decide +kernel

private def box17503_15_gram1273_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1273_run24.bind (run row17503Orientation.signs 8 0x21766194718364536592637287a192a1a25172513251213061203210729692767183976297a1))).map Grid.toRows)
private def box17503_15_gram1273_run32 : Option (Grid 11) := box17503_15_gram1273_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1273_run32_eq : (box17503_15_gram1273_run24.bind (run row17503Orientation.signs 8 0x21766194718364536592637287a192a1a25172513251213061203210729692767183976297a1)) = box17503_15_gram1273_run32 := by decide +kernel

private def box17503_15_gram1273_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1273_run32.bind (run row17503Orientation.signs 8 0x21766194718364536592637287a192a1a25172513251))).map Grid.toRows)
private def box17503_15_gram1273_run40 : Option (Grid 11) := box17503_15_gram1273_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1273_run40_eq : (box17503_15_gram1273_run32.bind (run row17503Orientation.signs 8 0x21766194718364536592637287a192a1a25172513251)) = box17503_15_gram1273_run40 := by decide +kernel

private def box17503_15_gram1273_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1273_run40.bind (run row17503Orientation.signs 3 0x217661947183))).map Grid.toRows)
private def box17503_15_gram1273_run48 : Option (Grid 11) := box17503_15_gram1273_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1273_run48_eq : (box17503_15_gram1273_run40.bind (run row17503Orientation.signs 3 0x217661947183)) = box17503_15_gram1273_run48 := by decide +kernel

private theorem box17503_15_gram1273_run : box17503_15_gram1271_right.bind (run row17503Orientation.signs 51 0x21766194718364536592637287a192a1a25172513251213061203210729692767183976297a187a175a192a1a25172513251213032107183605275a132512130321095a887a57183504375a154a143813251a94121a053a891a851a887a384a140a1a381a081) = box17503_15_gram1273_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x21766194718364536592637287a192a1a25172513251213061203210729692767183976297a187a175a192a1a25172513251213032107183605275a132512130321095a887a57183504375a154a143813251a94121a053a891a851a887a384a140a1a381a081 box17503_15_gram1273_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x21766194718364536592637287a192a1a25172513251213061203210729692767183976297a187a175a192a1a25172513251213032107183605275a132512130321095a887a57183504375a154a143813251a94121a0 box17503_15_gram1273_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x21766194718364536592637287a192a1a25172513251213061203210729692767183976297a187a175a192a1a25172513251213032107183605275a132512130321095a887a5 box17503_15_gram1273_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x21766194718364536592637287a192a1a25172513251213061203210729692767183976297a187a175a192a1a2517251325121303210 box17503_15_gram1273_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x21766194718364536592637287a192a1a25172513251213061203210729692767183976297a1 box17503_15_gram1273_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x21766194718364536592637287a192a1a25172513251 box17503_15_gram1273_run40_eq (box17503_15_gram1273_run48_eq))))))

def box17503_15_gram1273 : Tree 11 := .close 51 0x21766194718364536592637287a192a1a25172513251213061203210729692767183976297a187a175a192a1a25172513251213032107183605275a132512130321095a887a57183504375a154a143813251a94121a053a891a851a887a384a140a1a381a081
private theorem box17503_15_gram1273_checked : box17503_15_gram1273.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1271_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1273_run (by decide +kernel)

def box17503_15_gram1271 : Tree 11 := .split 12 0xa2512150504340314381a03153a851a884a154a140a1a381 8 10 (-109005771662428) box17503_15_gram1272 box17503_15_gram1273
private theorem box17503_15_gram1271_checked : box17503_15_gram1271.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1270_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1271_run box17503_15_gram1271_left_eq box17503_15_gram1271_right_eq box17503_15_gram1272_checked box17503_15_gram1273_checked

private def box17503_15_gram1274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1270_right.bind (run row17503Orientation.signs 8 0x6194504375a154a164a951989081a94195a891a891a4718387a1a081a941a031))).map Grid.toRows)
private def box17503_15_gram1274_run0 : Option (Grid 11) := box17503_15_gram1274_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1274_run0_eq : (box17503_15_gram1270_right.bind (run row17503Orientation.signs 8 0x6194504375a154a164a951989081a94195a891a891a4718387a1a081a941a031)) = box17503_15_gram1274_run0 := by decide +kernel

private def box17503_15_gram1274_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1274_run0.bind (run row17503Orientation.signs 8 0x6194504375a154a164a951989081a941))).map Grid.toRows)
private def box17503_15_gram1274_run8 : Option (Grid 11) := box17503_15_gram1274_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1274_run8_eq : (box17503_15_gram1274_run0.bind (run row17503Orientation.signs 8 0x6194504375a154a164a951989081a941)) = box17503_15_gram1274_run8 := by decide +kernel

private theorem box17503_15_gram1274_run : box17503_15_gram1270_right.bind (run row17503Orientation.signs 16 0x6194504375a154a164a951989081a94195a891a891a4718387a1a081a941a031) = box17503_15_gram1274_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x6194504375a154a164a951989081a94195a891a891a4718387a1a081a941a031 box17503_15_gram1274_run0_eq (box17503_15_gram1274_run8_eq)

private def box17503_15_gram1274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1274_run8 0 0 8 10 (-109005771662428) false).map Grid.toRows)
private def box17503_15_gram1274_left : Option (Grid 11) := box17503_15_gram1274_leftRows.map Grid.ofRows
private theorem box17503_15_gram1274_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1274_run8 0 0 8 10 (-109005771662428) false = box17503_15_gram1274_left := by decide +kernel

private def box17503_15_gram1274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1274_run8 0 0 8 10 (-109005771662428) true).map Grid.toRows)
private def box17503_15_gram1274_right : Option (Grid 11) := box17503_15_gram1274_rightRows.map Grid.ofRows
private theorem box17503_15_gram1274_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1274_run8 0 0 8 10 (-109005771662428) true = box17503_15_gram1274_right := by decide +kernel

private def box17503_15_gram1275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1274_left.bind (run row17503Orientation.signs 8 0x8640863086106310619460846052867165714031648061206194504360526571435140316480215061945043605275a154a165714351503153a891a861a851a886a7718387a184a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram1275_run0 : Option (Grid 11) := box17503_15_gram1275_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1275_run0_eq : (box17503_15_gram1274_left.bind (run row17503Orientation.signs 8 0x8640863086106310619460846052867165714031648061206194504360526571435140316480215061945043605275a154a165714351503153a891a861a851a886a7718387a184a140a1a381a081)) = box17503_15_gram1275_run0 := by decide +kernel

private def box17503_15_gram1275_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1275_run0.bind (run row17503Orientation.signs 8 0x8640863086106310619460846052867165714031648061206194504360526571435140316480215061945043605275a154a165714351503153a891a861a8))).map Grid.toRows)
private def box17503_15_gram1275_run8 : Option (Grid 11) := box17503_15_gram1275_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1275_run8_eq : (box17503_15_gram1275_run0.bind (run row17503Orientation.signs 8 0x8640863086106310619460846052867165714031648061206194504360526571435140316480215061945043605275a154a165714351503153a891a861a8)) = box17503_15_gram1275_run8 := by decide +kernel

private def box17503_15_gram1275_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1275_run8.bind (run row17503Orientation.signs 8 0x86408630861063106194608460528671657140316480612061945043605265714351403164802150619450436052))).map Grid.toRows)
private def box17503_15_gram1275_run16 : Option (Grid 11) := box17503_15_gram1275_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1275_run16_eq : (box17503_15_gram1275_run8.bind (run row17503Orientation.signs 8 0x86408630861063106194608460528671657140316480612061945043605265714351403164802150619450436052)) = box17503_15_gram1275_run16 := by decide +kernel

private def box17503_15_gram1275_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1275_run16.bind (run row17503Orientation.signs 8 0x864086308610631061946084605286716571403164806120619450436052))).map Grid.toRows)
private def box17503_15_gram1275_run24 : Option (Grid 11) := box17503_15_gram1275_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1275_run24_eq : (box17503_15_gram1275_run16.bind (run row17503Orientation.signs 8 0x864086308610631061946084605286716571403164806120619450436052)) = box17503_15_gram1275_run24 := by decide +kernel

private def box17503_15_gram1275_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1275_run24.bind (run row17503Orientation.signs 7 0x8640863086106310619460846052))).map Grid.toRows)
private def box17503_15_gram1275_run32 : Option (Grid 11) := box17503_15_gram1275_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1275_run32_eq : (box17503_15_gram1275_run24.bind (run row17503Orientation.signs 7 0x8640863086106310619460846052)) = box17503_15_gram1275_run32 := by decide +kernel

private theorem box17503_15_gram1275_run : box17503_15_gram1274_left.bind (run row17503Orientation.signs 39 0x8640863086106310619460846052867165714031648061206194504360526571435140316480215061945043605275a154a165714351503153a891a861a851a886a7718387a184a140a1a381a081) = box17503_15_gram1275_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x8640863086106310619460846052867165714031648061206194504360526571435140316480215061945043605275a154a165714351503153a891a861a851a886a7718387a184a140a1a381a081 box17503_15_gram1275_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x8640863086106310619460846052867165714031648061206194504360526571435140316480215061945043605275a154a165714351503153a891a861a8 box17503_15_gram1275_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x86408630861063106194608460528671657140316480612061945043605265714351403164802150619450436052 box17503_15_gram1275_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x864086308610631061946084605286716571403164806120619450436052 box17503_15_gram1275_run24_eq (box17503_15_gram1275_run32_eq))))

def box17503_15_gram1275 : Tree 11 := .close 39 0x8640863086106310619460846052867165714031648061206194504360526571435140316480215061945043605275a154a165714351503153a891a861a851a886a7718387a184a140a1a381a081
private theorem box17503_15_gram1275_checked : box17503_15_gram1275.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1274_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1275_run (by decide +kernel)

private def box17503_15_gram1276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1274_right.bind (run row17503Orientation.signs 8 0x409690766084706260525042657172618690648086302130612063103210429690766194605297a175a192a170a16571a2514251325121a0648061206194718350436052867165714351a25121a06480612087a561945043605275a154a140a1a081867165714351a251a0315031215053a891a861a851a850a884a1a381))).map Grid.toRows)
private def box17503_15_gram1276_run0 : Option (Grid 11) := box17503_15_gram1276_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1276_run0_eq : (box17503_15_gram1274_right.bind (run row17503Orientation.signs 8 0x409690766084706260525042657172618690648086302130612063103210429690766194605297a175a192a170a16571a2514251325121a0648061206194718350436052867165714351a25121a06480612087a561945043605275a154a140a1a081867165714351a251a0315031215053a891a861a851a850a884a1a381)) = box17503_15_gram1276_run0 := by decide +kernel

private def box17503_15_gram1276_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1276_run0.bind (run row17503Orientation.signs 8 0x409690766084706260525042657172618690648086302130612063103210429690766194605297a175a192a170a16571a2514251325121a0648061206194718350436052867165714351a25121a06480612087a561945043605275a154a140a1a081867165714351a251a0315031))).map Grid.toRows)
private def box17503_15_gram1276_run8 : Option (Grid 11) := box17503_15_gram1276_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1276_run8_eq : (box17503_15_gram1276_run0.bind (run row17503Orientation.signs 8 0x409690766084706260525042657172618690648086302130612063103210429690766194605297a175a192a170a16571a2514251325121a0648061206194718350436052867165714351a25121a06480612087a561945043605275a154a140a1a081867165714351a251a0315031)) = box17503_15_gram1276_run8 := by decide +kernel

private def box17503_15_gram1276_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1276_run8.bind (run row17503Orientation.signs 8 0x409690766084706260525042657172618690648086302130612063103210429690766194605297a175a192a170a16571a2514251325121a0648061206194718350436052867165714351a25121a06480612087a561945043605275a154a1))).map Grid.toRows)
private def box17503_15_gram1276_run16 : Option (Grid 11) := box17503_15_gram1276_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1276_run16_eq : (box17503_15_gram1276_run8.bind (run row17503Orientation.signs 8 0x409690766084706260525042657172618690648086302130612063103210429690766194605297a175a192a170a16571a2514251325121a0648061206194718350436052867165714351a25121a06480612087a561945043605275a154a1)) = box17503_15_gram1276_run16 := by decide +kernel

private def box17503_15_gram1276_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1276_run16.bind (run row17503Orientation.signs 8 0x409690766084706260525042657172618690648086302130612063103210429690766194605297a175a192a170a16571a2514251325121a0648061206194718350436052867165714351a25121a0))).map Grid.toRows)
private def box17503_15_gram1276_run24 : Option (Grid 11) := box17503_15_gram1276_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1276_run24_eq : (box17503_15_gram1276_run16.bind (run row17503Orientation.signs 8 0x409690766084706260525042657172618690648086302130612063103210429690766194605297a175a192a170a16571a2514251325121a0648061206194718350436052867165714351a25121a0)) = box17503_15_gram1276_run24 := by decide +kernel

private def box17503_15_gram1276_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1276_run24.bind (run row17503Orientation.signs 8 0x409690766084706260525042657172618690648086302130612063103210429690766194605297a175a192a170a16571a2514251325121a0648061206194))).map Grid.toRows)
private def box17503_15_gram1276_run32 : Option (Grid 11) := box17503_15_gram1276_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1276_run32_eq : (box17503_15_gram1276_run24.bind (run row17503Orientation.signs 8 0x409690766084706260525042657172618690648086302130612063103210429690766194605297a175a192a170a16571a2514251325121a0648061206194)) = box17503_15_gram1276_run32 := by decide +kernel

private def box17503_15_gram1276_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1276_run32.bind (run row17503Orientation.signs 8 0x409690766084706260525042657172618690648086302130612063103210429690766194605297a175a192a170a1))).map Grid.toRows)
private def box17503_15_gram1276_run40 : Option (Grid 11) := box17503_15_gram1276_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1276_run40_eq : (box17503_15_gram1276_run32.bind (run row17503Orientation.signs 8 0x409690766084706260525042657172618690648086302130612063103210429690766194605297a175a192a170a1)) = box17503_15_gram1276_run40 := by decide +kernel

private def box17503_15_gram1276_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1276_run40.bind (run row17503Orientation.signs 8 0x409690766084706260525042657172618690648086302130612063103210))).map Grid.toRows)
private def box17503_15_gram1276_run48 : Option (Grid 11) := box17503_15_gram1276_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1276_run48_eq : (box17503_15_gram1276_run40.bind (run row17503Orientation.signs 8 0x409690766084706260525042657172618690648086302130612063103210)) = box17503_15_gram1276_run48 := by decide +kernel

private def box17503_15_gram1276_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1276_run48.bind (run row17503Orientation.signs 7 0x4096907660847062605250426571))).map Grid.toRows)
private def box17503_15_gram1276_run56 : Option (Grid 11) := box17503_15_gram1276_run56Rows.map Grid.ofRows
private theorem box17503_15_gram1276_run56_eq : (box17503_15_gram1276_run48.bind (run row17503Orientation.signs 7 0x4096907660847062605250426571)) = box17503_15_gram1276_run56 := by decide +kernel

private theorem box17503_15_gram1276_run : box17503_15_gram1274_right.bind (run row17503Orientation.signs 63 0x409690766084706260525042657172618690648086302130612063103210429690766194605297a175a192a170a16571a2514251325121a0648061206194718350436052867165714351a25121a06480612087a561945043605275a154a140a1a081867165714351a251a0315031215053a891a861a851a850a884a1a381) = box17503_15_gram1276_run56 :=
  run_from_eq row17503Orientation.signs 8 55 0x409690766084706260525042657172618690648086302130612063103210429690766194605297a175a192a170a16571a2514251325121a0648061206194718350436052867165714351a25121a06480612087a561945043605275a154a140a1a081867165714351a251a0315031215053a891a861a851a850a884a1a381 box17503_15_gram1276_run0_eq (run_from_eq row17503Orientation.signs 8 47 0x409690766084706260525042657172618690648086302130612063103210429690766194605297a175a192a170a16571a2514251325121a0648061206194718350436052867165714351a25121a06480612087a561945043605275a154a140a1a081867165714351a251a0315031 box17503_15_gram1276_run8_eq (run_from_eq row17503Orientation.signs 8 39 0x409690766084706260525042657172618690648086302130612063103210429690766194605297a175a192a170a16571a2514251325121a0648061206194718350436052867165714351a25121a06480612087a561945043605275a154a1 box17503_15_gram1276_run16_eq (run_from_eq row17503Orientation.signs 8 31 0x409690766084706260525042657172618690648086302130612063103210429690766194605297a175a192a170a16571a2514251325121a0648061206194718350436052867165714351a25121a0 box17503_15_gram1276_run24_eq (run_from_eq row17503Orientation.signs 8 23 0x409690766084706260525042657172618690648086302130612063103210429690766194605297a175a192a170a16571a2514251325121a0648061206194 box17503_15_gram1276_run32_eq (run_from_eq row17503Orientation.signs 8 15 0x409690766084706260525042657172618690648086302130612063103210429690766194605297a175a192a170a1 box17503_15_gram1276_run40_eq (run_from_eq row17503Orientation.signs 8 7 0x409690766084706260525042657172618690648086302130612063103210 box17503_15_gram1276_run48_eq (box17503_15_gram1276_run56_eq)))))))

def box17503_15_gram1276 : Tree 11 := .close 63 0x409690766084706260525042657172618690648086302130612063103210429690766194605297a175a192a170a16571a2514251325121a0648061206194718350436052867165714351a25121a06480612087a561945043605275a154a140a1a081867165714351a251a0315031215053a891a861a851a850a884a1a381
private theorem box17503_15_gram1276_checked : box17503_15_gram1276.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1274_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1276_run (by decide +kernel)

def box17503_15_gram1274 : Tree 11 := .split 16 0x6194504375a154a164a951989081a94195a891a891a4718387a1a081a941a031 8 10 (-109005771662428) box17503_15_gram1275 box17503_15_gram1276
private theorem box17503_15_gram1274_checked : box17503_15_gram1274.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1270_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1274_run box17503_15_gram1274_left_eq box17503_15_gram1274_right_eq box17503_15_gram1275_checked box17503_15_gram1276_checked

def box17503_15_gram1270 : Tree 11 := .split 17 0x519895a8954354a193814381a94153a891a851a8718387a184a1a381a08184318031 1 10 (121284412105608) box17503_15_gram1271 box17503_15_gram1274
private theorem box17503_15_gram1270_checked : box17503_15_gram1270.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1262_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1270_run box17503_15_gram1270_left_eq box17503_15_gram1270_right_eq box17503_15_gram1271_checked box17503_15_gram1274_checked

def box17503_15_gram1262 : Tree 11 := .split 2 0x90a1a941 1 8 (165292165390749) box17503_15_gram1263 box17503_15_gram1270
private theorem box17503_15_gram1262_checked : box17503_15_gram1262.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1256_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1262_run box17503_15_gram1262_left_eq box17503_15_gram1262_right_eq box17503_15_gram1263_checked box17503_15_gram1270_checked

def box17503_15_gram1256 : Tree 11 := .split 5 0x903191a891a451a4a081 8 10 (-115145091884018) box17503_15_gram1257 box17503_15_gram1262
theorem box17503_15_gram1256_checked : box17503_15_gram1256.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1232_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1256_run box17503_15_gram1256_left_eq box17503_15_gram1256_right_eq box17503_15_gram1257_checked box17503_15_gram1262_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
