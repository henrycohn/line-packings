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
private def box17503_11_gram1376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1358_right.bind (run row17503Orientation.signs 3 0x938191a451a4))).map Grid.toRows)
private def box17503_11_gram1376_run0 : Option (Grid 11) := box17503_11_gram1376_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1376_run0_eq : (box17503_11_gram1358_right.bind (run row17503Orientation.signs 3 0x938191a451a4)) = box17503_11_gram1376_run0 := by decide +kernel

private theorem box17503_11_gram1376_run : box17503_11_gram1358_right.bind (run row17503Orientation.signs 3 0x938191a451a4) = box17503_11_gram1376_run0 :=
  box17503_11_gram1376_run0_eq

private def box17503_11_gram1376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1376_run0 0 0 8 10 (-87089276379344) false).map Grid.toRows)
private def box17503_11_gram1376_left : Option (Grid 11) := box17503_11_gram1376_leftRows.map Grid.ofRows
private theorem box17503_11_gram1376_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1376_run0 0 0 8 10 (-87089276379344) false = box17503_11_gram1376_left := by decide +kernel

private def box17503_11_gram1376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1376_run0 0 0 8 10 (-87089276379344) true).map Grid.toRows)
private def box17503_11_gram1376_right : Option (Grid 11) := box17503_11_gram1376_rightRows.map Grid.ofRows
private theorem box17503_11_gram1376_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1376_run0 0 0 8 10 (-87089276379344) true = box17503_11_gram1376_right := by decide +kernel

private def box17503_11_gram1377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1376_left.bind (run row17503Orientation.signs 7 0x54a1903153a891a851a8a981a381))).map Grid.toRows)
private def box17503_11_gram1377_run0 : Option (Grid 11) := box17503_11_gram1377_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1377_run0_eq : (box17503_11_gram1376_left.bind (run row17503Orientation.signs 7 0x54a1903153a891a851a8a981a381)) = box17503_11_gram1377_run0 := by decide +kernel

private theorem box17503_11_gram1377_run : box17503_11_gram1376_left.bind (run row17503Orientation.signs 7 0x54a1903153a891a851a8a981a381) = box17503_11_gram1377_run0 :=
  box17503_11_gram1377_run0_eq

private def box17503_11_gram1377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1377_run0 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram1377_left : Option (Grid 11) := box17503_11_gram1377_leftRows.map Grid.ofRows
private theorem box17503_11_gram1377_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1377_run0 0 0 1 8 (163049309957412) false = box17503_11_gram1377_left := by decide +kernel

private def box17503_11_gram1377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1377_run0 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram1377_right : Option (Grid 11) := box17503_11_gram1377_rightRows.map Grid.ofRows
private theorem box17503_11_gram1377_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1377_run0 0 0 1 8 (163049309957412) true = box17503_11_gram1377_right := by decide +kernel

private def box17503_11_gram1378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1377_left.bind (run row17503Orientation.signs 7 0x438151a8954384a1938143818031))).map Grid.toRows)
private def box17503_11_gram1378_run0 : Option (Grid 11) := box17503_11_gram1378_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1378_run0_eq : (box17503_11_gram1377_left.bind (run row17503Orientation.signs 7 0x438151a8954384a1938143818031)) = box17503_11_gram1378_run0 := by decide +kernel

private theorem box17503_11_gram1378_run : box17503_11_gram1377_left.bind (run row17503Orientation.signs 7 0x438151a8954384a1938143818031) = box17503_11_gram1378_run0 :=
  box17503_11_gram1378_run0_eq

private def box17503_11_gram1378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1378_run0 0 0 1 10 (143232695550819) false).map Grid.toRows)
private def box17503_11_gram1378_left : Option (Grid 11) := box17503_11_gram1378_leftRows.map Grid.ofRows
private theorem box17503_11_gram1378_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1378_run0 0 0 1 10 (143232695550819) false = box17503_11_gram1378_left := by decide +kernel

private def box17503_11_gram1378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1378_run0 0 0 1 10 (143232695550819) true).map Grid.toRows)
private def box17503_11_gram1378_right : Option (Grid 11) := box17503_11_gram1378_rightRows.map Grid.ofRows
private theorem box17503_11_gram1378_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1378_run0 0 0 1 10 (143232695550819) true = box17503_11_gram1378_right := by decide +kernel

private def box17503_11_gram1379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1378_left.bind (run row17503Orientation.signs 8 0x60946084645390a286926592a092609263729052605254a192a16571a2717261a2517251213032a8519882956194908191806120321064a995a87296905275a192a19081a94121a09180a2857183905292a1908182a021a095a8a285a9436052438182a053a851a850a887a184a140a1a381a081a251))).map Grid.toRows)
private def box17503_11_gram1379_run0 : Option (Grid 11) := box17503_11_gram1379_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1379_run0_eq : (box17503_11_gram1378_left.bind (run row17503Orientation.signs 8 0x60946084645390a286926592a092609263729052605254a192a16571a2717261a2517251213032a8519882956194908191806120321064a995a87296905275a192a19081a94121a09180a2857183905292a1908182a021a095a8a285a9436052438182a053a851a850a887a184a140a1a381a081a251)) = box17503_11_gram1379_run0 := by decide +kernel

private def box17503_11_gram1379_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1379_run0.bind (run row17503Orientation.signs 8 0x60946084645390a286926592a092609263729052605254a192a16571a2717261a2517251213032a8519882956194908191806120321064a995a87296905275a192a19081a94121a09180a2857183905292a1908182a021a095a8a285a9436052438182a053a8))).map Grid.toRows)
private def box17503_11_gram1379_run8 : Option (Grid 11) := box17503_11_gram1379_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1379_run8_eq : (box17503_11_gram1379_run0.bind (run row17503Orientation.signs 8 0x60946084645390a286926592a092609263729052605254a192a16571a2717261a2517251213032a8519882956194908191806120321064a995a87296905275a192a19081a94121a09180a2857183905292a1908182a021a095a8a285a9436052438182a053a8)) = box17503_11_gram1379_run8 := by decide +kernel

private def box17503_11_gram1379_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1379_run8.bind (run row17503Orientation.signs 8 0x60946084645390a286926592a092609263729052605254a192a16571a2717261a2517251213032a8519882956194908191806120321064a995a87296905275a192a19081a94121a09180a2857183905292a1908182a0))).map Grid.toRows)
private def box17503_11_gram1379_run16 : Option (Grid 11) := box17503_11_gram1379_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1379_run16_eq : (box17503_11_gram1379_run8.bind (run row17503Orientation.signs 8 0x60946084645390a286926592a092609263729052605254a192a16571a2717261a2517251213032a8519882956194908191806120321064a995a87296905275a192a19081a94121a09180a2857183905292a1908182a0)) = box17503_11_gram1379_run16 := by decide +kernel

private def box17503_11_gram1379_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1379_run16.bind (run row17503Orientation.signs 8 0x60946084645390a286926592a092609263729052605254a192a16571a2717261a2517251213032a8519882956194908191806120321064a995a87296905275a192a19081a941))).map Grid.toRows)
private def box17503_11_gram1379_run24 : Option (Grid 11) := box17503_11_gram1379_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1379_run24_eq : (box17503_11_gram1379_run16.bind (run row17503Orientation.signs 8 0x60946084645390a286926592a092609263729052605254a192a16571a2717261a2517251213032a8519882956194908191806120321064a995a87296905275a192a19081a941)) = box17503_11_gram1379_run24 := by decide +kernel

private def box17503_11_gram1379_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1379_run24.bind (run row17503Orientation.signs 8 0x60946084645390a286926592a092609263729052605254a192a16571a2717261a2517251213032a85198829561949081918061203210))).map Grid.toRows)
private def box17503_11_gram1379_run32 : Option (Grid 11) := box17503_11_gram1379_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1379_run32_eq : (box17503_11_gram1379_run24.bind (run row17503Orientation.signs 8 0x60946084645390a286926592a092609263729052605254a192a16571a2717261a2517251213032a85198829561949081918061203210)) = box17503_11_gram1379_run32 := by decide +kernel

private def box17503_11_gram1379_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1379_run32.bind (run row17503Orientation.signs 8 0x60946084645390a286926592a092609263729052605254a192a16571a2717261a25172512130))).map Grid.toRows)
private def box17503_11_gram1379_run40 : Option (Grid 11) := box17503_11_gram1379_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1379_run40_eq : (box17503_11_gram1379_run32.bind (run row17503Orientation.signs 8 0x60946084645390a286926592a092609263729052605254a192a16571a2717261a25172512130)) = box17503_11_gram1379_run40 := by decide +kernel

private def box17503_11_gram1379_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1379_run40.bind (run row17503Orientation.signs 8 0x60946084645390a286926592a0926092637290526052))).map Grid.toRows)
private def box17503_11_gram1379_run48 : Option (Grid 11) := box17503_11_gram1379_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1379_run48_eq : (box17503_11_gram1379_run40.bind (run row17503Orientation.signs 8 0x60946084645390a286926592a0926092637290526052)) = box17503_11_gram1379_run48 := by decide +kernel

private def box17503_11_gram1379_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1379_run48.bind (run row17503Orientation.signs 3 0x609460846453))).map Grid.toRows)
private def box17503_11_gram1379_run56 : Option (Grid 11) := box17503_11_gram1379_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1379_run56_eq : (box17503_11_gram1379_run48.bind (run row17503Orientation.signs 3 0x609460846453)) = box17503_11_gram1379_run56 := by decide +kernel

private theorem box17503_11_gram1379_run : box17503_11_gram1378_left.bind (run row17503Orientation.signs 59 0x60946084645390a286926592a092609263729052605254a192a16571a2717261a2517251213032a8519882956194908191806120321064a995a87296905275a192a19081a94121a09180a2857183905292a1908182a021a095a8a285a9436052438182a053a851a850a887a184a140a1a381a081a251) = box17503_11_gram1379_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x60946084645390a286926592a092609263729052605254a192a16571a2717261a2517251213032a8519882956194908191806120321064a995a87296905275a192a19081a94121a09180a2857183905292a1908182a021a095a8a285a9436052438182a053a851a850a887a184a140a1a381a081a251 box17503_11_gram1379_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x60946084645390a286926592a092609263729052605254a192a16571a2717261a2517251213032a8519882956194908191806120321064a995a87296905275a192a19081a94121a09180a2857183905292a1908182a021a095a8a285a9436052438182a053a8 box17503_11_gram1379_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x60946084645390a286926592a092609263729052605254a192a16571a2717261a2517251213032a8519882956194908191806120321064a995a87296905275a192a19081a94121a09180a2857183905292a1908182a0 box17503_11_gram1379_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x60946084645390a286926592a092609263729052605254a192a16571a2717261a2517251213032a8519882956194908191806120321064a995a87296905275a192a19081a941 box17503_11_gram1379_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x60946084645390a286926592a092609263729052605254a192a16571a2717261a2517251213032a85198829561949081918061203210 box17503_11_gram1379_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x60946084645390a286926592a092609263729052605254a192a16571a2717261a25172512130 box17503_11_gram1379_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x60946084645390a286926592a0926092637290526052 box17503_11_gram1379_run48_eq (box17503_11_gram1379_run56_eq)))))))

def box17503_11_gram1379 : Tree 11 := .close 59 0x60946084645390a286926592a092609263729052605254a192a16571a2717261a2517251213032a8519882956194908191806120321064a995a87296905275a192a19081a94121a09180a2857183905292a1908182a021a095a8a285a9436052438182a053a851a850a887a184a140a1a381a081a251
private theorem box17503_11_gram1379_checked : box17503_11_gram1379.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1378_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1379_run (by decide +kernel)

private def box17503_11_gram1380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1378_right.bind (run row17503Orientation.signs 8 0x605260816571869065206120619460849062605275a1867165716480918021506120519861946084905260528671657164809180612095a86194a943905275a192a1938190818671a25164802150612064a995a8519891a46194a9436052438164a995a891a851a850a886a791a47183a94387a184a140a1a381a081))).map Grid.toRows)
private def box17503_11_gram1380_run0 : Option (Grid 11) := box17503_11_gram1380_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1380_run0_eq : (box17503_11_gram1378_right.bind (run row17503Orientation.signs 8 0x605260816571869065206120619460849062605275a1867165716480918021506120519861946084905260528671657164809180612095a86194a943905275a192a1938190818671a25164802150612064a995a8519891a46194a9436052438164a995a891a851a850a886a791a47183a94387a184a140a1a381a081)) = box17503_11_gram1380_run0 := by decide +kernel

private def box17503_11_gram1380_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1380_run0.bind (run row17503Orientation.signs 8 0x605260816571869065206120619460849062605275a1867165716480918021506120519861946084905260528671657164809180612095a86194a943905275a192a1938190818671a25164802150612064a995a8519891a46194a9436052438164a995a891a851a850a886a7))).map Grid.toRows)
private def box17503_11_gram1380_run8 : Option (Grid 11) := box17503_11_gram1380_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1380_run8_eq : (box17503_11_gram1380_run0.bind (run row17503Orientation.signs 8 0x605260816571869065206120619460849062605275a1867165716480918021506120519861946084905260528671657164809180612095a86194a943905275a192a1938190818671a25164802150612064a995a8519891a46194a9436052438164a995a891a851a850a886a7)) = box17503_11_gram1380_run8 := by decide +kernel

private def box17503_11_gram1380_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1380_run8.bind (run row17503Orientation.signs 8 0x605260816571869065206120619460849062605275a1867165716480918021506120519861946084905260528671657164809180612095a86194a943905275a192a1938190818671a25164802150612064a995a8519891a46194a943))).map Grid.toRows)
private def box17503_11_gram1380_run16 : Option (Grid 11) := box17503_11_gram1380_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1380_run16_eq : (box17503_11_gram1380_run8.bind (run row17503Orientation.signs 8 0x605260816571869065206120619460849062605275a1867165716480918021506120519861946084905260528671657164809180612095a86194a943905275a192a1938190818671a25164802150612064a995a8519891a46194a943)) = box17503_11_gram1380_run16 := by decide +kernel

private def box17503_11_gram1380_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1380_run16.bind (run row17503Orientation.signs 8 0x605260816571869065206120619460849062605275a1867165716480918021506120519861946084905260528671657164809180612095a86194a943905275a192a1938190818671a2516480))).map Grid.toRows)
private def box17503_11_gram1380_run24 : Option (Grid 11) := box17503_11_gram1380_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1380_run24_eq : (box17503_11_gram1380_run16.bind (run row17503Orientation.signs 8 0x605260816571869065206120619460849062605275a1867165716480918021506120519861946084905260528671657164809180612095a86194a943905275a192a1938190818671a2516480)) = box17503_11_gram1380_run24 := by decide +kernel

private def box17503_11_gram1380_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1380_run24.bind (run row17503Orientation.signs 8 0x605260816571869065206120619460849062605275a1867165716480918021506120519861946084905260528671657164809180612095a86194a943))).map Grid.toRows)
private def box17503_11_gram1380_run32 : Option (Grid 11) := box17503_11_gram1380_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1380_run32_eq : (box17503_11_gram1380_run24.bind (run row17503Orientation.signs 8 0x605260816571869065206120619460849062605275a1867165716480918021506120519861946084905260528671657164809180612095a86194a943)) = box17503_11_gram1380_run32 := by decide +kernel

private def box17503_11_gram1380_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1380_run32.bind (run row17503Orientation.signs 8 0x605260816571869065206120619460849062605275a186716571648091802150612051986194608490526052))).map Grid.toRows)
private def box17503_11_gram1380_run40 : Option (Grid 11) := box17503_11_gram1380_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1380_run40_eq : (box17503_11_gram1380_run32.bind (run row17503Orientation.signs 8 0x605260816571869065206120619460849062605275a186716571648091802150612051986194608490526052)) = box17503_11_gram1380_run40 := by decide +kernel

private def box17503_11_gram1380_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1380_run40.bind (run row17503Orientation.signs 8 0x605260816571869065206120619460849062605275a1867165716480))).map Grid.toRows)
private def box17503_11_gram1380_run48 : Option (Grid 11) := box17503_11_gram1380_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1380_run48_eq : (box17503_11_gram1380_run40.bind (run row17503Orientation.signs 8 0x605260816571869065206120619460849062605275a1867165716480)) = box17503_11_gram1380_run48 := by decide +kernel

private def box17503_11_gram1380_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1380_run48.bind (run row17503Orientation.signs 6 0x605260816571869065206120))).map Grid.toRows)
private def box17503_11_gram1380_run56 : Option (Grid 11) := box17503_11_gram1380_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1380_run56_eq : (box17503_11_gram1380_run48.bind (run row17503Orientation.signs 6 0x605260816571869065206120)) = box17503_11_gram1380_run56 := by decide +kernel

private theorem box17503_11_gram1380_run : box17503_11_gram1378_right.bind (run row17503Orientation.signs 62 0x605260816571869065206120619460849062605275a1867165716480918021506120519861946084905260528671657164809180612095a86194a943905275a192a1938190818671a25164802150612064a995a8519891a46194a9436052438164a995a891a851a850a886a791a47183a94387a184a140a1a381a081) = box17503_11_gram1380_run56 :=
  run_from_eq row17503Orientation.signs 8 54 0x605260816571869065206120619460849062605275a1867165716480918021506120519861946084905260528671657164809180612095a86194a943905275a192a1938190818671a25164802150612064a995a8519891a46194a9436052438164a995a891a851a850a886a791a47183a94387a184a140a1a381a081 box17503_11_gram1380_run0_eq (run_from_eq row17503Orientation.signs 8 46 0x605260816571869065206120619460849062605275a1867165716480918021506120519861946084905260528671657164809180612095a86194a943905275a192a1938190818671a25164802150612064a995a8519891a46194a9436052438164a995a891a851a850a886a7 box17503_11_gram1380_run8_eq (run_from_eq row17503Orientation.signs 8 38 0x605260816571869065206120619460849062605275a1867165716480918021506120519861946084905260528671657164809180612095a86194a943905275a192a1938190818671a25164802150612064a995a8519891a46194a943 box17503_11_gram1380_run16_eq (run_from_eq row17503Orientation.signs 8 30 0x605260816571869065206120619460849062605275a1867165716480918021506120519861946084905260528671657164809180612095a86194a943905275a192a1938190818671a2516480 box17503_11_gram1380_run24_eq (run_from_eq row17503Orientation.signs 8 22 0x605260816571869065206120619460849062605275a1867165716480918021506120519861946084905260528671657164809180612095a86194a943 box17503_11_gram1380_run32_eq (run_from_eq row17503Orientation.signs 8 14 0x605260816571869065206120619460849062605275a186716571648091802150612051986194608490526052 box17503_11_gram1380_run40_eq (run_from_eq row17503Orientation.signs 8 6 0x605260816571869065206120619460849062605275a1867165716480 box17503_11_gram1380_run48_eq (box17503_11_gram1380_run56_eq)))))))

def box17503_11_gram1380 : Tree 11 := .close 62 0x605260816571869065206120619460849062605275a1867165716480918021506120519861946084905260528671657164809180612095a86194a943905275a192a1938190818671a25164802150612064a995a8519891a46194a9436052438164a995a891a851a850a886a791a47183a94387a184a140a1a381a081
private theorem box17503_11_gram1380_checked : box17503_11_gram1380.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1378_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1380_run (by decide +kernel)

def box17503_11_gram1378 : Tree 11 := .split 7 0x438151a8954384a1938143818031 1 10 (143232695550819) box17503_11_gram1379 box17503_11_gram1380
private theorem box17503_11_gram1378_checked : box17503_11_gram1378.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1377_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1378_run box17503_11_gram1378_left_eq box17503_11_gram1378_right_eq box17503_11_gram1379_checked box17503_11_gram1380_checked

private def box17503_11_gram1381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1377_right.bind (run row17503Orientation.signs 8 0x519895a891a89543a9819381438184318031))).map Grid.toRows)
private def box17503_11_gram1381_run0 : Option (Grid 11) := box17503_11_gram1381_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1381_run0_eq : (box17503_11_gram1377_right.bind (run row17503Orientation.signs 8 0x519895a891a89543a9819381438184318031)) = box17503_11_gram1381_run0 := by decide +kernel

private def box17503_11_gram1381_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1381_run0.bind (run row17503Orientation.signs 1 0x5198))).map Grid.toRows)
private def box17503_11_gram1381_run8 : Option (Grid 11) := box17503_11_gram1381_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1381_run8_eq : (box17503_11_gram1381_run0.bind (run row17503Orientation.signs 1 0x5198)) = box17503_11_gram1381_run8 := by decide +kernel

private theorem box17503_11_gram1381_run : box17503_11_gram1377_right.bind (run row17503Orientation.signs 9 0x519895a891a89543a9819381438184318031) = box17503_11_gram1381_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x519895a891a89543a9819381438184318031 box17503_11_gram1381_run0_eq (box17503_11_gram1381_run8_eq)

private def box17503_11_gram1381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1381_run8 0 0 1 10 (143232695550819) false).map Grid.toRows)
private def box17503_11_gram1381_left : Option (Grid 11) := box17503_11_gram1381_leftRows.map Grid.ofRows
private theorem box17503_11_gram1381_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1381_run8 0 0 1 10 (143232695550819) false = box17503_11_gram1381_left := by decide +kernel

private def box17503_11_gram1381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1381_run8 0 0 1 10 (143232695550819) true).map Grid.toRows)
private def box17503_11_gram1381_right : Option (Grid 11) := box17503_11_gram1381_rightRows.map Grid.ofRows
private theorem box17503_11_gram1381_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1381_run8 0 0 1 10 (143232695550819) true = box17503_11_gram1381_right := by decide +kernel

private def box17503_11_gram1382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1381_left.bind (run row17503Orientation.signs 8 0x8295619475a192a164a995a8718387a1a251a941a031))).map Grid.toRows)
private def box17503_11_gram1382_run0 : Option (Grid 11) := box17503_11_gram1382_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1382_run0_eq : (box17503_11_gram1381_left.bind (run row17503Orientation.signs 8 0x8295619475a192a164a995a8718387a1a251a941a031)) = box17503_11_gram1382_run0 := by decide +kernel

private def box17503_11_gram1382_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1382_run0.bind (run row17503Orientation.signs 3 0x8295619475a1))).map Grid.toRows)
private def box17503_11_gram1382_run8 : Option (Grid 11) := box17503_11_gram1382_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1382_run8_eq : (box17503_11_gram1382_run0.bind (run row17503Orientation.signs 3 0x8295619475a1)) = box17503_11_gram1382_run8 := by decide +kernel

private theorem box17503_11_gram1382_run : box17503_11_gram1381_left.bind (run row17503Orientation.signs 11 0x8295619475a192a164a995a8718387a1a251a941a031) = box17503_11_gram1382_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x8295619475a192a164a995a8718387a1a251a941a031 box17503_11_gram1382_run0_eq (box17503_11_gram1382_run8_eq)

private def box17503_11_gram1382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1382_run8 0 0 8 10 (-93327434065064) false).map Grid.toRows)
private def box17503_11_gram1382_left : Option (Grid 11) := box17503_11_gram1382_leftRows.map Grid.ofRows
private theorem box17503_11_gram1382_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1382_run8 0 0 8 10 (-93327434065064) false = box17503_11_gram1382_left := by decide +kernel

private def box17503_11_gram1382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1382_run8 0 0 8 10 (-93327434065064) true).map Grid.toRows)
private def box17503_11_gram1382_right : Option (Grid 11) := box17503_11_gram1382_rightRows.map Grid.ofRows
private theorem box17503_11_gram1382_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1382_run8 0 0 8 10 (-93327434065064) true = box17503_11_gram1382_right := by decide +kernel

private def box17503_11_gram1383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1382_left.bind (run row17503Orientation.signs 8 0x607370926092976292a1a27172616351a251725165212130612032103295619492a3605297a1938190816571a251a9415031215095a853a891a861a851a850a87183504387a140a1a381a081))).map Grid.toRows)
private def box17503_11_gram1383_run0 : Option (Grid 11) := box17503_11_gram1383_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1383_run0_eq : (box17503_11_gram1382_left.bind (run row17503Orientation.signs 8 0x607370926092976292a1a27172616351a251725165212130612032103295619492a3605297a1938190816571a251a9415031215095a853a891a861a851a850a87183504387a140a1a381a081)) = box17503_11_gram1383_run0 := by decide +kernel

private def box17503_11_gram1383_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1383_run0.bind (run row17503Orientation.signs 8 0x607370926092976292a1a27172616351a251725165212130612032103295619492a3605297a1938190816571a251a9415031215095a853a891a861a8))).map Grid.toRows)
private def box17503_11_gram1383_run8 : Option (Grid 11) := box17503_11_gram1383_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1383_run8_eq : (box17503_11_gram1383_run0.bind (run row17503Orientation.signs 8 0x607370926092976292a1a27172616351a251725165212130612032103295619492a3605297a1938190816571a251a9415031215095a853a891a861a8)) = box17503_11_gram1383_run8 := by decide +kernel

private def box17503_11_gram1383_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1383_run8.bind (run row17503Orientation.signs 8 0x607370926092976292a1a27172616351a251725165212130612032103295619492a3605297a1938190816571))).map Grid.toRows)
private def box17503_11_gram1383_run16 : Option (Grid 11) := box17503_11_gram1383_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1383_run16_eq : (box17503_11_gram1383_run8.bind (run row17503Orientation.signs 8 0x607370926092976292a1a27172616351a251725165212130612032103295619492a3605297a1938190816571)) = box17503_11_gram1383_run16 := by decide +kernel

private def box17503_11_gram1383_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1383_run16.bind (run row17503Orientation.signs 8 0x607370926092976292a1a27172616351a25172516521213061203210))).map Grid.toRows)
private def box17503_11_gram1383_run24 : Option (Grid 11) := box17503_11_gram1383_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1383_run24_eq : (box17503_11_gram1383_run16.bind (run row17503Orientation.signs 8 0x607370926092976292a1a27172616351a25172516521213061203210)) = box17503_11_gram1383_run24 := by decide +kernel

private def box17503_11_gram1383_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1383_run24.bind (run row17503Orientation.signs 6 0x607370926092976292a1a271))).map Grid.toRows)
private def box17503_11_gram1383_run32 : Option (Grid 11) := box17503_11_gram1383_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1383_run32_eq : (box17503_11_gram1383_run24.bind (run row17503Orientation.signs 6 0x607370926092976292a1a271)) = box17503_11_gram1383_run32 := by decide +kernel

private theorem box17503_11_gram1383_run : box17503_11_gram1382_left.bind (run row17503Orientation.signs 38 0x607370926092976292a1a27172616351a251725165212130612032103295619492a3605297a1938190816571a251a9415031215095a853a891a861a851a850a87183504387a140a1a381a081) = box17503_11_gram1383_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x607370926092976292a1a27172616351a251725165212130612032103295619492a3605297a1938190816571a251a9415031215095a853a891a861a851a850a87183504387a140a1a381a081 box17503_11_gram1383_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x607370926092976292a1a27172616351a251725165212130612032103295619492a3605297a1938190816571a251a9415031215095a853a891a861a8 box17503_11_gram1383_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x607370926092976292a1a27172616351a251725165212130612032103295619492a3605297a1938190816571 box17503_11_gram1383_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x607370926092976292a1a27172616351a25172516521213061203210 box17503_11_gram1383_run24_eq (box17503_11_gram1383_run32_eq))))

def box17503_11_gram1383 : Tree 11 := .close 38 0x607370926092976292a1a27172616351a251725165212130612032103295619492a3605297a1938190816571a251a9415031215095a853a891a861a851a850a87183504387a140a1a381a081
private theorem box17503_11_gram1383_checked : box17503_11_gram1383.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1382_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1383_run (by decide +kernel)

private def box17503_11_gram1384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1382_right.bind (run row17503Orientation.signs 8 0x60946092905292a1a2717261a2515021648021306120321032a88295605292a1908186716571a25121a095a861a851a850a8a28584a140a1a381a081))).map Grid.toRows)
private def box17503_11_gram1384_run0 : Option (Grid 11) := box17503_11_gram1384_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1384_run0_eq : (box17503_11_gram1382_right.bind (run row17503Orientation.signs 8 0x60946092905292a1a2717261a2515021648021306120321032a88295605292a1908186716571a25121a095a861a851a850a8a28584a140a1a381a081)) = box17503_11_gram1384_run0 := by decide +kernel

private def box17503_11_gram1384_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1384_run0.bind (run row17503Orientation.signs 8 0x60946092905292a1a2717261a2515021648021306120321032a88295605292a1908186716571a25121a095a8))).map Grid.toRows)
private def box17503_11_gram1384_run8 : Option (Grid 11) := box17503_11_gram1384_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1384_run8_eq : (box17503_11_gram1384_run0.bind (run row17503Orientation.signs 8 0x60946092905292a1a2717261a2515021648021306120321032a88295605292a1908186716571a25121a095a8)) = box17503_11_gram1384_run8 := by decide +kernel

private def box17503_11_gram1384_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1384_run8.bind (run row17503Orientation.signs 8 0x60946092905292a1a2717261a2515021648021306120321032a88295))).map Grid.toRows)
private def box17503_11_gram1384_run16 : Option (Grid 11) := box17503_11_gram1384_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1384_run16_eq : (box17503_11_gram1384_run8.bind (run row17503Orientation.signs 8 0x60946092905292a1a2717261a2515021648021306120321032a88295)) = box17503_11_gram1384_run16 := by decide +kernel

private def box17503_11_gram1384_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1384_run16.bind (run row17503Orientation.signs 6 0x60946092905292a1a2717261))).map Grid.toRows)
private def box17503_11_gram1384_run24 : Option (Grid 11) := box17503_11_gram1384_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1384_run24_eq : (box17503_11_gram1384_run16.bind (run row17503Orientation.signs 6 0x60946092905292a1a2717261)) = box17503_11_gram1384_run24 := by decide +kernel

private theorem box17503_11_gram1384_run : box17503_11_gram1382_right.bind (run row17503Orientation.signs 30 0x60946092905292a1a2717261a2515021648021306120321032a88295605292a1908186716571a25121a095a861a851a850a8a28584a140a1a381a081) = box17503_11_gram1384_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x60946092905292a1a2717261a2515021648021306120321032a88295605292a1908186716571a25121a095a861a851a850a8a28584a140a1a381a081 box17503_11_gram1384_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x60946092905292a1a2717261a2515021648021306120321032a88295605292a1908186716571a25121a095a8 box17503_11_gram1384_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x60946092905292a1a2717261a2515021648021306120321032a88295 box17503_11_gram1384_run16_eq (box17503_11_gram1384_run24_eq)))

def box17503_11_gram1384 : Tree 11 := .close 30 0x60946092905292a1a2717261a2515021648021306120321032a88295605292a1908186716571a25121a095a861a851a850a8a28584a140a1a381a081
private theorem box17503_11_gram1384_checked : box17503_11_gram1384.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1382_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1384_run (by decide +kernel)

def box17503_11_gram1382 : Tree 11 := .split 11 0x8295619475a192a164a995a8718387a1a251a941a031 8 10 (-93327434065064) box17503_11_gram1383 box17503_11_gram1384
private theorem box17503_11_gram1382_checked : box17503_11_gram1382.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1381_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1382_run box17503_11_gram1382_left_eq box17503_11_gram1382_right_eq box17503_11_gram1383_checked box17503_11_gram1384_checked

private def box17503_11_gram1385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1381_right.bind (run row17503Orientation.signs 8 0xa291a251a24192312130321032a94296a2519231213064a9329592a39381a2514251a94195a853a891a851a891a451a4a381a941))).map Grid.toRows)
private def box17503_11_gram1385_run0 : Option (Grid 11) := box17503_11_gram1385_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1385_run0_eq : (box17503_11_gram1381_right.bind (run row17503Orientation.signs 8 0xa291a251a24192312130321032a94296a2519231213064a9329592a39381a2514251a94195a853a891a851a891a451a4a381a941)) = box17503_11_gram1385_run0 := by decide +kernel

private def box17503_11_gram1385_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1385_run0.bind (run row17503Orientation.signs 8 0xa291a251a24192312130321032a94296a2519231213064a9329592a39381a2514251a941))).map Grid.toRows)
private def box17503_11_gram1385_run8 : Option (Grid 11) := box17503_11_gram1385_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1385_run8_eq : (box17503_11_gram1385_run0.bind (run row17503Orientation.signs 8 0xa291a251a24192312130321032a94296a2519231213064a9329592a39381a2514251a941)) = box17503_11_gram1385_run8 := by decide +kernel

private def box17503_11_gram1385_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1385_run8.bind (run row17503Orientation.signs 8 0xa291a251a24192312130321032a94296a2519231))).map Grid.toRows)
private def box17503_11_gram1385_run16 : Option (Grid 11) := box17503_11_gram1385_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1385_run16_eq : (box17503_11_gram1385_run8.bind (run row17503Orientation.signs 8 0xa291a251a24192312130321032a94296a2519231)) = box17503_11_gram1385_run16 := by decide +kernel

private def box17503_11_gram1385_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1385_run16.bind (run row17503Orientation.signs 2 0xa291a251))).map Grid.toRows)
private def box17503_11_gram1385_run24 : Option (Grid 11) := box17503_11_gram1385_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1385_run24_eq : (box17503_11_gram1385_run16.bind (run row17503Orientation.signs 2 0xa291a251)) = box17503_11_gram1385_run24 := by decide +kernel

private theorem box17503_11_gram1385_run : box17503_11_gram1381_right.bind (run row17503Orientation.signs 26 0xa291a251a24192312130321032a94296a2519231213064a9329592a39381a2514251a94195a853a891a851a891a451a4a381a941) = box17503_11_gram1385_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa291a251a24192312130321032a94296a2519231213064a9329592a39381a2514251a94195a853a891a851a891a451a4a381a941 box17503_11_gram1385_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa291a251a24192312130321032a94296a2519231213064a9329592a39381a2514251a941 box17503_11_gram1385_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa291a251a24192312130321032a94296a2519231 box17503_11_gram1385_run16_eq (box17503_11_gram1385_run24_eq)))

def box17503_11_gram1385 : Tree 11 := .close 26 0xa291a251a24192312130321032a94296a2519231213064a9329592a39381a2514251a94195a853a891a851a891a451a4a381a941
private theorem box17503_11_gram1385_checked : box17503_11_gram1385.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1381_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1385_run (by decide +kernel)

def box17503_11_gram1381 : Tree 11 := .split 9 0x519895a891a89543a9819381438184318031 1 10 (143232695550819) box17503_11_gram1382 box17503_11_gram1385
private theorem box17503_11_gram1381_checked : box17503_11_gram1381.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1377_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1381_run box17503_11_gram1381_left_eq box17503_11_gram1381_right_eq box17503_11_gram1382_checked box17503_11_gram1385_checked

def box17503_11_gram1377 : Tree 11 := .split 7 0x54a1903153a891a851a8a981a381 1 8 (163049309957412) box17503_11_gram1378 box17503_11_gram1381
private theorem box17503_11_gram1377_checked : box17503_11_gram1377.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1376_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1377_run box17503_11_gram1377_left_eq box17503_11_gram1377_right_eq box17503_11_gram1378_checked box17503_11_gram1381_checked

private def box17503_11_gram1386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1376_right.bind (run row17503Orientation.signs 4 0x90319381a94191a8))).map Grid.toRows)
private def box17503_11_gram1386_run0 : Option (Grid 11) := box17503_11_gram1386_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1386_run0_eq : (box17503_11_gram1376_right.bind (run row17503Orientation.signs 4 0x90319381a94191a8)) = box17503_11_gram1386_run0 := by decide +kernel

private theorem box17503_11_gram1386_run : box17503_11_gram1376_right.bind (run row17503Orientation.signs 4 0x90319381a94191a8) = box17503_11_gram1386_run0 :=
  box17503_11_gram1386_run0_eq

private def box17503_11_gram1386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1386_run0 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram1386_left : Option (Grid 11) := box17503_11_gram1386_leftRows.map Grid.ofRows
private theorem box17503_11_gram1386_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1386_run0 0 0 1 8 (163049309957412) false = box17503_11_gram1386_left := by decide +kernel

private def box17503_11_gram1386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1386_run0 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram1386_right : Option (Grid 11) := box17503_11_gram1386_rightRows.map Grid.ofRows
private theorem box17503_11_gram1386_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1386_run0 0 0 1 8 (163049309957412) true = box17503_11_gram1386_right := by decide +kernel

private def box17503_11_gram1387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1386_left.bind (run row17503Orientation.signs 8 0xa932a291a921a321a2802130321082a98295329442a14381a25142518490213032a995a893a84298519882959052a941849091809285905295a89081a941918032109285905221a095a8a2859285a94382a095a893a8a285a94382a093a8a943954354a143814081a25153a851a850a884a1a3819381a08190818031))).map Grid.toRows)
private def box17503_11_gram1387_run0 : Option (Grid 11) := box17503_11_gram1387_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1387_run0_eq : (box17503_11_gram1386_left.bind (run row17503Orientation.signs 8 0xa932a291a921a321a2802130321082a98295329442a14381a25142518490213032a995a893a84298519882959052a941849091809285905295a89081a941918032109285905221a095a8a2859285a94382a095a893a8a285a94382a093a8a943954354a143814081a25153a851a850a884a1a3819381a08190818031)) = box17503_11_gram1387_run0 := by decide +kernel

private def box17503_11_gram1387_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1387_run0.bind (run row17503Orientation.signs 8 0xa932a291a921a321a2802130321082a98295329442a14381a25142518490213032a995a893a84298519882959052a941849091809285905295a89081a941918032109285905221a095a8a2859285a94382a095a893a8a285a94382a093a8a943954354a143814081a25153a8))).map Grid.toRows)
private def box17503_11_gram1387_run8 : Option (Grid 11) := box17503_11_gram1387_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1387_run8_eq : (box17503_11_gram1387_run0.bind (run row17503Orientation.signs 8 0xa932a291a921a321a2802130321082a98295329442a14381a25142518490213032a995a893a84298519882959052a941849091809285905295a89081a941918032109285905221a095a8a2859285a94382a095a893a8a285a94382a093a8a943954354a143814081a25153a8)) = box17503_11_gram1387_run8 := by decide +kernel

private def box17503_11_gram1387_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1387_run8.bind (run row17503Orientation.signs 8 0xa932a291a921a321a2802130321082a98295329442a14381a25142518490213032a995a893a84298519882959052a941849091809285905295a89081a941918032109285905221a095a8a2859285a94382a095a893a8a285a94382a0))).map Grid.toRows)
private def box17503_11_gram1387_run16 : Option (Grid 11) := box17503_11_gram1387_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1387_run16_eq : (box17503_11_gram1387_run8.bind (run row17503Orientation.signs 8 0xa932a291a921a321a2802130321082a98295329442a14381a25142518490213032a995a893a84298519882959052a941849091809285905295a89081a941918032109285905221a095a8a2859285a94382a095a893a8a285a94382a0)) = box17503_11_gram1387_run16 := by decide +kernel

private def box17503_11_gram1387_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1387_run16.bind (run row17503Orientation.signs 8 0xa932a291a921a321a2802130321082a98295329442a14381a25142518490213032a995a893a84298519882959052a941849091809285905295a89081a941918032109285905221a095a8a285))).map Grid.toRows)
private def box17503_11_gram1387_run24 : Option (Grid 11) := box17503_11_gram1387_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1387_run24_eq : (box17503_11_gram1387_run16.bind (run row17503Orientation.signs 8 0xa932a291a921a321a2802130321082a98295329442a14381a25142518490213032a995a893a84298519882959052a941849091809285905295a89081a941918032109285905221a095a8a285)) = box17503_11_gram1387_run24 := by decide +kernel

private def box17503_11_gram1387_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1387_run24.bind (run row17503Orientation.signs 8 0xa932a291a921a321a2802130321082a98295329442a14381a25142518490213032a995a893a84298519882959052a941849091809285905295a89081))).map Grid.toRows)
private def box17503_11_gram1387_run32 : Option (Grid 11) := box17503_11_gram1387_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1387_run32_eq : (box17503_11_gram1387_run24.bind (run row17503Orientation.signs 8 0xa932a291a921a321a2802130321082a98295329442a14381a25142518490213032a995a893a84298519882959052a941849091809285905295a89081)) = box17503_11_gram1387_run32 := by decide +kernel

private def box17503_11_gram1387_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1387_run32.bind (run row17503Orientation.signs 8 0xa932a291a921a321a2802130321082a98295329442a14381a25142518490213032a995a893a8429851988295))).map Grid.toRows)
private def box17503_11_gram1387_run40 : Option (Grid 11) := box17503_11_gram1387_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1387_run40_eq : (box17503_11_gram1387_run32.bind (run row17503Orientation.signs 8 0xa932a291a921a321a2802130321082a98295329442a14381a25142518490213032a995a893a8429851988295)) = box17503_11_gram1387_run40 := by decide +kernel

private def box17503_11_gram1387_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1387_run40.bind (run row17503Orientation.signs 8 0xa932a291a921a321a2802130321082a98295329442a14381a2514251))).map Grid.toRows)
private def box17503_11_gram1387_run48 : Option (Grid 11) := box17503_11_gram1387_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1387_run48_eq : (box17503_11_gram1387_run40.bind (run row17503Orientation.signs 8 0xa932a291a921a321a2802130321082a98295329442a14381a2514251)) = box17503_11_gram1387_run48 := by decide +kernel

private def box17503_11_gram1387_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1387_run48.bind (run row17503Orientation.signs 6 0xa932a291a921a321a2802130))).map Grid.toRows)
private def box17503_11_gram1387_run56 : Option (Grid 11) := box17503_11_gram1387_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1387_run56_eq : (box17503_11_gram1387_run48.bind (run row17503Orientation.signs 6 0xa932a291a921a321a2802130)) = box17503_11_gram1387_run56 := by decide +kernel

private theorem box17503_11_gram1387_run : box17503_11_gram1386_left.bind (run row17503Orientation.signs 62 0xa932a291a921a321a2802130321082a98295329442a14381a25142518490213032a995a893a84298519882959052a941849091809285905295a89081a941918032109285905221a095a8a2859285a94382a095a893a8a285a94382a093a8a943954354a143814081a25153a851a850a884a1a3819381a08190818031) = box17503_11_gram1387_run56 :=
  run_from_eq row17503Orientation.signs 8 54 0xa932a291a921a321a2802130321082a98295329442a14381a25142518490213032a995a893a84298519882959052a941849091809285905295a89081a941918032109285905221a095a8a2859285a94382a095a893a8a285a94382a093a8a943954354a143814081a25153a851a850a884a1a3819381a08190818031 box17503_11_gram1387_run0_eq (run_from_eq row17503Orientation.signs 8 46 0xa932a291a921a321a2802130321082a98295329442a14381a25142518490213032a995a893a84298519882959052a941849091809285905295a89081a941918032109285905221a095a8a2859285a94382a095a893a8a285a94382a093a8a943954354a143814081a25153a8 box17503_11_gram1387_run8_eq (run_from_eq row17503Orientation.signs 8 38 0xa932a291a921a321a2802130321082a98295329442a14381a25142518490213032a995a893a84298519882959052a941849091809285905295a89081a941918032109285905221a095a8a2859285a94382a095a893a8a285a94382a0 box17503_11_gram1387_run16_eq (run_from_eq row17503Orientation.signs 8 30 0xa932a291a921a321a2802130321082a98295329442a14381a25142518490213032a995a893a84298519882959052a941849091809285905295a89081a941918032109285905221a095a8a285 box17503_11_gram1387_run24_eq (run_from_eq row17503Orientation.signs 8 22 0xa932a291a921a321a2802130321082a98295329442a14381a25142518490213032a995a893a84298519882959052a941849091809285905295a89081 box17503_11_gram1387_run32_eq (run_from_eq row17503Orientation.signs 8 14 0xa932a291a921a321a2802130321082a98295329442a14381a25142518490213032a995a893a8429851988295 box17503_11_gram1387_run40_eq (run_from_eq row17503Orientation.signs 8 6 0xa932a291a921a321a2802130321082a98295329442a14381a2514251 box17503_11_gram1387_run48_eq (box17503_11_gram1387_run56_eq)))))))

def box17503_11_gram1387 : Tree 11 := .close 62 0xa932a291a921a321a2802130321082a98295329442a14381a25142518490213032a995a893a84298519882959052a941849091809285905295a89081a941918032109285905221a095a8a2859285a94382a095a893a8a285a94382a093a8a943954354a143814081a25153a851a850a884a1a3819381a08190818031
private theorem box17503_11_gram1387_checked : box17503_11_gram1387.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1386_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1387_run (by decide +kernel)

private def box17503_11_gram1388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1386_right.bind (run row17503Orientation.signs 8 0x954354a19381438153a891a851a884a1a38184318031))).map Grid.toRows)
private def box17503_11_gram1388_run0 : Option (Grid 11) := box17503_11_gram1388_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1388_run0_eq : (box17503_11_gram1386_right.bind (run row17503Orientation.signs 8 0x954354a19381438153a891a851a884a1a38184318031)) = box17503_11_gram1388_run0 := by decide +kernel

private def box17503_11_gram1388_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1388_run0.bind (run row17503Orientation.signs 3 0x954354a19381))).map Grid.toRows)
private def box17503_11_gram1388_run8 : Option (Grid 11) := box17503_11_gram1388_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1388_run8_eq : (box17503_11_gram1388_run0.bind (run row17503Orientation.signs 3 0x954354a19381)) = box17503_11_gram1388_run8 := by decide +kernel

private theorem box17503_11_gram1388_run : box17503_11_gram1386_right.bind (run row17503Orientation.signs 11 0x954354a19381438153a891a851a884a1a38184318031) = box17503_11_gram1388_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x954354a19381438153a891a851a884a1a38184318031 box17503_11_gram1388_run0_eq (box17503_11_gram1388_run8_eq)

private def box17503_11_gram1388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1388_run8 0 0 1 10 (143232695550819) false).map Grid.toRows)
private def box17503_11_gram1388_left : Option (Grid 11) := box17503_11_gram1388_leftRows.map Grid.ofRows
private theorem box17503_11_gram1388_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1388_run8 0 0 1 10 (143232695550819) false = box17503_11_gram1388_left := by decide +kernel

private def box17503_11_gram1388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1388_run8 0 0 1 10 (143232695550819) true).map Grid.toRows)
private def box17503_11_gram1388_right : Option (Grid 11) := box17503_11_gram1388_rightRows.map Grid.ofRows
private theorem box17503_11_gram1388_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1388_run8 0 0 1 10 (143232695550819) true = box17503_11_gram1388_right := by decide +kernel

private def box17503_11_gram1389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1388_left.bind (run row17503Orientation.signs 8 0xa932a291a921a28091802130321082a932a993a8905292a1a251a94191802130321032a882a58295a285905292a19081a2512130321095a832a88295a251a94191802130321095a832a88295905292a1a251a94182a021a0918095a8a285a943905292a19081a25121a093a88295a285a943a25121a095a893a88295a94392a1a25121a095a893a8a9434381a251215093a851a850a8a94384a1a381a081))).map Grid.toRows)
private def box17503_11_gram1389_run0 : Option (Grid 11) := box17503_11_gram1389_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1389_run0_eq : (box17503_11_gram1388_left.bind (run row17503Orientation.signs 8 0xa932a291a921a28091802130321082a932a993a8905292a1a251a94191802130321032a882a58295a285905292a19081a2512130321095a832a88295a251a94191802130321095a832a88295905292a1a251a94182a021a0918095a8a285a943905292a19081a25121a093a88295a285a943a25121a095a893a88295a94392a1a25121a095a893a8a9434381a251215093a851a850a8a94384a1a381a081)) = box17503_11_gram1389_run0 := by decide +kernel

private def box17503_11_gram1389_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1389_run0.bind (run row17503Orientation.signs 8 0xa932a291a921a28091802130321082a932a993a8905292a1a251a94191802130321032a882a58295a285905292a19081a2512130321095a832a88295a251a94191802130321095a832a88295905292a1a251a94182a021a0918095a8a285a943905292a19081a25121a093a88295a285a943a25121a095a893a88295a94392a1a25121a095a893a8a9434381a251))).map Grid.toRows)
private def box17503_11_gram1389_run8 : Option (Grid 11) := box17503_11_gram1389_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1389_run8_eq : (box17503_11_gram1389_run0.bind (run row17503Orientation.signs 8 0xa932a291a921a28091802130321082a932a993a8905292a1a251a94191802130321032a882a58295a285905292a19081a2512130321095a832a88295a251a94191802130321095a832a88295905292a1a251a94182a021a0918095a8a285a943905292a19081a25121a093a88295a285a943a25121a095a893a88295a94392a1a25121a095a893a8a9434381a251)) = box17503_11_gram1389_run8 := by decide +kernel

private def box17503_11_gram1389_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1389_run8.bind (run row17503Orientation.signs 8 0xa932a291a921a28091802130321082a932a993a8905292a1a251a94191802130321032a882a58295a285905292a19081a2512130321095a832a88295a251a94191802130321095a832a88295905292a1a251a94182a021a0918095a8a285a943905292a19081a25121a093a88295a285a943a25121a095a893a88295a943))).map Grid.toRows)
private def box17503_11_gram1389_run16 : Option (Grid 11) := box17503_11_gram1389_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1389_run16_eq : (box17503_11_gram1389_run8.bind (run row17503Orientation.signs 8 0xa932a291a921a28091802130321082a932a993a8905292a1a251a94191802130321032a882a58295a285905292a19081a2512130321095a832a88295a251a94191802130321095a832a88295905292a1a251a94182a021a0918095a8a285a943905292a19081a25121a093a88295a285a943a25121a095a893a88295a943)) = box17503_11_gram1389_run16 := by decide +kernel

private def box17503_11_gram1389_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1389_run16.bind (run row17503Orientation.signs 8 0xa932a291a921a28091802130321082a932a993a8905292a1a251a94191802130321032a882a58295a285905292a19081a2512130321095a832a88295a251a94191802130321095a832a88295905292a1a251a94182a021a0918095a8a285a943905292a19081a25121a093a88295))).map Grid.toRows)
private def box17503_11_gram1389_run24 : Option (Grid 11) := box17503_11_gram1389_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1389_run24_eq : (box17503_11_gram1389_run16.bind (run row17503Orientation.signs 8 0xa932a291a921a28091802130321082a932a993a8905292a1a251a94191802130321032a882a58295a285905292a19081a2512130321095a832a88295a251a94191802130321095a832a88295905292a1a251a94182a021a0918095a8a285a943905292a19081a25121a093a88295)) = box17503_11_gram1389_run24 := by decide +kernel

private def box17503_11_gram1389_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1389_run24.bind (run row17503Orientation.signs 8 0xa932a291a921a28091802130321082a932a993a8905292a1a251a94191802130321032a882a58295a285905292a19081a2512130321095a832a88295a251a94191802130321095a832a88295905292a1a251a94182a021a0918095a8a285))).map Grid.toRows)
private def box17503_11_gram1389_run32 : Option (Grid 11) := box17503_11_gram1389_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1389_run32_eq : (box17503_11_gram1389_run24.bind (run row17503Orientation.signs 8 0xa932a291a921a28091802130321082a932a993a8905292a1a251a94191802130321032a882a58295a285905292a19081a2512130321095a832a88295a251a94191802130321095a832a88295905292a1a251a94182a021a0918095a8a285)) = box17503_11_gram1389_run32 := by decide +kernel

private def box17503_11_gram1389_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1389_run32.bind (run row17503Orientation.signs 8 0xa932a291a921a28091802130321082a932a993a8905292a1a251a94191802130321032a882a58295a285905292a19081a2512130321095a832a88295a251a94191802130321095a832a882959052))).map Grid.toRows)
private def box17503_11_gram1389_run40 : Option (Grid 11) := box17503_11_gram1389_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1389_run40_eq : (box17503_11_gram1389_run32.bind (run row17503Orientation.signs 8 0xa932a291a921a28091802130321082a932a993a8905292a1a251a94191802130321032a882a58295a285905292a19081a2512130321095a832a88295a251a94191802130321095a832a882959052)) = box17503_11_gram1389_run40 := by decide +kernel

private def box17503_11_gram1389_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1389_run40.bind (run row17503Orientation.signs 8 0xa932a291a921a28091802130321082a932a993a8905292a1a251a94191802130321032a882a58295a285905292a19081a2512130321095a832a88295a251))).map Grid.toRows)
private def box17503_11_gram1389_run48 : Option (Grid 11) := box17503_11_gram1389_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1389_run48_eq : (box17503_11_gram1389_run40.bind (run row17503Orientation.signs 8 0xa932a291a921a28091802130321082a932a993a8905292a1a251a94191802130321032a882a58295a285905292a19081a2512130321095a832a88295a251)) = box17503_11_gram1389_run48 := by decide +kernel

private def box17503_11_gram1389_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1389_run48.bind (run row17503Orientation.signs 8 0xa932a291a921a28091802130321082a932a993a8905292a1a251a94191802130321032a882a58295a285905292a1))).map Grid.toRows)
private def box17503_11_gram1389_run56 : Option (Grid 11) := box17503_11_gram1389_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1389_run56_eq : (box17503_11_gram1389_run48.bind (run row17503Orientation.signs 8 0xa932a291a921a28091802130321082a932a993a8905292a1a251a94191802130321032a882a58295a285905292a1)) = box17503_11_gram1389_run56 := by decide +kernel

private def box17503_11_gram1389_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1389_run56.bind (run row17503Orientation.signs 8 0xa932a291a921a28091802130321082a932a993a8905292a1a251a9419180))).map Grid.toRows)
private def box17503_11_gram1389_run64 : Option (Grid 11) := box17503_11_gram1389_run64Rows.map Grid.ofRows
private theorem box17503_11_gram1389_run64_eq : (box17503_11_gram1389_run56.bind (run row17503Orientation.signs 8 0xa932a291a921a28091802130321082a932a993a8905292a1a251a9419180)) = box17503_11_gram1389_run64 := by decide +kernel

private def box17503_11_gram1389_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1389_run64.bind (run row17503Orientation.signs 7 0xa932a291a921a280918021303210))).map Grid.toRows)
private def box17503_11_gram1389_run72 : Option (Grid 11) := box17503_11_gram1389_run72Rows.map Grid.ofRows
private theorem box17503_11_gram1389_run72_eq : (box17503_11_gram1389_run64.bind (run row17503Orientation.signs 7 0xa932a291a921a280918021303210)) = box17503_11_gram1389_run72 := by decide +kernel

private theorem box17503_11_gram1389_run : box17503_11_gram1388_left.bind (run row17503Orientation.signs 79 0xa932a291a921a28091802130321082a932a993a8905292a1a251a94191802130321032a882a58295a285905292a19081a2512130321095a832a88295a251a94191802130321095a832a88295905292a1a251a94182a021a0918095a8a285a943905292a19081a25121a093a88295a285a943a25121a095a893a88295a94392a1a25121a095a893a8a9434381a251215093a851a850a8a94384a1a381a081) = box17503_11_gram1389_run72 :=
  run_from_eq row17503Orientation.signs 8 71 0xa932a291a921a28091802130321082a932a993a8905292a1a251a94191802130321032a882a58295a285905292a19081a2512130321095a832a88295a251a94191802130321095a832a88295905292a1a251a94182a021a0918095a8a285a943905292a19081a25121a093a88295a285a943a25121a095a893a88295a94392a1a25121a095a893a8a9434381a251215093a851a850a8a94384a1a381a081 box17503_11_gram1389_run0_eq (run_from_eq row17503Orientation.signs 8 63 0xa932a291a921a28091802130321082a932a993a8905292a1a251a94191802130321032a882a58295a285905292a19081a2512130321095a832a88295a251a94191802130321095a832a88295905292a1a251a94182a021a0918095a8a285a943905292a19081a25121a093a88295a285a943a25121a095a893a88295a94392a1a25121a095a893a8a9434381a251 box17503_11_gram1389_run8_eq (run_from_eq row17503Orientation.signs 8 55 0xa932a291a921a28091802130321082a932a993a8905292a1a251a94191802130321032a882a58295a285905292a19081a2512130321095a832a88295a251a94191802130321095a832a88295905292a1a251a94182a021a0918095a8a285a943905292a19081a25121a093a88295a285a943a25121a095a893a88295a943 box17503_11_gram1389_run16_eq (run_from_eq row17503Orientation.signs 8 47 0xa932a291a921a28091802130321082a932a993a8905292a1a251a94191802130321032a882a58295a285905292a19081a2512130321095a832a88295a251a94191802130321095a832a88295905292a1a251a94182a021a0918095a8a285a943905292a19081a25121a093a88295 box17503_11_gram1389_run24_eq (run_from_eq row17503Orientation.signs 8 39 0xa932a291a921a28091802130321082a932a993a8905292a1a251a94191802130321032a882a58295a285905292a19081a2512130321095a832a88295a251a94191802130321095a832a88295905292a1a251a94182a021a0918095a8a285 box17503_11_gram1389_run32_eq (run_from_eq row17503Orientation.signs 8 31 0xa932a291a921a28091802130321082a932a993a8905292a1a251a94191802130321032a882a58295a285905292a19081a2512130321095a832a88295a251a94191802130321095a832a882959052 box17503_11_gram1389_run40_eq (run_from_eq row17503Orientation.signs 8 23 0xa932a291a921a28091802130321082a932a993a8905292a1a251a94191802130321032a882a58295a285905292a19081a2512130321095a832a88295a251 box17503_11_gram1389_run48_eq (run_from_eq row17503Orientation.signs 8 15 0xa932a291a921a28091802130321082a932a993a8905292a1a251a94191802130321032a882a58295a285905292a1 box17503_11_gram1389_run56_eq (run_from_eq row17503Orientation.signs 8 7 0xa932a291a921a28091802130321082a932a993a8905292a1a251a9419180 box17503_11_gram1389_run64_eq (box17503_11_gram1389_run72_eq)))))))))

def box17503_11_gram1389 : Tree 11 := .close 79 0xa932a291a921a28091802130321082a932a993a8905292a1a251a94191802130321032a882a58295a285905292a19081a2512130321095a832a88295a251a94191802130321095a832a88295905292a1a251a94182a021a0918095a8a285a943905292a19081a25121a093a88295a285a943a25121a095a893a88295a94392a1a25121a095a893a8a9434381a251215093a851a850a8a94384a1a381a081
private theorem box17503_11_gram1389_checked : box17503_11_gram1389.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1388_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1389_run (by decide +kernel)

private def box17503_11_gram1390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1388_right.bind (run row17503Orientation.signs 8 0xa251215032108295a28592a18295a28595a893a8829551a4a94354a192a193814381a251215095a891a851a850a891a451a47183a943504387a184a154a1a381a081a031))).map Grid.toRows)
private def box17503_11_gram1390_run0 : Option (Grid 11) := box17503_11_gram1390_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1390_run0_eq : (box17503_11_gram1388_right.bind (run row17503Orientation.signs 8 0xa251215032108295a28592a18295a28595a893a8829551a4a94354a192a193814381a251215095a891a851a850a891a451a47183a943504387a184a154a1a381a081a031)) = box17503_11_gram1390_run0 := by decide +kernel

private def box17503_11_gram1390_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1390_run0.bind (run row17503Orientation.signs 8 0xa251215032108295a28592a18295a28595a893a8829551a4a94354a192a193814381a251215095a891a851a850a891a451a47183))).map Grid.toRows)
private def box17503_11_gram1390_run8 : Option (Grid 11) := box17503_11_gram1390_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1390_run8_eq : (box17503_11_gram1390_run0.bind (run row17503Orientation.signs 8 0xa251215032108295a28592a18295a28595a893a8829551a4a94354a192a193814381a251215095a891a851a850a891a451a47183)) = box17503_11_gram1390_run8 := by decide +kernel

private def box17503_11_gram1390_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1390_run8.bind (run row17503Orientation.signs 8 0xa251215032108295a28592a18295a28595a893a8829551a4a94354a192a193814381a251))).map Grid.toRows)
private def box17503_11_gram1390_run16 : Option (Grid 11) := box17503_11_gram1390_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1390_run16_eq : (box17503_11_gram1390_run8.bind (run row17503Orientation.signs 8 0xa251215032108295a28592a18295a28595a893a8829551a4a94354a192a193814381a251)) = box17503_11_gram1390_run16 := by decide +kernel

private def box17503_11_gram1390_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1390_run16.bind (run row17503Orientation.signs 8 0xa251215032108295a28592a18295a28595a893a8))).map Grid.toRows)
private def box17503_11_gram1390_run24 : Option (Grid 11) := box17503_11_gram1390_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1390_run24_eq : (box17503_11_gram1390_run16.bind (run row17503Orientation.signs 8 0xa251215032108295a28592a18295a28595a893a8)) = box17503_11_gram1390_run24 := by decide +kernel

private def box17503_11_gram1390_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1390_run24.bind (run row17503Orientation.signs 2 0xa2512150))).map Grid.toRows)
private def box17503_11_gram1390_run32 : Option (Grid 11) := box17503_11_gram1390_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1390_run32_eq : (box17503_11_gram1390_run24.bind (run row17503Orientation.signs 2 0xa2512150)) = box17503_11_gram1390_run32 := by decide +kernel

private theorem box17503_11_gram1390_run : box17503_11_gram1388_right.bind (run row17503Orientation.signs 34 0xa251215032108295a28592a18295a28595a893a8829551a4a94354a192a193814381a251215095a891a851a850a891a451a47183a943504387a184a154a1a381a081a031) = box17503_11_gram1390_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa251215032108295a28592a18295a28595a893a8829551a4a94354a192a193814381a251215095a891a851a850a891a451a47183a943504387a184a154a1a381a081a031 box17503_11_gram1390_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa251215032108295a28592a18295a28595a893a8829551a4a94354a192a193814381a251215095a891a851a850a891a451a47183 box17503_11_gram1390_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa251215032108295a28592a18295a28595a893a8829551a4a94354a192a193814381a251 box17503_11_gram1390_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa251215032108295a28592a18295a28595a893a8 box17503_11_gram1390_run24_eq (box17503_11_gram1390_run32_eq))))

private def box17503_11_gram1390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1390_run32 0 0 8 10 (-80851118693625) false).map Grid.toRows)
private def box17503_11_gram1390_left : Option (Grid 11) := box17503_11_gram1390_leftRows.map Grid.ofRows
private theorem box17503_11_gram1390_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1390_run32 0 0 8 10 (-80851118693625) false = box17503_11_gram1390_left := by decide +kernel

private def box17503_11_gram1390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1390_run32 0 0 8 10 (-80851118693625) true).map Grid.toRows)
private def box17503_11_gram1390_right : Option (Grid 11) := box17503_11_gram1390_rightRows.map Grid.ofRows
private theorem box17503_11_gram1390_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1390_run32 0 0 8 10 (-80851118693625) true = box17503_11_gram1390_right := by decide +kernel

private def box17503_11_gram1391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1390_left.bind (run row17503Orientation.signs 8 0xa291a2717261a2519251a941918092302130321032a882a582956194905292a19081a251213064a995a832a891a861a851a8a943a381))).map Grid.toRows)
private def box17503_11_gram1391_run0 : Option (Grid 11) := box17503_11_gram1391_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1391_run0_eq : (box17503_11_gram1390_left.bind (run row17503Orientation.signs 8 0xa291a2717261a2519251a941918092302130321032a882a582956194905292a19081a251213064a995a832a891a861a851a8a943a381)) = box17503_11_gram1391_run0 := by decide +kernel

private def box17503_11_gram1391_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1391_run0.bind (run row17503Orientation.signs 8 0xa291a2717261a2519251a941918092302130321032a882a582956194905292a19081a2512130))).map Grid.toRows)
private def box17503_11_gram1391_run8 : Option (Grid 11) := box17503_11_gram1391_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1391_run8_eq : (box17503_11_gram1391_run0.bind (run row17503Orientation.signs 8 0xa291a2717261a2519251a941918092302130321032a882a582956194905292a19081a2512130)) = box17503_11_gram1391_run8 := by decide +kernel

private def box17503_11_gram1391_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1391_run8.bind (run row17503Orientation.signs 8 0xa291a2717261a2519251a941918092302130321032a8))).map Grid.toRows)
private def box17503_11_gram1391_run16 : Option (Grid 11) := box17503_11_gram1391_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1391_run16_eq : (box17503_11_gram1391_run8.bind (run row17503Orientation.signs 8 0xa291a2717261a2519251a941918092302130321032a8)) = box17503_11_gram1391_run16 := by decide +kernel

private def box17503_11_gram1391_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1391_run16.bind (run row17503Orientation.signs 3 0xa291a2717261))).map Grid.toRows)
private def box17503_11_gram1391_run24 : Option (Grid 11) := box17503_11_gram1391_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1391_run24_eq : (box17503_11_gram1391_run16.bind (run row17503Orientation.signs 3 0xa291a2717261)) = box17503_11_gram1391_run24 := by decide +kernel

private theorem box17503_11_gram1391_run : box17503_11_gram1390_left.bind (run row17503Orientation.signs 27 0xa291a2717261a2519251a941918092302130321032a882a582956194905292a19081a251213064a995a832a891a861a851a8a943a381) = box17503_11_gram1391_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa291a2717261a2519251a941918092302130321032a882a582956194905292a19081a251213064a995a832a891a861a851a8a943a381 box17503_11_gram1391_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa291a2717261a2519251a941918092302130321032a882a582956194905292a19081a2512130 box17503_11_gram1391_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa291a2717261a2519251a941918092302130321032a8 box17503_11_gram1391_run16_eq (box17503_11_gram1391_run24_eq)))

def box17503_11_gram1391 : Tree 11 := .close 27 0xa291a2717261a2519251a941918092302130321032a882a582956194905292a19081a251213064a995a832a891a861a851a8a943a381
private theorem box17503_11_gram1391_checked : box17503_11_gram1391.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1390_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1391_run (by decide +kernel)

private def box17503_11_gram1392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1390_right.bind (run row17503Orientation.signs 8 0xa291a2717261a921a280918021306120321032a8829591a46194a9439052605292a143819081a25182a0213064a995a893a832a891a851a850a8659882a5a28591a4a94384a1a381a081))).map Grid.toRows)
private def box17503_11_gram1392_run0 : Option (Grid 11) := box17503_11_gram1392_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1392_run0_eq : (box17503_11_gram1390_right.bind (run row17503Orientation.signs 8 0xa291a2717261a921a280918021306120321032a8829591a46194a9439052605292a143819081a25182a0213064a995a893a832a891a851a850a8659882a5a28591a4a94384a1a381a081)) = box17503_11_gram1392_run0 := by decide +kernel

private def box17503_11_gram1392_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1392_run0.bind (run row17503Orientation.signs 8 0xa291a2717261a921a280918021306120321032a8829591a46194a9439052605292a143819081a25182a0213064a995a893a832a891a851a850a8))).map Grid.toRows)
private def box17503_11_gram1392_run8 : Option (Grid 11) := box17503_11_gram1392_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1392_run8_eq : (box17503_11_gram1392_run0.bind (run row17503Orientation.signs 8 0xa291a2717261a921a280918021306120321032a8829591a46194a9439052605292a143819081a25182a0213064a995a893a832a891a851a850a8)) = box17503_11_gram1392_run8 := by decide +kernel

private def box17503_11_gram1392_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1392_run8.bind (run row17503Orientation.signs 8 0xa291a2717261a921a280918021306120321032a8829591a46194a9439052605292a143819081a25182a0))).map Grid.toRows)
private def box17503_11_gram1392_run16 : Option (Grid 11) := box17503_11_gram1392_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1392_run16_eq : (box17503_11_gram1392_run8.bind (run row17503Orientation.signs 8 0xa291a2717261a921a280918021306120321032a8829591a46194a9439052605292a143819081a25182a0)) = box17503_11_gram1392_run16 := by decide +kernel

private def box17503_11_gram1392_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1392_run16.bind (run row17503Orientation.signs 8 0xa291a2717261a921a280918021306120321032a8829591a46194))).map Grid.toRows)
private def box17503_11_gram1392_run24 : Option (Grid 11) := box17503_11_gram1392_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1392_run24_eq : (box17503_11_gram1392_run16.bind (run row17503Orientation.signs 8 0xa291a2717261a921a280918021306120321032a8829591a46194)) = box17503_11_gram1392_run24 := by decide +kernel

private def box17503_11_gram1392_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1392_run24.bind (run row17503Orientation.signs 5 0xa291a2717261a921a280))).map Grid.toRows)
private def box17503_11_gram1392_run32 : Option (Grid 11) := box17503_11_gram1392_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1392_run32_eq : (box17503_11_gram1392_run24.bind (run row17503Orientation.signs 5 0xa291a2717261a921a280)) = box17503_11_gram1392_run32 := by decide +kernel

private theorem box17503_11_gram1392_run : box17503_11_gram1390_right.bind (run row17503Orientation.signs 37 0xa291a2717261a921a280918021306120321032a8829591a46194a9439052605292a143819081a25182a0213064a995a893a832a891a851a850a8659882a5a28591a4a94384a1a381a081) = box17503_11_gram1392_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0xa291a2717261a921a280918021306120321032a8829591a46194a9439052605292a143819081a25182a0213064a995a893a832a891a851a850a8659882a5a28591a4a94384a1a381a081 box17503_11_gram1392_run0_eq (run_from_eq row17503Orientation.signs 8 21 0xa291a2717261a921a280918021306120321032a8829591a46194a9439052605292a143819081a25182a0213064a995a893a832a891a851a850a8 box17503_11_gram1392_run8_eq (run_from_eq row17503Orientation.signs 8 13 0xa291a2717261a921a280918021306120321032a8829591a46194a9439052605292a143819081a25182a0 box17503_11_gram1392_run16_eq (run_from_eq row17503Orientation.signs 8 5 0xa291a2717261a921a280918021306120321032a8829591a46194 box17503_11_gram1392_run24_eq (box17503_11_gram1392_run32_eq))))

def box17503_11_gram1392 : Tree 11 := .close 37 0xa291a2717261a921a280918021306120321032a8829591a46194a9439052605292a143819081a25182a0213064a995a893a832a891a851a850a8659882a5a28591a4a94384a1a381a081
private theorem box17503_11_gram1392_checked : box17503_11_gram1392.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1390_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1392_run (by decide +kernel)

def box17503_11_gram1390 : Tree 11 := .split 34 0xa251215032108295a28592a18295a28595a893a8829551a4a94354a192a193814381a251215095a891a851a850a891a451a47183a943504387a184a154a1a381a081a031 8 10 (-80851118693625) box17503_11_gram1391 box17503_11_gram1392
private theorem box17503_11_gram1390_checked : box17503_11_gram1390.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1388_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1390_run box17503_11_gram1390_left_eq box17503_11_gram1390_right_eq box17503_11_gram1391_checked box17503_11_gram1392_checked

def box17503_11_gram1388 : Tree 11 := .split 11 0x954354a19381438153a891a851a884a1a38184318031 1 10 (143232695550819) box17503_11_gram1389 box17503_11_gram1390
private theorem box17503_11_gram1388_checked : box17503_11_gram1388.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1386_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1388_run box17503_11_gram1388_left_eq box17503_11_gram1388_right_eq box17503_11_gram1389_checked box17503_11_gram1390_checked

def box17503_11_gram1386 : Tree 11 := .split 4 0x90319381a94191a8 1 8 (163049309957412) box17503_11_gram1387 box17503_11_gram1388
private theorem box17503_11_gram1386_checked : box17503_11_gram1386.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1376_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1386_run box17503_11_gram1386_left_eq box17503_11_gram1386_right_eq box17503_11_gram1387_checked box17503_11_gram1388_checked

def box17503_11_gram1376 : Tree 11 := .split 3 0x938191a451a4 8 10 (-87089276379344) box17503_11_gram1377 box17503_11_gram1386
theorem box17503_11_gram1376_checked : box17503_11_gram1376.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1358_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1376_run box17503_11_gram1376_left_eq box17503_11_gram1376_right_eq box17503_11_gram1377_checked box17503_11_gram1386_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
