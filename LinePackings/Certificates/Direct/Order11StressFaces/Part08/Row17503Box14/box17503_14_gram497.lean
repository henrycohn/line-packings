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
private def box17503_14_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram496_left.bind (run row17503Orientation.signs 3 0x91a8a28584a1))).map Grid.toRows)
private def box17503_14_gram497_run0 : Option (Grid 11) := box17503_14_gram497_run0Rows.map Grid.ofRows
private theorem box17503_14_gram497_run0_eq : (box17503_14_gram496_left.bind (run row17503Orientation.signs 3 0x91a8a28584a1)) = box17503_14_gram497_run0 := by decide +kernel

private theorem box17503_14_gram497_run : box17503_14_gram496_left.bind (run row17503Orientation.signs 3 0x91a8a28584a1) = box17503_14_gram497_run0 :=
  box17503_14_gram497_run0_eq

private def box17503_14_gram497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram497_run0 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram497_left : Option (Grid 11) := box17503_14_gram497_leftRows.map Grid.ofRows
private theorem box17503_14_gram497_left_eq : splitChild? row17503Orientation.signs box17503_14_gram497_run0 0 0 1 8 (188687280159868) false = box17503_14_gram497_left := by decide +kernel

private def box17503_14_gram497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram497_run0 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram497_right : Option (Grid 11) := box17503_14_gram497_rightRows.map Grid.ofRows
private theorem box17503_14_gram497_right_eq : splitChild? row17503Orientation.signs box17503_14_gram497_run0 0 0 1 8 (188687280159868) true = box17503_14_gram497_right := by decide +kernel

private def box17503_14_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram497_left.bind (run row17503Orientation.signs 8 0x745375a15198954354a15198954354a15198954354a1519853a8954354a1a341438153a851a884a1a3819381a0818031))).map Grid.toRows)
private def box17503_14_gram498_run0 : Option (Grid 11) := box17503_14_gram498_run0Rows.map Grid.ofRows
private theorem box17503_14_gram498_run0_eq : (box17503_14_gram497_left.bind (run row17503Orientation.signs 8 0x745375a15198954354a15198954354a15198954354a1519853a8954354a1a341438153a851a884a1a3819381a0818031)) = box17503_14_gram498_run0 := by decide +kernel

private def box17503_14_gram498_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram498_run0.bind (run row17503Orientation.signs 8 0x745375a15198954354a15198954354a15198954354a1519853a8954354a1a341))).map Grid.toRows)
private def box17503_14_gram498_run8 : Option (Grid 11) := box17503_14_gram498_run8Rows.map Grid.ofRows
private theorem box17503_14_gram498_run8_eq : (box17503_14_gram498_run0.bind (run row17503Orientation.signs 8 0x745375a15198954354a15198954354a15198954354a1519853a8954354a1a341)) = box17503_14_gram498_run8 := by decide +kernel

private def box17503_14_gram498_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram498_run8.bind (run row17503Orientation.signs 8 0x745375a15198954354a15198954354a1))).map Grid.toRows)
private def box17503_14_gram498_run16 : Option (Grid 11) := box17503_14_gram498_run16Rows.map Grid.ofRows
private theorem box17503_14_gram498_run16_eq : (box17503_14_gram498_run8.bind (run row17503Orientation.signs 8 0x745375a15198954354a15198954354a1)) = box17503_14_gram498_run16 := by decide +kernel

private theorem box17503_14_gram498_run : box17503_14_gram497_left.bind (run row17503Orientation.signs 24 0x745375a15198954354a15198954354a15198954354a1519853a8954354a1a341438153a851a884a1a3819381a0818031) = box17503_14_gram498_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x745375a15198954354a15198954354a15198954354a1519853a8954354a1a341438153a851a884a1a3819381a0818031 box17503_14_gram498_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x745375a15198954354a15198954354a15198954354a1519853a8954354a1a341 box17503_14_gram498_run8_eq (box17503_14_gram498_run16_eq))

private def box17503_14_gram498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram498_run16 0 0 1 10 (95875114386181) false).map Grid.toRows)
private def box17503_14_gram498_left : Option (Grid 11) := box17503_14_gram498_leftRows.map Grid.ofRows
private theorem box17503_14_gram498_left_eq : splitChild? row17503Orientation.signs box17503_14_gram498_run16 0 0 1 10 (95875114386181) false = box17503_14_gram498_left := by decide +kernel

private def box17503_14_gram498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram498_run16 0 0 1 10 (95875114386181) true).map Grid.toRows)
private def box17503_14_gram498_right : Option (Grid 11) := box17503_14_gram498_rightRows.map Grid.ofRows
private theorem box17503_14_gram498_right_eq : splitChild? row17503Orientation.signs box17503_14_gram498_run16 0 0 1 10 (95875114386181) true = box17503_14_gram498_right := by decide +kernel

private def box17503_14_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram498_left.bind (run row17503Orientation.signs 8 0x325121a0a25121a0a25121a0a25121a087a575a1a041403151a85198954354a1438153a851a897a184a1a381a941))).map Grid.toRows)
private def box17503_14_gram499_run0 : Option (Grid 11) := box17503_14_gram499_run0Rows.map Grid.ofRows
private theorem box17503_14_gram499_run0_eq : (box17503_14_gram498_left.bind (run row17503Orientation.signs 8 0x325121a0a25121a0a25121a0a25121a087a575a1a041403151a85198954354a1438153a851a897a184a1a381a941)) = box17503_14_gram499_run0 := by decide +kernel

private def box17503_14_gram499_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram499_run0.bind (run row17503Orientation.signs 8 0x325121a0a25121a0a25121a0a25121a087a575a1a041403151a851989543))).map Grid.toRows)
private def box17503_14_gram499_run8 : Option (Grid 11) := box17503_14_gram499_run8Rows.map Grid.ofRows
private theorem box17503_14_gram499_run8_eq : (box17503_14_gram499_run0.bind (run row17503Orientation.signs 8 0x325121a0a25121a0a25121a0a25121a087a575a1a041403151a851989543)) = box17503_14_gram499_run8 := by decide +kernel

private def box17503_14_gram499_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram499_run8.bind (run row17503Orientation.signs 7 0x325121a0a25121a0a25121a0a251))).map Grid.toRows)
private def box17503_14_gram499_run16 : Option (Grid 11) := box17503_14_gram499_run16Rows.map Grid.ofRows
private theorem box17503_14_gram499_run16_eq : (box17503_14_gram499_run8.bind (run row17503Orientation.signs 7 0x325121a0a25121a0a25121a0a251)) = box17503_14_gram499_run16 := by decide +kernel

private theorem box17503_14_gram499_run : box17503_14_gram498_left.bind (run row17503Orientation.signs 23 0x325121a0a25121a0a25121a0a25121a087a575a1a041403151a85198954354a1438153a851a897a184a1a381a941) = box17503_14_gram499_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x325121a0a25121a0a25121a0a25121a087a575a1a041403151a85198954354a1438153a851a897a184a1a381a941 box17503_14_gram499_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x325121a0a25121a0a25121a0a25121a087a575a1a041403151a851989543 box17503_14_gram499_run8_eq (box17503_14_gram499_run16_eq))

private def box17503_14_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram499_run16 0 0 8 10 (-120531725100088) false).map Grid.toRows)
private def box17503_14_gram499_left : Option (Grid 11) := box17503_14_gram499_leftRows.map Grid.ofRows
private theorem box17503_14_gram499_left_eq : splitChild? row17503Orientation.signs box17503_14_gram499_run16 0 0 8 10 (-120531725100088) false = box17503_14_gram499_left := by decide +kernel

private def box17503_14_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram499_run16 0 0 8 10 (-120531725100088) true).map Grid.toRows)
private def box17503_14_gram499_right : Option (Grid 11) := box17503_14_gram499_rightRows.map Grid.ofRows
private theorem box17503_14_gram499_right_eq : splitChild? row17503Orientation.signs box17503_14_gram499_run16 0 0 8 10 (-120531725100088) true = box17503_14_gram499_right := by decide +kernel

private def box17503_14_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram499_left.bind (run row17503Orientation.signs 8 0x953292a1a921952153212130a210321021a921a772969276a285718397a192a1a2517251325182312130321095a887a5715375a193813251a94121a053a891a851a8a285718387a1a381a08182313210))).map Grid.toRows)
private def box17503_14_gram500_run0 : Option (Grid 11) := box17503_14_gram500_run0Rows.map Grid.ofRows
private theorem box17503_14_gram500_run0_eq : (box17503_14_gram499_left.bind (run row17503Orientation.signs 8 0x953292a1a921952153212130a210321021a921a772969276a285718397a192a1a2517251325182312130321095a887a5715375a193813251a94121a053a891a851a8a285718387a1a381a08182313210)) = box17503_14_gram500_run0 := by decide +kernel

private def box17503_14_gram500_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram500_run0.bind (run row17503Orientation.signs 8 0x953292a1a921952153212130a210321021a921a772969276a285718397a192a1a2517251325182312130321095a887a5715375a193813251a94121a053a891a8))).map Grid.toRows)
private def box17503_14_gram500_run8 : Option (Grid 11) := box17503_14_gram500_run8Rows.map Grid.ofRows
private theorem box17503_14_gram500_run8_eq : (box17503_14_gram500_run0.bind (run row17503Orientation.signs 8 0x953292a1a921952153212130a210321021a921a772969276a285718397a192a1a2517251325182312130321095a887a5715375a193813251a94121a053a891a8)) = box17503_14_gram500_run8 := by decide +kernel

private def box17503_14_gram500_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram500_run8.bind (run row17503Orientation.signs 8 0x953292a1a921952153212130a210321021a921a772969276a285718397a192a1a2517251325182312130321095a887a5))).map Grid.toRows)
private def box17503_14_gram500_run16 : Option (Grid 11) := box17503_14_gram500_run16Rows.map Grid.ofRows
private theorem box17503_14_gram500_run16_eq : (box17503_14_gram500_run8.bind (run row17503Orientation.signs 8 0x953292a1a921952153212130a210321021a921a772969276a285718397a192a1a2517251325182312130321095a887a5)) = box17503_14_gram500_run16 := by decide +kernel

private def box17503_14_gram500_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram500_run16.bind (run row17503Orientation.signs 8 0x953292a1a921952153212130a210321021a921a772969276a285718397a192a1))).map Grid.toRows)
private def box17503_14_gram500_run24 : Option (Grid 11) := box17503_14_gram500_run24Rows.map Grid.ofRows
private theorem box17503_14_gram500_run24_eq : (box17503_14_gram500_run16.bind (run row17503Orientation.signs 8 0x953292a1a921952153212130a210321021a921a772969276a285718397a192a1)) = box17503_14_gram500_run24 := by decide +kernel

private def box17503_14_gram500_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram500_run24.bind (run row17503Orientation.signs 8 0x953292a1a921952153212130a2103210))).map Grid.toRows)
private def box17503_14_gram500_run32 : Option (Grid 11) := box17503_14_gram500_run32Rows.map Grid.ofRows
private theorem box17503_14_gram500_run32_eq : (box17503_14_gram500_run24.bind (run row17503Orientation.signs 8 0x953292a1a921952153212130a2103210)) = box17503_14_gram500_run32 := by decide +kernel

private theorem box17503_14_gram500_run : box17503_14_gram499_left.bind (run row17503Orientation.signs 40 0x953292a1a921952153212130a210321021a921a772969276a285718397a192a1a2517251325182312130321095a887a5715375a193813251a94121a053a891a851a8a285718387a1a381a08182313210) = box17503_14_gram500_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x953292a1a921952153212130a210321021a921a772969276a285718397a192a1a2517251325182312130321095a887a5715375a193813251a94121a053a891a851a8a285718387a1a381a08182313210 box17503_14_gram500_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x953292a1a921952153212130a210321021a921a772969276a285718397a192a1a2517251325182312130321095a887a5715375a193813251a94121a053a891a8 box17503_14_gram500_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x953292a1a921952153212130a210321021a921a772969276a285718397a192a1a2517251325182312130321095a887a5 box17503_14_gram500_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x953292a1a921952153212130a210321021a921a772969276a285718397a192a1 box17503_14_gram500_run24_eq (box17503_14_gram500_run32_eq))))

def box17503_14_gram500 : Tree 11 := .close 40 0x953292a1a921952153212130a210321021a921a772969276a285718397a192a1a2517251325182312130321095a887a5715375a193813251a94121a053a891a851a8a285718387a1a381a08182313210
private theorem box17503_14_gram500_checked : box17503_14_gram500.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram499_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram500_run (by decide +kernel)

private def box17503_14_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram499_right.bind (run row17503Orientation.signs 8 0x726442936492643274a192a142a1a2517251213032104298649772969276938471836372976297a187a174a192a14351725142513251823121303210729687a582a5715375a154a192a1a251325121a053a851a884a1a381a081))).map Grid.toRows)
private def box17503_14_gram501_run0 : Option (Grid 11) := box17503_14_gram501_run0Rows.map Grid.ofRows
private theorem box17503_14_gram501_run0_eq : (box17503_14_gram499_right.bind (run row17503Orientation.signs 8 0x726442936492643274a192a142a1a2517251213032104298649772969276938471836372976297a187a174a192a14351725142513251823121303210729687a582a5715375a154a192a1a251325121a053a851a884a1a381a081)) = box17503_14_gram501_run0 := by decide +kernel

private def box17503_14_gram501_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram501_run0.bind (run row17503Orientation.signs 8 0x726442936492643274a192a142a1a2517251213032104298649772969276938471836372976297a187a174a192a14351725142513251823121303210729687a582a5715375a154a192a1))).map Grid.toRows)
private def box17503_14_gram501_run8 : Option (Grid 11) := box17503_14_gram501_run8Rows.map Grid.ofRows
private theorem box17503_14_gram501_run8_eq : (box17503_14_gram501_run0.bind (run row17503Orientation.signs 8 0x726442936492643274a192a142a1a2517251213032104298649772969276938471836372976297a187a174a192a14351725142513251823121303210729687a582a5715375a154a192a1)) = box17503_14_gram501_run8 := by decide +kernel

private def box17503_14_gram501_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram501_run8.bind (run row17503Orientation.signs 8 0x726442936492643274a192a142a1a2517251213032104298649772969276938471836372976297a187a174a192a1435172514251325182312130))).map Grid.toRows)
private def box17503_14_gram501_run16 : Option (Grid 11) := box17503_14_gram501_run16Rows.map Grid.ofRows
private theorem box17503_14_gram501_run16_eq : (box17503_14_gram501_run8.bind (run row17503Orientation.signs 8 0x726442936492643274a192a142a1a2517251213032104298649772969276938471836372976297a187a174a192a1435172514251325182312130)) = box17503_14_gram501_run16 := by decide +kernel

private def box17503_14_gram501_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram501_run16.bind (run row17503Orientation.signs 8 0x726442936492643274a192a142a1a2517251213032104298649772969276938471836372976297a187a1))).map Grid.toRows)
private def box17503_14_gram501_run24 : Option (Grid 11) := box17503_14_gram501_run24Rows.map Grid.ofRows
private theorem box17503_14_gram501_run24_eq : (box17503_14_gram501_run16.bind (run row17503Orientation.signs 8 0x726442936492643274a192a142a1a2517251213032104298649772969276938471836372976297a187a1)) = box17503_14_gram501_run24 := by decide +kernel

private def box17503_14_gram501_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram501_run24.bind (run row17503Orientation.signs 8 0x726442936492643274a192a142a1a25172512130321042986497))).map Grid.toRows)
private def box17503_14_gram501_run32 : Option (Grid 11) := box17503_14_gram501_run32Rows.map Grid.ofRows
private theorem box17503_14_gram501_run32_eq : (box17503_14_gram501_run24.bind (run row17503Orientation.signs 8 0x726442936492643274a192a142a1a25172512130321042986497)) = box17503_14_gram501_run32 := by decide +kernel

private def box17503_14_gram501_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram501_run32.bind (run row17503Orientation.signs 5 0x726442936492643274a1))).map Grid.toRows)
private def box17503_14_gram501_run40 : Option (Grid 11) := box17503_14_gram501_run40Rows.map Grid.ofRows
private theorem box17503_14_gram501_run40_eq : (box17503_14_gram501_run32.bind (run row17503Orientation.signs 5 0x726442936492643274a1)) = box17503_14_gram501_run40 := by decide +kernel

private theorem box17503_14_gram501_run : box17503_14_gram499_right.bind (run row17503Orientation.signs 45 0x726442936492643274a192a142a1a2517251213032104298649772969276938471836372976297a187a174a192a14351725142513251823121303210729687a582a5715375a154a192a1a251325121a053a851a884a1a381a081) = box17503_14_gram501_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x726442936492643274a192a142a1a2517251213032104298649772969276938471836372976297a187a174a192a14351725142513251823121303210729687a582a5715375a154a192a1a251325121a053a851a884a1a381a081 box17503_14_gram501_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x726442936492643274a192a142a1a2517251213032104298649772969276938471836372976297a187a174a192a14351725142513251823121303210729687a582a5715375a154a192a1 box17503_14_gram501_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x726442936492643274a192a142a1a2517251213032104298649772969276938471836372976297a187a174a192a1435172514251325182312130 box17503_14_gram501_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x726442936492643274a192a142a1a2517251213032104298649772969276938471836372976297a187a1 box17503_14_gram501_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x726442936492643274a192a142a1a25172512130321042986497 box17503_14_gram501_run32_eq (box17503_14_gram501_run40_eq)))))

def box17503_14_gram501 : Tree 11 := .close 45 0x726442936492643274a192a142a1a2517251213032104298649772969276938471836372976297a187a174a192a14351725142513251823121303210729687a582a5715375a154a192a1a251325121a053a851a884a1a381a081
private theorem box17503_14_gram501_checked : box17503_14_gram501.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram499_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram501_run (by decide +kernel)

def box17503_14_gram499 : Tree 11 := .split 23 0x325121a0a25121a0a25121a0a25121a087a575a1a041403151a85198954354a1438153a851a897a184a1a381a941 8 10 (-120531725100088) box17503_14_gram500 box17503_14_gram501
private theorem box17503_14_gram499_checked : box17503_14_gram499.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram498_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram499_run box17503_14_gram499_left_eq box17503_14_gram499_right_eq box17503_14_gram500_checked box17503_14_gram501_checked

private def box17503_14_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram498_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a04140315198954354a19381438153a891a851a8519891a4954387a184a154a1a381a081))).map Grid.toRows)
private def box17503_14_gram502_run0 : Option (Grid 11) := box17503_14_gram502_run0Rows.map Grid.ofRows
private theorem box17503_14_gram502_run0_eq : (box17503_14_gram498_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a04140315198954354a19381438153a891a851a8519891a4954387a184a154a1a381a081)) = box17503_14_gram502_run0 := by decide +kernel

private def box17503_14_gram502_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram502_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a04140315198954354a19381438153a891a851a8))).map Grid.toRows)
private def box17503_14_gram502_run8 : Option (Grid 11) := box17503_14_gram502_run8Rows.map Grid.ofRows
private theorem box17503_14_gram502_run8_eq : (box17503_14_gram502_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a04140315198954354a19381438153a891a851a8)) = box17503_14_gram502_run8 := by decide +kernel

private def box17503_14_gram502_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram502_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a0414031))).map Grid.toRows)
private def box17503_14_gram502_run16 : Option (Grid 11) := box17503_14_gram502_run16Rows.map Grid.ofRows
private theorem box17503_14_gram502_run16_eq : (box17503_14_gram502_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a0414031)) = box17503_14_gram502_run16 := by decide +kernel

private def box17503_14_gram502_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram502_run16.bind (run row17503Orientation.signs 2 0xa25121a0))).map Grid.toRows)
private def box17503_14_gram502_run24 : Option (Grid 11) := box17503_14_gram502_run24Rows.map Grid.ofRows
private theorem box17503_14_gram502_run24_eq : (box17503_14_gram502_run16.bind (run row17503Orientation.signs 2 0xa25121a0)) = box17503_14_gram502_run24 := by decide +kernel

private theorem box17503_14_gram502_run : box17503_14_gram498_right.bind (run row17503Orientation.signs 26 0xa25121a0a25121a0a25121a0a25121a0a04140315198954354a19381438153a891a851a8519891a4954387a184a154a1a381a081) = box17503_14_gram502_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa25121a0a25121a0a25121a0a25121a0a04140315198954354a19381438153a891a851a8519891a4954387a184a154a1a381a081 box17503_14_gram502_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa25121a0a25121a0a25121a0a25121a0a04140315198954354a19381438153a891a851a8 box17503_14_gram502_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa25121a0a25121a0a25121a0a25121a0a0414031 box17503_14_gram502_run16_eq (box17503_14_gram502_run24_eq)))

private def box17503_14_gram502_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram502_run24 0 0 8 10 (-120531725100088) false).map Grid.toRows)
private def box17503_14_gram502_left : Option (Grid 11) := box17503_14_gram502_leftRows.map Grid.ofRows
private theorem box17503_14_gram502_left_eq : splitChild? row17503Orientation.signs box17503_14_gram502_run24 0 0 8 10 (-120531725100088) false = box17503_14_gram502_left := by decide +kernel

private def box17503_14_gram502_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram502_run24 0 0 8 10 (-120531725100088) true).map Grid.toRows)
private def box17503_14_gram502_right : Option (Grid 11) := box17503_14_gram502_rightRows.map Grid.ofRows
private theorem box17503_14_gram502_right_eq : splitChild? row17503Orientation.signs box17503_14_gram502_run24 0 0 8 10 (-120531725100088) true = box17503_14_gram502_right := by decide +kernel

private def box17503_14_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram502_left.bind (run row17503Orientation.signs 8 0x217661946453637272a16521213032107296a2856194659292a1a251325182312130321064a961a9519897a13251a94121a095a853a891a851a8718387a1a381a081))).map Grid.toRows)
private def box17503_14_gram503_run0 : Option (Grid 11) := box17503_14_gram503_run0Rows.map Grid.ofRows
private theorem box17503_14_gram503_run0_eq : (box17503_14_gram502_left.bind (run row17503Orientation.signs 8 0x217661946453637272a16521213032107296a2856194659292a1a251325182312130321064a961a9519897a13251a94121a095a853a891a851a8718387a1a381a081)) = box17503_14_gram503_run0 := by decide +kernel

private def box17503_14_gram503_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram503_run0.bind (run row17503Orientation.signs 8 0x217661946453637272a16521213032107296a2856194659292a1a251325182312130321064a961a9519897a13251a94121a0))).map Grid.toRows)
private def box17503_14_gram503_run8 : Option (Grid 11) := box17503_14_gram503_run8Rows.map Grid.ofRows
private theorem box17503_14_gram503_run8_eq : (box17503_14_gram503_run0.bind (run row17503Orientation.signs 8 0x217661946453637272a16521213032107296a2856194659292a1a251325182312130321064a961a9519897a13251a94121a0)) = box17503_14_gram503_run8 := by decide +kernel

private def box17503_14_gram503_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram503_run8.bind (run row17503Orientation.signs 8 0x217661946453637272a16521213032107296a2856194659292a1a251325182312130))).map Grid.toRows)
private def box17503_14_gram503_run16 : Option (Grid 11) := box17503_14_gram503_run16Rows.map Grid.ofRows
private theorem box17503_14_gram503_run16_eq : (box17503_14_gram503_run8.bind (run row17503Orientation.signs 8 0x217661946453637272a16521213032107296a2856194659292a1a251325182312130)) = box17503_14_gram503_run16 := by decide +kernel

private def box17503_14_gram503_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram503_run16.bind (run row17503Orientation.signs 8 0x217661946453637272a16521213032107296))).map Grid.toRows)
private def box17503_14_gram503_run24 : Option (Grid 11) := box17503_14_gram503_run24Rows.map Grid.ofRows
private theorem box17503_14_gram503_run24_eq : (box17503_14_gram503_run16.bind (run row17503Orientation.signs 8 0x217661946453637272a16521213032107296)) = box17503_14_gram503_run24 := by decide +kernel

private def box17503_14_gram503_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram503_run24.bind (run row17503Orientation.signs 1 0x2176))).map Grid.toRows)
private def box17503_14_gram503_run32 : Option (Grid 11) := box17503_14_gram503_run32Rows.map Grid.ofRows
private theorem box17503_14_gram503_run32_eq : (box17503_14_gram503_run24.bind (run row17503Orientation.signs 1 0x2176)) = box17503_14_gram503_run32 := by decide +kernel

private theorem box17503_14_gram503_run : box17503_14_gram502_left.bind (run row17503Orientation.signs 33 0x217661946453637272a16521213032107296a2856194659292a1a251325182312130321064a961a9519897a13251a94121a095a853a891a851a8718387a1a381a081) = box17503_14_gram503_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x217661946453637272a16521213032107296a2856194659292a1a251325182312130321064a961a9519897a13251a94121a095a853a891a851a8718387a1a381a081 box17503_14_gram503_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x217661946453637272a16521213032107296a2856194659292a1a251325182312130321064a961a9519897a13251a94121a0 box17503_14_gram503_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x217661946453637272a16521213032107296a2856194659292a1a251325182312130 box17503_14_gram503_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x217661946453637272a16521213032107296 box17503_14_gram503_run24_eq (box17503_14_gram503_run32_eq))))

def box17503_14_gram503 : Tree 11 := .close 33 0x217661946453637272a16521213032107296a2856194659292a1a251325182312130321064a961a9519897a13251a94121a095a853a891a851a8718387a1a381a081
private theorem box17503_14_gram503_checked : box17503_14_gram503.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram502_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram503_run (by decide +kernel)

private def box17503_14_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram502_right.bind (run row17503Orientation.signs 8 0xa42121a7729692764276a285645365926372976297a174a192a1a2517251325182312130321072967183976292a14351a251725142513251213095a887a575a154a13251a94153a891a851a8a38121a03210))).map Grid.toRows)
private def box17503_14_gram504_run0 : Option (Grid 11) := box17503_14_gram504_run0Rows.map Grid.ofRows
private theorem box17503_14_gram504_run0_eq : (box17503_14_gram502_right.bind (run row17503Orientation.signs 8 0xa42121a7729692764276a285645365926372976297a174a192a1a2517251325182312130321072967183976292a14351a251725142513251213095a887a575a154a13251a94153a891a851a8a38121a03210)) = box17503_14_gram504_run0 := by decide +kernel

private def box17503_14_gram504_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram504_run0.bind (run row17503Orientation.signs 8 0xa42121a7729692764276a285645365926372976297a174a192a1a2517251325182312130321072967183976292a14351a251725142513251213095a887a575a154a1))).map Grid.toRows)
private def box17503_14_gram504_run8 : Option (Grid 11) := box17503_14_gram504_run8Rows.map Grid.ofRows
private theorem box17503_14_gram504_run8_eq : (box17503_14_gram504_run0.bind (run row17503Orientation.signs 8 0xa42121a7729692764276a285645365926372976297a174a192a1a2517251325182312130321072967183976292a14351a251725142513251213095a887a575a154a1)) = box17503_14_gram504_run8 := by decide +kernel

private def box17503_14_gram504_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram504_run8.bind (run row17503Orientation.signs 8 0xa42121a7729692764276a285645365926372976297a174a192a1a2517251325182312130321072967183976292a14351a251))).map Grid.toRows)
private def box17503_14_gram504_run16 : Option (Grid 11) := box17503_14_gram504_run16Rows.map Grid.ofRows
private theorem box17503_14_gram504_run16_eq : (box17503_14_gram504_run8.bind (run row17503Orientation.signs 8 0xa42121a7729692764276a285645365926372976297a174a192a1a2517251325182312130321072967183976292a14351a251)) = box17503_14_gram504_run16 := by decide +kernel

private def box17503_14_gram504_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram504_run16.bind (run row17503Orientation.signs 8 0xa42121a7729692764276a285645365926372976297a174a192a1a251725132518231))).map Grid.toRows)
private def box17503_14_gram504_run24 : Option (Grid 11) := box17503_14_gram504_run24Rows.map Grid.ofRows
private theorem box17503_14_gram504_run24_eq : (box17503_14_gram504_run16.bind (run row17503Orientation.signs 8 0xa42121a7729692764276a285645365926372976297a174a192a1a251725132518231)) = box17503_14_gram504_run24 := by decide +kernel

private def box17503_14_gram504_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram504_run24.bind (run row17503Orientation.signs 8 0xa42121a7729692764276a285645365926372))).map Grid.toRows)
private def box17503_14_gram504_run32 : Option (Grid 11) := box17503_14_gram504_run32Rows.map Grid.ofRows
private theorem box17503_14_gram504_run32_eq : (box17503_14_gram504_run24.bind (run row17503Orientation.signs 8 0xa42121a7729692764276a285645365926372)) = box17503_14_gram504_run32 := by decide +kernel

private def box17503_14_gram504_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram504_run32.bind (run row17503Orientation.signs 1 0xa421))).map Grid.toRows)
private def box17503_14_gram504_run40 : Option (Grid 11) := box17503_14_gram504_run40Rows.map Grid.ofRows
private theorem box17503_14_gram504_run40_eq : (box17503_14_gram504_run32.bind (run row17503Orientation.signs 1 0xa421)) = box17503_14_gram504_run40 := by decide +kernel

private theorem box17503_14_gram504_run : box17503_14_gram502_right.bind (run row17503Orientation.signs 41 0xa42121a7729692764276a285645365926372976297a174a192a1a2517251325182312130321072967183976292a14351a251725142513251213095a887a575a154a13251a94153a891a851a8a38121a03210) = box17503_14_gram504_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0xa42121a7729692764276a285645365926372976297a174a192a1a2517251325182312130321072967183976292a14351a251725142513251213095a887a575a154a13251a94153a891a851a8a38121a03210 box17503_14_gram504_run0_eq (run_from_eq row17503Orientation.signs 8 25 0xa42121a7729692764276a285645365926372976297a174a192a1a2517251325182312130321072967183976292a14351a251725142513251213095a887a575a154a1 box17503_14_gram504_run8_eq (run_from_eq row17503Orientation.signs 8 17 0xa42121a7729692764276a285645365926372976297a174a192a1a2517251325182312130321072967183976292a14351a251 box17503_14_gram504_run16_eq (run_from_eq row17503Orientation.signs 8 9 0xa42121a7729692764276a285645365926372976297a174a192a1a251725132518231 box17503_14_gram504_run24_eq (run_from_eq row17503Orientation.signs 8 1 0xa42121a7729692764276a285645365926372 box17503_14_gram504_run32_eq (box17503_14_gram504_run40_eq)))))

def box17503_14_gram504 : Tree 11 := .close 41 0xa42121a7729692764276a285645365926372976297a174a192a1a2517251325182312130321072967183976292a14351a251725142513251213095a887a575a154a13251a94153a891a851a8a38121a03210
private theorem box17503_14_gram504_checked : box17503_14_gram504.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram502_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram504_run (by decide +kernel)

def box17503_14_gram502 : Tree 11 := .split 26 0xa25121a0a25121a0a25121a0a25121a0a04140315198954354a19381438153a891a851a8519891a4954387a184a154a1a381a081 8 10 (-120531725100088) box17503_14_gram503 box17503_14_gram504
private theorem box17503_14_gram502_checked : box17503_14_gram502.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram498_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram502_run box17503_14_gram502_left_eq box17503_14_gram502_right_eq box17503_14_gram503_checked box17503_14_gram504_checked

def box17503_14_gram498 : Tree 11 := .split 24 0x745375a15198954354a15198954354a15198954354a1519853a8954354a1a341438153a851a884a1a3819381a0818031 1 10 (95875114386181) box17503_14_gram499 box17503_14_gram502
private theorem box17503_14_gram498_checked : box17503_14_gram498.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram497_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram498_run box17503_14_gram498_left_eq box17503_14_gram498_right_eq box17503_14_gram499_checked box17503_14_gram502_checked

private def box17503_14_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram497_right.bind (run row17503Orientation.signs 8 0x21766194648272a142a182312130321032a84298a285869292a182312130321032a8a285823121a03210a251a341a041403121a064a9519882a5954354a14381a941a0414031a21053a891a851a8938484a1a3814381a0818431))).map Grid.toRows)
private def box17503_14_gram505_run0 : Option (Grid 11) := box17503_14_gram505_run0Rows.map Grid.ofRows
private theorem box17503_14_gram505_run0_eq : (box17503_14_gram497_right.bind (run row17503Orientation.signs 8 0x21766194648272a142a182312130321032a84298a285869292a182312130321032a8a285823121a03210a251a341a041403121a064a9519882a5954354a14381a941a0414031a21053a891a851a8938484a1a3814381a0818431)) = box17503_14_gram505_run0 := by decide +kernel

private def box17503_14_gram505_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram505_run0.bind (run row17503Orientation.signs 8 0x21766194648272a142a182312130321032a84298a285869292a182312130321032a8a285823121a03210a251a341a041403121a064a9519882a5954354a14381a941a0414031a21053a8))).map Grid.toRows)
private def box17503_14_gram505_run8 : Option (Grid 11) := box17503_14_gram505_run8Rows.map Grid.ofRows
private theorem box17503_14_gram505_run8_eq : (box17503_14_gram505_run0.bind (run row17503Orientation.signs 8 0x21766194648272a142a182312130321032a84298a285869292a182312130321032a8a285823121a03210a251a341a041403121a064a9519882a5954354a14381a941a0414031a21053a8)) = box17503_14_gram505_run8 := by decide +kernel

private def box17503_14_gram505_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram505_run8.bind (run row17503Orientation.signs 8 0x21766194648272a142a182312130321032a84298a285869292a182312130321032a8a285823121a03210a251a341a041403121a064a9519882a5))).map Grid.toRows)
private def box17503_14_gram505_run16 : Option (Grid 11) := box17503_14_gram505_run16Rows.map Grid.ofRows
private theorem box17503_14_gram505_run16_eq : (box17503_14_gram505_run8.bind (run row17503Orientation.signs 8 0x21766194648272a142a182312130321032a84298a285869292a182312130321032a8a285823121a03210a251a341a041403121a064a9519882a5)) = box17503_14_gram505_run16 := by decide +kernel

private def box17503_14_gram505_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram505_run16.bind (run row17503Orientation.signs 8 0x21766194648272a142a182312130321032a84298a285869292a182312130321032a8a285823121a03210))).map Grid.toRows)
private def box17503_14_gram505_run24 : Option (Grid 11) := box17503_14_gram505_run24Rows.map Grid.ofRows
private theorem box17503_14_gram505_run24_eq : (box17503_14_gram505_run16.bind (run row17503Orientation.signs 8 0x21766194648272a142a182312130321032a84298a285869292a182312130321032a8a285823121a03210)) = box17503_14_gram505_run24 := by decide +kernel

private def box17503_14_gram505_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram505_run24.bind (run row17503Orientation.signs 8 0x21766194648272a142a182312130321032a84298a285869292a1))).map Grid.toRows)
private def box17503_14_gram505_run32 : Option (Grid 11) := box17503_14_gram505_run32Rows.map Grid.ofRows
private theorem box17503_14_gram505_run32_eq : (box17503_14_gram505_run24.bind (run row17503Orientation.signs 8 0x21766194648272a142a182312130321032a84298a285869292a1)) = box17503_14_gram505_run32 := by decide +kernel

private def box17503_14_gram505_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram505_run32.bind (run row17503Orientation.signs 5 0x21766194648272a142a1))).map Grid.toRows)
private def box17503_14_gram505_run40 : Option (Grid 11) := box17503_14_gram505_run40Rows.map Grid.ofRows
private theorem box17503_14_gram505_run40_eq : (box17503_14_gram505_run32.bind (run row17503Orientation.signs 5 0x21766194648272a142a1)) = box17503_14_gram505_run40 := by decide +kernel

private theorem box17503_14_gram505_run : box17503_14_gram497_right.bind (run row17503Orientation.signs 45 0x21766194648272a142a182312130321032a84298a285869292a182312130321032a8a285823121a03210a251a341a041403121a064a9519882a5954354a14381a941a0414031a21053a891a851a8938484a1a3814381a0818431) = box17503_14_gram505_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x21766194648272a142a182312130321032a84298a285869292a182312130321032a8a285823121a03210a251a341a041403121a064a9519882a5954354a14381a941a0414031a21053a891a851a8938484a1a3814381a0818431 box17503_14_gram505_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x21766194648272a142a182312130321032a84298a285869292a182312130321032a8a285823121a03210a251a341a041403121a064a9519882a5954354a14381a941a0414031a21053a8 box17503_14_gram505_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x21766194648272a142a182312130321032a84298a285869292a182312130321032a8a285823121a03210a251a341a041403121a064a9519882a5 box17503_14_gram505_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x21766194648272a142a182312130321032a84298a285869292a182312130321032a8a285823121a03210 box17503_14_gram505_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x21766194648272a142a182312130321032a84298a285869292a1 box17503_14_gram505_run32_eq (box17503_14_gram505_run40_eq)))))

def box17503_14_gram505 : Tree 11 := .close 45 0x21766194648272a142a182312130321032a84298a285869292a182312130321032a8a285823121a03210a251a341a041403121a064a9519882a5954354a14381a941a0414031a21053a891a851a8938484a1a3814381a0818431
private theorem box17503_14_gram505_checked : box17503_14_gram505.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram497_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram505_run (by decide +kernel)

def box17503_14_gram497 : Tree 11 := .split 3 0x91a8a28584a1 1 8 (188687280159868) box17503_14_gram498 box17503_14_gram505
theorem box17503_14_gram497_checked : box17503_14_gram497.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram496_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram497_run box17503_14_gram497_left_eq box17503_14_gram497_right_eq box17503_14_gram498_checked box17503_14_gram505_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
