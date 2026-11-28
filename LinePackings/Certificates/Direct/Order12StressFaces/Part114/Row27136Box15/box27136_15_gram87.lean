module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box15.Bounds

/-! # Gram checks for row 27136 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27136_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram86_left.bind (run row27136Orientation.signs 2 0x42977194))).map Grid.toRows)
private def box27136_15_gram87_run0 : Option (Grid 12) := box27136_15_gram87_run0Rows.map Grid.ofRows
private theorem box27136_15_gram87_run0_eq : (box27136_15_gram86_left.bind (run row27136Orientation.signs 2 0x42977194)) = box27136_15_gram87_run0 := by decide +kernel

private theorem box27136_15_gram87_run : box27136_15_gram86_left.bind (run row27136Orientation.signs 2 0x42977194) = box27136_15_gram87_run0 :=
  box27136_15_gram87_run0_eq

private def box27136_15_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram87_run0 0 0 3 7 (132722931492699) false).map Grid.toRows)
private def box27136_15_gram87_left : Option (Grid 12) := box27136_15_gram87_leftRows.map Grid.ofRows
private theorem box27136_15_gram87_left_eq : splitChild? row27136Orientation.signs box27136_15_gram87_run0 0 0 3 7 (132722931492699) false = box27136_15_gram87_left := by decide +kernel

private def box27136_15_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram87_run0 0 0 3 7 (132722931492699) true).map Grid.toRows)
private def box27136_15_gram87_right : Option (Grid 12) := box27136_15_gram87_rightRows.map Grid.ofRows
private theorem box27136_15_gram87_right_eq : splitChild? row27136Orientation.signs box27136_15_gram87_run0 0 0 3 7 (132722931492699) true = box27136_15_gram87_right := by decide +kernel

private def box27136_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram87_left.bind (run row27136Orientation.signs 23 0xa27482739781427142312180321082733280218082738143804332108473827121808430b0878273807371437043))).map Grid.toRows)
private def box27136_15_gram88_run0 : Option (Grid 12) := box27136_15_gram88_run0Rows.map Grid.ofRows
private theorem box27136_15_gram88_run0_eq : (box27136_15_gram87_left.bind (run row27136Orientation.signs 23 0xa27482739781427142312180321082733280218082738143804332108473827121808430b0878273807371437043)) = box27136_15_gram88_run0 := by decide +kernel

private theorem box27136_15_gram88_run : box27136_15_gram87_left.bind (run row27136Orientation.signs 23 0xa27482739781427142312180321082733280218082738143804332108473827121808430b0878273807371437043) = box27136_15_gram88_run0 :=
  box27136_15_gram88_run0_eq

private def box27136_15_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram88_run0 0 0 4 7 (-49555436626611) false).map Grid.toRows)
private def box27136_15_gram88_left : Option (Grid 12) := box27136_15_gram88_leftRows.map Grid.ofRows
private theorem box27136_15_gram88_left_eq : splitChild? row27136Orientation.signs box27136_15_gram88_run0 0 0 4 7 (-49555436626611) false = box27136_15_gram88_left := by decide +kernel

private def box27136_15_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram88_run0 0 0 4 7 (-49555436626611) true).map Grid.toRows)
private def box27136_15_gram88_right : Option (Grid 12) := box27136_15_gram88_rightRows.map Grid.ofRows
private theorem box27136_15_gram88_right_eq : splitChild? row27136Orientation.signs box27136_15_gram88_run0 0 0 4 7 (-49555436626611) true = box27136_15_gram88_right := by decide +kernel

private def box27136_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram88_left.bind (run row27136Orientation.signs 23 0xa1b5ba40b498b198a174b9a3b0a3ba538143b043ba51a140a130b498b198a974a074847371437043b982a0729281))).map Grid.toRows)
private def box27136_15_gram89_run0 : Option (Grid 12) := box27136_15_gram89_run0Rows.map Grid.ofRows
private theorem box27136_15_gram89_run0_eq : (box27136_15_gram88_left.bind (run row27136Orientation.signs 23 0xa1b5ba40b498b198a174b9a3b0a3ba538143b043ba51a140a130b498b198a974a074847371437043b982a0729281)) = box27136_15_gram89_run0 := by decide +kernel

private theorem box27136_15_gram89_run : box27136_15_gram88_left.bind (run row27136Orientation.signs 23 0xa1b5ba40b498b198a174b9a3b0a3ba538143b043ba51a140a130b498b198a974a074847371437043b982a0729281) = box27136_15_gram89_run0 :=
  box27136_15_gram89_run0_eq

def box27136_15_gram89 : Tree 12 := .close 23 0xa1b5ba40b498b198a174b9a3b0a3ba538143b043ba51a140a130b498b198a974a074847371437043b982a0729281
private theorem box27136_15_gram89_checked : box27136_15_gram89.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram88_left = true :=
  Tree.checkToFrom_close_eq box27136_15_gram89_run (by decide +kernel)

private def box27136_15_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram88_right.bind (run row27136Orientation.signs 32 0xb0a550b4b0a450a454b3ba5350b154a1b4a0ba40a340a140b198a1b59174a074ba53b043a0729781b0a8b498b398b1989374a2749174b9a3ba53814397814271ba51b198b1a571a4a194a094a974a874917490748473807371437043b98292812180))).map Grid.toRows)
private def box27136_15_gram90_run0 : Option (Grid 12) := box27136_15_gram90_run0Rows.map Grid.ofRows
private theorem box27136_15_gram90_run0_eq : (box27136_15_gram88_right.bind (run row27136Orientation.signs 32 0xb0a550b4b0a450a454b3ba5350b154a1b4a0ba40a340a140b198a1b59174a074ba53b043a0729781b0a8b498b398b1989374a2749174b9a3ba53814397814271ba51b198b1a571a4a194a094a974a874917490748473807371437043b98292812180)) = box27136_15_gram90_run0 := by decide +kernel

private def box27136_15_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram90_run0.bind (run row27136Orientation.signs 17 0xb0a550b4b0a450a454b3ba5350b154a1b4a0ba40a340a140b198a1b59174a074ba53))).map Grid.toRows)
private def box27136_15_gram90_run32 : Option (Grid 12) := box27136_15_gram90_run32Rows.map Grid.ofRows
private theorem box27136_15_gram90_run32_eq : (box27136_15_gram90_run0.bind (run row27136Orientation.signs 17 0xb0a550b4b0a450a454b3ba5350b154a1b4a0ba40a340a140b198a1b59174a074ba53)) = box27136_15_gram90_run32 := by decide +kernel

private theorem box27136_15_gram90_run : box27136_15_gram88_right.bind (run row27136Orientation.signs 49 0xb0a550b4b0a450a454b3ba5350b154a1b4a0ba40a340a140b198a1b59174a074ba53b043a0729781b0a8b498b398b1989374a2749174b9a3ba53814397814271ba51b198b1a571a4a194a094a974a874917490748473807371437043b98292812180) = box27136_15_gram90_run32 :=
  run_from_eq row27136Orientation.signs 32 17 0xb0a550b4b0a450a454b3ba5350b154a1b4a0ba40a340a140b198a1b59174a074ba53b043a0729781b0a8b498b398b1989374a2749174b9a3ba53814397814271ba51b198b1a571a4a194a094a974a874917490748473807371437043b98292812180 box27136_15_gram90_run0_eq (box27136_15_gram90_run32_eq)

def box27136_15_gram90 : Tree 12 := .close 49 0xb0a550b4b0a450a454b3ba5350b154a1b4a0ba40a340a140b198a1b59174a074ba53b043a0729781b0a8b498b398b1989374a2749174b9a3ba53814397814271ba51b198b1a571a4a194a094a974a874917490748473807371437043b98292812180
private theorem box27136_15_gram90_checked : box27136_15_gram90.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram88_right = true :=
  Tree.checkToFrom_close_eq box27136_15_gram90_run (by decide +kernel)

def box27136_15_gram88 : Tree 12 := .split 23 0xa27482739781427142312180321082733280218082738143804332108473827121808430b0878273807371437043 4 7 (-49555436626611) box27136_15_gram89 box27136_15_gram90
private theorem box27136_15_gram88_checked : box27136_15_gram88.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram87_left = true :=
  Tree.checkToFrom_split_eq box27136_15_gram88_run box27136_15_gram88_left_eq box27136_15_gram88_right_eq box27136_15_gram89_checked box27136_15_gram90_checked

private def box27136_15_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram87_right.bind (run row27136Orientation.signs 1 0x8473))).map Grid.toRows)
private def box27136_15_gram91_run0 : Option (Grid 12) := box27136_15_gram91_run0Rows.map Grid.ofRows
private theorem box27136_15_gram91_run0_eq : (box27136_15_gram87_right.bind (run row27136Orientation.signs 1 0x8473)) = box27136_15_gram91_run0 := by decide +kernel

private theorem box27136_15_gram91_run : box27136_15_gram87_right.bind (run row27136Orientation.signs 1 0x8473) = box27136_15_gram91_run0 :=
  box27136_15_gram91_run0_eq

private def box27136_15_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram91_run0 0 0 4 7 (-49555436626611) false).map Grid.toRows)
private def box27136_15_gram91_left : Option (Grid 12) := box27136_15_gram91_leftRows.map Grid.ofRows
private theorem box27136_15_gram91_left_eq : splitChild? row27136Orientation.signs box27136_15_gram91_run0 0 0 4 7 (-49555436626611) false = box27136_15_gram91_left := by decide +kernel

private def box27136_15_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram91_run0 0 0 4 7 (-49555436626611) true).map Grid.toRows)
private def box27136_15_gram91_right : Option (Grid 12) := box27136_15_gram91_rightRows.map Grid.ofRows
private theorem box27136_15_gram91_right_eq : splitChild? row27136Orientation.signs box27136_15_gram91_run0 0 0 4 7 (-49555436626611) true = box27136_15_gram91_right := by decide +kernel

private def box27136_15_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram91_left.bind (run row27136Orientation.signs 5 0x6072a1947194a9747043))).map Grid.toRows)
private def box27136_15_gram92_run0 : Option (Grid 12) := box27136_15_gram92_run0Rows.map Grid.ofRows
private theorem box27136_15_gram92_run0_eq : (box27136_15_gram91_left.bind (run row27136Orientation.signs 5 0x6072a1947194a9747043)) = box27136_15_gram92_run0 := by decide +kernel

private theorem box27136_15_gram92_run : box27136_15_gram91_left.bind (run row27136Orientation.signs 5 0x6072a1947194a9747043) = box27136_15_gram92_run0 :=
  box27136_15_gram92_run0_eq

private def box27136_15_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram92_run0 0 0 3 7 (138221211932466) false).map Grid.toRows)
private def box27136_15_gram92_left : Option (Grid 12) := box27136_15_gram92_leftRows.map Grid.ofRows
private theorem box27136_15_gram92_left_eq : splitChild? row27136Orientation.signs box27136_15_gram92_run0 0 0 3 7 (138221211932466) false = box27136_15_gram92_left := by decide +kernel

private def box27136_15_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram92_run0 0 0 3 7 (138221211932466) true).map Grid.toRows)
private def box27136_15_gram92_right : Option (Grid 12) := box27136_15_gram92_rightRows.map Grid.ofRows
private theorem box27136_15_gram92_right_eq : splitChild? row27136Orientation.signs box27136_15_gram92_run0 0 0 3 7 (138221211932466) true = box27136_15_gram92_right := by decide +kernel

private def box27136_15_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram92_left.bind (run row27136Orientation.signs 32 0xb1a5ba6363a0a64063a9b398b198a6976497a97493749174a6b3b9a3ba5376929781928182712180637063a960a9a69792766394814380437692978192818271ba512180b1986497927693849174a074847381437692b982928184718271a0412180b1a5a174847382738173807371437043))).map Grid.toRows)
private def box27136_15_gram93_run0 : Option (Grid 12) := box27136_15_gram93_run0Rows.map Grid.ofRows
private theorem box27136_15_gram93_run0_eq : (box27136_15_gram92_left.bind (run row27136Orientation.signs 32 0xb1a5ba6363a0a64063a9b398b198a6976497a97493749174a6b3b9a3ba5376929781928182712180637063a960a9a69792766394814380437692978192818271ba512180b1986497927693849174a074847381437692b982928184718271a0412180b1a5a174847382738173807371437043)) = box27136_15_gram93_run0 := by decide +kernel

private def box27136_15_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram93_run0.bind (run row27136Orientation.signs 25 0xb1a5ba6363a0a64063a9b398b198a6976497a97493749174a6b3b9a3ba5376929781928182712180637063a960a9a6979276))).map Grid.toRows)
private def box27136_15_gram93_run32 : Option (Grid 12) := box27136_15_gram93_run32Rows.map Grid.ofRows
private theorem box27136_15_gram93_run32_eq : (box27136_15_gram93_run0.bind (run row27136Orientation.signs 25 0xb1a5ba6363a0a64063a9b398b198a6976497a97493749174a6b3b9a3ba5376929781928182712180637063a960a9a6979276)) = box27136_15_gram93_run32 := by decide +kernel

private theorem box27136_15_gram93_run : box27136_15_gram92_left.bind (run row27136Orientation.signs 57 0xb1a5ba6363a0a64063a9b398b198a6976497a97493749174a6b3b9a3ba5376929781928182712180637063a960a9a69792766394814380437692978192818271ba512180b1986497927693849174a074847381437692b982928184718271a0412180b1a5a174847382738173807371437043) = box27136_15_gram93_run32 :=
  run_from_eq row27136Orientation.signs 32 25 0xb1a5ba6363a0a64063a9b398b198a6976497a97493749174a6b3b9a3ba5376929781928182712180637063a960a9a69792766394814380437692978192818271ba512180b1986497927693849174a074847381437692b982928184718271a0412180b1a5a174847382738173807371437043 box27136_15_gram93_run0_eq (box27136_15_gram93_run32_eq)

def box27136_15_gram93 : Tree 12 := .close 57 0xb1a5ba6363a0a64063a9b398b198a6976497a97493749174a6b3b9a3ba5376929781928182712180637063a960a9a69792766394814380437692978192818271ba512180b1986497927693849174a074847381437692b982928184718271a0412180b1a5a174847382738173807371437043
private theorem box27136_15_gram93_checked : box27136_15_gram93.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram92_left = true :=
  Tree.checkToFrom_close_eq box27136_15_gram93_run (by decide +kernel)

private def box27136_15_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram92_right.bind (run row27136Orientation.signs 9 0x60728271a041218084738273807371437043))).map Grid.toRows)
private def box27136_15_gram94_run0 : Option (Grid 12) := box27136_15_gram94_run0Rows.map Grid.ofRows
private theorem box27136_15_gram94_run0_eq : (box27136_15_gram92_right.bind (run row27136Orientation.signs 9 0x60728271a041218084738273807371437043)) = box27136_15_gram94_run0 := by decide +kernel

private theorem box27136_15_gram94_run : box27136_15_gram92_right.bind (run row27136Orientation.signs 9 0x60728271a041218084738273807371437043) = box27136_15_gram94_run0 :=
  box27136_15_gram94_run0_eq

private def box27136_15_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram94_run0 0 0 4 7 (-52835280738779) false).map Grid.toRows)
private def box27136_15_gram94_left : Option (Grid 12) := box27136_15_gram94_leftRows.map Grid.ofRows
private theorem box27136_15_gram94_left_eq : splitChild? row27136Orientation.signs box27136_15_gram94_run0 0 0 4 7 (-52835280738779) false = box27136_15_gram94_left := by decide +kernel

private def box27136_15_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram94_run0 0 0 4 7 (-52835280738779) true).map Grid.toRows)
private def box27136_15_gram94_right : Option (Grid 12) := box27136_15_gram94_rightRows.map Grid.ofRows
private theorem box27136_15_gram94_right_eq : splitChild? row27136Orientation.signs box27136_15_gram94_run0 0 0 4 7 (-52835280738779) true = box27136_15_gram94_right := by decide +kernel

private def box27136_15_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram94_left.bind (run row27136Orientation.signs 21 0x60727692927150412180639454a350a39783714064979276a3749374a074807371437043769292717140))).map Grid.toRows)
private def box27136_15_gram95_run0 : Option (Grid 12) := box27136_15_gram95_run0Rows.map Grid.ofRows
private theorem box27136_15_gram95_run0_eq : (box27136_15_gram94_left.bind (run row27136Orientation.signs 21 0x60727692927150412180639454a350a39783714064979276a3749374a074807371437043769292717140)) = box27136_15_gram95_run0 := by decide +kernel

private theorem box27136_15_gram95_run : box27136_15_gram94_left.bind (run row27136Orientation.signs 21 0x60727692927150412180639454a350a39783714064979276a3749374a074807371437043769292717140) = box27136_15_gram95_run0 :=
  box27136_15_gram95_run0_eq

private def box27136_15_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram95_run0 0 0 3 7 (140970352152349) false).map Grid.toRows)
private def box27136_15_gram95_left : Option (Grid 12) := box27136_15_gram95_leftRows.map Grid.ofRows
private theorem box27136_15_gram95_left_eq : splitChild? row27136Orientation.signs box27136_15_gram95_run0 0 0 3 7 (140970352152349) false = box27136_15_gram95_left := by decide +kernel

private def box27136_15_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram95_run0 0 0 3 7 (140970352152349) true).map Grid.toRows)
private def box27136_15_gram95_right : Option (Grid 12) := box27136_15_gram95_rightRows.map Grid.ofRows
private theorem box27136_15_gram95_right_eq : splitChild? row27136Orientation.signs box27136_15_gram95_run0 0 0 3 7 (140970352152349) true = box27136_15_gram95_right := by decide +kernel

private def box27136_15_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram95_left.bind (run row27136Orientation.signs 31 0x742042bab498a2974297b2969276b4a5a974a274b9a38473ba53769254a19781928184718271a341534154a042802180a1749174a0748173807371437043))).map Grid.toRows)
private def box27136_15_gram96_run0 : Option (Grid 12) := box27136_15_gram96_run0Rows.map Grid.ofRows
private theorem box27136_15_gram96_run0_eq : (box27136_15_gram95_left.bind (run row27136Orientation.signs 31 0x742042bab498a2974297b2969276b4a5a974a274b9a38473ba53769254a19781928184718271a341534154a042802180a1749174a0748173807371437043)) = box27136_15_gram96_run0 := by decide +kernel

private theorem box27136_15_gram96_run : box27136_15_gram95_left.bind (run row27136Orientation.signs 31 0x742042bab498a2974297b2969276b4a5a974a274b9a38473ba53769254a19781928184718271a341534154a042802180a1749174a0748173807371437043) = box27136_15_gram96_run0 :=
  box27136_15_gram96_run0_eq

def box27136_15_gram96 : Tree 12 := .close 31 0x742042bab498a2974297b2969276b4a5a974a274b9a38473ba53769254a19781928184718271a341534154a042802180a1749174a0748173807371437043
private theorem box27136_15_gram96_checked : box27136_15_gram96.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram95_left = true :=
  Tree.checkToFrom_close_eq box27136_15_gram96_run (by decide +kernel)

private def box27136_15_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram95_right.bind (run row27136Orientation.signs 32 0x762076a960a9a69790a6a974a074a6b3ba53607270629781534163a0a640762063a960a9a6976497a974a6b354a38173ba537692607254a197819281827121806370714063a9a6976094a974a3749374a1749174a074907497838173807371437043))).map Grid.toRows)
private def box27136_15_gram97_run0 : Option (Grid 12) := box27136_15_gram97_run0Rows.map Grid.ofRows
private theorem box27136_15_gram97_run0_eq : (box27136_15_gram95_right.bind (run row27136Orientation.signs 32 0x762076a960a9a69790a6a974a074a6b3ba53607270629781534163a0a640762063a960a9a6976497a974a6b354a38173ba537692607254a197819281827121806370714063a9a6976094a974a3749374a1749174a074907497838173807371437043)) = box27136_15_gram97_run0 := by decide +kernel

private def box27136_15_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram97_run0.bind (run row27136Orientation.signs 17 0x762076a960a9a69790a6a974a074a6b3ba53607270629781534163a0a640762063a9))).map Grid.toRows)
private def box27136_15_gram97_run32 : Option (Grid 12) := box27136_15_gram97_run32Rows.map Grid.ofRows
private theorem box27136_15_gram97_run32_eq : (box27136_15_gram97_run0.bind (run row27136Orientation.signs 17 0x762076a960a9a69790a6a974a074a6b3ba53607270629781534163a0a640762063a9)) = box27136_15_gram97_run32 := by decide +kernel

private theorem box27136_15_gram97_run : box27136_15_gram95_right.bind (run row27136Orientation.signs 49 0x762076a960a9a69790a6a974a074a6b3ba53607270629781534163a0a640762063a960a9a6976497a974a6b354a38173ba537692607254a197819281827121806370714063a9a6976094a974a3749374a1749174a074907497838173807371437043) = box27136_15_gram97_run32 :=
  run_from_eq row27136Orientation.signs 32 17 0x762076a960a9a69790a6a974a074a6b3ba53607270629781534163a0a640762063a960a9a6976497a974a6b354a38173ba537692607254a197819281827121806370714063a9a6976094a974a3749374a1749174a074907497838173807371437043 box27136_15_gram97_run0_eq (box27136_15_gram97_run32_eq)

def box27136_15_gram97 : Tree 12 := .close 49 0x762076a960a9a69790a6a974a074a6b3ba53607270629781534163a0a640762063a960a9a6976497a974a6b354a38173ba537692607254a197819281827121806370714063a9a6976094a974a3749374a1749174a074907497838173807371437043
private theorem box27136_15_gram97_checked : box27136_15_gram97.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram95_right = true :=
  Tree.checkToFrom_close_eq box27136_15_gram97_run (by decide +kernel)

def box27136_15_gram95 : Tree 12 := .split 21 0x60727692927150412180639454a350a39783714064979276a3749374a074807371437043769292717140 3 7 (140970352152349) box27136_15_gram96 box27136_15_gram97
private theorem box27136_15_gram95_checked : box27136_15_gram95.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram94_left = true :=
  Tree.checkToFrom_split_eq box27136_15_gram95_run box27136_15_gram95_left_eq box27136_15_gram95_right_eq box27136_15_gram96_checked box27136_15_gram97_checked

private def box27136_15_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram94_right.bind (run row27136Orientation.signs 32 0xb1a5ba6363a0a64063a9b398b198a6976497a9749374a6b3b9a3ba53814376929781928182715341637063a960a9a6979276a97454a384738143769254a1978192818471827121809276a374a1749174a07490748173807371437043769292717140))).map Grid.toRows)
private def box27136_15_gram98_run0 : Option (Grid 12) := box27136_15_gram98_run0Rows.map Grid.ofRows
private theorem box27136_15_gram98_run0_eq : (box27136_15_gram94_right.bind (run row27136Orientation.signs 32 0xb1a5ba6363a0a64063a9b398b198a6976497a9749374a6b3b9a3ba53814376929781928182715341637063a960a9a6979276a97454a384738143769254a1978192818471827121809276a374a1749174a07490748173807371437043769292717140)) = box27136_15_gram98_run0 := by decide +kernel

private def box27136_15_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram98_run0.bind (run row27136Orientation.signs 17 0xb1a5ba6363a0a64063a9b398b198a6976497a9749374a6b3b9a3ba53814376929781))).map Grid.toRows)
private def box27136_15_gram98_run32 : Option (Grid 12) := box27136_15_gram98_run32Rows.map Grid.ofRows
private theorem box27136_15_gram98_run32_eq : (box27136_15_gram98_run0.bind (run row27136Orientation.signs 17 0xb1a5ba6363a0a64063a9b398b198a6976497a9749374a6b3b9a3ba53814376929781)) = box27136_15_gram98_run32 := by decide +kernel

private theorem box27136_15_gram98_run : box27136_15_gram94_right.bind (run row27136Orientation.signs 49 0xb1a5ba6363a0a64063a9b398b198a6976497a9749374a6b3b9a3ba53814376929781928182715341637063a960a9a6979276a97454a384738143769254a1978192818471827121809276a374a1749174a07490748173807371437043769292717140) = box27136_15_gram98_run32 :=
  run_from_eq row27136Orientation.signs 32 17 0xb1a5ba6363a0a64063a9b398b198a6976497a9749374a6b3b9a3ba53814376929781928182715341637063a960a9a6979276a97454a384738143769254a1978192818471827121809276a374a1749174a07490748173807371437043769292717140 box27136_15_gram98_run0_eq (box27136_15_gram98_run32_eq)

def box27136_15_gram98 : Tree 12 := .close 49 0xb1a5ba6363a0a64063a9b398b198a6976497a9749374a6b3b9a3ba53814376929781928182715341637063a960a9a6979276a97454a384738143769254a1978192818471827121809276a374a1749174a07490748173807371437043769292717140
private theorem box27136_15_gram98_checked : box27136_15_gram98.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram94_right = true :=
  Tree.checkToFrom_close_eq box27136_15_gram98_run (by decide +kernel)

def box27136_15_gram94 : Tree 12 := .split 9 0x60728271a041218084738273807371437043 4 7 (-52835280738779) box27136_15_gram95 box27136_15_gram98
private theorem box27136_15_gram94_checked : box27136_15_gram94.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram92_right = true :=
  Tree.checkToFrom_split_eq box27136_15_gram94_run box27136_15_gram94_left_eq box27136_15_gram94_right_eq box27136_15_gram95_checked box27136_15_gram98_checked

def box27136_15_gram92 : Tree 12 := .split 5 0x6072a1947194a9747043 3 7 (138221211932466) box27136_15_gram93 box27136_15_gram94
private theorem box27136_15_gram92_checked : box27136_15_gram92.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram91_left = true :=
  Tree.checkToFrom_split_eq box27136_15_gram92_run box27136_15_gram92_left_eq box27136_15_gram92_right_eq box27136_15_gram93_checked box27136_15_gram94_checked

private def box27136_15_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram91_right.bind (run row27136Orientation.signs 16 0xa97497818143804382712180847382738471814332708430b083807371437043))).map Grid.toRows)
private def box27136_15_gram99_run0 : Option (Grid 12) := box27136_15_gram99_run0Rows.map Grid.ofRows
private theorem box27136_15_gram99_run0_eq : (box27136_15_gram91_right.bind (run row27136Orientation.signs 16 0xa97497818143804382712180847382738471814332708430b083807371437043)) = box27136_15_gram99_run0 := by decide +kernel

private theorem box27136_15_gram99_run : box27136_15_gram91_right.bind (run row27136Orientation.signs 16 0xa97497818143804382712180847382738471814332708430b083807371437043) = box27136_15_gram99_run0 :=
  box27136_15_gram99_run0_eq

private def box27136_15_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram99_run0 0 0 3 7 (138221211932466) false).map Grid.toRows)
private def box27136_15_gram99_left : Option (Grid 12) := box27136_15_gram99_leftRows.map Grid.ofRows
private theorem box27136_15_gram99_left_eq : splitChild? row27136Orientation.signs box27136_15_gram99_run0 0 0 3 7 (138221211932466) false = box27136_15_gram99_left := by decide +kernel

private def box27136_15_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram99_run0 0 0 3 7 (138221211932466) true).map Grid.toRows)
private def box27136_15_gram99_right : Option (Grid 12) := box27136_15_gram99_rightRows.map Grid.ofRows
private theorem box27136_15_gram99_right_eq : splitChild? row27136Orientation.signs box27136_15_gram99_run0 0 0 3 7 (138221211932466) true = box27136_15_gram99_right := by decide +kernel

private def box27136_15_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram99_left.bind (run row27136Orientation.signs 26 0xb1a5ba40b498b198a174a074b9a3b0a3ba538143b043ba51b498b198b1a5a194a09491749074847371437043b982928182712180))).map Grid.toRows)
private def box27136_15_gram100_run0 : Option (Grid 12) := box27136_15_gram100_run0Rows.map Grid.ofRows
private theorem box27136_15_gram100_run0_eq : (box27136_15_gram99_left.bind (run row27136Orientation.signs 26 0xb1a5ba40b498b198a174a074b9a3b0a3ba538143b043ba51b498b198b1a5a194a09491749074847371437043b982928182712180)) = box27136_15_gram100_run0 := by decide +kernel

private theorem box27136_15_gram100_run : box27136_15_gram99_left.bind (run row27136Orientation.signs 26 0xb1a5ba40b498b198a174a074b9a3b0a3ba538143b043ba51b498b198b1a5a194a09491749074847371437043b982928182712180) = box27136_15_gram100_run0 :=
  box27136_15_gram100_run0_eq

def box27136_15_gram100 : Tree 12 := .close 26 0xb1a5ba40b498b198a174a074b9a3b0a3ba538143b043ba51b498b198b1a5a194a09491749074847371437043b982928182712180
private theorem box27136_15_gram100_checked : box27136_15_gram100.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram99_left = true :=
  Tree.checkToFrom_close_eq box27136_15_gram100_run (by decide +kernel)

private def box27136_15_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram99_right.bind (run row27136Orientation.signs 32 0x7462428182718490649021807140813060a9a697649780947094a9749074a6b3ba53769290628291978192818271ba512180637063a960a9b198a6979276a194a974a6749174a0749074814380437692b982a072607297819281827164979276a274917484737143704376929281827142712180))).map Grid.toRows)
private def box27136_15_gram101_run0 : Option (Grid 12) := box27136_15_gram101_run0Rows.map Grid.ofRows
private theorem box27136_15_gram101_run0_eq : (box27136_15_gram99_right.bind (run row27136Orientation.signs 32 0x7462428182718490649021807140813060a9a697649780947094a9749074a6b3ba53769290628291978192818271ba512180637063a960a9b198a6979276a194a974a6749174a0749074814380437692b982a072607297819281827164979276a274917484737143704376929281827142712180)) = box27136_15_gram101_run0 := by decide +kernel

private def box27136_15_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram101_run0.bind (run row27136Orientation.signs 26 0x7462428182718490649021807140813060a9a697649780947094a9749074a6b3ba53769290628291978192818271ba5121806370))).map Grid.toRows)
private def box27136_15_gram101_run32 : Option (Grid 12) := box27136_15_gram101_run32Rows.map Grid.ofRows
private theorem box27136_15_gram101_run32_eq : (box27136_15_gram101_run0.bind (run row27136Orientation.signs 26 0x7462428182718490649021807140813060a9a697649780947094a9749074a6b3ba53769290628291978192818271ba5121806370)) = box27136_15_gram101_run32 := by decide +kernel

private theorem box27136_15_gram101_run : box27136_15_gram99_right.bind (run row27136Orientation.signs 58 0x7462428182718490649021807140813060a9a697649780947094a9749074a6b3ba53769290628291978192818271ba512180637063a960a9b198a6979276a194a974a6749174a0749074814380437692b982a072607297819281827164979276a274917484737143704376929281827142712180) = box27136_15_gram101_run32 :=
  run_from_eq row27136Orientation.signs 32 26 0x7462428182718490649021807140813060a9a697649780947094a9749074a6b3ba53769290628291978192818271ba512180637063a960a9b198a6979276a194a974a6749174a0749074814380437692b982a072607297819281827164979276a274917484737143704376929281827142712180 box27136_15_gram101_run0_eq (box27136_15_gram101_run32_eq)

def box27136_15_gram101 : Tree 12 := .close 58 0x7462428182718490649021807140813060a9a697649780947094a9749074a6b3ba53769290628291978192818271ba512180637063a960a9b198a6979276a194a974a6749174a0749074814380437692b982a072607297819281827164979276a274917484737143704376929281827142712180
private theorem box27136_15_gram101_checked : box27136_15_gram101.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram99_right = true :=
  Tree.checkToFrom_close_eq box27136_15_gram101_run (by decide +kernel)

def box27136_15_gram99 : Tree 12 := .split 16 0xa97497818143804382712180847382738471814332708430b083807371437043 3 7 (138221211932466) box27136_15_gram100 box27136_15_gram101
private theorem box27136_15_gram99_checked : box27136_15_gram99.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram91_right = true :=
  Tree.checkToFrom_split_eq box27136_15_gram99_run box27136_15_gram99_left_eq box27136_15_gram99_right_eq box27136_15_gram100_checked box27136_15_gram101_checked

def box27136_15_gram91 : Tree 12 := .split 1 0x8473 4 7 (-49555436626611) box27136_15_gram92 box27136_15_gram99
private theorem box27136_15_gram91_checked : box27136_15_gram91.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram87_right = true :=
  Tree.checkToFrom_split_eq box27136_15_gram91_run box27136_15_gram91_left_eq box27136_15_gram91_right_eq box27136_15_gram92_checked box27136_15_gram99_checked

def box27136_15_gram87 : Tree 12 := .split 2 0x42977194 3 7 (132722931492699) box27136_15_gram88 box27136_15_gram91
theorem box27136_15_gram87_checked : box27136_15_gram87.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram86_left = true :=
  Tree.checkToFrom_split_eq box27136_15_gram87_run box27136_15_gram87_left_eq box27136_15_gram87_right_eq box27136_15_gram88_checked box27136_15_gram91_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
