module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part126.Row28022Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part126.Row28022Box15.Bounds

/-! # Gram checks for row 28022 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box28022_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram0_left.bind (run row28022Orientation.signs 1 0xb493))).map Grid.toRows)
private def box28022_15_gram1_run0 : Option (Grid 12) := box28022_15_gram1_run0Rows.map Grid.ofRows
private theorem box28022_15_gram1_run0_eq : (box28022_15_gram0_left.bind (run row28022Orientation.signs 1 0xb493)) = box28022_15_gram1_run0 := by decide +kernel

private theorem box28022_15_gram1_run : box28022_15_gram0_left.bind (run row28022Orientation.signs 1 0xb493) = box28022_15_gram1_run0 :=
  box28022_15_gram1_run0_eq

private def box28022_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram1_run0 0 0 1 11 (78514426156899) false).map Grid.toRows)
private def box28022_15_gram1_left : Option (Grid 12) := box28022_15_gram1_leftRows.map Grid.ofRows
private theorem box28022_15_gram1_left_eq : splitChild? row28022Orientation.signs box28022_15_gram1_run0 0 0 1 11 (78514426156899) false = box28022_15_gram1_left := by decide +kernel

private def box28022_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram1_run0 0 0 1 11 (78514426156899) true).map Grid.toRows)
private def box28022_15_gram1_right : Option (Grid 12) := box28022_15_gram1_rightRows.map Grid.ofRows
private theorem box28022_15_gram1_right_eq : splitChild? row28022Orientation.signs box28022_15_gram1_run0 0 0 1 11 (78514426156899) true = box28022_15_gram1_right := by decide +kernel

private def box28022_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram1_left.bind (run row28022Orientation.signs 32 0xa32121909210321021a9a287a1b5a96482919261a8412190a940a640ba20a287a1926092a0628291b281b26192618261a841b2902190a287a192829192612190a28760b4b1846184a964a893b691869192618261b4902190a64060b4b1846184b084b69186919261b4902190926060b4b1846184b084a96481939143b6918691b0916091b481b490b190a940a6406184b08481938093948391838691b0916091b4818041b49094306184b084849381939183908398b186b1b691b091))).map Grid.toRows)
private def box28022_15_gram2_run0 : Option (Grid 12) := box28022_15_gram2_run0Rows.map Grid.ofRows
private theorem box28022_15_gram2_run0_eq : (box28022_15_gram1_left.bind (run row28022Orientation.signs 32 0xa32121909210321021a9a287a1b5a96482919261a8412190a940a640ba20a287a1926092a0628291b281b26192618261a841b2902190a287a192829192612190a28760b4b1846184a964a893b691869192618261b4902190a64060b4b1846184b084b69186919261b4902190926060b4b1846184b084a96481939143b6918691b0916091b481b490b190a940a6406184b08481938093948391838691b0916091b4818041b49094306184b084849381939183908398b186b1b691b091)) = box28022_15_gram2_run0 := by decide +kernel

private def box28022_15_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram2_run0.bind (run row28022Orientation.signs 32 0xa32121909210321021a9a287a1b5a96482919261a8412190a940a640ba20a287a1926092a0628291b281b26192618261a841b2902190a287a192829192612190a28760b4b1846184a964a893b691869192618261b4902190a64060b4b1846184b084b69186919261b4902190926060b4b1846184b084a96481939143))).map Grid.toRows)
private def box28022_15_gram2_run32 : Option (Grid 12) := box28022_15_gram2_run32Rows.map Grid.ofRows
private theorem box28022_15_gram2_run32_eq : (box28022_15_gram2_run0.bind (run row28022Orientation.signs 32 0xa32121909210321021a9a287a1b5a96482919261a8412190a940a640ba20a287a1926092a0628291b281b26192618261a841b2902190a287a192829192612190a28760b4b1846184a964a893b691869192618261b4902190a64060b4b1846184b084b69186919261b4902190926060b4b1846184b084a96481939143)) = box28022_15_gram2_run32 := by decide +kernel

private def box28022_15_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram2_run32.bind (run row28022Orientation.signs 30 0xa32121909210321021a9a287a1b5a96482919261a8412190a940a640ba20a287a1926092a0628291b281b26192618261a841b2902190a287a1928291))).map Grid.toRows)
private def box28022_15_gram2_run64 : Option (Grid 12) := box28022_15_gram2_run64Rows.map Grid.ofRows
private theorem box28022_15_gram2_run64_eq : (box28022_15_gram2_run32.bind (run row28022Orientation.signs 30 0xa32121909210321021a9a287a1b5a96482919261a8412190a940a640ba20a287a1926092a0628291b281b26192618261a841b2902190a287a1928291)) = box28022_15_gram2_run64 := by decide +kernel

private theorem box28022_15_gram2_run : box28022_15_gram1_left.bind (run row28022Orientation.signs 94 0xa32121909210321021a9a287a1b5a96482919261a8412190a940a640ba20a287a1926092a0628291b281b26192618261a841b2902190a287a192829192612190a28760b4b1846184a964a893b691869192618261b4902190a64060b4b1846184b084b69186919261b4902190926060b4b1846184b084a96481939143b6918691b0916091b481b490b190a940a6406184b08481938093948391838691b0916091b4818041b49094306184b084849381939183908398b186b1b691b091) = box28022_15_gram2_run64 :=
  run_from_eq row28022Orientation.signs 32 62 0xa32121909210321021a9a287a1b5a96482919261a8412190a940a640ba20a287a1926092a0628291b281b26192618261a841b2902190a287a192829192612190a28760b4b1846184a964a893b691869192618261b4902190a64060b4b1846184b084b69186919261b4902190926060b4b1846184b084a96481939143b6918691b0916091b481b490b190a940a6406184b08481938093948391838691b0916091b4818041b49094306184b084849381939183908398b186b1b691b091 box28022_15_gram2_run0_eq (run_from_eq row28022Orientation.signs 32 30 0xa32121909210321021a9a287a1b5a96482919261a8412190a940a640ba20a287a1926092a0628291b281b26192618261a841b2902190a287a192829192612190a28760b4b1846184a964a893b691869192618261b4902190a64060b4b1846184b084b69186919261b4902190926060b4b1846184b084a96481939143 box28022_15_gram2_run32_eq (box28022_15_gram2_run64_eq))

def box28022_15_gram2 : Tree 12 := .close 94 0xa32121909210321021a9a287a1b5a96482919261a8412190a940a640ba20a287a1926092a0628291b281b26192618261a841b2902190a287a192829192612190a28760b4b1846184a964a893b691869192618261b4902190a64060b4b1846184b084b69186919261b4902190926060b4b1846184b084a96481939143b6918691b0916091b481b490b190a940a6406184b08481938093948391838691b0916091b4818041b49094306184b084849381939183908398b186b1b691b091
private theorem box28022_15_gram2_checked : box28022_15_gram2.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram1_left = true :=
  Tree.checkToFrom_close_eq box28022_15_gram2_run (by decide +kernel)

private theorem box28022_15_gram3_run : box28022_15_gram1_right.bind (run row28022Orientation.signs 0 0x0) = box28022_15_gram1_right :=
  run_from_zero row28022Orientation.signs 0 box28022_15_gram1_right

private def box28022_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram1_right 0 0 3 11 (-149519680463385) false).map Grid.toRows)
private def box28022_15_gram3_left : Option (Grid 12) := box28022_15_gram3_leftRows.map Grid.ofRows
private theorem box28022_15_gram3_left_eq : splitChild? row28022Orientation.signs box28022_15_gram1_right 0 0 3 11 (-149519680463385) false = box28022_15_gram3_left := by decide +kernel

private def box28022_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram1_right 0 0 3 11 (-149519680463385) true).map Grid.toRows)
private def box28022_15_gram3_right : Option (Grid 12) := box28022_15_gram3_rightRows.map Grid.ofRows
private theorem box28022_15_gram3_right_eq : splitChild? row28022Orientation.signs box28022_15_gram1_right 0 0 3 11 (-149519680463385) true = box28022_15_gram3_right := by decide +kernel

private def box28022_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram3_left.bind (run row28022Orientation.signs 1 0xb031))).map Grid.toRows)
private def box28022_15_gram4_run0 : Option (Grid 12) := box28022_15_gram4_run0Rows.map Grid.ofRows
private theorem box28022_15_gram4_run0_eq : (box28022_15_gram3_left.bind (run row28022Orientation.signs 1 0xb031)) = box28022_15_gram4_run0 := by decide +kernel

private theorem box28022_15_gram4_run : box28022_15_gram3_left.bind (run row28022Orientation.signs 1 0xb031) = box28022_15_gram4_run0 :=
  box28022_15_gram4_run0_eq

def box28022_15_gram4 : Tree 12 := .close 1 0xb031
private theorem box28022_15_gram4_checked : box28022_15_gram4.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box28022_15_gram4_run (by decide +kernel)

private def box28022_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram3_right.bind (run row28022Orientation.signs 9 0x6394948391438043639194308493908398b3))).map Grid.toRows)
private def box28022_15_gram5_run0 : Option (Grid 12) := box28022_15_gram5_run0Rows.map Grid.ofRows
private theorem box28022_15_gram5_run0_eq : (box28022_15_gram3_right.bind (run row28022Orientation.signs 9 0x6394948391438043639194308493908398b3)) = box28022_15_gram5_run0 := by decide +kernel

private theorem box28022_15_gram5_run : box28022_15_gram3_right.bind (run row28022Orientation.signs 9 0x6394948391438043639194308493908398b3) = box28022_15_gram5_run0 :=
  box28022_15_gram5_run0_eq

private def box28022_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram5_run0 0 0 1 11 (97873035178604) false).map Grid.toRows)
private def box28022_15_gram5_left : Option (Grid 12) := box28022_15_gram5_leftRows.map Grid.ofRows
private theorem box28022_15_gram5_left_eq : splitChild? row28022Orientation.signs box28022_15_gram5_run0 0 0 1 11 (97873035178604) false = box28022_15_gram5_left := by decide +kernel

private def box28022_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram5_run0 0 0 1 11 (97873035178604) true).map Grid.toRows)
private def box28022_15_gram5_right : Option (Grid 12) := box28022_15_gram5_rightRows.map Grid.ofRows
private theorem box28022_15_gram5_right_eq : splitChild? row28022Orientation.signs box28022_15_gram5_run0 0 0 1 11 (97873035178604) true = box28022_15_gram5_right := by decide +kernel

private def box28022_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram5_left.bind (run row28022Orientation.signs 11 0xa65365a4a653541065b16591509195b153b1b691b431))).map Grid.toRows)
private def box28022_15_gram6_run0 : Option (Grid 12) := box28022_15_gram6_run0Rows.map Grid.ofRows
private theorem box28022_15_gram6_run0_eq : (box28022_15_gram5_left.bind (run row28022Orientation.signs 11 0xa65365a4a653541065b16591509195b153b1b691b431)) = box28022_15_gram6_run0 := by decide +kernel

private theorem box28022_15_gram6_run : box28022_15_gram5_left.bind (run row28022Orientation.signs 11 0xa65365a4a653541065b16591509195b153b1b691b431) = box28022_15_gram6_run0 :=
  box28022_15_gram6_run0_eq

private def box28022_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram6_run0 0 0 3 11 (-134653647632453) false).map Grid.toRows)
private def box28022_15_gram6_left : Option (Grid 12) := box28022_15_gram6_leftRows.map Grid.ofRows
private theorem box28022_15_gram6_left_eq : splitChild? row28022Orientation.signs box28022_15_gram6_run0 0 0 3 11 (-134653647632453) false = box28022_15_gram6_left := by decide +kernel

private def box28022_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram6_run0 0 0 3 11 (-134653647632453) true).map Grid.toRows)
private def box28022_15_gram6_right : Option (Grid 12) := box28022_15_gram6_rightRows.map Grid.ofRows
private theorem box28022_15_gram6_right_eq : splitChild? row28022Orientation.signs box28022_15_gram6_run0 0 0 3 11 (-134653647632453) true = box28022_15_gram6_right := by decide +kernel

private def box28022_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram6_left.bind (run row28022Orientation.signs 1 0xb031))).map Grid.toRows)
private def box28022_15_gram7_run0 : Option (Grid 12) := box28022_15_gram7_run0Rows.map Grid.ofRows
private theorem box28022_15_gram7_run0_eq : (box28022_15_gram6_left.bind (run row28022Orientation.signs 1 0xb031)) = box28022_15_gram7_run0 := by decide +kernel

private theorem box28022_15_gram7_run : box28022_15_gram6_left.bind (run row28022Orientation.signs 1 0xb031) = box28022_15_gram7_run0 :=
  box28022_15_gram7_run0_eq

def box28022_15_gram7 : Tree 12 := .close 1 0xb031
private theorem box28022_15_gram7_checked : box28022_15_gram7.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box28022_15_gram7_run (by decide +kernel)

private def box28022_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram6_right.bind (run row28022Orientation.signs 32 0x90629281824082a74296a23192a0a1b5a062a291a091ba90a190a1b5a653a06265b16391a291ba90a190926021603210a1b5a653a062a291a0916091ba90a19092602160a1b56184a06265b1b69186916091ba90a2876184a893a953a653a06265b1b69186916391a091609195b0a287a1b56184ba93a89381939183a953a65395b165b150b1b69186916391823065a463946184a96484938193b0938093948391839083b04354b1869198b3b493b083))).map Grid.toRows)
private def box28022_15_gram8_run0 : Option (Grid 12) := box28022_15_gram8_run0Rows.map Grid.ofRows
private theorem box28022_15_gram8_run0_eq : (box28022_15_gram6_right.bind (run row28022Orientation.signs 32 0x90629281824082a74296a23192a0a1b5a062a291a091ba90a190a1b5a653a06265b16391a291ba90a190926021603210a1b5a653a062a291a0916091ba90a19092602160a1b56184a06265b1b69186916091ba90a2876184a893a953a653a06265b1b69186916391a091609195b0a287a1b56184ba93a89381939183a953a65395b165b150b1b69186916391823065a463946184a96484938193b0938093948391839083b04354b1869198b3b493b083)) = box28022_15_gram8_run0 := by decide +kernel

private def box28022_15_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram8_run0.bind (run row28022Orientation.signs 32 0x90629281824082a74296a23192a0a1b5a062a291a091ba90a190a1b5a653a06265b16391a291ba90a190926021603210a1b5a653a062a291a0916091ba90a19092602160a1b56184a06265b1b69186916091ba90a2876184a893a953a653a06265b1b69186916391a091609195b0a287))).map Grid.toRows)
private def box28022_15_gram8_run32 : Option (Grid 12) := box28022_15_gram8_run32Rows.map Grid.ofRows
private theorem box28022_15_gram8_run32_eq : (box28022_15_gram8_run0.bind (run row28022Orientation.signs 32 0x90629281824082a74296a23192a0a1b5a062a291a091ba90a190a1b5a653a06265b16391a291ba90a190926021603210a1b5a653a062a291a0916091ba90a19092602160a1b56184a06265b1b69186916091ba90a2876184a893a953a653a06265b1b69186916391a091609195b0a287)) = box28022_15_gram8_run32 := by decide +kernel

private def box28022_15_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram8_run32.bind (run row28022Orientation.signs 24 0x90629281824082a74296a23192a0a1b5a062a291a091ba90a190a1b5a653a06265b16391a291ba90a190926021603210))).map Grid.toRows)
private def box28022_15_gram8_run64 : Option (Grid 12) := box28022_15_gram8_run64Rows.map Grid.ofRows
private theorem box28022_15_gram8_run64_eq : (box28022_15_gram8_run32.bind (run row28022Orientation.signs 24 0x90629281824082a74296a23192a0a1b5a062a291a091ba90a190a1b5a653a06265b16391a291ba90a190926021603210)) = box28022_15_gram8_run64 := by decide +kernel

private theorem box28022_15_gram8_run : box28022_15_gram6_right.bind (run row28022Orientation.signs 88 0x90629281824082a74296a23192a0a1b5a062a291a091ba90a190a1b5a653a06265b16391a291ba90a190926021603210a1b5a653a062a291a0916091ba90a19092602160a1b56184a06265b1b69186916091ba90a2876184a893a953a653a06265b1b69186916391a091609195b0a287a1b56184ba93a89381939183a953a65395b165b150b1b69186916391823065a463946184a96484938193b0938093948391839083b04354b1869198b3b493b083) = box28022_15_gram8_run64 :=
  run_from_eq row28022Orientation.signs 32 56 0x90629281824082a74296a23192a0a1b5a062a291a091ba90a190a1b5a653a06265b16391a291ba90a190926021603210a1b5a653a062a291a0916091ba90a19092602160a1b56184a06265b1b69186916091ba90a2876184a893a953a653a06265b1b69186916391a091609195b0a287a1b56184ba93a89381939183a953a65395b165b150b1b69186916391823065a463946184a96484938193b0938093948391839083b04354b1869198b3b493b083 box28022_15_gram8_run0_eq (run_from_eq row28022Orientation.signs 32 24 0x90629281824082a74296a23192a0a1b5a062a291a091ba90a190a1b5a653a06265b16391a291ba90a190926021603210a1b5a653a062a291a0916091ba90a19092602160a1b56184a06265b1b69186916091ba90a2876184a893a953a653a06265b1b69186916391a091609195b0a287 box28022_15_gram8_run32_eq (box28022_15_gram8_run64_eq))

def box28022_15_gram8 : Tree 12 := .close 88 0x90629281824082a74296a23192a0a1b5a062a291a091ba90a190a1b5a653a06265b16391a291ba90a190926021603210a1b5a653a062a291a0916091ba90a19092602160a1b56184a06265b1b69186916091ba90a2876184a893a953a653a06265b1b69186916391a091609195b0a287a1b56184ba93a89381939183a953a65395b165b150b1b69186916391823065a463946184a96484938193b0938093948391839083b04354b1869198b3b493b083
private theorem box28022_15_gram8_checked : box28022_15_gram8.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram6_right = true :=
  Tree.checkToFrom_close_eq box28022_15_gram8_run (by decide +kernel)

def box28022_15_gram6 : Tree 12 := .split 11 0xa65365a4a653541065b16591509195b153b1b691b431 3 11 (-134653647632453) box28022_15_gram7 box28022_15_gram8
private theorem box28022_15_gram6_checked : box28022_15_gram6.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box28022_15_gram6_run box28022_15_gram6_left_eq box28022_15_gram6_right_eq box28022_15_gram7_checked box28022_15_gram8_checked

private def box28022_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram5_right.bind (run row28022Orientation.signs 1 0xb031))).map Grid.toRows)
private def box28022_15_gram9_run0 : Option (Grid 12) := box28022_15_gram9_run0Rows.map Grid.ofRows
private theorem box28022_15_gram9_run0_eq : (box28022_15_gram5_right.bind (run row28022Orientation.signs 1 0xb031)) = box28022_15_gram9_run0 := by decide +kernel

private theorem box28022_15_gram9_run : box28022_15_gram5_right.bind (run row28022Orientation.signs 1 0xb031) = box28022_15_gram9_run0 :=
  box28022_15_gram9_run0_eq

def box28022_15_gram9 : Tree 12 := .close 1 0xb031
private theorem box28022_15_gram9_checked : box28022_15_gram9.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram5_right = true :=
  Tree.checkToFrom_close_eq box28022_15_gram9_run (by decide +kernel)

def box28022_15_gram5 : Tree 12 := .split 9 0x6394948391438043639194308493908398b3 1 11 (97873035178604) box28022_15_gram6 box28022_15_gram9
private theorem box28022_15_gram5_checked : box28022_15_gram5.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box28022_15_gram5_run box28022_15_gram5_left_eq box28022_15_gram5_right_eq box28022_15_gram6_checked box28022_15_gram9_checked

def box28022_15_gram3 : Tree 12 := .split 0 0x0 3 11 (-149519680463385) box28022_15_gram4 box28022_15_gram5
private theorem box28022_15_gram3_checked : box28022_15_gram3.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box28022_15_gram3_run box28022_15_gram3_left_eq box28022_15_gram3_right_eq box28022_15_gram4_checked box28022_15_gram5_checked

def box28022_15_gram1 : Tree 12 := .split 1 0xb493 1 11 (78514426156899) box28022_15_gram2 box28022_15_gram3
theorem box28022_15_gram1_checked : box28022_15_gram1.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box28022_15_gram1_run box28022_15_gram1_left_eq box28022_15_gram1_right_eq box28022_15_gram2_checked box28022_15_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
