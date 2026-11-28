module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

/-! # Gram checks for row 36647 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_12_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram254_right.bind (run row36647Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box36647_12_gram360_run0 : Option (Grid 11) := box36647_12_gram360_run0Rows.map Grid.ofRows
private theorem box36647_12_gram360_run0_eq : (box36647_12_gram254_right.bind (run row36647Orientation.signs 1 0x42a6)) = box36647_12_gram360_run0 := by decide +kernel

private theorem box36647_12_gram360_run : box36647_12_gram254_right.bind (run row36647Orientation.signs 1 0x42a6) = box36647_12_gram360_run0 :=
  box36647_12_gram360_run0_eq

private def box36647_12_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram360_run0 0 0 4 5 (25825980293135) false).map Grid.toRows)
private def box36647_12_gram360_left : Option (Grid 11) := box36647_12_gram360_leftRows.map Grid.ofRows
private theorem box36647_12_gram360_left_eq : splitChild? row36647Orientation.signs box36647_12_gram360_run0 0 0 4 5 (25825980293135) false = box36647_12_gram360_left := by decide +kernel

private def box36647_12_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram360_run0 0 0 4 5 (25825980293135) true).map Grid.toRows)
private def box36647_12_gram360_right : Option (Grid 11) := box36647_12_gram360_rightRows.map Grid.ofRows
private theorem box36647_12_gram360_right_eq : splitChild? row36647Orientation.signs box36647_12_gram360_run0 0 0 4 5 (25825980293135) true = box36647_12_gram360_right := by decide +kernel

private def box36647_12_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram360_left.bind (run row36647Orientation.signs 4 0x6152215442659154))).map Grid.toRows)
private def box36647_12_gram361_run0 : Option (Grid 11) := box36647_12_gram361_run0Rows.map Grid.ofRows
private theorem box36647_12_gram361_run0_eq : (box36647_12_gram360_left.bind (run row36647Orientation.signs 4 0x6152215442659154)) = box36647_12_gram361_run0 := by decide +kernel

private theorem box36647_12_gram361_run : box36647_12_gram360_left.bind (run row36647Orientation.signs 4 0x6152215442659154) = box36647_12_gram361_run0 :=
  box36647_12_gram361_run0_eq

private def box36647_12_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram361_run0 0 0 4 6 (-125243122861796) false).map Grid.toRows)
private def box36647_12_gram361_left : Option (Grid 11) := box36647_12_gram361_leftRows.map Grid.ofRows
private theorem box36647_12_gram361_left_eq : splitChild? row36647Orientation.signs box36647_12_gram361_run0 0 0 4 6 (-125243122861796) false = box36647_12_gram361_left := by decide +kernel

private def box36647_12_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram361_run0 0 0 4 6 (-125243122861796) true).map Grid.toRows)
private def box36647_12_gram361_right : Option (Grid 11) := box36647_12_gram361_rightRows.map Grid.ofRows
private theorem box36647_12_gram361_right_eq : splitChild? row36647Orientation.signs box36647_12_gram361_run0 0 0 4 6 (-125243122861796) true = box36647_12_gram361_right := by decide +kernel

private def box36647_12_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram361_left.bind (run row36647Orientation.signs 5 0x61949164615221a66194))).map Grid.toRows)
private def box36647_12_gram362_run0 : Option (Grid 11) := box36647_12_gram362_run0Rows.map Grid.ofRows
private theorem box36647_12_gram362_run0_eq : (box36647_12_gram361_left.bind (run row36647Orientation.signs 5 0x61949164615221a66194)) = box36647_12_gram362_run0 := by decide +kernel

private theorem box36647_12_gram362_run : box36647_12_gram361_left.bind (run row36647Orientation.signs 5 0x61949164615221a66194) = box36647_12_gram362_run0 :=
  box36647_12_gram362_run0_eq

private def box36647_12_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram362_run0 0 0 5 6 (125243122861795) false).map Grid.toRows)
private def box36647_12_gram362_left : Option (Grid 11) := box36647_12_gram362_leftRows.map Grid.ofRows
private theorem box36647_12_gram362_left_eq : splitChild? row36647Orientation.signs box36647_12_gram362_run0 0 0 5 6 (125243122861795) false = box36647_12_gram362_left := by decide +kernel

private def box36647_12_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram362_run0 0 0 5 6 (125243122861795) true).map Grid.toRows)
private def box36647_12_gram362_right : Option (Grid 11) := box36647_12_gram362_rightRows.map Grid.ofRows
private theorem box36647_12_gram362_right_eq : splitChild? row36647Orientation.signs box36647_12_gram362_run0 0 0 5 6 (125243122861795) true = box36647_12_gram362_right := by decide +kernel

private def box36647_12_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram362_left.bind (run row36647Orientation.signs 4 0x61525021a2652165))).map Grid.toRows)
private def box36647_12_gram363_run0 : Option (Grid 11) := box36647_12_gram363_run0Rows.map Grid.ofRows
private theorem box36647_12_gram363_run0_eq : (box36647_12_gram362_left.bind (run row36647Orientation.signs 4 0x61525021a2652165)) = box36647_12_gram363_run0 := by decide +kernel

private theorem box36647_12_gram363_run : box36647_12_gram362_left.bind (run row36647Orientation.signs 4 0x61525021a2652165) = box36647_12_gram363_run0 :=
  box36647_12_gram363_run0_eq

private def box36647_12_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram363_run0 0 0 4 5 (13398837472052) false).map Grid.toRows)
private def box36647_12_gram363_left : Option (Grid 11) := box36647_12_gram363_leftRows.map Grid.ofRows
private theorem box36647_12_gram363_left_eq : splitChild? row36647Orientation.signs box36647_12_gram363_run0 0 0 4 5 (13398837472052) false = box36647_12_gram363_left := by decide +kernel

private def box36647_12_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram363_run0 0 0 4 5 (13398837472052) true).map Grid.toRows)
private def box36647_12_gram363_right : Option (Grid 11) := box36647_12_gram363_rightRows.map Grid.ofRows
private theorem box36647_12_gram363_right_eq : splitChild? row36647Orientation.signs box36647_12_gram363_run0 0 0 4 5 (13398837472052) true = box36647_12_gram363_right := by decide +kernel

private def box36647_12_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram363_left.bind (run row36647Orientation.signs 5 0x86a4a465605240515041))).map Grid.toRows)
private def box36647_12_gram364_run0 : Option (Grid 11) := box36647_12_gram364_run0Rows.map Grid.ofRows
private theorem box36647_12_gram364_run0_eq : (box36647_12_gram363_left.bind (run row36647Orientation.signs 5 0x86a4a465605240515041)) = box36647_12_gram364_run0 := by decide +kernel

private theorem box36647_12_gram364_run : box36647_12_gram363_left.bind (run row36647Orientation.signs 5 0x86a4a465605240515041) = box36647_12_gram364_run0 :=
  box36647_12_gram364_run0_eq

private def box36647_12_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram364_run0 0 0 4 6 (-137670265682879) false).map Grid.toRows)
private def box36647_12_gram364_left : Option (Grid 11) := box36647_12_gram364_leftRows.map Grid.ofRows
private theorem box36647_12_gram364_left_eq : splitChild? row36647Orientation.signs box36647_12_gram364_run0 0 0 4 6 (-137670265682879) false = box36647_12_gram364_left := by decide +kernel

private def box36647_12_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram364_run0 0 0 4 6 (-137670265682879) true).map Grid.toRows)
private def box36647_12_gram364_right : Option (Grid 11) := box36647_12_gram364_rightRows.map Grid.ofRows
private theorem box36647_12_gram364_right_eq : splitChild? row36647Orientation.signs box36647_12_gram364_run0 0 0 4 6 (-137670265682879) true = box36647_12_gram364_right := by decide +kernel

private def box36647_12_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram364_left.bind (run row36647Orientation.signs 2 0xa0616194))).map Grid.toRows)
private def box36647_12_gram365_run0 : Option (Grid 11) := box36647_12_gram365_run0Rows.map Grid.ofRows
private theorem box36647_12_gram365_run0_eq : (box36647_12_gram364_left.bind (run row36647Orientation.signs 2 0xa0616194)) = box36647_12_gram365_run0 := by decide +kernel

private theorem box36647_12_gram365_run : box36647_12_gram364_left.bind (run row36647Orientation.signs 2 0xa0616194) = box36647_12_gram365_run0 :=
  box36647_12_gram365_run0_eq

private def box36647_12_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram365_run0 0 0 5 6 (112815980040712) false).map Grid.toRows)
private def box36647_12_gram365_left : Option (Grid 11) := box36647_12_gram365_leftRows.map Grid.ofRows
private theorem box36647_12_gram365_left_eq : splitChild? row36647Orientation.signs box36647_12_gram365_run0 0 0 5 6 (112815980040712) false = box36647_12_gram365_left := by decide +kernel

private def box36647_12_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram365_run0 0 0 5 6 (112815980040712) true).map Grid.toRows)
private def box36647_12_gram365_right : Option (Grid 11) := box36647_12_gram365_rightRows.map Grid.ofRows
private theorem box36647_12_gram365_right_eq : splitChild? row36647Orientation.signs box36647_12_gram365_run0 0 0 5 6 (112815980040712) true = box36647_12_gram365_right := by decide +kernel

private def box36647_12_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram365_left.bind (run row36647Orientation.signs 8 0x5097708380735062874260a18290421082a980a9a09892a6a084a96498647254a052504286a180619041402182a57495a465a2654265a16521659564916481646152))).map Grid.toRows)
private def box36647_12_gram366_run0 : Option (Grid 11) := box36647_12_gram366_run0Rows.map Grid.ofRows
private theorem box36647_12_gram366_run0_eq : (box36647_12_gram365_left.bind (run row36647Orientation.signs 8 0x5097708380735062874260a18290421082a980a9a09892a6a084a96498647254a052504286a180619041402182a57495a465a2654265a16521659564916481646152)) = box36647_12_gram366_run0 := by decide +kernel

private def box36647_12_gram366_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram366_run0.bind (run row36647Orientation.signs 8 0x5097708380735062874260a18290421082a980a9a09892a6a084a96498647254a052504286a180619041402182a57495a465))).map Grid.toRows)
private def box36647_12_gram366_run8 : Option (Grid 11) := box36647_12_gram366_run8Rows.map Grid.ofRows
private theorem box36647_12_gram366_run8_eq : (box36647_12_gram366_run0.bind (run row36647Orientation.signs 8 0x5097708380735062874260a18290421082a980a9a09892a6a084a96498647254a052504286a180619041402182a57495a465)) = box36647_12_gram366_run8 := by decide +kernel

private def box36647_12_gram366_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram366_run8.bind (run row36647Orientation.signs 8 0x5097708380735062874260a18290421082a980a9a09892a6a084a96498647254a052))).map Grid.toRows)
private def box36647_12_gram366_run16 : Option (Grid 11) := box36647_12_gram366_run16Rows.map Grid.ofRows
private theorem box36647_12_gram366_run16_eq : (box36647_12_gram366_run8.bind (run row36647Orientation.signs 8 0x5097708380735062874260a18290421082a980a9a09892a6a084a96498647254a052)) = box36647_12_gram366_run16 := by decide +kernel

private def box36647_12_gram366_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram366_run16.bind (run row36647Orientation.signs 8 0x5097708380735062874260a18290421082a9))).map Grid.toRows)
private def box36647_12_gram366_run24 : Option (Grid 11) := box36647_12_gram366_run24Rows.map Grid.ofRows
private theorem box36647_12_gram366_run24_eq : (box36647_12_gram366_run16.bind (run row36647Orientation.signs 8 0x5097708380735062874260a18290421082a9)) = box36647_12_gram366_run24 := by decide +kernel

private def box36647_12_gram366_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram366_run24.bind (run row36647Orientation.signs 1 0x5097))).map Grid.toRows)
private def box36647_12_gram366_run32 : Option (Grid 11) := box36647_12_gram366_run32Rows.map Grid.ofRows
private theorem box36647_12_gram366_run32_eq : (box36647_12_gram366_run24.bind (run row36647Orientation.signs 1 0x5097)) = box36647_12_gram366_run32 := by decide +kernel

private theorem box36647_12_gram366_run : box36647_12_gram365_left.bind (run row36647Orientation.signs 33 0x5097708380735062874260a18290421082a980a9a09892a6a084a96498647254a052504286a180619041402182a57495a465a2654265a16521659564916481646152) = box36647_12_gram366_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x5097708380735062874260a18290421082a980a9a09892a6a084a96498647254a052504286a180619041402182a57495a465a2654265a16521659564916481646152 box36647_12_gram366_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x5097708380735062874260a18290421082a980a9a09892a6a084a96498647254a052504286a180619041402182a57495a465 box36647_12_gram366_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x5097708380735062874260a18290421082a980a9a09892a6a084a96498647254a052 box36647_12_gram366_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x5097708380735062874260a18290421082a9 box36647_12_gram366_run24_eq (box36647_12_gram366_run32_eq))))

def box36647_12_gram366 : Tree 11 := .close 33 0x5097708380735062874260a18290421082a980a9a09892a6a084a96498647254a052504286a180619041402182a57495a465a2654265a16521659564916481646152
private theorem box36647_12_gram366_checked : box36647_12_gram366.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram365_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram366_run (by decide +kernel)

private def box36647_12_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram365_right.bind (run row36647Orientation.signs 8 0xa120a0988096a9649864a0526052504286a15061904160414021a465a2654265a1652165916481646152))).map Grid.toRows)
private def box36647_12_gram367_run0 : Option (Grid 11) := box36647_12_gram367_run0Rows.map Grid.ofRows
private theorem box36647_12_gram367_run0_eq : (box36647_12_gram365_right.bind (run row36647Orientation.signs 8 0xa120a0988096a9649864a0526052504286a15061904160414021a465a2654265a1652165916481646152)) = box36647_12_gram367_run0 := by decide +kernel

private def box36647_12_gram367_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram367_run0.bind (run row36647Orientation.signs 8 0xa120a0988096a9649864a0526052504286a15061904160414021))).map Grid.toRows)
private def box36647_12_gram367_run8 : Option (Grid 11) := box36647_12_gram367_run8Rows.map Grid.ofRows
private theorem box36647_12_gram367_run8_eq : (box36647_12_gram367_run0.bind (run row36647Orientation.signs 8 0xa120a0988096a9649864a0526052504286a15061904160414021)) = box36647_12_gram367_run8 := by decide +kernel

private def box36647_12_gram367_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram367_run8.bind (run row36647Orientation.signs 5 0xa120a0988096a9649864))).map Grid.toRows)
private def box36647_12_gram367_run16 : Option (Grid 11) := box36647_12_gram367_run16Rows.map Grid.ofRows
private theorem box36647_12_gram367_run16_eq : (box36647_12_gram367_run8.bind (run row36647Orientation.signs 5 0xa120a0988096a9649864)) = box36647_12_gram367_run16 := by decide +kernel

private theorem box36647_12_gram367_run : box36647_12_gram365_right.bind (run row36647Orientation.signs 21 0xa120a0988096a9649864a0526052504286a15061904160414021a465a2654265a1652165916481646152) = box36647_12_gram367_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0xa120a0988096a9649864a0526052504286a15061904160414021a465a2654265a1652165916481646152 box36647_12_gram367_run0_eq (run_from_eq row36647Orientation.signs 8 5 0xa120a0988096a9649864a0526052504286a15061904160414021 box36647_12_gram367_run8_eq (box36647_12_gram367_run16_eq))

def box36647_12_gram367 : Tree 11 := .close 21 0xa120a0988096a9649864a0526052504286a15061904160414021a465a2654265a1652165916481646152
private theorem box36647_12_gram367_checked : box36647_12_gram367.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram365_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram367_run (by decide +kernel)

def box36647_12_gram365 : Tree 11 := .split 2 0xa0616194 5 6 (112815980040712) box36647_12_gram366 box36647_12_gram367
private theorem box36647_12_gram365_checked : box36647_12_gram365.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram364_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram365_run box36647_12_gram365_left_eq box36647_12_gram365_right_eq box36647_12_gram366_checked box36647_12_gram367_checked

private def box36647_12_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram364_right.bind (run row36647Orientation.signs 8 0x9075507490547083807387927492809287428290957074509264725470838073874282908210421082a980a9a964986481649254a062506286a1a06140619041604182a574954265a165619495648564916481646052506140616041))).map Grid.toRows)
private def box36647_12_gram368_run0 : Option (Grid 11) := box36647_12_gram368_run0Rows.map Grid.ofRows
private theorem box36647_12_gram368_run0_eq : (box36647_12_gram364_right.bind (run row36647Orientation.signs 8 0x9075507490547083807387927492809287428290957074509264725470838073874282908210421082a980a9a964986481649254a062506286a1a06140619041604182a574954265a165619495648564916481646052506140616041)) = box36647_12_gram368_run0 := by decide +kernel

private def box36647_12_gram368_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram368_run0.bind (run row36647Orientation.signs 8 0x9075507490547083807387927492809287428290957074509264725470838073874282908210421082a980a9a964986481649254a062506286a1a06140619041604182a574954265a1656194))).map Grid.toRows)
private def box36647_12_gram368_run8 : Option (Grid 11) := box36647_12_gram368_run8Rows.map Grid.ofRows
private theorem box36647_12_gram368_run8_eq : (box36647_12_gram368_run0.bind (run row36647Orientation.signs 8 0x9075507490547083807387927492809287428290957074509264725470838073874282908210421082a980a9a964986481649254a062506286a1a06140619041604182a574954265a1656194)) = box36647_12_gram368_run8 := by decide +kernel

private def box36647_12_gram368_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram368_run8.bind (run row36647Orientation.signs 8 0x9075507490547083807387927492809287428290957074509264725470838073874282908210421082a980a9a964986481649254a062506286a1a061))).map Grid.toRows)
private def box36647_12_gram368_run16 : Option (Grid 11) := box36647_12_gram368_run16Rows.map Grid.ofRows
private theorem box36647_12_gram368_run16_eq : (box36647_12_gram368_run8.bind (run row36647Orientation.signs 8 0x9075507490547083807387927492809287428290957074509264725470838073874282908210421082a980a9a964986481649254a062506286a1a061)) = box36647_12_gram368_run16 := by decide +kernel

private def box36647_12_gram368_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram368_run16.bind (run row36647Orientation.signs 8 0x9075507490547083807387927492809287428290957074509264725470838073874282908210421082a980a9))).map Grid.toRows)
private def box36647_12_gram368_run24 : Option (Grid 11) := box36647_12_gram368_run24Rows.map Grid.ofRows
private theorem box36647_12_gram368_run24_eq : (box36647_12_gram368_run16.bind (run row36647Orientation.signs 8 0x9075507490547083807387927492809287428290957074509264725470838073874282908210421082a980a9)) = box36647_12_gram368_run24 := by decide +kernel

private def box36647_12_gram368_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram368_run24.bind (run row36647Orientation.signs 8 0x90755074905470838073879274928092874282909570745092647254))).map Grid.toRows)
private def box36647_12_gram368_run32 : Option (Grid 11) := box36647_12_gram368_run32Rows.map Grid.ofRows
private theorem box36647_12_gram368_run32_eq : (box36647_12_gram368_run24.bind (run row36647Orientation.signs 8 0x90755074905470838073879274928092874282909570745092647254)) = box36647_12_gram368_run32 := by decide +kernel

private def box36647_12_gram368_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram368_run32.bind (run row36647Orientation.signs 6 0x907550749054708380738792))).map Grid.toRows)
private def box36647_12_gram368_run40 : Option (Grid 11) := box36647_12_gram368_run40Rows.map Grid.ofRows
private theorem box36647_12_gram368_run40_eq : (box36647_12_gram368_run32.bind (run row36647Orientation.signs 6 0x907550749054708380738792)) = box36647_12_gram368_run40 := by decide +kernel

private theorem box36647_12_gram368_run : box36647_12_gram364_right.bind (run row36647Orientation.signs 46 0x9075507490547083807387927492809287428290957074509264725470838073874282908210421082a980a9a964986481649254a062506286a1a06140619041604182a574954265a165619495648564916481646052506140616041) = box36647_12_gram368_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x9075507490547083807387927492809287428290957074509264725470838073874282908210421082a980a9a964986481649254a062506286a1a06140619041604182a574954265a165619495648564916481646052506140616041 box36647_12_gram368_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x9075507490547083807387927492809287428290957074509264725470838073874282908210421082a980a9a964986481649254a062506286a1a06140619041604182a574954265a1656194 box36647_12_gram368_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x9075507490547083807387927492809287428290957074509264725470838073874282908210421082a980a9a964986481649254a062506286a1a061 box36647_12_gram368_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x9075507490547083807387927492809287428290957074509264725470838073874282908210421082a980a9 box36647_12_gram368_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x90755074905470838073879274928092874282909570745092647254 box36647_12_gram368_run32_eq (box36647_12_gram368_run40_eq)))))

def box36647_12_gram368 : Tree 11 := .close 46 0x9075507490547083807387927492809287428290957074509264725470838073874282908210421082a980a9a964986481649254a062506286a1a06140619041604182a574954265a165619495648564916481646052506140616041
private theorem box36647_12_gram368_checked : box36647_12_gram368.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram364_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram368_run (by decide +kernel)

def box36647_12_gram364 : Tree 11 := .split 5 0x86a4a465605240515041 4 6 (-137670265682879) box36647_12_gram365 box36647_12_gram368
private theorem box36647_12_gram364_checked : box36647_12_gram364.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram363_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram364_run box36647_12_gram364_left_eq box36647_12_gram364_right_eq box36647_12_gram365_checked box36647_12_gram368_checked

private def box36647_12_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram363_right.bind (run row36647Orientation.signs 8 0x652121a6a265a16561545462615265424251))).map Grid.toRows)
private def box36647_12_gram369_run0 : Option (Grid 11) := box36647_12_gram369_run0Rows.map Grid.ofRows
private theorem box36647_12_gram369_run0_eq : (box36647_12_gram363_right.bind (run row36647Orientation.signs 8 0x652121a6a265a16561545462615265424251)) = box36647_12_gram369_run0 := by decide +kernel

private def box36647_12_gram369_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram369_run0.bind (run row36647Orientation.signs 1 0x6521))).map Grid.toRows)
private def box36647_12_gram369_run8 : Option (Grid 11) := box36647_12_gram369_run8Rows.map Grid.ofRows
private theorem box36647_12_gram369_run8_eq : (box36647_12_gram369_run0.bind (run row36647Orientation.signs 1 0x6521)) = box36647_12_gram369_run8 := by decide +kernel

private theorem box36647_12_gram369_run : box36647_12_gram363_right.bind (run row36647Orientation.signs 9 0x652121a6a265a16561545462615265424251) = box36647_12_gram369_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x652121a6a265a16561545462615265424251 box36647_12_gram369_run0_eq (box36647_12_gram369_run8_eq)

def box36647_12_gram369 : Tree 11 := .close 9 0x652121a6a265a16561545462615265424251
private theorem box36647_12_gram369_checked : box36647_12_gram369.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram363_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram369_run (by decide +kernel)

def box36647_12_gram363 : Tree 11 := .split 4 0x61525021a2652165 4 5 (13398837472052) box36647_12_gram364 box36647_12_gram369
private theorem box36647_12_gram363_checked : box36647_12_gram363.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram362_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram363_run box36647_12_gram363_left_eq box36647_12_gram363_right_eq box36647_12_gram364_checked box36647_12_gram369_checked

private def box36647_12_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram362_right.bind (run row36647Orientation.signs 2 0x42658194))).map Grid.toRows)
private def box36647_12_gram370_run0 : Option (Grid 11) := box36647_12_gram370_run0Rows.map Grid.ofRows
private theorem box36647_12_gram370_run0_eq : (box36647_12_gram362_right.bind (run row36647Orientation.signs 2 0x42658194)) = box36647_12_gram370_run0 := by decide +kernel

private theorem box36647_12_gram370_run : box36647_12_gram362_right.bind (run row36647Orientation.signs 2 0x42658194) = box36647_12_gram370_run0 :=
  box36647_12_gram370_run0_eq

private def box36647_12_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram370_run0 0 0 4 5 (13398837472052) false).map Grid.toRows)
private def box36647_12_gram370_left : Option (Grid 11) := box36647_12_gram370_leftRows.map Grid.ofRows
private theorem box36647_12_gram370_left_eq : splitChild? row36647Orientation.signs box36647_12_gram370_run0 0 0 4 5 (13398837472052) false = box36647_12_gram370_left := by decide +kernel

private def box36647_12_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram370_run0 0 0 4 5 (13398837472052) true).map Grid.toRows)
private def box36647_12_gram370_right : Option (Grid 11) := box36647_12_gram370_rightRows.map Grid.ofRows
private theorem box36647_12_gram370_right_eq : splitChild? row36647Orientation.signs box36647_12_gram370_run0 0 0 4 5 (13398837472052) true = box36647_12_gram370_right := by decide +kernel

private def box36647_12_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram370_left.bind (run row36647Orientation.signs 8 0x86a49164816461524061a465216586a4619464524210a46540616041615260522165a0524052425140515041))).map Grid.toRows)
private def box36647_12_gram371_run0 : Option (Grid 11) := box36647_12_gram371_run0Rows.map Grid.ofRows
private theorem box36647_12_gram371_run0_eq : (box36647_12_gram370_left.bind (run row36647Orientation.signs 8 0x86a49164816461524061a465216586a4619464524210a46540616041615260522165a0524052425140515041)) = box36647_12_gram371_run0 := by decide +kernel

private def box36647_12_gram371_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram371_run0.bind (run row36647Orientation.signs 8 0x86a49164816461524061a465216586a4619464524210a46540616041))).map Grid.toRows)
private def box36647_12_gram371_run8 : Option (Grid 11) := box36647_12_gram371_run8Rows.map Grid.ofRows
private theorem box36647_12_gram371_run8_eq : (box36647_12_gram371_run0.bind (run row36647Orientation.signs 8 0x86a49164816461524061a465216586a4619464524210a46540616041)) = box36647_12_gram371_run8 := by decide +kernel

private def box36647_12_gram371_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram371_run8.bind (run row36647Orientation.signs 6 0x86a49164816461524061a465))).map Grid.toRows)
private def box36647_12_gram371_run16 : Option (Grid 11) := box36647_12_gram371_run16Rows.map Grid.ofRows
private theorem box36647_12_gram371_run16_eq : (box36647_12_gram371_run8.bind (run row36647Orientation.signs 6 0x86a49164816461524061a465)) = box36647_12_gram371_run16 := by decide +kernel

private theorem box36647_12_gram371_run : box36647_12_gram370_left.bind (run row36647Orientation.signs 22 0x86a49164816461524061a465216586a4619464524210a46540616041615260522165a0524052425140515041) = box36647_12_gram371_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x86a49164816461524061a465216586a4619464524210a46540616041615260522165a0524052425140515041 box36647_12_gram371_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x86a49164816461524061a465216586a4619464524210a46540616041 box36647_12_gram371_run8_eq (box36647_12_gram371_run16_eq))

private def box36647_12_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram371_run16 0 0 5 6 (137670265682877) false).map Grid.toRows)
private def box36647_12_gram371_left : Option (Grid 11) := box36647_12_gram371_leftRows.map Grid.ofRows
private theorem box36647_12_gram371_left_eq : splitChild? row36647Orientation.signs box36647_12_gram371_run16 0 0 5 6 (137670265682877) false = box36647_12_gram371_left := by decide +kernel

private def box36647_12_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram371_run16 0 0 5 6 (137670265682877) true).map Grid.toRows)
private def box36647_12_gram371_right : Option (Grid 11) := box36647_12_gram371_rightRows.map Grid.ofRows
private theorem box36647_12_gram371_right_eq : splitChild? row36647Orientation.signs box36647_12_gram371_run16 0 0 5 6 (137670265682877) true = box36647_12_gram371_right := by decide +kernel

private def box36647_12_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram371_left.bind (run row36647Orientation.signs 8 0x402121a0a120a098809690862165a06586a4a084a964986464526052504286a180615061904160414210a465a2654265a1656152))).map Grid.toRows)
private def box36647_12_gram372_run0 : Option (Grid 11) := box36647_12_gram372_run0Rows.map Grid.ofRows
private theorem box36647_12_gram372_run0_eq : (box36647_12_gram371_left.bind (run row36647Orientation.signs 8 0x402121a0a120a098809690862165a06586a4a084a964986464526052504286a180615061904160414210a465a2654265a1656152)) = box36647_12_gram372_run0 := by decide +kernel

private def box36647_12_gram372_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram372_run0.bind (run row36647Orientation.signs 8 0x402121a0a120a098809690862165a06586a4a084a964986464526052504286a180615061))).map Grid.toRows)
private def box36647_12_gram372_run8 : Option (Grid 11) := box36647_12_gram372_run8Rows.map Grid.ofRows
private theorem box36647_12_gram372_run8_eq : (box36647_12_gram372_run0.bind (run row36647Orientation.signs 8 0x402121a0a120a098809690862165a06586a4a084a964986464526052504286a180615061)) = box36647_12_gram372_run8 := by decide +kernel

private def box36647_12_gram372_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram372_run8.bind (run row36647Orientation.signs 8 0x402121a0a120a098809690862165a06586a4a084))).map Grid.toRows)
private def box36647_12_gram372_run16 : Option (Grid 11) := box36647_12_gram372_run16Rows.map Grid.ofRows
private theorem box36647_12_gram372_run16_eq : (box36647_12_gram372_run8.bind (run row36647Orientation.signs 8 0x402121a0a120a098809690862165a06586a4a084)) = box36647_12_gram372_run16 := by decide +kernel

private def box36647_12_gram372_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram372_run16.bind (run row36647Orientation.signs 2 0x402121a0))).map Grid.toRows)
private def box36647_12_gram372_run24 : Option (Grid 11) := box36647_12_gram372_run24Rows.map Grid.ofRows
private theorem box36647_12_gram372_run24_eq : (box36647_12_gram372_run16.bind (run row36647Orientation.signs 2 0x402121a0)) = box36647_12_gram372_run24 := by decide +kernel

private theorem box36647_12_gram372_run : box36647_12_gram371_left.bind (run row36647Orientation.signs 26 0x402121a0a120a098809690862165a06586a4a084a964986464526052504286a180615061904160414210a465a2654265a1656152) = box36647_12_gram372_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x402121a0a120a098809690862165a06586a4a084a964986464526052504286a180615061904160414210a465a2654265a1656152 box36647_12_gram372_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x402121a0a120a098809690862165a06586a4a084a964986464526052504286a180615061 box36647_12_gram372_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x402121a0a120a098809690862165a06586a4a084 box36647_12_gram372_run16_eq (box36647_12_gram372_run24_eq)))

def box36647_12_gram372 : Tree 11 := .close 26 0x402121a0a120a098809690862165a06586a4a084a964986464526052504286a180615061904160414210a465a2654265a1656152
private theorem box36647_12_gram372_checked : box36647_12_gram372.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram371_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram372_run (by decide +kernel)

private def box36647_12_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram371_right.bind (run row36647Orientation.signs 8 0x402121a0a120a0988096a2654265a1652165a06586a4a084a96498646452605280619041604150414210))).map Grid.toRows)
private def box36647_12_gram373_run0 : Option (Grid 11) := box36647_12_gram373_run0Rows.map Grid.ofRows
private theorem box36647_12_gram373_run0_eq : (box36647_12_gram371_right.bind (run row36647Orientation.signs 8 0x402121a0a120a0988096a2654265a1652165a06586a4a084a96498646452605280619041604150414210)) = box36647_12_gram373_run0 := by decide +kernel

private def box36647_12_gram373_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram373_run0.bind (run row36647Orientation.signs 8 0x402121a0a120a0988096a2654265a1652165a06586a4a084a964))).map Grid.toRows)
private def box36647_12_gram373_run8 : Option (Grid 11) := box36647_12_gram373_run8Rows.map Grid.ofRows
private theorem box36647_12_gram373_run8_eq : (box36647_12_gram373_run0.bind (run row36647Orientation.signs 8 0x402121a0a120a0988096a2654265a1652165a06586a4a084a964)) = box36647_12_gram373_run8 := by decide +kernel

private def box36647_12_gram373_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram373_run8.bind (run row36647Orientation.signs 5 0x402121a0a120a0988096))).map Grid.toRows)
private def box36647_12_gram373_run16 : Option (Grid 11) := box36647_12_gram373_run16Rows.map Grid.ofRows
private theorem box36647_12_gram373_run16_eq : (box36647_12_gram373_run8.bind (run row36647Orientation.signs 5 0x402121a0a120a0988096)) = box36647_12_gram373_run16 := by decide +kernel

private theorem box36647_12_gram373_run : box36647_12_gram371_right.bind (run row36647Orientation.signs 21 0x402121a0a120a0988096a2654265a1652165a06586a4a084a96498646452605280619041604150414210) = box36647_12_gram373_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x402121a0a120a0988096a2654265a1652165a06586a4a084a96498646452605280619041604150414210 box36647_12_gram373_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x402121a0a120a0988096a2654265a1652165a06586a4a084a964 box36647_12_gram373_run8_eq (box36647_12_gram373_run16_eq))

def box36647_12_gram373 : Tree 11 := .close 21 0x402121a0a120a0988096a2654265a1652165a06586a4a084a96498646452605280619041604150414210
private theorem box36647_12_gram373_checked : box36647_12_gram373.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram371_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram373_run (by decide +kernel)

def box36647_12_gram371 : Tree 11 := .split 22 0x86a49164816461524061a465216586a4619464524210a46540616041615260522165a0524052425140515041 5 6 (137670265682877) box36647_12_gram372 box36647_12_gram373
private theorem box36647_12_gram371_checked : box36647_12_gram371.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram370_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram371_run box36647_12_gram371_left_eq box36647_12_gram371_right_eq box36647_12_gram372_checked box36647_12_gram373_checked

private def box36647_12_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram370_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_12_gram374_run0 : Option (Grid 11) := box36647_12_gram374_run0Rows.map Grid.ofRows
private theorem box36647_12_gram374_run0_eq : (box36647_12_gram370_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_12_gram374_run0 := by decide +kernel

private theorem box36647_12_gram374_run : box36647_12_gram370_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_12_gram374_run0 :=
  box36647_12_gram374_run0_eq

def box36647_12_gram374 : Tree 11 := .close 2 0x65424251
private theorem box36647_12_gram374_checked : box36647_12_gram374.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram370_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram374_run (by decide +kernel)

def box36647_12_gram370 : Tree 11 := .split 2 0x42658194 4 5 (13398837472052) box36647_12_gram371 box36647_12_gram374
private theorem box36647_12_gram370_checked : box36647_12_gram370.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram362_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram370_run box36647_12_gram370_left_eq box36647_12_gram370_right_eq box36647_12_gram371_checked box36647_12_gram374_checked

def box36647_12_gram362 : Tree 11 := .split 5 0x61949164615221a66194 5 6 (125243122861795) box36647_12_gram363 box36647_12_gram370
private theorem box36647_12_gram362_checked : box36647_12_gram362.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram361_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram362_run box36647_12_gram362_left_eq box36647_12_gram362_right_eq box36647_12_gram363_checked box36647_12_gram370_checked

private def box36647_12_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram361_right.bind (run row36647Orientation.signs 8 0x638486a143a881646152216586a4819461949164615221a6a46561949864))).map Grid.toRows)
private def box36647_12_gram375_run0 : Option (Grid 11) := box36647_12_gram375_run0Rows.map Grid.ofRows
private theorem box36647_12_gram375_run0_eq : (box36647_12_gram361_right.bind (run row36647Orientation.signs 8 0x638486a143a881646152216586a4819461949164615221a6a46561949864)) = box36647_12_gram375_run0 := by decide +kernel

private def box36647_12_gram375_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram375_run0.bind (run row36647Orientation.signs 7 0x638486a143a881646152216586a4))).map Grid.toRows)
private def box36647_12_gram375_run8 : Option (Grid 11) := box36647_12_gram375_run8Rows.map Grid.ofRows
private theorem box36647_12_gram375_run8_eq : (box36647_12_gram375_run0.bind (run row36647Orientation.signs 7 0x638486a143a881646152216586a4)) = box36647_12_gram375_run8 := by decide +kernel

private theorem box36647_12_gram375_run : box36647_12_gram361_right.bind (run row36647Orientation.signs 15 0x638486a143a881646152216586a4819461949164615221a6a46561949864) = box36647_12_gram375_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x638486a143a881646152216586a4819461949164615221a6a46561949864 box36647_12_gram375_run0_eq (box36647_12_gram375_run8_eq)

private def box36647_12_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram375_run8 0 0 5 6 (125243122861795) false).map Grid.toRows)
private def box36647_12_gram375_left : Option (Grid 11) := box36647_12_gram375_leftRows.map Grid.ofRows
private theorem box36647_12_gram375_left_eq : splitChild? row36647Orientation.signs box36647_12_gram375_run8 0 0 5 6 (125243122861795) false = box36647_12_gram375_left := by decide +kernel

private def box36647_12_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram375_run8 0 0 5 6 (125243122861795) true).map Grid.toRows)
private def box36647_12_gram375_right : Option (Grid 11) := box36647_12_gram375_rightRows.map Grid.ofRows
private theorem box36647_12_gram375_right_eq : splitChild? row36647Orientation.signs box36647_12_gram375_run8 0 0 5 6 (125243122861795) true = box36647_12_gram375_right := by decide +kernel

private def box36647_12_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram375_left.bind (run row36647Orientation.signs 8 0x72307095956454626452654232a1a38131606320421040655062605263815061904160414065605286a1506150213120a265a165216581646152))).map Grid.toRows)
private def box36647_12_gram376_run0 : Option (Grid 11) := box36647_12_gram376_run0Rows.map Grid.ofRows
private theorem box36647_12_gram376_run0_eq : (box36647_12_gram375_left.bind (run row36647Orientation.signs 8 0x72307095956454626452654232a1a38131606320421040655062605263815061904160414065605286a1506150213120a265a165216581646152)) = box36647_12_gram376_run0 := by decide +kernel

private def box36647_12_gram376_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram376_run0.bind (run row36647Orientation.signs 8 0x72307095956454626452654232a1a38131606320421040655062605263815061904160414065605286a1))).map Grid.toRows)
private def box36647_12_gram376_run8 : Option (Grid 11) := box36647_12_gram376_run8Rows.map Grid.ofRows
private theorem box36647_12_gram376_run8_eq : (box36647_12_gram376_run0.bind (run row36647Orientation.signs 8 0x72307095956454626452654232a1a38131606320421040655062605263815061904160414065605286a1)) = box36647_12_gram376_run8 := by decide +kernel

private def box36647_12_gram376_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram376_run8.bind (run row36647Orientation.signs 8 0x72307095956454626452654232a1a38131606320421040655062))).map Grid.toRows)
private def box36647_12_gram376_run16 : Option (Grid 11) := box36647_12_gram376_run16Rows.map Grid.ofRows
private theorem box36647_12_gram376_run16_eq : (box36647_12_gram376_run8.bind (run row36647Orientation.signs 8 0x72307095956454626452654232a1a38131606320421040655062)) = box36647_12_gram376_run16 := by decide +kernel

private def box36647_12_gram376_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram376_run16.bind (run row36647Orientation.signs 5 0x72307095956454626452))).map Grid.toRows)
private def box36647_12_gram376_run24 : Option (Grid 11) := box36647_12_gram376_run24Rows.map Grid.ofRows
private theorem box36647_12_gram376_run24_eq : (box36647_12_gram376_run16.bind (run row36647Orientation.signs 5 0x72307095956454626452)) = box36647_12_gram376_run24 := by decide +kernel

private theorem box36647_12_gram376_run : box36647_12_gram375_left.bind (run row36647Orientation.signs 29 0x72307095956454626452654232a1a38131606320421040655062605263815061904160414065605286a1506150213120a265a165216581646152) = box36647_12_gram376_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x72307095956454626452654232a1a38131606320421040655062605263815061904160414065605286a1506150213120a265a165216581646152 box36647_12_gram376_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x72307095956454626452654232a1a38131606320421040655062605263815061904160414065605286a1 box36647_12_gram376_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x72307095956454626452654232a1a38131606320421040655062 box36647_12_gram376_run16_eq (box36647_12_gram376_run24_eq)))

def box36647_12_gram376 : Tree 11 := .close 29 0x72307095956454626452654232a1a38131606320421040655062605263815061904160414065605286a1506150213120a265a165216581646152
private theorem box36647_12_gram376_checked : box36647_12_gram376.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram375_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram376_run (by decide +kernel)

private def box36647_12_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram375_right.bind (run row36647Orientation.signs 8 0x6041614040a88096a065986490546054a06250626052506190416041406595645062615260525061))).map Grid.toRows)
private def box36647_12_gram377_run0 : Option (Grid 11) := box36647_12_gram377_run0Rows.map Grid.ofRows
private theorem box36647_12_gram377_run0_eq : (box36647_12_gram375_right.bind (run row36647Orientation.signs 8 0x6041614040a88096a065986490546054a06250626052506190416041406595645062615260525061)) = box36647_12_gram377_run0 := by decide +kernel

private def box36647_12_gram377_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram377_run0.bind (run row36647Orientation.signs 8 0x6041614040a88096a065986490546054a062506260525061))).map Grid.toRows)
private def box36647_12_gram377_run8 : Option (Grid 11) := box36647_12_gram377_run8Rows.map Grid.ofRows
private theorem box36647_12_gram377_run8_eq : (box36647_12_gram377_run0.bind (run row36647Orientation.signs 8 0x6041614040a88096a065986490546054a062506260525061)) = box36647_12_gram377_run8 := by decide +kernel

private def box36647_12_gram377_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram377_run8.bind (run row36647Orientation.signs 4 0x6041614040a88096))).map Grid.toRows)
private def box36647_12_gram377_run16 : Option (Grid 11) := box36647_12_gram377_run16Rows.map Grid.ofRows
private theorem box36647_12_gram377_run16_eq : (box36647_12_gram377_run8.bind (run row36647Orientation.signs 4 0x6041614040a88096)) = box36647_12_gram377_run16 := by decide +kernel

private theorem box36647_12_gram377_run : box36647_12_gram375_right.bind (run row36647Orientation.signs 20 0x6041614040a88096a065986490546054a06250626052506190416041406595645062615260525061) = box36647_12_gram377_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x6041614040a88096a065986490546054a06250626052506190416041406595645062615260525061 box36647_12_gram377_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x6041614040a88096a065986490546054a062506260525061 box36647_12_gram377_run8_eq (box36647_12_gram377_run16_eq))

def box36647_12_gram377 : Tree 11 := .close 20 0x6041614040a88096a065986490546054a06250626052506190416041406595645062615260525061
private theorem box36647_12_gram377_checked : box36647_12_gram377.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram375_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram377_run (by decide +kernel)

def box36647_12_gram375 : Tree 11 := .split 15 0x638486a143a881646152216586a4819461949164615221a6a46561949864 5 6 (125243122861795) box36647_12_gram376 box36647_12_gram377
private theorem box36647_12_gram375_checked : box36647_12_gram375.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram361_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram375_run box36647_12_gram375_left_eq box36647_12_gram375_right_eq box36647_12_gram376_checked box36647_12_gram377_checked

def box36647_12_gram361 : Tree 11 := .split 4 0x6152215442659154 4 6 (-125243122861796) box36647_12_gram362 box36647_12_gram375
private theorem box36647_12_gram361_checked : box36647_12_gram361.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram360_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram361_run box36647_12_gram361_left_eq box36647_12_gram361_right_eq box36647_12_gram362_checked box36647_12_gram375_checked

private def box36647_12_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram360_right.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
private def box36647_12_gram378_run0 : Option (Grid 11) := box36647_12_gram378_run0Rows.map Grid.ofRows
private theorem box36647_12_gram378_run0_eq : (box36647_12_gram360_right.bind (run row36647Orientation.signs 1 0x9154)) = box36647_12_gram378_run0 := by decide +kernel

private theorem box36647_12_gram378_run : box36647_12_gram360_right.bind (run row36647Orientation.signs 1 0x9154) = box36647_12_gram378_run0 :=
  box36647_12_gram378_run0_eq

private def box36647_12_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram378_run0 0 0 4 6 (-125243122861796) false).map Grid.toRows)
private def box36647_12_gram378_left : Option (Grid 11) := box36647_12_gram378_leftRows.map Grid.ofRows
private theorem box36647_12_gram378_left_eq : splitChild? row36647Orientation.signs box36647_12_gram378_run0 0 0 4 6 (-125243122861796) false = box36647_12_gram378_left := by decide +kernel

private def box36647_12_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram378_run0 0 0 4 6 (-125243122861796) true).map Grid.toRows)
private def box36647_12_gram378_right : Option (Grid 11) := box36647_12_gram378_rightRows.map Grid.ofRows
private theorem box36647_12_gram378_right_eq : splitChild? row36647Orientation.signs box36647_12_gram378_run0 0 0 4 6 (-125243122861796) true = box36647_12_gram378_right := by decide +kernel

private def box36647_12_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram378_left.bind (run row36647Orientation.signs 8 0x64526542425121a6426561949154615242a621a661949564))).map Grid.toRows)
private def box36647_12_gram379_run0 : Option (Grid 11) := box36647_12_gram379_run0Rows.map Grid.ofRows
private theorem box36647_12_gram379_run0_eq : (box36647_12_gram378_left.bind (run row36647Orientation.signs 8 0x64526542425121a6426561949154615242a621a661949564)) = box36647_12_gram379_run0 := by decide +kernel

private def box36647_12_gram379_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram379_run0.bind (run row36647Orientation.signs 4 0x64526542425121a6))).map Grid.toRows)
private def box36647_12_gram379_run8 : Option (Grid 11) := box36647_12_gram379_run8Rows.map Grid.ofRows
private theorem box36647_12_gram379_run8_eq : (box36647_12_gram379_run0.bind (run row36647Orientation.signs 4 0x64526542425121a6)) = box36647_12_gram379_run8 := by decide +kernel

private theorem box36647_12_gram379_run : box36647_12_gram378_left.bind (run row36647Orientation.signs 12 0x64526542425121a6426561949154615242a621a661949564) = box36647_12_gram379_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x64526542425121a6426561949154615242a621a661949564 box36647_12_gram379_run0_eq (box36647_12_gram379_run8_eq)

def box36647_12_gram379 : Tree 11 := .close 12 0x64526542425121a6426561949154615242a621a661949564
private theorem box36647_12_gram379_checked : box36647_12_gram379.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram378_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram379_run (by decide +kernel)

private def box36647_12_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram378_right.bind (run row36647Orientation.signs 5 0x6542425142a621a66194))).map Grid.toRows)
private def box36647_12_gram380_run0 : Option (Grid 11) := box36647_12_gram380_run0Rows.map Grid.ofRows
private theorem box36647_12_gram380_run0_eq : (box36647_12_gram378_right.bind (run row36647Orientation.signs 5 0x6542425142a621a66194)) = box36647_12_gram380_run0 := by decide +kernel

private theorem box36647_12_gram380_run : box36647_12_gram378_right.bind (run row36647Orientation.signs 5 0x6542425142a621a66194) = box36647_12_gram380_run0 :=
  box36647_12_gram380_run0_eq

def box36647_12_gram380 : Tree 11 := .close 5 0x6542425142a621a66194
private theorem box36647_12_gram380_checked : box36647_12_gram380.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram378_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram380_run (by decide +kernel)

def box36647_12_gram378 : Tree 11 := .split 1 0x9154 4 6 (-125243122861796) box36647_12_gram379 box36647_12_gram380
private theorem box36647_12_gram378_checked : box36647_12_gram378.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram360_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram378_run box36647_12_gram378_left_eq box36647_12_gram378_right_eq box36647_12_gram379_checked box36647_12_gram380_checked

def box36647_12_gram360 : Tree 11 := .split 1 0x42a6 4 5 (25825980293135) box36647_12_gram361 box36647_12_gram378
theorem box36647_12_gram360_checked : box36647_12_gram360.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram254_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram360_run box36647_12_gram360_left_eq box36647_12_gram360_right_eq box36647_12_gram361_checked box36647_12_gram378_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
