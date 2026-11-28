module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

/-! # Gram checks for row 36647 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_8_gram266_run : box36647_8_gram206_right.bind (run row36647Orientation.signs 0 0x0) = box36647_8_gram206_right :=
  run_from_zero row36647Orientation.signs 0 box36647_8_gram206_right

private def box36647_8_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram206_right 0 0 4 6 (-172840822932960) false).map Grid.toRows)
private def box36647_8_gram266_left : Option (Grid 11) := box36647_8_gram266_leftRows.map Grid.ofRows
private theorem box36647_8_gram266_left_eq : splitChild? row36647Orientation.signs box36647_8_gram206_right 0 0 4 6 (-172840822932960) false = box36647_8_gram266_left := by decide +kernel

private def box36647_8_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram206_right 0 0 4 6 (-172840822932960) true).map Grid.toRows)
private def box36647_8_gram266_right : Option (Grid 11) := box36647_8_gram266_rightRows.map Grid.ofRows
private theorem box36647_8_gram266_right_eq : splitChild? row36647Orientation.signs box36647_8_gram206_right 0 0 4 6 (-172840822932960) true = box36647_8_gram266_right := by decide +kernel

private def box36647_8_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram266_left.bind (run row36647Orientation.signs 3 0xa964a4968694))).map Grid.toRows)
private def box36647_8_gram267_run0 : Option (Grid 11) := box36647_8_gram267_run0Rows.map Grid.ofRows
private theorem box36647_8_gram267_run0_eq : (box36647_8_gram266_left.bind (run row36647Orientation.signs 3 0xa964a4968694)) = box36647_8_gram267_run0 := by decide +kernel

private theorem box36647_8_gram267_run : box36647_8_gram266_left.bind (run row36647Orientation.signs 3 0xa964a4968694) = box36647_8_gram267_run0 :=
  box36647_8_gram267_run0_eq

private def box36647_8_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram267_run0 0 0 5 6 (172840822932959) false).map Grid.toRows)
private def box36647_8_gram267_left : Option (Grid 11) := box36647_8_gram267_leftRows.map Grid.ofRows
private theorem box36647_8_gram267_left_eq : splitChild? row36647Orientation.signs box36647_8_gram267_run0 0 0 5 6 (172840822932959) false = box36647_8_gram267_left := by decide +kernel

private def box36647_8_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram267_run0 0 0 5 6 (172840822932959) true).map Grid.toRows)
private def box36647_8_gram267_right : Option (Grid 11) := box36647_8_gram267_rightRows.map Grid.ofRows
private theorem box36647_8_gram267_right_eq : splitChild? row36647Orientation.signs box36647_8_gram267_run0 0 0 5 6 (172840822932959) true = box36647_8_gram267_right := by decide +kernel

private def box36647_8_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram267_left.bind (run row36647Orientation.signs 5 0x82a621a5a26550626052))).map Grid.toRows)
private def box36647_8_gram268_run0 : Option (Grid 11) := box36647_8_gram268_run0Rows.map Grid.ofRows
private theorem box36647_8_gram268_run0_eq : (box36647_8_gram267_left.bind (run row36647Orientation.signs 5 0x82a621a5a26550626052)) = box36647_8_gram268_run0 := by decide +kernel

private theorem box36647_8_gram268_run : box36647_8_gram267_left.bind (run row36647Orientation.signs 5 0x82a621a5a26550626052) = box36647_8_gram268_run0 :=
  box36647_8_gram268_run0_eq

private def box36647_8_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram268_run0 0 0 4 5 (33989491680531) false).map Grid.toRows)
private def box36647_8_gram268_left : Option (Grid 11) := box36647_8_gram268_leftRows.map Grid.ofRows
private theorem box36647_8_gram268_left_eq : splitChild? row36647Orientation.signs box36647_8_gram268_run0 0 0 4 5 (33989491680531) false = box36647_8_gram268_left := by decide +kernel

private def box36647_8_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram268_run0 0 0 4 5 (33989491680531) true).map Grid.toRows)
private def box36647_8_gram268_right : Option (Grid 11) := box36647_8_gram268_rightRows.map Grid.ofRows
private theorem box36647_8_gram268_right_eq : splitChild? row36647Orientation.signs box36647_8_gram268_run0 0 0 4 5 (33989491680531) true = box36647_8_gram268_right := by decide +kernel

private def box36647_8_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram268_left.bind (run row36647Orientation.signs 2 0x90414051))).map Grid.toRows)
private def box36647_8_gram269_run0 : Option (Grid 11) := box36647_8_gram269_run0Rows.map Grid.ofRows
private theorem box36647_8_gram269_run0_eq : (box36647_8_gram268_left.bind (run row36647Orientation.signs 2 0x90414051)) = box36647_8_gram269_run0 := by decide +kernel

private theorem box36647_8_gram269_run : box36647_8_gram268_left.bind (run row36647Orientation.signs 2 0x90414051) = box36647_8_gram269_run0 :=
  box36647_8_gram269_run0_eq

private def box36647_8_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram269_run0 0 0 4 6 (-185463671228635) false).map Grid.toRows)
private def box36647_8_gram269_left : Option (Grid 11) := box36647_8_gram269_leftRows.map Grid.ofRows
private theorem box36647_8_gram269_left_eq : splitChild? row36647Orientation.signs box36647_8_gram269_run0 0 0 4 6 (-185463671228635) false = box36647_8_gram269_left := by decide +kernel

private def box36647_8_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram269_run0 0 0 4 6 (-185463671228635) true).map Grid.toRows)
private def box36647_8_gram269_right : Option (Grid 11) := box36647_8_gram269_rightRows.map Grid.ofRows
private theorem box36647_8_gram269_right_eq : splitChild? row36647Orientation.signs box36647_8_gram269_run0 0 0 4 6 (-185463671228635) true = box36647_8_gram269_right := by decide +kernel

private def box36647_8_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram269_left.bind (run row36647Orientation.signs 7 0x429692a1a9616194915486949564))).map Grid.toRows)
private def box36647_8_gram270_run0 : Option (Grid 11) := box36647_8_gram270_run0Rows.map Grid.ofRows
private theorem box36647_8_gram270_run0_eq : (box36647_8_gram269_left.bind (run row36647Orientation.signs 7 0x429692a1a9616194915486949564)) = box36647_8_gram270_run0 := by decide +kernel

private theorem box36647_8_gram270_run : box36647_8_gram269_left.bind (run row36647Orientation.signs 7 0x429692a1a9616194915486949564) = box36647_8_gram270_run0 :=
  box36647_8_gram270_run0_eq

private def box36647_8_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram270_run0 0 0 5 6 (160217974637284) false).map Grid.toRows)
private def box36647_8_gram270_left : Option (Grid 11) := box36647_8_gram270_leftRows.map Grid.ofRows
private theorem box36647_8_gram270_left_eq : splitChild? row36647Orientation.signs box36647_8_gram270_run0 0 0 5 6 (160217974637284) false = box36647_8_gram270_left := by decide +kernel

private def box36647_8_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram270_run0 0 0 5 6 (160217974637284) true).map Grid.toRows)
private def box36647_8_gram270_right : Option (Grid 11) := box36647_8_gram270_rightRows.map Grid.ofRows
private theorem box36647_8_gram270_right_eq : splitChild? row36647Orientation.signs box36647_8_gram270_run0 0 0 5 6 (160217974637284) true = box36647_8_gram270_right := by decide +kernel

private def box36647_8_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram270_left.bind (run row36647Orientation.signs 8 0x2041428082402140421082a940a8a498a065a08498548054a052605250424081854150418120821082a9985440818041812082a985a6985486548041812082a981a985a6985486548054a961506180418230321081a985a6865486726152a9614051804150218230312082a981a985a69854215486726152a961405182a985a6927686a576a5216598545062a75261526052a9615061425185a621a6a465a26542656154))).map Grid.toRows)
private def box36647_8_gram271_run0 : Option (Grid 11) := box36647_8_gram271_run0Rows.map Grid.ofRows
private theorem box36647_8_gram271_run0_eq : (box36647_8_gram270_left.bind (run row36647Orientation.signs 8 0x2041428082402140421082a940a8a498a065a08498548054a052605250424081854150418120821082a9985440818041812082a985a6985486548041812082a981a985a6985486548054a961506180418230321081a985a6865486726152a9614051804150218230312082a981a985a69854215486726152a961405182a985a6927686a576a5216598545062a75261526052a9615061425185a621a6a465a26542656154)) = box36647_8_gram271_run0 := by decide +kernel

private def box36647_8_gram271_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram271_run0.bind (run row36647Orientation.signs 8 0x2041428082402140421082a940a8a498a065a08498548054a052605250424081854150418120821082a9985440818041812082a985a6985486548041812082a981a985a6985486548054a961506180418230321081a985a6865486726152a9614051804150218230312082a981a985a69854215486726152a961405182a985a6927686a576a5216598545062a75261526052a961))).map Grid.toRows)
private def box36647_8_gram271_run8 : Option (Grid 11) := box36647_8_gram271_run8Rows.map Grid.ofRows
private theorem box36647_8_gram271_run8_eq : (box36647_8_gram271_run0.bind (run row36647Orientation.signs 8 0x2041428082402140421082a940a8a498a065a08498548054a052605250424081854150418120821082a9985440818041812082a985a6985486548041812082a981a985a6985486548054a961506180418230321081a985a6865486726152a9614051804150218230312082a981a985a69854215486726152a961405182a985a6927686a576a5216598545062a75261526052a961)) = box36647_8_gram271_run8 := by decide +kernel

private def box36647_8_gram271_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram271_run8.bind (run row36647Orientation.signs 8 0x2041428082402140421082a940a8a498a065a08498548054a052605250424081854150418120821082a9985440818041812082a985a6985486548041812082a981a985a6985486548054a961506180418230321081a985a6865486726152a9614051804150218230312082a981a985a69854215486726152a961405182a985a6927686a5))).map Grid.toRows)
private def box36647_8_gram271_run16 : Option (Grid 11) := box36647_8_gram271_run16Rows.map Grid.ofRows
private theorem box36647_8_gram271_run16_eq : (box36647_8_gram271_run8.bind (run row36647Orientation.signs 8 0x2041428082402140421082a940a8a498a065a08498548054a052605250424081854150418120821082a9985440818041812082a985a6985486548041812082a981a985a6985486548054a961506180418230321081a985a6865486726152a9614051804150218230312082a981a985a69854215486726152a961405182a985a6927686a5)) = box36647_8_gram271_run16 := by decide +kernel

private def box36647_8_gram271_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram271_run16.bind (run row36647Orientation.signs 8 0x2041428082402140421082a940a8a498a065a08498548054a052605250424081854150418120821082a9985440818041812082a985a6985486548041812082a981a985a6985486548054a961506180418230321081a985a6865486726152a9614051804150218230312082a981a985a698542154))).map Grid.toRows)
private def box36647_8_gram271_run24 : Option (Grid 11) := box36647_8_gram271_run24Rows.map Grid.ofRows
private theorem box36647_8_gram271_run24_eq : (box36647_8_gram271_run16.bind (run row36647Orientation.signs 8 0x2041428082402140421082a940a8a498a065a08498548054a052605250424081854150418120821082a9985440818041812082a985a6985486548041812082a981a985a6985486548054a961506180418230321081a985a6865486726152a9614051804150218230312082a981a985a698542154)) = box36647_8_gram271_run24 := by decide +kernel

private def box36647_8_gram271_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram271_run24.bind (run row36647Orientation.signs 8 0x2041428082402140421082a940a8a498a065a08498548054a052605250424081854150418120821082a9985440818041812082a985a6985486548041812082a981a985a6985486548054a961506180418230321081a985a6865486726152a96140518041))).map Grid.toRows)
private def box36647_8_gram271_run32 : Option (Grid 11) := box36647_8_gram271_run32Rows.map Grid.ofRows
private theorem box36647_8_gram271_run32_eq : (box36647_8_gram271_run24.bind (run row36647Orientation.signs 8 0x2041428082402140421082a940a8a498a065a08498548054a052605250424081854150418120821082a9985440818041812082a985a6985486548041812082a981a985a6985486548054a961506180418230321081a985a6865486726152a96140518041)) = box36647_8_gram271_run32 := by decide +kernel

private def box36647_8_gram271_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram271_run32.bind (run row36647Orientation.signs 8 0x2041428082402140421082a940a8a498a065a08498548054a052605250424081854150418120821082a9985440818041812082a985a6985486548041812082a981a985a6985486548054a9615061804182303210))).map Grid.toRows)
private def box36647_8_gram271_run40 : Option (Grid 11) := box36647_8_gram271_run40Rows.map Grid.ofRows
private theorem box36647_8_gram271_run40_eq : (box36647_8_gram271_run32.bind (run row36647Orientation.signs 8 0x2041428082402140421082a940a8a498a065a08498548054a052605250424081854150418120821082a9985440818041812082a985a6985486548041812082a981a985a6985486548054a9615061804182303210)) = box36647_8_gram271_run40 := by decide +kernel

private def box36647_8_gram271_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram271_run40.bind (run row36647Orientation.signs 8 0x2041428082402140421082a940a8a498a065a08498548054a052605250424081854150418120821082a9985440818041812082a985a6985486548041812082a981a985a6))).map Grid.toRows)
private def box36647_8_gram271_run48 : Option (Grid 11) := box36647_8_gram271_run48Rows.map Grid.ofRows
private theorem box36647_8_gram271_run48_eq : (box36647_8_gram271_run40.bind (run row36647Orientation.signs 8 0x2041428082402140421082a940a8a498a065a08498548054a052605250424081854150418120821082a9985440818041812082a985a6985486548041812082a981a985a6)) = box36647_8_gram271_run48 := by decide +kernel

private def box36647_8_gram271_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram271_run48.bind (run row36647Orientation.signs 8 0x2041428082402140421082a940a8a498a065a08498548054a052605250424081854150418120821082a9985440818041812082a9))).map Grid.toRows)
private def box36647_8_gram271_run56 : Option (Grid 11) := box36647_8_gram271_run56Rows.map Grid.ofRows
private theorem box36647_8_gram271_run56_eq : (box36647_8_gram271_run48.bind (run row36647Orientation.signs 8 0x2041428082402140421082a940a8a498a065a08498548054a052605250424081854150418120821082a9985440818041812082a9)) = box36647_8_gram271_run56 := by decide +kernel

private def box36647_8_gram271_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram271_run56.bind (run row36647Orientation.signs 8 0x2041428082402140421082a940a8a498a065a08498548054a05260525042408185415041))).map Grid.toRows)
private def box36647_8_gram271_run64 : Option (Grid 11) := box36647_8_gram271_run64Rows.map Grid.ofRows
private theorem box36647_8_gram271_run64_eq : (box36647_8_gram271_run56.bind (run row36647Orientation.signs 8 0x2041428082402140421082a940a8a498a065a08498548054a05260525042408185415041)) = box36647_8_gram271_run64 := by decide +kernel

private def box36647_8_gram271_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram271_run64.bind (run row36647Orientation.signs 8 0x2041428082402140421082a940a8a498a065a084))).map Grid.toRows)
private def box36647_8_gram271_run72 : Option (Grid 11) := box36647_8_gram271_run72Rows.map Grid.ofRows
private theorem box36647_8_gram271_run72_eq : (box36647_8_gram271_run64.bind (run row36647Orientation.signs 8 0x2041428082402140421082a940a8a498a065a084)) = box36647_8_gram271_run72 := by decide +kernel

private def box36647_8_gram271_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram271_run72.bind (run row36647Orientation.signs 2 0x20414280))).map Grid.toRows)
private def box36647_8_gram271_run80 : Option (Grid 11) := box36647_8_gram271_run80Rows.map Grid.ofRows
private theorem box36647_8_gram271_run80_eq : (box36647_8_gram271_run72.bind (run row36647Orientation.signs 2 0x20414280)) = box36647_8_gram271_run80 := by decide +kernel

private theorem box36647_8_gram271_run : box36647_8_gram270_left.bind (run row36647Orientation.signs 82 0x2041428082402140421082a940a8a498a065a08498548054a052605250424081854150418120821082a9985440818041812082a985a6985486548041812082a981a985a6985486548054a961506180418230321081a985a6865486726152a9614051804150218230312082a981a985a69854215486726152a961405182a985a6927686a576a5216598545062a75261526052a9615061425185a621a6a465a26542656154) = box36647_8_gram271_run80 :=
  run_from_eq row36647Orientation.signs 8 74 0x2041428082402140421082a940a8a498a065a08498548054a052605250424081854150418120821082a9985440818041812082a985a6985486548041812082a981a985a6985486548054a961506180418230321081a985a6865486726152a9614051804150218230312082a981a985a69854215486726152a961405182a985a6927686a576a5216598545062a75261526052a9615061425185a621a6a465a26542656154 box36647_8_gram271_run0_eq (run_from_eq row36647Orientation.signs 8 66 0x2041428082402140421082a940a8a498a065a08498548054a052605250424081854150418120821082a9985440818041812082a985a6985486548041812082a981a985a6985486548054a961506180418230321081a985a6865486726152a9614051804150218230312082a981a985a69854215486726152a961405182a985a6927686a576a5216598545062a75261526052a961 box36647_8_gram271_run8_eq (run_from_eq row36647Orientation.signs 8 58 0x2041428082402140421082a940a8a498a065a08498548054a052605250424081854150418120821082a9985440818041812082a985a6985486548041812082a981a985a6985486548054a961506180418230321081a985a6865486726152a9614051804150218230312082a981a985a69854215486726152a961405182a985a6927686a5 box36647_8_gram271_run16_eq (run_from_eq row36647Orientation.signs 8 50 0x2041428082402140421082a940a8a498a065a08498548054a052605250424081854150418120821082a9985440818041812082a985a6985486548041812082a981a985a6985486548054a961506180418230321081a985a6865486726152a9614051804150218230312082a981a985a698542154 box36647_8_gram271_run24_eq (run_from_eq row36647Orientation.signs 8 42 0x2041428082402140421082a940a8a498a065a08498548054a052605250424081854150418120821082a9985440818041812082a985a6985486548041812082a981a985a6985486548054a961506180418230321081a985a6865486726152a96140518041 box36647_8_gram271_run32_eq (run_from_eq row36647Orientation.signs 8 34 0x2041428082402140421082a940a8a498a065a08498548054a052605250424081854150418120821082a9985440818041812082a985a6985486548041812082a981a985a6985486548054a9615061804182303210 box36647_8_gram271_run40_eq (run_from_eq row36647Orientation.signs 8 26 0x2041428082402140421082a940a8a498a065a08498548054a052605250424081854150418120821082a9985440818041812082a985a6985486548041812082a981a985a6 box36647_8_gram271_run48_eq (run_from_eq row36647Orientation.signs 8 18 0x2041428082402140421082a940a8a498a065a08498548054a052605250424081854150418120821082a9985440818041812082a9 box36647_8_gram271_run56_eq (run_from_eq row36647Orientation.signs 8 10 0x2041428082402140421082a940a8a498a065a08498548054a05260525042408185415041 box36647_8_gram271_run64_eq (run_from_eq row36647Orientation.signs 8 2 0x2041428082402140421082a940a8a498a065a084 box36647_8_gram271_run72_eq (box36647_8_gram271_run80_eq))))))))))

def box36647_8_gram271 : Tree 11 := .close 82 0x2041428082402140421082a940a8a498a065a08498548054a052605250424081854150418120821082a9985440818041812082a985a6985486548041812082a981a985a6985486548054a961506180418230321081a985a6865486726152a9614051804150218230312082a981a985a69854215486726152a961405182a985a6927686a576a5216598545062a75261526052a9615061425185a621a6a465a26542656154
private theorem box36647_8_gram271_checked : box36647_8_gram271.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram270_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram271_run (by decide +kernel)

private def box36647_8_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram270_right.bind (run row36647Orientation.signs 8 0x40a8a495a065a08450848054a9826052504240815061405150218120821082a9429698549254815421548054a452615240518041502185a981a94296985492542154a96121a985a64296927692549154a961425121a9a265956461547652))).map Grid.toRows)
private def box36647_8_gram272_run0 : Option (Grid 11) := box36647_8_gram272_run0Rows.map Grid.ofRows
private theorem box36647_8_gram272_run0_eq : (box36647_8_gram270_right.bind (run row36647Orientation.signs 8 0x40a8a495a065a08450848054a9826052504240815061405150218120821082a9429698549254815421548054a452615240518041502185a981a94296985492542154a96121a985a64296927692549154a961425121a9a265956461547652)) = box36647_8_gram272_run0 := by decide +kernel

private def box36647_8_gram272_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram272_run0.bind (run row36647Orientation.signs 8 0x40a8a495a065a08450848054a9826052504240815061405150218120821082a9429698549254815421548054a452615240518041502185a981a94296985492542154a96121a985a6429692769254))).map Grid.toRows)
private def box36647_8_gram272_run8 : Option (Grid 11) := box36647_8_gram272_run8Rows.map Grid.ofRows
private theorem box36647_8_gram272_run8_eq : (box36647_8_gram272_run0.bind (run row36647Orientation.signs 8 0x40a8a495a065a08450848054a9826052504240815061405150218120821082a9429698549254815421548054a452615240518041502185a981a94296985492542154a96121a985a6429692769254)) = box36647_8_gram272_run8 := by decide +kernel

private def box36647_8_gram272_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram272_run8.bind (run row36647Orientation.signs 8 0x40a8a495a065a08450848054a9826052504240815061405150218120821082a9429698549254815421548054a452615240518041502185a981a942969854))).map Grid.toRows)
private def box36647_8_gram272_run16 : Option (Grid 11) := box36647_8_gram272_run16Rows.map Grid.ofRows
private theorem box36647_8_gram272_run16_eq : (box36647_8_gram272_run8.bind (run row36647Orientation.signs 8 0x40a8a495a065a08450848054a9826052504240815061405150218120821082a9429698549254815421548054a452615240518041502185a981a942969854)) = box36647_8_gram272_run16 := by decide +kernel

private def box36647_8_gram272_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram272_run16.bind (run row36647Orientation.signs 8 0x40a8a495a065a08450848054a9826052504240815061405150218120821082a9429698549254815421548054a452))).map Grid.toRows)
private def box36647_8_gram272_run24 : Option (Grid 11) := box36647_8_gram272_run24Rows.map Grid.ofRows
private theorem box36647_8_gram272_run24_eq : (box36647_8_gram272_run16.bind (run row36647Orientation.signs 8 0x40a8a495a065a08450848054a9826052504240815061405150218120821082a9429698549254815421548054a452)) = box36647_8_gram272_run24 := by decide +kernel

private def box36647_8_gram272_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram272_run24.bind (run row36647Orientation.signs 8 0x40a8a495a065a08450848054a98260525042408150614051502181208210))).map Grid.toRows)
private def box36647_8_gram272_run32 : Option (Grid 11) := box36647_8_gram272_run32Rows.map Grid.ofRows
private theorem box36647_8_gram272_run32_eq : (box36647_8_gram272_run24.bind (run row36647Orientation.signs 8 0x40a8a495a065a08450848054a98260525042408150614051502181208210)) = box36647_8_gram272_run32 := by decide +kernel

private def box36647_8_gram272_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram272_run32.bind (run row36647Orientation.signs 7 0x40a8a495a065a08450848054a982))).map Grid.toRows)
private def box36647_8_gram272_run40 : Option (Grid 11) := box36647_8_gram272_run40Rows.map Grid.ofRows
private theorem box36647_8_gram272_run40_eq : (box36647_8_gram272_run32.bind (run row36647Orientation.signs 7 0x40a8a495a065a08450848054a982)) = box36647_8_gram272_run40 := by decide +kernel

private theorem box36647_8_gram272_run : box36647_8_gram270_right.bind (run row36647Orientation.signs 47 0x40a8a495a065a08450848054a9826052504240815061405150218120821082a9429698549254815421548054a452615240518041502185a981a94296985492542154a96121a985a64296927692549154a961425121a9a265956461547652) = box36647_8_gram272_run40 :=
  run_from_eq row36647Orientation.signs 8 39 0x40a8a495a065a08450848054a9826052504240815061405150218120821082a9429698549254815421548054a452615240518041502185a981a94296985492542154a96121a985a64296927692549154a961425121a9a265956461547652 box36647_8_gram272_run0_eq (run_from_eq row36647Orientation.signs 8 31 0x40a8a495a065a08450848054a9826052504240815061405150218120821082a9429698549254815421548054a452615240518041502185a981a94296985492542154a96121a985a6429692769254 box36647_8_gram272_run8_eq (run_from_eq row36647Orientation.signs 8 23 0x40a8a495a065a08450848054a9826052504240815061405150218120821082a9429698549254815421548054a452615240518041502185a981a942969854 box36647_8_gram272_run16_eq (run_from_eq row36647Orientation.signs 8 15 0x40a8a495a065a08450848054a9826052504240815061405150218120821082a9429698549254815421548054a452 box36647_8_gram272_run24_eq (run_from_eq row36647Orientation.signs 8 7 0x40a8a495a065a08450848054a98260525042408150614051502181208210 box36647_8_gram272_run32_eq (box36647_8_gram272_run40_eq)))))

def box36647_8_gram272 : Tree 11 := .close 47 0x40a8a495a065a08450848054a9826052504240815061405150218120821082a9429698549254815421548054a452615240518041502185a981a94296985492542154a96121a985a64296927692549154a961425121a9a265956461547652
private theorem box36647_8_gram272_checked : box36647_8_gram272.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram270_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram272_run (by decide +kernel)

def box36647_8_gram270 : Tree 11 := .split 7 0x429692a1a9616194915486949564 5 6 (160217974637284) box36647_8_gram271 box36647_8_gram272
private theorem box36647_8_gram270_checked : box36647_8_gram270.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram269_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram270_run box36647_8_gram270_left_eq box36647_8_gram270_right_eq box36647_8_gram271_checked box36647_8_gram272_checked

private def box36647_8_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram269_right.bind (run row36647Orientation.signs 6 0x42966194915492a6a9649564))).map Grid.toRows)
private def box36647_8_gram273_run0 : Option (Grid 11) := box36647_8_gram273_run0Rows.map Grid.ofRows
private theorem box36647_8_gram273_run0_eq : (box36647_8_gram269_right.bind (run row36647Orientation.signs 6 0x42966194915492a6a9649564)) = box36647_8_gram273_run0 := by decide +kernel

private theorem box36647_8_gram273_run : box36647_8_gram269_right.bind (run row36647Orientation.signs 6 0x42966194915492a6a9649564) = box36647_8_gram273_run0 :=
  box36647_8_gram273_run0_eq

private def box36647_8_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram273_run0 0 0 5 6 (160217974637284) false).map Grid.toRows)
private def box36647_8_gram273_left : Option (Grid 11) := box36647_8_gram273_leftRows.map Grid.ofRows
private theorem box36647_8_gram273_left_eq : splitChild? row36647Orientation.signs box36647_8_gram273_run0 0 0 5 6 (160217974637284) false = box36647_8_gram273_left := by decide +kernel

private def box36647_8_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram273_run0 0 0 5 6 (160217974637284) true).map Grid.toRows)
private def box36647_8_gram273_right : Option (Grid 11) := box36647_8_gram273_rightRows.map Grid.ofRows
private theorem box36647_8_gram273_right_eq : splitChild? row36647Orientation.signs box36647_8_gram273_run0 0 0 5 6 (160217974637284) true = box36647_8_gram273_right := by decide +kernel

private def box36647_8_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram273_left.bind (run row36647Orientation.signs 8 0x914090a840a898549054a961a06140518041a021502185a681a6a16586a42154a4526152425140515021a465a2654265216595646154a062))).map Grid.toRows)
private def box36647_8_gram274_run0 : Option (Grid 11) := box36647_8_gram274_run0Rows.map Grid.ofRows
private theorem box36647_8_gram274_run0_eq : (box36647_8_gram273_left.bind (run row36647Orientation.signs 8 0x914090a840a898549054a961a06140518041a021502185a681a6a16586a42154a4526152425140515021a465a2654265216595646154a062)) = box36647_8_gram274_run0 := by decide +kernel

private def box36647_8_gram274_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram274_run0.bind (run row36647Orientation.signs 8 0x914090a840a898549054a961a06140518041a021502185a681a6a16586a42154a452615242514051))).map Grid.toRows)
private def box36647_8_gram274_run8 : Option (Grid 11) := box36647_8_gram274_run8Rows.map Grid.ofRows
private theorem box36647_8_gram274_run8_eq : (box36647_8_gram274_run0.bind (run row36647Orientation.signs 8 0x914090a840a898549054a961a06140518041a021502185a681a6a16586a42154a452615242514051)) = box36647_8_gram274_run8 := by decide +kernel

private def box36647_8_gram274_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram274_run8.bind (run row36647Orientation.signs 8 0x914090a840a898549054a961a06140518041a021502185a6))).map Grid.toRows)
private def box36647_8_gram274_run16 : Option (Grid 11) := box36647_8_gram274_run16Rows.map Grid.ofRows
private theorem box36647_8_gram274_run16_eq : (box36647_8_gram274_run8.bind (run row36647Orientation.signs 8 0x914090a840a898549054a961a06140518041a021502185a6)) = box36647_8_gram274_run16 := by decide +kernel

private def box36647_8_gram274_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram274_run16.bind (run row36647Orientation.signs 4 0x914090a840a89854))).map Grid.toRows)
private def box36647_8_gram274_run24 : Option (Grid 11) := box36647_8_gram274_run24Rows.map Grid.ofRows
private theorem box36647_8_gram274_run24_eq : (box36647_8_gram274_run16.bind (run row36647Orientation.signs 4 0x914090a840a89854)) = box36647_8_gram274_run24 := by decide +kernel

private theorem box36647_8_gram274_run : box36647_8_gram273_left.bind (run row36647Orientation.signs 28 0x914090a840a898549054a961a06140518041a021502185a681a6a16586a42154a4526152425140515021a465a2654265216595646154a062) = box36647_8_gram274_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x914090a840a898549054a961a06140518041a021502185a681a6a16586a42154a4526152425140515021a465a2654265216595646154a062 box36647_8_gram274_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x914090a840a898549054a961a06140518041a021502185a681a6a16586a42154a452615242514051 box36647_8_gram274_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x914090a840a898549054a961a06140518041a021502185a6 box36647_8_gram274_run16_eq (box36647_8_gram274_run24_eq)))

def box36647_8_gram274 : Tree 11 := .close 28 0x914090a840a898549054a961a06140518041a021502185a681a6a16586a42154a4526152425140515021a465a2654265216595646154a062
private theorem box36647_8_gram274_checked : box36647_8_gram274.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram273_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram274_run (by decide +kernel)

private def box36647_8_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram273_right.bind (run row36647Orientation.signs 8 0x50845042408185418120821082a998548054a96140518041502185a981a921546152a9614296216561949854925491546152425185a621a6a26542659564))).map Grid.toRows)
private def box36647_8_gram275_run0 : Option (Grid 11) := box36647_8_gram275_run0Rows.map Grid.ofRows
private theorem box36647_8_gram275_run0_eq : (box36647_8_gram273_right.bind (run row36647Orientation.signs 8 0x50845042408185418120821082a998548054a96140518041502185a981a921546152a9614296216561949854925491546152425185a621a6a26542659564)) = box36647_8_gram275_run0 := by decide +kernel

private def box36647_8_gram275_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram275_run0.bind (run row36647Orientation.signs 8 0x50845042408185418120821082a998548054a96140518041502185a981a921546152a96142962165619498549254))).map Grid.toRows)
private def box36647_8_gram275_run8 : Option (Grid 11) := box36647_8_gram275_run8Rows.map Grid.ofRows
private theorem box36647_8_gram275_run8_eq : (box36647_8_gram275_run0.bind (run row36647Orientation.signs 8 0x50845042408185418120821082a998548054a96140518041502185a981a921546152a96142962165619498549254)) = box36647_8_gram275_run8 := by decide +kernel

private def box36647_8_gram275_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram275_run8.bind (run row36647Orientation.signs 8 0x50845042408185418120821082a998548054a96140518041502185a981a9))).map Grid.toRows)
private def box36647_8_gram275_run16 : Option (Grid 11) := box36647_8_gram275_run16Rows.map Grid.ofRows
private theorem box36647_8_gram275_run16_eq : (box36647_8_gram275_run8.bind (run row36647Orientation.signs 8 0x50845042408185418120821082a998548054a96140518041502185a981a9)) = box36647_8_gram275_run16 := by decide +kernel

private def box36647_8_gram275_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram275_run16.bind (run row36647Orientation.signs 7 0x50845042408185418120821082a9))).map Grid.toRows)
private def box36647_8_gram275_run24 : Option (Grid 11) := box36647_8_gram275_run24Rows.map Grid.ofRows
private theorem box36647_8_gram275_run24_eq : (box36647_8_gram275_run16.bind (run row36647Orientation.signs 7 0x50845042408185418120821082a9)) = box36647_8_gram275_run24 := by decide +kernel

private theorem box36647_8_gram275_run : box36647_8_gram273_right.bind (run row36647Orientation.signs 31 0x50845042408185418120821082a998548054a96140518041502185a981a921546152a9614296216561949854925491546152425185a621a6a26542659564) = box36647_8_gram275_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x50845042408185418120821082a998548054a96140518041502185a981a921546152a9614296216561949854925491546152425185a621a6a26542659564 box36647_8_gram275_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x50845042408185418120821082a998548054a96140518041502185a981a921546152a96142962165619498549254 box36647_8_gram275_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x50845042408185418120821082a998548054a96140518041502185a981a9 box36647_8_gram275_run16_eq (box36647_8_gram275_run24_eq)))

def box36647_8_gram275 : Tree 11 := .close 31 0x50845042408185418120821082a998548054a96140518041502185a981a921546152a9614296216561949854925491546152425185a621a6a26542659564
private theorem box36647_8_gram275_checked : box36647_8_gram275.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram273_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram275_run (by decide +kernel)

def box36647_8_gram273 : Tree 11 := .split 6 0x42966194915492a6a9649564 5 6 (160217974637284) box36647_8_gram274 box36647_8_gram275
private theorem box36647_8_gram273_checked : box36647_8_gram273.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram269_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram273_run box36647_8_gram273_left_eq box36647_8_gram273_right_eq box36647_8_gram274_checked box36647_8_gram275_checked

def box36647_8_gram269 : Tree 11 := .split 2 0x90414051 4 6 (-185463671228635) box36647_8_gram270 box36647_8_gram273
private theorem box36647_8_gram269_checked : box36647_8_gram269.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram268_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram269_run box36647_8_gram269_left_eq box36647_8_gram269_right_eq box36647_8_gram270_checked box36647_8_gram273_checked

private def box36647_8_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram268_right.bind (run row36647Orientation.signs 8 0x42969254429692a16194915495644251))).map Grid.toRows)
private def box36647_8_gram276_run0 : Option (Grid 11) := box36647_8_gram276_run0Rows.map Grid.ofRows
private theorem box36647_8_gram276_run0_eq : (box36647_8_gram268_right.bind (run row36647Orientation.signs 8 0x42969254429692a16194915495644251)) = box36647_8_gram276_run0 := by decide +kernel

private theorem box36647_8_gram276_run : box36647_8_gram268_right.bind (run row36647Orientation.signs 8 0x42969254429692a16194915495644251) = box36647_8_gram276_run0 :=
  box36647_8_gram276_run0_eq

private def box36647_8_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram276_run0 0 0 4 6 (-185463671228635) false).map Grid.toRows)
private def box36647_8_gram276_left : Option (Grid 11) := box36647_8_gram276_leftRows.map Grid.ofRows
private theorem box36647_8_gram276_left_eq : splitChild? row36647Orientation.signs box36647_8_gram276_run0 0 0 4 6 (-185463671228635) false = box36647_8_gram276_left := by decide +kernel

private def box36647_8_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram276_run0 0 0 4 6 (-185463671228635) true).map Grid.toRows)
private def box36647_8_gram276_right : Option (Grid 11) := box36647_8_gram276_rightRows.map Grid.ofRows
private theorem box36647_8_gram276_right_eq : splitChild? row36647Orientation.signs box36647_8_gram276_run0 0 0 4 6 (-185463671228635) true = box36647_8_gram276_right := by decide +kernel

private def box36647_8_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram276_left.bind (run row36647Orientation.signs 8 0x504250414085504240818120821085a982a9985480544081a96140518041502185a9815421546152a961405185a942969854925421546152a96185a981a94296925421546152a961425121a94296619492549154a96185a6986495646154))).map Grid.toRows)
private def box36647_8_gram277_run0 : Option (Grid 11) := box36647_8_gram277_run0Rows.map Grid.ofRows
private theorem box36647_8_gram277_run0_eq : (box36647_8_gram276_left.bind (run row36647Orientation.signs 8 0x504250414085504240818120821085a982a9985480544081a96140518041502185a9815421546152a961405185a942969854925421546152a96185a981a94296925421546152a961425121a94296619492549154a96185a6986495646154)) = box36647_8_gram277_run0 := by decide +kernel

private def box36647_8_gram277_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram277_run0.bind (run row36647Orientation.signs 8 0x504250414085504240818120821085a982a9985480544081a96140518041502185a9815421546152a961405185a942969854925421546152a96185a981a94296925421546152a961425121a94296))).map Grid.toRows)
private def box36647_8_gram277_run8 : Option (Grid 11) := box36647_8_gram277_run8Rows.map Grid.ofRows
private theorem box36647_8_gram277_run8_eq : (box36647_8_gram277_run0.bind (run row36647Orientation.signs 8 0x504250414085504240818120821085a982a9985480544081a96140518041502185a9815421546152a961405185a942969854925421546152a96185a981a94296925421546152a961425121a94296)) = box36647_8_gram277_run8 := by decide +kernel

private def box36647_8_gram277_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram277_run8.bind (run row36647Orientation.signs 8 0x504250414085504240818120821085a982a9985480544081a96140518041502185a9815421546152a961405185a942969854925421546152a96185a981a9))).map Grid.toRows)
private def box36647_8_gram277_run16 : Option (Grid 11) := box36647_8_gram277_run16Rows.map Grid.ofRows
private theorem box36647_8_gram277_run16_eq : (box36647_8_gram277_run8.bind (run row36647Orientation.signs 8 0x504250414085504240818120821085a982a9985480544081a96140518041502185a9815421546152a961405185a942969854925421546152a96185a981a9)) = box36647_8_gram277_run16 := by decide +kernel

private def box36647_8_gram277_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram277_run16.bind (run row36647Orientation.signs 8 0x504250414085504240818120821085a982a9985480544081a96140518041502185a9815421546152a961405185a9))).map Grid.toRows)
private def box36647_8_gram277_run24 : Option (Grid 11) := box36647_8_gram277_run24Rows.map Grid.ofRows
private theorem box36647_8_gram277_run24_eq : (box36647_8_gram277_run16.bind (run row36647Orientation.signs 8 0x504250414085504240818120821085a982a9985480544081a96140518041502185a9815421546152a961405185a9)) = box36647_8_gram277_run24 := by decide +kernel

private def box36647_8_gram277_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram277_run24.bind (run row36647Orientation.signs 8 0x504250414085504240818120821085a982a9985480544081a96140518041))).map Grid.toRows)
private def box36647_8_gram277_run32 : Option (Grid 11) := box36647_8_gram277_run32Rows.map Grid.ofRows
private theorem box36647_8_gram277_run32_eq : (box36647_8_gram277_run24.bind (run row36647Orientation.signs 8 0x504250414085504240818120821085a982a9985480544081a96140518041)) = box36647_8_gram277_run32 := by decide +kernel

private def box36647_8_gram277_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram277_run32.bind (run row36647Orientation.signs 7 0x5042504140855042408181208210))).map Grid.toRows)
private def box36647_8_gram277_run40 : Option (Grid 11) := box36647_8_gram277_run40Rows.map Grid.ofRows
private theorem box36647_8_gram277_run40_eq : (box36647_8_gram277_run32.bind (run row36647Orientation.signs 7 0x5042504140855042408181208210)) = box36647_8_gram277_run40 := by decide +kernel

private theorem box36647_8_gram277_run : box36647_8_gram276_left.bind (run row36647Orientation.signs 47 0x504250414085504240818120821085a982a9985480544081a96140518041502185a9815421546152a961405185a942969854925421546152a96185a981a94296925421546152a961425121a94296619492549154a96185a6986495646154) = box36647_8_gram277_run40 :=
  run_from_eq row36647Orientation.signs 8 39 0x504250414085504240818120821085a982a9985480544081a96140518041502185a9815421546152a961405185a942969854925421546152a96185a981a94296925421546152a961425121a94296619492549154a96185a6986495646154 box36647_8_gram277_run0_eq (run_from_eq row36647Orientation.signs 8 31 0x504250414085504240818120821085a982a9985480544081a96140518041502185a9815421546152a961405185a942969854925421546152a96185a981a94296925421546152a961425121a94296 box36647_8_gram277_run8_eq (run_from_eq row36647Orientation.signs 8 23 0x504250414085504240818120821085a982a9985480544081a96140518041502185a9815421546152a961405185a942969854925421546152a96185a981a9 box36647_8_gram277_run16_eq (run_from_eq row36647Orientation.signs 8 15 0x504250414085504240818120821085a982a9985480544081a96140518041502185a9815421546152a961405185a9 box36647_8_gram277_run24_eq (run_from_eq row36647Orientation.signs 8 7 0x504250414085504240818120821085a982a9985480544081a96140518041 box36647_8_gram277_run32_eq (box36647_8_gram277_run40_eq)))))

def box36647_8_gram277 : Tree 11 := .close 47 0x504250414085504240818120821085a982a9985480544081a96140518041502185a9815421546152a961405185a942969854925421546152a96185a981a94296925421546152a961425121a94296619492549154a96185a6986495646154
private theorem box36647_8_gram277_checked : box36647_8_gram277.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram276_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram277_run (by decide +kernel)

private def box36647_8_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram276_right.bind (run row36647Orientation.signs 8 0x50425041408550848054408150218120821085a982a9985421548054956240529542a96140518041502185a981a94296985492549154215495626152a9614051502185a942966194925491542154615295428542a961425121a9429692546152a961425121a9429661949254915482a94296a9649864956492546154))).map Grid.toRows)
private def box36647_8_gram278_run0 : Option (Grid 11) := box36647_8_gram278_run0Rows.map Grid.ofRows
private theorem box36647_8_gram278_run0_eq : (box36647_8_gram276_right.bind (run row36647Orientation.signs 8 0x50425041408550848054408150218120821085a982a9985421548054956240529542a96140518041502185a981a94296985492549154215495626152a9614051502185a942966194925491542154615295428542a961425121a9429692546152a961425121a9429661949254915482a94296a9649864956492546154)) = box36647_8_gram278_run0 := by decide +kernel

private def box36647_8_gram278_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram278_run0.bind (run row36647Orientation.signs 8 0x50425041408550848054408150218120821085a982a9985421548054956240529542a96140518041502185a981a94296985492549154215495626152a9614051502185a942966194925491542154615295428542a961425121a9429692546152a961425121a9429661949254))).map Grid.toRows)
private def box36647_8_gram278_run8 : Option (Grid 11) := box36647_8_gram278_run8Rows.map Grid.ofRows
private theorem box36647_8_gram278_run8_eq : (box36647_8_gram278_run0.bind (run row36647Orientation.signs 8 0x50425041408550848054408150218120821085a982a9985421548054956240529542a96140518041502185a981a94296985492549154215495626152a9614051502185a942966194925491542154615295428542a961425121a9429692546152a961425121a9429661949254)) = box36647_8_gram278_run8 := by decide +kernel

private def box36647_8_gram278_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram278_run8.bind (run row36647Orientation.signs 8 0x50425041408550848054408150218120821085a982a9985421548054956240529542a96140518041502185a981a94296985492549154215495626152a9614051502185a942966194925491542154615295428542a961425121a94296))).map Grid.toRows)
private def box36647_8_gram278_run16 : Option (Grid 11) := box36647_8_gram278_run16Rows.map Grid.ofRows
private theorem box36647_8_gram278_run16_eq : (box36647_8_gram278_run8.bind (run row36647Orientation.signs 8 0x50425041408550848054408150218120821085a982a9985421548054956240529542a96140518041502185a981a94296985492549154215495626152a9614051502185a942966194925491542154615295428542a961425121a94296)) = box36647_8_gram278_run16 := by decide +kernel

private def box36647_8_gram278_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram278_run16.bind (run row36647Orientation.signs 8 0x50425041408550848054408150218120821085a982a9985421548054956240529542a96140518041502185a981a94296985492549154215495626152a9614051502185a94296619492549154))).map Grid.toRows)
private def box36647_8_gram278_run24 : Option (Grid 11) := box36647_8_gram278_run24Rows.map Grid.ofRows
private theorem box36647_8_gram278_run24_eq : (box36647_8_gram278_run16.bind (run row36647Orientation.signs 8 0x50425041408550848054408150218120821085a982a9985421548054956240529542a96140518041502185a981a94296985492549154215495626152a9614051502185a94296619492549154)) = box36647_8_gram278_run24 := by decide +kernel

private def box36647_8_gram278_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram278_run24.bind (run row36647Orientation.signs 8 0x50425041408550848054408150218120821085a982a9985421548054956240529542a96140518041502185a981a94296985492549154215495626152))).map Grid.toRows)
private def box36647_8_gram278_run32 : Option (Grid 11) := box36647_8_gram278_run32Rows.map Grid.ofRows
private theorem box36647_8_gram278_run32_eq : (box36647_8_gram278_run24.bind (run row36647Orientation.signs 8 0x50425041408550848054408150218120821085a982a9985421548054956240529542a96140518041502185a981a94296985492549154215495626152)) = box36647_8_gram278_run32 := by decide +kernel

private def box36647_8_gram278_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram278_run32.bind (run row36647Orientation.signs 8 0x50425041408550848054408150218120821085a982a9985421548054956240529542a96140518041502185a9))).map Grid.toRows)
private def box36647_8_gram278_run40 : Option (Grid 11) := box36647_8_gram278_run40Rows.map Grid.ofRows
private theorem box36647_8_gram278_run40_eq : (box36647_8_gram278_run32.bind (run row36647Orientation.signs 8 0x50425041408550848054408150218120821085a982a9985421548054956240529542a96140518041502185a9)) = box36647_8_gram278_run40 := by decide +kernel

private def box36647_8_gram278_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram278_run40.bind (run row36647Orientation.signs 8 0x50425041408550848054408150218120821085a982a9985421548054))).map Grid.toRows)
private def box36647_8_gram278_run48 : Option (Grid 11) := box36647_8_gram278_run48Rows.map Grid.ofRows
private theorem box36647_8_gram278_run48_eq : (box36647_8_gram278_run40.bind (run row36647Orientation.signs 8 0x50425041408550848054408150218120821085a982a9985421548054)) = box36647_8_gram278_run48 := by decide +kernel

private def box36647_8_gram278_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram278_run48.bind (run row36647Orientation.signs 6 0x504250414085508480544081))).map Grid.toRows)
private def box36647_8_gram278_run56 : Option (Grid 11) := box36647_8_gram278_run56Rows.map Grid.ofRows
private theorem box36647_8_gram278_run56_eq : (box36647_8_gram278_run48.bind (run row36647Orientation.signs 6 0x504250414085508480544081)) = box36647_8_gram278_run56 := by decide +kernel

private theorem box36647_8_gram278_run : box36647_8_gram276_right.bind (run row36647Orientation.signs 62 0x50425041408550848054408150218120821085a982a9985421548054956240529542a96140518041502185a981a94296985492549154215495626152a9614051502185a942966194925491542154615295428542a961425121a9429692546152a961425121a9429661949254915482a94296a9649864956492546154) = box36647_8_gram278_run56 :=
  run_from_eq row36647Orientation.signs 8 54 0x50425041408550848054408150218120821085a982a9985421548054956240529542a96140518041502185a981a94296985492549154215495626152a9614051502185a942966194925491542154615295428542a961425121a9429692546152a961425121a9429661949254915482a94296a9649864956492546154 box36647_8_gram278_run0_eq (run_from_eq row36647Orientation.signs 8 46 0x50425041408550848054408150218120821085a982a9985421548054956240529542a96140518041502185a981a94296985492549154215495626152a9614051502185a942966194925491542154615295428542a961425121a9429692546152a961425121a9429661949254 box36647_8_gram278_run8_eq (run_from_eq row36647Orientation.signs 8 38 0x50425041408550848054408150218120821085a982a9985421548054956240529542a96140518041502185a981a94296985492549154215495626152a9614051502185a942966194925491542154615295428542a961425121a94296 box36647_8_gram278_run16_eq (run_from_eq row36647Orientation.signs 8 30 0x50425041408550848054408150218120821085a982a9985421548054956240529542a96140518041502185a981a94296985492549154215495626152a9614051502185a94296619492549154 box36647_8_gram278_run24_eq (run_from_eq row36647Orientation.signs 8 22 0x50425041408550848054408150218120821085a982a9985421548054956240529542a96140518041502185a981a94296985492549154215495626152 box36647_8_gram278_run32_eq (run_from_eq row36647Orientation.signs 8 14 0x50425041408550848054408150218120821085a982a9985421548054956240529542a96140518041502185a9 box36647_8_gram278_run40_eq (run_from_eq row36647Orientation.signs 8 6 0x50425041408550848054408150218120821085a982a9985421548054 box36647_8_gram278_run48_eq (box36647_8_gram278_run56_eq)))))))

def box36647_8_gram278 : Tree 11 := .close 62 0x50425041408550848054408150218120821085a982a9985421548054956240529542a96140518041502185a981a94296985492549154215495626152a9614051502185a942966194925491542154615295428542a961425121a9429692546152a961425121a9429661949254915482a94296a9649864956492546154
private theorem box36647_8_gram278_checked : box36647_8_gram278.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram276_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram278_run (by decide +kernel)

def box36647_8_gram276 : Tree 11 := .split 8 0x42969254429692a16194915495644251 4 6 (-185463671228635) box36647_8_gram277 box36647_8_gram278
private theorem box36647_8_gram276_checked : box36647_8_gram276.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram268_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram276_run box36647_8_gram276_left_eq box36647_8_gram276_right_eq box36647_8_gram277_checked box36647_8_gram278_checked

def box36647_8_gram268 : Tree 11 := .split 5 0x82a621a5a26550626052 4 5 (33989491680531) box36647_8_gram269 box36647_8_gram276
private theorem box36647_8_gram268_checked : box36647_8_gram268.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram267_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram268_run box36647_8_gram268_left_eq box36647_8_gram268_right_eq box36647_8_gram269_checked box36647_8_gram276_checked

private def box36647_8_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram267_right.bind (run row36647Orientation.signs 8 0x4296925442969254427642514297749621a57465a26595647652))).map Grid.toRows)
private def box36647_8_gram279_run0 : Option (Grid 11) := box36647_8_gram279_run0Rows.map Grid.ofRows
private theorem box36647_8_gram279_run0_eq : (box36647_8_gram267_right.bind (run row36647Orientation.signs 8 0x4296925442969254427642514297749621a57465a26595647652)) = box36647_8_gram279_run0 := by decide +kernel

private def box36647_8_gram279_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram279_run0.bind (run row36647Orientation.signs 5 0x42969254429692544276))).map Grid.toRows)
private def box36647_8_gram279_run8 : Option (Grid 11) := box36647_8_gram279_run8Rows.map Grid.ofRows
private theorem box36647_8_gram279_run8_eq : (box36647_8_gram279_run0.bind (run row36647Orientation.signs 5 0x42969254429692544276)) = box36647_8_gram279_run8 := by decide +kernel

private theorem box36647_8_gram279_run : box36647_8_gram267_right.bind (run row36647Orientation.signs 13 0x4296925442969254427642514297749621a57465a26595647652) = box36647_8_gram279_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x4296925442969254427642514297749621a57465a26595647652 box36647_8_gram279_run0_eq (box36647_8_gram279_run8_eq)

private def box36647_8_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram279_run8 0 0 4 5 (33989491680531) false).map Grid.toRows)
private def box36647_8_gram279_left : Option (Grid 11) := box36647_8_gram279_leftRows.map Grid.ofRows
private theorem box36647_8_gram279_left_eq : splitChild? row36647Orientation.signs box36647_8_gram279_run8 0 0 4 5 (33989491680531) false = box36647_8_gram279_left := by decide +kernel

private def box36647_8_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram279_run8 0 0 4 5 (33989491680531) true).map Grid.toRows)
private def box36647_8_gram279_right : Option (Grid 11) := box36647_8_gram279_rightRows.map Grid.ofRows
private theorem box36647_8_gram279_right_eq : splitChild? row36647Orientation.signs box36647_8_gram279_run8 0 0 4 5 (33989491680531) true = box36647_8_gram279_right := by decide +kernel

private def box36647_8_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram279_left.bind (run row36647Orientation.signs 8 0x82a9508498548054956250424081a9618120821085a982a94296985492549154805495626152a96140518041502185a942968195619498549254915421549562a96185a921a9429661949854925491549562a96142966194925491549562429692549562429692549562425121a94296925491549562a9614251405121a9429692549154956250626052a961425121a942969254915495625062a9614296927676a582a5619492549154a752425185a6429621a5a2656594956492544251))).map Grid.toRows)
private def box36647_8_gram280_run0 : Option (Grid 11) := box36647_8_gram280_run0Rows.map Grid.ofRows
private theorem box36647_8_gram280_run0_eq : (box36647_8_gram279_left.bind (run row36647Orientation.signs 8 0x82a9508498548054956250424081a9618120821085a982a94296985492549154805495626152a96140518041502185a942968195619498549254915421549562a96185a921a9429661949854925491549562a96142966194925491549562429692549562429692549562425121a94296925491549562a9614251405121a9429692549154956250626052a961425121a942969254915495625062a9614296927676a582a5619492549154a752425185a6429621a5a2656594956492544251)) = box36647_8_gram280_run0 := by decide +kernel

private def box36647_8_gram280_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram280_run0.bind (run row36647Orientation.signs 8 0x82a9508498548054956250424081a9618120821085a982a94296985492549154805495626152a96140518041502185a942968195619498549254915421549562a96185a921a9429661949854925491549562a96142966194925491549562429692549562429692549562425121a94296925491549562a9614251405121a9429692549154956250626052a961425121a942969254915495625062a9614296927676a582a5619492549154a7524251))).map Grid.toRows)
private def box36647_8_gram280_run8 : Option (Grid 11) := box36647_8_gram280_run8Rows.map Grid.ofRows
private theorem box36647_8_gram280_run8_eq : (box36647_8_gram280_run0.bind (run row36647Orientation.signs 8 0x82a9508498548054956250424081a9618120821085a982a94296985492549154805495626152a96140518041502185a942968195619498549254915421549562a96185a921a9429661949854925491549562a96142966194925491549562429692549562429692549562425121a94296925491549562a9614251405121a9429692549154956250626052a961425121a942969254915495625062a9614296927676a582a5619492549154a7524251)) = box36647_8_gram280_run8 := by decide +kernel

private def box36647_8_gram280_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram280_run8.bind (run row36647Orientation.signs 8 0x82a9508498548054956250424081a9618120821085a982a94296985492549154805495626152a96140518041502185a942968195619498549254915421549562a96185a921a9429661949854925491549562a96142966194925491549562429692549562429692549562425121a94296925491549562a9614251405121a9429692549154956250626052a961425121a942969254915495625062a9614296))).map Grid.toRows)
private def box36647_8_gram280_run16 : Option (Grid 11) := box36647_8_gram280_run16Rows.map Grid.ofRows
private theorem box36647_8_gram280_run16_eq : (box36647_8_gram280_run8.bind (run row36647Orientation.signs 8 0x82a9508498548054956250424081a9618120821085a982a94296985492549154805495626152a96140518041502185a942968195619498549254915421549562a96185a921a9429661949854925491549562a96142966194925491549562429692549562429692549562425121a94296925491549562a9614251405121a9429692549154956250626052a961425121a942969254915495625062a9614296)) = box36647_8_gram280_run16 := by decide +kernel

private def box36647_8_gram280_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram280_run16.bind (run row36647Orientation.signs 8 0x82a9508498548054956250424081a9618120821085a982a94296985492549154805495626152a96140518041502185a942968195619498549254915421549562a96185a921a9429661949854925491549562a96142966194925491549562429692549562429692549562425121a94296925491549562a9614251405121a9429692549154956250626052a9614251))).map Grid.toRows)
private def box36647_8_gram280_run24 : Option (Grid 11) := box36647_8_gram280_run24Rows.map Grid.ofRows
private theorem box36647_8_gram280_run24_eq : (box36647_8_gram280_run16.bind (run row36647Orientation.signs 8 0x82a9508498548054956250424081a9618120821085a982a94296985492549154805495626152a96140518041502185a942968195619498549254915421549562a96185a921a9429661949854925491549562a96142966194925491549562429692549562429692549562425121a94296925491549562a9614251405121a9429692549154956250626052a9614251)) = box36647_8_gram280_run24 := by decide +kernel

private def box36647_8_gram280_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram280_run24.bind (run row36647Orientation.signs 8 0x82a9508498548054956250424081a9618120821085a982a94296985492549154805495626152a96140518041502185a942968195619498549254915421549562a96185a921a9429661949854925491549562a96142966194925491549562429692549562429692549562425121a94296925491549562a9614251405121a9))).map Grid.toRows)
private def box36647_8_gram280_run32 : Option (Grid 11) := box36647_8_gram280_run32Rows.map Grid.ofRows
private theorem box36647_8_gram280_run32_eq : (box36647_8_gram280_run24.bind (run row36647Orientation.signs 8 0x82a9508498548054956250424081a9618120821085a982a94296985492549154805495626152a96140518041502185a942968195619498549254915421549562a96185a921a9429661949854925491549562a96142966194925491549562429692549562429692549562425121a94296925491549562a9614251405121a9)) = box36647_8_gram280_run32 := by decide +kernel

private def box36647_8_gram280_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram280_run32.bind (run row36647Orientation.signs 8 0x82a9508498548054956250424081a9618120821085a982a94296985492549154805495626152a96140518041502185a942968195619498549254915421549562a96185a921a9429661949854925491549562a96142966194925491549562429692549562429692549562425121a9))).map Grid.toRows)
private def box36647_8_gram280_run40 : Option (Grid 11) := box36647_8_gram280_run40Rows.map Grid.ofRows
private theorem box36647_8_gram280_run40_eq : (box36647_8_gram280_run32.bind (run row36647Orientation.signs 8 0x82a9508498548054956250424081a9618120821085a982a94296985492549154805495626152a96140518041502185a942968195619498549254915421549562a96185a921a9429661949854925491549562a96142966194925491549562429692549562429692549562425121a9)) = box36647_8_gram280_run40 := by decide +kernel

private def box36647_8_gram280_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram280_run40.bind (run row36647Orientation.signs 8 0x82a9508498548054956250424081a9618120821085a982a94296985492549154805495626152a96140518041502185a942968195619498549254915421549562a96185a921a9429661949854925491549562a96142966194925491549562))).map Grid.toRows)
private def box36647_8_gram280_run48 : Option (Grid 11) := box36647_8_gram280_run48Rows.map Grid.ofRows
private theorem box36647_8_gram280_run48_eq : (box36647_8_gram280_run40.bind (run row36647Orientation.signs 8 0x82a9508498548054956250424081a9618120821085a982a94296985492549154805495626152a96140518041502185a942968195619498549254915421549562a96185a921a9429661949854925491549562a96142966194925491549562)) = box36647_8_gram280_run48 := by decide +kernel

private def box36647_8_gram280_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram280_run48.bind (run row36647Orientation.signs 8 0x82a9508498548054956250424081a9618120821085a982a94296985492549154805495626152a96140518041502185a942968195619498549254915421549562a96185a921a94296619498549254))).map Grid.toRows)
private def box36647_8_gram280_run56 : Option (Grid 11) := box36647_8_gram280_run56Rows.map Grid.ofRows
private theorem box36647_8_gram280_run56_eq : (box36647_8_gram280_run48.bind (run row36647Orientation.signs 8 0x82a9508498548054956250424081a9618120821085a982a94296985492549154805495626152a96140518041502185a942968195619498549254915421549562a96185a921a94296619498549254)) = box36647_8_gram280_run56 := by decide +kernel

private def box36647_8_gram280_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram280_run56.bind (run row36647Orientation.signs 8 0x82a9508498548054956250424081a9618120821085a982a94296985492549154805495626152a96140518041502185a94296819561949854925491542154))).map Grid.toRows)
private def box36647_8_gram280_run64 : Option (Grid 11) := box36647_8_gram280_run64Rows.map Grid.ofRows
private theorem box36647_8_gram280_run64_eq : (box36647_8_gram280_run56.bind (run row36647Orientation.signs 8 0x82a9508498548054956250424081a9618120821085a982a94296985492549154805495626152a96140518041502185a94296819561949854925491542154)) = box36647_8_gram280_run64 := by decide +kernel

private def box36647_8_gram280_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram280_run64.bind (run row36647Orientation.signs 8 0x82a9508498548054956250424081a9618120821085a982a94296985492549154805495626152a961405180415021))).map Grid.toRows)
private def box36647_8_gram280_run72 : Option (Grid 11) := box36647_8_gram280_run72Rows.map Grid.ofRows
private theorem box36647_8_gram280_run72_eq : (box36647_8_gram280_run64.bind (run row36647Orientation.signs 8 0x82a9508498548054956250424081a9618120821085a982a94296985492549154805495626152a961405180415021)) = box36647_8_gram280_run72 := by decide +kernel

private def box36647_8_gram280_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram280_run72.bind (run row36647Orientation.signs 8 0x82a9508498548054956250424081a9618120821085a982a9429698549254))).map Grid.toRows)
private def box36647_8_gram280_run80 : Option (Grid 11) := box36647_8_gram280_run80Rows.map Grid.ofRows
private theorem box36647_8_gram280_run80_eq : (box36647_8_gram280_run72.bind (run row36647Orientation.signs 8 0x82a9508498548054956250424081a9618120821085a982a9429698549254)) = box36647_8_gram280_run80 := by decide +kernel

private def box36647_8_gram280_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram280_run80.bind (run row36647Orientation.signs 7 0x82a9508498548054956250424081))).map Grid.toRows)
private def box36647_8_gram280_run88 : Option (Grid 11) := box36647_8_gram280_run88Rows.map Grid.ofRows
private theorem box36647_8_gram280_run88_eq : (box36647_8_gram280_run80.bind (run row36647Orientation.signs 7 0x82a9508498548054956250424081)) = box36647_8_gram280_run88 := by decide +kernel

private theorem box36647_8_gram280_run : box36647_8_gram279_left.bind (run row36647Orientation.signs 95 0x82a9508498548054956250424081a9618120821085a982a94296985492549154805495626152a96140518041502185a942968195619498549254915421549562a96185a921a9429661949854925491549562a96142966194925491549562429692549562429692549562425121a94296925491549562a9614251405121a9429692549154956250626052a961425121a942969254915495625062a9614296927676a582a5619492549154a752425185a6429621a5a2656594956492544251) = box36647_8_gram280_run88 :=
  run_from_eq row36647Orientation.signs 8 87 0x82a9508498548054956250424081a9618120821085a982a94296985492549154805495626152a96140518041502185a942968195619498549254915421549562a96185a921a9429661949854925491549562a96142966194925491549562429692549562429692549562425121a94296925491549562a9614251405121a9429692549154956250626052a961425121a942969254915495625062a9614296927676a582a5619492549154a752425185a6429621a5a2656594956492544251 box36647_8_gram280_run0_eq (run_from_eq row36647Orientation.signs 8 79 0x82a9508498548054956250424081a9618120821085a982a94296985492549154805495626152a96140518041502185a942968195619498549254915421549562a96185a921a9429661949854925491549562a96142966194925491549562429692549562429692549562425121a94296925491549562a9614251405121a9429692549154956250626052a961425121a942969254915495625062a9614296927676a582a5619492549154a7524251 box36647_8_gram280_run8_eq (run_from_eq row36647Orientation.signs 8 71 0x82a9508498548054956250424081a9618120821085a982a94296985492549154805495626152a96140518041502185a942968195619498549254915421549562a96185a921a9429661949854925491549562a96142966194925491549562429692549562429692549562425121a94296925491549562a9614251405121a9429692549154956250626052a961425121a942969254915495625062a9614296 box36647_8_gram280_run16_eq (run_from_eq row36647Orientation.signs 8 63 0x82a9508498548054956250424081a9618120821085a982a94296985492549154805495626152a96140518041502185a942968195619498549254915421549562a96185a921a9429661949854925491549562a96142966194925491549562429692549562429692549562425121a94296925491549562a9614251405121a9429692549154956250626052a9614251 box36647_8_gram280_run24_eq (run_from_eq row36647Orientation.signs 8 55 0x82a9508498548054956250424081a9618120821085a982a94296985492549154805495626152a96140518041502185a942968195619498549254915421549562a96185a921a9429661949854925491549562a96142966194925491549562429692549562429692549562425121a94296925491549562a9614251405121a9 box36647_8_gram280_run32_eq (run_from_eq row36647Orientation.signs 8 47 0x82a9508498548054956250424081a9618120821085a982a94296985492549154805495626152a96140518041502185a942968195619498549254915421549562a96185a921a9429661949854925491549562a96142966194925491549562429692549562429692549562425121a9 box36647_8_gram280_run40_eq (run_from_eq row36647Orientation.signs 8 39 0x82a9508498548054956250424081a9618120821085a982a94296985492549154805495626152a96140518041502185a942968195619498549254915421549562a96185a921a9429661949854925491549562a96142966194925491549562 box36647_8_gram280_run48_eq (run_from_eq row36647Orientation.signs 8 31 0x82a9508498548054956250424081a9618120821085a982a94296985492549154805495626152a96140518041502185a942968195619498549254915421549562a96185a921a94296619498549254 box36647_8_gram280_run56_eq (run_from_eq row36647Orientation.signs 8 23 0x82a9508498548054956250424081a9618120821085a982a94296985492549154805495626152a96140518041502185a94296819561949854925491542154 box36647_8_gram280_run64_eq (run_from_eq row36647Orientation.signs 8 15 0x82a9508498548054956250424081a9618120821085a982a94296985492549154805495626152a961405180415021 box36647_8_gram280_run72_eq (run_from_eq row36647Orientation.signs 8 7 0x82a9508498548054956250424081a9618120821085a982a9429698549254 box36647_8_gram280_run80_eq (box36647_8_gram280_run88_eq)))))))))))

private def box36647_8_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram280_run88 0 0 4 6 (-185463671228635) false).map Grid.toRows)
private def box36647_8_gram280_left : Option (Grid 11) := box36647_8_gram280_leftRows.map Grid.ofRows
private theorem box36647_8_gram280_left_eq : splitChild? row36647Orientation.signs box36647_8_gram280_run88 0 0 4 6 (-185463671228635) false = box36647_8_gram280_left := by decide +kernel

private def box36647_8_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram280_run88 0 0 4 6 (-185463671228635) true).map Grid.toRows)
private def box36647_8_gram280_right : Option (Grid 11) := box36647_8_gram280_rightRows.map Grid.ofRows
private theorem box36647_8_gram280_right_eq : splitChild? row36647Orientation.signs box36647_8_gram280_run88 0 0 4 6 (-185463671228635) true = box36647_8_gram280_right := by decide +kernel

private def box36647_8_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram280_left.bind (run row36647Orientation.signs 4 0x8541852081208210))).map Grid.toRows)
private def box36647_8_gram281_run0 : Option (Grid 11) := box36647_8_gram281_run0Rows.map Grid.ofRows
private theorem box36647_8_gram281_run0_eq : (box36647_8_gram280_left.bind (run row36647Orientation.signs 4 0x8541852081208210)) = box36647_8_gram281_run0 := by decide +kernel

private theorem box36647_8_gram281_run : box36647_8_gram280_left.bind (run row36647Orientation.signs 4 0x8541852081208210) = box36647_8_gram281_run0 :=
  box36647_8_gram281_run0_eq

def box36647_8_gram281 : Tree 11 := .close 4 0x8541852081208210
private theorem box36647_8_gram281_checked : box36647_8_gram281.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram280_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram281_run (by decide +kernel)

private def box36647_8_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram280_right.bind (run row36647Orientation.signs 4 0x8541852081208210))).map Grid.toRows)
private def box36647_8_gram282_run0 : Option (Grid 11) := box36647_8_gram282_run0Rows.map Grid.ofRows
private theorem box36647_8_gram282_run0_eq : (box36647_8_gram280_right.bind (run row36647Orientation.signs 4 0x8541852081208210)) = box36647_8_gram282_run0 := by decide +kernel

private theorem box36647_8_gram282_run : box36647_8_gram280_right.bind (run row36647Orientation.signs 4 0x8541852081208210) = box36647_8_gram282_run0 :=
  box36647_8_gram282_run0_eq

def box36647_8_gram282 : Tree 11 := .close 4 0x8541852081208210
private theorem box36647_8_gram282_checked : box36647_8_gram282.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram280_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram282_run (by decide +kernel)

def box36647_8_gram280 : Tree 11 := .split 95 0x82a9508498548054956250424081a9618120821085a982a94296985492549154805495626152a96140518041502185a942968195619498549254915421549562a96185a921a9429661949854925491549562a96142966194925491549562429692549562429692549562425121a94296925491549562a9614251405121a9429692549154956250626052a961425121a942969254915495625062a9614296927676a582a5619492549154a752425185a6429621a5a2656594956492544251 4 6 (-185463671228635) box36647_8_gram281 box36647_8_gram282
private theorem box36647_8_gram280_checked : box36647_8_gram280.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram279_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram280_run box36647_8_gram280_left_eq box36647_8_gram280_right_eq box36647_8_gram281_checked box36647_8_gram282_checked

private def box36647_8_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram279_right.bind (run row36647Orientation.signs 8 0xa210a1952154a0839562a342a9618041a02143a84296a265659461949254915481542154a4929562a452a0529542a3424251405185a981a921a9429698549254915443725062a4526052a961425185a64296927621767465a265659461949564865476549254915471546154))).map Grid.toRows)
private def box36647_8_gram283_run0 : Option (Grid 11) := box36647_8_gram283_run0Rows.map Grid.ofRows
private theorem box36647_8_gram283_run0_eq : (box36647_8_gram279_right.bind (run row36647Orientation.signs 8 0xa210a1952154a0839562a342a9618041a02143a84296a265659461949254915481542154a4929562a452a0529542a3424251405185a981a921a9429698549254915443725062a4526052a961425185a64296927621767465a265659461949564865476549254915471546154)) = box36647_8_gram283_run0 := by decide +kernel

private def box36647_8_gram283_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram283_run0.bind (run row36647Orientation.signs 8 0xa210a1952154a0839562a342a9618041a02143a84296a265659461949254915481542154a4929562a452a0529542a3424251405185a981a921a9429698549254915443725062a4526052a961425185a64296927621767465a2656594))).map Grid.toRows)
private def box36647_8_gram283_run8 : Option (Grid 11) := box36647_8_gram283_run8Rows.map Grid.ofRows
private theorem box36647_8_gram283_run8_eq : (box36647_8_gram283_run0.bind (run row36647Orientation.signs 8 0xa210a1952154a0839562a342a9618041a02143a84296a265659461949254915481542154a4929562a452a0529542a3424251405185a981a921a9429698549254915443725062a4526052a961425185a64296927621767465a2656594)) = box36647_8_gram283_run8 := by decide +kernel

private def box36647_8_gram283_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram283_run8.bind (run row36647Orientation.signs 8 0xa210a1952154a0839562a342a9618041a02143a84296a265659461949254915481542154a4929562a452a0529542a3424251405185a981a921a9429698549254915443725062a4526052a961))).map Grid.toRows)
private def box36647_8_gram283_run16 : Option (Grid 11) := box36647_8_gram283_run16Rows.map Grid.ofRows
private theorem box36647_8_gram283_run16_eq : (box36647_8_gram283_run8.bind (run row36647Orientation.signs 8 0xa210a1952154a0839562a342a9618041a02143a84296a265659461949254915481542154a4929562a452a0529542a3424251405185a981a921a9429698549254915443725062a4526052a961)) = box36647_8_gram283_run16 := by decide +kernel

private def box36647_8_gram283_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram283_run16.bind (run row36647Orientation.signs 8 0xa210a1952154a0839562a342a9618041a02143a84296a265659461949254915481542154a4929562a452a0529542a3424251405185a981a921a94296))).map Grid.toRows)
private def box36647_8_gram283_run24 : Option (Grid 11) := box36647_8_gram283_run24Rows.map Grid.ofRows
private theorem box36647_8_gram283_run24_eq : (box36647_8_gram283_run16.bind (run row36647Orientation.signs 8 0xa210a1952154a0839562a342a9618041a02143a84296a265659461949254915481542154a4929562a452a0529542a3424251405185a981a921a94296)) = box36647_8_gram283_run24 := by decide +kernel

private def box36647_8_gram283_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram283_run24.bind (run row36647Orientation.signs 8 0xa210a1952154a0839562a342a9618041a02143a84296a265659461949254915481542154a4929562a452a052))).map Grid.toRows)
private def box36647_8_gram283_run32 : Option (Grid 11) := box36647_8_gram283_run32Rows.map Grid.ofRows
private theorem box36647_8_gram283_run32_eq : (box36647_8_gram283_run24.bind (run row36647Orientation.signs 8 0xa210a1952154a0839562a342a9618041a02143a84296a265659461949254915481542154a4929562a452a052)) = box36647_8_gram283_run32 := by decide +kernel

private def box36647_8_gram283_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram283_run32.bind (run row36647Orientation.signs 8 0xa210a1952154a0839562a342a9618041a02143a84296a26565946194))).map Grid.toRows)
private def box36647_8_gram283_run40 : Option (Grid 11) := box36647_8_gram283_run40Rows.map Grid.ofRows
private theorem box36647_8_gram283_run40_eq : (box36647_8_gram283_run32.bind (run row36647Orientation.signs 8 0xa210a1952154a0839562a342a9618041a02143a84296a26565946194)) = box36647_8_gram283_run40 := by decide +kernel

private def box36647_8_gram283_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram283_run40.bind (run row36647Orientation.signs 6 0xa210a1952154a0839562a342))).map Grid.toRows)
private def box36647_8_gram283_run48 : Option (Grid 11) := box36647_8_gram283_run48Rows.map Grid.ofRows
private theorem box36647_8_gram283_run48_eq : (box36647_8_gram283_run40.bind (run row36647Orientation.signs 6 0xa210a1952154a0839562a342)) = box36647_8_gram283_run48 := by decide +kernel

private theorem box36647_8_gram283_run : box36647_8_gram279_right.bind (run row36647Orientation.signs 54 0xa210a1952154a0839562a342a9618041a02143a84296a265659461949254915481542154a4929562a452a0529542a3424251405185a981a921a9429698549254915443725062a4526052a961425185a64296927621767465a265659461949564865476549254915471546154) = box36647_8_gram283_run48 :=
  run_from_eq row36647Orientation.signs 8 46 0xa210a1952154a0839562a342a9618041a02143a84296a265659461949254915481542154a4929562a452a0529542a3424251405185a981a921a9429698549254915443725062a4526052a961425185a64296927621767465a265659461949564865476549254915471546154 box36647_8_gram283_run0_eq (run_from_eq row36647Orientation.signs 8 38 0xa210a1952154a0839562a342a9618041a02143a84296a265659461949254915481542154a4929562a452a0529542a3424251405185a981a921a9429698549254915443725062a4526052a961425185a64296927621767465a2656594 box36647_8_gram283_run8_eq (run_from_eq row36647Orientation.signs 8 30 0xa210a1952154a0839562a342a9618041a02143a84296a265659461949254915481542154a4929562a452a0529542a3424251405185a981a921a9429698549254915443725062a4526052a961 box36647_8_gram283_run16_eq (run_from_eq row36647Orientation.signs 8 22 0xa210a1952154a0839562a342a9618041a02143a84296a265659461949254915481542154a4929562a452a0529542a3424251405185a981a921a94296 box36647_8_gram283_run24_eq (run_from_eq row36647Orientation.signs 8 14 0xa210a1952154a0839562a342a9618041a02143a84296a265659461949254915481542154a4929562a452a052 box36647_8_gram283_run32_eq (run_from_eq row36647Orientation.signs 8 6 0xa210a1952154a0839562a342a9618041a02143a84296a26565946194 box36647_8_gram283_run40_eq (box36647_8_gram283_run48_eq))))))

def box36647_8_gram283 : Tree 11 := .close 54 0xa210a1952154a0839562a342a9618041a02143a84296a265659461949254915481542154a4929562a452a0529542a3424251405185a981a921a9429698549254915443725062a4526052a961425185a64296927621767465a265659461949564865476549254915471546154
private theorem box36647_8_gram283_checked : box36647_8_gram283.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram279_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram283_run (by decide +kernel)

def box36647_8_gram279 : Tree 11 := .split 13 0x4296925442969254427642514297749621a57465a26595647652 4 5 (33989491680531) box36647_8_gram280 box36647_8_gram283
private theorem box36647_8_gram279_checked : box36647_8_gram279.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram267_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram279_run box36647_8_gram279_left_eq box36647_8_gram279_right_eq box36647_8_gram280_checked box36647_8_gram283_checked

def box36647_8_gram267 : Tree 11 := .split 3 0xa964a4968694 5 6 (172840822932959) box36647_8_gram268 box36647_8_gram279
private theorem box36647_8_gram267_checked : box36647_8_gram267.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram266_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram267_run box36647_8_gram267_left_eq box36647_8_gram267_right_eq box36647_8_gram268_checked box36647_8_gram279_checked

private theorem box36647_8_gram284_run : box36647_8_gram266_right.bind (run row36647Orientation.signs 0 0x0) = box36647_8_gram266_right :=
  run_from_zero row36647Orientation.signs 0 box36647_8_gram266_right

private def box36647_8_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram266_right 0 0 5 6 (172840822932959) false).map Grid.toRows)
private def box36647_8_gram284_left : Option (Grid 11) := box36647_8_gram284_leftRows.map Grid.ofRows
private theorem box36647_8_gram284_left_eq : splitChild? row36647Orientation.signs box36647_8_gram266_right 0 0 5 6 (172840822932959) false = box36647_8_gram284_left := by decide +kernel

private def box36647_8_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram266_right 0 0 5 6 (172840822932959) true).map Grid.toRows)
private def box36647_8_gram284_right : Option (Grid 11) := box36647_8_gram284_rightRows.map Grid.ofRows
private theorem box36647_8_gram284_right_eq : splitChild? row36647Orientation.signs box36647_8_gram266_right 0 0 5 6 (172840822932959) true = box36647_8_gram284_right := by decide +kernel

private def box36647_8_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram284_left.bind (run row36647Orientation.signs 2 0x21a5a265))).map Grid.toRows)
private def box36647_8_gram285_run0 : Option (Grid 11) := box36647_8_gram285_run0Rows.map Grid.ofRows
private theorem box36647_8_gram285_run0_eq : (box36647_8_gram284_left.bind (run row36647Orientation.signs 2 0x21a5a265)) = box36647_8_gram285_run0 := by decide +kernel

private theorem box36647_8_gram285_run : box36647_8_gram284_left.bind (run row36647Orientation.signs 2 0x21a5a265) = box36647_8_gram285_run0 :=
  box36647_8_gram285_run0_eq

private def box36647_8_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram285_run0 0 0 4 5 (33989491680531) false).map Grid.toRows)
private def box36647_8_gram285_left : Option (Grid 11) := box36647_8_gram285_leftRows.map Grid.ofRows
private theorem box36647_8_gram285_left_eq : splitChild? row36647Orientation.signs box36647_8_gram285_run0 0 0 4 5 (33989491680531) false = box36647_8_gram285_left := by decide +kernel

private def box36647_8_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram285_run0 0 0 4 5 (33989491680531) true).map Grid.toRows)
private def box36647_8_gram285_right : Option (Grid 11) := box36647_8_gram285_rightRows.map Grid.ofRows
private theorem box36647_8_gram285_right_eq : splitChild? row36647Orientation.signs box36647_8_gram285_run0 0 0 4 5 (33989491680531) true = box36647_8_gram285_right := by decide +kernel

private def box36647_8_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram285_left.bind (run row36647Orientation.signs 8 0x40a84085a465a065a0845084408180418120821085a982a981a9a265956498548054a45260526542a961506140518041502185a981a94265a16595649854915461542154645261526542a9614051502185a6426586a486946194a9649864956491542154645261526542425142652165956464526542425121a6a4656194915482a6956464526152425121a6426561949154615242a6a4659564a451))).map Grid.toRows)
private def box36647_8_gram286_run0 : Option (Grid 11) := box36647_8_gram286_run0Rows.map Grid.ofRows
private theorem box36647_8_gram286_run0_eq : (box36647_8_gram285_left.bind (run row36647Orientation.signs 8 0x40a84085a465a065a0845084408180418120821085a982a981a9a265956498548054a45260526542a961506140518041502185a981a94265a16595649854915461542154645261526542a9614051502185a6426586a486946194a9649864956491542154645261526542425142652165956464526542425121a6a4656194915482a6956464526152425121a6426561949154615242a6a4659564a451)) = box36647_8_gram286_run0 := by decide +kernel

private def box36647_8_gram286_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram286_run0.bind (run row36647Orientation.signs 8 0x40a84085a465a065a0845084408180418120821085a982a981a9a265956498548054a45260526542a961506140518041502185a981a94265a16595649854915461542154645261526542a9614051502185a6426586a486946194a9649864956491542154645261526542425142652165956464526542425121a6a4656194915482a6956464526152425121a6))).map Grid.toRows)
private def box36647_8_gram286_run8 : Option (Grid 11) := box36647_8_gram286_run8Rows.map Grid.ofRows
private theorem box36647_8_gram286_run8_eq : (box36647_8_gram286_run0.bind (run row36647Orientation.signs 8 0x40a84085a465a065a0845084408180418120821085a982a981a9a265956498548054a45260526542a961506140518041502185a981a94265a16595649854915461542154645261526542a9614051502185a6426586a486946194a9649864956491542154645261526542425142652165956464526542425121a6a4656194915482a6956464526152425121a6)) = box36647_8_gram286_run8 := by decide +kernel

private def box36647_8_gram286_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram286_run8.bind (run row36647Orientation.signs 8 0x40a84085a465a065a0845084408180418120821085a982a981a9a265956498548054a45260526542a961506140518041502185a981a94265a16595649854915461542154645261526542a9614051502185a6426586a486946194a9649864956491542154645261526542425142652165956464526542425121a6a465))).map Grid.toRows)
private def box36647_8_gram286_run16 : Option (Grid 11) := box36647_8_gram286_run16Rows.map Grid.ofRows
private theorem box36647_8_gram286_run16_eq : (box36647_8_gram286_run8.bind (run row36647Orientation.signs 8 0x40a84085a465a065a0845084408180418120821085a982a981a9a265956498548054a45260526542a961506140518041502185a981a94265a16595649854915461542154645261526542a9614051502185a6426586a486946194a9649864956491542154645261526542425142652165956464526542425121a6a465)) = box36647_8_gram286_run16 := by decide +kernel

private def box36647_8_gram286_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram286_run16.bind (run row36647Orientation.signs 8 0x40a84085a465a065a0845084408180418120821085a982a981a9a265956498548054a45260526542a961506140518041502185a981a94265a16595649854915461542154645261526542a9614051502185a6426586a486946194a96498649564915421546452615265424251))).map Grid.toRows)
private def box36647_8_gram286_run24 : Option (Grid 11) := box36647_8_gram286_run24Rows.map Grid.ofRows
private theorem box36647_8_gram286_run24_eq : (box36647_8_gram286_run16.bind (run row36647Orientation.signs 8 0x40a84085a465a065a0845084408180418120821085a982a981a9a265956498548054a45260526542a961506140518041502185a981a94265a16595649854915461542154645261526542a9614051502185a6426586a486946194a96498649564915421546452615265424251)) = box36647_8_gram286_run24 := by decide +kernel

private def box36647_8_gram286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram286_run24.bind (run row36647Orientation.signs 8 0x40a84085a465a065a0845084408180418120821085a982a981a9a265956498548054a45260526542a961506140518041502185a981a94265a16595649854915461542154645261526542a9614051502185a6426586a486946194a964))).map Grid.toRows)
private def box36647_8_gram286_run32 : Option (Grid 11) := box36647_8_gram286_run32Rows.map Grid.ofRows
private theorem box36647_8_gram286_run32_eq : (box36647_8_gram286_run24.bind (run row36647Orientation.signs 8 0x40a84085a465a065a0845084408180418120821085a982a981a9a265956498548054a45260526542a961506140518041502185a981a94265a16595649854915461542154645261526542a9614051502185a6426586a486946194a964)) = box36647_8_gram286_run32 := by decide +kernel

private def box36647_8_gram286_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram286_run32.bind (run row36647Orientation.signs 8 0x40a84085a465a065a0845084408180418120821085a982a981a9a265956498548054a45260526542a961506140518041502185a981a94265a16595649854915461542154645261526542a961))).map Grid.toRows)
private def box36647_8_gram286_run40 : Option (Grid 11) := box36647_8_gram286_run40Rows.map Grid.ofRows
private theorem box36647_8_gram286_run40_eq : (box36647_8_gram286_run32.bind (run row36647Orientation.signs 8 0x40a84085a465a065a0845084408180418120821085a982a981a9a265956498548054a45260526542a961506140518041502185a981a94265a16595649854915461542154645261526542a961)) = box36647_8_gram286_run40 := by decide +kernel

private def box36647_8_gram286_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram286_run40.bind (run row36647Orientation.signs 8 0x40a84085a465a065a0845084408180418120821085a982a981a9a265956498548054a45260526542a961506140518041502185a981a94265a1659564))).map Grid.toRows)
private def box36647_8_gram286_run48 : Option (Grid 11) := box36647_8_gram286_run48Rows.map Grid.ofRows
private theorem box36647_8_gram286_run48_eq : (box36647_8_gram286_run40.bind (run row36647Orientation.signs 8 0x40a84085a465a065a0845084408180418120821085a982a981a9a265956498548054a45260526542a961506140518041502185a981a94265a1659564)) = box36647_8_gram286_run48 := by decide +kernel

private def box36647_8_gram286_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram286_run48.bind (run row36647Orientation.signs 8 0x40a84085a465a065a0845084408180418120821085a982a981a9a265956498548054a45260526542a9615061))).map Grid.toRows)
private def box36647_8_gram286_run56 : Option (Grid 11) := box36647_8_gram286_run56Rows.map Grid.ofRows
private theorem box36647_8_gram286_run56_eq : (box36647_8_gram286_run48.bind (run row36647Orientation.signs 8 0x40a84085a465a065a0845084408180418120821085a982a981a9a265956498548054a45260526542a9615061)) = box36647_8_gram286_run56 := by decide +kernel

private def box36647_8_gram286_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram286_run56.bind (run row36647Orientation.signs 8 0x40a84085a465a065a0845084408180418120821085a982a981a9a265))).map Grid.toRows)
private def box36647_8_gram286_run64 : Option (Grid 11) := box36647_8_gram286_run64Rows.map Grid.ofRows
private theorem box36647_8_gram286_run64_eq : (box36647_8_gram286_run56.bind (run row36647Orientation.signs 8 0x40a84085a465a065a0845084408180418120821085a982a981a9a265)) = box36647_8_gram286_run64 := by decide +kernel

private def box36647_8_gram286_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram286_run64.bind (run row36647Orientation.signs 6 0x40a84085a465a065a0845084))).map Grid.toRows)
private def box36647_8_gram286_run72 : Option (Grid 11) := box36647_8_gram286_run72Rows.map Grid.ofRows
private theorem box36647_8_gram286_run72_eq : (box36647_8_gram286_run64.bind (run row36647Orientation.signs 6 0x40a84085a465a065a0845084)) = box36647_8_gram286_run72 := by decide +kernel

private theorem box36647_8_gram286_run : box36647_8_gram285_left.bind (run row36647Orientation.signs 78 0x40a84085a465a065a0845084408180418120821085a982a981a9a265956498548054a45260526542a961506140518041502185a981a94265a16595649854915461542154645261526542a9614051502185a6426586a486946194a9649864956491542154645261526542425142652165956464526542425121a6a4656194915482a6956464526152425121a6426561949154615242a6a4659564a451) = box36647_8_gram286_run72 :=
  run_from_eq row36647Orientation.signs 8 70 0x40a84085a465a065a0845084408180418120821085a982a981a9a265956498548054a45260526542a961506140518041502185a981a94265a16595649854915461542154645261526542a9614051502185a6426586a486946194a9649864956491542154645261526542425142652165956464526542425121a6a4656194915482a6956464526152425121a6426561949154615242a6a4659564a451 box36647_8_gram286_run0_eq (run_from_eq row36647Orientation.signs 8 62 0x40a84085a465a065a0845084408180418120821085a982a981a9a265956498548054a45260526542a961506140518041502185a981a94265a16595649854915461542154645261526542a9614051502185a6426586a486946194a9649864956491542154645261526542425142652165956464526542425121a6a4656194915482a6956464526152425121a6 box36647_8_gram286_run8_eq (run_from_eq row36647Orientation.signs 8 54 0x40a84085a465a065a0845084408180418120821085a982a981a9a265956498548054a45260526542a961506140518041502185a981a94265a16595649854915461542154645261526542a9614051502185a6426586a486946194a9649864956491542154645261526542425142652165956464526542425121a6a465 box36647_8_gram286_run16_eq (run_from_eq row36647Orientation.signs 8 46 0x40a84085a465a065a0845084408180418120821085a982a981a9a265956498548054a45260526542a961506140518041502185a981a94265a16595649854915461542154645261526542a9614051502185a6426586a486946194a96498649564915421546452615265424251 box36647_8_gram286_run24_eq (run_from_eq row36647Orientation.signs 8 38 0x40a84085a465a065a0845084408180418120821085a982a981a9a265956498548054a45260526542a961506140518041502185a981a94265a16595649854915461542154645261526542a9614051502185a6426586a486946194a964 box36647_8_gram286_run32_eq (run_from_eq row36647Orientation.signs 8 30 0x40a84085a465a065a0845084408180418120821085a982a981a9a265956498548054a45260526542a961506140518041502185a981a94265a16595649854915461542154645261526542a961 box36647_8_gram286_run40_eq (run_from_eq row36647Orientation.signs 8 22 0x40a84085a465a065a0845084408180418120821085a982a981a9a265956498548054a45260526542a961506140518041502185a981a94265a1659564 box36647_8_gram286_run48_eq (run_from_eq row36647Orientation.signs 8 14 0x40a84085a465a065a0845084408180418120821085a982a981a9a265956498548054a45260526542a9615061 box36647_8_gram286_run56_eq (run_from_eq row36647Orientation.signs 8 6 0x40a84085a465a065a0845084408180418120821085a982a981a9a265 box36647_8_gram286_run64_eq (box36647_8_gram286_run72_eq)))))))))

def box36647_8_gram286 : Tree 11 := .close 78 0x40a84085a465a065a0845084408180418120821085a982a981a9a265956498548054a45260526542a961506140518041502185a981a94265a16595649854915461542154645261526542a9614051502185a6426586a486946194a9649864956491542154645261526542425142652165956464526542425121a6a4656194915482a6956464526152425121a6426561949154615242a6a4659564a451
private theorem box36647_8_gram286_checked : box36647_8_gram286.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram285_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram286_run (by decide +kernel)

private def box36647_8_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram285_right.bind (run row36647Orientation.signs 6 0x615221a66194915461529564))).map Grid.toRows)
private def box36647_8_gram287_run0 : Option (Grid 11) := box36647_8_gram287_run0Rows.map Grid.ofRows
private theorem box36647_8_gram287_run0_eq : (box36647_8_gram285_right.bind (run row36647Orientation.signs 6 0x615221a66194915461529564)) = box36647_8_gram287_run0 := by decide +kernel

private theorem box36647_8_gram287_run : box36647_8_gram285_right.bind (run row36647Orientation.signs 6 0x615221a66194915461529564) = box36647_8_gram287_run0 :=
  box36647_8_gram287_run0_eq

private def box36647_8_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram287_run0 0 0 4 6 (-160217974637285) false).map Grid.toRows)
private def box36647_8_gram287_left : Option (Grid 11) := box36647_8_gram287_leftRows.map Grid.ofRows
private theorem box36647_8_gram287_left_eq : splitChild? row36647Orientation.signs box36647_8_gram287_run0 0 0 4 6 (-160217974637285) false = box36647_8_gram287_left := by decide +kernel

private def box36647_8_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram287_run0 0 0 4 6 (-160217974637285) true).map Grid.toRows)
private def box36647_8_gram287_right : Option (Grid 11) := box36647_8_gram287_rightRows.map Grid.ofRows
private theorem box36647_8_gram287_right_eq : splitChild? row36647Orientation.signs box36647_8_gram287_run0 0 0 4 6 (-160217974637285) true = box36647_8_gram287_right := by decide +kernel

private def box36647_8_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram287_left.bind (run row36647Orientation.signs 8 0x52414296926492542154429692a1425121a99154a961a9649564))).map Grid.toRows)
private def box36647_8_gram288_run0 : Option (Grid 11) := box36647_8_gram288_run0Rows.map Grid.ofRows
private theorem box36647_8_gram288_run0_eq : (box36647_8_gram287_left.bind (run row36647Orientation.signs 8 0x52414296926492542154429692a1425121a99154a961a9649564)) = box36647_8_gram288_run0 := by decide +kernel

private def box36647_8_gram288_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram288_run0.bind (run row36647Orientation.signs 5 0x52414296926492542154))).map Grid.toRows)
private def box36647_8_gram288_run8 : Option (Grid 11) := box36647_8_gram288_run8Rows.map Grid.ofRows
private theorem box36647_8_gram288_run8_eq : (box36647_8_gram288_run0.bind (run row36647Orientation.signs 5 0x52414296926492542154)) = box36647_8_gram288_run8 := by decide +kernel

private theorem box36647_8_gram288_run : box36647_8_gram287_left.bind (run row36647Orientation.signs 13 0x52414296926492542154429692a1425121a99154a961a9649564) = box36647_8_gram288_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x52414296926492542154429692a1425121a99154a961a9649564 box36647_8_gram288_run0_eq (box36647_8_gram288_run8_eq)

def box36647_8_gram288 : Tree 11 := .close 13 0x52414296926492542154429692a1425121a99154a961a9649564
private theorem box36647_8_gram288_checked : box36647_8_gram288.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram287_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram288_run (by decide +kernel)

private def box36647_8_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram287_right.bind (run row36647Orientation.signs 5 0x52646542425142a6a465))).map Grid.toRows)
private def box36647_8_gram289_run0 : Option (Grid 11) := box36647_8_gram289_run0Rows.map Grid.ofRows
private theorem box36647_8_gram289_run0_eq : (box36647_8_gram287_right.bind (run row36647Orientation.signs 5 0x52646542425142a6a465)) = box36647_8_gram289_run0 := by decide +kernel

private theorem box36647_8_gram289_run : box36647_8_gram287_right.bind (run row36647Orientation.signs 5 0x52646542425142a6a465) = box36647_8_gram289_run0 :=
  box36647_8_gram289_run0_eq

def box36647_8_gram289 : Tree 11 := .close 5 0x52646542425142a6a465
private theorem box36647_8_gram289_checked : box36647_8_gram289.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram287_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram289_run (by decide +kernel)

def box36647_8_gram287 : Tree 11 := .split 6 0x615221a66194915461529564 4 6 (-160217974637285) box36647_8_gram288 box36647_8_gram289
private theorem box36647_8_gram287_checked : box36647_8_gram287.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram285_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram287_run box36647_8_gram287_left_eq box36647_8_gram287_right_eq box36647_8_gram288_checked box36647_8_gram289_checked

def box36647_8_gram285 : Tree 11 := .split 2 0x21a5a265 4 5 (33989491680531) box36647_8_gram286 box36647_8_gram287
private theorem box36647_8_gram285_checked : box36647_8_gram285.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram284_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram285_run box36647_8_gram285_left_eq box36647_8_gram285_right_eq box36647_8_gram286_checked box36647_8_gram287_checked

private def box36647_8_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram284_right.bind (run row36647Orientation.signs 5 0x927621a5a26595647652))).map Grid.toRows)
private def box36647_8_gram290_run0 : Option (Grid 11) := box36647_8_gram290_run0Rows.map Grid.ofRows
private theorem box36647_8_gram290_run0_eq : (box36647_8_gram284_right.bind (run row36647Orientation.signs 5 0x927621a5a26595647652)) = box36647_8_gram290_run0 := by decide +kernel

private theorem box36647_8_gram290_run : box36647_8_gram284_right.bind (run row36647Orientation.signs 5 0x927621a5a26595647652) = box36647_8_gram290_run0 :=
  box36647_8_gram290_run0_eq

private def box36647_8_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram290_run0 0 0 4 5 (33989491680531) false).map Grid.toRows)
private def box36647_8_gram290_left : Option (Grid 11) := box36647_8_gram290_leftRows.map Grid.ofRows
private theorem box36647_8_gram290_left_eq : splitChild? row36647Orientation.signs box36647_8_gram290_run0 0 0 4 5 (33989491680531) false = box36647_8_gram290_left := by decide +kernel

private def box36647_8_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram290_run0 0 0 4 5 (33989491680531) true).map Grid.toRows)
private def box36647_8_gram290_right : Option (Grid 11) := box36647_8_gram290_rightRows.map Grid.ofRows
private theorem box36647_8_gram290_right_eq : splitChild? row36647Orientation.signs box36647_8_gram290_run0 0 0 4 5 (33989491680531) true = box36647_8_gram290_right := by decide +kernel

private def box36647_8_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram290_left.bind (run row36647Orientation.signs 8 0x508480548041502185a981a985a68694986495626452a961402142968694925491542154956264526152405150214296925421549562429621949264925491544251429621949254956242969254429692544251429692a19154a9649564a451))).map Grid.toRows)
private def box36647_8_gram291_run0 : Option (Grid 11) := box36647_8_gram291_run0Rows.map Grid.ofRows
private theorem box36647_8_gram291_run0_eq : (box36647_8_gram290_left.bind (run row36647Orientation.signs 8 0x508480548041502185a981a985a68694986495626452a961402142968694925491542154956264526152405150214296925421549562429621949264925491544251429621949254956242969254429692544251429692a19154a9649564a451)) = box36647_8_gram291_run0 := by decide +kernel

private def box36647_8_gram291_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram291_run0.bind (run row36647Orientation.signs 8 0x508480548041502185a981a985a68694986495626452a9614021429686949254915421549562645261524051502142969254215495624296219492649254915442514296219492549562429692544296))).map Grid.toRows)
private def box36647_8_gram291_run8 : Option (Grid 11) := box36647_8_gram291_run8Rows.map Grid.ofRows
private theorem box36647_8_gram291_run8_eq : (box36647_8_gram291_run0.bind (run row36647Orientation.signs 8 0x508480548041502185a981a985a68694986495626452a9614021429686949254915421549562645261524051502142969254215495624296219492649254915442514296219492549562429692544296)) = box36647_8_gram291_run8 := by decide +kernel

private def box36647_8_gram291_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram291_run8.bind (run row36647Orientation.signs 8 0x508480548041502185a981a985a68694986495626452a96140214296869492549154215495626452615240515021429692542154956242962194926492549154))).map Grid.toRows)
private def box36647_8_gram291_run16 : Option (Grid 11) := box36647_8_gram291_run16Rows.map Grid.ofRows
private theorem box36647_8_gram291_run16_eq : (box36647_8_gram291_run8.bind (run row36647Orientation.signs 8 0x508480548041502185a981a985a68694986495626452a96140214296869492549154215495626452615240515021429692542154956242962194926492549154)) = box36647_8_gram291_run16 := by decide +kernel

private def box36647_8_gram291_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram291_run16.bind (run row36647Orientation.signs 8 0x508480548041502185a981a985a68694986495626452a961402142968694925491542154956264526152405150214296))).map Grid.toRows)
private def box36647_8_gram291_run24 : Option (Grid 11) := box36647_8_gram291_run24Rows.map Grid.ofRows
private theorem box36647_8_gram291_run24_eq : (box36647_8_gram291_run16.bind (run row36647Orientation.signs 8 0x508480548041502185a981a985a68694986495626452a961402142968694925491542154956264526152405150214296)) = box36647_8_gram291_run24 := by decide +kernel

private def box36647_8_gram291_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram291_run24.bind (run row36647Orientation.signs 8 0x508480548041502185a981a985a68694986495626452a9614021429686949254))).map Grid.toRows)
private def box36647_8_gram291_run32 : Option (Grid 11) := box36647_8_gram291_run32Rows.map Grid.ofRows
private theorem box36647_8_gram291_run32_eq : (box36647_8_gram291_run24.bind (run row36647Orientation.signs 8 0x508480548041502185a981a985a68694986495626452a9614021429686949254)) = box36647_8_gram291_run32 := by decide +kernel

private def box36647_8_gram291_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram291_run32.bind (run row36647Orientation.signs 8 0x508480548041502185a981a985a68694))).map Grid.toRows)
private def box36647_8_gram291_run40 : Option (Grid 11) := box36647_8_gram291_run40Rows.map Grid.ofRows
private theorem box36647_8_gram291_run40_eq : (box36647_8_gram291_run32.bind (run row36647Orientation.signs 8 0x508480548041502185a981a985a68694)) = box36647_8_gram291_run40 := by decide +kernel

private theorem box36647_8_gram291_run : box36647_8_gram290_left.bind (run row36647Orientation.signs 48 0x508480548041502185a981a985a68694986495626452a961402142968694925491542154956264526152405150214296925421549562429621949264925491544251429621949254956242969254429692544251429692a19154a9649564a451) = box36647_8_gram291_run40 :=
  run_from_eq row36647Orientation.signs 8 40 0x508480548041502185a981a985a68694986495626452a961402142968694925491542154956264526152405150214296925421549562429621949264925491544251429621949254956242969254429692544251429692a19154a9649564a451 box36647_8_gram291_run0_eq (run_from_eq row36647Orientation.signs 8 32 0x508480548041502185a981a985a68694986495626452a9614021429686949254915421549562645261524051502142969254215495624296219492649254915442514296219492549562429692544296 box36647_8_gram291_run8_eq (run_from_eq row36647Orientation.signs 8 24 0x508480548041502185a981a985a68694986495626452a96140214296869492549154215495626452615240515021429692542154956242962194926492549154 box36647_8_gram291_run16_eq (run_from_eq row36647Orientation.signs 8 16 0x508480548041502185a981a985a68694986495626452a961402142968694925491542154956264526152405150214296 box36647_8_gram291_run24_eq (run_from_eq row36647Orientation.signs 8 8 0x508480548041502185a981a985a68694986495626452a9614021429686949254 box36647_8_gram291_run32_eq (box36647_8_gram291_run40_eq)))))

def box36647_8_gram291 : Tree 11 := .close 48 0x508480548041502185a981a985a68694986495626452a961402142968694925491542154956264526152405150214296925421549562429621949264925491544251429621949254956242969254429692544251429692a19154a9649564a451
private theorem box36647_8_gram291_checked : box36647_8_gram291.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram290_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram291_run (by decide +kernel)

private def box36647_8_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram290_right.bind (run row36647Orientation.signs 8 0x5241429692642154425142962194926492544296925442969251956491544251))).map Grid.toRows)
private def box36647_8_gram292_run0 : Option (Grid 11) := box36647_8_gram292_run0Rows.map Grid.ofRows
private theorem box36647_8_gram292_run0_eq : (box36647_8_gram290_right.bind (run row36647Orientation.signs 8 0x5241429692642154425142962194926492544296925442969251956491544251)) = box36647_8_gram292_run0 := by decide +kernel

private def box36647_8_gram292_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram292_run0.bind (run row36647Orientation.signs 8 0x52414296926421544251429621949264))).map Grid.toRows)
private def box36647_8_gram292_run8 : Option (Grid 11) := box36647_8_gram292_run8Rows.map Grid.ofRows
private theorem box36647_8_gram292_run8_eq : (box36647_8_gram292_run0.bind (run row36647Orientation.signs 8 0x52414296926421544251429621949264)) = box36647_8_gram292_run8 := by decide +kernel

private theorem box36647_8_gram292_run : box36647_8_gram290_right.bind (run row36647Orientation.signs 16 0x5241429692642154425142962194926492544296925442969251956491544251) = box36647_8_gram292_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x5241429692642154425142962194926492544296925442969251956491544251 box36647_8_gram292_run0_eq (box36647_8_gram292_run8_eq)

def box36647_8_gram292 : Tree 11 := .close 16 0x5241429692642154425142962194926492544296925442969251956491544251
private theorem box36647_8_gram292_checked : box36647_8_gram292.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram290_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram292_run (by decide +kernel)

def box36647_8_gram290 : Tree 11 := .split 5 0x927621a5a26595647652 4 5 (33989491680531) box36647_8_gram291 box36647_8_gram292
private theorem box36647_8_gram290_checked : box36647_8_gram290.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram284_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram290_run box36647_8_gram290_left_eq box36647_8_gram290_right_eq box36647_8_gram291_checked box36647_8_gram292_checked

def box36647_8_gram284 : Tree 11 := .split 0 0x0 5 6 (172840822932959) box36647_8_gram285 box36647_8_gram290
private theorem box36647_8_gram284_checked : box36647_8_gram284.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram266_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram284_run box36647_8_gram284_left_eq box36647_8_gram284_right_eq box36647_8_gram285_checked box36647_8_gram290_checked

def box36647_8_gram266 : Tree 11 := .split 0 0x0 4 6 (-172840822932960) box36647_8_gram267 box36647_8_gram284
theorem box36647_8_gram266_checked : box36647_8_gram266.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram206_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram266_run box36647_8_gram266_left_eq box36647_8_gram266_right_eq box36647_8_gram267_checked box36647_8_gram284_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
