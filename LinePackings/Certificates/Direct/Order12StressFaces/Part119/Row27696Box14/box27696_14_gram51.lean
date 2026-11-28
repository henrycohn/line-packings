module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box14.Bounds

/-! # Gram checks for row 27696 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27696_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram50_left.bind (run row27696Orientation.signs 9 0x75ba82baa2b7b296b5769276a8b742b797b6))).map Grid.toRows)
private def box27696_14_gram51_run0 : Option (Grid 12) := box27696_14_gram51_run0Rows.map Grid.ofRows
private theorem box27696_14_gram51_run0_eq : (box27696_14_gram50_left.bind (run row27696Orientation.signs 9 0x75ba82baa2b7b296b5769276a8b742b797b6)) = box27696_14_gram51_run0 := by decide +kernel

private theorem box27696_14_gram51_run : box27696_14_gram50_left.bind (run row27696Orientation.signs 9 0x75ba82baa2b7b296b5769276a8b742b797b6) = box27696_14_gram51_run0 :=
  box27696_14_gram51_run0_eq

private def box27696_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram51_run0 0 0 6 7 (70676858697793) false).map Grid.toRows)
private def box27696_14_gram51_left : Option (Grid 12) := box27696_14_gram51_leftRows.map Grid.ofRows
private theorem box27696_14_gram51_left_eq : splitChild? row27696Orientation.signs box27696_14_gram51_run0 0 0 6 7 (70676858697793) false = box27696_14_gram51_left := by decide +kernel

private def box27696_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram51_run0 0 0 6 7 (70676858697793) true).map Grid.toRows)
private def box27696_14_gram51_right : Option (Grid 12) := box27696_14_gram51_rightRows.map Grid.ofRows
private theorem box27696_14_gram51_right_eq : splitChild? row27696Orientation.signs box27696_14_gram51_run0 0 0 6 7 (70676858697793) true = box27696_14_gram51_right := by decide +kernel

private def box27696_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram51_left.bind (run row27696Orientation.signs 31 0x91a5a19391a5a19391a5a3959853a9b285ba75baa28795b6a386a1869876b576b376927673856185b375a4b285ba75baa6b786b782b7429797b6b576b276))).map Grid.toRows)
private def box27696_14_gram52_run0 : Option (Grid 12) := box27696_14_gram52_run0Rows.map Grid.ofRows
private theorem box27696_14_gram52_run0_eq : (box27696_14_gram51_left.bind (run row27696Orientation.signs 31 0x91a5a19391a5a19391a5a3959853a9b285ba75baa28795b6a386a1869876b576b376927673856185b375a4b285ba75baa6b786b782b7429797b6b576b276)) = box27696_14_gram52_run0 := by decide +kernel

private theorem box27696_14_gram52_run : box27696_14_gram51_left.bind (run row27696Orientation.signs 31 0x91a5a19391a5a19391a5a3959853a9b285ba75baa28795b6a386a1869876b576b376927673856185b375a4b285ba75baa6b786b782b7429797b6b576b276) = box27696_14_gram52_run0 :=
  box27696_14_gram52_run0_eq

private def box27696_14_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram52_run0 0 0 7 11 (-103442195046805) false).map Grid.toRows)
private def box27696_14_gram52_left : Option (Grid 12) := box27696_14_gram52_leftRows.map Grid.ofRows
private theorem box27696_14_gram52_left_eq : splitChild? row27696Orientation.signs box27696_14_gram52_run0 0 0 7 11 (-103442195046805) false = box27696_14_gram52_left := by decide +kernel

private def box27696_14_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram52_run0 0 0 7 11 (-103442195046805) true).map Grid.toRows)
private def box27696_14_gram52_right : Option (Grid 12) := box27696_14_gram52_rightRows.map Grid.ofRows
private theorem box27696_14_gram52_right_eq : splitChild? row27696Orientation.signs box27696_14_gram52_run0 0 0 7 11 (-103442195046805) true = box27696_14_gram52_right := by decide +kernel

private def box27696_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram52_left.bind (run row27696Orientation.signs 32 0x704370324351705140515431503140315021213075ba53a932a9a3b873b8b3a832a8549884a743a7a497b387a387b596a9869786958671869876a395739561857194957385639853975375ba63b985a953a932a9a3b873b8b3a8a8b7a6b786b7a4b797b695b6b576))).map Grid.toRows)
private def box27696_14_gram53_run0 : Option (Grid 12) := box27696_14_gram53_run0Rows.map Grid.ofRows
private theorem box27696_14_gram53_run0_eq : (box27696_14_gram52_left.bind (run row27696Orientation.signs 32 0x704370324351705140515431503140315021213075ba53a932a9a3b873b8b3a832a8549884a743a7a497b387a387b596a9869786958671869876a395739561857194957385639853975375ba63b985a953a932a9a3b873b8b3a8a8b7a6b786b7a4b797b695b6b576)) = box27696_14_gram53_run0 := by decide +kernel

private def box27696_14_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram53_run0.bind (run row27696Orientation.signs 20 0x704370324351705140515431503140315021213075ba53a932a9a3b873b8b3a832a8549884a743a7))).map Grid.toRows)
private def box27696_14_gram53_run32 : Option (Grid 12) := box27696_14_gram53_run32Rows.map Grid.ofRows
private theorem box27696_14_gram53_run32_eq : (box27696_14_gram53_run0.bind (run row27696Orientation.signs 20 0x704370324351705140515431503140315021213075ba53a932a9a3b873b8b3a832a8549884a743a7)) = box27696_14_gram53_run32 := by decide +kernel

private theorem box27696_14_gram53_run : box27696_14_gram52_left.bind (run row27696Orientation.signs 52 0x704370324351705140515431503140315021213075ba53a932a9a3b873b8b3a832a8549884a743a7a497b387a387b596a9869786958671869876a395739561857194957385639853975375ba63b985a953a932a9a3b873b8b3a8a8b7a6b786b7a4b797b695b6b576) = box27696_14_gram53_run32 :=
  run_from_eq row27696Orientation.signs 32 20 0x704370324351705140515431503140315021213075ba53a932a9a3b873b8b3a832a8549884a743a7a497b387a387b596a9869786958671869876a395739561857194957385639853975375ba63b985a953a932a9a3b873b8b3a8a8b7a6b786b7a4b797b695b6b576 box27696_14_gram53_run0_eq (box27696_14_gram53_run32_eq)

def box27696_14_gram53 : Tree 12 := .close 52 0x704370324351705140515431503140315021213075ba53a932a9a3b873b8b3a832a8549884a743a7a497b387a387b596a9869786958671869876a395739561857194957385639853975375ba63b985a953a932a9a3b873b8b3a8a8b7a6b786b7a4b797b695b6b576
private theorem box27696_14_gram53_checked : box27696_14_gram53.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram52_left = true :=
  Tree.checkToFrom_close_eq box27696_14_gram53_run (by decide +kernel)

private def box27696_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram52_right.bind (run row27696Orientation.signs 32 0x854185a9549884a781969586a48664856185819491846184856381639853548185a953a9649884a7a497a9b697869586a386987691a563856185a19385639853a9b285ba63b953a9a3b8b3a8a8b7a6b786b7a4b795b6b576b27691a5a193))).map Grid.toRows)
private def box27696_14_gram54_run0 : Option (Grid 12) := box27696_14_gram54_run0Rows.map Grid.ofRows
private theorem box27696_14_gram54_run0_eq : (box27696_14_gram52_right.bind (run row27696Orientation.signs 32 0x854185a9549884a781969586a48664856185819491846184856381639853548185a953a9649884a7a497a9b697869586a386987691a563856185a19385639853a9b285ba63b953a9a3b8b3a8a8b7a6b786b7a4b795b6b576b27691a5a193)) = box27696_14_gram54_run0 := by decide +kernel

private def box27696_14_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram54_run0.bind (run row27696Orientation.signs 15 0x854185a9549884a781969586a48664856185819491846184856381639853))).map Grid.toRows)
private def box27696_14_gram54_run32 : Option (Grid 12) := box27696_14_gram54_run32Rows.map Grid.ofRows
private theorem box27696_14_gram54_run32_eq : (box27696_14_gram54_run0.bind (run row27696Orientation.signs 15 0x854185a9549884a781969586a48664856185819491846184856381639853)) = box27696_14_gram54_run32 := by decide +kernel

private theorem box27696_14_gram54_run : box27696_14_gram52_right.bind (run row27696Orientation.signs 47 0x854185a9549884a781969586a48664856185819491846184856381639853548185a953a9649884a7a497a9b697869586a386987691a563856185a19385639853a9b285ba63b953a9a3b8b3a8a8b7a6b786b7a4b795b6b576b27691a5a193) = box27696_14_gram54_run32 :=
  run_from_eq row27696Orientation.signs 32 15 0x854185a9549884a781969586a48664856185819491846184856381639853548185a953a9649884a7a497a9b697869586a386987691a563856185a19385639853a9b285ba63b953a9a3b8b3a8a8b7a6b786b7a4b795b6b576b27691a5a193 box27696_14_gram54_run0_eq (box27696_14_gram54_run32_eq)

def box27696_14_gram54 : Tree 12 := .close 47 0x854185a9549884a781969586a48664856185819491846184856381639853548185a953a9649884a7a497a9b697869586a386987691a563856185a19385639853a9b285ba63b953a9a3b8b3a8a8b7a6b786b7a4b795b6b576b27691a5a193
private theorem box27696_14_gram54_checked : box27696_14_gram54.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram52_right = true :=
  Tree.checkToFrom_close_eq box27696_14_gram54_run (by decide +kernel)

def box27696_14_gram52 : Tree 12 := .split 31 0x91a5a19391a5a19391a5a3959853a9b285ba75baa28795b6a386a1869876b576b376927673856185b375a4b285ba75baa6b786b782b7429797b6b576b276 7 11 (-103442195046805) box27696_14_gram53 box27696_14_gram54
private theorem box27696_14_gram52_checked : box27696_14_gram52.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram51_left = true :=
  Tree.checkToFrom_split_eq box27696_14_gram52_run box27696_14_gram52_left_eq box27696_14_gram52_right_eq box27696_14_gram53_checked box27696_14_gram54_checked

private def box27696_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram51_right.bind (run row27696Orientation.signs 30 0x75ba95b6b57691a5a3956185a1b2213085ba75ba32a995b6b576b176a395a9b275baa287a3867386b576927675baa6b786b764b782b797b6b576b276))).map Grid.toRows)
private def box27696_14_gram55_run0 : Option (Grid 12) := box27696_14_gram55_run0Rows.map Grid.ofRows
private theorem box27696_14_gram55_run0_eq : (box27696_14_gram51_right.bind (run row27696Orientation.signs 30 0x75ba95b6b57691a5a3956185a1b2213085ba75ba32a995b6b576b176a395a9b275baa287a3867386b576927675baa6b786b764b782b797b6b576b276)) = box27696_14_gram55_run0 := by decide +kernel

private theorem box27696_14_gram55_run : box27696_14_gram51_right.bind (run row27696Orientation.signs 30 0x75ba95b6b57691a5a3956185a1b2213085ba75ba32a995b6b576b176a395a9b275baa287a3867386b576927675baa6b786b764b782b797b6b576b276) = box27696_14_gram55_run0 :=
  box27696_14_gram55_run0_eq

private def box27696_14_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram55_run0 0 0 7 11 (-103442195046805) false).map Grid.toRows)
private def box27696_14_gram55_left : Option (Grid 12) := box27696_14_gram55_leftRows.map Grid.ofRows
private theorem box27696_14_gram55_left_eq : splitChild? row27696Orientation.signs box27696_14_gram55_run0 0 0 7 11 (-103442195046805) false = box27696_14_gram55_left := by decide +kernel

private def box27696_14_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram55_run0 0 0 7 11 (-103442195046805) true).map Grid.toRows)
private def box27696_14_gram55_right : Option (Grid 12) := box27696_14_gram55_rightRows.map Grid.ofRows
private theorem box27696_14_gram55_right_eq : splitChild? row27696Orientation.signs box27696_14_gram55_run0 0 0 7 11 (-103442195046805) true = box27696_14_gram55_right := by decide +kernel

private def box27696_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram55_left.bind (run row27696Orientation.signs 32 0x319691a5a985a1856375a175617571949174957385637563816398539753915371625321213075ba85a963a932a973b8b3a832a8b397a287528795b6b596a3869876b5769276a395957385639853a9b275ba63b963a9a3b873b8b3a8a8b7a6b786b782b7b39797b695b6b576b276a395))).map Grid.toRows)
private def box27696_14_gram56_run0 : Option (Grid 12) := box27696_14_gram56_run0Rows.map Grid.ofRows
private theorem box27696_14_gram56_run0_eq : (box27696_14_gram55_left.bind (run row27696Orientation.signs 32 0x319691a5a985a1856375a175617571949174957385637563816398539753915371625321213075ba85a963a932a973b8b3a832a8b397a287528795b6b596a3869876b5769276a395957385639853a9b275ba63b963a9a3b873b8b3a8a8b7a6b786b782b7b39797b695b6b576b276a395)) = box27696_14_gram56_run0 := by decide +kernel

private def box27696_14_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram56_run0.bind (run row27696Orientation.signs 24 0x319691a5a985a1856375a175617571949174957385637563816398539753915371625321213075ba85a963a932a973b8))).map Grid.toRows)
private def box27696_14_gram56_run32 : Option (Grid 12) := box27696_14_gram56_run32Rows.map Grid.ofRows
private theorem box27696_14_gram56_run32_eq : (box27696_14_gram56_run0.bind (run row27696Orientation.signs 24 0x319691a5a985a1856375a175617571949174957385637563816398539753915371625321213075ba85a963a932a973b8)) = box27696_14_gram56_run32 := by decide +kernel

private theorem box27696_14_gram56_run : box27696_14_gram55_left.bind (run row27696Orientation.signs 56 0x319691a5a985a1856375a175617571949174957385637563816398539753915371625321213075ba85a963a932a973b8b3a832a8b397a287528795b6b596a3869876b5769276a395957385639853a9b275ba63b963a9a3b873b8b3a8a8b7a6b786b782b7b39797b695b6b576b276a395) = box27696_14_gram56_run32 :=
  run_from_eq row27696Orientation.signs 32 24 0x319691a5a985a1856375a175617571949174957385637563816398539753915371625321213075ba85a963a932a973b8b3a832a8b397a287528795b6b596a3869876b5769276a395957385639853a9b275ba63b963a9a3b873b8b3a8a8b7a6b786b782b7b39797b695b6b576b276a395 box27696_14_gram56_run0_eq (box27696_14_gram56_run32_eq)

def box27696_14_gram56 : Tree 12 := .close 56 0x319691a5a985a1856375a175617571949174957385637563816398539753915371625321213075ba85a963a932a973b8b3a832a8b397a287528795b6b596a3869876b5769276a395957385639853a9b275ba63b963a9a3b873b8b3a8a8b7a6b786b782b7b39797b695b6b576b276a395
private theorem box27696_14_gram56_checked : box27696_14_gram56.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram55_left = true :=
  Tree.checkToFrom_close_eq box27696_14_gram56_run (by decide +kernel)

private def box27696_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram55_right.bind (run row27696Orientation.signs 32 0x5241543152314231532143212130321032a9549884a743a7a4975287a9869586a38642762176a395439597856385618581947194617495a38563816398539753a65371625481213075ba85a963a953a932a973b8b3a832a8649884a7a49797869586a486a386b57691a5a39563856185a193856381639853a9b2b3a275ba85a963a953a932a9a28795b6a3869876b576927691a5a39563856185a19385639853a9b2a1b2213085ba75ba63a953a932a9a8b7a6b786b7a4b782b7649797b695b6b576b276b17691a5a395a193716221303210))).map Grid.toRows)
private def box27696_14_gram57_run0 : Option (Grid 12) := box27696_14_gram57_run0Rows.map Grid.ofRows
private theorem box27696_14_gram57_run0_eq : (box27696_14_gram55_right.bind (run row27696Orientation.signs 32 0x5241543152314231532143212130321032a9549884a743a7a4975287a9869586a38642762176a395439597856385618581947194617495a38563816398539753a65371625481213075ba85a963a953a932a973b8b3a832a8649884a7a49797869586a486a386b57691a5a39563856185a193856381639853a9b2b3a275ba85a963a953a932a9a28795b6a3869876b576927691a5a39563856185a19385639853a9b2a1b2213085ba75ba63a953a932a9a8b7a6b786b7a4b782b7649797b695b6b576b276b17691a5a395a193716221303210)) = box27696_14_gram57_run0 := by decide +kernel

private def box27696_14_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram57_run0.bind (run row27696Orientation.signs 32 0x5241543152314231532143212130321032a9549884a743a7a4975287a9869586a38642762176a395439597856385618581947194617495a38563816398539753a65371625481213075ba85a963a953a932a973b8b3a832a8649884a7a49797869586a486a386b57691a5a39563856185a193856381639853a9b2b3a275ba85a963a953a932a9a28795b6a3869876b5769276))).map Grid.toRows)
private def box27696_14_gram57_run32 : Option (Grid 12) := box27696_14_gram57_run32Rows.map Grid.ofRows
private theorem box27696_14_gram57_run32_eq : (box27696_14_gram57_run0.bind (run row27696Orientation.signs 32 0x5241543152314231532143212130321032a9549884a743a7a4975287a9869586a38642762176a395439597856385618581947194617495a38563816398539753a65371625481213075ba85a963a953a932a973b8b3a832a8649884a7a49797869586a486a386b57691a5a39563856185a193856381639853a9b2b3a275ba85a963a953a932a9a28795b6a3869876b5769276)) = box27696_14_gram57_run32 := by decide +kernel

private def box27696_14_gram57_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram57_run32.bind (run row27696Orientation.signs 32 0x5241543152314231532143212130321032a9549884a743a7a4975287a9869586a38642762176a395439597856385618581947194617495a38563816398539753a65371625481213075ba85a963a953a932a9))).map Grid.toRows)
private def box27696_14_gram57_run64 : Option (Grid 12) := box27696_14_gram57_run64Rows.map Grid.ofRows
private theorem box27696_14_gram57_run64_eq : (box27696_14_gram57_run32.bind (run row27696Orientation.signs 32 0x5241543152314231532143212130321032a9549884a743a7a4975287a9869586a38642762176a395439597856385618581947194617495a38563816398539753a65371625481213075ba85a963a953a932a9)) = box27696_14_gram57_run64 := by decide +kernel

private def box27696_14_gram57_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram57_run64.bind (run row27696Orientation.signs 9 0x5241543152314231532143212130321032a9))).map Grid.toRows)
private def box27696_14_gram57_run96 : Option (Grid 12) := box27696_14_gram57_run96Rows.map Grid.ofRows
private theorem box27696_14_gram57_run96_eq : (box27696_14_gram57_run64.bind (run row27696Orientation.signs 9 0x5241543152314231532143212130321032a9)) = box27696_14_gram57_run96 := by decide +kernel

private theorem box27696_14_gram57_run : box27696_14_gram55_right.bind (run row27696Orientation.signs 105 0x5241543152314231532143212130321032a9549884a743a7a4975287a9869586a38642762176a395439597856385618581947194617495a38563816398539753a65371625481213075ba85a963a953a932a973b8b3a832a8649884a7a49797869586a486a386b57691a5a39563856185a193856381639853a9b2b3a275ba85a963a953a932a9a28795b6a3869876b576927691a5a39563856185a19385639853a9b2a1b2213085ba75ba63a953a932a9a8b7a6b786b7a4b782b7649797b695b6b576b276b17691a5a395a193716221303210) = box27696_14_gram57_run96 :=
  run_from_eq row27696Orientation.signs 32 73 0x5241543152314231532143212130321032a9549884a743a7a4975287a9869586a38642762176a395439597856385618581947194617495a38563816398539753a65371625481213075ba85a963a953a932a973b8b3a832a8649884a7a49797869586a486a386b57691a5a39563856185a193856381639853a9b2b3a275ba85a963a953a932a9a28795b6a3869876b576927691a5a39563856185a19385639853a9b2a1b2213085ba75ba63a953a932a9a8b7a6b786b7a4b782b7649797b695b6b576b276b17691a5a395a193716221303210 box27696_14_gram57_run0_eq (run_from_eq row27696Orientation.signs 32 41 0x5241543152314231532143212130321032a9549884a743a7a4975287a9869586a38642762176a395439597856385618581947194617495a38563816398539753a65371625481213075ba85a963a953a932a973b8b3a832a8649884a7a49797869586a486a386b57691a5a39563856185a193856381639853a9b2b3a275ba85a963a953a932a9a28795b6a3869876b5769276 box27696_14_gram57_run32_eq (run_from_eq row27696Orientation.signs 32 9 0x5241543152314231532143212130321032a9549884a743a7a4975287a9869586a38642762176a395439597856385618581947194617495a38563816398539753a65371625481213075ba85a963a953a932a9 box27696_14_gram57_run64_eq (box27696_14_gram57_run96_eq)))

def box27696_14_gram57 : Tree 12 := .close 105 0x5241543152314231532143212130321032a9549884a743a7a4975287a9869586a38642762176a395439597856385618581947194617495a38563816398539753a65371625481213075ba85a963a953a932a973b8b3a832a8649884a7a49797869586a486a386b57691a5a39563856185a193856381639853a9b2b3a275ba85a963a953a932a9a28795b6a3869876b576927691a5a39563856185a19385639853a9b2a1b2213085ba75ba63a953a932a9a8b7a6b786b7a4b782b7649797b695b6b576b276b17691a5a395a193716221303210
private theorem box27696_14_gram57_checked : box27696_14_gram57.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram55_right = true :=
  Tree.checkToFrom_close_eq box27696_14_gram57_run (by decide +kernel)

def box27696_14_gram55 : Tree 12 := .split 30 0x75ba95b6b57691a5a3956185a1b2213085ba75ba32a995b6b576b176a395a9b275baa287a3867386b576927675baa6b786b764b782b797b6b576b276 7 11 (-103442195046805) box27696_14_gram56 box27696_14_gram57
private theorem box27696_14_gram55_checked : box27696_14_gram55.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram51_right = true :=
  Tree.checkToFrom_split_eq box27696_14_gram55_run box27696_14_gram55_left_eq box27696_14_gram55_right_eq box27696_14_gram56_checked box27696_14_gram57_checked

def box27696_14_gram51 : Tree 12 := .split 9 0x75ba82baa2b7b296b5769276a8b742b797b6 6 7 (70676858697793) box27696_14_gram52 box27696_14_gram55
theorem box27696_14_gram51_checked : box27696_14_gram51.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram50_left = true :=
  Tree.checkToFrom_split_eq box27696_14_gram51_run box27696_14_gram51_left_eq box27696_14_gram51_right_eq box27696_14_gram52_checked box27696_14_gram55_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
