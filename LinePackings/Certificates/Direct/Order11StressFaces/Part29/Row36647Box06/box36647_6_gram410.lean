module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.Bounds

/-! # Gram checks for row 36647 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_6_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram388_right.bind (run row36647Orientation.signs 3 0x9154a4517451))).map Grid.toRows)
private def box36647_6_gram410_run0 : Option (Grid 11) := box36647_6_gram410_run0Rows.map Grid.ofRows
private theorem box36647_6_gram410_run0_eq : (box36647_6_gram388_right.bind (run row36647Orientation.signs 3 0x9154a4517451)) = box36647_6_gram410_run0 := by decide +kernel

private theorem box36647_6_gram410_run : box36647_6_gram388_right.bind (run row36647Orientation.signs 3 0x9154a4517451) = box36647_6_gram410_run0 :=
  box36647_6_gram410_run0_eq

private def box36647_6_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram410_run0 0 0 5 6 (70029626330934) false).map Grid.toRows)
private def box36647_6_gram410_left : Option (Grid 11) := box36647_6_gram410_leftRows.map Grid.ofRows
private theorem box36647_6_gram410_left_eq : splitChild? row36647Orientation.signs box36647_6_gram410_run0 0 0 5 6 (70029626330934) false = box36647_6_gram410_left := by decide +kernel

private def box36647_6_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram410_run0 0 0 5 6 (70029626330934) true).map Grid.toRows)
private def box36647_6_gram410_right : Option (Grid 11) := box36647_6_gram410_rightRows.map Grid.ofRows
private theorem box36647_6_gram410_right_eq : splitChild? row36647Orientation.signs box36647_6_gram410_run0 0 0 5 6 (70029626330934) true = box36647_6_gram410_right := by decide +kernel

private def box36647_6_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram410_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_6_gram411_run0 : Option (Grid 11) := box36647_6_gram411_run0Rows.map Grid.ofRows
private theorem box36647_6_gram411_run0_eq : (box36647_6_gram410_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_6_gram411_run0 := by decide +kernel

private theorem box36647_6_gram411_run : box36647_6_gram410_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_6_gram411_run0 :=
  box36647_6_gram411_run0_eq

private def box36647_6_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram411_run0 0 0 4 6 (-171787356780043) false).map Grid.toRows)
private def box36647_6_gram411_left : Option (Grid 11) := box36647_6_gram411_leftRows.map Grid.ofRows
private theorem box36647_6_gram411_left_eq : splitChild? row36647Orientation.signs box36647_6_gram411_run0 0 0 4 6 (-171787356780043) false = box36647_6_gram411_left := by decide +kernel

private def box36647_6_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram411_run0 0 0 4 6 (-171787356780043) true).map Grid.toRows)
private def box36647_6_gram411_right : Option (Grid 11) := box36647_6_gram411_rightRows.map Grid.ofRows
private theorem box36647_6_gram411_right_eq : splitChild? row36647Orientation.signs box36647_6_gram411_run0 0 0 4 6 (-171787356780043) true = box36647_6_gram411_right := by decide +kernel

private def box36647_6_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram411_left.bind (run row36647Orientation.signs 8 0x615221a6615221a6615221a6615221a66184615281a921a992a6a964986482a6a4968694))).map Grid.toRows)
private def box36647_6_gram412_run0 : Option (Grid 11) := box36647_6_gram412_run0Rows.map Grid.ofRows
private theorem box36647_6_gram412_run0_eq : (box36647_6_gram411_left.bind (run row36647Orientation.signs 8 0x615221a6615221a6615221a6615221a66184615281a921a992a6a964986482a6a4968694)) = box36647_6_gram412_run0 := by decide +kernel

private def box36647_6_gram412_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram412_run0.bind (run row36647Orientation.signs 8 0x615221a6615221a6615221a6615221a661846152))).map Grid.toRows)
private def box36647_6_gram412_run8 : Option (Grid 11) := box36647_6_gram412_run8Rows.map Grid.ofRows
private theorem box36647_6_gram412_run8_eq : (box36647_6_gram412_run0.bind (run row36647Orientation.signs 8 0x615221a6615221a6615221a6615221a661846152)) = box36647_6_gram412_run8 := by decide +kernel

private def box36647_6_gram412_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram412_run8.bind (run row36647Orientation.signs 2 0x615221a6))).map Grid.toRows)
private def box36647_6_gram412_run16 : Option (Grid 11) := box36647_6_gram412_run16Rows.map Grid.ofRows
private theorem box36647_6_gram412_run16_eq : (box36647_6_gram412_run8.bind (run row36647Orientation.signs 2 0x615221a6)) = box36647_6_gram412_run16 := by decide +kernel

private theorem box36647_6_gram412_run : box36647_6_gram411_left.bind (run row36647Orientation.signs 18 0x615221a6615221a6615221a6615221a66184615281a921a992a6a964986482a6a4968694) = box36647_6_gram412_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x615221a6615221a6615221a6615221a66184615281a921a992a6a964986482a6a4968694 box36647_6_gram412_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x615221a6615221a6615221a6615221a661846152 box36647_6_gram412_run8_eq (box36647_6_gram412_run16_eq))

private def box36647_6_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram412_run16 0 0 4 5 (133628207861626) false).map Grid.toRows)
private def box36647_6_gram412_left : Option (Grid 11) := box36647_6_gram412_leftRows.map Grid.ofRows
private theorem box36647_6_gram412_left_eq : splitChild? row36647Orientation.signs box36647_6_gram412_run16 0 0 4 5 (133628207861626) false = box36647_6_gram412_left := by decide +kernel

private def box36647_6_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram412_run16 0 0 4 5 (133628207861626) true).map Grid.toRows)
private def box36647_6_gram412_right : Option (Grid 11) := box36647_6_gram412_rightRows.map Grid.ofRows
private theorem box36647_6_gram412_right_eq : splitChild? row36647Orientation.signs box36647_6_gram412_run16 0 0 4 5 (133628207861626) true = box36647_6_gram412_right := by decide +kernel

private def box36647_6_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram412_left.bind (run row36647Orientation.signs 8 0x6154a961618481a9a961618481a9a961618482546152425181a92154a961425121a6618481a942a6a96491547154a451))).map Grid.toRows)
private def box36647_6_gram413_run0 : Option (Grid 11) := box36647_6_gram413_run0Rows.map Grid.ofRows
private theorem box36647_6_gram413_run0_eq : (box36647_6_gram412_left.bind (run row36647Orientation.signs 8 0x6154a961618481a9a961618481a9a961618482546152425181a92154a961425121a6618481a942a6a96491547154a451)) = box36647_6_gram413_run0 := by decide +kernel

private def box36647_6_gram413_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram413_run0.bind (run row36647Orientation.signs 8 0x6154a961618481a9a961618481a9a961618482546152425181a92154a9614251))).map Grid.toRows)
private def box36647_6_gram413_run8 : Option (Grid 11) := box36647_6_gram413_run8Rows.map Grid.ofRows
private theorem box36647_6_gram413_run8_eq : (box36647_6_gram413_run0.bind (run row36647Orientation.signs 8 0x6154a961618481a9a961618481a9a961618482546152425181a92154a9614251)) = box36647_6_gram413_run8 := by decide +kernel

private def box36647_6_gram413_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram413_run8.bind (run row36647Orientation.signs 8 0x6154a961618481a9a961618481a9a961))).map Grid.toRows)
private def box36647_6_gram413_run16 : Option (Grid 11) := box36647_6_gram413_run16Rows.map Grid.ofRows
private theorem box36647_6_gram413_run16_eq : (box36647_6_gram413_run8.bind (run row36647Orientation.signs 8 0x6154a961618481a9a961618481a9a961)) = box36647_6_gram413_run16 := by decide +kernel

private theorem box36647_6_gram413_run : box36647_6_gram412_left.bind (run row36647Orientation.signs 24 0x6154a961618481a9a961618481a9a961618482546152425181a92154a961425121a6618481a942a6a96491547154a451) = box36647_6_gram413_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x6154a961618481a9a961618481a9a961618482546152425181a92154a961425121a6618481a942a6a96491547154a451 box36647_6_gram413_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x6154a961618481a9a961618481a9a961618482546152425181a92154a9614251 box36647_6_gram413_run8_eq (box36647_6_gram413_run16_eq))

private def box36647_6_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram413_run16 0 0 5 6 (57309910024795) false).map Grid.toRows)
private def box36647_6_gram413_left : Option (Grid 11) := box36647_6_gram413_leftRows.map Grid.ofRows
private theorem box36647_6_gram413_left_eq : splitChild? row36647Orientation.signs box36647_6_gram413_run16 0 0 5 6 (57309910024795) false = box36647_6_gram413_left := by decide +kernel

private def box36647_6_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram413_run16 0 0 5 6 (57309910024795) true).map Grid.toRows)
private def box36647_6_gram413_right : Option (Grid 11) := box36647_6_gram413_rightRows.map Grid.ofRows
private theorem box36647_6_gram413_right_eq : splitChild? row36647Orientation.signs box36647_6_gram413_run16 0 0 5 6 (57309910024795) true = box36647_6_gram413_right := by decide +kernel

private def box36647_6_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram413_left.bind (run row36647Orientation.signs 8 0x8073874280427042405182a992a6749298425042a9614051502182a992a6a265426521656154))).map Grid.toRows)
private def box36647_6_gram414_run0 : Option (Grid 11) := box36647_6_gram414_run0Rows.map Grid.ofRows
private theorem box36647_6_gram414_run0_eq : (box36647_6_gram413_left.bind (run row36647Orientation.signs 8 0x8073874280427042405182a992a6749298425042a9614051502182a992a6a265426521656154)) = box36647_6_gram414_run0 := by decide +kernel

private def box36647_6_gram414_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram414_run0.bind (run row36647Orientation.signs 8 0x8073874280427042405182a992a6749298425042a961))).map Grid.toRows)
private def box36647_6_gram414_run8 : Option (Grid 11) := box36647_6_gram414_run8Rows.map Grid.ofRows
private theorem box36647_6_gram414_run8_eq : (box36647_6_gram414_run0.bind (run row36647Orientation.signs 8 0x8073874280427042405182a992a6749298425042a961)) = box36647_6_gram414_run8 := by decide +kernel

private def box36647_6_gram414_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram414_run8.bind (run row36647Orientation.signs 3 0x807387428042))).map Grid.toRows)
private def box36647_6_gram414_run16 : Option (Grid 11) := box36647_6_gram414_run16Rows.map Grid.ofRows
private theorem box36647_6_gram414_run16_eq : (box36647_6_gram414_run8.bind (run row36647Orientation.signs 3 0x807387428042)) = box36647_6_gram414_run16 := by decide +kernel

private theorem box36647_6_gram414_run : box36647_6_gram413_left.bind (run row36647Orientation.signs 19 0x8073874280427042405182a992a6749298425042a9614051502182a992a6a265426521656154) = box36647_6_gram414_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x8073874280427042405182a992a6749298425042a9614051502182a992a6a265426521656154 box36647_6_gram414_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x8073874280427042405182a992a6749298425042a961 box36647_6_gram414_run8_eq (box36647_6_gram414_run16_eq))

def box36647_6_gram414 : Tree 11 := .close 19 0x8073874280427042405182a992a6749298425042a9614051502182a992a6a265426521656154
private theorem box36647_6_gram414_checked : box36647_6_gram414.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram413_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram414_run (by decide +kernel)

private def box36647_6_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram413_right.bind (run row36647Orientation.signs 8 0x43924382937232404382437274513270712082a972a570838792984280427042a791a961405182a992a6806592a491546052984295425042a96195614051854182a981a995a692a642659154a9619561502142a6a465a2652165986486549154615461529561))).map Grid.toRows)
private def box36647_6_gram415_run0 : Option (Grid 11) := box36647_6_gram415_run0Rows.map Grid.ofRows
private theorem box36647_6_gram415_run0_eq : (box36647_6_gram413_right.bind (run row36647Orientation.signs 8 0x43924382937232404382437274513270712082a972a570838792984280427042a791a961405182a992a6806592a491546052984295425042a96195614051854182a981a995a692a642659154a9619561502142a6a465a2652165986486549154615461529561)) = box36647_6_gram415_run0 := by decide +kernel

private def box36647_6_gram415_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram415_run0.bind (run row36647Orientation.signs 8 0x43924382937232404382437274513270712082a972a570838792984280427042a791a961405182a992a6806592a491546052984295425042a96195614051854182a981a995a692a642659154a9619561502142a6a465))).map Grid.toRows)
private def box36647_6_gram415_run8 : Option (Grid 11) := box36647_6_gram415_run8Rows.map Grid.ofRows
private theorem box36647_6_gram415_run8_eq : (box36647_6_gram415_run0.bind (run row36647Orientation.signs 8 0x43924382937232404382437274513270712082a972a570838792984280427042a791a961405182a992a6806592a491546052984295425042a96195614051854182a981a995a692a642659154a9619561502142a6a465)) = box36647_6_gram415_run8 := by decide +kernel

private def box36647_6_gram415_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram415_run8.bind (run row36647Orientation.signs 8 0x43924382937232404382437274513270712082a972a570838792984280427042a791a961405182a992a6806592a491546052984295425042a96195614051854182a981a995a6))).map Grid.toRows)
private def box36647_6_gram415_run16 : Option (Grid 11) := box36647_6_gram415_run16Rows.map Grid.ofRows
private theorem box36647_6_gram415_run16_eq : (box36647_6_gram415_run8.bind (run row36647Orientation.signs 8 0x43924382937232404382437274513270712082a972a570838792984280427042a791a961405182a992a6806592a491546052984295425042a96195614051854182a981a995a6)) = box36647_6_gram415_run16 := by decide +kernel

private def box36647_6_gram415_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram415_run16.bind (run row36647Orientation.signs 8 0x43924382937232404382437274513270712082a972a570838792984280427042a791a961405182a992a6806592a49154605298429542))).map Grid.toRows)
private def box36647_6_gram415_run24 : Option (Grid 11) := box36647_6_gram415_run24Rows.map Grid.ofRows
private theorem box36647_6_gram415_run24_eq : (box36647_6_gram415_run16.bind (run row36647Orientation.signs 8 0x43924382937232404382437274513270712082a972a570838792984280427042a791a961405182a992a6806592a49154605298429542)) = box36647_6_gram415_run24 := by decide +kernel

private def box36647_6_gram415_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram415_run24.bind (run row36647Orientation.signs 8 0x43924382937232404382437274513270712082a972a570838792984280427042a791a9614051))).map Grid.toRows)
private def box36647_6_gram415_run32 : Option (Grid 11) := box36647_6_gram415_run32Rows.map Grid.ofRows
private theorem box36647_6_gram415_run32_eq : (box36647_6_gram415_run24.bind (run row36647Orientation.signs 8 0x43924382937232404382437274513270712082a972a570838792984280427042a791a9614051)) = box36647_6_gram415_run32 := by decide +kernel

private def box36647_6_gram415_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram415_run32.bind (run row36647Orientation.signs 8 0x43924382937232404382437274513270712082a972a5))).map Grid.toRows)
private def box36647_6_gram415_run40 : Option (Grid 11) := box36647_6_gram415_run40Rows.map Grid.ofRows
private theorem box36647_6_gram415_run40_eq : (box36647_6_gram415_run32.bind (run row36647Orientation.signs 8 0x43924382937232404382437274513270712082a972a5)) = box36647_6_gram415_run40 := by decide +kernel

private def box36647_6_gram415_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram415_run40.bind (run row36647Orientation.signs 3 0x439243829372))).map Grid.toRows)
private def box36647_6_gram415_run48 : Option (Grid 11) := box36647_6_gram415_run48Rows.map Grid.ofRows
private theorem box36647_6_gram415_run48_eq : (box36647_6_gram415_run40.bind (run row36647Orientation.signs 3 0x439243829372)) = box36647_6_gram415_run48 := by decide +kernel

private theorem box36647_6_gram415_run : box36647_6_gram413_right.bind (run row36647Orientation.signs 51 0x43924382937232404382437274513270712082a972a570838792984280427042a791a961405182a992a6806592a491546052984295425042a96195614051854182a981a995a692a642659154a9619561502142a6a465a2652165986486549154615461529561) = box36647_6_gram415_run48 :=
  run_from_eq row36647Orientation.signs 8 43 0x43924382937232404382437274513270712082a972a570838792984280427042a791a961405182a992a6806592a491546052984295425042a96195614051854182a981a995a692a642659154a9619561502142a6a465a2652165986486549154615461529561 box36647_6_gram415_run0_eq (run_from_eq row36647Orientation.signs 8 35 0x43924382937232404382437274513270712082a972a570838792984280427042a791a961405182a992a6806592a491546052984295425042a96195614051854182a981a995a692a642659154a9619561502142a6a465 box36647_6_gram415_run8_eq (run_from_eq row36647Orientation.signs 8 27 0x43924382937232404382437274513270712082a972a570838792984280427042a791a961405182a992a6806592a491546052984295425042a96195614051854182a981a995a6 box36647_6_gram415_run16_eq (run_from_eq row36647Orientation.signs 8 19 0x43924382937232404382437274513270712082a972a570838792984280427042a791a961405182a992a6806592a49154605298429542 box36647_6_gram415_run24_eq (run_from_eq row36647Orientation.signs 8 11 0x43924382937232404382437274513270712082a972a570838792984280427042a791a9614051 box36647_6_gram415_run32_eq (run_from_eq row36647Orientation.signs 8 3 0x43924382937232404382437274513270712082a972a5 box36647_6_gram415_run40_eq (box36647_6_gram415_run48_eq))))))

def box36647_6_gram415 : Tree 11 := .close 51 0x43924382937232404382437274513270712082a972a570838792984280427042a791a961405182a992a6806592a491546052984295425042a96195614051854182a981a995a692a642659154a9619561502142a6a465a2652165986486549154615461529561
private theorem box36647_6_gram415_checked : box36647_6_gram415.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram413_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram415_run (by decide +kernel)

def box36647_6_gram413 : Tree 11 := .split 24 0x6154a961618481a9a961618481a9a961618482546152425181a92154a961425121a6618481a942a6a96491547154a451 5 6 (57309910024795) box36647_6_gram414 box36647_6_gram415
private theorem box36647_6_gram413_checked : box36647_6_gram413.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram412_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram413_run box36647_6_gram413_left_eq box36647_6_gram413_right_eq box36647_6_gram414_checked box36647_6_gram415_checked

private def box36647_6_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram412_right.bind (run row36647Orientation.signs 8 0xa08480738742a0427042a480824040a8a08480738742a042704240517492504242a67496a475a765a7917691a9617165915495a176919154715495a192a6749682549154a052504295a17691a96195614251216561849154615281a995a682a621a676946184a964865491547154a4517451))).map Grid.toRows)
private def box36647_6_gram416_run0 : Option (Grid 11) := box36647_6_gram416_run0Rows.map Grid.ofRows
private theorem box36647_6_gram416_run0_eq : (box36647_6_gram412_right.bind (run row36647Orientation.signs 8 0xa08480738742a0427042a480824040a8a08480738742a042704240517492504242a67496a475a765a7917691a9617165915495a176919154715495a192a6749682549154a052504295a17691a96195614251216561849154615281a995a682a621a676946184a964865491547154a4517451)) = box36647_6_gram416_run0 := by decide +kernel

private def box36647_6_gram416_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram416_run0.bind (run row36647Orientation.signs 8 0xa08480738742a0427042a480824040a8a08480738742a042704240517492504242a67496a475a765a7917691a9617165915495a176919154715495a192a6749682549154a052504295a17691a96195614251216561849154615281a995a682a621a6))).map Grid.toRows)
private def box36647_6_gram416_run8 : Option (Grid 11) := box36647_6_gram416_run8Rows.map Grid.ofRows
private theorem box36647_6_gram416_run8_eq : (box36647_6_gram416_run0.bind (run row36647Orientation.signs 8 0xa08480738742a0427042a480824040a8a08480738742a042704240517492504242a67496a475a765a7917691a9617165915495a176919154715495a192a6749682549154a052504295a17691a96195614251216561849154615281a995a682a621a6)) = box36647_6_gram416_run8 := by decide +kernel

private def box36647_6_gram416_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram416_run8.bind (run row36647Orientation.signs 8 0xa08480738742a0427042a480824040a8a08480738742a042704240517492504242a67496a475a765a7917691a9617165915495a176919154715495a192a6749682549154a052504295a17691a96195614251))).map Grid.toRows)
private def box36647_6_gram416_run16 : Option (Grid 11) := box36647_6_gram416_run16Rows.map Grid.ofRows
private theorem box36647_6_gram416_run16_eq : (box36647_6_gram416_run8.bind (run row36647Orientation.signs 8 0xa08480738742a0427042a480824040a8a08480738742a042704240517492504242a67496a475a765a7917691a9617165915495a176919154715495a192a6749682549154a052504295a17691a96195614251)) = box36647_6_gram416_run16 := by decide +kernel

private def box36647_6_gram416_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram416_run16.bind (run row36647Orientation.signs 8 0xa08480738742a0427042a480824040a8a08480738742a042704240517492504242a67496a475a765a7917691a9617165915495a176919154715495a192a674968254))).map Grid.toRows)
private def box36647_6_gram416_run24 : Option (Grid 11) := box36647_6_gram416_run24Rows.map Grid.ofRows
private theorem box36647_6_gram416_run24_eq : (box36647_6_gram416_run16.bind (run row36647Orientation.signs 8 0xa08480738742a0427042a480824040a8a08480738742a042704240517492504242a67496a475a765a7917691a9617165915495a176919154715495a192a674968254)) = box36647_6_gram416_run24 := by decide +kernel

private def box36647_6_gram416_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram416_run24.bind (run row36647Orientation.signs 8 0xa08480738742a0427042a480824040a8a08480738742a042704240517492504242a67496a475a765a7917691a96171659154))).map Grid.toRows)
private def box36647_6_gram416_run32 : Option (Grid 11) := box36647_6_gram416_run32Rows.map Grid.ofRows
private theorem box36647_6_gram416_run32_eq : (box36647_6_gram416_run24.bind (run row36647Orientation.signs 8 0xa08480738742a0427042a480824040a8a08480738742a042704240517492504242a67496a475a765a7917691a96171659154)) = box36647_6_gram416_run32 := by decide +kernel

private def box36647_6_gram416_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram416_run32.bind (run row36647Orientation.signs 8 0xa08480738742a0427042a480824040a8a08480738742a042704240517492504242a6))).map Grid.toRows)
private def box36647_6_gram416_run40 : Option (Grid 11) := box36647_6_gram416_run40Rows.map Grid.ofRows
private theorem box36647_6_gram416_run40_eq : (box36647_6_gram416_run32.bind (run row36647Orientation.signs 8 0xa08480738742a0427042a480824040a8a08480738742a042704240517492504242a6)) = box36647_6_gram416_run40 := by decide +kernel

private def box36647_6_gram416_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram416_run40.bind (run row36647Orientation.signs 8 0xa08480738742a0427042a480824040a8a084))).map Grid.toRows)
private def box36647_6_gram416_run48 : Option (Grid 11) := box36647_6_gram416_run48Rows.map Grid.ofRows
private theorem box36647_6_gram416_run48_eq : (box36647_6_gram416_run40.bind (run row36647Orientation.signs 8 0xa08480738742a0427042a480824040a8a084)) = box36647_6_gram416_run48 := by decide +kernel

private def box36647_6_gram416_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram416_run48.bind (run row36647Orientation.signs 1 0xa084))).map Grid.toRows)
private def box36647_6_gram416_run56 : Option (Grid 11) := box36647_6_gram416_run56Rows.map Grid.ofRows
private theorem box36647_6_gram416_run56_eq : (box36647_6_gram416_run48.bind (run row36647Orientation.signs 1 0xa084)) = box36647_6_gram416_run56 := by decide +kernel

private theorem box36647_6_gram416_run : box36647_6_gram412_right.bind (run row36647Orientation.signs 57 0xa08480738742a0427042a480824040a8a08480738742a042704240517492504242a67496a475a765a7917691a9617165915495a176919154715495a192a6749682549154a052504295a17691a96195614251216561849154615281a995a682a621a676946184a964865491547154a4517451) = box36647_6_gram416_run56 :=
  run_from_eq row36647Orientation.signs 8 49 0xa08480738742a0427042a480824040a8a08480738742a042704240517492504242a67496a475a765a7917691a9617165915495a176919154715495a192a6749682549154a052504295a17691a96195614251216561849154615281a995a682a621a676946184a964865491547154a4517451 box36647_6_gram416_run0_eq (run_from_eq row36647Orientation.signs 8 41 0xa08480738742a0427042a480824040a8a08480738742a042704240517492504242a67496a475a765a7917691a9617165915495a176919154715495a192a6749682549154a052504295a17691a96195614251216561849154615281a995a682a621a6 box36647_6_gram416_run8_eq (run_from_eq row36647Orientation.signs 8 33 0xa08480738742a0427042a480824040a8a08480738742a042704240517492504242a67496a475a765a7917691a9617165915495a176919154715495a192a6749682549154a052504295a17691a96195614251 box36647_6_gram416_run16_eq (run_from_eq row36647Orientation.signs 8 25 0xa08480738742a0427042a480824040a8a08480738742a042704240517492504242a67496a475a765a7917691a9617165915495a176919154715495a192a674968254 box36647_6_gram416_run24_eq (run_from_eq row36647Orientation.signs 8 17 0xa08480738742a0427042a480824040a8a08480738742a042704240517492504242a67496a475a765a7917691a96171659154 box36647_6_gram416_run32_eq (run_from_eq row36647Orientation.signs 8 9 0xa08480738742a0427042a480824040a8a08480738742a042704240517492504242a6 box36647_6_gram416_run40_eq (run_from_eq row36647Orientation.signs 8 1 0xa08480738742a0427042a480824040a8a084 box36647_6_gram416_run48_eq (box36647_6_gram416_run56_eq)))))))

def box36647_6_gram416 : Tree 11 := .close 57 0xa08480738742a0427042a480824040a8a08480738742a042704240517492504242a67496a475a765a7917691a9617165915495a176919154715495a192a6749682549154a052504295a17691a96195614251216561849154615281a995a682a621a676946184a964865491547154a4517451
private theorem box36647_6_gram416_checked : box36647_6_gram416.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram412_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram416_run (by decide +kernel)

def box36647_6_gram412 : Tree 11 := .split 18 0x615221a6615221a6615221a6615221a66184615281a921a992a6a964986482a6a4968694 4 5 (133628207861626) box36647_6_gram413 box36647_6_gram416
private theorem box36647_6_gram412_checked : box36647_6_gram412.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram411_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram412_run box36647_6_gram412_left_eq box36647_6_gram412_right_eq box36647_6_gram413_checked box36647_6_gram416_checked

private def box36647_6_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram411_right.bind (run row36647Orientation.signs 8 0x21a6615221a66184615281a921a64265a96442a6a46561949864))).map Grid.toRows)
private def box36647_6_gram417_run0 : Option (Grid 11) := box36647_6_gram417_run0Rows.map Grid.ofRows
private theorem box36647_6_gram417_run0_eq : (box36647_6_gram411_right.bind (run row36647Orientation.signs 8 0x21a6615221a66184615281a921a64265a96442a6a46561949864)) = box36647_6_gram417_run0 := by decide +kernel

private def box36647_6_gram417_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram417_run0.bind (run row36647Orientation.signs 5 0x21a6615221a661846152))).map Grid.toRows)
private def box36647_6_gram417_run8 : Option (Grid 11) := box36647_6_gram417_run8Rows.map Grid.ofRows
private theorem box36647_6_gram417_run8_eq : (box36647_6_gram417_run0.bind (run row36647Orientation.signs 5 0x21a6615221a661846152)) = box36647_6_gram417_run8 := by decide +kernel

private theorem box36647_6_gram417_run : box36647_6_gram411_right.bind (run row36647Orientation.signs 13 0x21a6615221a66184615281a921a64265a96442a6a46561949864) = box36647_6_gram417_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x21a6615221a66184615281a921a64265a96442a6a46561949864 box36647_6_gram417_run0_eq (box36647_6_gram417_run8_eq)

private def box36647_6_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram417_run8 0 0 4 5 (133628207861626) false).map Grid.toRows)
private def box36647_6_gram417_left : Option (Grid 11) := box36647_6_gram417_leftRows.map Grid.ofRows
private theorem box36647_6_gram417_left_eq : splitChild? row36647Orientation.signs box36647_6_gram417_run8 0 0 4 5 (133628207861626) false = box36647_6_gram417_left := by decide +kernel

private def box36647_6_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram417_run8 0 0 4 5 (133628207861626) true).map Grid.toRows)
private def box36647_6_gram417_right : Option (Grid 11) := box36647_6_gram417_rightRows.map Grid.ofRows
private theorem box36647_6_gram417_right_eq : splitChild? row36647Orientation.signs box36647_6_gram417_run8 0 0 4 5 (133628207861626) true = box36647_6_gram417_right := by decide +kernel

private def box36647_6_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram417_left.bind (run row36647Orientation.signs 7 0x5421426521656154215465424251))).map Grid.toRows)
private def box36647_6_gram418_run0 : Option (Grid 11) := box36647_6_gram418_run0Rows.map Grid.ofRows
private theorem box36647_6_gram418_run0_eq : (box36647_6_gram417_left.bind (run row36647Orientation.signs 7 0x5421426521656154215465424251)) = box36647_6_gram418_run0 := by decide +kernel

private theorem box36647_6_gram418_run : box36647_6_gram417_left.bind (run row36647Orientation.signs 7 0x5421426521656154215465424251) = box36647_6_gram418_run0 :=
  box36647_6_gram418_run0_eq

def box36647_6_gram418 : Tree 11 := .close 7 0x5421426521656154215465424251
private theorem box36647_6_gram418_checked : box36647_6_gram418.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram417_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram418_run (by decide +kernel)

private def box36647_6_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram417_right.bind (run row36647Orientation.signs 4 0x6542425121544251))).map Grid.toRows)
private def box36647_6_gram419_run0 : Option (Grid 11) := box36647_6_gram419_run0Rows.map Grid.ofRows
private theorem box36647_6_gram419_run0_eq : (box36647_6_gram417_right.bind (run row36647Orientation.signs 4 0x6542425121544251)) = box36647_6_gram419_run0 := by decide +kernel

private theorem box36647_6_gram419_run : box36647_6_gram417_right.bind (run row36647Orientation.signs 4 0x6542425121544251) = box36647_6_gram419_run0 :=
  box36647_6_gram419_run0_eq

def box36647_6_gram419 : Tree 11 := .close 4 0x6542425121544251
private theorem box36647_6_gram419_checked : box36647_6_gram419.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram417_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram419_run (by decide +kernel)

def box36647_6_gram417 : Tree 11 := .split 13 0x21a6615221a66184615281a921a64265a96442a6a46561949864 4 5 (133628207861626) box36647_6_gram418 box36647_6_gram419
private theorem box36647_6_gram417_checked : box36647_6_gram417.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram411_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram417_run box36647_6_gram417_left_eq box36647_6_gram417_right_eq box36647_6_gram418_checked box36647_6_gram419_checked

def box36647_6_gram411 : Tree 11 := .split 1 0xa265 4 6 (-171787356780043) box36647_6_gram412 box36647_6_gram417
private theorem box36647_6_gram411_checked : box36647_6_gram411.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram410_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram411_run box36647_6_gram411_left_eq box36647_6_gram411_right_eq box36647_6_gram412_checked box36647_6_gram417_checked

private def box36647_6_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram410_right.bind (run row36647Orientation.signs 2 0xa2658654))).map Grid.toRows)
private def box36647_6_gram420_run0 : Option (Grid 11) := box36647_6_gram420_run0Rows.map Grid.ofRows
private theorem box36647_6_gram420_run0_eq : (box36647_6_gram410_right.bind (run row36647Orientation.signs 2 0xa2658654)) = box36647_6_gram420_run0 := by decide +kernel

private theorem box36647_6_gram420_run : box36647_6_gram410_right.bind (run row36647Orientation.signs 2 0xa2658654) = box36647_6_gram420_run0 :=
  box36647_6_gram420_run0_eq

private def box36647_6_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram420_run0 0 0 4 6 (-171787356780043) false).map Grid.toRows)
private def box36647_6_gram420_left : Option (Grid 11) := box36647_6_gram420_leftRows.map Grid.ofRows
private theorem box36647_6_gram420_left_eq : splitChild? row36647Orientation.signs box36647_6_gram420_run0 0 0 4 6 (-171787356780043) false = box36647_6_gram420_left := by decide +kernel

private def box36647_6_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram420_run0 0 0 4 6 (-171787356780043) true).map Grid.toRows)
private def box36647_6_gram420_right : Option (Grid 11) := box36647_6_gram420_rightRows.map Grid.ofRows
private theorem box36647_6_gram420_right_eq : splitChild? row36647Orientation.signs box36647_6_gram420_run0 0 0 4 6 (-171787356780043) true = box36647_6_gram420_right := by decide +kernel

private def box36647_6_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram420_left.bind (run row36647Orientation.signs 8 0x9154956195a69154a9619561904195a69154a96195614051312095a621656184a96181a96152a96121a66184615281a921a9a964915442a6a4969276986495648654))).map Grid.toRows)
private def box36647_6_gram421_run0 : Option (Grid 11) := box36647_6_gram421_run0Rows.map Grid.ofRows
private theorem box36647_6_gram421_run0_eq : (box36647_6_gram420_left.bind (run row36647Orientation.signs 8 0x9154956195a69154a9619561904195a69154a96195614051312095a621656184a96181a96152a96121a66184615281a921a9a964915442a6a4969276986495648654)) = box36647_6_gram421_run0 := by decide +kernel

private def box36647_6_gram421_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram421_run0.bind (run row36647Orientation.signs 8 0x9154956195a69154a9619561904195a69154a96195614051312095a621656184a96181a96152a96121a66184615281a921a9))).map Grid.toRows)
private def box36647_6_gram421_run8 : Option (Grid 11) := box36647_6_gram421_run8Rows.map Grid.ofRows
private theorem box36647_6_gram421_run8_eq : (box36647_6_gram421_run0.bind (run row36647Orientation.signs 8 0x9154956195a69154a9619561904195a69154a96195614051312095a621656184a96181a96152a96121a66184615281a921a9)) = box36647_6_gram421_run8 := by decide +kernel

private def box36647_6_gram421_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram421_run8.bind (run row36647Orientation.signs 8 0x9154956195a69154a9619561904195a69154a96195614051312095a621656184a961))).map Grid.toRows)
private def box36647_6_gram421_run16 : Option (Grid 11) := box36647_6_gram421_run16Rows.map Grid.ofRows
private theorem box36647_6_gram421_run16_eq : (box36647_6_gram421_run8.bind (run row36647Orientation.signs 8 0x9154956195a69154a9619561904195a69154a96195614051312095a621656184a961)) = box36647_6_gram421_run16 := by decide +kernel

private def box36647_6_gram421_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram421_run16.bind (run row36647Orientation.signs 8 0x9154956195a69154a9619561904195a69154))).map Grid.toRows)
private def box36647_6_gram421_run24 : Option (Grid 11) := box36647_6_gram421_run24Rows.map Grid.ofRows
private theorem box36647_6_gram421_run24_eq : (box36647_6_gram421_run16.bind (run row36647Orientation.signs 8 0x9154956195a69154a9619561904195a69154)) = box36647_6_gram421_run24 := by decide +kernel

private def box36647_6_gram421_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram421_run24.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
private def box36647_6_gram421_run32 : Option (Grid 11) := box36647_6_gram421_run32Rows.map Grid.ofRows
private theorem box36647_6_gram421_run32_eq : (box36647_6_gram421_run24.bind (run row36647Orientation.signs 1 0x9154)) = box36647_6_gram421_run32 := by decide +kernel

private theorem box36647_6_gram421_run : box36647_6_gram420_left.bind (run row36647Orientation.signs 33 0x9154956195a69154a9619561904195a69154a96195614051312095a621656184a96181a96152a96121a66184615281a921a9a964915442a6a4969276986495648654) = box36647_6_gram421_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x9154956195a69154a9619561904195a69154a96195614051312095a621656184a96181a96152a96121a66184615281a921a9a964915442a6a4969276986495648654 box36647_6_gram421_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x9154956195a69154a9619561904195a69154a96195614051312095a621656184a96181a96152a96121a66184615281a921a9 box36647_6_gram421_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x9154956195a69154a9619561904195a69154a96195614051312095a621656184a961 box36647_6_gram421_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x9154956195a69154a9619561904195a69154 box36647_6_gram421_run24_eq (box36647_6_gram421_run32_eq))))

private def box36647_6_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram421_run32 0 0 4 5 (133628207861626) false).map Grid.toRows)
private def box36647_6_gram421_left : Option (Grid 11) := box36647_6_gram421_leftRows.map Grid.ofRows
private theorem box36647_6_gram421_left_eq : splitChild? row36647Orientation.signs box36647_6_gram421_run32 0 0 4 5 (133628207861626) false = box36647_6_gram421_left := by decide +kernel

private def box36647_6_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram421_run32 0 0 4 5 (133628207861626) true).map Grid.toRows)
private def box36647_6_gram421_right : Option (Grid 11) := box36647_6_gram421_rightRows.map Grid.ofRows
private theorem box36647_6_gram421_right_eq : splitChild? row36647Orientation.signs box36647_6_gram421_run32 0 0 4 5 (133628207861626) true = box36647_6_gram421_right := by decide +kernel

private def box36647_6_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram421_left.bind (run row36647Orientation.signs 8 0x87323240431040a882a6429686a492a480737082a042a48080a990a8a0848073874270427492a04274969276a475a76592a474527691749672a5a475a765915471547452a791769195a6749672a591547154a7917691a961956174969154715474527691956195a676a572a59154a791a961956195a69154a9619561405195a682a68654825491547154a0525042a96195614251))).map Grid.toRows)
private def box36647_6_gram422_run0 : Option (Grid 11) := box36647_6_gram422_run0Rows.map Grid.ofRows
private theorem box36647_6_gram422_run0_eq : (box36647_6_gram421_left.bind (run row36647Orientation.signs 8 0x87323240431040a882a6429686a492a480737082a042a48080a990a8a0848073874270427492a04274969276a475a76592a474527691749672a5a475a765915471547452a791769195a6749672a591547154a7917691a961956174969154715474527691956195a676a572a59154a791a961956195a69154a9619561405195a682a68654825491547154a0525042a96195614251)) = box36647_6_gram422_run0 := by decide +kernel

private def box36647_6_gram422_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram422_run0.bind (run row36647Orientation.signs 8 0x87323240431040a882a6429686a492a480737082a042a48080a990a8a0848073874270427492a04274969276a475a76592a474527691749672a5a475a765915471547452a791769195a6749672a591547154a7917691a961956174969154715474527691956195a676a572a59154a791a961956195a69154a9619561405195a682a68654))).map Grid.toRows)
private def box36647_6_gram422_run8 : Option (Grid 11) := box36647_6_gram422_run8Rows.map Grid.ofRows
private theorem box36647_6_gram422_run8_eq : (box36647_6_gram422_run0.bind (run row36647Orientation.signs 8 0x87323240431040a882a6429686a492a480737082a042a48080a990a8a0848073874270427492a04274969276a475a76592a474527691749672a5a475a765915471547452a791769195a6749672a591547154a7917691a961956174969154715474527691956195a676a572a59154a791a961956195a69154a9619561405195a682a68654)) = box36647_6_gram422_run8 := by decide +kernel

private def box36647_6_gram422_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram422_run8.bind (run row36647Orientation.signs 8 0x87323240431040a882a6429686a492a480737082a042a48080a990a8a0848073874270427492a04274969276a475a76592a474527691749672a5a475a765915471547452a791769195a6749672a591547154a7917691a961956174969154715474527691956195a676a572a59154a791a9619561))).map Grid.toRows)
private def box36647_6_gram422_run16 : Option (Grid 11) := box36647_6_gram422_run16Rows.map Grid.ofRows
private theorem box36647_6_gram422_run16_eq : (box36647_6_gram422_run8.bind (run row36647Orientation.signs 8 0x87323240431040a882a6429686a492a480737082a042a48080a990a8a0848073874270427492a04274969276a475a76592a474527691749672a5a475a765915471547452a791769195a6749672a591547154a7917691a961956174969154715474527691956195a676a572a59154a791a9619561)) = box36647_6_gram422_run16 := by decide +kernel

private def box36647_6_gram422_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram422_run16.bind (run row36647Orientation.signs 8 0x87323240431040a882a6429686a492a480737082a042a48080a990a8a0848073874270427492a04274969276a475a76592a474527691749672a5a475a765915471547452a791769195a6749672a591547154a7917691a961956174969154715474527691))).map Grid.toRows)
private def box36647_6_gram422_run24 : Option (Grid 11) := box36647_6_gram422_run24Rows.map Grid.ofRows
private theorem box36647_6_gram422_run24_eq : (box36647_6_gram422_run16.bind (run row36647Orientation.signs 8 0x87323240431040a882a6429686a492a480737082a042a48080a990a8a0848073874270427492a04274969276a475a76592a474527691749672a5a475a765915471547452a791769195a6749672a591547154a7917691a961956174969154715474527691)) = box36647_6_gram422_run24 := by decide +kernel

private def box36647_6_gram422_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram422_run24.bind (run row36647Orientation.signs 8 0x87323240431040a882a6429686a492a480737082a042a48080a990a8a0848073874270427492a04274969276a475a76592a474527691749672a5a475a765915471547452a791769195a6749672a591547154a791))).map Grid.toRows)
private def box36647_6_gram422_run32 : Option (Grid 11) := box36647_6_gram422_run32Rows.map Grid.ofRows
private theorem box36647_6_gram422_run32_eq : (box36647_6_gram422_run24.bind (run row36647Orientation.signs 8 0x87323240431040a882a6429686a492a480737082a042a48080a990a8a0848073874270427492a04274969276a475a76592a474527691749672a5a475a765915471547452a791769195a6749672a591547154a791)) = box36647_6_gram422_run32 := by decide +kernel

private def box36647_6_gram422_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram422_run32.bind (run row36647Orientation.signs 8 0x87323240431040a882a6429686a492a480737082a042a48080a990a8a0848073874270427492a04274969276a475a76592a474527691749672a5a475a765915471547452))).map Grid.toRows)
private def box36647_6_gram422_run40 : Option (Grid 11) := box36647_6_gram422_run40Rows.map Grid.ofRows
private theorem box36647_6_gram422_run40_eq : (box36647_6_gram422_run32.bind (run row36647Orientation.signs 8 0x87323240431040a882a6429686a492a480737082a042a48080a990a8a0848073874270427492a04274969276a475a76592a474527691749672a5a475a765915471547452)) = box36647_6_gram422_run40 := by decide +kernel

private def box36647_6_gram422_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram422_run40.bind (run row36647Orientation.signs 8 0x87323240431040a882a6429686a492a480737082a042a48080a990a8a0848073874270427492a04274969276a475a76592a47452))).map Grid.toRows)
private def box36647_6_gram422_run48 : Option (Grid 11) := box36647_6_gram422_run48Rows.map Grid.ofRows
private theorem box36647_6_gram422_run48_eq : (box36647_6_gram422_run40.bind (run row36647Orientation.signs 8 0x87323240431040a882a6429686a492a480737082a042a48080a990a8a0848073874270427492a04274969276a475a76592a47452)) = box36647_6_gram422_run48 := by decide +kernel

private def box36647_6_gram422_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram422_run48.bind (run row36647Orientation.signs 8 0x87323240431040a882a6429686a492a480737082a042a48080a990a8a084807387427042))).map Grid.toRows)
private def box36647_6_gram422_run56 : Option (Grid 11) := box36647_6_gram422_run56Rows.map Grid.ofRows
private theorem box36647_6_gram422_run56_eq : (box36647_6_gram422_run48.bind (run row36647Orientation.signs 8 0x87323240431040a882a6429686a492a480737082a042a48080a990a8a084807387427042)) = box36647_6_gram422_run56 := by decide +kernel

private def box36647_6_gram422_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram422_run56.bind (run row36647Orientation.signs 8 0x87323240431040a882a6429686a492a480737082))).map Grid.toRows)
private def box36647_6_gram422_run64 : Option (Grid 11) := box36647_6_gram422_run64Rows.map Grid.ofRows
private theorem box36647_6_gram422_run64_eq : (box36647_6_gram422_run56.bind (run row36647Orientation.signs 8 0x87323240431040a882a6429686a492a480737082)) = box36647_6_gram422_run64 := by decide +kernel

private def box36647_6_gram422_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram422_run64.bind (run row36647Orientation.signs 2 0x87323240))).map Grid.toRows)
private def box36647_6_gram422_run72 : Option (Grid 11) := box36647_6_gram422_run72Rows.map Grid.ofRows
private theorem box36647_6_gram422_run72_eq : (box36647_6_gram422_run64.bind (run row36647Orientation.signs 2 0x87323240)) = box36647_6_gram422_run72 := by decide +kernel

private theorem box36647_6_gram422_run : box36647_6_gram421_left.bind (run row36647Orientation.signs 74 0x87323240431040a882a6429686a492a480737082a042a48080a990a8a0848073874270427492a04274969276a475a76592a474527691749672a5a475a765915471547452a791769195a6749672a591547154a7917691a961956174969154715474527691956195a676a572a59154a791a961956195a69154a9619561405195a682a68654825491547154a0525042a96195614251) = box36647_6_gram422_run72 :=
  run_from_eq row36647Orientation.signs 8 66 0x87323240431040a882a6429686a492a480737082a042a48080a990a8a0848073874270427492a04274969276a475a76592a474527691749672a5a475a765915471547452a791769195a6749672a591547154a7917691a961956174969154715474527691956195a676a572a59154a791a961956195a69154a9619561405195a682a68654825491547154a0525042a96195614251 box36647_6_gram422_run0_eq (run_from_eq row36647Orientation.signs 8 58 0x87323240431040a882a6429686a492a480737082a042a48080a990a8a0848073874270427492a04274969276a475a76592a474527691749672a5a475a765915471547452a791769195a6749672a591547154a7917691a961956174969154715474527691956195a676a572a59154a791a961956195a69154a9619561405195a682a68654 box36647_6_gram422_run8_eq (run_from_eq row36647Orientation.signs 8 50 0x87323240431040a882a6429686a492a480737082a042a48080a990a8a0848073874270427492a04274969276a475a76592a474527691749672a5a475a765915471547452a791769195a6749672a591547154a7917691a961956174969154715474527691956195a676a572a59154a791a9619561 box36647_6_gram422_run16_eq (run_from_eq row36647Orientation.signs 8 42 0x87323240431040a882a6429686a492a480737082a042a48080a990a8a0848073874270427492a04274969276a475a76592a474527691749672a5a475a765915471547452a791769195a6749672a591547154a7917691a961956174969154715474527691 box36647_6_gram422_run24_eq (run_from_eq row36647Orientation.signs 8 34 0x87323240431040a882a6429686a492a480737082a042a48080a990a8a0848073874270427492a04274969276a475a76592a474527691749672a5a475a765915471547452a791769195a6749672a591547154a791 box36647_6_gram422_run32_eq (run_from_eq row36647Orientation.signs 8 26 0x87323240431040a882a6429686a492a480737082a042a48080a990a8a0848073874270427492a04274969276a475a76592a474527691749672a5a475a765915471547452 box36647_6_gram422_run40_eq (run_from_eq row36647Orientation.signs 8 18 0x87323240431040a882a6429686a492a480737082a042a48080a990a8a0848073874270427492a04274969276a475a76592a47452 box36647_6_gram422_run48_eq (run_from_eq row36647Orientation.signs 8 10 0x87323240431040a882a6429686a492a480737082a042a48080a990a8a084807387427042 box36647_6_gram422_run56_eq (run_from_eq row36647Orientation.signs 8 2 0x87323240431040a882a6429686a492a480737082 box36647_6_gram422_run64_eq (box36647_6_gram422_run72_eq)))))))))

def box36647_6_gram422 : Tree 11 := .close 74 0x87323240431040a882a6429686a492a480737082a042a48080a990a8a0848073874270427492a04274969276a475a76592a474527691749672a5a475a765915471547452a791769195a6749672a591547154a7917691a961956174969154715474527691956195a676a572a59154a791a961956195a69154a9619561405195a682a68654825491547154a0525042a96195614251
private theorem box36647_6_gram422_checked : box36647_6_gram422.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram421_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram422_run (by decide +kernel)

private def box36647_6_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram421_right.bind (run row36647Orientation.signs 8 0x2084827380737082874280428732324080a943a890a8429692a4a084807374928742a0427042a391a961749642969276a475a76592a4937276913270a475a76591547154745270427691956195a67496927672a5a7659154a7917691a9619561405195a682a676948654825491547154a0525042a961956174514251))).map Grid.toRows)
private def box36647_6_gram423_run0 : Option (Grid 11) := box36647_6_gram423_run0Rows.map Grid.ofRows
private theorem box36647_6_gram423_run0_eq : (box36647_6_gram421_right.bind (run row36647Orientation.signs 8 0x2084827380737082874280428732324080a943a890a8429692a4a084807374928742a0427042a391a961749642969276a475a76592a4937276913270a475a76591547154745270427691956195a67496927672a5a7659154a7917691a9619561405195a682a676948654825491547154a0525042a961956174514251)) = box36647_6_gram423_run0 := by decide +kernel

private def box36647_6_gram423_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram423_run0.bind (run row36647Orientation.signs 8 0x2084827380737082874280428732324080a943a890a8429692a4a084807374928742a0427042a391a961749642969276a475a76592a4937276913270a475a76591547154745270427691956195a67496927672a5a7659154a7917691a9619561405195a682a6769486548254))).map Grid.toRows)
private def box36647_6_gram423_run8 : Option (Grid 11) := box36647_6_gram423_run8Rows.map Grid.ofRows
private theorem box36647_6_gram423_run8_eq : (box36647_6_gram423_run0.bind (run row36647Orientation.signs 8 0x2084827380737082874280428732324080a943a890a8429692a4a084807374928742a0427042a391a961749642969276a475a76592a4937276913270a475a76591547154745270427691956195a67496927672a5a7659154a7917691a9619561405195a682a6769486548254)) = box36647_6_gram423_run8 := by decide +kernel

private def box36647_6_gram423_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram423_run8.bind (run row36647Orientation.signs 8 0x2084827380737082874280428732324080a943a890a8429692a4a084807374928742a0427042a391a961749642969276a475a76592a4937276913270a475a76591547154745270427691956195a67496927672a5a7659154a7917691))).map Grid.toRows)
private def box36647_6_gram423_run16 : Option (Grid 11) := box36647_6_gram423_run16Rows.map Grid.ofRows
private theorem box36647_6_gram423_run16_eq : (box36647_6_gram423_run8.bind (run row36647Orientation.signs 8 0x2084827380737082874280428732324080a943a890a8429692a4a084807374928742a0427042a391a961749642969276a475a76592a4937276913270a475a76591547154745270427691956195a67496927672a5a7659154a7917691)) = box36647_6_gram423_run16 := by decide +kernel

private def box36647_6_gram423_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram423_run16.bind (run row36647Orientation.signs 8 0x2084827380737082874280428732324080a943a890a8429692a4a084807374928742a0427042a391a961749642969276a475a76592a4937276913270a475a765915471547452704276919561))).map Grid.toRows)
private def box36647_6_gram423_run24 : Option (Grid 11) := box36647_6_gram423_run24Rows.map Grid.ofRows
private theorem box36647_6_gram423_run24_eq : (box36647_6_gram423_run16.bind (run row36647Orientation.signs 8 0x2084827380737082874280428732324080a943a890a8429692a4a084807374928742a0427042a391a961749642969276a475a76592a4937276913270a475a765915471547452704276919561)) = box36647_6_gram423_run24 := by decide +kernel

private def box36647_6_gram423_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram423_run24.bind (run row36647Orientation.signs 8 0x2084827380737082874280428732324080a943a890a8429692a4a084807374928742a0427042a391a961749642969276a475a76592a4937276913270))).map Grid.toRows)
private def box36647_6_gram423_run32 : Option (Grid 11) := box36647_6_gram423_run32Rows.map Grid.ofRows
private theorem box36647_6_gram423_run32_eq : (box36647_6_gram423_run24.bind (run row36647Orientation.signs 8 0x2084827380737082874280428732324080a943a890a8429692a4a084807374928742a0427042a391a961749642969276a475a76592a4937276913270)) = box36647_6_gram423_run32 := by decide +kernel

private def box36647_6_gram423_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram423_run32.bind (run row36647Orientation.signs 8 0x2084827380737082874280428732324080a943a890a8429692a4a084807374928742a0427042a391a9617496))).map Grid.toRows)
private def box36647_6_gram423_run40 : Option (Grid 11) := box36647_6_gram423_run40Rows.map Grid.ofRows
private theorem box36647_6_gram423_run40_eq : (box36647_6_gram423_run32.bind (run row36647Orientation.signs 8 0x2084827380737082874280428732324080a943a890a8429692a4a084807374928742a0427042a391a9617496)) = box36647_6_gram423_run40 := by decide +kernel

private def box36647_6_gram423_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram423_run40.bind (run row36647Orientation.signs 8 0x2084827380737082874280428732324080a943a890a8429692a4a084))).map Grid.toRows)
private def box36647_6_gram423_run48 : Option (Grid 11) := box36647_6_gram423_run48Rows.map Grid.ofRows
private theorem box36647_6_gram423_run48_eq : (box36647_6_gram423_run40.bind (run row36647Orientation.signs 8 0x2084827380737082874280428732324080a943a890a8429692a4a084)) = box36647_6_gram423_run48 := by decide +kernel

private def box36647_6_gram423_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram423_run48.bind (run row36647Orientation.signs 6 0x208482738073708287428042))).map Grid.toRows)
private def box36647_6_gram423_run56 : Option (Grid 11) := box36647_6_gram423_run56Rows.map Grid.ofRows
private theorem box36647_6_gram423_run56_eq : (box36647_6_gram423_run48.bind (run row36647Orientation.signs 6 0x208482738073708287428042)) = box36647_6_gram423_run56 := by decide +kernel

private theorem box36647_6_gram423_run : box36647_6_gram421_right.bind (run row36647Orientation.signs 62 0x2084827380737082874280428732324080a943a890a8429692a4a084807374928742a0427042a391a961749642969276a475a76592a4937276913270a475a76591547154745270427691956195a67496927672a5a7659154a7917691a9619561405195a682a676948654825491547154a0525042a961956174514251) = box36647_6_gram423_run56 :=
  run_from_eq row36647Orientation.signs 8 54 0x2084827380737082874280428732324080a943a890a8429692a4a084807374928742a0427042a391a961749642969276a475a76592a4937276913270a475a76591547154745270427691956195a67496927672a5a7659154a7917691a9619561405195a682a676948654825491547154a0525042a961956174514251 box36647_6_gram423_run0_eq (run_from_eq row36647Orientation.signs 8 46 0x2084827380737082874280428732324080a943a890a8429692a4a084807374928742a0427042a391a961749642969276a475a76592a4937276913270a475a76591547154745270427691956195a67496927672a5a7659154a7917691a9619561405195a682a6769486548254 box36647_6_gram423_run8_eq (run_from_eq row36647Orientation.signs 8 38 0x2084827380737082874280428732324080a943a890a8429692a4a084807374928742a0427042a391a961749642969276a475a76592a4937276913270a475a76591547154745270427691956195a67496927672a5a7659154a7917691 box36647_6_gram423_run16_eq (run_from_eq row36647Orientation.signs 8 30 0x2084827380737082874280428732324080a943a890a8429692a4a084807374928742a0427042a391a961749642969276a475a76592a4937276913270a475a765915471547452704276919561 box36647_6_gram423_run24_eq (run_from_eq row36647Orientation.signs 8 22 0x2084827380737082874280428732324080a943a890a8429692a4a084807374928742a0427042a391a961749642969276a475a76592a4937276913270 box36647_6_gram423_run32_eq (run_from_eq row36647Orientation.signs 8 14 0x2084827380737082874280428732324080a943a890a8429692a4a084807374928742a0427042a391a9617496 box36647_6_gram423_run40_eq (run_from_eq row36647Orientation.signs 8 6 0x2084827380737082874280428732324080a943a890a8429692a4a084 box36647_6_gram423_run48_eq (box36647_6_gram423_run56_eq)))))))

def box36647_6_gram423 : Tree 11 := .close 62 0x2084827380737082874280428732324080a943a890a8429692a4a084807374928742a0427042a391a961749642969276a475a76592a4937276913270a475a76591547154745270427691956195a67496927672a5a7659154a7917691a9619561405195a682a676948654825491547154a0525042a961956174514251
private theorem box36647_6_gram423_checked : box36647_6_gram423.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram421_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram423_run (by decide +kernel)

def box36647_6_gram421 : Tree 11 := .split 33 0x9154956195a69154a9619561904195a69154a96195614051312095a621656184a96181a96152a96121a66184615281a921a9a964915442a6a4969276986495648654 4 5 (133628207861626) box36647_6_gram422 box36647_6_gram423
private theorem box36647_6_gram421_checked : box36647_6_gram421.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram420_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram421_run box36647_6_gram421_left_eq box36647_6_gram421_right_eq box36647_6_gram422_checked box36647_6_gram423_checked

private def box36647_6_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram420_right.bind (run row36647Orientation.signs 8 0xa0434382a462a342a0424021321082a642962196927676a5a26586a482a491a46184318492648164a4626152a742654242514051312081a94296216586a492a491a46184a4625042a961425181a92154a4526152a96121a6619491646152425121a6618481a9a9616184615281a921a661949154615242a621a6927676946194a96498649564))).map Grid.toRows)
private def box36647_6_gram424_run0 : Option (Grid 11) := box36647_6_gram424_run0Rows.map Grid.ofRows
private theorem box36647_6_gram424_run0_eq : (box36647_6_gram420_right.bind (run row36647Orientation.signs 8 0xa0434382a462a342a0424021321082a642962196927676a5a26586a482a491a46184318492648164a4626152a742654242514051312081a94296216586a492a491a46184a4625042a961425181a92154a4526152a96121a6619491646152425121a6618481a9a9616184615281a921a661949154615242a621a6927676946194a96498649564)) = box36647_6_gram424_run0 := by decide +kernel

private def box36647_6_gram424_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram424_run0.bind (run row36647Orientation.signs 8 0xa0434382a462a342a0424021321082a642962196927676a5a26586a482a491a46184318492648164a4626152a742654242514051312081a94296216586a492a491a46184a4625042a961425181a92154a4526152a96121a6619491646152425121a6618481a9a9616184615281a921a6619491546152))).map Grid.toRows)
private def box36647_6_gram424_run8 : Option (Grid 11) := box36647_6_gram424_run8Rows.map Grid.ofRows
private theorem box36647_6_gram424_run8_eq : (box36647_6_gram424_run0.bind (run row36647Orientation.signs 8 0xa0434382a462a342a0424021321082a642962196927676a5a26586a482a491a46184318492648164a4626152a742654242514051312081a94296216586a492a491a46184a4625042a961425181a92154a4526152a96121a6619491646152425121a6618481a9a9616184615281a921a6619491546152)) = box36647_6_gram424_run8 := by decide +kernel

private def box36647_6_gram424_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram424_run8.bind (run row36647Orientation.signs 8 0xa0434382a462a342a0424021321082a642962196927676a5a26586a482a491a46184318492648164a4626152a742654242514051312081a94296216586a492a491a46184a4625042a961425181a92154a4526152a96121a6619491646152425121a6618481a9))).map Grid.toRows)
private def box36647_6_gram424_run16 : Option (Grid 11) := box36647_6_gram424_run16Rows.map Grid.ofRows
private theorem box36647_6_gram424_run16_eq : (box36647_6_gram424_run8.bind (run row36647Orientation.signs 8 0xa0434382a462a342a0424021321082a642962196927676a5a26586a482a491a46184318492648164a4626152a742654242514051312081a94296216586a492a491a46184a4625042a961425181a92154a4526152a96121a6619491646152425121a6618481a9)) = box36647_6_gram424_run16 := by decide +kernel

private def box36647_6_gram424_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram424_run16.bind (run row36647Orientation.signs 8 0xa0434382a462a342a0424021321082a642962196927676a5a26586a482a491a46184318492648164a4626152a742654242514051312081a94296216586a492a491a46184a4625042a961425181a92154a4526152a961))).map Grid.toRows)
private def box36647_6_gram424_run24 : Option (Grid 11) := box36647_6_gram424_run24Rows.map Grid.ofRows
private theorem box36647_6_gram424_run24_eq : (box36647_6_gram424_run16.bind (run row36647Orientation.signs 8 0xa0434382a462a342a0424021321082a642962196927676a5a26586a482a491a46184318492648164a4626152a742654242514051312081a94296216586a492a491a46184a4625042a961425181a92154a4526152a961)) = box36647_6_gram424_run24 := by decide +kernel

private def box36647_6_gram424_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram424_run24.bind (run row36647Orientation.signs 8 0xa0434382a462a342a0424021321082a642962196927676a5a26586a482a491a46184318492648164a4626152a742654242514051312081a94296216586a492a491a46184a462))).map Grid.toRows)
private def box36647_6_gram424_run32 : Option (Grid 11) := box36647_6_gram424_run32Rows.map Grid.ofRows
private theorem box36647_6_gram424_run32_eq : (box36647_6_gram424_run24.bind (run row36647Orientation.signs 8 0xa0434382a462a342a0424021321082a642962196927676a5a26586a482a491a46184318492648164a4626152a742654242514051312081a94296216586a492a491a46184a462)) = box36647_6_gram424_run32 := by decide +kernel

private def box36647_6_gram424_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram424_run32.bind (run row36647Orientation.signs 8 0xa0434382a462a342a0424021321082a642962196927676a5a26586a482a491a46184318492648164a4626152a7426542425140513120))).map Grid.toRows)
private def box36647_6_gram424_run40 : Option (Grid 11) := box36647_6_gram424_run40Rows.map Grid.ofRows
private theorem box36647_6_gram424_run40_eq : (box36647_6_gram424_run32.bind (run row36647Orientation.signs 8 0xa0434382a462a342a0424021321082a642962196927676a5a26586a482a491a46184318492648164a4626152a7426542425140513120)) = box36647_6_gram424_run40 := by decide +kernel

private def box36647_6_gram424_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram424_run40.bind (run row36647Orientation.signs 8 0xa0434382a462a342a0424021321082a642962196927676a5a26586a482a491a4618431849264))).map Grid.toRows)
private def box36647_6_gram424_run48 : Option (Grid 11) := box36647_6_gram424_run48Rows.map Grid.ofRows
private theorem box36647_6_gram424_run48_eq : (box36647_6_gram424_run40.bind (run row36647Orientation.signs 8 0xa0434382a462a342a0424021321082a642962196927676a5a26586a482a491a4618431849264)) = box36647_6_gram424_run48 := by decide +kernel

private def box36647_6_gram424_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram424_run48.bind (run row36647Orientation.signs 8 0xa0434382a462a342a0424021321082a6429621969276))).map Grid.toRows)
private def box36647_6_gram424_run56 : Option (Grid 11) := box36647_6_gram424_run56Rows.map Grid.ofRows
private theorem box36647_6_gram424_run56_eq : (box36647_6_gram424_run48.bind (run row36647Orientation.signs 8 0xa0434382a462a342a0424021321082a6429621969276)) = box36647_6_gram424_run56 := by decide +kernel

private def box36647_6_gram424_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram424_run56.bind (run row36647Orientation.signs 3 0xa0434382a462))).map Grid.toRows)
private def box36647_6_gram424_run64 : Option (Grid 11) := box36647_6_gram424_run64Rows.map Grid.ofRows
private theorem box36647_6_gram424_run64_eq : (box36647_6_gram424_run56.bind (run row36647Orientation.signs 3 0xa0434382a462)) = box36647_6_gram424_run64 := by decide +kernel

private theorem box36647_6_gram424_run : box36647_6_gram420_right.bind (run row36647Orientation.signs 67 0xa0434382a462a342a0424021321082a642962196927676a5a26586a482a491a46184318492648164a4626152a742654242514051312081a94296216586a492a491a46184a4625042a961425181a92154a4526152a96121a6619491646152425121a6618481a9a9616184615281a921a661949154615242a621a6927676946194a96498649564) = box36647_6_gram424_run64 :=
  run_from_eq row36647Orientation.signs 8 59 0xa0434382a462a342a0424021321082a642962196927676a5a26586a482a491a46184318492648164a4626152a742654242514051312081a94296216586a492a491a46184a4625042a961425181a92154a4526152a96121a6619491646152425121a6618481a9a9616184615281a921a661949154615242a621a6927676946194a96498649564 box36647_6_gram424_run0_eq (run_from_eq row36647Orientation.signs 8 51 0xa0434382a462a342a0424021321082a642962196927676a5a26586a482a491a46184318492648164a4626152a742654242514051312081a94296216586a492a491a46184a4625042a961425181a92154a4526152a96121a6619491646152425121a6618481a9a9616184615281a921a6619491546152 box36647_6_gram424_run8_eq (run_from_eq row36647Orientation.signs 8 43 0xa0434382a462a342a0424021321082a642962196927676a5a26586a482a491a46184318492648164a4626152a742654242514051312081a94296216586a492a491a46184a4625042a961425181a92154a4526152a96121a6619491646152425121a6618481a9 box36647_6_gram424_run16_eq (run_from_eq row36647Orientation.signs 8 35 0xa0434382a462a342a0424021321082a642962196927676a5a26586a482a491a46184318492648164a4626152a742654242514051312081a94296216586a492a491a46184a4625042a961425181a92154a4526152a961 box36647_6_gram424_run24_eq (run_from_eq row36647Orientation.signs 8 27 0xa0434382a462a342a0424021321082a642962196927676a5a26586a482a491a46184318492648164a4626152a742654242514051312081a94296216586a492a491a46184a462 box36647_6_gram424_run32_eq (run_from_eq row36647Orientation.signs 8 19 0xa0434382a462a342a0424021321082a642962196927676a5a26586a482a491a46184318492648164a4626152a7426542425140513120 box36647_6_gram424_run40_eq (run_from_eq row36647Orientation.signs 8 11 0xa0434382a462a342a0424021321082a642962196927676a5a26586a482a491a4618431849264 box36647_6_gram424_run48_eq (run_from_eq row36647Orientation.signs 8 3 0xa0434382a462a342a0424021321082a6429621969276 box36647_6_gram424_run56_eq (box36647_6_gram424_run64_eq))))))))

def box36647_6_gram424 : Tree 11 := .close 67 0xa0434382a462a342a0424021321082a642962196927676a5a26586a482a491a46184318492648164a4626152a742654242514051312081a94296216586a492a491a46184a4625042a961425181a92154a4526152a96121a6619491646152425121a6618481a9a9616184615281a921a661949154615242a621a6927676946194a96498649564
private theorem box36647_6_gram424_checked : box36647_6_gram424.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram420_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram424_run (by decide +kernel)

def box36647_6_gram420 : Tree 11 := .split 2 0xa2658654 4 6 (-171787356780043) box36647_6_gram421 box36647_6_gram424
private theorem box36647_6_gram420_checked : box36647_6_gram420.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram410_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram420_run box36647_6_gram420_left_eq box36647_6_gram420_right_eq box36647_6_gram421_checked box36647_6_gram424_checked

def box36647_6_gram410 : Tree 11 := .split 3 0x9154a4517451 5 6 (70029626330934) box36647_6_gram411 box36647_6_gram420
theorem box36647_6_gram410_checked : box36647_6_gram410.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram388_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram410_run box36647_6_gram410_left_eq box36647_6_gram410_right_eq box36647_6_gram411_checked box36647_6_gram420_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
