module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box09.Bounds

/-! # Gram checks for row 30498 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram22_left.bind (run row30498Orientation.signs 12 0xa38232a0a38232a0a382a07232a070a250a2a382a082a072))).map Grid.toRows)
private def box30498_9_gram23_run0 : Option (Grid 12) := box30498_9_gram23_run0Rows.map Grid.ofRows
private theorem box30498_9_gram23_run0_eq : (box30498_9_gram22_left.bind (run row30498Orientation.signs 12 0xa38232a0a38232a0a382a07232a070a250a2a382a082a072)) = box30498_9_gram23_run0 := by decide +kernel

private theorem box30498_9_gram23_run : box30498_9_gram22_left.bind (run row30498Orientation.signs 12 0xa38232a0a38232a0a382a07232a070a250a2a382a082a072) = box30498_9_gram23_run0 :=
  box30498_9_gram23_run0_eq

private def box30498_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram23_run0 0 0 5 10 (80158180435888) false).map Grid.toRows)
private def box30498_9_gram23_left : Option (Grid 12) := box30498_9_gram23_leftRows.map Grid.ofRows
private theorem box30498_9_gram23_left_eq : splitChild? row30498Orientation.signs box30498_9_gram23_run0 0 0 5 10 (80158180435888) false = box30498_9_gram23_left := by decide +kernel

private def box30498_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram23_run0 0 0 5 10 (80158180435888) true).map Grid.toRows)
private def box30498_9_gram23_right : Option (Grid 12) := box30498_9_gram23_rightRows.map Grid.ofRows
private theorem box30498_9_gram23_right_eq : splitChild? row30498Orientation.signs box30498_9_gram23_run0 0 0 5 10 (80158180435888) true = box30498_9_gram23_right := by decide +kernel

private def box30498_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram23_left.bind (run row30498Orientation.signs 4 0x65a050a8b7a5b2a5))).map Grid.toRows)
private def box30498_9_gram24_run0 : Option (Grid 12) := box30498_9_gram24_run0Rows.map Grid.ofRows
private theorem box30498_9_gram24_run0_eq : (box30498_9_gram23_left.bind (run row30498Orientation.signs 4 0x65a050a8b7a5b2a5)) = box30498_9_gram24_run0 := by decide +kernel

private theorem box30498_9_gram24_run : box30498_9_gram23_left.bind (run row30498Orientation.signs 4 0x65a050a8b7a5b2a5) = box30498_9_gram24_run0 :=
  box30498_9_gram24_run0_eq

private def box30498_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram24_run0 0 0 2 10 (-103427988558199) false).map Grid.toRows)
private def box30498_9_gram24_left : Option (Grid 12) := box30498_9_gram24_leftRows.map Grid.ofRows
private theorem box30498_9_gram24_left_eq : splitChild? row30498Orientation.signs box30498_9_gram24_run0 0 0 2 10 (-103427988558199) false = box30498_9_gram24_left := by decide +kernel

private def box30498_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram24_run0 0 0 2 10 (-103427988558199) true).map Grid.toRows)
private def box30498_9_gram24_right : Option (Grid 12) := box30498_9_gram24_rightRows.map Grid.ofRows
private theorem box30498_9_gram24_right_eq : splitChild? row30498Orientation.signs box30498_9_gram24_run0 0 0 2 10 (-103427988558199) true = box30498_9_gram24_right := by decide +kernel

private def box30498_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram24_left.bind (run row30498Orientation.signs 32 0x32a992a732a792b6b2a696b5b2a5ba9595a4a954a953a382547132a09630a3206320712053a895b732a7549790a5a954a38263827562a0327032547132a02150a930a320712050a895b732a7806365a2a3826382a082608263726072b762703265a082a032a0215050a832a7b2a6b2a576a275a280a250a2a382a082a07282a032a0))).map Grid.toRows)
private def box30498_9_gram25_run0 : Option (Grid 12) := box30498_9_gram25_run0Rows.map Grid.ofRows
private theorem box30498_9_gram25_run0_eq : (box30498_9_gram24_left.bind (run row30498Orientation.signs 32 0x32a992a732a792b6b2a696b5b2a5ba9595a4a954a953a382547132a09630a3206320712053a895b732a7549790a5a954a38263827562a0327032547132a02150a930a320712050a895b732a7806365a2a3826382a082608263726072b762703265a082a032a0215050a832a7b2a6b2a576a275a280a250a2a382a082a07282a032a0)) = box30498_9_gram25_run0 := by decide +kernel

private def box30498_9_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram25_run0.bind (run row30498Orientation.signs 32 0x32a992a732a792b6b2a696b5b2a5ba9595a4a954a953a382547132a09630a3206320712053a895b732a7549790a5a954a38263827562a0327032547132a02150a930))).map Grid.toRows)
private def box30498_9_gram25_run32 : Option (Grid 12) := box30498_9_gram25_run32Rows.map Grid.ofRows
private theorem box30498_9_gram25_run32_eq : (box30498_9_gram25_run0.bind (run row30498Orientation.signs 32 0x32a992a732a792b6b2a696b5b2a5ba9595a4a954a953a382547132a09630a3206320712053a895b732a7549790a5a954a38263827562a0327032547132a02150a930)) = box30498_9_gram25_run32 := by decide +kernel

private def box30498_9_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram25_run32.bind (run row30498Orientation.signs 1 0x32a9))).map Grid.toRows)
private def box30498_9_gram25_run64 : Option (Grid 12) := box30498_9_gram25_run64Rows.map Grid.ofRows
private theorem box30498_9_gram25_run64_eq : (box30498_9_gram25_run32.bind (run row30498Orientation.signs 1 0x32a9)) = box30498_9_gram25_run64 := by decide +kernel

private theorem box30498_9_gram25_run : box30498_9_gram24_left.bind (run row30498Orientation.signs 65 0x32a992a732a792b6b2a696b5b2a5ba9595a4a954a953a382547132a09630a3206320712053a895b732a7549790a5a954a38263827562a0327032547132a02150a930a320712050a895b732a7806365a2a3826382a082608263726072b762703265a082a032a0215050a832a7b2a6b2a576a275a280a250a2a382a082a07282a032a0) = box30498_9_gram25_run64 :=
  run_from_eq row30498Orientation.signs 32 33 0x32a992a732a792b6b2a696b5b2a5ba9595a4a954a953a382547132a09630a3206320712053a895b732a7549790a5a954a38263827562a0327032547132a02150a930a320712050a895b732a7806365a2a3826382a082608263726072b762703265a082a032a0215050a832a7b2a6b2a576a275a280a250a2a382a082a07282a032a0 box30498_9_gram25_run0_eq (run_from_eq row30498Orientation.signs 32 1 0x32a992a732a792b6b2a696b5b2a5ba9595a4a954a953a382547132a09630a3206320712053a895b732a7549790a5a954a38263827562a0327032547132a02150a930 box30498_9_gram25_run32_eq (box30498_9_gram25_run64_eq))

def box30498_9_gram25 : Tree 12 := .close 65 0x32a992a732a792b6b2a696b5b2a5ba9595a4a954a953a382547132a09630a3206320712053a895b732a7549790a5a954a38263827562a0327032547132a02150a930a320712050a895b732a7806365a2a3826382a082608263726072b762703265a082a032a0215050a832a7b2a6b2a576a275a280a250a2a382a082a07282a032a0
private theorem box30498_9_gram25_checked : box30498_9_gram25.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram24_left = true :=
  Tree.checkToFrom_close_eq box30498_9_gram25_run (by decide +kernel)

private def box30498_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram24_right.bind (run row30498Orientation.signs 32 0xa05454714051504154b7b49774a571a540a5b795b475a1b4b7949574547150417120b497549774a571a521a5b475b175a175a19454717120549740a674a571a564759175a194547121505041549740a674a571a56475a1759175a194719454714051549774a5a97591755471712095b770a2a08260826072ba62b7627562215050a882a5b26576a265a250a2a072))).map Grid.toRows)
private def box30498_9_gram26_run0 : Option (Grid 12) := box30498_9_gram26_run0Rows.map Grid.ofRows
private theorem box30498_9_gram26_run0_eq : (box30498_9_gram24_right.bind (run row30498Orientation.signs 32 0xa05454714051504154b7b49774a571a540a5b795b475a1b4b7949574547150417120b497549774a571a521a5b475b175a175a19454717120549740a674a571a564759175a194547121505041549740a674a571a56475a1759175a194719454714051549774a5a97591755471712095b770a2a08260826072ba62b7627562215050a882a5b26576a265a250a2a072)) = box30498_9_gram26_run0 := by decide +kernel

private def box30498_9_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram26_run0.bind (run row30498Orientation.signs 32 0xa05454714051504154b7b49774a571a540a5b795b475a1b4b7949574547150417120b497549774a571a521a5b475b175a175a19454717120549740a674a571a564759175a1945471215050415497))).map Grid.toRows)
private def box30498_9_gram26_run32 : Option (Grid 12) := box30498_9_gram26_run32Rows.map Grid.ofRows
private theorem box30498_9_gram26_run32_eq : (box30498_9_gram26_run0.bind (run row30498Orientation.signs 32 0xa05454714051504154b7b49774a571a540a5b795b475a1b4b7949574547150417120b497549774a571a521a5b475b175a175a19454717120549740a674a571a564759175a1945471215050415497)) = box30498_9_gram26_run32 := by decide +kernel

private def box30498_9_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram26_run32.bind (run row30498Orientation.signs 7 0xa05454714051504154b7b49774a5))).map Grid.toRows)
private def box30498_9_gram26_run64 : Option (Grid 12) := box30498_9_gram26_run64Rows.map Grid.ofRows
private theorem box30498_9_gram26_run64_eq : (box30498_9_gram26_run32.bind (run row30498Orientation.signs 7 0xa05454714051504154b7b49774a5)) = box30498_9_gram26_run64 := by decide +kernel

private theorem box30498_9_gram26_run : box30498_9_gram24_right.bind (run row30498Orientation.signs 71 0xa05454714051504154b7b49774a571a540a5b795b475a1b4b7949574547150417120b497549774a571a521a5b475b175a175a19454717120549740a674a571a564759175a194547121505041549740a674a571a56475a1759175a194719454714051549774a5a97591755471712095b770a2a08260826072ba62b7627562215050a882a5b26576a265a250a2a072) = box30498_9_gram26_run64 :=
  run_from_eq row30498Orientation.signs 32 39 0xa05454714051504154b7b49774a571a540a5b795b475a1b4b7949574547150417120b497549774a571a521a5b475b175a175a19454717120549740a674a571a564759175a194547121505041549740a674a571a56475a1759175a194719454714051549774a5a97591755471712095b770a2a08260826072ba62b7627562215050a882a5b26576a265a250a2a072 box30498_9_gram26_run0_eq (run_from_eq row30498Orientation.signs 32 7 0xa05454714051504154b7b49774a571a540a5b795b475a1b4b7949574547150417120b497549774a571a521a5b475b175a175a19454717120549740a674a571a564759175a1945471215050415497 box30498_9_gram26_run32_eq (box30498_9_gram26_run64_eq))

def box30498_9_gram26 : Tree 12 := .close 71 0xa05454714051504154b7b49774a571a540a5b795b475a1b4b7949574547150417120b497549774a571a521a5b475b175a175a19454717120549740a674a571a564759175a194547121505041549740a674a571a56475a1759175a194719454714051549774a5a97591755471712095b770a2a08260826072ba62b7627562215050a882a5b26576a265a250a2a072
private theorem box30498_9_gram26_checked : box30498_9_gram26.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram24_right = true :=
  Tree.checkToFrom_close_eq box30498_9_gram26_run (by decide +kernel)

def box30498_9_gram24 : Tree 12 := .split 4 0x65a050a8b7a5b2a5 2 10 (-103427988558199) box30498_9_gram25 box30498_9_gram26
private theorem box30498_9_gram24_checked : box30498_9_gram24.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram23_left = true :=
  Tree.checkToFrom_split_eq box30498_9_gram24_run box30498_9_gram24_left_eq box30498_9_gram24_right_eq box30498_9_gram25_checked box30498_9_gram26_checked

private def box30498_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram23_right.bind (run row30498Orientation.signs 6 0xb052215050a8b7a5b2a550a2))).map Grid.toRows)
private def box30498_9_gram27_run0 : Option (Grid 12) := box30498_9_gram27_run0Rows.map Grid.ofRows
private theorem box30498_9_gram27_run0_eq : (box30498_9_gram23_right.bind (run row30498Orientation.signs 6 0xb052215050a8b7a5b2a550a2)) = box30498_9_gram27_run0 := by decide +kernel

private theorem box30498_9_gram27_run : box30498_9_gram23_right.bind (run row30498Orientation.signs 6 0xb052215050a8b7a5b2a550a2) = box30498_9_gram27_run0 :=
  box30498_9_gram27_run0_eq

private def box30498_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram27_run0 0 0 2 10 (-103427988558199) false).map Grid.toRows)
private def box30498_9_gram27_left : Option (Grid 12) := box30498_9_gram27_leftRows.map Grid.ofRows
private theorem box30498_9_gram27_left_eq : splitChild? row30498Orientation.signs box30498_9_gram27_run0 0 0 2 10 (-103427988558199) false = box30498_9_gram27_left := by decide +kernel

private def box30498_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram27_run0 0 0 2 10 (-103427988558199) true).map Grid.toRows)
private def box30498_9_gram27_right : Option (Grid 12) := box30498_9_gram27_rightRows.map Grid.ofRows
private theorem box30498_9_gram27_right_eq : splitChild? row30498Orientation.signs box30498_9_gram27_run0 0 0 2 10 (-103427988558199) true = box30498_9_gram27_right := by decide +kernel

private def box30498_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram27_left.bind (run row30498Orientation.signs 32 0x321031b93186218681b5b8a5b1a591a581a5b395a1959175a1b471b495a4b1a491a461a4a194a95464a3a953a3826382b3627532b4715471a1b071b061b0b8a086a082a032a0ba60a3206320712053a895b754b791b732a7b4978063a3826382a082608263726072b7626152b052703271b065a082a032a071502150a320712050a832a7b2a6b2a5b0a576a280a270a250a2a382a082a07282a032a0))).map Grid.toRows)
private def box30498_9_gram28_run0 : Option (Grid 12) := box30498_9_gram28_run0Rows.map Grid.ofRows
private theorem box30498_9_gram28_run0_eq : (box30498_9_gram27_left.bind (run row30498Orientation.signs 32 0x321031b93186218681b5b8a5b1a591a581a5b395a1959175a1b471b495a4b1a491a461a4a194a95464a3a953a3826382b3627532b4715471a1b071b061b0b8a086a082a032a0ba60a3206320712053a895b754b791b732a7b4978063a3826382a082608263726072b7626152b052703271b065a082a032a071502150a320712050a832a7b2a6b2a5b0a576a280a270a250a2a382a082a07282a032a0)) = box30498_9_gram28_run0 := by decide +kernel

private def box30498_9_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram28_run0.bind (run row30498Orientation.signs 32 0x321031b93186218681b5b8a5b1a591a581a5b395a1959175a1b471b495a4b1a491a461a4a194a95464a3a953a3826382b3627532b4715471a1b071b061b0b8a086a082a032a0ba60a3206320712053a895b754b791b732a7b4978063))).map Grid.toRows)
private def box30498_9_gram28_run32 : Option (Grid 12) := box30498_9_gram28_run32Rows.map Grid.ofRows
private theorem box30498_9_gram28_run32_eq : (box30498_9_gram28_run0.bind (run row30498Orientation.signs 32 0x321031b93186218681b5b8a5b1a591a581a5b395a1959175a1b471b495a4b1a491a461a4a194a95464a3a953a3826382b3627532b4715471a1b071b061b0b8a086a082a032a0ba60a3206320712053a895b754b791b732a7b4978063)) = box30498_9_gram28_run32 := by decide +kernel

private def box30498_9_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram28_run32.bind (run row30498Orientation.signs 14 0x321031b93186218681b5b8a5b1a591a581a5b395a1959175a1b471b4))).map Grid.toRows)
private def box30498_9_gram28_run64 : Option (Grid 12) := box30498_9_gram28_run64Rows.map Grid.ofRows
private theorem box30498_9_gram28_run64_eq : (box30498_9_gram28_run32.bind (run row30498Orientation.signs 14 0x321031b93186218681b5b8a5b1a591a581a5b395a1959175a1b471b4)) = box30498_9_gram28_run64 := by decide +kernel

private theorem box30498_9_gram28_run : box30498_9_gram27_left.bind (run row30498Orientation.signs 78 0x321031b93186218681b5b8a5b1a591a581a5b395a1959175a1b471b495a4b1a491a461a4a194a95464a3a953a3826382b3627532b4715471a1b071b061b0b8a086a082a032a0ba60a3206320712053a895b754b791b732a7b4978063a3826382a082608263726072b7626152b052703271b065a082a032a071502150a320712050a832a7b2a6b2a5b0a576a280a270a250a2a382a082a07282a032a0) = box30498_9_gram28_run64 :=
  run_from_eq row30498Orientation.signs 32 46 0x321031b93186218681b5b8a5b1a591a581a5b395a1959175a1b471b495a4b1a491a461a4a194a95464a3a953a3826382b3627532b4715471a1b071b061b0b8a086a082a032a0ba60a3206320712053a895b754b791b732a7b4978063a3826382a082608263726072b7626152b052703271b065a082a032a071502150a320712050a832a7b2a6b2a5b0a576a280a270a250a2a382a082a07282a032a0 box30498_9_gram28_run0_eq (run_from_eq row30498Orientation.signs 32 14 0x321031b93186218681b5b8a5b1a591a581a5b395a1959175a1b471b495a4b1a491a461a4a194a95464a3a953a3826382b3627532b4715471a1b071b061b0b8a086a082a032a0ba60a3206320712053a895b754b791b732a7b4978063 box30498_9_gram28_run32_eq (box30498_9_gram28_run64_eq))

def box30498_9_gram28 : Tree 12 := .close 78 0x321031b93186218681b5b8a5b1a591a581a5b395a1959175a1b471b495a4b1a491a461a4a194a95464a3a953a3826382b3627532b4715471a1b071b061b0b8a086a082a032a0ba60a3206320712053a895b754b791b732a7b4978063a3826382a082608263726072b7626152b052703271b065a082a032a071502150a320712050a832a7b2a6b2a5b0a576a280a270a250a2a382a082a07282a032a0
private theorem box30498_9_gram28_checked : box30498_9_gram28.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram27_left = true :=
  Tree.checkToFrom_close_eq box30498_9_gram28_run (by decide +kernel)

private def box30498_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram27_right.bind (run row30498Orientation.signs 9 0x6072b7628762b8a076a270a250a2a072ba62))).map Grid.toRows)
private def box30498_9_gram29_run0 : Option (Grid 12) := box30498_9_gram29_run0Rows.map Grid.ofRows
private theorem box30498_9_gram29_run0_eq : (box30498_9_gram27_right.bind (run row30498Orientation.signs 9 0x6072b7628762b8a076a270a250a2a072ba62)) = box30498_9_gram29_run0 := by decide +kernel

private theorem box30498_9_gram29_run : box30498_9_gram27_right.bind (run row30498Orientation.signs 9 0x6072b7628762b8a076a270a250a2a072ba62) = box30498_9_gram29_run0 :=
  box30498_9_gram29_run0_eq

private def box30498_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram29_run0 0 0 5 10 (89631642698217) false).map Grid.toRows)
private def box30498_9_gram29_left : Option (Grid 12) := box30498_9_gram29_leftRows.map Grid.ofRows
private theorem box30498_9_gram29_left_eq : splitChild? row30498Orientation.signs box30498_9_gram29_run0 0 0 5 10 (89631642698217) false = box30498_9_gram29_left := by decide +kernel

private def box30498_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram29_run0 0 0 5 10 (89631642698217) true).map Grid.toRows)
private def box30498_9_gram29_right : Option (Grid 12) := box30498_9_gram29_rightRows.map Grid.ofRows
private theorem box30498_9_gram29_right_eq : splitChild? row30498Orientation.signs box30498_9_gram29_run0 0 0 5 10 (89631642698217) true = box30498_9_gram29_right := by decide +kernel

private def box30498_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram29_left.bind (run row30498Orientation.signs 32 0xb7a9a975a9545471ba60712071949574b0525471b04121507120b1759175719450412150712040a69175719450416480215040a684a59175719454715041648040a684a59175719454716480712084a5917571947150215054109175719484a2504142a640a6647591755471405186a0541040ba549780734051712095b7b497549787a570a2a0826082b7627562b052215050a895b7b7a5b2a582a5a97575a265a265a0))).map Grid.toRows)
private def box30498_9_gram30_run0 : Option (Grid 12) := box30498_9_gram30_run0Rows.map Grid.ofRows
private theorem box30498_9_gram30_run0_eq : (box30498_9_gram29_left.bind (run row30498Orientation.signs 32 0xb7a9a975a9545471ba60712071949574b0525471b04121507120b1759175719450412150712040a69175719450416480215040a684a59175719454715041648040a684a59175719454716480712084a5917571947150215054109175719484a2504142a640a6647591755471405186a0541040ba549780734051712095b7b497549787a570a2a0826082b7627562b052215050a895b7b7a5b2a582a5a97575a265a265a0)) = box30498_9_gram30_run0 := by decide +kernel

private def box30498_9_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram30_run0.bind (run row30498Orientation.signs 32 0xb7a9a975a9545471ba60712071949574b0525471b04121507120b1759175719450412150712040a69175719450416480215040a684a59175719454715041648040a684a59175719454716480712084a5917571947150215054109175719484a2504142a6))).map Grid.toRows)
private def box30498_9_gram30_run32 : Option (Grid 12) := box30498_9_gram30_run32Rows.map Grid.ofRows
private theorem box30498_9_gram30_run32_eq : (box30498_9_gram30_run0.bind (run row30498Orientation.signs 32 0xb7a9a975a9545471ba60712071949574b0525471b04121507120b1759175719450412150712040a69175719450416480215040a684a59175719454715041648040a684a59175719454716480712084a5917571947150215054109175719484a2504142a6)) = box30498_9_gram30_run32 := by decide +kernel

private def box30498_9_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram30_run32.bind (run row30498Orientation.signs 18 0xb7a9a975a9545471ba60712071949574b0525471b04121507120b1759175719450412150))).map Grid.toRows)
private def box30498_9_gram30_run64 : Option (Grid 12) := box30498_9_gram30_run64Rows.map Grid.ofRows
private theorem box30498_9_gram30_run64_eq : (box30498_9_gram30_run32.bind (run row30498Orientation.signs 18 0xb7a9a975a9545471ba60712071949574b0525471b04121507120b1759175719450412150)) = box30498_9_gram30_run64 := by decide +kernel

private theorem box30498_9_gram30_run : box30498_9_gram29_left.bind (run row30498Orientation.signs 82 0xb7a9a975a9545471ba60712071949574b0525471b04121507120b1759175719450412150712040a69175719450416480215040a684a59175719454715041648040a684a59175719454716480712084a5917571947150215054109175719484a2504142a640a6647591755471405186a0541040ba549780734051712095b7b497549787a570a2a0826082b7627562b052215050a895b7b7a5b2a582a5a97575a265a265a0) = box30498_9_gram30_run64 :=
  run_from_eq row30498Orientation.signs 32 50 0xb7a9a975a9545471ba60712071949574b0525471b04121507120b1759175719450412150712040a69175719450416480215040a684a59175719454715041648040a684a59175719454716480712084a5917571947150215054109175719484a2504142a640a6647591755471405186a0541040ba549780734051712095b7b497549787a570a2a0826082b7627562b052215050a895b7b7a5b2a582a5a97575a265a265a0 box30498_9_gram30_run0_eq (run_from_eq row30498Orientation.signs 32 18 0xb7a9a975a9545471ba60712071949574b0525471b04121507120b1759175719450412150712040a69175719450416480215040a684a59175719454715041648040a684a59175719454716480712084a5917571947150215054109175719484a2504142a6 box30498_9_gram30_run32_eq (box30498_9_gram30_run64_eq))

private def box30498_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram30_run64 0 0 2 10 (-97705804151322) false).map Grid.toRows)
private def box30498_9_gram30_left : Option (Grid 12) := box30498_9_gram30_leftRows.map Grid.ofRows
private theorem box30498_9_gram30_left_eq : splitChild? row30498Orientation.signs box30498_9_gram30_run64 0 0 2 10 (-97705804151322) false = box30498_9_gram30_left := by decide +kernel

private def box30498_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram30_run64 0 0 2 10 (-97705804151322) true).map Grid.toRows)
private def box30498_9_gram30_right : Option (Grid 12) := box30498_9_gram30_rightRows.map Grid.ofRows
private theorem box30498_9_gram30_right_eq : splitChild? row30498Orientation.signs box30498_9_gram30_run64 0 0 2 10 (-97705804151322) true = box30498_9_gram30_right := by decide +kernel

private def box30498_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram30_left.bind (run row30498Orientation.signs 15 0x50a440515041541054b7b49740a66475b76576a275a265a250a2a082a072))).map Grid.toRows)
private def box30498_9_gram31_run0 : Option (Grid 12) := box30498_9_gram31_run0Rows.map Grid.ofRows
private theorem box30498_9_gram31_run0_eq : (box30498_9_gram30_left.bind (run row30498Orientation.signs 15 0x50a440515041541054b7b49740a66475b76576a275a265a250a2a082a072)) = box30498_9_gram31_run0 := by decide +kernel

private theorem box30498_9_gram31_run : box30498_9_gram30_left.bind (run row30498Orientation.signs 15 0x50a440515041541054b7b49740a66475b76576a275a265a250a2a082a072) = box30498_9_gram31_run0 :=
  box30498_9_gram31_run0_eq

def box30498_9_gram31 : Tree 12 := .close 15 0x50a440515041541054b7b49740a66475b76576a275a265a250a2a082a072
private theorem box30498_9_gram31_checked : box30498_9_gram31.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram30_left = true :=
  Tree.checkToFrom_close_eq box30498_9_gram31_run (by decide +kernel)

private def box30498_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram30_right.bind (run row30498Orientation.signs 12 0xa0544051504154b7b49774a5b76576a275a265a250a2a072))).map Grid.toRows)
private def box30498_9_gram32_run0 : Option (Grid 12) := box30498_9_gram32_run0Rows.map Grid.ofRows
private theorem box30498_9_gram32_run0_eq : (box30498_9_gram30_right.bind (run row30498Orientation.signs 12 0xa0544051504154b7b49774a5b76576a275a265a250a2a072)) = box30498_9_gram32_run0 := by decide +kernel

private theorem box30498_9_gram32_run : box30498_9_gram30_right.bind (run row30498Orientation.signs 12 0xa0544051504154b7b49774a5b76576a275a265a250a2a072) = box30498_9_gram32_run0 :=
  box30498_9_gram32_run0_eq

def box30498_9_gram32 : Tree 12 := .close 12 0xa0544051504154b7b49774a5b76576a275a265a250a2a072
private theorem box30498_9_gram32_checked : box30498_9_gram32.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram30_right = true :=
  Tree.checkToFrom_close_eq box30498_9_gram32_run (by decide +kernel)

def box30498_9_gram30 : Tree 12 := .split 82 0xb7a9a975a9545471ba60712071949574b0525471b04121507120b1759175719450412150712040a69175719450416480215040a684a59175719454715041648040a684a59175719454716480712084a5917571947150215054109175719484a2504142a640a6647591755471405186a0541040ba549780734051712095b7b497549787a570a2a0826082b7627562b052215050a895b7b7a5b2a582a5a97575a265a265a0 2 10 (-97705804151322) box30498_9_gram31 box30498_9_gram32
private theorem box30498_9_gram30_checked : box30498_9_gram30.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram29_left = true :=
  Tree.checkToFrom_split_eq box30498_9_gram30_run box30498_9_gram30_left_eq box30498_9_gram30_right_eq box30498_9_gram31_checked box30498_9_gram32_checked

private def box30498_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram29_right.bind (run row30498Orientation.signs 32 0xa052504154b7b49740a6b7957495b485957484a274a260527542a042504164a042a07450541040a6a05260524051504140a664a254a2a0826082405154ba42a682b5b8a5b4a542a56475547171b0ba607120541040ba95b7b497b762b0524051ba60215050a8b7a5b2a5b0a565a250a2))).map Grid.toRows)
private def box30498_9_gram33_run0 : Option (Grid 12) := box30498_9_gram33_run0Rows.map Grid.ofRows
private theorem box30498_9_gram33_run0_eq : (box30498_9_gram29_right.bind (run row30498Orientation.signs 32 0xa052504154b7b49740a6b7957495b485957484a274a260527542a042504164a042a07450541040a6a05260524051504140a664a254a2a0826082405154ba42a682b5b8a5b4a542a56475547171b0ba607120541040ba95b7b497b762b0524051ba60215050a8b7a5b2a5b0a565a250a2)) = box30498_9_gram33_run0 := by decide +kernel

private def box30498_9_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram33_run0.bind (run row30498Orientation.signs 24 0xa052504154b7b49740a6b7957495b485957484a274a260527542a042504164a042a07450541040a6a052605240515041))).map Grid.toRows)
private def box30498_9_gram33_run32 : Option (Grid 12) := box30498_9_gram33_run32Rows.map Grid.ofRows
private theorem box30498_9_gram33_run32_eq : (box30498_9_gram33_run0.bind (run row30498Orientation.signs 24 0xa052504154b7b49740a6b7957495b485957484a274a260527542a042504164a042a07450541040a6a052605240515041)) = box30498_9_gram33_run32 := by decide +kernel

private theorem box30498_9_gram33_run : box30498_9_gram29_right.bind (run row30498Orientation.signs 56 0xa052504154b7b49740a6b7957495b485957484a274a260527542a042504164a042a07450541040a6a05260524051504140a664a254a2a0826082405154ba42a682b5b8a5b4a542a56475547171b0ba607120541040ba95b7b497b762b0524051ba60215050a8b7a5b2a5b0a565a250a2) = box30498_9_gram33_run32 :=
  run_from_eq row30498Orientation.signs 32 24 0xa052504154b7b49740a6b7957495b485957484a274a260527542a042504164a042a07450541040a6a05260524051504140a664a254a2a0826082405154ba42a682b5b8a5b4a542a56475547171b0ba607120541040ba95b7b497b762b0524051ba60215050a8b7a5b2a5b0a565a250a2 box30498_9_gram33_run0_eq (box30498_9_gram33_run32_eq)

def box30498_9_gram33 : Tree 12 := .close 56 0xa052504154b7b49740a6b7957495b485957484a274a260527542a042504164a042a07450541040a6a05260524051504140a664a254a2a0826082405154ba42a682b5b8a5b4a542a56475547171b0ba607120541040ba95b7b497b762b0524051ba60215050a8b7a5b2a5b0a565a250a2
private theorem box30498_9_gram33_checked : box30498_9_gram33.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram29_right = true :=
  Tree.checkToFrom_close_eq box30498_9_gram33_run (by decide +kernel)

def box30498_9_gram29 : Tree 12 := .split 9 0x6072b7628762b8a076a270a250a2a072ba62 5 10 (89631642698217) box30498_9_gram30 box30498_9_gram33
private theorem box30498_9_gram29_checked : box30498_9_gram29.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram27_right = true :=
  Tree.checkToFrom_split_eq box30498_9_gram29_run box30498_9_gram29_left_eq box30498_9_gram29_right_eq box30498_9_gram30_checked box30498_9_gram33_checked

def box30498_9_gram27 : Tree 12 := .split 6 0xb052215050a8b7a5b2a550a2 2 10 (-103427988558199) box30498_9_gram28 box30498_9_gram29
private theorem box30498_9_gram27_checked : box30498_9_gram27.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram23_right = true :=
  Tree.checkToFrom_split_eq box30498_9_gram27_run box30498_9_gram27_left_eq box30498_9_gram27_right_eq box30498_9_gram28_checked box30498_9_gram29_checked

def box30498_9_gram23 : Tree 12 := .split 12 0xa38232a0a38232a0a382a07232a070a250a2a382a082a072 5 10 (80158180435888) box30498_9_gram24 box30498_9_gram27
theorem box30498_9_gram23_checked : box30498_9_gram23.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram22_left = true :=
  Tree.checkToFrom_split_eq box30498_9_gram23_run box30498_9_gram23_left_eq box30498_9_gram23_right_eq box30498_9_gram24_checked box30498_9_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
