module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box09.Bounds

/-! # Gram checks for row 27919 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram45_left.bind (run row27919Orientation.signs 1 0x8271))).map Grid.toRows)
private def box27919_9_gram46_run0 : Option (Grid 12) := box27919_9_gram46_run0Rows.map Grid.ofRows
private theorem box27919_9_gram46_run0_eq : (box27919_9_gram45_left.bind (run row27919Orientation.signs 1 0x8271)) = box27919_9_gram46_run0 := by decide +kernel

private theorem box27919_9_gram46_run : box27919_9_gram45_left.bind (run row27919Orientation.signs 1 0x8271) = box27919_9_gram46_run0 :=
  box27919_9_gram46_run0_eq

private def box27919_9_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram46_run0 0 0 3 7 (57848313489274) false).map Grid.toRows)
private def box27919_9_gram46_left : Option (Grid 12) := box27919_9_gram46_leftRows.map Grid.ofRows
private theorem box27919_9_gram46_left_eq : splitChild? row27919Orientation.signs box27919_9_gram46_run0 0 0 3 7 (57848313489274) false = box27919_9_gram46_left := by decide +kernel

private def box27919_9_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram46_run0 0 0 3 7 (57848313489274) true).map Grid.toRows)
private def box27919_9_gram46_right : Option (Grid 12) := box27919_9_gram46_rightRows.map Grid.ofRows
private theorem box27919_9_gram46_right_eq : splitChild? row27919Orientation.signs box27919_9_gram46_run0 0 0 3 7 (57848313489274) true = box27919_9_gram46_right := by decide +kernel

private def box27919_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram46_left.bind (run row27919Orientation.signs 4 0x8541437581732173))).map Grid.toRows)
private def box27919_9_gram47_run0 : Option (Grid 12) := box27919_9_gram47_run0Rows.map Grid.ofRows
private theorem box27919_9_gram47_run0_eq : (box27919_9_gram46_left.bind (run row27919Orientation.signs 4 0x8541437581732173)) = box27919_9_gram47_run0 := by decide +kernel

private theorem box27919_9_gram47_run : box27919_9_gram46_left.bind (run row27919Orientation.signs 4 0x8541437581732173) = box27919_9_gram47_run0 :=
  box27919_9_gram47_run0_eq

private def box27919_9_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram47_run0 0 0 1 7 (-103427988558199) false).map Grid.toRows)
private def box27919_9_gram47_left : Option (Grid 12) := box27919_9_gram47_leftRows.map Grid.ofRows
private theorem box27919_9_gram47_left_eq : splitChild? row27919Orientation.signs box27919_9_gram47_run0 0 0 1 7 (-103427988558199) false = box27919_9_gram47_left := by decide +kernel

private def box27919_9_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram47_run0 0 0 1 7 (-103427988558199) true).map Grid.toRows)
private def box27919_9_gram47_right : Option (Grid 12) := box27919_9_gram47_rightRows.map Grid.ofRows
private theorem box27919_9_gram47_right_eq : splitChild? row27919Orientation.signs box27919_9_gram47_run0 0 0 1 7 (-103427988558199) true = box27919_9_gram47_right := by decide +kernel

private def box27919_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram47_left.bind (run row27919Orientation.signs 32 0xa062a0323271a03160212130321061a832a5a395a574a893a593a753a253a352a821a721a590213032a5a395a574a174a593a853a253a062a3526152a790a590a740321052878273a253a053a543a06260525021213032105287a3958273a253a543213032105287a395a543a541a04121303210a394a1948573827391739073507397539453534140313270213032102173547143718271327170313210))).map Grid.toRows)
private def box27919_9_gram48_run0 : Option (Grid 12) := box27919_9_gram48_run0Rows.map Grid.ofRows
private theorem box27919_9_gram48_run0_eq : (box27919_9_gram47_left.bind (run row27919Orientation.signs 32 0xa062a0323271a03160212130321061a832a5a395a574a893a593a753a253a352a821a721a590213032a5a395a574a174a593a853a253a062a3526152a790a590a740321052878273a253a053a543a06260525021213032105287a3958273a253a543213032105287a395a543a541a04121303210a394a1948573827391739073507397539453534140313270213032102173547143718271327170313210)) = box27919_9_gram48_run0 := by decide +kernel

private def box27919_9_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram48_run0.bind (run row27919Orientation.signs 32 0xa062a0323271a03160212130321061a832a5a395a574a893a593a753a253a352a821a721a590213032a5a395a574a174a593a853a253a062a3526152a790a590a740321052878273a253a053a543a06260525021213032105287a3958273))).map Grid.toRows)
private def box27919_9_gram48_run32 : Option (Grid 12) := box27919_9_gram48_run32Rows.map Grid.ofRows
private theorem box27919_9_gram48_run32_eq : (box27919_9_gram48_run0.bind (run row27919Orientation.signs 32 0xa062a0323271a03160212130321061a832a5a395a574a893a593a753a253a352a821a721a590213032a5a395a574a174a593a853a253a062a3526152a790a590a740321052878273a253a053a543a06260525021213032105287a3958273)) = box27919_9_gram48_run32 := by decide +kernel

private def box27919_9_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram48_run32.bind (run row27919Orientation.signs 15 0xa062a0323271a03160212130321061a832a5a395a574a893a593a753a253))).map Grid.toRows)
private def box27919_9_gram48_run64 : Option (Grid 12) := box27919_9_gram48_run64Rows.map Grid.ofRows
private theorem box27919_9_gram48_run64_eq : (box27919_9_gram48_run32.bind (run row27919Orientation.signs 15 0xa062a0323271a03160212130321061a832a5a395a574a893a593a753a253)) = box27919_9_gram48_run64 := by decide +kernel

private theorem box27919_9_gram48_run : box27919_9_gram47_left.bind (run row27919Orientation.signs 79 0xa062a0323271a03160212130321061a832a5a395a574a893a593a753a253a352a821a721a590213032a5a395a574a174a593a853a253a062a3526152a790a590a740321052878273a253a053a543a06260525021213032105287a3958273a253a543213032105287a395a543a541a04121303210a394a1948573827391739073507397539453534140313270213032102173547143718271327170313210) = box27919_9_gram48_run64 :=
  run_from_eq row27919Orientation.signs 32 47 0xa062a0323271a03160212130321061a832a5a395a574a893a593a753a253a352a821a721a590213032a5a395a574a174a593a853a253a062a3526152a790a590a740321052878273a253a053a543a06260525021213032105287a3958273a253a543213032105287a395a543a541a04121303210a394a1948573827391739073507397539453534140313270213032102173547143718271327170313210 box27919_9_gram48_run0_eq (run_from_eq row27919Orientation.signs 32 15 0xa062a0323271a03160212130321061a832a5a395a574a893a593a753a253a352a821a721a590213032a5a395a574a174a593a853a253a062a3526152a790a590a740321052878273a253a053a543a06260525021213032105287a3958273 box27919_9_gram48_run32_eq (box27919_9_gram48_run64_eq))

def box27919_9_gram48 : Tree 12 := .close 79 0xa062a0323271a03160212130321061a832a5a395a574a893a593a753a253a352a821a721a590213032a5a395a574a174a593a853a253a062a3526152a790a590a740321052878273a253a053a543a06260525021213032105287a3958273a253a543213032105287a395a543a541a04121303210a394a1948573827391739073507397539453534140313270213032102173547143718271327170313210
private theorem box27919_9_gram48_checked : box27919_9_gram48.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram47_left = true :=
  Tree.checkToFrom_close_eq box27919_9_gram48_run (by decide +kernel)

private def box27919_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram47_right.bind (run row27919Orientation.signs 32 0x321032a521a5a395a174a754a793a5935273a253a543a35232a5a395a593a352a574a791a174a7915287a19485738273917321739753945353413270547143717031))).map Grid.toRows)
private def box27919_9_gram49_run0 : Option (Grid 12) := box27919_9_gram49_run0Rows.map Grid.ofRows
private theorem box27919_9_gram49_run0_eq : (box27919_9_gram47_right.bind (run row27919Orientation.signs 32 0x321032a521a5a395a174a754a793a5935273a253a543a35232a5a395a593a352a574a791a174a7915287a19485738273917321739753945353413270547143717031)) = box27919_9_gram49_run0 := by decide +kernel

private def box27919_9_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram49_run0.bind (run row27919Orientation.signs 1 0x3210))).map Grid.toRows)
private def box27919_9_gram49_run32 : Option (Grid 12) := box27919_9_gram49_run32Rows.map Grid.ofRows
private theorem box27919_9_gram49_run32_eq : (box27919_9_gram49_run0.bind (run row27919Orientation.signs 1 0x3210)) = box27919_9_gram49_run32 := by decide +kernel

private theorem box27919_9_gram49_run : box27919_9_gram47_right.bind (run row27919Orientation.signs 33 0x321032a521a5a395a174a754a793a5935273a253a543a35232a5a395a593a352a574a791a174a7915287a19485738273917321739753945353413270547143717031) = box27919_9_gram49_run32 :=
  run_from_eq row27919Orientation.signs 32 1 0x321032a521a5a395a174a754a793a5935273a253a543a35232a5a395a593a352a574a791a174a7915287a19485738273917321739753945353413270547143717031 box27919_9_gram49_run0_eq (box27919_9_gram49_run32_eq)

def box27919_9_gram49 : Tree 12 := .close 33 0x321032a521a5a395a174a754a793a5935273a253a543a35232a5a395a593a352a574a791a174a7915287a19485738273917321739753945353413270547143717031
private theorem box27919_9_gram49_checked : box27919_9_gram49.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram47_right = true :=
  Tree.checkToFrom_close_eq box27919_9_gram49_run (by decide +kernel)

def box27919_9_gram47 : Tree 12 := .split 4 0x8541437581732173 1 7 (-103427988558199) box27919_9_gram48 box27919_9_gram49
private theorem box27919_9_gram47_checked : box27919_9_gram47.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram46_left = true :=
  Tree.checkToFrom_split_eq box27919_9_gram47_run box27919_9_gram47_left_eq box27919_9_gram47_right_eq box27919_9_gram48_checked box27919_9_gram49_checked

private def box27919_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram46_right.bind (run row27919Orientation.signs 4 0x8541437581735371))).map Grid.toRows)
private def box27919_9_gram50_run0 : Option (Grid 12) := box27919_9_gram50_run0Rows.map Grid.ofRows
private theorem box27919_9_gram50_run0_eq : (box27919_9_gram46_right.bind (run row27919Orientation.signs 4 0x8541437581735371)) = box27919_9_gram50_run0 := by decide +kernel

private theorem box27919_9_gram50_run : box27919_9_gram46_right.bind (run row27919Orientation.signs 4 0x8541437581735371) = box27919_9_gram50_run0 :=
  box27919_9_gram50_run0_eq

private def box27919_9_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram50_run0 0 0 1 7 (-103427988558199) false).map Grid.toRows)
private def box27919_9_gram50_left : Option (Grid 12) := box27919_9_gram50_leftRows.map Grid.ofRows
private theorem box27919_9_gram50_left_eq : splitChild? row27919Orientation.signs box27919_9_gram50_run0 0 0 1 7 (-103427988558199) false = box27919_9_gram50_left := by decide +kernel

private def box27919_9_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram50_run0 0 0 1 7 (-103427988558199) true).map Grid.toRows)
private def box27919_9_gram50_right : Option (Grid 12) := box27919_9_gram50_rightRows.map Grid.ofRows
private theorem box27919_9_gram50_right_eq : splitChild? row27919Orientation.signs box27919_9_gram50_run0 0 0 1 7 (-103427988558199) true = box27919_9_gram50_right := by decide +kernel

private def box27919_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram50_left.bind (run row27919Orientation.signs 25 0x632032106352605221303210528782739853502121303210b37585735073534121303210b175b78154714371827132717031))).map Grid.toRows)
private def box27919_9_gram51_run0 : Option (Grid 12) := box27919_9_gram51_run0Rows.map Grid.ofRows
private theorem box27919_9_gram51_run0_eq : (box27919_9_gram50_left.bind (run row27919Orientation.signs 25 0x632032106352605221303210528782739853502121303210b37585735073534121303210b175b78154714371827132717031)) = box27919_9_gram51_run0 := by decide +kernel

private theorem box27919_9_gram51_run : box27919_9_gram50_left.bind (run row27919Orientation.signs 25 0x632032106352605221303210528782739853502121303210b37585735073534121303210b175b78154714371827132717031) = box27919_9_gram51_run0 :=
  box27919_9_gram51_run0_eq

private def box27919_9_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram51_run0 0 0 3 7 (63603464593834) false).map Grid.toRows)
private def box27919_9_gram51_left : Option (Grid 12) := box27919_9_gram51_leftRows.map Grid.ofRows
private theorem box27919_9_gram51_left_eq : splitChild? row27919Orientation.signs box27919_9_gram51_run0 0 0 3 7 (63603464593834) false = box27919_9_gram51_left := by decide +kernel

private def box27919_9_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram51_run0 0 0 3 7 (63603464593834) true).map Grid.toRows)
private def box27919_9_gram51_right : Option (Grid 12) := box27919_9_gram51_rightRows.map Grid.ofRows
private theorem box27919_9_gram51_right_eq : splitChild? row27919Orientation.signs box27919_9_gram51_run0 0 0 3 7 (63603464593834) true = box27919_9_gram51_right := by decide +kernel

private def box27919_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram51_left.bind (run row27919Orientation.signs 32 0xa174a75454a3a793a593a193a543a352a590a740a395a095a543a0626052a0315287a395a295a574857391739073507397539253a543a791a541534140315287a394a1948573827391739753945343717031))).map Grid.toRows)
private def box27919_9_gram52_run0 : Option (Grid 12) := box27919_9_gram52_run0Rows.map Grid.ofRows
private theorem box27919_9_gram52_run0_eq : (box27919_9_gram51_left.bind (run row27919Orientation.signs 32 0xa174a75454a3a793a593a193a543a352a590a740a395a095a543a0626052a0315287a395a295a574857391739073507397539253a543a791a541534140315287a394a1948573827391739753945343717031)) = box27919_9_gram52_run0 := by decide +kernel

private def box27919_9_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram52_run0.bind (run row27919Orientation.signs 9 0xa174a75454a3a793a593a193a543a352a590))).map Grid.toRows)
private def box27919_9_gram52_run32 : Option (Grid 12) := box27919_9_gram52_run32Rows.map Grid.ofRows
private theorem box27919_9_gram52_run32_eq : (box27919_9_gram52_run0.bind (run row27919Orientation.signs 9 0xa174a75454a3a793a593a193a543a352a590)) = box27919_9_gram52_run32 := by decide +kernel

private theorem box27919_9_gram52_run : box27919_9_gram51_left.bind (run row27919Orientation.signs 41 0xa174a75454a3a793a593a193a543a352a590a740a395a095a543a0626052a0315287a395a295a574857391739073507397539253a543a791a541534140315287a394a1948573827391739753945343717031) = box27919_9_gram52_run32 :=
  run_from_eq row27919Orientation.signs 32 9 0xa174a75454a3a793a593a193a543a352a590a740a395a095a543a0626052a0315287a395a295a574857391739073507397539253a543a791a541534140315287a394a1948573827391739753945343717031 box27919_9_gram52_run0_eq (box27919_9_gram52_run32_eq)

def box27919_9_gram52 : Tree 12 := .close 41 0xa174a75454a3a793a593a193a543a352a590a740a395a095a543a0626052a0315287a395a295a574857391739073507397539253a543a791a541534140315287a394a1948573827391739753945343717031
private theorem box27919_9_gram52_checked : box27919_9_gram52.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram51_left = true :=
  Tree.checkToFrom_close_eq box27919_9_gram52_run (by decide +kernel)

private def box27919_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram51_right.bind (run row27919Orientation.signs 32 0xa953a543a592a352a281a890a590a840a5403210a8b992b6b2a6a395a095a574a174a062a742b28142515021a790ba4021303210a295b4759253a543a062b152a291b781b481b281a04192b6b1756084a574a17482739073a790213096203210a062b152a291b78164a992b66073925370537632b281b081502121309620321063b992b6b384b0849673827390738073607392537053b1527632b281b081502121306320321063b9b387b475b175b384827380739653b78121306320321063b9b475965365b2b15260527642b28184714251a04140312130632063b9b3875287b785a394a194968398738573827391738173507397539453437132717031))).map Grid.toRows)
private def box27919_9_gram53_run0 : Option (Grid 12) := box27919_9_gram53_run0Rows.map Grid.ofRows
private theorem box27919_9_gram53_run0_eq : (box27919_9_gram51_right.bind (run row27919Orientation.signs 32 0xa953a543a592a352a281a890a590a840a5403210a8b992b6b2a6a395a095a574a174a062a742b28142515021a790ba4021303210a295b4759253a543a062b152a291b781b481b281a04192b6b1756084a574a17482739073a790213096203210a062b152a291b78164a992b66073925370537632b281b081502121309620321063b992b6b384b0849673827390738073607392537053b1527632b281b081502121306320321063b9b387b475b175b384827380739653b78121306320321063b9b475965365b2b15260527642b28184714251a04140312130632063b9b3875287b785a394a194968398738573827391738173507397539453437132717031)) = box27919_9_gram53_run0 := by decide +kernel

private def box27919_9_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram53_run0.bind (run row27919Orientation.signs 32 0xa953a543a592a352a281a890a590a840a5403210a8b992b6b2a6a395a095a574a174a062a742b28142515021a790ba4021303210a295b4759253a543a062b152a291b781b481b281a04192b6b1756084a574a17482739073a790213096203210a062b152a291b78164a992b66073925370537632b281b081502121309620321063b992b6b384b0849673827390738073607392537053b1527632b281b081502121306320321063b9b387b475b175b384827380739653b781213063203210))).map Grid.toRows)
private def box27919_9_gram53_run32 : Option (Grid 12) := box27919_9_gram53_run32Rows.map Grid.ofRows
private theorem box27919_9_gram53_run32_eq : (box27919_9_gram53_run0.bind (run row27919Orientation.signs 32 0xa953a543a592a352a281a890a590a840a5403210a8b992b6b2a6a395a095a574a174a062a742b28142515021a790ba4021303210a295b4759253a543a062b152a291b781b481b281a04192b6b1756084a574a17482739073a790213096203210a062b152a291b78164a992b66073925370537632b281b081502121309620321063b992b6b384b0849673827390738073607392537053b1527632b281b081502121306320321063b9b387b475b175b384827380739653b781213063203210)) = box27919_9_gram53_run32 := by decide +kernel

private def box27919_9_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram53_run32.bind (run row27919Orientation.signs 32 0xa953a543a592a352a281a890a590a840a5403210a8b992b6b2a6a395a095a574a174a062a742b28142515021a790ba4021303210a295b4759253a543a062b152a291b781b481b281a04192b6b1756084a574a17482739073a790213096203210a062b152a291b78164a992b66073925370537632b281b081502121309620))).map Grid.toRows)
private def box27919_9_gram53_run64 : Option (Grid 12) := box27919_9_gram53_run64Rows.map Grid.ofRows
private theorem box27919_9_gram53_run64_eq : (box27919_9_gram53_run32.bind (run row27919Orientation.signs 32 0xa953a543a592a352a281a890a590a840a5403210a8b992b6b2a6a395a095a574a174a062a742b28142515021a790ba4021303210a295b4759253a543a062b152a291b781b481b281a04192b6b1756084a574a17482739073a790213096203210a062b152a291b78164a992b66073925370537632b281b081502121309620)) = box27919_9_gram53_run64 := by decide +kernel

private def box27919_9_gram53_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram53_run64.bind (run row27919Orientation.signs 31 0xa953a543a592a352a281a890a590a840a5403210a8b992b6b2a6a395a095a574a174a062a742b28142515021a790ba4021303210a295b4759253a543a062))).map Grid.toRows)
private def box27919_9_gram53_run96 : Option (Grid 12) := box27919_9_gram53_run96Rows.map Grid.ofRows
private theorem box27919_9_gram53_run96_eq : (box27919_9_gram53_run64.bind (run row27919Orientation.signs 31 0xa953a543a592a352a281a890a590a840a5403210a8b992b6b2a6a395a095a574a174a062a742b28142515021a790ba4021303210a295b4759253a543a062)) = box27919_9_gram53_run96 := by decide +kernel

private theorem box27919_9_gram53_run : box27919_9_gram51_right.bind (run row27919Orientation.signs 127 0xa953a543a592a352a281a890a590a840a5403210a8b992b6b2a6a395a095a574a174a062a742b28142515021a790ba4021303210a295b4759253a543a062b152a291b781b481b281a04192b6b1756084a574a17482739073a790213096203210a062b152a291b78164a992b66073925370537632b281b081502121309620321063b992b6b384b0849673827390738073607392537053b1527632b281b081502121306320321063b9b387b475b175b384827380739653b78121306320321063b9b475965365b2b15260527642b28184714251a04140312130632063b9b3875287b785a394a194968398738573827391738173507397539453437132717031) = box27919_9_gram53_run96 :=
  run_from_eq row27919Orientation.signs 32 95 0xa953a543a592a352a281a890a590a840a5403210a8b992b6b2a6a395a095a574a174a062a742b28142515021a790ba4021303210a295b4759253a543a062b152a291b781b481b281a04192b6b1756084a574a17482739073a790213096203210a062b152a291b78164a992b66073925370537632b281b081502121309620321063b992b6b384b0849673827390738073607392537053b1527632b281b081502121306320321063b9b387b475b175b384827380739653b78121306320321063b9b475965365b2b15260527642b28184714251a04140312130632063b9b3875287b785a394a194968398738573827391738173507397539453437132717031 box27919_9_gram53_run0_eq (run_from_eq row27919Orientation.signs 32 63 0xa953a543a592a352a281a890a590a840a5403210a8b992b6b2a6a395a095a574a174a062a742b28142515021a790ba4021303210a295b4759253a543a062b152a291b781b481b281a04192b6b1756084a574a17482739073a790213096203210a062b152a291b78164a992b66073925370537632b281b081502121309620321063b992b6b384b0849673827390738073607392537053b1527632b281b081502121306320321063b9b387b475b175b384827380739653b781213063203210 box27919_9_gram53_run32_eq (run_from_eq row27919Orientation.signs 32 31 0xa953a543a592a352a281a890a590a840a5403210a8b992b6b2a6a395a095a574a174a062a742b28142515021a790ba4021303210a295b4759253a543a062b152a291b781b481b281a04192b6b1756084a574a17482739073a790213096203210a062b152a291b78164a992b66073925370537632b281b081502121309620 box27919_9_gram53_run64_eq (box27919_9_gram53_run96_eq)))

def box27919_9_gram53 : Tree 12 := .close 127 0xa953a543a592a352a281a890a590a840a5403210a8b992b6b2a6a395a095a574a174a062a742b28142515021a790ba4021303210a295b4759253a543a062b152a291b781b481b281a04192b6b1756084a574a17482739073a790213096203210a062b152a291b78164a992b66073925370537632b281b081502121309620321063b992b6b384b0849673827390738073607392537053b1527632b281b081502121306320321063b9b387b475b175b384827380739653b78121306320321063b9b475965365b2b15260527642b28184714251a04140312130632063b9b3875287b785a394a194968398738573827391738173507397539453437132717031
private theorem box27919_9_gram53_checked : box27919_9_gram53.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram51_right = true :=
  Tree.checkToFrom_close_eq box27919_9_gram53_run (by decide +kernel)

def box27919_9_gram51 : Tree 12 := .split 25 0x632032106352605221303210528782739853502121303210b37585735073534121303210b175b78154714371827132717031 3 7 (63603464593834) box27919_9_gram52 box27919_9_gram53
private theorem box27919_9_gram51_checked : box27919_9_gram51.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram50_left = true :=
  Tree.checkToFrom_split_eq box27919_9_gram51_run box27919_9_gram51_left_eq box27919_9_gram51_right_eq box27919_9_gram52_checked box27919_9_gram53_checked

private def box27919_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram50_right.bind (run row27919Orientation.signs 3 0x534154714371))).map Grid.toRows)
private def box27919_9_gram54_run0 : Option (Grid 12) := box27919_9_gram54_run0Rows.map Grid.ofRows
private theorem box27919_9_gram54_run0_eq : (box27919_9_gram50_right.bind (run row27919Orientation.signs 3 0x534154714371)) = box27919_9_gram54_run0 := by decide +kernel

private theorem box27919_9_gram54_run : box27919_9_gram50_right.bind (run row27919Orientation.signs 3 0x534154714371) = box27919_9_gram54_run0 :=
  box27919_9_gram54_run0_eq

private def box27919_9_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram54_run0 0 0 3 7 (63603464593834) false).map Grid.toRows)
private def box27919_9_gram54_left : Option (Grid 12) := box27919_9_gram54_leftRows.map Grid.ofRows
private theorem box27919_9_gram54_left_eq : splitChild? row27919Orientation.signs box27919_9_gram54_run0 0 0 3 7 (63603464593834) false = box27919_9_gram54_left := by decide +kernel

private def box27919_9_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram54_run0 0 0 3 7 (63603464593834) true).map Grid.toRows)
private def box27919_9_gram54_right : Option (Grid 12) := box27919_9_gram54_rightRows.map Grid.ofRows
private theorem box27919_9_gram54_right_eq : splitChild? row27919Orientation.signs box27919_9_gram54_run0 0 0 3 7 (63603464593834) true = box27919_9_gram54_right := by decide +kernel

private def box27919_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram54_left.bind (run row27919Orientation.signs 32 0xa192a13291323271213092a532a5a395a174a793a593a253a543a352a395a5749253a791a3915287a17485738273a79153413270a19491739753945343717031))).map Grid.toRows)
private def box27919_9_gram55_run0 : Option (Grid 12) := box27919_9_gram55_run0Rows.map Grid.ofRows
private theorem box27919_9_gram55_run0_eq : (box27919_9_gram54_left.bind (run row27919Orientation.signs 32 0xa192a13291323271213092a532a5a395a174a793a593a253a543a352a395a5749253a791a3915287a17485738273a79153413270a19491739753945343717031)) = box27919_9_gram55_run0 := by decide +kernel

private theorem box27919_9_gram55_run : box27919_9_gram54_left.bind (run row27919Orientation.signs 32 0xa192a13291323271213092a532a5a395a174a793a593a253a543a352a395a5749253a791a3915287a17485738273a79153413270a19491739753945343717031) = box27919_9_gram55_run0 :=
  box27919_9_gram55_run0_eq

def box27919_9_gram55 : Tree 12 := .close 32 0xa192a13291323271213092a532a5a395a174a793a593a253a543a352a395a5749253a791a3915287a17485738273a79153413270a19491739753945343717031
private theorem box27919_9_gram55_checked : box27919_9_gram55.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram54_left = true :=
  Tree.checkToFrom_close_eq box27919_9_gram55_run (by decide +kernel)

private def box27919_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram54_right.bind (run row27919Orientation.signs 32 0xa1929152a13291323271a251213092a532a5a395a174a793a593a543a352a395a295a593a352a590a540a062a391a091a295a095a574a174a791a041a274a174a791a17492536052a791425121305287a1748573827390735073a79140313270a194917397539453437132717031))).map Grid.toRows)
private def box27919_9_gram56_run0 : Option (Grid 12) := box27919_9_gram56_run0Rows.map Grid.ofRows
private theorem box27919_9_gram56_run0_eq : (box27919_9_gram54_right.bind (run row27919Orientation.signs 32 0xa1929152a13291323271a251213092a532a5a395a174a793a593a543a352a395a295a593a352a590a540a062a391a091a295a095a574a174a791a041a274a174a791a17492536052a791425121305287a1748573827390735073a79140313270a194917397539453437132717031)) = box27919_9_gram56_run0 := by decide +kernel

private def box27919_9_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram56_run0.bind (run row27919Orientation.signs 23 0xa1929152a13291323271a251213092a532a5a395a174a793a593a543a352a395a295a593a352a590a540a062a391))).map Grid.toRows)
private def box27919_9_gram56_run32 : Option (Grid 12) := box27919_9_gram56_run32Rows.map Grid.ofRows
private theorem box27919_9_gram56_run32_eq : (box27919_9_gram56_run0.bind (run row27919Orientation.signs 23 0xa1929152a13291323271a251213092a532a5a395a174a793a593a543a352a395a295a593a352a590a540a062a391)) = box27919_9_gram56_run32 := by decide +kernel

private theorem box27919_9_gram56_run : box27919_9_gram54_right.bind (run row27919Orientation.signs 55 0xa1929152a13291323271a251213092a532a5a395a174a793a593a543a352a395a295a593a352a590a540a062a391a091a295a095a574a174a791a041a274a174a791a17492536052a791425121305287a1748573827390735073a79140313270a194917397539453437132717031) = box27919_9_gram56_run32 :=
  run_from_eq row27919Orientation.signs 32 23 0xa1929152a13291323271a251213092a532a5a395a174a793a593a543a352a395a295a593a352a590a540a062a391a091a295a095a574a174a791a041a274a174a791a17492536052a791425121305287a1748573827390735073a79140313270a194917397539453437132717031 box27919_9_gram56_run0_eq (box27919_9_gram56_run32_eq)

def box27919_9_gram56 : Tree 12 := .close 55 0xa1929152a13291323271a251213092a532a5a395a174a793a593a543a352a395a295a593a352a590a540a062a391a091a295a095a574a174a791a041a274a174a791a17492536052a791425121305287a1748573827390735073a79140313270a194917397539453437132717031
private theorem box27919_9_gram56_checked : box27919_9_gram56.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram54_right = true :=
  Tree.checkToFrom_close_eq box27919_9_gram56_run (by decide +kernel)

def box27919_9_gram54 : Tree 12 := .split 3 0x534154714371 3 7 (63603464593834) box27919_9_gram55 box27919_9_gram56
private theorem box27919_9_gram54_checked : box27919_9_gram54.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram50_right = true :=
  Tree.checkToFrom_split_eq box27919_9_gram54_run box27919_9_gram54_left_eq box27919_9_gram54_right_eq box27919_9_gram55_checked box27919_9_gram56_checked

def box27919_9_gram50 : Tree 12 := .split 4 0x8541437581735371 1 7 (-103427988558199) box27919_9_gram51 box27919_9_gram54
private theorem box27919_9_gram50_checked : box27919_9_gram50.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram46_right = true :=
  Tree.checkToFrom_split_eq box27919_9_gram50_run box27919_9_gram50_left_eq box27919_9_gram50_right_eq box27919_9_gram51_checked box27919_9_gram54_checked

def box27919_9_gram46 : Tree 12 := .split 1 0x8271 3 7 (57848313489274) box27919_9_gram47 box27919_9_gram50
theorem box27919_9_gram46_checked : box27919_9_gram46.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram45_left = true :=
  Tree.checkToFrom_split_eq box27919_9_gram46_run box27919_9_gram46_left_eq box27919_9_gram46_right_eq box27919_9_gram47_checked box27919_9_gram50_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
