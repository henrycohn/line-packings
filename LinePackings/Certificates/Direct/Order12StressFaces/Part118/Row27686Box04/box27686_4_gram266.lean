module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

/-! # Gram checks for row 27686 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_4_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram212_right.bind (run row27686Orientation.signs 5 0x437575a354a1a471a351))).map Grid.toRows)
private def box27686_4_gram266_run0 : Option (Grid 12) := box27686_4_gram266_run0Rows.map Grid.ofRows
private theorem box27686_4_gram266_run0_eq : (box27686_4_gram212_right.bind (run row27686Orientation.signs 5 0x437575a354a1a471a351)) = box27686_4_gram266_run0 := by decide +kernel

private theorem box27686_4_gram266_run : box27686_4_gram212_right.bind (run row27686Orientation.signs 5 0x437575a354a1a471a351) = box27686_4_gram266_run0 :=
  box27686_4_gram266_run0_eq

private def box27686_4_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram266_run0 0 0 3 7 (-13151546745596) false).map Grid.toRows)
private def box27686_4_gram266_left : Option (Grid 12) := box27686_4_gram266_leftRows.map Grid.ofRows
private theorem box27686_4_gram266_left_eq : splitChild? row27686Orientation.signs box27686_4_gram266_run0 0 0 3 7 (-13151546745596) false = box27686_4_gram266_left := by decide +kernel

private def box27686_4_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram266_run0 0 0 3 7 (-13151546745596) true).map Grid.toRows)
private def box27686_4_gram266_right : Option (Grid 12) := box27686_4_gram266_rightRows.map Grid.ofRows
private theorem box27686_4_gram266_right_eq : splitChild? row27686Orientation.signs box27686_4_gram266_run0 0 0 3 7 (-13151546745596) true = box27686_4_gram266_right := by decide +kernel

private def box27686_4_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram266_left.bind (run row27686Orientation.signs 12 0x403191434371a03132709230437575a371a37032a3717031))).map Grid.toRows)
private def box27686_4_gram267_run0 : Option (Grid 12) := box27686_4_gram267_run0Rows.map Grid.ofRows
private theorem box27686_4_gram267_run0_eq : (box27686_4_gram266_left.bind (run row27686Orientation.signs 12 0x403191434371a03132709230437575a371a37032a3717031)) = box27686_4_gram267_run0 := by decide +kernel

private theorem box27686_4_gram267_run : box27686_4_gram266_left.bind (run row27686Orientation.signs 12 0x403191434371a03132709230437575a371a37032a3717031) = box27686_4_gram267_run0 :=
  box27686_4_gram267_run0_eq

private def box27686_4_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram267_run0 0 0 1 7 (-89764706689856) false).map Grid.toRows)
private def box27686_4_gram267_left : Option (Grid 12) := box27686_4_gram267_leftRows.map Grid.ofRows
private theorem box27686_4_gram267_left_eq : splitChild? row27686Orientation.signs box27686_4_gram267_run0 0 0 1 7 (-89764706689856) false = box27686_4_gram267_left := by decide +kernel

private def box27686_4_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram267_run0 0 0 1 7 (-89764706689856) true).map Grid.toRows)
private def box27686_4_gram267_right : Option (Grid 12) := box27686_4_gram267_rightRows.map Grid.ofRows
private theorem box27686_4_gram267_right_eq : splitChild? row27686Orientation.signs box27686_4_gram267_run0 0 0 1 7 (-89764706689856) true = box27686_4_gram267_right := by decide +kernel

private def box27686_4_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram267_left.bind (run row27686Orientation.signs 22 0xb783b3989873917397313270974091408793987170314031974087a3a1739143a37153714371974173417031))).map Grid.toRows)
private def box27686_4_gram268_run0 : Option (Grid 12) := box27686_4_gram268_run0Rows.map Grid.ofRows
private theorem box27686_4_gram268_run0_eq : (box27686_4_gram267_left.bind (run row27686Orientation.signs 22 0xb783b3989873917397313270974091408793987170314031974087a3a1739143a37153714371974173417031)) = box27686_4_gram268_run0 := by decide +kernel

private theorem box27686_4_gram268_run : box27686_4_gram267_left.bind (run row27686Orientation.signs 22 0xb783b3989873917397313270974091408793987170314031974087a3a1739143a37153714371974173417031) = box27686_4_gram268_run0 :=
  box27686_4_gram268_run0_eq

private def box27686_4_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram268_run0 0 0 1 10 (173681028638731) false).map Grid.toRows)
private def box27686_4_gram268_left : Option (Grid 12) := box27686_4_gram268_leftRows.map Grid.ofRows
private theorem box27686_4_gram268_left_eq : splitChild? row27686Orientation.signs box27686_4_gram268_run0 0 0 1 10 (173681028638731) false = box27686_4_gram268_left := by decide +kernel

private def box27686_4_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram268_run0 0 0 1 10 (173681028638731) true).map Grid.toRows)
private def box27686_4_gram268_right : Option (Grid 12) := box27686_4_gram268_rightRows.map Grid.ofRows
private theorem box27686_4_gram268_right_eq : splitChild? row27686Orientation.signs box27686_4_gram268_run0 0 0 1 10 (173681028638731) true = box27686_4_gram268_right := by decide +kernel

private def box27686_4_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram268_left.bind (run row27686Orientation.signs 12 0xb794973191409083809191409083809180a3a04175a1a471))).map Grid.toRows)
private def box27686_4_gram269_run0 : Option (Grid 12) := box27686_4_gram269_run0Rows.map Grid.ofRows
private theorem box27686_4_gram269_run0_eq : (box27686_4_gram268_left.bind (run row27686Orientation.signs 12 0xb794973191409083809191409083809180a3a04175a1a471)) = box27686_4_gram269_run0 := by decide +kernel

private theorem box27686_4_gram269_run : box27686_4_gram268_left.bind (run row27686Orientation.signs 12 0xb794973191409083809191409083809180a3a04175a1a471) = box27686_4_gram269_run0 :=
  box27686_4_gram269_run0_eq

private def box27686_4_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram269_run0 0 0 1 7 (-99998604052361) false).map Grid.toRows)
private def box27686_4_gram269_left : Option (Grid 12) := box27686_4_gram269_leftRows.map Grid.ofRows
private theorem box27686_4_gram269_left_eq : splitChild? row27686Orientation.signs box27686_4_gram269_run0 0 0 1 7 (-99998604052361) false = box27686_4_gram269_left := by decide +kernel

private def box27686_4_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram269_run0 0 0 1 7 (-99998604052361) true).map Grid.toRows)
private def box27686_4_gram269_right : Option (Grid 12) := box27686_4_gram269_rightRows.map Grid.ofRows
private theorem box27686_4_gram269_right_eq : splitChild? row27686Orientation.signs box27686_4_gram269_run0 0 0 1 7 (-99998604052361) true = box27686_4_gram269_right := by decide +kernel

private def box27686_4_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram269_left.bind (run row27686Orientation.signs 29 0x52b6b2a3b573a2735273b792ba32537192a03270a9409740b398b265b79475a3a98397839873b573a2735273a07375a1a471a371537173417031))).map Grid.toRows)
private def box27686_4_gram270_run0 : Option (Grid 12) := box27686_4_gram270_run0Rows.map Grid.ofRows
private theorem box27686_4_gram270_run0_eq : (box27686_4_gram269_left.bind (run row27686Orientation.signs 29 0x52b6b2a3b573a2735273b792ba32537192a03270a9409740b398b265b79475a3a98397839873b573a2735273a07375a1a471a371537173417031)) = box27686_4_gram270_run0 := by decide +kernel

private theorem box27686_4_gram270_run : box27686_4_gram269_left.bind (run row27686Orientation.signs 29 0x52b6b2a3b573a2735273b792ba32537192a03270a9409740b398b265b79475a3a98397839873b573a2735273a07375a1a471a371537173417031) = box27686_4_gram270_run0 :=
  box27686_4_gram270_run0_eq

def box27686_4_gram270 : Tree 12 := .close 29 0x52b6b2a3b573a2735273b792ba32537192a03270a9409740b398b265b79475a3a98397839873b573a2735273a07375a1a471a371537173417031
private theorem box27686_4_gram270_checked : box27686_4_gram270.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram269_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram270_run (by decide +kernel)

private def box27686_4_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram269_right.bind (run row27686Orientation.signs 15 0x52b6b2a3b573a27352733270b398b79475a3b78398735371734197317031))).map Grid.toRows)
private def box27686_4_gram271_run0 : Option (Grid 12) := box27686_4_gram271_run0Rows.map Grid.ofRows
private theorem box27686_4_gram271_run0_eq : (box27686_4_gram269_right.bind (run row27686Orientation.signs 15 0x52b6b2a3b573a27352733270b398b79475a3b78398735371734197317031)) = box27686_4_gram271_run0 := by decide +kernel

private theorem box27686_4_gram271_run : box27686_4_gram269_right.bind (run row27686Orientation.signs 15 0x52b6b2a3b573a27352733270b398b79475a3b78398735371734197317031) = box27686_4_gram271_run0 :=
  box27686_4_gram271_run0_eq

def box27686_4_gram271 : Tree 12 := .close 15 0x52b6b2a3b573a27352733270b398b79475a3b78398735371734197317031
private theorem box27686_4_gram271_checked : box27686_4_gram271.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram269_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram271_run (by decide +kernel)

def box27686_4_gram269 : Tree 12 := .split 12 0xb794973191409083809191409083809180a3a04175a1a471 1 7 (-99998604052361) box27686_4_gram270 box27686_4_gram271
private theorem box27686_4_gram269_checked : box27686_4_gram269.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram268_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram269_run box27686_4_gram269_left_eq box27686_4_gram269_right_eq box27686_4_gram270_checked box27686_4_gram271_checked

private def box27686_4_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram268_right.bind (run row27686Orientation.signs 32 0xb185b175817585b4b584b18475a381a3b793b4938493b193857384715471a371537143717341b39884a781a7b375b79497a387a375a371a3a983b783987387a173a1a371))).map Grid.toRows)
private def box27686_4_gram272_run0 : Option (Grid 12) := box27686_4_gram272_run0Rows.map Grid.ofRows
private theorem box27686_4_gram272_run0_eq : (box27686_4_gram268_right.bind (run row27686Orientation.signs 32 0xb185b175817585b4b584b18475a381a3b793b4938493b193857384715471a371537143717341b39884a781a7b375b79497a387a375a371a3a983b783987387a173a1a371)) = box27686_4_gram272_run0 := by decide +kernel

private def box27686_4_gram272_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram272_run0.bind (run row27686Orientation.signs 2 0xb185b175))).map Grid.toRows)
private def box27686_4_gram272_run32 : Option (Grid 12) := box27686_4_gram272_run32Rows.map Grid.ofRows
private theorem box27686_4_gram272_run32_eq : (box27686_4_gram272_run0.bind (run row27686Orientation.signs 2 0xb185b175)) = box27686_4_gram272_run32 := by decide +kernel

private theorem box27686_4_gram272_run : box27686_4_gram268_right.bind (run row27686Orientation.signs 34 0xb185b175817585b4b584b18475a381a3b793b4938493b193857384715471a371537143717341b39884a781a7b375b79497a387a375a371a3a983b783987387a173a1a371) = box27686_4_gram272_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xb185b175817585b4b584b18475a381a3b793b4938493b193857384715471a371537143717341b39884a781a7b375b79497a387a375a371a3a983b783987387a173a1a371 box27686_4_gram272_run0_eq (box27686_4_gram272_run32_eq)

def box27686_4_gram272 : Tree 12 := .close 34 0xb185b175817585b4b584b18475a381a3b793b4938493b193857384715471a371537143717341b39884a781a7b375b79497a387a375a371a3a983b783987387a173a1a371
private theorem box27686_4_gram272_checked : box27686_4_gram272.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram268_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram272_run (by decide +kernel)

def box27686_4_gram268 : Tree 12 := .split 22 0xb783b3989873917397313270974091408793987170314031974087a3a1739143a37153714371974173417031 1 10 (173681028638731) box27686_4_gram269 box27686_4_gram272
private theorem box27686_4_gram268_checked : box27686_4_gram268.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram267_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram268_run box27686_4_gram268_left_eq box27686_4_gram268_right_eq box27686_4_gram269_checked box27686_4_gram272_checked

private def box27686_4_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram267_right.bind (run row27686Orientation.signs 32 0x917676a561a5a695a965a693a97396739573956263527632967176216321a690a94097402130321061a592a390a3a973a273527391732173a6537692635260527032973196a09740914021306320321092a3a273527321736052703292a032a0a9402130321090a350a3a27352732173a073a4719741a931a03170315031403132a091402130a67575a3a983a273a173a0739143a3715371437173417031))).map Grid.toRows)
private def box27686_4_gram273_run0 : Option (Grid 12) := box27686_4_gram273_run0Rows.map Grid.ofRows
private theorem box27686_4_gram273_run0_eq : (box27686_4_gram267_right.bind (run row27686Orientation.signs 32 0x917676a561a5a695a965a693a97396739573956263527632967176216321a690a94097402130321061a592a390a3a973a273527391732173a6537692635260527032973196a09740914021306320321092a3a273527321736052703292a032a0a9402130321090a350a3a27352732173a073a4719741a931a03170315031403132a091402130a67575a3a983a273a173a0739143a3715371437173417031)) = box27686_4_gram273_run0 := by decide +kernel

private def box27686_4_gram273_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram273_run0.bind (run row27686Orientation.signs 32 0x917676a561a5a695a965a693a97396739573956263527632967176216321a690a94097402130321061a592a390a3a973a273527391732173a6537692635260527032973196a09740914021306320321092a3a273527321736052703292a0))).map Grid.toRows)
private def box27686_4_gram273_run32 : Option (Grid 12) := box27686_4_gram273_run32Rows.map Grid.ofRows
private theorem box27686_4_gram273_run32_eq : (box27686_4_gram273_run0.bind (run row27686Orientation.signs 32 0x917676a561a5a695a965a693a97396739573956263527632967176216321a690a94097402130321061a592a390a3a973a273527391732173a6537692635260527032973196a09740914021306320321092a3a273527321736052703292a0)) = box27686_4_gram273_run32 := by decide +kernel

private def box27686_4_gram273_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram273_run32.bind (run row27686Orientation.signs 15 0x917676a561a5a695a965a693a97396739573956263527632967176216321))).map Grid.toRows)
private def box27686_4_gram273_run64 : Option (Grid 12) := box27686_4_gram273_run64Rows.map Grid.ofRows
private theorem box27686_4_gram273_run64_eq : (box27686_4_gram273_run32.bind (run row27686Orientation.signs 15 0x917676a561a5a695a965a693a97396739573956263527632967176216321)) = box27686_4_gram273_run64 := by decide +kernel

private theorem box27686_4_gram273_run : box27686_4_gram267_right.bind (run row27686Orientation.signs 79 0x917676a561a5a695a965a693a97396739573956263527632967176216321a690a94097402130321061a592a390a3a973a273527391732173a6537692635260527032973196a09740914021306320321092a3a273527321736052703292a032a0a9402130321090a350a3a27352732173a073a4719741a931a03170315031403132a091402130a67575a3a983a273a173a0739143a3715371437173417031) = box27686_4_gram273_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0x917676a561a5a695a965a693a97396739573956263527632967176216321a690a94097402130321061a592a390a3a973a273527391732173a6537692635260527032973196a09740914021306320321092a3a273527321736052703292a032a0a9402130321090a350a3a27352732173a073a4719741a931a03170315031403132a091402130a67575a3a983a273a173a0739143a3715371437173417031 box27686_4_gram273_run0_eq (run_from_eq row27686Orientation.signs 32 15 0x917676a561a5a695a965a693a97396739573956263527632967176216321a690a94097402130321061a592a390a3a973a273527391732173a6537692635260527032973196a09740914021306320321092a3a273527321736052703292a0 box27686_4_gram273_run32_eq (box27686_4_gram273_run64_eq))

def box27686_4_gram273 : Tree 12 := .close 79 0x917676a561a5a695a965a693a97396739573956263527632967176216321a690a94097402130321061a592a390a3a973a273527391732173a6537692635260527032973196a09740914021306320321092a3a273527321736052703292a032a0a9402130321090a350a3a27352732173a073a4719741a931a03170315031403132a091402130a67575a3a983a273a173a0739143a3715371437173417031
private theorem box27686_4_gram273_checked : box27686_4_gram273.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram267_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram273_run (by decide +kernel)

def box27686_4_gram267 : Tree 12 := .split 12 0x403191434371a03132709230437575a371a37032a3717031 1 7 (-89764706689856) box27686_4_gram268 box27686_4_gram273
private theorem box27686_4_gram267_checked : box27686_4_gram267.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram266_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram267_run box27686_4_gram267_left_eq box27686_4_gram267_right_eq box27686_4_gram268_checked box27686_4_gram273_checked

private def box27686_4_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram266_right.bind (run row27686Orientation.signs 3 0x9541a93175a3))).map Grid.toRows)
private def box27686_4_gram274_run0 : Option (Grid 12) := box27686_4_gram274_run0Rows.map Grid.ofRows
private theorem box27686_4_gram274_run0_eq : (box27686_4_gram266_right.bind (run row27686Orientation.signs 3 0x9541a93175a3)) = box27686_4_gram274_run0 := by decide +kernel

private theorem box27686_4_gram274_run : box27686_4_gram266_right.bind (run row27686Orientation.signs 3 0x9541a93175a3) = box27686_4_gram274_run0 :=
  box27686_4_gram274_run0_eq

private def box27686_4_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram274_run0 0 0 1 7 (-86612758542121) false).map Grid.toRows)
private def box27686_4_gram274_left : Option (Grid 12) := box27686_4_gram274_leftRows.map Grid.ofRows
private theorem box27686_4_gram274_left_eq : splitChild? row27686Orientation.signs box27686_4_gram274_run0 0 0 1 7 (-86612758542121) false = box27686_4_gram274_left := by decide +kernel

private def box27686_4_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram274_run0 0 0 1 7 (-86612758542121) true).map Grid.toRows)
private def box27686_4_gram274_right : Option (Grid 12) := box27686_4_gram274_rightRows.map Grid.ofRows
private theorem box27686_4_gram274_right_eq : splitChild? row27686Orientation.signs box27686_4_gram274_run0 0 0 1 7 (-86612758542121) true = box27686_4_gram274_right := by decide +kernel

private def box27686_4_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram274_left.bind (run row27686Orientation.signs 6 0x983191409230403191434371))).map Grid.toRows)
private def box27686_4_gram275_run0 : Option (Grid 12) := box27686_4_gram275_run0Rows.map Grid.ofRows
private theorem box27686_4_gram275_run0_eq : (box27686_4_gram274_left.bind (run row27686Orientation.signs 6 0x983191409230403191434371)) = box27686_4_gram275_run0 := by decide +kernel

private theorem box27686_4_gram275_run : box27686_4_gram274_left.bind (run row27686Orientation.signs 6 0x983191409230403191434371) = box27686_4_gram275_run0 :=
  box27686_4_gram275_run0_eq

private def box27686_4_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram275_run0 0 0 1 10 (177814109866332) false).map Grid.toRows)
private def box27686_4_gram275_left : Option (Grid 12) := box27686_4_gram275_leftRows.map Grid.ofRows
private theorem box27686_4_gram275_left_eq : splitChild? row27686Orientation.signs box27686_4_gram275_run0 0 0 1 10 (177814109866332) false = box27686_4_gram275_left := by decide +kernel

private def box27686_4_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram275_run0 0 0 1 10 (177814109866332) true).map Grid.toRows)
private def box27686_4_gram275_right : Option (Grid 12) := box27686_4_gram275_rightRows.map Grid.ofRows
private theorem box27686_4_gram275_right_eq : splitChild? row27686Orientation.signs box27686_4_gram275_run0 0 0 1 10 (177814109866332) true = box27686_4_gram275_right := by decide +kernel

private def box27686_4_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram275_left.bind (run row27686Orientation.signs 6 0x8493a341a04187a387a1a471))).map Grid.toRows)
private def box27686_4_gram276_run0 : Option (Grid 12) := box27686_4_gram276_run0Rows.map Grid.ofRows
private theorem box27686_4_gram276_run0_eq : (box27686_4_gram275_left.bind (run row27686Orientation.signs 6 0x8493a341a04187a387a1a471)) = box27686_4_gram276_run0 := by decide +kernel

private theorem box27686_4_gram276_run : box27686_4_gram275_left.bind (run row27686Orientation.signs 6 0x8493a341a04187a387a1a471) = box27686_4_gram276_run0 :=
  box27686_4_gram276_run0_eq

private def box27686_4_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram276_run0 0 0 3 7 (-1048045653849) false).map Grid.toRows)
private def box27686_4_gram276_left : Option (Grid 12) := box27686_4_gram276_leftRows.map Grid.ofRows
private theorem box27686_4_gram276_left_eq : splitChild? row27686Orientation.signs box27686_4_gram276_run0 0 0 3 7 (-1048045653849) false = box27686_4_gram276_left := by decide +kernel

private def box27686_4_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram276_run0 0 0 3 7 (-1048045653849) true).map Grid.toRows)
private def box27686_4_gram276_right : Option (Grid 12) := box27686_4_gram276_rightRows.map Grid.ofRows
private theorem box27686_4_gram276_right_eq : splitChild? row27686Orientation.signs box27686_4_gram276_run0 0 0 3 7 (-1048045653849) true = box27686_4_gram276_right := by decide +kernel

private def box27686_4_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram276_left.bind (run row27686Orientation.signs 16 0xb3989873984097408493847197414031984084a787a380a38073914343717031))).map Grid.toRows)
private def box27686_4_gram277_run0 : Option (Grid 12) := box27686_4_gram277_run0Rows.map Grid.ofRows
private theorem box27686_4_gram277_run0_eq : (box27686_4_gram276_left.bind (run row27686Orientation.signs 16 0xb3989873984097408493847197414031984084a787a380a38073914343717031)) = box27686_4_gram277_run0 := by decide +kernel

private theorem box27686_4_gram277_run : box27686_4_gram276_left.bind (run row27686Orientation.signs 16 0xb3989873984097408493847197414031984084a787a380a38073914343717031) = box27686_4_gram277_run0 :=
  box27686_4_gram277_run0_eq

private def box27686_4_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram277_run0 0 0 1 7 (-98422629978494) false).map Grid.toRows)
private def box27686_4_gram277_left : Option (Grid 12) := box27686_4_gram277_leftRows.map Grid.ofRows
private theorem box27686_4_gram277_left_eq : splitChild? row27686Orientation.signs box27686_4_gram277_run0 0 0 1 7 (-98422629978494) false = box27686_4_gram277_left := by decide +kernel

private def box27686_4_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram277_run0 0 0 1 7 (-98422629978494) true).map Grid.toRows)
private def box27686_4_gram277_right : Option (Grid 12) := box27686_4_gram277_rightRows.map Grid.ofRows
private theorem box27686_4_gram277_right_eq : splitChild? row27686Orientation.signs box27686_4_gram277_run0 0 0 1 7 (-98422629978494) true = box27686_4_gram277_right := by decide +kernel

private def box27686_4_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram277_left.bind (run row27686Orientation.signs 16 0x52b6b2a3b5735273b398b794b78397839873a273874132709740849375a17031))).map Grid.toRows)
private def box27686_4_gram278_run0 : Option (Grid 12) := box27686_4_gram278_run0Rows.map Grid.ofRows
private theorem box27686_4_gram278_run0_eq : (box27686_4_gram277_left.bind (run row27686Orientation.signs 16 0x52b6b2a3b5735273b398b794b78397839873a273874132709740849375a17031)) = box27686_4_gram278_run0 := by decide +kernel

private theorem box27686_4_gram278_run : box27686_4_gram277_left.bind (run row27686Orientation.signs 16 0x52b6b2a3b5735273b398b794b78397839873a273874132709740849375a17031) = box27686_4_gram278_run0 :=
  box27686_4_gram278_run0_eq

def box27686_4_gram278 : Tree 12 := .close 16 0x52b6b2a3b5735273b398b794b78397839873a273874132709740849375a17031
private theorem box27686_4_gram278_checked : box27686_4_gram278.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram277_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram278_run (by decide +kernel)

private def box27686_4_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram277_right.bind (run row27686Orientation.signs 27 0x52b6b2a3b573a2735273537132a0b398b79475a3b78397839873a2738741a04140313270974087a38493a073a471a371537143717031))).map Grid.toRows)
private def box27686_4_gram279_run0 : Option (Grid 12) := box27686_4_gram279_run0Rows.map Grid.ofRows
private theorem box27686_4_gram279_run0_eq : (box27686_4_gram277_right.bind (run row27686Orientation.signs 27 0x52b6b2a3b573a2735273537132a0b398b79475a3b78397839873a2738741a04140313270974087a38493a073a471a371537143717031)) = box27686_4_gram279_run0 := by decide +kernel

private theorem box27686_4_gram279_run : box27686_4_gram277_right.bind (run row27686Orientation.signs 27 0x52b6b2a3b573a2735273537132a0b398b79475a3b78397839873a2738741a04140313270974087a38493a073a471a371537143717031) = box27686_4_gram279_run0 :=
  box27686_4_gram279_run0_eq

def box27686_4_gram279 : Tree 12 := .close 27 0x52b6b2a3b573a2735273537132a0b398b79475a3b78397839873a2738741a04140313270974087a38493a073a471a371537143717031
private theorem box27686_4_gram279_checked : box27686_4_gram279.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram277_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram279_run (by decide +kernel)

def box27686_4_gram277 : Tree 12 := .split 16 0xb3989873984097408493847197414031984084a787a380a38073914343717031 1 7 (-98422629978494) box27686_4_gram278 box27686_4_gram279
private theorem box27686_4_gram277_checked : box27686_4_gram277.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram276_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram277_run box27686_4_gram277_left_eq box27686_4_gram277_right_eq box27686_4_gram278_checked box27686_4_gram279_checked

private def box27686_4_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram276_right.bind (run row27686Orientation.signs 8 0x984084938073984084a787a380737031))).map Grid.toRows)
private def box27686_4_gram280_run0 : Option (Grid 12) := box27686_4_gram280_run0Rows.map Grid.ofRows
private theorem box27686_4_gram280_run0_eq : (box27686_4_gram276_right.bind (run row27686Orientation.signs 8 0x984084938073984084a787a380737031)) = box27686_4_gram280_run0 := by decide +kernel

private theorem box27686_4_gram280_run : box27686_4_gram276_right.bind (run row27686Orientation.signs 8 0x984084938073984084a787a380737031) = box27686_4_gram280_run0 :=
  box27686_4_gram280_run0_eq

private def box27686_4_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram280_run0 0 0 1 7 (-98422629978494) false).map Grid.toRows)
private def box27686_4_gram280_left : Option (Grid 12) := box27686_4_gram280_leftRows.map Grid.ofRows
private theorem box27686_4_gram280_left_eq : splitChild? row27686Orientation.signs box27686_4_gram280_run0 0 0 1 7 (-98422629978494) false = box27686_4_gram280_left := by decide +kernel

private def box27686_4_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram280_run0 0 0 1 7 (-98422629978494) true).map Grid.toRows)
private def box27686_4_gram280_right : Option (Grid 12) := box27686_4_gram280_rightRows.map Grid.ofRows
private theorem box27686_4_gram280_right_eq : splitChild? row27686Orientation.signs box27686_4_gram280_run0 0 0 1 7 (-98422629978494) true = box27686_4_gram280_right := by decide +kernel

private def box27686_4_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram280_left.bind (run row27686Orientation.signs 32 0xa15252b6b2a3b573ba32b398b265b7839873b5739740b398b7948793b78397839873a273527321738741403132709840974087a375a384938471a371437197417031))).map Grid.toRows)
private def box27686_4_gram281_run0 : Option (Grid 12) := box27686_4_gram281_run0Rows.map Grid.ofRows
private theorem box27686_4_gram281_run0_eq : (box27686_4_gram280_left.bind (run row27686Orientation.signs 32 0xa15252b6b2a3b573ba32b398b265b7839873b5739740b398b7948793b78397839873a273527321738741403132709840974087a375a384938471a371437197417031)) = box27686_4_gram281_run0 := by decide +kernel

private def box27686_4_gram281_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram281_run0.bind (run row27686Orientation.signs 1 0xa152))).map Grid.toRows)
private def box27686_4_gram281_run32 : Option (Grid 12) := box27686_4_gram281_run32Rows.map Grid.ofRows
private theorem box27686_4_gram281_run32_eq : (box27686_4_gram281_run0.bind (run row27686Orientation.signs 1 0xa152)) = box27686_4_gram281_run32 := by decide +kernel

private theorem box27686_4_gram281_run : box27686_4_gram280_left.bind (run row27686Orientation.signs 33 0xa15252b6b2a3b573ba32b398b265b7839873b5739740b398b7948793b78397839873a273527321738741403132709840974087a375a384938471a371437197417031) = box27686_4_gram281_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xa15252b6b2a3b573ba32b398b265b7839873b5739740b398b7948793b78397839873a273527321738741403132709840974087a375a384938471a371437197417031 box27686_4_gram281_run0_eq (box27686_4_gram281_run32_eq)

def box27686_4_gram281 : Tree 12 := .close 33 0xa15252b6b2a3b573ba32b398b265b7839873b5739740b398b7948793b78397839873a273527321738741403132709840974087a375a384938471a371437197417031
private theorem box27686_4_gram281_checked : box27686_4_gram281.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram280_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram281_run (by decide +kernel)

private def box27686_4_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram280_right.bind (run row27686Orientation.signs 32 0x769396737692967263729762769196b861a5a651a6218621961061a592a3987382736052a621a9409740914061a52173a6536352a051503187939783a27352735073637253714031327098409740a67587a375a39143a4718471a37163715371437197417031))).map Grid.toRows)
private def box27686_4_gram282_run0 : Option (Grid 12) := box27686_4_gram282_run0Rows.map Grid.ofRows
private theorem box27686_4_gram282_run0_eq : (box27686_4_gram280_right.bind (run row27686Orientation.signs 32 0x769396737692967263729762769196b861a5a651a6218621961061a592a3987382736052a621a9409740914061a52173a6536352a051503187939783a27352735073637253714031327098409740a67587a375a39143a4718471a37163715371437197417031)) = box27686_4_gram282_run0 := by decide +kernel

private def box27686_4_gram282_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram282_run0.bind (run row27686Orientation.signs 19 0x769396737692967263729762769196b861a5a651a6218621961061a592a3987382736052a621))).map Grid.toRows)
private def box27686_4_gram282_run32 : Option (Grid 12) := box27686_4_gram282_run32Rows.map Grid.ofRows
private theorem box27686_4_gram282_run32_eq : (box27686_4_gram282_run0.bind (run row27686Orientation.signs 19 0x769396737692967263729762769196b861a5a651a6218621961061a592a3987382736052a621)) = box27686_4_gram282_run32 := by decide +kernel

private theorem box27686_4_gram282_run : box27686_4_gram280_right.bind (run row27686Orientation.signs 51 0x769396737692967263729762769196b861a5a651a6218621961061a592a3987382736052a621a9409740914061a52173a6536352a051503187939783a27352735073637253714031327098409740a67587a375a39143a4718471a37163715371437197417031) = box27686_4_gram282_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x769396737692967263729762769196b861a5a651a6218621961061a592a3987382736052a621a9409740914061a52173a6536352a051503187939783a27352735073637253714031327098409740a67587a375a39143a4718471a37163715371437197417031 box27686_4_gram282_run0_eq (box27686_4_gram282_run32_eq)

def box27686_4_gram282 : Tree 12 := .close 51 0x769396737692967263729762769196b861a5a651a6218621961061a592a3987382736052a621a9409740914061a52173a6536352a051503187939783a27352735073637253714031327098409740a67587a375a39143a4718471a37163715371437197417031
private theorem box27686_4_gram282_checked : box27686_4_gram282.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram280_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram282_run (by decide +kernel)

def box27686_4_gram280 : Tree 12 := .split 8 0x984084938073984084a787a380737031 1 7 (-98422629978494) box27686_4_gram281 box27686_4_gram282
private theorem box27686_4_gram280_checked : box27686_4_gram280.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram276_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram280_run box27686_4_gram280_left_eq box27686_4_gram280_right_eq box27686_4_gram281_checked box27686_4_gram282_checked

def box27686_4_gram276 : Tree 12 := .split 6 0x8493a341a04187a387a1a471 3 7 (-1048045653849) box27686_4_gram277 box27686_4_gram280
private theorem box27686_4_gram276_checked : box27686_4_gram276.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram275_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram276_run box27686_4_gram276_left_eq box27686_4_gram276_right_eq box27686_4_gram277_checked box27686_4_gram280_checked

private def box27686_4_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram275_right.bind (run row27686Orientation.signs 31 0x43b9b485b3758493b783b573857387a185a173a18471547143719810b79497a387a375a381a38493a983b783a17387a173a1a37171a380a3a341a931a031))).map Grid.toRows)
private def box27686_4_gram283_run0 : Option (Grid 12) := box27686_4_gram283_run0Rows.map Grid.ofRows
private theorem box27686_4_gram283_run0_eq : (box27686_4_gram275_right.bind (run row27686Orientation.signs 31 0x43b9b485b3758493b783b573857387a185a173a18471547143719810b79497a387a375a381a38493a983b783a17387a173a1a37171a380a3a341a931a031)) = box27686_4_gram283_run0 := by decide +kernel

private theorem box27686_4_gram283_run : box27686_4_gram275_right.bind (run row27686Orientation.signs 31 0x43b9b485b3758493b783b573857387a185a173a18471547143719810b79497a387a375a381a38493a983b783a17387a173a1a37171a380a3a341a931a031) = box27686_4_gram283_run0 :=
  box27686_4_gram283_run0_eq

def box27686_4_gram283 : Tree 12 := .close 31 0x43b9b485b3758493b783b573857387a185a173a18471547143719810b79497a387a375a381a38493a983b783a17387a173a1a37171a380a3a341a931a031
private theorem box27686_4_gram283_checked : box27686_4_gram283.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram275_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram283_run (by decide +kernel)

def box27686_4_gram275 : Tree 12 := .split 6 0x983191409230403191434371 1 10 (177814109866332) box27686_4_gram276 box27686_4_gram283
private theorem box27686_4_gram275_checked : box27686_4_gram275.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram274_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram275_run box27686_4_gram275_left_eq box27686_4_gram275_right_eq box27686_4_gram276_checked box27686_4_gram283_checked

private def box27686_4_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram274_right.bind (run row27686Orientation.signs 32 0x61a5a273827352732173a653635282a1213032105273217321303210217321303210217321303210217321303210a67587a321306320321075a321736052a3412130321052732173a471503140313270923075a3a17350739143a371537143717031))).map Grid.toRows)
private def box27686_4_gram284_run0 : Option (Grid 12) := box27686_4_gram284_run0Rows.map Grid.ofRows
private theorem box27686_4_gram284_run0_eq : (box27686_4_gram274_right.bind (run row27686Orientation.signs 32 0x61a5a273827352732173a653635282a1213032105273217321303210217321303210217321303210217321303210a67587a321306320321075a321736052a3412130321052732173a471503140313270923075a3a17350739143a371537143717031)) = box27686_4_gram284_run0 := by decide +kernel

private def box27686_4_gram284_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram284_run0.bind (run row27686Orientation.signs 17 0x61a5a273827352732173a653635282a1213032105273217321303210217321303210))).map Grid.toRows)
private def box27686_4_gram284_run32 : Option (Grid 12) := box27686_4_gram284_run32Rows.map Grid.ofRows
private theorem box27686_4_gram284_run32_eq : (box27686_4_gram284_run0.bind (run row27686Orientation.signs 17 0x61a5a273827352732173a653635282a1213032105273217321303210217321303210)) = box27686_4_gram284_run32 := by decide +kernel

private theorem box27686_4_gram284_run : box27686_4_gram274_right.bind (run row27686Orientation.signs 49 0x61a5a273827352732173a653635282a1213032105273217321303210217321303210217321303210217321303210a67587a321306320321075a321736052a3412130321052732173a471503140313270923075a3a17350739143a371537143717031) = box27686_4_gram284_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x61a5a273827352732173a653635282a1213032105273217321303210217321303210217321303210217321303210a67587a321306320321075a321736052a3412130321052732173a471503140313270923075a3a17350739143a371537143717031 box27686_4_gram284_run0_eq (box27686_4_gram284_run32_eq)

private def box27686_4_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram284_run32 0 0 1 10 (171861207153911) false).map Grid.toRows)
private def box27686_4_gram284_left : Option (Grid 12) := box27686_4_gram284_leftRows.map Grid.ofRows
private theorem box27686_4_gram284_left_eq : splitChild? row27686Orientation.signs box27686_4_gram284_run32 0 0 1 10 (171861207153911) false = box27686_4_gram284_left := by decide +kernel

private def box27686_4_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram284_run32 0 0 1 10 (171861207153911) true).map Grid.toRows)
private def box27686_4_gram284_right : Option (Grid 12) := box27686_4_gram284_rightRows.map Grid.ofRows
private theorem box27686_4_gram284_right_eq : splitChild? row27686Orientation.signs box27686_4_gram284_run32 0 0 1 10 (171861207153911) true = box27686_4_gram284_right := by decide +kernel

private def box27686_4_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram284_left.bind (run row27686Orientation.signs 32 0x91402130321090a3849321736052a651a9409840321061a590a380a38493a651a0515041a031a621a94098402130321061a575a380a38493a27352732173703284715471a651a341a031a62198402130321084a761a5a67587a375a380a3a2732173807387a1a471a051a341a031a62121303210))).map Grid.toRows)
private def box27686_4_gram285_run0 : Option (Grid 12) := box27686_4_gram285_run0Rows.map Grid.ofRows
private theorem box27686_4_gram285_run0_eq : (box27686_4_gram284_left.bind (run row27686Orientation.signs 32 0x91402130321090a3849321736052a651a9409840321061a590a380a38493a651a0515041a031a621a94098402130321061a575a380a38493a27352732173703284715471a651a341a031a62198402130321084a761a5a67587a375a380a3a2732173807387a1a471a051a341a031a62121303210)) = box27686_4_gram285_run0 := by decide +kernel

private def box27686_4_gram285_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram285_run0.bind (run row27686Orientation.signs 26 0x91402130321090a3849321736052a651a9409840321061a590a380a38493a651a0515041a031a621a94098402130321061a575a3))).map Grid.toRows)
private def box27686_4_gram285_run32 : Option (Grid 12) := box27686_4_gram285_run32Rows.map Grid.ofRows
private theorem box27686_4_gram285_run32_eq : (box27686_4_gram285_run0.bind (run row27686Orientation.signs 26 0x91402130321090a3849321736052a651a9409840321061a590a380a38493a651a0515041a031a621a94098402130321061a575a3)) = box27686_4_gram285_run32 := by decide +kernel

private theorem box27686_4_gram285_run : box27686_4_gram284_left.bind (run row27686Orientation.signs 58 0x91402130321090a3849321736052a651a9409840321061a590a380a38493a651a0515041a031a621a94098402130321061a575a380a38493a27352732173703284715471a651a341a031a62198402130321084a761a5a67587a375a380a3a2732173807387a1a471a051a341a031a62121303210) = box27686_4_gram285_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x91402130321090a3849321736052a651a9409840321061a590a380a38493a651a0515041a031a621a94098402130321061a575a380a38493a27352732173703284715471a651a341a031a62198402130321084a761a5a67587a375a380a3a2732173807387a1a471a051a341a031a62121303210 box27686_4_gram285_run0_eq (box27686_4_gram285_run32_eq)

private def box27686_4_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram285_run32 0 0 3 7 (-1048045653849) false).map Grid.toRows)
private def box27686_4_gram285_left : Option (Grid 12) := box27686_4_gram285_leftRows.map Grid.ofRows
private theorem box27686_4_gram285_left_eq : splitChild? row27686Orientation.signs box27686_4_gram285_run32 0 0 3 7 (-1048045653849) false = box27686_4_gram285_left := by decide +kernel

private def box27686_4_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram285_run32 0 0 3 7 (-1048045653849) true).map Grid.toRows)
private def box27686_4_gram285_right : Option (Grid 12) := box27686_4_gram285_rightRows.map Grid.ofRows
private theorem box27686_4_gram285_right_eq : splitChild? row27686Orientation.signs box27686_4_gram285_run32 0 0 3 7 (-1048045653849) true = box27686_4_gram285_right := by decide +kernel

private def box27686_4_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram285_left.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b6a95396526352a651862192a0a9409840954021309610321086b995b661a592a390a3b573a273827352736052847154715371a03150314031a621a9409840213096103210b79487a375a390a38493b783a27352732173a0739143a3715371437197317031))).map Grid.toRows)
private def box27686_4_gram286_run0 : Option (Grid 12) := box27686_4_gram286_run0Rows.map Grid.ofRows
private theorem box27686_4_gram286_run0_eq : (box27686_4_gram285_left.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b6a95396526352a651862192a0a9409840954021309610321086b995b661a592a390a3b573a273827352736052847154715371a03150314031a621a9409840213096103210b79487a375a390a38493b783a27352732173a0739143a3715371437197317031)) = box27686_4_gram286_run0 := by decide +kernel

private def box27686_4_gram286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram286_run0.bind (run row27686Orientation.signs 23 0x63a996b863b8b39898b6a95396526352a651862192a0a9409840954021309610321086b995b661a592a390a3b573))).map Grid.toRows)
private def box27686_4_gram286_run32 : Option (Grid 12) := box27686_4_gram286_run32Rows.map Grid.ofRows
private theorem box27686_4_gram286_run32_eq : (box27686_4_gram286_run0.bind (run row27686Orientation.signs 23 0x63a996b863b8b39898b6a95396526352a651862192a0a9409840954021309610321086b995b661a592a390a3b573)) = box27686_4_gram286_run32 := by decide +kernel

private theorem box27686_4_gram286_run : box27686_4_gram285_left.bind (run row27686Orientation.signs 55 0x63a996b863b8b39898b6a95396526352a651862192a0a9409840954021309610321086b995b661a592a390a3b573a273827352736052847154715371a03150314031a621a9409840213096103210b79487a375a390a38493b783a27352732173a0739143a3715371437197317031) = box27686_4_gram286_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x63a996b863b8b39898b6a95396526352a651862192a0a9409840954021309610321086b995b661a592a390a3b573a273827352736052847154715371a03150314031a621a9409840213096103210b79487a375a390a38493b783a27352732173a0739143a3715371437197317031 box27686_4_gram286_run0_eq (box27686_4_gram286_run32_eq)

def box27686_4_gram286 : Tree 12 := .close 55 0x63a996b863b8b39898b6a95396526352a651862192a0a9409840954021309610321086b995b661a592a390a3b573a273827352736052847154715371a03150314031a621a9409840213096103210b79487a375a390a38493b783a27352732173a0739143a3715371437197317031
private theorem box27686_4_gram286_checked : box27686_4_gram286.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram285_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram286_run (by decide +kernel)

private def box27686_4_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram285_right.bind (run row27686Orientation.signs 32 0x76417621649061902130961060a996b898b661a590a321736052a6516451a051862132a0a690a940984021309610321086b996b861a590a3a27382735273217350736052703282a1a651a051a621862132a0a940984021309610321061a590a3a273827352732173507376a2605282a184715471a051a62132a0a9402130321087a375a390a3a27352732173a073807350737031))).map Grid.toRows)
private def box27686_4_gram287_run0 : Option (Grid 12) := box27686_4_gram287_run0Rows.map Grid.ofRows
private theorem box27686_4_gram287_run0_eq : (box27686_4_gram285_right.bind (run row27686Orientation.signs 32 0x76417621649061902130961060a996b898b661a590a321736052a6516451a051862132a0a690a940984021309610321086b996b861a590a3a27382735273217350736052703282a1a651a051a621862132a0a940984021309610321061a590a3a273827352732173507376a2605282a184715471a051a62132a0a9402130321087a375a390a3a27352732173a073807350737031)) = box27686_4_gram287_run0 := by decide +kernel

private def box27686_4_gram287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram287_run0.bind (run row27686Orientation.signs 32 0x76417621649061902130961060a996b898b661a590a321736052a6516451a051862132a0a690a940984021309610321086b996b861a590a3a27382735273217350736052703282a1a651a051a621862132a0a940))).map Grid.toRows)
private def box27686_4_gram287_run32 : Option (Grid 12) := box27686_4_gram287_run32Rows.map Grid.ofRows
private theorem box27686_4_gram287_run32_eq : (box27686_4_gram287_run0.bind (run row27686Orientation.signs 32 0x76417621649061902130961060a996b898b661a590a321736052a6516451a051862132a0a690a940984021309610321086b996b861a590a3a27382735273217350736052703282a1a651a051a621862132a0a940)) = box27686_4_gram287_run32 := by decide +kernel

private def box27686_4_gram287_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram287_run32.bind (run row27686Orientation.signs 10 0x76417621649061902130961060a996b898b661a5))).map Grid.toRows)
private def box27686_4_gram287_run64 : Option (Grid 12) := box27686_4_gram287_run64Rows.map Grid.ofRows
private theorem box27686_4_gram287_run64_eq : (box27686_4_gram287_run32.bind (run row27686Orientation.signs 10 0x76417621649061902130961060a996b898b661a5)) = box27686_4_gram287_run64 := by decide +kernel

private theorem box27686_4_gram287_run : box27686_4_gram285_right.bind (run row27686Orientation.signs 74 0x76417621649061902130961060a996b898b661a590a321736052a6516451a051862132a0a690a940984021309610321086b996b861a590a3a27382735273217350736052703282a1a651a051a621862132a0a940984021309610321061a590a3a273827352732173507376a2605282a184715471a051a62132a0a9402130321087a375a390a3a27352732173a073807350737031) = box27686_4_gram287_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x76417621649061902130961060a996b898b661a590a321736052a6516451a051862132a0a690a940984021309610321086b996b861a590a3a27382735273217350736052703282a1a651a051a621862132a0a940984021309610321061a590a3a273827352732173507376a2605282a184715471a051a62132a0a9402130321087a375a390a3a27352732173a073807350737031 box27686_4_gram287_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x76417621649061902130961060a996b898b661a590a321736052a6516451a051862132a0a690a940984021309610321086b996b861a590a3a27382735273217350736052703282a1a651a051a621862132a0a940 box27686_4_gram287_run32_eq (box27686_4_gram287_run64_eq))

def box27686_4_gram287 : Tree 12 := .close 74 0x76417621649061902130961060a996b898b661a590a321736052a6516451a051862132a0a690a940984021309610321086b996b861a590a3a27382735273217350736052703282a1a651a051a621862132a0a940984021309610321061a590a3a273827352732173507376a2605282a184715471a051a62132a0a9402130321087a375a390a3a27352732173a073807350737031
private theorem box27686_4_gram287_checked : box27686_4_gram287.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram285_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram287_run (by decide +kernel)

def box27686_4_gram285 : Tree 12 := .split 58 0x91402130321090a3849321736052a651a9409840321061a590a380a38493a651a0515041a031a621a94098402130321061a575a380a38493a27352732173703284715471a651a341a031a62198402130321084a761a5a67587a375a380a3a2732173807387a1a471a051a341a031a62121303210 3 7 (-1048045653849) box27686_4_gram286 box27686_4_gram287
private theorem box27686_4_gram285_checked : box27686_4_gram285.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram284_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram285_run box27686_4_gram285_left_eq box27686_4_gram285_right_eq box27686_4_gram286_checked box27686_4_gram287_checked

private def box27686_4_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram284_right.bind (run row27686Orientation.signs 32 0xa165a693a953a943954395626352a471a3715371437196a092a0a940321063b8a675b375b79497a375a392a352a371a321a390a3a983b783a2735273a1732173a073605287a173a1a471a371a931a431a0318621a3213210))).map Grid.toRows)
private def box27686_4_gram288_run0 : Option (Grid 12) := box27686_4_gram288_run0Rows.map Grid.ofRows
private theorem box27686_4_gram288_run0_eq : (box27686_4_gram284_right.bind (run row27686Orientation.signs 32 0xa165a693a953a943954395626352a471a3715371437196a092a0a940321063b8a675b375b79497a375a392a352a371a321a390a3a983b783a2735273a1732173a073605287a173a1a471a371a931a431a0318621a3213210)) = box27686_4_gram288_run0 := by decide +kernel

private def box27686_4_gram288_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram288_run0.bind (run row27686Orientation.signs 12 0xa165a693a953a943954395626352a471a3715371437196a0))).map Grid.toRows)
private def box27686_4_gram288_run32 : Option (Grid 12) := box27686_4_gram288_run32Rows.map Grid.ofRows
private theorem box27686_4_gram288_run32_eq : (box27686_4_gram288_run0.bind (run row27686Orientation.signs 12 0xa165a693a953a943954395626352a471a3715371437196a0)) = box27686_4_gram288_run32 := by decide +kernel

private theorem box27686_4_gram288_run : box27686_4_gram284_right.bind (run row27686Orientation.signs 44 0xa165a693a953a943954395626352a471a3715371437196a092a0a940321063b8a675b375b79497a375a392a352a371a321a390a3a983b783a2735273a1732173a073605287a173a1a471a371a931a431a0318621a3213210) = box27686_4_gram288_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0xa165a693a953a943954395626352a471a3715371437196a092a0a940321063b8a675b375b79497a375a392a352a371a321a390a3a983b783a2735273a1732173a073605287a173a1a471a371a931a431a0318621a3213210 box27686_4_gram288_run0_eq (box27686_4_gram288_run32_eq)

def box27686_4_gram288 : Tree 12 := .close 44 0xa165a693a953a943954395626352a471a3715371437196a092a0a940321063b8a675b375b79497a375a392a352a371a321a390a3a983b783a2735273a1732173a073605287a173a1a471a371a931a431a0318621a3213210
private theorem box27686_4_gram288_checked : box27686_4_gram288.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram284_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram288_run (by decide +kernel)

def box27686_4_gram284 : Tree 12 := .split 49 0x61a5a273827352732173a653635282a1213032105273217321303210217321303210217321303210217321303210a67587a321306320321075a321736052a3412130321052732173a471503140313270923075a3a17350739143a371537143717031 1 10 (171861207153911) box27686_4_gram285 box27686_4_gram288
private theorem box27686_4_gram284_checked : box27686_4_gram284.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram274_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram284_run box27686_4_gram284_left_eq box27686_4_gram284_right_eq box27686_4_gram285_checked box27686_4_gram288_checked

def box27686_4_gram274 : Tree 12 := .split 3 0x9541a93175a3 1 7 (-86612758542121) box27686_4_gram275 box27686_4_gram284
private theorem box27686_4_gram274_checked : box27686_4_gram274.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram266_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram274_run box27686_4_gram274_left_eq box27686_4_gram274_right_eq box27686_4_gram275_checked box27686_4_gram284_checked

def box27686_4_gram266 : Tree 12 := .split 5 0x437575a354a1a471a351 3 7 (-13151546745596) box27686_4_gram267 box27686_4_gram274
theorem box27686_4_gram266_checked : box27686_4_gram266.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram212_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram266_run box27686_4_gram266_left_eq box27686_4_gram266_right_eq box27686_4_gram267_checked box27686_4_gram274_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
