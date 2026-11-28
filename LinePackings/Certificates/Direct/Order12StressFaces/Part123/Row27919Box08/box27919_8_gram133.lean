module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box08.Bounds

/-! # Gram checks for row 27919 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_8_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram21_right.bind (run row27919Orientation.signs 13 0x97b8b785857171549853b7818571547171545471854171545471))).map Grid.toRows)
private def box27919_8_gram133_run0 : Option (Grid 12) := box27919_8_gram133_run0Rows.map Grid.ofRows
private theorem box27919_8_gram133_run0_eq : (box27919_8_gram21_right.bind (run row27919Orientation.signs 13 0x97b8b785857171549853b7818571547171545471854171545471)) = box27919_8_gram133_run0 := by decide +kernel

private theorem box27919_8_gram133_run : box27919_8_gram21_right.bind (run row27919Orientation.signs 13 0x97b8b785857171549853b7818571547171545471854171545471) = box27919_8_gram133_run0 :=
  box27919_8_gram133_run0_eq

private def box27919_8_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram133_run0 0 0 3 7 (68451477373796) false).map Grid.toRows)
private def box27919_8_gram133_left : Option (Grid 12) := box27919_8_gram133_leftRows.map Grid.ofRows
private theorem box27919_8_gram133_left_eq : splitChild? row27919Orientation.signs box27919_8_gram133_run0 0 0 3 7 (68451477373796) false = box27919_8_gram133_left := by decide +kernel

private def box27919_8_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram133_run0 0 0 3 7 (68451477373796) true).map Grid.toRows)
private def box27919_8_gram133_right : Option (Grid 12) := box27919_8_gram133_rightRows.map Grid.ofRows
private theorem box27919_8_gram133_right_eq : splitChild? row27919Orientation.signs box27919_8_gram133_run0 0 0 3 7 (68451477373796) true = box27919_8_gram133_right := by decide +kernel

private def box27919_8_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram133_left.bind (run row27919Orientation.signs 18 0x945053417154547143717154547171545471715454717154547143757154547150717031))).map Grid.toRows)
private def box27919_8_gram134_run0 : Option (Grid 12) := box27919_8_gram134_run0Rows.map Grid.ofRows
private theorem box27919_8_gram134_run0_eq : (box27919_8_gram133_left.bind (run row27919Orientation.signs 18 0x945053417154547143717154547171545471715454717154547143757154547150717031)) = box27919_8_gram134_run0 := by decide +kernel

private theorem box27919_8_gram134_run : box27919_8_gram133_left.bind (run row27919Orientation.signs 18 0x945053417154547143717154547171545471715454717154547143757154547150717031) = box27919_8_gram134_run0 :=
  box27919_8_gram134_run0_eq

private def box27919_8_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram134_run0 0 0 3 7 (45341255885944) false).map Grid.toRows)
private def box27919_8_gram134_left : Option (Grid 12) := box27919_8_gram134_leftRows.map Grid.ofRows
private theorem box27919_8_gram134_left_eq : splitChild? row27919Orientation.signs box27919_8_gram134_run0 0 0 3 7 (45341255885944) false = box27919_8_gram134_left := by decide +kernel

private def box27919_8_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram134_run0 0 0 3 7 (45341255885944) true).map Grid.toRows)
private def box27919_8_gram134_right : Option (Grid 12) := box27919_8_gram134_rightRows.map Grid.ofRows
private theorem box27919_8_gram134_right_eq : splitChild? row27919Orientation.signs box27919_8_gram134_run0 0 0 3 7 (45341255885944) true = box27919_8_gram134_right := by decide +kernel

private def box27919_8_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram134_left.bind (run row27919Orientation.signs 29 0x21a5217552a4a574a274a174a754a793a5935273a352423142503250a57452732173a7915341504140313270a194917397539453537143717031))).map Grid.toRows)
private def box27919_8_gram135_run0 : Option (Grid 12) := box27919_8_gram135_run0Rows.map Grid.ofRows
private theorem box27919_8_gram135_run0_eq : (box27919_8_gram134_left.bind (run row27919Orientation.signs 29 0x21a5217552a4a574a274a174a754a793a5935273a352423142503250a57452732173a7915341504140313270a194917397539453537143717031)) = box27919_8_gram135_run0 := by decide +kernel

private theorem box27919_8_gram135_run : box27919_8_gram134_left.bind (run row27919Orientation.signs 29 0x21a5217552a4a574a274a174a754a793a5935273a352423142503250a57452732173a7915341504140313270a194917397539453537143717031) = box27919_8_gram135_run0 :=
  box27919_8_gram135_run0_eq

def box27919_8_gram135 : Tree 12 := .close 29 0x21a5217552a4a574a274a174a754a793a5935273a352423142503250a57452732173a7915341504140313270a194917397539453537143717031
private theorem box27919_8_gram135_checked : box27919_8_gram135.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram134_left = true :=
  Tree.checkToFrom_close_eq box27919_8_gram135_run (by decide +kernel)

private def box27919_8_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram134_right.bind (run row27919Orientation.signs 26 0x32a5a395a574a274a754a793a593a352a395a574a793a593a253a352a574a791a194527391739753945342535341327043717031))).map Grid.toRows)
private def box27919_8_gram136_run0 : Option (Grid 12) := box27919_8_gram136_run0Rows.map Grid.ofRows
private theorem box27919_8_gram136_run0_eq : (box27919_8_gram134_right.bind (run row27919Orientation.signs 26 0x32a5a395a574a274a754a793a593a352a395a574a793a593a253a352a574a791a194527391739753945342535341327043717031)) = box27919_8_gram136_run0 := by decide +kernel

private theorem box27919_8_gram136_run : box27919_8_gram134_right.bind (run row27919Orientation.signs 26 0x32a5a395a574a274a754a793a593a352a395a574a793a593a253a352a574a791a194527391739753945342535341327043717031) = box27919_8_gram136_run0 :=
  box27919_8_gram136_run0_eq

def box27919_8_gram136 : Tree 12 := .close 26 0x32a5a395a574a274a754a793a593a352a395a574a793a593a253a352a574a791a194527391739753945342535341327043717031
private theorem box27919_8_gram136_checked : box27919_8_gram136.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram134_right = true :=
  Tree.checkToFrom_close_eq box27919_8_gram136_run (by decide +kernel)

def box27919_8_gram134 : Tree 12 := .split 18 0x945053417154547143717154547171545471715454717154547143757154547150717031 3 7 (45341255885944) box27919_8_gram135 box27919_8_gram136
private theorem box27919_8_gram134_checked : box27919_8_gram134.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram133_left = true :=
  Tree.checkToFrom_split_eq box27919_8_gram134_run box27919_8_gram134_left_eq box27919_8_gram134_right_eq box27919_8_gram135_checked box27919_8_gram136_checked

private def box27919_8_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram133_right.bind (run row27919Orientation.signs 20 0xa5747154547182717154547171545471437571545471537171545471715454717154547171545471))).map Grid.toRows)
private def box27919_8_gram137_run0 : Option (Grid 12) := box27919_8_gram137_run0Rows.map Grid.ofRows
private theorem box27919_8_gram137_run0_eq : (box27919_8_gram133_right.bind (run row27919Orientation.signs 20 0xa5747154547182717154547171545471437571545471537171545471715454717154547171545471)) = box27919_8_gram137_run0 := by decide +kernel

private theorem box27919_8_gram137_run : box27919_8_gram133_right.bind (run row27919Orientation.signs 20 0xa5747154547182717154547171545471437571545471537171545471715454717154547171545471) = box27919_8_gram137_run0 :=
  box27919_8_gram137_run0_eq

private def box27919_8_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram137_run0 0 0 3 7 (91561698861648) false).map Grid.toRows)
private def box27919_8_gram137_left : Option (Grid 12) := box27919_8_gram137_leftRows.map Grid.ofRows
private theorem box27919_8_gram137_left_eq : splitChild? row27919Orientation.signs box27919_8_gram137_run0 0 0 3 7 (91561698861648) false = box27919_8_gram137_left := by decide +kernel

private def box27919_8_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram137_run0 0 0 3 7 (91561698861648) true).map Grid.toRows)
private def box27919_8_gram137_right : Option (Grid 12) := box27919_8_gram137_rightRows.map Grid.ofRows
private theorem box27919_8_gram137_right_eq : splitChild? row27919Orientation.signs box27919_8_gram137_run0 0 0 3 7 (91561698861648) true = box27919_8_gram137_right := by decide +kernel

private def box27919_8_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram137_left.bind (run row27919Orientation.signs 6 0x978398719173975353717031))).map Grid.toRows)
private def box27919_8_gram138_run0 : Option (Grid 12) := box27919_8_gram138_run0Rows.map Grid.ofRows
private theorem box27919_8_gram138_run0_eq : (box27919_8_gram137_left.bind (run row27919Orientation.signs 6 0x978398719173975353717031)) = box27919_8_gram138_run0 := by decide +kernel

private theorem box27919_8_gram138_run : box27919_8_gram137_left.bind (run row27919Orientation.signs 6 0x978398719173975353717031) = box27919_8_gram138_run0 :=
  box27919_8_gram138_run0_eq

private def box27919_8_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram138_run0 0 0 3 7 (80006588117722) false).map Grid.toRows)
private def box27919_8_gram138_left : Option (Grid 12) := box27919_8_gram138_leftRows.map Grid.ofRows
private theorem box27919_8_gram138_left_eq : splitChild? row27919Orientation.signs box27919_8_gram138_run0 0 0 3 7 (80006588117722) false = box27919_8_gram138_left := by decide +kernel

private def box27919_8_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram138_run0 0 0 3 7 (80006588117722) true).map Grid.toRows)
private def box27919_8_gram138_right : Option (Grid 12) := box27919_8_gram138_rightRows.map Grid.ofRows
private theorem box27919_8_gram138_right_eq : splitChild? row27919Orientation.signs box27919_8_gram138_run0 0 0 3 7 (80006588117722) true = box27919_8_gram138_right := by decide +kernel

private def box27919_8_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram138_left.bind (run row27919Orientation.signs 31 0x412042a992a5a29592a4a57452739453a25392534253a543a79142715341218082703270a394a19497839873527391738073975394535371437170313270))).map Grid.toRows)
private def box27919_8_gram139_run0 : Option (Grid 12) := box27919_8_gram139_run0Rows.map Grid.ofRows
private theorem box27919_8_gram139_run0_eq : (box27919_8_gram138_left.bind (run row27919Orientation.signs 31 0x412042a992a5a29592a4a57452739453a25392534253a543a79142715341218082703270a394a19497839873527391738073975394535371437170313270)) = box27919_8_gram139_run0 := by decide +kernel

private theorem box27919_8_gram139_run : box27919_8_gram138_left.bind (run row27919Orientation.signs 31 0x412042a992a5a29592a4a57452739453a25392534253a543a79142715341218082703270a394a19497839873527391738073975394535371437170313270) = box27919_8_gram139_run0 :=
  box27919_8_gram139_run0_eq

def box27919_8_gram139 : Tree 12 := .close 31 0x412042a992a5a29592a4a57452739453a25392534253a543a79142715341218082703270a394a19497839873527391738073975394535371437170313270
private theorem box27919_8_gram139_checked : box27919_8_gram139.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram138_left = true :=
  Tree.checkToFrom_close_eq box27919_8_gram139_run (by decide +kernel)

private def box27919_8_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram138_right.bind (run row27919Orientation.signs 32 0x53a2a59252713271213092a532a5a395a29592a4a574a27452739253a7914271534121803270a19497839873827352739173807397539453425353714371327170313270))).map Grid.toRows)
private def box27919_8_gram140_run0 : Option (Grid 12) := box27919_8_gram140_run0Rows.map Grid.ofRows
private theorem box27919_8_gram140_run0_eq : (box27919_8_gram138_right.bind (run row27919Orientation.signs 32 0x53a2a59252713271213092a532a5a395a29592a4a574a27452739253a7914271534121803270a19497839873827352739173807397539453425353714371327170313270)) = box27919_8_gram140_run0 := by decide +kernel

private def box27919_8_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram140_run0.bind (run row27919Orientation.signs 2 0x53a2a592))).map Grid.toRows)
private def box27919_8_gram140_run32 : Option (Grid 12) := box27919_8_gram140_run32Rows.map Grid.ofRows
private theorem box27919_8_gram140_run32_eq : (box27919_8_gram140_run0.bind (run row27919Orientation.signs 2 0x53a2a592)) = box27919_8_gram140_run32 := by decide +kernel

private theorem box27919_8_gram140_run : box27919_8_gram138_right.bind (run row27919Orientation.signs 34 0x53a2a59252713271213092a532a5a395a29592a4a574a27452739253a7914271534121803270a19497839873827352739173807397539453425353714371327170313270) = box27919_8_gram140_run32 :=
  run_from_eq row27919Orientation.signs 32 2 0x53a2a59252713271213092a532a5a395a29592a4a574a27452739253a7914271534121803270a19497839873827352739173807397539453425353714371327170313270 box27919_8_gram140_run0_eq (box27919_8_gram140_run32_eq)

def box27919_8_gram140 : Tree 12 := .close 34 0x53a2a59252713271213092a532a5a395a29592a4a574a27452739253a7914271534121803270a19497839873827352739173807397539453425353714371327170313270
private theorem box27919_8_gram140_checked : box27919_8_gram140.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram138_right = true :=
  Tree.checkToFrom_close_eq box27919_8_gram140_run (by decide +kernel)

def box27919_8_gram138 : Tree 12 := .split 6 0x978398719173975353717031 3 7 (80006588117722) box27919_8_gram139 box27919_8_gram140
private theorem box27919_8_gram138_checked : box27919_8_gram138.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram137_left = true :=
  Tree.checkToFrom_split_eq box27919_8_gram138_run box27919_8_gram138_left_eq box27919_8_gram138_right_eq box27919_8_gram139_checked box27919_8_gram140_checked

private def box27919_8_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram137_right.bind (run row27919Orientation.signs 7 0x3210b1752130b785857181733271))).map Grid.toRows)
private def box27919_8_gram141_run0 : Option (Grid 12) := box27919_8_gram141_run0Rows.map Grid.ofRows
private theorem box27919_8_gram141_run0_eq : (box27919_8_gram137_right.bind (run row27919Orientation.signs 7 0x3210b1752130b785857181733271)) = box27919_8_gram141_run0 := by decide +kernel

private theorem box27919_8_gram141_run : box27919_8_gram137_right.bind (run row27919Orientation.signs 7 0x3210b1752130b785857181733271) = box27919_8_gram141_run0 :=
  box27919_8_gram141_run0_eq

private def box27919_8_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram141_run0 0 0 3 7 (103116809605574) false).map Grid.toRows)
private def box27919_8_gram141_left : Option (Grid 12) := box27919_8_gram141_leftRows.map Grid.ofRows
private theorem box27919_8_gram141_left_eq : splitChild? row27919Orientation.signs box27919_8_gram141_run0 0 0 3 7 (103116809605574) false = box27919_8_gram141_left := by decide +kernel

private def box27919_8_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram141_run0 0 0 3 7 (103116809605574) true).map Grid.toRows)
private def box27919_8_gram141_right : Option (Grid 12) := box27919_8_gram141_rightRows.map Grid.ofRows
private theorem box27919_8_gram141_right_eq : splitChild? row27919Orientation.signs box27919_8_gram141_run0 0 0 3 7 (103116809605574) true = box27919_8_gram141_right := by decide +kernel

private def box27919_8_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram141_left.bind (run row27919Orientation.signs 13 0x21b6b285618461828571827152712180827061b8817380737031))).map Grid.toRows)
private def box27919_8_gram142_run0 : Option (Grid 12) := box27919_8_gram142_run0Rows.map Grid.ofRows
private theorem box27919_8_gram142_run0_eq : (box27919_8_gram141_left.bind (run row27919Orientation.signs 13 0x21b6b285618461828571827152712180827061b8817380737031)) = box27919_8_gram142_run0 := by decide +kernel

private theorem box27919_8_gram142_run : box27919_8_gram141_left.bind (run row27919Orientation.signs 13 0x21b6b285618461828571827152712180827061b8817380737031) = box27919_8_gram142_run0 :=
  box27919_8_gram142_run0_eq

def box27919_8_gram142 : Tree 12 := .close 13 0x21b6b285618461828571827152712180827061b8817380737031
private theorem box27919_8_gram142_checked : box27919_8_gram142.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram141_left = true :=
  Tree.checkToFrom_close_eq box27919_8_gram142_run (by decide +kernel)

private def box27919_8_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram141_right.bind (run row27919Orientation.signs 14 0x21b6b28561846182857182715271218061b882738173807332717031))).map Grid.toRows)
private def box27919_8_gram143_run0 : Option (Grid 12) := box27919_8_gram143_run0Rows.map Grid.ofRows
private theorem box27919_8_gram143_run0_eq : (box27919_8_gram141_right.bind (run row27919Orientation.signs 14 0x21b6b28561846182857182715271218061b882738173807332717031)) = box27919_8_gram143_run0 := by decide +kernel

private theorem box27919_8_gram143_run : box27919_8_gram141_right.bind (run row27919Orientation.signs 14 0x21b6b28561846182857182715271218061b882738173807332717031) = box27919_8_gram143_run0 :=
  box27919_8_gram143_run0_eq

def box27919_8_gram143 : Tree 12 := .close 14 0x21b6b28561846182857182715271218061b882738173807332717031
private theorem box27919_8_gram143_checked : box27919_8_gram143.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram141_right = true :=
  Tree.checkToFrom_close_eq box27919_8_gram143_run (by decide +kernel)

def box27919_8_gram141 : Tree 12 := .split 7 0x3210b1752130b785857181733271 3 7 (103116809605574) box27919_8_gram142 box27919_8_gram143
private theorem box27919_8_gram141_checked : box27919_8_gram141.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram137_right = true :=
  Tree.checkToFrom_split_eq box27919_8_gram141_run box27919_8_gram141_left_eq box27919_8_gram141_right_eq box27919_8_gram142_checked box27919_8_gram143_checked

def box27919_8_gram137 : Tree 12 := .split 20 0xa5747154547182717154547171545471437571545471537171545471715454717154547171545471 3 7 (91561698861648) box27919_8_gram138 box27919_8_gram141
private theorem box27919_8_gram137_checked : box27919_8_gram137.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram133_right = true :=
  Tree.checkToFrom_split_eq box27919_8_gram137_run box27919_8_gram137_left_eq box27919_8_gram137_right_eq box27919_8_gram138_checked box27919_8_gram141_checked

def box27919_8_gram133 : Tree 12 := .split 13 0x97b8b785857171549853b7818571547171545471854171545471 3 7 (68451477373796) box27919_8_gram134 box27919_8_gram137
theorem box27919_8_gram133_checked : box27919_8_gram133.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram21_right = true :=
  Tree.checkToFrom_split_eq box27919_8_gram133_run box27919_8_gram133_left_eq box27919_8_gram133_right_eq box27919_8_gram134_checked box27919_8_gram137_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
