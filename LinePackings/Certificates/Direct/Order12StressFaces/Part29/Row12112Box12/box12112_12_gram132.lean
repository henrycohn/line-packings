module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.Bounds

/-! # Gram checks for row 12112 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_12_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram131_left.bind (run row12112Orientation.signs 8 0x75637683867351635162863265326132))).map Grid.toRows)
private def box12112_12_gram132_run0 : Option (Grid 12) := box12112_12_gram132_run0Rows.map Grid.ofRows
private theorem box12112_12_gram132_run0_eq : (box12112_12_gram131_left.bind (run row12112Orientation.signs 8 0x75637683867351635162863265326132)) = box12112_12_gram132_run0 := by decide +kernel

private theorem box12112_12_gram132_run : box12112_12_gram131_left.bind (run row12112Orientation.signs 8 0x75637683867351635162863265326132) = box12112_12_gram132_run0 :=
  box12112_12_gram132_run0_eq

private def box12112_12_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram132_run0 0 0 2 8 (-182923577977627) false).map Grid.toRows)
private def box12112_12_gram132_left : Option (Grid 12) := box12112_12_gram132_leftRows.map Grid.ofRows
private theorem box12112_12_gram132_left_eq : splitChild? row12112Orientation.signs box12112_12_gram132_run0 0 0 2 8 (-182923577977627) false = box12112_12_gram132_left := by decide +kernel

private def box12112_12_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram132_run0 0 0 2 8 (-182923577977627) true).map Grid.toRows)
private def box12112_12_gram132_right : Option (Grid 12) := box12112_12_gram132_rightRows.map Grid.ofRows
private theorem box12112_12_gram132_right_eq : splitChild? row12112Orientation.signs box12112_12_gram132_run0 0 0 2 8 (-182923577977627) true = box12112_12_gram132_right := by decide +kernel

private def box12112_12_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram132_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_12_gram133_run0 : Option (Grid 12) := box12112_12_gram133_run0Rows.map Grid.ofRows
private theorem box12112_12_gram133_run0_eq : (box12112_12_gram132_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_12_gram133_run0 := by decide +kernel

private theorem box12112_12_gram133_run : box12112_12_gram132_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_12_gram133_run0 :=
  box12112_12_gram133_run0_eq

def box12112_12_gram133 : Tree 12 := .close 1 0x8120
private theorem box12112_12_gram133_checked : box12112_12_gram133.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram132_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram133_run (by decide +kernel)

private def box12112_12_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram132_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_12_gram134_run0 : Option (Grid 12) := box12112_12_gram134_run0Rows.map Grid.ofRows
private theorem box12112_12_gram134_run0_eq : (box12112_12_gram132_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_12_gram134_run0 := by decide +kernel

private theorem box12112_12_gram134_run : box12112_12_gram132_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_12_gram134_run0 :=
  box12112_12_gram134_run0_eq

private def box12112_12_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram134_run0 0 0 2 3 (33918302274027) false).map Grid.toRows)
private def box12112_12_gram134_left : Option (Grid 12) := box12112_12_gram134_leftRows.map Grid.ofRows
private theorem box12112_12_gram134_left_eq : splitChild? row12112Orientation.signs box12112_12_gram134_run0 0 0 2 3 (33918302274027) false = box12112_12_gram134_left := by decide +kernel

private def box12112_12_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram134_run0 0 0 2 3 (33918302274027) true).map Grid.toRows)
private def box12112_12_gram134_right : Option (Grid 12) := box12112_12_gram134_rightRows.map Grid.ofRows
private theorem box12112_12_gram134_right_eq : splitChild? row12112Orientation.signs box12112_12_gram134_run0 0 0 2 3 (33918302274027) true = box12112_12_gram134_right := by decide +kernel

private def box12112_12_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram134_left.bind (run row12112Orientation.signs 5 0x92719172728386322130))).map Grid.toRows)
private def box12112_12_gram135_run0 : Option (Grid 12) := box12112_12_gram135_run0Rows.map Grid.ofRows
private theorem box12112_12_gram135_run0_eq : (box12112_12_gram134_left.bind (run row12112Orientation.signs 5 0x92719172728386322130)) = box12112_12_gram135_run0 := by decide +kernel

private theorem box12112_12_gram135_run : box12112_12_gram134_left.bind (run row12112Orientation.signs 5 0x92719172728386322130) = box12112_12_gram135_run0 :=
  box12112_12_gram135_run0_eq

private def box12112_12_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram135_run0 0 0 3 6 (-21694348053361) false).map Grid.toRows)
private def box12112_12_gram135_left : Option (Grid 12) := box12112_12_gram135_leftRows.map Grid.ofRows
private theorem box12112_12_gram135_left_eq : splitChild? row12112Orientation.signs box12112_12_gram135_run0 0 0 3 6 (-21694348053361) false = box12112_12_gram135_left := by decide +kernel

private def box12112_12_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram135_run0 0 0 3 6 (-21694348053361) true).map Grid.toRows)
private def box12112_12_gram135_right : Option (Grid 12) := box12112_12_gram135_rightRows.map Grid.ofRows
private theorem box12112_12_gram135_right_eq : splitChild? row12112Orientation.signs box12112_12_gram135_run0 0 0 3 6 (-21694348053361) true = box12112_12_gram135_right := by decide +kernel

private def box12112_12_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram135_left.bind (run row12112Orientation.signs 8 0x8673b263936250628632653261326032))).map Grid.toRows)
private def box12112_12_gram136_run0 : Option (Grid 12) := box12112_12_gram136_run0Rows.map Grid.ofRows
private theorem box12112_12_gram136_run0_eq : (box12112_12_gram135_left.bind (run row12112Orientation.signs 8 0x8673b263936250628632653261326032)) = box12112_12_gram136_run0 := by decide +kernel

private theorem box12112_12_gram136_run : box12112_12_gram135_left.bind (run row12112Orientation.signs 8 0x8673b263936250628632653261326032) = box12112_12_gram136_run0 :=
  box12112_12_gram136_run0_eq

private def box12112_12_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram136_run0 0 0 2 8 (-171290758699652) false).map Grid.toRows)
private def box12112_12_gram136_left : Option (Grid 12) := box12112_12_gram136_leftRows.map Grid.ofRows
private theorem box12112_12_gram136_left_eq : splitChild? row12112Orientation.signs box12112_12_gram136_run0 0 0 2 8 (-171290758699652) false = box12112_12_gram136_left := by decide +kernel

private def box12112_12_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram136_run0 0 0 2 8 (-171290758699652) true).map Grid.toRows)
private def box12112_12_gram136_right : Option (Grid 12) := box12112_12_gram136_rightRows.map Grid.ofRows
private theorem box12112_12_gram136_right_eq : splitChild? row12112Orientation.signs box12112_12_gram136_run0 0 0 2 8 (-171290758699652) true = box12112_12_gram136_right := by decide +kernel

private def box12112_12_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram136_left.bind (run row12112Orientation.signs 32 0x72a474834263a253a3426432a251a3414231a7214321849074ba4398a3b793659065a194426351632163a2539582b372a172b432713264814081927190714361a2514251a941a34164316031a7218490648042104398a3b761978196b37691767695a2857285a875936590659783b263516321639582b372a1727532713284914391927190714051a72161978196b3769176a2857285a87593659065a1948163716351632163a7b2958275326532703261979286917672857683758372839183756353825082863281328032))).map Grid.toRows)
private def box12112_12_gram137_run0 : Option (Grid 12) := box12112_12_gram137_run0Rows.map Grid.ofRows
private theorem box12112_12_gram137_run0_eq : (box12112_12_gram136_left.bind (run row12112Orientation.signs 32 0x72a474834263a253a3426432a251a3414231a7214321849074ba4398a3b793659065a194426351632163a2539582b372a172b432713264814081927190714361a2514251a941a34164316031a7218490648042104398a3b761978196b37691767695a2857285a875936590659783b263516321639582b372a1727532713284914391927190714051a72161978196b3769176a2857285a87593659065a1948163716351632163a7b2958275326532703261979286917672857683758372839183756353825082863281328032)) = box12112_12_gram137_run0 := by decide +kernel

private def box12112_12_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram137_run0.bind (run row12112Orientation.signs 32 0x72a474834263a253a3426432a251a3414231a7214321849074ba4398a3b793659065a194426351632163a2539582b372a172b432713264814081927190714361a2514251a941a34164316031a7218490648042104398a3b761978196b37691767695a2857285a875936590659783b263516321639582b372a1727532713284914391927190714051a7216197))).map Grid.toRows)
private def box12112_12_gram137_run32 : Option (Grid 12) := box12112_12_gram137_run32Rows.map Grid.ofRows
private theorem box12112_12_gram137_run32_eq : (box12112_12_gram137_run0.bind (run row12112Orientation.signs 32 0x72a474834263a253a3426432a251a3414231a7214321849074ba4398a3b793659065a194426351632163a2539582b372a172b432713264814081927190714361a2514251a941a34164316031a7218490648042104398a3b761978196b37691767695a2857285a875936590659783b263516321639582b372a1727532713284914391927190714051a7216197)) = box12112_12_gram137_run32 := by decide +kernel

private def box12112_12_gram137_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram137_run32.bind (run row12112Orientation.signs 32 0x72a474834263a253a3426432a251a3414231a7214321849074ba4398a3b793659065a194426351632163a2539582b372a172b432713264814081927190714361a2514251a941a34164316031))).map Grid.toRows)
private def box12112_12_gram137_run64 : Option (Grid 12) := box12112_12_gram137_run64Rows.map Grid.ofRows
private theorem box12112_12_gram137_run64_eq : (box12112_12_gram137_run32.bind (run row12112Orientation.signs 32 0x72a474834263a253a3426432a251a3414231a7214321849074ba4398a3b793659065a194426351632163a2539582b372a172b432713264814081927190714361a2514251a941a34164316031)) = box12112_12_gram137_run64 := by decide +kernel

private def box12112_12_gram137_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram137_run64.bind (run row12112Orientation.signs 6 0x72a474834263a253a3426432))).map Grid.toRows)
private def box12112_12_gram137_run96 : Option (Grid 12) := box12112_12_gram137_run96Rows.map Grid.ofRows
private theorem box12112_12_gram137_run96_eq : (box12112_12_gram137_run64.bind (run row12112Orientation.signs 6 0x72a474834263a253a3426432)) = box12112_12_gram137_run96 := by decide +kernel

private theorem box12112_12_gram137_run : box12112_12_gram136_left.bind (run row12112Orientation.signs 102 0x72a474834263a253a3426432a251a3414231a7214321849074ba4398a3b793659065a194426351632163a2539582b372a172b432713264814081927190714361a2514251a941a34164316031a7218490648042104398a3b761978196b37691767695a2857285a875936590659783b263516321639582b372a1727532713284914391927190714051a72161978196b3769176a2857285a87593659065a1948163716351632163a7b2958275326532703261979286917672857683758372839183756353825082863281328032) = box12112_12_gram137_run96 :=
  run_from_eq row12112Orientation.signs 32 70 0x72a474834263a253a3426432a251a3414231a7214321849074ba4398a3b793659065a194426351632163a2539582b372a172b432713264814081927190714361a2514251a941a34164316031a7218490648042104398a3b761978196b37691767695a2857285a875936590659783b263516321639582b372a1727532713284914391927190714051a72161978196b3769176a2857285a87593659065a1948163716351632163a7b2958275326532703261979286917672857683758372839183756353825082863281328032 box12112_12_gram137_run0_eq (run_from_eq row12112Orientation.signs 32 38 0x72a474834263a253a3426432a251a3414231a7214321849074ba4398a3b793659065a194426351632163a2539582b372a172b432713264814081927190714361a2514251a941a34164316031a7218490648042104398a3b761978196b37691767695a2857285a875936590659783b263516321639582b372a1727532713284914391927190714051a7216197 box12112_12_gram137_run32_eq (run_from_eq row12112Orientation.signs 32 6 0x72a474834263a253a3426432a251a3414231a7214321849074ba4398a3b793659065a194426351632163a2539582b372a172b432713264814081927190714361a2514251a941a34164316031 box12112_12_gram137_run64_eq (box12112_12_gram137_run96_eq)))

def box12112_12_gram137 : Tree 12 := .close 102 0x72a474834263a253a3426432a251a3414231a7214321849074ba4398a3b793659065a194426351632163a2539582b372a172b432713264814081927190714361a2514251a941a34164316031a7218490648042104398a3b761978196b37691767695a2857285a875936590659783b263516321639582b372a1727532713284914391927190714051a72161978196b3769176a2857285a87593659065a1948163716351632163a7b2958275326532703261979286917672857683758372839183756353825082863281328032
private theorem box12112_12_gram137_checked : box12112_12_gram137.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram136_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram137_run (by decide +kernel)

private def box12112_12_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram136_right.bind (run row12112Orientation.signs 8 0x7285917275329286a285728550828652))).map Grid.toRows)
private def box12112_12_gram138_run0 : Option (Grid 12) := box12112_12_gram138_run0Rows.map Grid.ofRows
private theorem box12112_12_gram138_run0_eq : (box12112_12_gram136_right.bind (run row12112Orientation.signs 8 0x7285917275329286a285728550828652)) = box12112_12_gram138_run0 := by decide +kernel

private theorem box12112_12_gram138_run : box12112_12_gram136_right.bind (run row12112Orientation.signs 8 0x7285917275329286a285728550828652) = box12112_12_gram138_run0 :=
  box12112_12_gram138_run0_eq

private def box12112_12_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram138_run0 0 0 2 3 (26991205180002) false).map Grid.toRows)
private def box12112_12_gram138_left : Option (Grid 12) := box12112_12_gram138_leftRows.map Grid.ofRows
private theorem box12112_12_gram138_left_eq : splitChild? row12112Orientation.signs box12112_12_gram138_run0 0 0 2 3 (26991205180002) false = box12112_12_gram138_left := by decide +kernel

private def box12112_12_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram138_run0 0 0 2 3 (26991205180002) true).map Grid.toRows)
private def box12112_12_gram138_right : Option (Grid 12) := box12112_12_gram138_rightRows.map Grid.ofRows
private theorem box12112_12_gram138_right_eq : splitChild? row12112Orientation.signs box12112_12_gram138_run0 0 0 2 3 (26991205180002) true = box12112_12_gram138_right := by decide +kernel

private def box12112_12_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram138_left.bind (run row12112Orientation.signs 14 0x7285b37676327532713272857532b165728391728652863265322130))).map Grid.toRows)
private def box12112_12_gram139_run0 : Option (Grid 12) := box12112_12_gram139_run0Rows.map Grid.ofRows
private theorem box12112_12_gram139_run0_eq : (box12112_12_gram138_left.bind (run row12112Orientation.signs 14 0x7285b37676327532713272857532b165728391728652863265322130)) = box12112_12_gram139_run0 := by decide +kernel

private theorem box12112_12_gram139_run : box12112_12_gram138_left.bind (run row12112Orientation.signs 14 0x7285b37676327532713272857532b165728391728652863265322130) = box12112_12_gram139_run0 :=
  box12112_12_gram139_run0_eq

private def box12112_12_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram139_run0 0 0 3 6 (-27691283963544) false).map Grid.toRows)
private def box12112_12_gram139_left : Option (Grid 12) := box12112_12_gram139_leftRows.map Grid.ofRows
private theorem box12112_12_gram139_left_eq : splitChild? row12112Orientation.signs box12112_12_gram139_run0 0 0 3 6 (-27691283963544) false = box12112_12_gram139_left := by decide +kernel

private def box12112_12_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram139_run0 0 0 3 6 (-27691283963544) true).map Grid.toRows)
private def box12112_12_gram139_right : Option (Grid 12) := box12112_12_gram139_rightRows.map Grid.ofRows
private theorem box12112_12_gram139_right_eq : splitChild? row12112Orientation.signs box12112_12_gram139_run0 0 0 3 6 (-27691283963544) true = box12112_12_gram139_right := by decide +kernel

private def box12112_12_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram139_left.bind (run row12112Orientation.signs 32 0xb2a3b263a253a321a150a31051baa0b8a3b7a8b5b1a5a285b563b163b063b372b032b871b361a051a721a8b5b1a5b863b563b263b163816351632163b372b1327132619791769783b2632163b372619793659783b2639582b37292719365a1949783b26395829362a05292719286b3769176768350628632653261326032))).map Grid.toRows)
private def box12112_12_gram140_run0 : Option (Grid 12) := box12112_12_gram140_run0Rows.map Grid.ofRows
private theorem box12112_12_gram140_run0_eq : (box12112_12_gram139_left.bind (run row12112Orientation.signs 32 0xb2a3b263a253a321a150a31051baa0b8a3b7a8b5b1a5a285b563b163b063b372b032b871b361a051a721a8b5b1a5b863b563b263b163816351632163b372b1327132619791769783b2632163b372619793659783b2639582b37292719365a1949783b26395829362a05292719286b3769176768350628632653261326032)) = box12112_12_gram140_run0 := by decide +kernel

private def box12112_12_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram140_run0.bind (run row12112Orientation.signs 31 0xb2a3b263a253a321a150a31051baa0b8a3b7a8b5b1a5a285b563b163b063b372b032b871b361a051a721a8b5b1a5b863b563b263b163816351632163b372))).map Grid.toRows)
private def box12112_12_gram140_run32 : Option (Grid 12) := box12112_12_gram140_run32Rows.map Grid.ofRows
private theorem box12112_12_gram140_run32_eq : (box12112_12_gram140_run0.bind (run row12112Orientation.signs 31 0xb2a3b263a253a321a150a31051baa0b8a3b7a8b5b1a5a285b563b163b063b372b032b871b361a051a721a8b5b1a5b863b563b263b163816351632163b372)) = box12112_12_gram140_run32 := by decide +kernel

private theorem box12112_12_gram140_run : box12112_12_gram139_left.bind (run row12112Orientation.signs 63 0xb2a3b263a253a321a150a31051baa0b8a3b7a8b5b1a5a285b563b163b063b372b032b871b361a051a721a8b5b1a5b863b563b263b163816351632163b372b1327132619791769783b2632163b372619793659783b2639582b37292719365a1949783b26395829362a05292719286b3769176768350628632653261326032) = box12112_12_gram140_run32 :=
  run_from_eq row12112Orientation.signs 32 31 0xb2a3b263a253a321a150a31051baa0b8a3b7a8b5b1a5a285b563b163b063b372b032b871b361a051a721a8b5b1a5b863b563b263b163816351632163b372b1327132619791769783b2632163b372619793659783b2639582b37292719365a1949783b26395829362a05292719286b3769176768350628632653261326032 box12112_12_gram140_run0_eq (box12112_12_gram140_run32_eq)

def box12112_12_gram140 : Tree 12 := .close 63 0xb2a3b263a253a321a150a31051baa0b8a3b7a8b5b1a5a285b563b163b063b372b032b871b361a051a721a8b5b1a5b863b563b263b163816351632163b372b1327132619791769783b2632163b372619793659783b2639582b37292719365a1949783b26395829362a05292719286b3769176768350628632653261326032
private theorem box12112_12_gram140_checked : box12112_12_gram140.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram139_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram140_run (by decide +kernel)

private def box12112_12_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram139_right.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a152b532a2b1a72151bab1a5a285a194b563b263b372b1329176a8b59783b863b563b263b3729365b2639582b3729271b263b37292867683b2635163865265326132))).map Grid.toRows)
private def box12112_12_gram141_run0 : Option (Grid 12) := box12112_12_gram141_run0Rows.map Grid.ofRows
private theorem box12112_12_gram141_run0_eq : (box12112_12_gram139_right.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a152b532a2b1a72151bab1a5a285a194b563b263b372b1329176a8b59783b863b563b263b3729365b2639582b3729271b263b37292867683b2635163865265326132)) = box12112_12_gram141_run0 := by decide +kernel

private def box12112_12_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram141_run0.bind (run row12112Orientation.signs 4 0x51baa1b7b1a5a152))).map Grid.toRows)
private def box12112_12_gram141_run32 : Option (Grid 12) := box12112_12_gram141_run32Rows.map Grid.ofRows
private theorem box12112_12_gram141_run32_eq : (box12112_12_gram141_run0.bind (run row12112Orientation.signs 4 0x51baa1b7b1a5a152)) = box12112_12_gram141_run32 := by decide +kernel

private theorem box12112_12_gram141_run : box12112_12_gram139_right.bind (run row12112Orientation.signs 36 0x51baa1b7b1a5a152b532a2b1a72151bab1a5a285a194b563b263b372b1329176a8b59783b863b563b263b3729365b2639582b3729271b263b37292867683b2635163865265326132) = box12112_12_gram141_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x51baa1b7b1a5a152b532a2b1a72151bab1a5a285a194b563b263b372b1329176a8b59783b863b563b263b3729365b2639582b3729271b263b37292867683b2635163865265326132 box12112_12_gram141_run0_eq (box12112_12_gram141_run32_eq)

def box12112_12_gram141 : Tree 12 := .close 36 0x51baa1b7b1a5a152b532a2b1a72151bab1a5a285a194b563b263b372b1329176a8b59783b863b563b263b3729365b2639582b3729271b263b37292867683b2635163865265326132
private theorem box12112_12_gram141_checked : box12112_12_gram141.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram139_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram141_run (by decide +kernel)

def box12112_12_gram139 : Tree 12 := .split 14 0x7285b37676327532713272857532b165728391728652863265322130 3 6 (-27691283963544) box12112_12_gram140 box12112_12_gram141
private theorem box12112_12_gram139_checked : box12112_12_gram139.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram138_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram139_run box12112_12_gram139_left_eq box12112_12_gram139_right_eq box12112_12_gram140_checked box12112_12_gram141_checked

private def box12112_12_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram138_right.bind (run row12112Orientation.signs 16 0x1063603232616321619797837683918393628632763281327132613292712130))).map Grid.toRows)
private def box12112_12_gram142_run0 : Option (Grid 12) := box12112_12_gram142_run0Rows.map Grid.ofRows
private theorem box12112_12_gram142_run0_eq : (box12112_12_gram138_right.bind (run row12112Orientation.signs 16 0x1063603232616321619797837683918393628632763281327132613292712130)) = box12112_12_gram142_run0 := by decide +kernel

private theorem box12112_12_gram142_run : box12112_12_gram138_right.bind (run row12112Orientation.signs 16 0x1063603232616321619797837683918393628632763281327132613292712130) = box12112_12_gram142_run0 :=
  box12112_12_gram142_run0_eq

def box12112_12_gram142 : Tree 12 := .close 16 0x1063603232616321619797837683918393628632763281327132613292712130
private theorem box12112_12_gram142_checked : box12112_12_gram142.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram138_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram142_run (by decide +kernel)

def box12112_12_gram138 : Tree 12 := .split 8 0x7285917275329286a285728550828652 2 3 (26991205180002) box12112_12_gram139 box12112_12_gram142
private theorem box12112_12_gram138_checked : box12112_12_gram138.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram136_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram138_run box12112_12_gram138_left_eq box12112_12_gram138_right_eq box12112_12_gram139_checked box12112_12_gram142_checked

def box12112_12_gram136 : Tree 12 := .split 8 0x8673b263936250628632653261326032 2 8 (-171290758699652) box12112_12_gram137 box12112_12_gram138
private theorem box12112_12_gram136_checked : box12112_12_gram136.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram135_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram136_run box12112_12_gram136_left_eq box12112_12_gram136_right_eq box12112_12_gram137_checked box12112_12_gram138_checked

private def box12112_12_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram135_right.bind (run row12112Orientation.signs 2 0x65326132))).map Grid.toRows)
private def box12112_12_gram143_run0 : Option (Grid 12) := box12112_12_gram143_run0Rows.map Grid.ofRows
private theorem box12112_12_gram143_run0_eq : (box12112_12_gram135_right.bind (run row12112Orientation.signs 2 0x65326132)) = box12112_12_gram143_run0 := by decide +kernel

private theorem box12112_12_gram143_run : box12112_12_gram135_right.bind (run row12112Orientation.signs 2 0x65326132) = box12112_12_gram143_run0 :=
  box12112_12_gram143_run0_eq

private def box12112_12_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram143_run0 0 0 2 8 (-171290758699652) false).map Grid.toRows)
private def box12112_12_gram143_left : Option (Grid 12) := box12112_12_gram143_leftRows.map Grid.ofRows
private theorem box12112_12_gram143_left_eq : splitChild? row12112Orientation.signs box12112_12_gram143_run0 0 0 2 8 (-171290758699652) false = box12112_12_gram143_left := by decide +kernel

private def box12112_12_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram143_run0 0 0 2 8 (-171290758699652) true).map Grid.toRows)
private def box12112_12_gram143_right : Option (Grid 12) := box12112_12_gram143_rightRows.map Grid.ofRows
private theorem box12112_12_gram143_right_eq : splitChild? row12112Orientation.signs box12112_12_gram143_run0 0 0 2 8 (-171290758699652) true = box12112_12_gram143_right := by decide +kernel

private def box12112_12_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram143_left.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a194b563b163b3727132a941a72151ba6197b1a5a19497839183b563b263b1635163b372a1729365b26321639582b372813271329271a7216197a2857285a87597839183b2632163b372a17276327532b13281327132a7216197a2857285a875936597839183b26321639582b372a1727632b263753271329271a7216197b3879286a28572859365a194b173b86386539582b372917276327532653271329271b38792867285768375837283b86375638653538286328132))).map Grid.toRows)
private def box12112_12_gram144_run0 : Option (Grid 12) := box12112_12_gram144_run0Rows.map Grid.ofRows
private theorem box12112_12_gram144_run0_eq : (box12112_12_gram143_left.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a194b563b163b3727132a941a72151ba6197b1a5a19497839183b563b263b1635163b372a1729365b26321639582b372813271329271a7216197a2857285a87597839183b2632163b372a17276327532b13281327132a7216197a2857285a875936597839183b26321639582b372a1727632b263753271329271a7216197b3879286a28572859365a194b173b86386539582b372917276327532653271329271b38792867285768375837283b86375638653538286328132)) = box12112_12_gram144_run0 := by decide +kernel

private def box12112_12_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram144_run0.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a194b563b163b3727132a941a72151ba6197b1a5a19497839183b563b263b1635163b372a1729365b26321639582b372813271329271a7216197a2857285a87597839183b2632163b372a17276327532b13281327132a7216197a2857285a875936597839183b26321639582b372a1727632b26375327132))).map Grid.toRows)
private def box12112_12_gram144_run32 : Option (Grid 12) := box12112_12_gram144_run32Rows.map Grid.ofRows
private theorem box12112_12_gram144_run32_eq : (box12112_12_gram144_run0.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a194b563b163b3727132a941a72151ba6197b1a5a19497839183b563b263b1635163b372a1729365b26321639582b372813271329271a7216197a2857285a87597839183b2632163b372a17276327532b13281327132a7216197a2857285a875936597839183b26321639582b372a1727632b26375327132)) = box12112_12_gram144_run32 := by decide +kernel

private def box12112_12_gram144_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram144_run32.bind (run row12112Orientation.signs 31 0x51baa1b7b1a5a194b563b163b3727132a941a72151ba6197b1a5a19497839183b563b263b1635163b372a1729365b26321639582b372813271329271a721))).map Grid.toRows)
private def box12112_12_gram144_run64 : Option (Grid 12) := box12112_12_gram144_run64Rows.map Grid.ofRows
private theorem box12112_12_gram144_run64_eq : (box12112_12_gram144_run32.bind (run row12112Orientation.signs 31 0x51baa1b7b1a5a194b563b163b3727132a941a72151ba6197b1a5a19497839183b563b263b1635163b372a1729365b26321639582b372813271329271a721)) = box12112_12_gram144_run64 := by decide +kernel

private theorem box12112_12_gram144_run : box12112_12_gram143_left.bind (run row12112Orientation.signs 95 0x51baa1b7b1a5a194b563b163b3727132a941a72151ba6197b1a5a19497839183b563b263b1635163b372a1729365b26321639582b372813271329271a7216197a2857285a87597839183b2632163b372a17276327532b13281327132a7216197a2857285a875936597839183b26321639582b372a1727632b263753271329271a7216197b3879286a28572859365a194b173b86386539582b372917276327532653271329271b38792867285768375837283b86375638653538286328132) = box12112_12_gram144_run64 :=
  run_from_eq row12112Orientation.signs 32 63 0x51baa1b7b1a5a194b563b163b3727132a941a72151ba6197b1a5a19497839183b563b263b1635163b372a1729365b26321639582b372813271329271a7216197a2857285a87597839183b2632163b372a17276327532b13281327132a7216197a2857285a875936597839183b26321639582b372a1727632b263753271329271a7216197b3879286a28572859365a194b173b86386539582b372917276327532653271329271b38792867285768375837283b86375638653538286328132 box12112_12_gram144_run0_eq (run_from_eq row12112Orientation.signs 32 31 0x51baa1b7b1a5a194b563b163b3727132a941a72151ba6197b1a5a19497839183b563b263b1635163b372a1729365b26321639582b372813271329271a7216197a2857285a87597839183b2632163b372a17276327532b13281327132a7216197a2857285a875936597839183b26321639582b372a1727632b26375327132 box12112_12_gram144_run32_eq (box12112_12_gram144_run64_eq))

def box12112_12_gram144 : Tree 12 := .close 95 0x51baa1b7b1a5a194b563b163b3727132a941a72151ba6197b1a5a19497839183b563b263b1635163b372a1729365b26321639582b372813271329271a7216197a2857285a87597839183b2632163b372a17276327532b13281327132a7216197a2857285a875936597839183b26321639582b372a1727632b263753271329271a7216197b3879286a28572859365a194b173b86386539582b372917276327532653271329271b38792867285768375837283b86375638653538286328132
private theorem box12112_12_gram144_checked : box12112_12_gram144.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram143_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram144_run (by decide +kernel)

private def box12112_12_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram143_right.bind (run row12112Orientation.signs 10 0xb376763272857532728575329286768350828652))).map Grid.toRows)
private def box12112_12_gram145_run0 : Option (Grid 12) := box12112_12_gram145_run0Rows.map Grid.ofRows
private theorem box12112_12_gram145_run0_eq : (box12112_12_gram143_right.bind (run row12112Orientation.signs 10 0xb376763272857532728575329286768350828652)) = box12112_12_gram145_run0 := by decide +kernel

private theorem box12112_12_gram145_run : box12112_12_gram143_right.bind (run row12112Orientation.signs 10 0xb376763272857532728575329286768350828652) = box12112_12_gram145_run0 :=
  box12112_12_gram145_run0_eq

private def box12112_12_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram145_run0 0 0 2 3 (26991205180002) false).map Grid.toRows)
private def box12112_12_gram145_left : Option (Grid 12) := box12112_12_gram145_leftRows.map Grid.ofRows
private theorem box12112_12_gram145_left_eq : splitChild? row12112Orientation.signs box12112_12_gram145_run0 0 0 2 3 (26991205180002) false = box12112_12_gram145_left := by decide +kernel

private def box12112_12_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram145_run0 0 0 2 3 (26991205180002) true).map Grid.toRows)
private def box12112_12_gram145_right : Option (Grid 12) := box12112_12_gram145_rightRows.map Grid.ofRows
private theorem box12112_12_gram145_right_eq : splitChild? row12112Orientation.signs box12112_12_gram145_run0 0 0 2 3 (26991205180002) true = box12112_12_gram145_right := by decide +kernel

private def box12112_12_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram145_left.bind (run row12112Orientation.signs 32 0x4321429643656453431054bab56343b2b372b432927142514051431054bab563b263b372405154bab563b263b3727285b263b3729172b263b372753271324210928672857283b263516350628652863275326532613251322130))).map Grid.toRows)
private def box12112_12_gram146_run0 : Option (Grid 12) := box12112_12_gram146_run0Rows.map Grid.ofRows
private theorem box12112_12_gram146_run0_eq : (box12112_12_gram145_left.bind (run row12112Orientation.signs 32 0x4321429643656453431054bab56343b2b372b432927142514051431054bab563b263b372405154bab563b263b3727285b263b3729172b263b372753271324210928672857283b263516350628652863275326532613251322130)) = box12112_12_gram146_run0 := by decide +kernel

private def box12112_12_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram146_run0.bind (run row12112Orientation.signs 13 0x4321429643656453431054bab56343b2b372b432927142514051))).map Grid.toRows)
private def box12112_12_gram146_run32 : Option (Grid 12) := box12112_12_gram146_run32Rows.map Grid.ofRows
private theorem box12112_12_gram146_run32_eq : (box12112_12_gram146_run0.bind (run row12112Orientation.signs 13 0x4321429643656453431054bab56343b2b372b432927142514051)) = box12112_12_gram146_run32 := by decide +kernel

private theorem box12112_12_gram146_run : box12112_12_gram145_left.bind (run row12112Orientation.signs 45 0x4321429643656453431054bab56343b2b372b432927142514051431054bab563b263b372405154bab563b263b3727285b263b3729172b263b372753271324210928672857283b263516350628652863275326532613251322130) = box12112_12_gram146_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x4321429643656453431054bab56343b2b372b432927142514051431054bab563b263b372405154bab563b263b3727285b263b3729172b263b372753271324210928672857283b263516350628652863275326532613251322130 box12112_12_gram146_run0_eq (box12112_12_gram146_run32_eq)

def box12112_12_gram146 : Tree 12 := .close 45 0x4321429643656453431054bab56343b2b372b432927142514051431054bab563b263b372405154bab563b263b3727285b263b3729172b263b372753271324210928672857283b263516350628652863275326532613251322130
private theorem box12112_12_gram146_checked : box12112_12_gram146.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram145_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram146_run (by decide +kernel)

private def box12112_12_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram145_right.bind (run row12112Orientation.signs 32 0x6143436264814231432186904398429681969286908642936483936286918491439192719071619781969286906597837683728391839362865281528632653281327132613251327032603292712130))).map Grid.toRows)
private def box12112_12_gram147_run0 : Option (Grid 12) := box12112_12_gram147_run0Rows.map Grid.ofRows
private theorem box12112_12_gram147_run0_eq : (box12112_12_gram145_right.bind (run row12112Orientation.signs 32 0x6143436264814231432186904398429681969286908642936483936286918491439192719071619781969286906597837683728391839362865281528632653281327132613251327032603292712130)) = box12112_12_gram147_run0 := by decide +kernel

private def box12112_12_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram147_run0.bind (run row12112Orientation.signs 8 0x61434362648142314321869043984296))).map Grid.toRows)
private def box12112_12_gram147_run32 : Option (Grid 12) := box12112_12_gram147_run32Rows.map Grid.ofRows
private theorem box12112_12_gram147_run32_eq : (box12112_12_gram147_run0.bind (run row12112Orientation.signs 8 0x61434362648142314321869043984296)) = box12112_12_gram147_run32 := by decide +kernel

private theorem box12112_12_gram147_run : box12112_12_gram145_right.bind (run row12112Orientation.signs 40 0x6143436264814231432186904398429681969286908642936483936286918491439192719071619781969286906597837683728391839362865281528632653281327132613251327032603292712130) = box12112_12_gram147_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x6143436264814231432186904398429681969286908642936483936286918491439192719071619781969286906597837683728391839362865281528632653281327132613251327032603292712130 box12112_12_gram147_run0_eq (box12112_12_gram147_run32_eq)

def box12112_12_gram147 : Tree 12 := .close 40 0x6143436264814231432186904398429681969286908642936483936286918491439192719071619781969286906597837683728391839362865281528632653281327132613251327032603292712130
private theorem box12112_12_gram147_checked : box12112_12_gram147.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram145_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram147_run (by decide +kernel)

def box12112_12_gram145 : Tree 12 := .split 10 0xb376763272857532728575329286768350828652 2 3 (26991205180002) box12112_12_gram146 box12112_12_gram147
private theorem box12112_12_gram145_checked : box12112_12_gram145.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram143_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram145_run box12112_12_gram145_left_eq box12112_12_gram145_right_eq box12112_12_gram146_checked box12112_12_gram147_checked

def box12112_12_gram143 : Tree 12 := .split 2 0x65326132 2 8 (-171290758699652) box12112_12_gram144 box12112_12_gram145
private theorem box12112_12_gram143_checked : box12112_12_gram143.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram135_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram143_run box12112_12_gram143_left_eq box12112_12_gram143_right_eq box12112_12_gram144_checked box12112_12_gram145_checked

def box12112_12_gram135 : Tree 12 := .split 5 0x92719172728386322130 3 6 (-21694348053361) box12112_12_gram136 box12112_12_gram143
private theorem box12112_12_gram135_checked : box12112_12_gram135.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram134_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram135_run box12112_12_gram135_left_eq box12112_12_gram135_right_eq box12112_12_gram136_checked box12112_12_gram143_checked

private def box12112_12_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram134_right.bind (run row12112Orientation.signs 11 0x61988196918393628152863281326132513292712130))).map Grid.toRows)
private def box12112_12_gram148_run0 : Option (Grid 12) := box12112_12_gram148_run0Rows.map Grid.ofRows
private theorem box12112_12_gram148_run0_eq : (box12112_12_gram134_right.bind (run row12112Orientation.signs 11 0x61988196918393628152863281326132513292712130)) = box12112_12_gram148_run0 := by decide +kernel

private theorem box12112_12_gram148_run : box12112_12_gram134_right.bind (run row12112Orientation.signs 11 0x61988196918393628152863281326132513292712130) = box12112_12_gram148_run0 :=
  box12112_12_gram148_run0_eq

def box12112_12_gram148 : Tree 12 := .close 11 0x61988196918393628152863281326132513292712130
private theorem box12112_12_gram148_checked : box12112_12_gram148.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram134_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram148_run (by decide +kernel)

def box12112_12_gram134 : Tree 12 := .split 1 0x7285 2 3 (33918302274027) box12112_12_gram135 box12112_12_gram148
private theorem box12112_12_gram134_checked : box12112_12_gram134.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram132_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram134_run box12112_12_gram134_left_eq box12112_12_gram134_right_eq box12112_12_gram135_checked box12112_12_gram148_checked

def box12112_12_gram132 : Tree 12 := .split 8 0x75637683867351635162863265326132 2 8 (-182923577977627) box12112_12_gram133 box12112_12_gram134
theorem box12112_12_gram132_checked : box12112_12_gram132.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram131_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram132_run box12112_12_gram132_left_eq box12112_12_gram132_right_eq box12112_12_gram133_checked box12112_12_gram134_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
