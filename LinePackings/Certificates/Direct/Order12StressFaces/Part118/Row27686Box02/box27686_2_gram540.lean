module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

/-! # Gram checks for row 27686 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_2_gram540_run : box27686_2_gram506_right.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram506_right :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram506_right

private def box27686_2_gram540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram506_right 0 0 1 7 (-85803722768117) false).map Grid.toRows)
private def box27686_2_gram540_left : Option (Grid 12) := box27686_2_gram540_leftRows.map Grid.ofRows
private theorem box27686_2_gram540_left_eq : splitChild? row27686Orientation.signs box27686_2_gram506_right 0 0 1 7 (-85803722768117) false = box27686_2_gram540_left := by decide +kernel

private def box27686_2_gram540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram506_right 0 0 1 7 (-85803722768117) true).map Grid.toRows)
private def box27686_2_gram540_right : Option (Grid 12) := box27686_2_gram540_rightRows.map Grid.ofRows
private theorem box27686_2_gram540_right_eq : splitChild? row27686Orientation.signs box27686_2_gram506_right 0 0 1 7 (-85803722768117) true = box27686_2_gram540_right := by decide +kernel

private def box27686_2_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram540_left.bind (run row27686Orientation.signs 9 0x403143714351a941507375a1a47154717031))).map Grid.toRows)
private def box27686_2_gram541_run0 : Option (Grid 12) := box27686_2_gram541_run0Rows.map Grid.ofRows
private theorem box27686_2_gram541_run0_eq : (box27686_2_gram540_left.bind (run row27686Orientation.signs 9 0x403143714351a941507375a1a47154717031)) = box27686_2_gram541_run0 := by decide +kernel

private theorem box27686_2_gram541_run : box27686_2_gram540_left.bind (run row27686Orientation.signs 9 0x403143714351a941507375a1a47154717031) = box27686_2_gram541_run0 :=
  box27686_2_gram541_run0_eq

private def box27686_2_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram541_run0 0 0 1 10 (133219048460435) false).map Grid.toRows)
private def box27686_2_gram541_left : Option (Grid 12) := box27686_2_gram541_leftRows.map Grid.ofRows
private theorem box27686_2_gram541_left_eq : splitChild? row27686Orientation.signs box27686_2_gram541_run0 0 0 1 10 (133219048460435) false = box27686_2_gram541_left := by decide +kernel

private def box27686_2_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram541_run0 0 0 1 10 (133219048460435) true).map Grid.toRows)
private def box27686_2_gram541_right : Option (Grid 12) := box27686_2_gram541_rightRows.map Grid.ofRows
private theorem box27686_2_gram541_right_eq : splitChild? row27686Orientation.signs box27686_2_gram541_run0 0 0 1 10 (133219048460435) true = box27686_2_gram541_right := by decide +kernel

private def box27686_2_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram541_left.bind (run row27686Orientation.signs 20 0x91749783917397a187a181909174a983978398a091809830807387a187a3a983a341a940a471a051))).map Grid.toRows)
private def box27686_2_gram542_run0 : Option (Grid 12) := box27686_2_gram542_run0Rows.map Grid.ofRows
private theorem box27686_2_gram542_run0_eq : (box27686_2_gram541_left.bind (run row27686Orientation.signs 20 0x91749783917397a187a181909174a983978398a091809830807387a187a3a983a341a940a471a051)) = box27686_2_gram542_run0 := by decide +kernel

private theorem box27686_2_gram542_run : box27686_2_gram541_left.bind (run row27686Orientation.signs 20 0x91749783917397a187a181909174a983978398a091809830807387a187a3a983a341a940a471a051) = box27686_2_gram542_run0 :=
  box27686_2_gram542_run0_eq

def box27686_2_gram542 : Tree 12 := .close 20 0x91749783917397a187a181909174a983978398a091809830807387a187a3a983a341a940a471a051
private theorem box27686_2_gram542_checked : box27686_2_gram542.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram541_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram542_run (by decide +kernel)

private def box27686_2_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram541_right.bind (run row27686Orientation.signs 5 0x97a3a341a940a471a051))).map Grid.toRows)
private def box27686_2_gram543_run0 : Option (Grid 12) := box27686_2_gram543_run0Rows.map Grid.ofRows
private theorem box27686_2_gram543_run0_eq : (box27686_2_gram541_right.bind (run row27686Orientation.signs 5 0x97a3a341a940a471a051)) = box27686_2_gram543_run0 := by decide +kernel

private theorem box27686_2_gram543_run : box27686_2_gram541_right.bind (run row27686Orientation.signs 5 0x97a3a341a940a471a051) = box27686_2_gram543_run0 :=
  box27686_2_gram543_run0_eq

private def box27686_2_gram543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram543_run0 0 0 3 7 (46648825831258) false).map Grid.toRows)
private def box27686_2_gram543_left : Option (Grid 12) := box27686_2_gram543_leftRows.map Grid.ofRows
private theorem box27686_2_gram543_left_eq : splitChild? row27686Orientation.signs box27686_2_gram543_run0 0 0 3 7 (46648825831258) false = box27686_2_gram543_left := by decide +kernel

private def box27686_2_gram543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram543_run0 0 0 3 7 (46648825831258) true).map Grid.toRows)
private def box27686_2_gram543_right : Option (Grid 12) := box27686_2_gram543_rightRows.map Grid.ofRows
private theorem box27686_2_gram543_right_eq : splitChild? row27686Orientation.signs box27686_2_gram543_run0 0 0 3 7 (46648825831258) true = box27686_2_gram543_right := by decide +kernel

private def box27686_2_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram543_left.bind (run row27686Orientation.signs 13 0x9840849398408493807398714031974084a787a3914343717031))).map Grid.toRows)
private def box27686_2_gram544_run0 : Option (Grid 12) := box27686_2_gram544_run0Rows.map Grid.ofRows
private theorem box27686_2_gram544_run0_eq : (box27686_2_gram543_left.bind (run row27686Orientation.signs 13 0x9840849398408493807398714031974084a787a3914343717031)) = box27686_2_gram544_run0 := by decide +kernel

private theorem box27686_2_gram544_run : box27686_2_gram543_left.bind (run row27686Orientation.signs 13 0x9840849398408493807398714031974084a787a3914343717031) = box27686_2_gram544_run0 :=
  box27686_2_gram544_run0_eq

private def box27686_2_gram544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram544_run0 0 0 1 7 (-97657554191197) false).map Grid.toRows)
private def box27686_2_gram544_left : Option (Grid 12) := box27686_2_gram544_leftRows.map Grid.ofRows
private theorem box27686_2_gram544_left_eq : splitChild? row27686Orientation.signs box27686_2_gram544_run0 0 0 1 7 (-97657554191197) false = box27686_2_gram544_left := by decide +kernel

private def box27686_2_gram544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram544_run0 0 0 1 7 (-97657554191197) true).map Grid.toRows)
private def box27686_2_gram544_right : Option (Grid 12) := box27686_2_gram544_rightRows.map Grid.ofRows
private theorem box27686_2_gram544_right_eq : splitChild? row27686Orientation.signs box27686_2_gram544_run0 0 0 1 7 (-97657554191197) true = box27686_2_gram544_right := by decide +kernel

private def box27686_2_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram544_left.bind (run row27686Orientation.signs 16 0xa09490a3a493a983a341403198a0a490a940a983a0738073a471a37143717031))).map Grid.toRows)
private def box27686_2_gram545_run0 : Option (Grid 12) := box27686_2_gram545_run0Rows.map Grid.ofRows
private theorem box27686_2_gram545_run0_eq : (box27686_2_gram544_left.bind (run row27686Orientation.signs 16 0xa09490a3a493a983a341403198a0a490a940a983a0738073a471a37143717031)) = box27686_2_gram545_run0 := by decide +kernel

private theorem box27686_2_gram545_run : box27686_2_gram544_left.bind (run row27686Orientation.signs 16 0xa09490a3a493a983a341403198a0a490a940a983a0738073a471a37143717031) = box27686_2_gram545_run0 :=
  box27686_2_gram545_run0_eq

def box27686_2_gram545 : Tree 12 := .close 16 0xa09490a3a493a983a341403198a0a490a940a983a0738073a471a37143717031
private theorem box27686_2_gram545_checked : box27686_2_gram545.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram544_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram545_run (by decide +kernel)

private def box27686_2_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram544_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a273b3a9b398b794a9839873b781a341a490a94087a390a38793a9835273a0735371a341403198a03270a9409840974084a7b193a983a0738073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_2_gram546_run0 : Option (Grid 12) := box27686_2_gram546_run0Rows.map Grid.ofRows
private theorem box27686_2_gram546_run0_eq : (box27686_2_gram544_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a273b3a9b398b794a9839873b781a341a490a94087a390a38793a9835273a0735371a341403198a03270a9409840974084a7b193a983a0738073914375a1a471a37143717031)) = box27686_2_gram546_run0 := by decide +kernel

private def box27686_2_gram546_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram546_run0.bind (run row27686Orientation.signs 6 0x52b6b2a3b573a273b3a9b398))).map Grid.toRows)
private def box27686_2_gram546_run32 : Option (Grid 12) := box27686_2_gram546_run32Rows.map Grid.ofRows
private theorem box27686_2_gram546_run32_eq : (box27686_2_gram546_run0.bind (run row27686Orientation.signs 6 0x52b6b2a3b573a273b3a9b398)) = box27686_2_gram546_run32 := by decide +kernel

private theorem box27686_2_gram546_run : box27686_2_gram544_right.bind (run row27686Orientation.signs 38 0x52b6b2a3b573a273b3a9b398b794a9839873b781a341a490a94087a390a38793a9835273a0735371a341403198a03270a9409840974084a7b193a983a0738073914375a1a471a37143717031) = box27686_2_gram546_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x52b6b2a3b573a273b3a9b398b794a9839873b781a341a490a94087a390a38793a9835273a0735371a341403198a03270a9409840974084a7b193a983a0738073914375a1a471a37143717031 box27686_2_gram546_run0_eq (box27686_2_gram546_run32_eq)

def box27686_2_gram546 : Tree 12 := .close 38 0x52b6b2a3b573a273b3a9b398b794a9839873b781a341a490a94087a390a38793a9835273a0735371a341403198a03270a9409840974084a7b193a983a0738073914375a1a471a37143717031
private theorem box27686_2_gram546_checked : box27686_2_gram546.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram544_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram546_run (by decide +kernel)

def box27686_2_gram544 : Tree 12 := .split 13 0x9840849398408493807398714031974084a787a3914343717031 1 7 (-97657554191197) box27686_2_gram545 box27686_2_gram546
private theorem box27686_2_gram544_checked : box27686_2_gram544.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram543_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram544_run box27686_2_gram544_left_eq box27686_2_gram544_right_eq box27686_2_gram545_checked box27686_2_gram546_checked

private def box27686_2_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram543_right.bind (run row27686Orientation.signs 2 0x87a3a983))).map Grid.toRows)
private def box27686_2_gram547_run0 : Option (Grid 12) := box27686_2_gram547_run0Rows.map Grid.ofRows
private theorem box27686_2_gram547_run0_eq : (box27686_2_gram543_right.bind (run row27686Orientation.signs 2 0x87a3a983)) = box27686_2_gram547_run0 := by decide +kernel

private theorem box27686_2_gram547_run : box27686_2_gram543_right.bind (run row27686Orientation.signs 2 0x87a3a983) = box27686_2_gram547_run0 :=
  box27686_2_gram547_run0_eq

private def box27686_2_gram547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram547_run0 0 0 1 7 (-97657554191197) false).map Grid.toRows)
private def box27686_2_gram547_left : Option (Grid 12) := box27686_2_gram547_leftRows.map Grid.ofRows
private theorem box27686_2_gram547_left_eq : splitChild? row27686Orientation.signs box27686_2_gram547_run0 0 0 1 7 (-97657554191197) false = box27686_2_gram547_left := by decide +kernel

private def box27686_2_gram547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram547_run0 0 0 1 7 (-97657554191197) true).map Grid.toRows)
private def box27686_2_gram547_right : Option (Grid 12) := box27686_2_gram547_rightRows.map Grid.ofRows
private theorem box27686_2_gram547_right_eq : splitChild? row27686Orientation.signs box27686_2_gram547_run0 0 0 1 7 (-97657554191197) true = box27686_2_gram547_right := by decide +kernel

private def box27686_2_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram547_left.bind (run row27686Orientation.signs 15 0xa983a34198a0a940984084a7a3758493a073807375a1a471437175317031))).map Grid.toRows)
private def box27686_2_gram548_run0 : Option (Grid 12) := box27686_2_gram548_run0Rows.map Grid.ofRows
private theorem box27686_2_gram548_run0_eq : (box27686_2_gram547_left.bind (run row27686Orientation.signs 15 0xa983a34198a0a940984084a7a3758493a073807375a1a471437175317031)) = box27686_2_gram548_run0 := by decide +kernel

private theorem box27686_2_gram548_run : box27686_2_gram547_left.bind (run row27686Orientation.signs 15 0xa983a34198a0a940984084a7a3758493a073807375a1a471437175317031) = box27686_2_gram548_run0 :=
  box27686_2_gram548_run0_eq

def box27686_2_gram548 : Tree 12 := .close 15 0xa983a34198a0a940984084a7a3758493a073807375a1a471437175317031
private theorem box27686_2_gram548_checked : box27686_2_gram548.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram547_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram548_run (by decide +kernel)

private def box27686_2_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram547_right.bind (run row27686Orientation.signs 17 0x93a8a398a9839873a9409840974084a787a380a3a073a34140318493a47143717031))).map Grid.toRows)
private def box27686_2_gram549_run0 : Option (Grid 12) := box27686_2_gram549_run0Rows.map Grid.ofRows
private theorem box27686_2_gram549_run0_eq : (box27686_2_gram547_right.bind (run row27686Orientation.signs 17 0x93a8a398a9839873a9409840974084a787a380a3a073a34140318493a47143717031)) = box27686_2_gram549_run0 := by decide +kernel

private theorem box27686_2_gram549_run : box27686_2_gram547_right.bind (run row27686Orientation.signs 17 0x93a8a398a9839873a9409840974084a787a380a3a073a34140318493a47143717031) = box27686_2_gram549_run0 :=
  box27686_2_gram549_run0_eq

def box27686_2_gram549 : Tree 12 := .close 17 0x93a8a398a9839873a9409840974084a787a380a3a073a34140318493a47143717031
private theorem box27686_2_gram549_checked : box27686_2_gram549.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram547_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram549_run (by decide +kernel)

def box27686_2_gram547 : Tree 12 := .split 2 0x87a3a983 1 7 (-97657554191197) box27686_2_gram548 box27686_2_gram549
private theorem box27686_2_gram547_checked : box27686_2_gram547.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram543_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram547_run box27686_2_gram547_left_eq box27686_2_gram547_right_eq box27686_2_gram548_checked box27686_2_gram549_checked

def box27686_2_gram543 : Tree 12 := .split 5 0x97a3a341a940a471a051 3 7 (46648825831258) box27686_2_gram544 box27686_2_gram547
private theorem box27686_2_gram543_checked : box27686_2_gram543.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram541_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram543_run box27686_2_gram543_left_eq box27686_2_gram543_right_eq box27686_2_gram544_checked box27686_2_gram547_checked

def box27686_2_gram541 : Tree 12 := .split 9 0x403143714351a941507375a1a47154717031 1 10 (133219048460435) box27686_2_gram542 box27686_2_gram543
private theorem box27686_2_gram541_checked : box27686_2_gram541.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram540_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram541_run box27686_2_gram541_left_eq box27686_2_gram541_right_eq box27686_2_gram542_checked box27686_2_gram543_checked

private def box27686_2_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram540_right.bind (run row27686Orientation.signs 9 0x403192304371a9419541437575a1a4715471))).map Grid.toRows)
private def box27686_2_gram550_run0 : Option (Grid 12) := box27686_2_gram550_run0Rows.map Grid.ofRows
private theorem box27686_2_gram550_run0_eq : (box27686_2_gram540_right.bind (run row27686Orientation.signs 9 0x403192304371a9419541437575a1a4715471)) = box27686_2_gram550_run0 := by decide +kernel

private theorem box27686_2_gram550_run : box27686_2_gram540_right.bind (run row27686Orientation.signs 9 0x403192304371a9419541437575a1a4715471) = box27686_2_gram550_run0 :=
  box27686_2_gram550_run0_eq

private def box27686_2_gram550_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram550_run0 0 0 1 10 (133219048460435) false).map Grid.toRows)
private def box27686_2_gram550_left : Option (Grid 12) := box27686_2_gram550_leftRows.map Grid.ofRows
private theorem box27686_2_gram550_left_eq : splitChild? row27686Orientation.signs box27686_2_gram550_run0 0 0 1 10 (133219048460435) false = box27686_2_gram550_left := by decide +kernel

private def box27686_2_gram550_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram550_run0 0 0 1 10 (133219048460435) true).map Grid.toRows)
private def box27686_2_gram550_right : Option (Grid 12) := box27686_2_gram550_rightRows.map Grid.ofRows
private theorem box27686_2_gram550_right_eq : splitChild? row27686Orientation.signs box27686_2_gram550_run0 0 0 1 10 (133219048460435) true = box27686_2_gram550_right := by decide +kernel

private def box27686_2_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram550_left.bind (run row27686Orientation.signs 5 0xa0515041a34154a1a471))).map Grid.toRows)
private def box27686_2_gram551_run0 : Option (Grid 12) := box27686_2_gram551_run0Rows.map Grid.ofRows
private theorem box27686_2_gram551_run0_eq : (box27686_2_gram550_left.bind (run row27686Orientation.signs 5 0xa0515041a34154a1a471)) = box27686_2_gram551_run0 := by decide +kernel

private theorem box27686_2_gram551_run : box27686_2_gram550_left.bind (run row27686Orientation.signs 5 0xa0515041a34154a1a471) = box27686_2_gram551_run0 :=
  box27686_2_gram551_run0_eq

private def box27686_2_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram551_run0 0 0 3 7 (46648825831258) false).map Grid.toRows)
private def box27686_2_gram551_left : Option (Grid 12) := box27686_2_gram551_leftRows.map Grid.ofRows
private theorem box27686_2_gram551_left_eq : splitChild? row27686Orientation.signs box27686_2_gram551_run0 0 0 3 7 (46648825831258) false = box27686_2_gram551_left := by decide +kernel

private def box27686_2_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram551_run0 0 0 3 7 (46648825831258) true).map Grid.toRows)
private def box27686_2_gram551_right : Option (Grid 12) := box27686_2_gram551_rightRows.map Grid.ofRows
private theorem box27686_2_gram551_right_eq : splitChild? row27686Orientation.signs box27686_2_gram551_run0 0 0 3 7 (46648825831258) true = box27686_2_gram551_right := by decide +kernel

private def box27686_2_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram551_left.bind (run row27686Orientation.signs 23 0x98408471874184a7874184a7874184939840849384a098408473a073807387a1a341403187a38493a37143717031))).map Grid.toRows)
private def box27686_2_gram552_run0 : Option (Grid 12) := box27686_2_gram552_run0Rows.map Grid.ofRows
private theorem box27686_2_gram552_run0_eq : (box27686_2_gram551_left.bind (run row27686Orientation.signs 23 0x98408471874184a7874184a7874184939840849384a098408473a073807387a1a341403187a38493a37143717031)) = box27686_2_gram552_run0 := by decide +kernel

private theorem box27686_2_gram552_run : box27686_2_gram551_left.bind (run row27686Orientation.signs 23 0x98408471874184a7874184a7874184939840849384a098408473a073807387a1a341403187a38493a37143717031) = box27686_2_gram552_run0 :=
  box27686_2_gram552_run0_eq

private def box27686_2_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram552_run0 0 0 1 7 (-73949891345038) false).map Grid.toRows)
private def box27686_2_gram552_left : Option (Grid 12) := box27686_2_gram552_leftRows.map Grid.ofRows
private theorem box27686_2_gram552_left_eq : splitChild? row27686Orientation.signs box27686_2_gram552_run0 0 0 1 7 (-73949891345038) false = box27686_2_gram552_left := by decide +kernel

private def box27686_2_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram552_run0 0 0 1 7 (-73949891345038) true).map Grid.toRows)
private def box27686_2_gram552_right : Option (Grid 12) := box27686_2_gram552_rightRows.map Grid.ofRows
private theorem box27686_2_gram552_right_eq : splitChild? row27686Orientation.signs box27686_2_gram552_run0 0 0 1 7 (-73949891345038) true = box27686_2_gram552_right := by decide +kernel

private def box27686_2_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram552_left.bind (run row27686Orientation.signs 12 0xa094a0848493a983a073807387a1a471a371437187417031))).map Grid.toRows)
private def box27686_2_gram553_run0 : Option (Grid 12) := box27686_2_gram553_run0Rows.map Grid.ofRows
private theorem box27686_2_gram553_run0_eq : (box27686_2_gram552_left.bind (run row27686Orientation.signs 12 0xa094a0848493a983a073807387a1a471a371437187417031)) = box27686_2_gram553_run0 := by decide +kernel

private theorem box27686_2_gram553_run : box27686_2_gram552_left.bind (run row27686Orientation.signs 12 0xa094a0848493a983a073807387a1a471a371437187417031) = box27686_2_gram553_run0 :=
  box27686_2_gram553_run0_eq

def box27686_2_gram553 : Tree 12 := .close 12 0xa094a0848493a983a073807387a1a471a371437187417031
private theorem box27686_2_gram553_checked : box27686_2_gram553.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram552_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram553_run (by decide +kernel)

private def box27686_2_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram552_right.bind (run row27686Orientation.signs 31 0x908180318190981081a791749783807387a187419031914084a7917487a3978381738741a3414031a490a94087a38493a98381738471a371437187417031))).map Grid.toRows)
private def box27686_2_gram554_run0 : Option (Grid 12) := box27686_2_gram554_run0Rows.map Grid.ofRows
private theorem box27686_2_gram554_run0_eq : (box27686_2_gram552_right.bind (run row27686Orientation.signs 31 0x908180318190981081a791749783807387a187419031914084a7917487a3978381738741a3414031a490a94087a38493a98381738471a371437187417031)) = box27686_2_gram554_run0 := by decide +kernel

private theorem box27686_2_gram554_run : box27686_2_gram552_right.bind (run row27686Orientation.signs 31 0x908180318190981081a791749783807387a187419031914084a7917487a3978381738741a3414031a490a94087a38493a98381738471a371437187417031) = box27686_2_gram554_run0 :=
  box27686_2_gram554_run0_eq

def box27686_2_gram554 : Tree 12 := .close 31 0x908180318190981081a791749783807387a187419031914084a7917487a3978381738741a3414031a490a94087a38493a98381738471a371437187417031
private theorem box27686_2_gram554_checked : box27686_2_gram554.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram552_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram554_run (by decide +kernel)

def box27686_2_gram552 : Tree 12 := .split 23 0x98408471874184a7874184a7874184939840849384a098408473a073807387a1a341403187a38493a37143717031 1 7 (-73949891345038) box27686_2_gram553 box27686_2_gram554
private theorem box27686_2_gram552_checked : box27686_2_gram552.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram551_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram552_run box27686_2_gram552_left_eq box27686_2_gram552_right_eq box27686_2_gram553_checked box27686_2_gram554_checked

private def box27686_2_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram551_right.bind (run row27686Orientation.signs 32 0x81a77184817487a184a1874184908193917380919031981091749783807387a180918193984091738471874191748493978398a084a0a9409840807387a14031843087a380a38493a983a073a37143717031))).map Grid.toRows)
private def box27686_2_gram555_run0 : Option (Grid 12) := box27686_2_gram555_run0Rows.map Grid.ofRows
private theorem box27686_2_gram555_run0_eq : (box27686_2_gram551_right.bind (run row27686Orientation.signs 32 0x81a77184817487a184a1874184908193917380919031981091749783807387a180918193984091738471874191748493978398a084a0a9409840807387a14031843087a380a38493a983a073a37143717031)) = box27686_2_gram555_run0 := by decide +kernel

private def box27686_2_gram555_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram555_run0.bind (run row27686Orientation.signs 9 0x81a77184817487a184a18741849081939173))).map Grid.toRows)
private def box27686_2_gram555_run32 : Option (Grid 12) := box27686_2_gram555_run32Rows.map Grid.ofRows
private theorem box27686_2_gram555_run32_eq : (box27686_2_gram555_run0.bind (run row27686Orientation.signs 9 0x81a77184817487a184a18741849081939173)) = box27686_2_gram555_run32 := by decide +kernel

private theorem box27686_2_gram555_run : box27686_2_gram551_right.bind (run row27686Orientation.signs 41 0x81a77184817487a184a1874184908193917380919031981091749783807387a180918193984091738471874191748493978398a084a0a9409840807387a14031843087a380a38493a983a073a37143717031) = box27686_2_gram555_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x81a77184817487a184a1874184908193917380919031981091749783807387a180918193984091738471874191748493978398a084a0a9409840807387a14031843087a380a38493a983a073a37143717031 box27686_2_gram555_run0_eq (box27686_2_gram555_run32_eq)

def box27686_2_gram555 : Tree 12 := .close 41 0x81a77184817487a184a1874184908193917380919031981091749783807387a180918193984091738471874191748493978398a084a0a9409840807387a14031843087a380a38493a983a073a37143717031
private theorem box27686_2_gram555_checked : box27686_2_gram555.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram551_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram555_run (by decide +kernel)

def box27686_2_gram551 : Tree 12 := .split 5 0xa0515041a34154a1a471 3 7 (46648825831258) box27686_2_gram552 box27686_2_gram555
private theorem box27686_2_gram551_checked : box27686_2_gram551.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram550_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram551_run box27686_2_gram551_left_eq box27686_2_gram551_right_eq box27686_2_gram552_checked box27686_2_gram555_checked

private def box27686_2_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram550_right.bind (run row27686Orientation.signs 5 0xa051504161a554a1a471))).map Grid.toRows)
private def box27686_2_gram556_run0 : Option (Grid 12) := box27686_2_gram556_run0Rows.map Grid.ofRows
private theorem box27686_2_gram556_run0_eq : (box27686_2_gram550_right.bind (run row27686Orientation.signs 5 0xa051504161a554a1a471)) = box27686_2_gram556_run0 := by decide +kernel

private theorem box27686_2_gram556_run : box27686_2_gram550_right.bind (run row27686Orientation.signs 5 0xa051504161a554a1a471) = box27686_2_gram556_run0 :=
  box27686_2_gram556_run0_eq

private def box27686_2_gram556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram556_run0 0 0 3 7 (46648825831258) false).map Grid.toRows)
private def box27686_2_gram556_left : Option (Grid 12) := box27686_2_gram556_leftRows.map Grid.ofRows
private theorem box27686_2_gram556_left_eq : splitChild? row27686Orientation.signs box27686_2_gram556_run0 0 0 3 7 (46648825831258) false = box27686_2_gram556_left := by decide +kernel

private def box27686_2_gram556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram556_run0 0 0 3 7 (46648825831258) true).map Grid.toRows)
private def box27686_2_gram556_right : Option (Grid 12) := box27686_2_gram556_rightRows.map Grid.ofRows
private theorem box27686_2_gram556_right_eq : splitChild? row27686Orientation.signs box27686_2_gram556_run0 0 0 3 7 (46648825831258) true = box27686_2_gram556_right := by decide +kernel

private def box27686_2_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram556_left.bind (run row27686Orientation.signs 4 0x857387a3a3414371))).map Grid.toRows)
private def box27686_2_gram557_run0 : Option (Grid 12) := box27686_2_gram557_run0Rows.map Grid.ofRows
private theorem box27686_2_gram557_run0_eq : (box27686_2_gram556_left.bind (run row27686Orientation.signs 4 0x857387a3a3414371)) = box27686_2_gram557_run0 := by decide +kernel

private theorem box27686_2_gram557_run : box27686_2_gram556_left.bind (run row27686Orientation.signs 4 0x857387a3a3414371) = box27686_2_gram557_run0 :=
  box27686_2_gram557_run0_eq

private def box27686_2_gram557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram557_run0 0 0 1 7 (-73949891345038) false).map Grid.toRows)
private def box27686_2_gram557_left : Option (Grid 12) := box27686_2_gram557_leftRows.map Grid.ofRows
private theorem box27686_2_gram557_left_eq : splitChild? row27686Orientation.signs box27686_2_gram557_run0 0 0 1 7 (-73949891345038) false = box27686_2_gram557_left := by decide +kernel

private def box27686_2_gram557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram557_run0 0 0 1 7 (-73949891345038) true).map Grid.toRows)
private def box27686_2_gram557_right : Option (Grid 12) := box27686_2_gram557_rightRows.map Grid.ofRows
private theorem box27686_2_gram557_right_eq : splitChild? row27686Orientation.signs box27686_2_gram557_run0 0 0 1 7 (-73949891345038) true = box27686_2_gram557_right := by decide +kernel

private def box27686_2_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram557_left.bind (run row27686Orientation.signs 32 0x9761762196b898b696a561a596719571a621862161a581939873827376a2a621a9409740914061a597a390a38793a9839873a621a9409840974084a797a387a38493a2732173a07380738091a34140313270a940984084a787a38493807398539543914375a1a471a37143717031))).map Grid.toRows)
private def box27686_2_gram558_run0 : Option (Grid 12) := box27686_2_gram558_run0Rows.map Grid.ofRows
private theorem box27686_2_gram558_run0_eq : (box27686_2_gram557_left.bind (run row27686Orientation.signs 32 0x9761762196b898b696a561a596719571a621862161a581939873827376a2a621a9409740914061a597a390a38793a9839873a621a9409840974084a797a387a38493a2732173a07380738091a34140313270a940984084a787a38493807398539543914375a1a471a37143717031)) = box27686_2_gram558_run0 := by decide +kernel

private def box27686_2_gram558_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram558_run0.bind (run row27686Orientation.signs 23 0x9761762196b898b696a561a596719571a621862161a581939873827376a2a621a9409740914061a597a390a38793))).map Grid.toRows)
private def box27686_2_gram558_run32 : Option (Grid 12) := box27686_2_gram558_run32Rows.map Grid.ofRows
private theorem box27686_2_gram558_run32_eq : (box27686_2_gram558_run0.bind (run row27686Orientation.signs 23 0x9761762196b898b696a561a596719571a621862161a581939873827376a2a621a9409740914061a597a390a38793)) = box27686_2_gram558_run32 := by decide +kernel

private theorem box27686_2_gram558_run : box27686_2_gram557_left.bind (run row27686Orientation.signs 55 0x9761762196b898b696a561a596719571a621862161a581939873827376a2a621a9409740914061a597a390a38793a9839873a621a9409840974084a797a387a38493a2732173a07380738091a34140313270a940984084a787a38493807398539543914375a1a471a37143717031) = box27686_2_gram558_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x9761762196b898b696a561a596719571a621862161a581939873827376a2a621a9409740914061a597a390a38793a9839873a621a9409840974084a797a387a38493a2732173a07380738091a34140313270a940984084a787a38493807398539543914375a1a471a37143717031 box27686_2_gram558_run0_eq (box27686_2_gram558_run32_eq)

def box27686_2_gram558 : Tree 12 := .close 55 0x9761762196b898b696a561a596719571a621862161a581939873827376a2a621a9409740914061a597a390a38793a9839873a621a9409840974084a797a387a38493a2732173a07380738091a34140313270a940984084a787a38493807398539543914375a1a471a37143717031
private theorem box27686_2_gram558_checked : box27686_2_gram558.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram557_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram558_run (by decide +kernel)

private def box27686_2_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram557_right.bind (run row27686Orientation.signs 32 0x869196818621984086b980a996b884a798b661a587a390a380a3a6938493a983a073a3828732967163718261862186b998b661a59671a6218621762161a576a2a621984061a58493827380739731a621a94098409740914084a787a38493a2732173a073807363728091a341973140313270985395439143a072a471a37143717031))).map Grid.toRows)
private def box27686_2_gram559_run0 : Option (Grid 12) := box27686_2_gram559_run0Rows.map Grid.ofRows
private theorem box27686_2_gram559_run0_eq : (box27686_2_gram557_right.bind (run row27686Orientation.signs 32 0x869196818621984086b980a996b884a798b661a587a390a380a3a6938493a983a073a3828732967163718261862186b998b661a59671a6218621762161a576a2a621984061a58493827380739731a621a94098409740914084a787a38493a2732173a073807363728091a341973140313270985395439143a072a471a37143717031)) = box27686_2_gram559_run0 := by decide +kernel

private def box27686_2_gram559_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram559_run0.bind (run row27686Orientation.signs 32 0x869196818621984086b980a996b884a798b661a587a390a380a3a6938493a983a073a3828732967163718261862186b998b661a59671a6218621762161a576a2a621))).map Grid.toRows)
private def box27686_2_gram559_run32 : Option (Grid 12) := box27686_2_gram559_run32Rows.map Grid.ofRows
private theorem box27686_2_gram559_run32_eq : (box27686_2_gram559_run0.bind (run row27686Orientation.signs 32 0x869196818621984086b980a996b884a798b661a587a390a380a3a6938493a983a073a3828732967163718261862186b998b661a59671a6218621762161a576a2a621)) = box27686_2_gram559_run32 := by decide +kernel

private def box27686_2_gram559_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram559_run32.bind (run row27686Orientation.signs 1 0x8691))).map Grid.toRows)
private def box27686_2_gram559_run64 : Option (Grid 12) := box27686_2_gram559_run64Rows.map Grid.ofRows
private theorem box27686_2_gram559_run64_eq : (box27686_2_gram559_run32.bind (run row27686Orientation.signs 1 0x8691)) = box27686_2_gram559_run64 := by decide +kernel

private theorem box27686_2_gram559_run : box27686_2_gram557_right.bind (run row27686Orientation.signs 65 0x869196818621984086b980a996b884a798b661a587a390a380a3a6938493a983a073a3828732967163718261862186b998b661a59671a6218621762161a576a2a621984061a58493827380739731a621a94098409740914084a787a38493a2732173a073807363728091a341973140313270985395439143a072a471a37143717031) = box27686_2_gram559_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x869196818621984086b980a996b884a798b661a587a390a380a3a6938493a983a073a3828732967163718261862186b998b661a59671a6218621762161a576a2a621984061a58493827380739731a621a94098409740914084a787a38493a2732173a073807363728091a341973140313270985395439143a072a471a37143717031 box27686_2_gram559_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x869196818621984086b980a996b884a798b661a587a390a380a3a6938493a983a073a3828732967163718261862186b998b661a59671a6218621762161a576a2a621 box27686_2_gram559_run32_eq (box27686_2_gram559_run64_eq))

def box27686_2_gram559 : Tree 12 := .close 65 0x869196818621984086b980a996b884a798b661a587a390a380a3a6938493a983a073a3828732967163718261862186b998b661a59671a6218621762161a576a2a621984061a58493827380739731a621a94098409740914084a787a38493a2732173a073807363728091a341973140313270985395439143a072a471a37143717031
private theorem box27686_2_gram559_checked : box27686_2_gram559.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram557_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram559_run (by decide +kernel)

def box27686_2_gram557 : Tree 12 := .split 4 0x857387a3a3414371 1 7 (-73949891345038) box27686_2_gram558 box27686_2_gram559
private theorem box27686_2_gram557_checked : box27686_2_gram557.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram556_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram557_run box27686_2_gram557_left_eq box27686_2_gram557_right_eq box27686_2_gram558_checked box27686_2_gram559_checked

private theorem box27686_2_gram560_run : box27686_2_gram556_right.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram556_right :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram556_right

private def box27686_2_gram560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram556_right 0 0 1 7 (-73949891345038) false).map Grid.toRows)
private def box27686_2_gram560_left : Option (Grid 12) := box27686_2_gram560_leftRows.map Grid.ofRows
private theorem box27686_2_gram560_left_eq : splitChild? row27686Orientation.signs box27686_2_gram556_right 0 0 1 7 (-73949891345038) false = box27686_2_gram560_left := by decide +kernel

private def box27686_2_gram560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram556_right 0 0 1 7 (-73949891345038) true).map Grid.toRows)
private def box27686_2_gram560_right : Option (Grid 12) := box27686_2_gram560_rightRows.map Grid.ofRows
private theorem box27686_2_gram560_right_eq : splitChild? row27686Orientation.signs box27686_2_gram556_right 0 0 1 7 (-73949891345038) true = box27686_2_gram560_right := by decide +kernel

private def box27686_2_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram560_left.bind (run row27686Orientation.signs 32 0x84a7807392a0a940874184a797a392a390a3879384938193a983987376a2a94098409740914084a797a387a380a38493a273a073a34140313270a940984084a787a3849380739143a471a37143717031))).map Grid.toRows)
private def box27686_2_gram561_run0 : Option (Grid 12) := box27686_2_gram561_run0Rows.map Grid.ofRows
private theorem box27686_2_gram561_run0_eq : (box27686_2_gram560_left.bind (run row27686Orientation.signs 32 0x84a7807392a0a940874184a797a392a390a3879384938193a983987376a2a94098409740914084a797a387a380a38493a273a073a34140313270a940984084a787a3849380739143a471a37143717031)) = box27686_2_gram561_run0 := by decide +kernel

private def box27686_2_gram561_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram561_run0.bind (run row27686Orientation.signs 8 0x84a7807392a0a940874184a797a392a3))).map Grid.toRows)
private def box27686_2_gram561_run32 : Option (Grid 12) := box27686_2_gram561_run32Rows.map Grid.ofRows
private theorem box27686_2_gram561_run32_eq : (box27686_2_gram561_run0.bind (run row27686Orientation.signs 8 0x84a7807392a0a940874184a797a392a3)) = box27686_2_gram561_run32 := by decide +kernel

private theorem box27686_2_gram561_run : box27686_2_gram560_left.bind (run row27686Orientation.signs 40 0x84a7807392a0a940874184a797a392a390a3879384938193a983987376a2a94098409740914084a797a387a380a38493a273a073a34140313270a940984084a787a3849380739143a471a37143717031) = box27686_2_gram561_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x84a7807392a0a940874184a797a392a390a3879384938193a983987376a2a94098409740914084a797a387a380a38493a273a073a34140313270a940984084a787a3849380739143a471a37143717031 box27686_2_gram561_run0_eq (box27686_2_gram561_run32_eq)

private def box27686_2_gram561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram561_run32 0 0 1 10 (145072879883514) false).map Grid.toRows)
private def box27686_2_gram561_left : Option (Grid 12) := box27686_2_gram561_leftRows.map Grid.ofRows
private theorem box27686_2_gram561_left_eq : splitChild? row27686Orientation.signs box27686_2_gram561_run32 0 0 1 10 (145072879883514) false = box27686_2_gram561_left := by decide +kernel

private def box27686_2_gram561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram561_run32 0 0 1 10 (145072879883514) true).map Grid.toRows)
private def box27686_2_gram561_right : Option (Grid 12) := box27686_2_gram561_rightRows.map Grid.ofRows
private theorem box27686_2_gram561_right_eq : splitChild? row27686Orientation.signs box27686_2_gram561_run32 0 0 1 10 (145072879883514) true = box27686_2_gram561_right := by decide +kernel

private def box27686_2_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram561_left.bind (run row27686Orientation.signs 6 0xa09490a3a983a471a051a341))).map Grid.toRows)
private def box27686_2_gram562_run0 : Option (Grid 12) := box27686_2_gram562_run0Rows.map Grid.ofRows
private theorem box27686_2_gram562_run0_eq : (box27686_2_gram561_left.bind (run row27686Orientation.signs 6 0xa09490a3a983a471a051a341)) = box27686_2_gram562_run0 := by decide +kernel

private theorem box27686_2_gram562_run : box27686_2_gram561_left.bind (run row27686Orientation.signs 6 0xa09490a3a983a471a051a341) = box27686_2_gram562_run0 :=
  box27686_2_gram562_run0_eq

def box27686_2_gram562 : Tree 12 := .close 6 0xa09490a3a983a471a051a341
private theorem box27686_2_gram562_checked : box27686_2_gram562.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram561_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram562_run (by decide +kernel)

private def box27686_2_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram561_right.bind (run row27686Orientation.signs 32 0x218686b582b561a58675b26576b3b7a387a3b2a382a3b79381938673b5738573a273827352732173a653b792769296726352ba32a632857153718741a34192a032a0a490a9409740914063b9b39884a743a7a675b794917498a397a387a390a3a983a2735273a07376929672637275a1a471a051a3419840))).map Grid.toRows)
private def box27686_2_gram563_run0 : Option (Grid 12) := box27686_2_gram563_run0Rows.map Grid.ofRows
private theorem box27686_2_gram563_run0_eq : (box27686_2_gram561_right.bind (run row27686Orientation.signs 32 0x218686b582b561a58675b26576b3b7a387a3b2a382a3b79381938673b5738573a273827352732173a653b792769296726352ba32a632857153718741a34192a032a0a490a9409740914063b9b39884a743a7a675b794917498a397a387a390a3a983a2735273a07376929672637275a1a471a051a3419840)) = box27686_2_gram563_run0 := by decide +kernel

private def box27686_2_gram563_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram563_run0.bind (run row27686Orientation.signs 28 0x218686b582b561a58675b26576b3b7a387a3b2a382a3b79381938673b5738573a273827352732173a653b792769296726352ba32a6328571))).map Grid.toRows)
private def box27686_2_gram563_run32 : Option (Grid 12) := box27686_2_gram563_run32Rows.map Grid.ofRows
private theorem box27686_2_gram563_run32_eq : (box27686_2_gram563_run0.bind (run row27686Orientation.signs 28 0x218686b582b561a58675b26576b3b7a387a3b2a382a3b79381938673b5738573a273827352732173a653b792769296726352ba32a6328571)) = box27686_2_gram563_run32 := by decide +kernel

private theorem box27686_2_gram563_run : box27686_2_gram561_right.bind (run row27686Orientation.signs 60 0x218686b582b561a58675b26576b3b7a387a3b2a382a3b79381938673b5738573a273827352732173a653b792769296726352ba32a632857153718741a34192a032a0a490a9409740914063b9b39884a743a7a675b794917498a397a387a390a3a983a2735273a07376929672637275a1a471a051a3419840) = box27686_2_gram563_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x218686b582b561a58675b26576b3b7a387a3b2a382a3b79381938673b5738573a273827352732173a653b792769296726352ba32a632857153718741a34192a032a0a490a9409740914063b9b39884a743a7a675b794917498a397a387a390a3a983a2735273a07376929672637275a1a471a051a3419840 box27686_2_gram563_run0_eq (box27686_2_gram563_run32_eq)

def box27686_2_gram563 : Tree 12 := .close 60 0x218686b582b561a58675b26576b3b7a387a3b2a382a3b79381938673b5738573a273827352732173a653b792769296726352ba32a632857153718741a34192a032a0a490a9409740914063b9b39884a743a7a675b794917498a397a387a390a3a983a2735273a07376929672637275a1a471a051a3419840
private theorem box27686_2_gram563_checked : box27686_2_gram563.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram561_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram563_run (by decide +kernel)

def box27686_2_gram561 : Tree 12 := .split 40 0x84a7807392a0a940874184a797a392a390a3879384938193a983987376a2a94098409740914084a797a387a380a38493a273a073a34140313270a940984084a787a3849380739143a471a37143717031 1 10 (145072879883514) box27686_2_gram562 box27686_2_gram563
private theorem box27686_2_gram561_checked : box27686_2_gram561.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram560_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram561_run box27686_2_gram561_left_eq box27686_2_gram561_right_eq box27686_2_gram562_checked box27686_2_gram563_checked

private def box27686_2_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram560_right.bind (run row27686Orientation.signs 32 0x918798b6917497a387a3a9838173a3828732967182618621a94086b998b661a596719731a621862176219840974061a5849376a2a621984061a59031a621914061a582738073a62184a787a3a2732173a073a3419731403132709143a471a37143717031))).map Grid.toRows)
private def box27686_2_gram564_run0 : Option (Grid 12) := box27686_2_gram564_run0Rows.map Grid.ofRows
private theorem box27686_2_gram564_run0_eq : (box27686_2_gram560_right.bind (run row27686Orientation.signs 32 0x918798b6917497a387a3a9838173a3828732967182618621a94086b998b661a596719731a621862176219840974061a5849376a2a621984061a59031a621914061a582738073a62184a787a3a2732173a073a3419731403132709143a471a37143717031)) = box27686_2_gram564_run0 := by decide +kernel

private def box27686_2_gram564_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram564_run0.bind (run row27686Orientation.signs 18 0x918798b6917497a387a3a9838173a3828732967182618621a94086b998b661a596719731))).map Grid.toRows)
private def box27686_2_gram564_run32 : Option (Grid 12) := box27686_2_gram564_run32Rows.map Grid.ofRows
private theorem box27686_2_gram564_run32_eq : (box27686_2_gram564_run0.bind (run row27686Orientation.signs 18 0x918798b6917497a387a3a9838173a3828732967182618621a94086b998b661a596719731)) = box27686_2_gram564_run32 := by decide +kernel

private theorem box27686_2_gram564_run : box27686_2_gram560_right.bind (run row27686Orientation.signs 50 0x918798b6917497a387a3a9838173a3828732967182618621a94086b998b661a596719731a621862176219840974061a5849376a2a621984061a59031a621914061a582738073a62184a787a3a2732173a073a3419731403132709143a471a37143717031) = box27686_2_gram564_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x918798b6917497a387a3a9838173a3828732967182618621a94086b998b661a596719731a621862176219840974061a5849376a2a621984061a59031a621914061a582738073a62184a787a3a2732173a073a3419731403132709143a471a37143717031 box27686_2_gram564_run0_eq (box27686_2_gram564_run32_eq)

def box27686_2_gram564 : Tree 12 := .close 50 0x918798b6917497a387a3a9838173a3828732967182618621a94086b998b661a596719731a621862176219840974061a5849376a2a621984061a59031a621914061a582738073a62184a787a3a2732173a073a3419731403132709143a471a37143717031
private theorem box27686_2_gram564_checked : box27686_2_gram564.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram560_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram564_run (by decide +kernel)

def box27686_2_gram560 : Tree 12 := .split 0 0x0 1 7 (-73949891345038) box27686_2_gram561 box27686_2_gram564
private theorem box27686_2_gram560_checked : box27686_2_gram560.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram556_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram560_run box27686_2_gram560_left_eq box27686_2_gram560_right_eq box27686_2_gram561_checked box27686_2_gram564_checked

def box27686_2_gram556 : Tree 12 := .split 5 0xa051504161a554a1a471 3 7 (46648825831258) box27686_2_gram557 box27686_2_gram560
private theorem box27686_2_gram556_checked : box27686_2_gram556.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram550_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram556_run box27686_2_gram556_left_eq box27686_2_gram556_right_eq box27686_2_gram557_checked box27686_2_gram560_checked

def box27686_2_gram550 : Tree 12 := .split 9 0x403192304371a9419541437575a1a4715471 1 10 (133219048460435) box27686_2_gram551 box27686_2_gram556
private theorem box27686_2_gram550_checked : box27686_2_gram550.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram540_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram550_run box27686_2_gram550_left_eq box27686_2_gram550_right_eq box27686_2_gram551_checked box27686_2_gram556_checked

def box27686_2_gram540 : Tree 12 := .split 0 0x0 1 7 (-85803722768117) box27686_2_gram541 box27686_2_gram550
theorem box27686_2_gram540_checked : box27686_2_gram540.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram506_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram540_run box27686_2_gram540_left_eq box27686_2_gram540_right_eq box27686_2_gram541_checked box27686_2_gram550_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
