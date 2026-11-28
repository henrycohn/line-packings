module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

/-! # Gram checks for row 27686 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_0_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram487_left.bind (run row27686Orientation.signs 6 0x9230a9419541a47143717031))).map Grid.toRows)
private def box27686_0_gram488_run0 : Option (Grid 12) := box27686_0_gram488_run0Rows.map Grid.ofRows
private theorem box27686_0_gram488_run0_eq : (box27686_0_gram487_left.bind (run row27686Orientation.signs 6 0x9230a9419541a47143717031)) = box27686_0_gram488_run0 := by decide +kernel

private theorem box27686_0_gram488_run : box27686_0_gram487_left.bind (run row27686Orientation.signs 6 0x9230a9419541a47143717031) = box27686_0_gram488_run0 :=
  box27686_0_gram488_run0_eq

private def box27686_0_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram488_run0 0 0 1 10 (132586579960203) false).map Grid.toRows)
private def box27686_0_gram488_left : Option (Grid 12) := box27686_0_gram488_leftRows.map Grid.ofRows
private theorem box27686_0_gram488_left_eq : splitChild? row27686Orientation.signs box27686_0_gram488_run0 0 0 1 10 (132586579960203) false = box27686_0_gram488_left := by decide +kernel

private def box27686_0_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram488_run0 0 0 1 10 (132586579960203) true).map Grid.toRows)
private def box27686_0_gram488_right : Option (Grid 12) := box27686_0_gram488_rightRows.map Grid.ofRows
private theorem box27686_0_gram488_right_eq : splitChild? row27686Orientation.signs box27686_0_gram488_run0 0 0 1 10 (132586579960203) true = box27686_0_gram488_right := by decide +kernel

private def box27686_0_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram488_left.bind (run row27686Orientation.signs 2 0x75a1a341))).map Grid.toRows)
private def box27686_0_gram489_run0 : Option (Grid 12) := box27686_0_gram489_run0Rows.map Grid.ofRows
private theorem box27686_0_gram489_run0_eq : (box27686_0_gram488_left.bind (run row27686Orientation.signs 2 0x75a1a341)) = box27686_0_gram489_run0 := by decide +kernel

private theorem box27686_0_gram489_run : box27686_0_gram488_left.bind (run row27686Orientation.signs 2 0x75a1a341) = box27686_0_gram489_run0 :=
  box27686_0_gram489_run0_eq

private def box27686_0_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram489_run0 0 0 3 7 (21621661145016) false).map Grid.toRows)
private def box27686_0_gram489_left : Option (Grid 12) := box27686_0_gram489_leftRows.map Grid.ofRows
private theorem box27686_0_gram489_left_eq : splitChild? row27686Orientation.signs box27686_0_gram489_run0 0 0 3 7 (21621661145016) false = box27686_0_gram489_left := by decide +kernel

private def box27686_0_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram489_run0 0 0 3 7 (21621661145016) true).map Grid.toRows)
private def box27686_0_gram489_right : Option (Grid 12) := box27686_0_gram489_rightRows.map Grid.ofRows
private theorem box27686_0_gram489_right_eq : splitChild? row27686Orientation.signs box27686_0_gram489_run0 0 0 3 7 (21621661145016) true = box27686_0_gram489_right := by decide +kernel

private def box27686_0_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram489_left.bind (run row27686Orientation.signs 19 0x71a8879381939873917387a1973181909810917497839810807387a187a39143a37143717031))).map Grid.toRows)
private def box27686_0_gram490_run0 : Option (Grid 12) := box27686_0_gram490_run0Rows.map Grid.ofRows
private theorem box27686_0_gram490_run0_eq : (box27686_0_gram489_left.bind (run row27686Orientation.signs 19 0x71a8879381939873917387a1973181909810917497839810807387a187a39143a37143717031)) = box27686_0_gram490_run0 := by decide +kernel

private theorem box27686_0_gram490_run : box27686_0_gram489_left.bind (run row27686Orientation.signs 19 0x71a8879381939873917387a1973181909810917497839810807387a187a39143a37143717031) = box27686_0_gram490_run0 :=
  box27686_0_gram490_run0_eq

def box27686_0_gram490 : Tree 12 := .close 19 0x71a8879381939873917387a1973181909810917497839810807387a187a39143a37143717031
private theorem box27686_0_gram490_checked : box27686_0_gram490.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram489_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram490_run (by decide +kernel)

private def box27686_0_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram489_right.bind (run row27686Orientation.signs 26 0x87a1874184908190981091749783847198a084a0a9409840a9838473a073807387a1a051a341403187a384935073a37143717031))).map Grid.toRows)
private def box27686_0_gram491_run0 : Option (Grid 12) := box27686_0_gram491_run0Rows.map Grid.ofRows
private theorem box27686_0_gram491_run0_eq : (box27686_0_gram489_right.bind (run row27686Orientation.signs 26 0x87a1874184908190981091749783847198a084a0a9409840a9838473a073807387a1a051a341403187a384935073a37143717031)) = box27686_0_gram491_run0 := by decide +kernel

private theorem box27686_0_gram491_run : box27686_0_gram489_right.bind (run row27686Orientation.signs 26 0x87a1874184908190981091749783847198a084a0a9409840a9838473a073807387a1a051a341403187a384935073a37143717031) = box27686_0_gram491_run0 :=
  box27686_0_gram491_run0_eq

def box27686_0_gram491 : Tree 12 := .close 26 0x87a1874184908190981091749783847198a084a0a9409840a9838473a073807387a1a051a341403187a384935073a37143717031
private theorem box27686_0_gram491_checked : box27686_0_gram491.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram489_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram491_run (by decide +kernel)

def box27686_0_gram489 : Tree 12 := .split 2 0x75a1a341 3 7 (21621661145016) box27686_0_gram490 box27686_0_gram491
private theorem box27686_0_gram489_checked : box27686_0_gram489.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram488_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram489_run box27686_0_gram489_left_eq box27686_0_gram489_right_eq box27686_0_gram490_checked box27686_0_gram491_checked

private def box27686_0_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram488_right.bind (run row27686Orientation.signs 4 0xa051507375a1a471))).map Grid.toRows)
private def box27686_0_gram492_run0 : Option (Grid 12) := box27686_0_gram492_run0Rows.map Grid.ofRows
private theorem box27686_0_gram492_run0_eq : (box27686_0_gram488_right.bind (run row27686Orientation.signs 4 0xa051507375a1a471)) = box27686_0_gram492_run0 := by decide +kernel

private theorem box27686_0_gram492_run : box27686_0_gram488_right.bind (run row27686Orientation.signs 4 0xa051507375a1a471) = box27686_0_gram492_run0 :=
  box27686_0_gram492_run0_eq

private def box27686_0_gram492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram492_run0 0 0 3 7 (21621661145016) false).map Grid.toRows)
private def box27686_0_gram492_left : Option (Grid 12) := box27686_0_gram492_leftRows.map Grid.ofRows
private theorem box27686_0_gram492_left_eq : splitChild? row27686Orientation.signs box27686_0_gram492_run0 0 0 3 7 (21621661145016) false = box27686_0_gram492_left := by decide +kernel

private def box27686_0_gram492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram492_run0 0 0 3 7 (21621661145016) true).map Grid.toRows)
private def box27686_0_gram492_right : Option (Grid 12) := box27686_0_gram492_rightRows.map Grid.ofRows
private theorem box27686_0_gram492_right_eq : splitChild? row27686Orientation.signs box27686_0_gram492_run0 0 0 3 7 (21621661145016) true = box27686_0_gram492_right := by decide +kernel

private def box27686_0_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram492_left.bind (run row27686Orientation.signs 4 0x4031914343717031))).map Grid.toRows)
private def box27686_0_gram493_run0 : Option (Grid 12) := box27686_0_gram493_run0Rows.map Grid.ofRows
private theorem box27686_0_gram493_run0_eq : (box27686_0_gram492_left.bind (run row27686Orientation.signs 4 0x4031914343717031)) = box27686_0_gram493_run0 := by decide +kernel

private theorem box27686_0_gram493_run : box27686_0_gram492_left.bind (run row27686Orientation.signs 4 0x4031914343717031) = box27686_0_gram493_run0 :=
  box27686_0_gram493_run0_eq

private def box27686_0_gram493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram493_run0 0 0 1 10 (144484250148832) false).map Grid.toRows)
private def box27686_0_gram493_left : Option (Grid 12) := box27686_0_gram493_leftRows.map Grid.ofRows
private theorem box27686_0_gram493_left_eq : splitChild? row27686Orientation.signs box27686_0_gram493_run0 0 0 1 10 (144484250148832) false = box27686_0_gram493_left := by decide +kernel

private def box27686_0_gram493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram493_run0 0 0 1 10 (144484250148832) true).map Grid.toRows)
private def box27686_0_gram493_right : Option (Grid 12) := box27686_0_gram493_rightRows.map Grid.ofRows
private theorem box27686_0_gram493_right_eq : splitChild? row27686Orientation.signs box27686_0_gram493_run0 0 0 1 10 (144484250148832) true = box27686_0_gram493_right := by decide +kernel

private def box27686_0_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram493_left.bind (run row27686Orientation.signs 32 0x84a7917487a390a3a98397839173a073a341a49087a390a3a9839783a073a341a49090a3a983a341a490984084a787a38493a98380918741a341a4909840917497a38493a983a940984084a58493857380738571981087a38073a051a34187a3507387a175a154a1a471a371a341))).map Grid.toRows)
private def box27686_0_gram494_run0 : Option (Grid 12) := box27686_0_gram494_run0Rows.map Grid.ofRows
private theorem box27686_0_gram494_run0_eq : (box27686_0_gram493_left.bind (run row27686Orientation.signs 32 0x84a7917487a390a3a98397839173a073a341a49087a390a3a9839783a073a341a49090a3a983a341a490984084a787a38493a98380918741a341a4909840917497a38493a983a940984084a58493857380738571981087a38073a051a34187a3507387a175a154a1a471a371a341)) = box27686_0_gram494_run0 := by decide +kernel

private def box27686_0_gram494_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram494_run0.bind (run row27686Orientation.signs 23 0x84a7917487a390a3a98397839173a073a341a49087a390a3a9839783a073a341a49090a3a983a341a490984084a7))).map Grid.toRows)
private def box27686_0_gram494_run32 : Option (Grid 12) := box27686_0_gram494_run32Rows.map Grid.ofRows
private theorem box27686_0_gram494_run32_eq : (box27686_0_gram494_run0.bind (run row27686Orientation.signs 23 0x84a7917487a390a3a98397839173a073a341a49087a390a3a9839783a073a341a49090a3a983a341a490984084a7)) = box27686_0_gram494_run32 := by decide +kernel

private theorem box27686_0_gram494_run : box27686_0_gram493_left.bind (run row27686Orientation.signs 55 0x84a7917487a390a3a98397839173a073a341a49087a390a3a9839783a073a341a49090a3a983a341a490984084a787a38493a98380918741a341a4909840917497a38493a983a940984084a58493857380738571981087a38073a051a34187a3507387a175a154a1a471a371a341) = box27686_0_gram494_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x84a7917487a390a3a98397839173a073a341a49087a390a3a9839783a073a341a49090a3a983a341a490984084a787a38493a98380918741a341a4909840917497a38493a983a940984084a58493857380738571981087a38073a051a34187a3507387a175a154a1a471a371a341 box27686_0_gram494_run0_eq (box27686_0_gram494_run32_eq)

private def box27686_0_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram494_run32 0 0 1 7 (-96893569394316) false).map Grid.toRows)
private def box27686_0_gram494_left : Option (Grid 12) := box27686_0_gram494_leftRows.map Grid.ofRows
private theorem box27686_0_gram494_left_eq : splitChild? row27686Orientation.signs box27686_0_gram494_run32 0 0 1 7 (-96893569394316) false = box27686_0_gram494_left := by decide +kernel

private def box27686_0_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram494_run32 0 0 1 7 (-96893569394316) true).map Grid.toRows)
private def box27686_0_gram494_right : Option (Grid 12) := box27686_0_gram494_rightRows.map Grid.ofRows
private theorem box27686_0_gram494_right_eq : splitChild? row27686Orientation.signs box27686_0_gram494_run32 0 0 1 7 (-96893569394316) true = box27686_0_gram494_right := by decide +kernel

private def box27686_0_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram494_left.bind (run row27686Orientation.signs 4 0xa094a983a471a371))).map Grid.toRows)
private def box27686_0_gram495_run0 : Option (Grid 12) := box27686_0_gram495_run0Rows.map Grid.ofRows
private theorem box27686_0_gram495_run0_eq : (box27686_0_gram494_left.bind (run row27686Orientation.signs 4 0xa094a983a471a371)) = box27686_0_gram495_run0 := by decide +kernel

private theorem box27686_0_gram495_run : box27686_0_gram494_left.bind (run row27686Orientation.signs 4 0xa094a983a471a371) = box27686_0_gram495_run0 :=
  box27686_0_gram495_run0_eq

def box27686_0_gram495 : Tree 12 := .close 4 0xa094a983a471a371
private theorem box27686_0_gram495_checked : box27686_0_gram495.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram494_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram495_run (by decide +kernel)

private def box27686_0_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram494_right.bind (run row27686Orientation.signs 19 0xa094a08490a380a38493a9839873a0738091a4718471a371437197418741a3417031a490a940))).map Grid.toRows)
private def box27686_0_gram496_run0 : Option (Grid 12) := box27686_0_gram496_run0Rows.map Grid.ofRows
private theorem box27686_0_gram496_run0_eq : (box27686_0_gram494_right.bind (run row27686Orientation.signs 19 0xa094a08490a380a38493a9839873a0738091a4718471a371437197418741a3417031a490a940)) = box27686_0_gram496_run0 := by decide +kernel

private theorem box27686_0_gram496_run : box27686_0_gram494_right.bind (run row27686Orientation.signs 19 0xa094a08490a380a38493a9839873a0738091a4718471a371437197418741a3417031a490a940) = box27686_0_gram496_run0 :=
  box27686_0_gram496_run0_eq

def box27686_0_gram496 : Tree 12 := .close 19 0xa094a08490a380a38493a9839873a0738091a4718471a371437197418741a3417031a490a940
private theorem box27686_0_gram496_checked : box27686_0_gram496.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram494_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram496_run (by decide +kernel)

def box27686_0_gram494 : Tree 12 := .split 55 0x84a7917487a390a3a98397839173a073a341a49087a390a3a9839783a073a341a49090a3a983a341a490984084a787a38493a98380918741a341a4909840917497a38493a983a940984084a58493857380738571981087a38073a051a34187a3507387a175a154a1a471a371a341 1 7 (-96893569394316) box27686_0_gram495 box27686_0_gram496
private theorem box27686_0_gram494_checked : box27686_0_gram494.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram493_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram494_run box27686_0_gram494_left_eq box27686_0_gram494_right_eq box27686_0_gram495_checked box27686_0_gram496_checked

private def box27686_0_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram493_right.bind (run row27686Orientation.signs 15 0x98408493984084938073a94084a798a387a3a341a041a94087a1a471a051))).map Grid.toRows)
private def box27686_0_gram497_run0 : Option (Grid 12) := box27686_0_gram497_run0Rows.map Grid.ofRows
private theorem box27686_0_gram497_run0_eq : (box27686_0_gram493_right.bind (run row27686Orientation.signs 15 0x98408493984084938073a94084a798a387a3a341a041a94087a1a471a051)) = box27686_0_gram497_run0 := by decide +kernel

private theorem box27686_0_gram497_run : box27686_0_gram493_right.bind (run row27686Orientation.signs 15 0x98408493984084938073a94084a798a387a3a341a041a94087a1a471a051) = box27686_0_gram497_run0 :=
  box27686_0_gram497_run0_eq

private def box27686_0_gram497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram497_run0 0 0 1 7 (-96893569394316) false).map Grid.toRows)
private def box27686_0_gram497_left : Option (Grid 12) := box27686_0_gram497_leftRows.map Grid.ofRows
private theorem box27686_0_gram497_left_eq : splitChild? row27686Orientation.signs box27686_0_gram497_run0 0 0 1 7 (-96893569394316) false = box27686_0_gram497_left := by decide +kernel

private def box27686_0_gram497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram497_run0 0 0 1 7 (-96893569394316) true).map Grid.toRows)
private def box27686_0_gram497_right : Option (Grid 12) := box27686_0_gram497_rightRows.map Grid.ofRows
private theorem box27686_0_gram497_right_eq : splitChild? row27686Orientation.signs box27686_0_gram497_run0 0 0 1 7 (-96893569394316) true = box27686_0_gram497_right := by decide +kernel

private def box27686_0_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram497_left.bind (run row27686Orientation.signs 20 0xa094a0848493a98380738471a341403198a084a0a49087a390a380a3a983a073a471a37143717031))).map Grid.toRows)
private def box27686_0_gram498_run0 : Option (Grid 12) := box27686_0_gram498_run0Rows.map Grid.ofRows
private theorem box27686_0_gram498_run0_eq : (box27686_0_gram497_left.bind (run row27686Orientation.signs 20 0xa094a0848493a98380738471a341403198a084a0a49087a390a380a3a983a073a471a37143717031)) = box27686_0_gram498_run0 := by decide +kernel

private theorem box27686_0_gram498_run : box27686_0_gram497_left.bind (run row27686Orientation.signs 20 0xa094a0848493a98380738471a341403198a084a0a49087a390a380a3a983a073a471a37143717031) = box27686_0_gram498_run0 :=
  box27686_0_gram498_run0_eq

def box27686_0_gram498 : Tree 12 := .close 20 0xa094a0848493a98380738471a341403198a084a0a49087a390a380a3a983a073a471a37143717031
private theorem box27686_0_gram498_checked : box27686_0_gram498.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram497_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram498_run (by decide +kernel)

private def box27686_0_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram497_right.bind (run row27686Orientation.signs 32 0xb753b562b732b2a1b781b261ba21b3a9b19852b661a5b265b165b794917497a3b2a3b193a9839873b573a27391738173b7928741a341a62192a0a490a9409740b39884a7917497a387a392a390a387938493a9839873a27352732173a341a041403132709840974084a761a5b79497a387a390a380a3a983a07375a1a471a37143717031))).map Grid.toRows)
private def box27686_0_gram499_run0 : Option (Grid 12) := box27686_0_gram499_run0Rows.map Grid.ofRows
private theorem box27686_0_gram499_run0_eq : (box27686_0_gram497_right.bind (run row27686Orientation.signs 32 0xb753b562b732b2a1b781b261ba21b3a9b19852b661a5b265b165b794917497a3b2a3b193a9839873b573a27391738173b7928741a341a62192a0a490a9409740b39884a7917497a387a392a390a387938493a9839873a27352732173a341a041403132709840974084a761a5b79497a387a390a380a3a983a07375a1a471a37143717031)) = box27686_0_gram499_run0 := by decide +kernel

private def box27686_0_gram499_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram499_run0.bind (run row27686Orientation.signs 32 0xb753b562b732b2a1b781b261ba21b3a9b19852b661a5b265b165b794917497a3b2a3b193a9839873b573a27391738173b7928741a341a62192a0a490a9409740b39884a7))).map Grid.toRows)
private def box27686_0_gram499_run32 : Option (Grid 12) := box27686_0_gram499_run32Rows.map Grid.ofRows
private theorem box27686_0_gram499_run32_eq : (box27686_0_gram499_run0.bind (run row27686Orientation.signs 32 0xb753b562b732b2a1b781b261ba21b3a9b19852b661a5b265b165b794917497a3b2a3b193a9839873b573a27391738173b7928741a341a62192a0a490a9409740b39884a7)) = box27686_0_gram499_run32 := by decide +kernel

private def box27686_0_gram499_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram499_run32.bind (run row27686Orientation.signs 2 0xb753b562))).map Grid.toRows)
private def box27686_0_gram499_run64 : Option (Grid 12) := box27686_0_gram499_run64Rows.map Grid.ofRows
private theorem box27686_0_gram499_run64_eq : (box27686_0_gram499_run32.bind (run row27686Orientation.signs 2 0xb753b562)) = box27686_0_gram499_run64 := by decide +kernel

private theorem box27686_0_gram499_run : box27686_0_gram497_right.bind (run row27686Orientation.signs 66 0xb753b562b732b2a1b781b261ba21b3a9b19852b661a5b265b165b794917497a3b2a3b193a9839873b573a27391738173b7928741a341a62192a0a490a9409740b39884a7917497a387a392a390a387938493a9839873a27352732173a341a041403132709840974084a761a5b79497a387a390a380a3a983a07375a1a471a37143717031) = box27686_0_gram499_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0xb753b562b732b2a1b781b261ba21b3a9b19852b661a5b265b165b794917497a3b2a3b193a9839873b573a27391738173b7928741a341a62192a0a490a9409740b39884a7917497a387a392a390a387938493a9839873a27352732173a341a041403132709840974084a761a5b79497a387a390a380a3a983a07375a1a471a37143717031 box27686_0_gram499_run0_eq (run_from_eq row27686Orientation.signs 32 2 0xb753b562b732b2a1b781b261ba21b3a9b19852b661a5b265b165b794917497a3b2a3b193a9839873b573a27391738173b7928741a341a62192a0a490a9409740b39884a7 box27686_0_gram499_run32_eq (box27686_0_gram499_run64_eq))

def box27686_0_gram499 : Tree 12 := .close 66 0xb753b562b732b2a1b781b261ba21b3a9b19852b661a5b265b165b794917497a3b2a3b193a9839873b573a27391738173b7928741a341a62192a0a490a9409740b39884a7917497a387a392a390a387938493a9839873a27352732173a341a041403132709840974084a761a5b79497a387a390a380a3a983a07375a1a471a37143717031
private theorem box27686_0_gram499_checked : box27686_0_gram499.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram497_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram499_run (by decide +kernel)

def box27686_0_gram497 : Tree 12 := .split 15 0x98408493984084938073a94084a798a387a3a341a041a94087a1a471a051 1 7 (-96893569394316) box27686_0_gram498 box27686_0_gram499
private theorem box27686_0_gram497_checked : box27686_0_gram497.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram493_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram497_run box27686_0_gram497_left_eq box27686_0_gram497_right_eq box27686_0_gram498_checked box27686_0_gram499_checked

def box27686_0_gram493 : Tree 12 := .split 4 0x4031914343717031 1 10 (144484250148832) box27686_0_gram494 box27686_0_gram497
private theorem box27686_0_gram493_checked : box27686_0_gram493.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram492_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram493_run box27686_0_gram493_left_eq box27686_0_gram493_right_eq box27686_0_gram494_checked box27686_0_gram497_checked

private def box27686_0_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram492_right.bind (run row27686Orientation.signs 9 0xa940a073a341403132709143637143717031))).map Grid.toRows)
private def box27686_0_gram500_run0 : Option (Grid 12) := box27686_0_gram500_run0Rows.map Grid.ofRows
private theorem box27686_0_gram500_run0_eq : (box27686_0_gram492_right.bind (run row27686Orientation.signs 9 0xa940a073a341403132709143637143717031)) = box27686_0_gram500_run0 := by decide +kernel

private theorem box27686_0_gram500_run : box27686_0_gram492_right.bind (run row27686Orientation.signs 9 0xa940a073a341403132709143637143717031) = box27686_0_gram500_run0 :=
  box27686_0_gram500_run0_eq

private def box27686_0_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram500_run0 0 0 1 10 (144484250148832) false).map Grid.toRows)
private def box27686_0_gram500_left : Option (Grid 12) := box27686_0_gram500_leftRows.map Grid.ofRows
private theorem box27686_0_gram500_left_eq : splitChild? row27686Orientation.signs box27686_0_gram500_run0 0 0 1 10 (144484250148832) false = box27686_0_gram500_left := by decide +kernel

private def box27686_0_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram500_run0 0 0 1 10 (144484250148832) true).map Grid.toRows)
private def box27686_0_gram500_right : Option (Grid 12) := box27686_0_gram500_rightRows.map Grid.ofRows
private theorem box27686_0_gram500_right_eq : splitChild? row27686Orientation.signs box27686_0_gram500_run0 0 0 1 10 (144484250148832) true = box27686_0_gram500_right := by decide +kernel

private def box27686_0_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram500_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273b79297a1974192a032a090a3a983a2739173a073a091a34132a0a490b3a9b398b7949174a98397839873a27398a0a9409840974097a387a38493a983a0738073a341a94084a787a3a471a371a051a341))).map Grid.toRows)
private def box27686_0_gram501_run0 : Option (Grid 12) := box27686_0_gram501_run0Rows.map Grid.ofRows
private theorem box27686_0_gram501_run0_eq : (box27686_0_gram500_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273b79297a1974192a032a090a3a983a2739173a073a091a34132a0a490b3a9b398b7949174a98397839873a27398a0a9409840974097a387a38493a983a0738073a341a94084a787a3a471a371a051a341)) = box27686_0_gram501_run0 := by decide +kernel

private def box27686_0_gram501_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram501_run0.bind (run row27686Orientation.signs 13 0x52b6b2a3b573a2735273b79297a1974192a032a090a3a983a273))).map Grid.toRows)
private def box27686_0_gram501_run32 : Option (Grid 12) := box27686_0_gram501_run32Rows.map Grid.ofRows
private theorem box27686_0_gram501_run32_eq : (box27686_0_gram501_run0.bind (run row27686Orientation.signs 13 0x52b6b2a3b573a2735273b79297a1974192a032a090a3a983a273)) = box27686_0_gram501_run32 := by decide +kernel

private theorem box27686_0_gram501_run : box27686_0_gram500_left.bind (run row27686Orientation.signs 45 0x52b6b2a3b573a2735273b79297a1974192a032a090a3a983a2739173a073a091a34132a0a490b3a9b398b7949174a98397839873a27398a0a9409840974097a387a38493a983a0738073a341a94084a787a3a471a371a051a341) = box27686_0_gram501_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x52b6b2a3b573a2735273b79297a1974192a032a090a3a983a2739173a073a091a34132a0a490b3a9b398b7949174a98397839873a27398a0a9409840974097a387a38493a983a0738073a341a94084a787a3a471a371a051a341 box27686_0_gram501_run0_eq (box27686_0_gram501_run32_eq)

def box27686_0_gram501 : Tree 12 := .close 45 0x52b6b2a3b573a2735273b79297a1974192a032a090a3a983a2739173a073a091a34132a0a490b3a9b398b7949174a98397839873a27398a0a9409840974097a387a38493a983a0738073a341a94084a787a3a471a371a051a341
private theorem box27686_0_gram501_checked : box27686_0_gram501.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram500_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram501_run (by decide +kernel)

private def box27686_0_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram500_right.bind (run row27686Orientation.signs 32 0xa96595a3a693a983a38295629681826186b996b861a592a39671a6218621632132a086b996b861a5a27376a296718261a651a621862161a5987382735273217376a2a6516351a62132a0984084a761a597a387938493a9839573a2732173a62192a032a0984084a761a587938493a983a2732173a62132a0a940984084a78493a27321738073a051503132a0984087a38493a273a07380735371a34132a0974084a761a598a397a387a3a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_0_gram502_run0 : Option (Grid 12) := box27686_0_gram502_run0Rows.map Grid.ofRows
private theorem box27686_0_gram502_run0_eq : (box27686_0_gram500_right.bind (run row27686Orientation.signs 32 0xa96595a3a693a983a38295629681826186b996b861a592a39671a6218621632132a086b996b861a5a27376a296718261a651a621862161a5987382735273217376a2a6516351a62132a0984084a761a597a387938493a9839573a2732173a62192a032a0984084a761a587938493a983a2732173a62132a0a940984084a78493a27321738073a051503132a0984087a38493a273a07380735371a34132a0974084a761a598a397a387a3a273a07375a1a471a051a341)) = box27686_0_gram502_run0 := by decide +kernel

private def box27686_0_gram502_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram502_run0.bind (run row27686Orientation.signs 32 0xa96595a3a693a983a38295629681826186b996b861a592a39671a6218621632132a086b996b861a5a27376a296718261a651a621862161a5987382735273217376a2a6516351a62132a0984084a761a597a387938493a9839573a2732173a62192a032a0984084a761a587938493a983a2732173a621))).map Grid.toRows)
private def box27686_0_gram502_run32 : Option (Grid 12) := box27686_0_gram502_run32Rows.map Grid.ofRows
private theorem box27686_0_gram502_run32_eq : (box27686_0_gram502_run0.bind (run row27686Orientation.signs 32 0xa96595a3a693a983a38295629681826186b996b861a592a39671a6218621632132a086b996b861a5a27376a296718261a651a621862161a5987382735273217376a2a6516351a62132a0984084a761a597a387938493a9839573a2732173a62192a032a0984084a761a587938493a983a2732173a621)) = box27686_0_gram502_run32 := by decide +kernel

private def box27686_0_gram502_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram502_run32.bind (run row27686Orientation.signs 27 0xa96595a3a693a983a38295629681826186b996b861a592a39671a6218621632132a086b996b861a5a27376a296718261a651a6218621))).map Grid.toRows)
private def box27686_0_gram502_run64 : Option (Grid 12) := box27686_0_gram502_run64Rows.map Grid.ofRows
private theorem box27686_0_gram502_run64_eq : (box27686_0_gram502_run32.bind (run row27686Orientation.signs 27 0xa96595a3a693a983a38295629681826186b996b861a592a39671a6218621632132a086b996b861a5a27376a296718261a651a6218621)) = box27686_0_gram502_run64 := by decide +kernel

private theorem box27686_0_gram502_run : box27686_0_gram500_right.bind (run row27686Orientation.signs 91 0xa96595a3a693a983a38295629681826186b996b861a592a39671a6218621632132a086b996b861a5a27376a296718261a651a621862161a5987382735273217376a2a6516351a62132a0984084a761a597a387938493a9839573a2732173a62192a032a0984084a761a587938493a983a2732173a62132a0a940984084a78493a27321738073a051503132a0984087a38493a273a07380735371a34132a0974084a761a598a397a387a3a273a07375a1a471a051a341) = box27686_0_gram502_run64 :=
  run_from_eq row27686Orientation.signs 32 59 0xa96595a3a693a983a38295629681826186b996b861a592a39671a6218621632132a086b996b861a5a27376a296718261a651a621862161a5987382735273217376a2a6516351a62132a0984084a761a597a387938493a9839573a2732173a62192a032a0984084a761a587938493a983a2732173a62132a0a940984084a78493a27321738073a051503132a0984087a38493a273a07380735371a34132a0974084a761a598a397a387a3a273a07375a1a471a051a341 box27686_0_gram502_run0_eq (run_from_eq row27686Orientation.signs 32 27 0xa96595a3a693a983a38295629681826186b996b861a592a39671a6218621632132a086b996b861a5a27376a296718261a651a621862161a5987382735273217376a2a6516351a62132a0984084a761a597a387938493a9839573a2732173a62192a032a0984084a761a587938493a983a2732173a621 box27686_0_gram502_run32_eq (box27686_0_gram502_run64_eq))

def box27686_0_gram502 : Tree 12 := .close 91 0xa96595a3a693a983a38295629681826186b996b861a592a39671a6218621632132a086b996b861a5a27376a296718261a651a621862161a5987382735273217376a2a6516351a62132a0984084a761a597a387938493a9839573a2732173a62192a032a0984084a761a587938493a983a2732173a62132a0a940984084a78493a27321738073a051503132a0984087a38493a273a07380735371a34132a0974084a761a598a397a387a3a273a07375a1a471a051a341
private theorem box27686_0_gram502_checked : box27686_0_gram502.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram500_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram502_run (by decide +kernel)

def box27686_0_gram500 : Tree 12 := .split 9 0xa940a073a341403132709143637143717031 1 10 (144484250148832) box27686_0_gram501 box27686_0_gram502
private theorem box27686_0_gram500_checked : box27686_0_gram500.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram492_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram500_run box27686_0_gram500_left_eq box27686_0_gram500_right_eq box27686_0_gram501_checked box27686_0_gram502_checked

def box27686_0_gram492 : Tree 12 := .split 4 0xa051507375a1a471 3 7 (21621661145016) box27686_0_gram493 box27686_0_gram500
private theorem box27686_0_gram492_checked : box27686_0_gram492.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram488_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram492_run box27686_0_gram492_left_eq box27686_0_gram492_right_eq box27686_0_gram493_checked box27686_0_gram500_checked

def box27686_0_gram488 : Tree 12 := .split 6 0x9230a9419541a47143717031 1 10 (132586579960203) box27686_0_gram489 box27686_0_gram492
theorem box27686_0_gram488_checked : box27686_0_gram488.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram487_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram488_run box27686_0_gram488_left_eq box27686_0_gram488_right_eq box27686_0_gram489_checked box27686_0_gram492_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
