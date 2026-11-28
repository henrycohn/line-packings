module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

/-! # Gram checks for row 27686 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_5_gram760_run : box27686_5_gram759_left.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram759_left :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram759_left

private def box27686_5_gram760_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram759_left 0 0 1 7 (-87017731008460) false).map Grid.toRows)
private def box27686_5_gram760_left : Option (Grid 12) := box27686_5_gram760_leftRows.map Grid.ofRows
private theorem box27686_5_gram760_left_eq : splitChild? row27686Orientation.signs box27686_5_gram759_left 0 0 1 7 (-87017731008460) false = box27686_5_gram760_left := by decide +kernel

private def box27686_5_gram760_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram759_left 0 0 1 7 (-87017731008460) true).map Grid.toRows)
private def box27686_5_gram760_right : Option (Grid 12) := box27686_5_gram760_rightRows.map Grid.ofRows
private theorem box27686_5_gram760_right_eq : splitChild? row27686Orientation.signs box27686_5_gram759_left 0 0 1 7 (-87017731008460) true = box27686_5_gram760_right := by decide +kernel

private def box27686_5_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram760_left.bind (run row27686Orientation.signs 5 0xa9745073973175317031))).map Grid.toRows)
private def box27686_5_gram761_run0 : Option (Grid 12) := box27686_5_gram761_run0Rows.map Grid.ofRows
private theorem box27686_5_gram761_run0_eq : (box27686_5_gram760_left.bind (run row27686Orientation.signs 5 0xa9745073973175317031)) = box27686_5_gram761_run0 := by decide +kernel

private theorem box27686_5_gram761_run : box27686_5_gram760_left.bind (run row27686Orientation.signs 5 0xa9745073973175317031) = box27686_5_gram761_run0 :=
  box27686_5_gram761_run0_eq

private def box27686_5_gram761_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram761_run0 0 0 1 10 (134169114948800) false).map Grid.toRows)
private def box27686_5_gram761_left : Option (Grid 12) := box27686_5_gram761_leftRows.map Grid.ofRows
private theorem box27686_5_gram761_left_eq : splitChild? row27686Orientation.signs box27686_5_gram761_run0 0 0 1 10 (134169114948800) false = box27686_5_gram761_left := by decide +kernel

private def box27686_5_gram761_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram761_run0 0 0 1 10 (134169114948800) true).map Grid.toRows)
private def box27686_5_gram761_right : Option (Grid 12) := box27686_5_gram761_rightRows.map Grid.ofRows
private theorem box27686_5_gram761_right_eq : splitChild? row27686Orientation.signs box27686_5_gram761_run0 0 0 1 10 (134169114948800) true = box27686_5_gram761_right := by decide +kernel

private def box27686_5_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram761_left.bind (run row27686Orientation.signs 9 0xa983a341435154717051507375a1a471a051))).map Grid.toRows)
private def box27686_5_gram762_run0 : Option (Grid 12) := box27686_5_gram762_run0Rows.map Grid.ofRows
private theorem box27686_5_gram762_run0_eq : (box27686_5_gram761_left.bind (run row27686Orientation.signs 9 0xa983a341435154717051507375a1a471a051)) = box27686_5_gram762_run0 := by decide +kernel

private theorem box27686_5_gram762_run : box27686_5_gram761_left.bind (run row27686Orientation.signs 9 0xa983a341435154717051507375a1a471a051) = box27686_5_gram762_run0 :=
  box27686_5_gram762_run0_eq

private def box27686_5_gram762_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram762_run0 0 0 3 7 (71905870424373) false).map Grid.toRows)
private def box27686_5_gram762_left : Option (Grid 12) := box27686_5_gram762_leftRows.map Grid.ofRows
private theorem box27686_5_gram762_left_eq : splitChild? row27686Orientation.signs box27686_5_gram762_run0 0 0 3 7 (71905870424373) false = box27686_5_gram762_left := by decide +kernel

private def box27686_5_gram762_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram762_run0 0 0 3 7 (71905870424373) true).map Grid.toRows)
private def box27686_5_gram762_right : Option (Grid 12) := box27686_5_gram762_rightRows.map Grid.ofRows
private theorem box27686_5_gram762_right_eq : splitChild? row27686Orientation.signs box27686_5_gram762_run0 0 0 3 7 (71905870424373) true = box27686_5_gram762_right := by decide +kernel

private def box27686_5_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram762_left.bind (run row27686Orientation.signs 32 0x87a18730813080a990a898a3a9838073a34198a087a0a490a940a0848493a983807398a087a084a0984084a58493a9838573807387a0a0738073a3415431403187a0a9409830a073807343717031))).map Grid.toRows)
private def box27686_5_gram763_run0 : Option (Grid 12) := box27686_5_gram763_run0Rows.map Grid.ofRows
private theorem box27686_5_gram763_run0_eq : (box27686_5_gram762_left.bind (run row27686Orientation.signs 32 0x87a18730813080a990a898a3a9838073a34198a087a0a490a940a0848493a983807398a087a084a0984084a58493a9838573807387a0a0738073a3415431403187a0a9409830a073807343717031)) = box27686_5_gram763_run0 := by decide +kernel

private def box27686_5_gram763_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram763_run0.bind (run row27686Orientation.signs 7 0x87a18730813080a990a898a3a983))).map Grid.toRows)
private def box27686_5_gram763_run32 : Option (Grid 12) := box27686_5_gram763_run32Rows.map Grid.ofRows
private theorem box27686_5_gram763_run32_eq : (box27686_5_gram763_run0.bind (run row27686Orientation.signs 7 0x87a18730813080a990a898a3a983)) = box27686_5_gram763_run32 := by decide +kernel

private theorem box27686_5_gram763_run : box27686_5_gram762_left.bind (run row27686Orientation.signs 39 0x87a18730813080a990a898a3a9838073a34198a087a0a490a940a0848493a983807398a087a084a0984084a58493a9838573807387a0a0738073a3415431403187a0a9409830a073807343717031) = box27686_5_gram763_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x87a18730813080a990a898a3a9838073a34198a087a0a490a940a0848493a983807398a087a084a0984084a58493a9838573807387a0a0738073a3415431403187a0a9409830a073807343717031 box27686_5_gram763_run0_eq (box27686_5_gram763_run32_eq)

def box27686_5_gram763 : Tree 12 := .close 39 0x87a18730813080a990a898a3a9838073a34198a087a0a490a940a0848493a983807398a087a084a0984084a58493a9838573807387a0a0738073a3415431403187a0a9409830a073807343717031
private theorem box27686_5_gram763_checked : box27686_5_gram763.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram762_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram763_run (by decide +kernel)

private def box27686_5_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram762_right.bind (run row27686Orientation.signs 14 0xa094a98398a0a940984084a7a3758493a07380734371873175317031))).map Grid.toRows)
private def box27686_5_gram764_run0 : Option (Grid 12) := box27686_5_gram764_run0Rows.map Grid.ofRows
private theorem box27686_5_gram764_run0_eq : (box27686_5_gram762_right.bind (run row27686Orientation.signs 14 0xa094a98398a0a940984084a7a3758493a07380734371873175317031)) = box27686_5_gram764_run0 := by decide +kernel

private theorem box27686_5_gram764_run : box27686_5_gram762_right.bind (run row27686Orientation.signs 14 0xa094a98398a0a940984084a7a3758493a07380734371873175317031) = box27686_5_gram764_run0 :=
  box27686_5_gram764_run0_eq

def box27686_5_gram764 : Tree 12 := .close 14 0xa094a98398a0a940984084a7a3758493a07380734371873175317031
private theorem box27686_5_gram764_checked : box27686_5_gram764.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram762_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram764_run (by decide +kernel)

def box27686_5_gram762 : Tree 12 := .split 9 0xa983a341435154717051507375a1a471a051 3 7 (71905870424373) box27686_5_gram763 box27686_5_gram764
private theorem box27686_5_gram762_checked : box27686_5_gram762.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram761_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram762_run box27686_5_gram762_left_eq box27686_5_gram762_right_eq box27686_5_gram763_checked box27686_5_gram764_checked

private def box27686_5_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram761_right.bind (run row27686Orientation.signs 32 0x403143a7a490403143a7a983a073a34198a0a490a98343517051a341a9409840983084a7a37587a380a38493a0735073547153714351a341a375437575a154a1a471a051))).map Grid.toRows)
private def box27686_5_gram765_run0 : Option (Grid 12) := box27686_5_gram765_run0Rows.map Grid.ofRows
private theorem box27686_5_gram765_run0_eq : (box27686_5_gram761_right.bind (run row27686Orientation.signs 32 0x403143a7a490403143a7a983a073a34198a0a490a98343517051a341a9409840983084a7a37587a380a38493a0735073547153714351a341a375437575a154a1a471a051)) = box27686_5_gram765_run0 := by decide +kernel

private def box27686_5_gram765_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram765_run0.bind (run row27686Orientation.signs 2 0x403143a7))).map Grid.toRows)
private def box27686_5_gram765_run32 : Option (Grid 12) := box27686_5_gram765_run32Rows.map Grid.ofRows
private theorem box27686_5_gram765_run32_eq : (box27686_5_gram765_run0.bind (run row27686Orientation.signs 2 0x403143a7)) = box27686_5_gram765_run32 := by decide +kernel

private theorem box27686_5_gram765_run : box27686_5_gram761_right.bind (run row27686Orientation.signs 34 0x403143a7a490403143a7a983a073a34198a0a490a98343517051a341a9409840983084a7a37587a380a38493a0735073547153714351a341a375437575a154a1a471a051) = box27686_5_gram765_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x403143a7a490403143a7a983a073a34198a0a490a98343517051a341a9409840983084a7a37587a380a38493a0735073547153714351a341a375437575a154a1a471a051 box27686_5_gram765_run0_eq (box27686_5_gram765_run32_eq)

private def box27686_5_gram765_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram765_run32 0 0 3 7 (71905870424373) false).map Grid.toRows)
private def box27686_5_gram765_left : Option (Grid 12) := box27686_5_gram765_leftRows.map Grid.ofRows
private theorem box27686_5_gram765_left_eq : splitChild? row27686Orientation.signs box27686_5_gram765_run32 0 0 3 7 (71905870424373) false = box27686_5_gram765_left := by decide +kernel

private def box27686_5_gram765_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram765_run32 0 0 3 7 (71905870424373) true).map Grid.toRows)
private def box27686_5_gram765_right : Option (Grid 12) := box27686_5_gram765_rightRows.map Grid.ofRows
private theorem box27686_5_gram765_right_eq : splitChild? row27686Orientation.signs box27686_5_gram765_run32 0 0 3 7 (71905870424373) true = box27686_5_gram765_right := by decide +kernel

private def box27686_5_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram765_left.bind (run row27686Orientation.signs 32 0x9174915497a35493a9839853957154715371a341a49085a995b8b59895a785a743a7a375a174917498a397a387a375a390a3a983b5738573a073b781957153718741a341403184a0a4908490a940974080a995b8b39885a743a7a375917498a387a375a390a38793b1938193a9839783987385739173a07380738741a3414031a4908490a940974084a743a7a375917497a387a3a073807353717031a490))).map Grid.toRows)
private def box27686_5_gram766_run0 : Option (Grid 12) := box27686_5_gram766_run0Rows.map Grid.ofRows
private theorem box27686_5_gram766_run0_eq : (box27686_5_gram765_left.bind (run row27686Orientation.signs 32 0x9174915497a35493a9839853957154715371a341a49085a995b8b59895a785a743a7a375a174917498a397a387a375a390a3a983b5738573a073b781957153718741a341403184a0a4908490a940974080a995b8b39885a743a7a375917498a387a375a390a38793b1938193a9839783987385739173a07380738741a3414031a4908490a940974084a743a7a375917497a387a3a073807353717031a490)) = box27686_5_gram766_run0 := by decide +kernel

private def box27686_5_gram766_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram766_run0.bind (run row27686Orientation.signs 32 0x9174915497a35493a9839853957154715371a341a49085a995b8b59895a785a743a7a375a174917498a397a387a375a390a3a983b5738573a073b781957153718741a341403184a0a4908490a940974080a995b8b39885a743a7a3759174))).map Grid.toRows)
private def box27686_5_gram766_run32 : Option (Grid 12) := box27686_5_gram766_run32Rows.map Grid.ofRows
private theorem box27686_5_gram766_run32_eq : (box27686_5_gram766_run0.bind (run row27686Orientation.signs 32 0x9174915497a35493a9839853957154715371a341a49085a995b8b59895a785a743a7a375a174917498a397a387a375a390a3a983b5738573a073b781957153718741a341403184a0a4908490a940974080a995b8b39885a743a7a3759174)) = box27686_5_gram766_run32 := by decide +kernel

private def box27686_5_gram766_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram766_run32.bind (run row27686Orientation.signs 15 0x9174915497a35493a9839853957154715371a341a49085a995b8b59895a7))).map Grid.toRows)
private def box27686_5_gram766_run64 : Option (Grid 12) := box27686_5_gram766_run64Rows.map Grid.ofRows
private theorem box27686_5_gram766_run64_eq : (box27686_5_gram766_run32.bind (run row27686Orientation.signs 15 0x9174915497a35493a9839853957154715371a341a49085a995b8b59895a7)) = box27686_5_gram766_run64 := by decide +kernel

private theorem box27686_5_gram766_run : box27686_5_gram765_left.bind (run row27686Orientation.signs 79 0x9174915497a35493a9839853957154715371a341a49085a995b8b59895a785a743a7a375a174917498a397a387a375a390a3a983b5738573a073b781957153718741a341403184a0a4908490a940974080a995b8b39885a743a7a375917498a387a375a390a38793b1938193a9839783987385739173a07380738741a3414031a4908490a940974084a743a7a375917497a387a3a073807353717031a490) = box27686_5_gram766_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0x9174915497a35493a9839853957154715371a341a49085a995b8b59895a785a743a7a375a174917498a397a387a375a390a3a983b5738573a073b781957153718741a341403184a0a4908490a940974080a995b8b39885a743a7a375917498a387a375a390a38793b1938193a9839783987385739173a07380738741a3414031a4908490a940974084a743a7a375917497a387a3a073807353717031a490 box27686_5_gram766_run0_eq (run_from_eq row27686Orientation.signs 32 15 0x9174915497a35493a9839853957154715371a341a49085a995b8b59895a785a743a7a375a174917498a397a387a375a390a3a983b5738573a073b781957153718741a341403184a0a4908490a940974080a995b8b39885a743a7a3759174 box27686_5_gram766_run32_eq (box27686_5_gram766_run64_eq))

def box27686_5_gram766 : Tree 12 := .close 79 0x9174915497a35493a9839853957154715371a341a49085a995b8b59895a785a743a7a375a174917498a397a387a375a390a3a983b5738573a073b781957153718741a341403184a0a4908490a940974080a995b8b39885a743a7a375917498a387a375a390a38793b1938193a9839783987385739173a07380738741a3414031a4908490a940974084a743a7a375917497a387a3a073807353717031a490
private theorem box27686_5_gram766_checked : box27686_5_gram766.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram765_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram766_run (by decide +kernel)

private def box27686_5_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram765_right.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_5_gram767_run0 : Option (Grid 12) := box27686_5_gram767_run0Rows.map Grid.ofRows
private theorem box27686_5_gram767_run0_eq : (box27686_5_gram765_right.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_5_gram767_run0 := by decide +kernel

private theorem box27686_5_gram767_run : box27686_5_gram765_right.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_5_gram767_run0 :=
  box27686_5_gram767_run0_eq

def box27686_5_gram767 : Tree 12 := .close 2 0x71a57531
private theorem box27686_5_gram767_checked : box27686_5_gram767.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram765_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram767_run (by decide +kernel)

def box27686_5_gram765 : Tree 12 := .split 34 0x403143a7a490403143a7a983a073a34198a0a490a98343517051a341a9409840983084a7a37587a380a38493a0735073547153714351a341a375437575a154a1a471a051 3 7 (71905870424373) box27686_5_gram766 box27686_5_gram767
private theorem box27686_5_gram765_checked : box27686_5_gram765.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram761_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram765_run box27686_5_gram765_left_eq box27686_5_gram765_right_eq box27686_5_gram766_checked box27686_5_gram767_checked

def box27686_5_gram761 : Tree 12 := .split 5 0xa9745073973175317031 1 10 (134169114948800) box27686_5_gram762 box27686_5_gram765
private theorem box27686_5_gram761_checked : box27686_5_gram761.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram760_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram761_run box27686_5_gram761_left_eq box27686_5_gram761_right_eq box27686_5_gram762_checked box27686_5_gram765_checked

private def box27686_5_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram760_right.bind (run row27686Orientation.signs 6 0x4351a9419541a47154717031))).map Grid.toRows)
private def box27686_5_gram768_run0 : Option (Grid 12) := box27686_5_gram768_run0Rows.map Grid.ofRows
private theorem box27686_5_gram768_run0_eq : (box27686_5_gram760_right.bind (run row27686Orientation.signs 6 0x4351a9419541a47154717031)) = box27686_5_gram768_run0 := by decide +kernel

private theorem box27686_5_gram768_run : box27686_5_gram760_right.bind (run row27686Orientation.signs 6 0x4351a9419541a47154717031) = box27686_5_gram768_run0 :=
  box27686_5_gram768_run0_eq

private def box27686_5_gram768_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram768_run0 0 0 1 10 (134169114948800) false).map Grid.toRows)
private def box27686_5_gram768_left : Option (Grid 12) := box27686_5_gram768_leftRows.map Grid.ofRows
private theorem box27686_5_gram768_left_eq : splitChild? row27686Orientation.signs box27686_5_gram768_run0 0 0 1 10 (134169114948800) false = box27686_5_gram768_left := by decide +kernel

private def box27686_5_gram768_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram768_run0 0 0 1 10 (134169114948800) true).map Grid.toRows)
private def box27686_5_gram768_right : Option (Grid 12) := box27686_5_gram768_rightRows.map Grid.ofRows
private theorem box27686_5_gram768_right_eq : splitChild? row27686Orientation.signs box27686_5_gram768_run0 0 0 1 10 (134169114948800) true = box27686_5_gram768_right := by decide +kernel

private def box27686_5_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram768_left.bind (run row27686Orientation.signs 4 0xa051507375a1a471))).map Grid.toRows)
private def box27686_5_gram769_run0 : Option (Grid 12) := box27686_5_gram769_run0Rows.map Grid.ofRows
private theorem box27686_5_gram769_run0_eq : (box27686_5_gram768_left.bind (run row27686Orientation.signs 4 0xa051507375a1a471)) = box27686_5_gram769_run0 := by decide +kernel

private theorem box27686_5_gram769_run : box27686_5_gram768_left.bind (run row27686Orientation.signs 4 0xa051507375a1a471) = box27686_5_gram769_run0 :=
  box27686_5_gram769_run0_eq

private def box27686_5_gram769_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram769_run0 0 0 3 7 (71905870424373) false).map Grid.toRows)
private def box27686_5_gram769_left : Option (Grid 12) := box27686_5_gram769_leftRows.map Grid.ofRows
private theorem box27686_5_gram769_left_eq : splitChild? row27686Orientation.signs box27686_5_gram769_run0 0 0 3 7 (71905870424373) false = box27686_5_gram769_left := by decide +kernel

private def box27686_5_gram769_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram769_run0 0 0 3 7 (71905870424373) true).map Grid.toRows)
private def box27686_5_gram769_right : Option (Grid 12) := box27686_5_gram769_rightRows.map Grid.ofRows
private theorem box27686_5_gram769_right_eq : splitChild? row27686Orientation.signs box27686_5_gram769_run0 0 0 3 7 (71905870424373) true = box27686_5_gram769_right := by decide +kernel

private def box27686_5_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram769_left.bind (run row27686Orientation.signs 10 0x9840849384308073914087a3a3414031a3714371))).map Grid.toRows)
private def box27686_5_gram770_run0 : Option (Grid 12) := box27686_5_gram770_run0Rows.map Grid.ofRows
private theorem box27686_5_gram770_run0_eq : (box27686_5_gram769_left.bind (run row27686Orientation.signs 10 0x9840849384308073914087a3a3414031a3714371)) = box27686_5_gram770_run0 := by decide +kernel

private theorem box27686_5_gram770_run : box27686_5_gram769_left.bind (run row27686Orientation.signs 10 0x9840849384308073914087a3a3414031a3714371) = box27686_5_gram770_run0 :=
  box27686_5_gram770_run0_eq

private def box27686_5_gram770_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram770_run0 0 0 1 7 (-75229885023375) false).map Grid.toRows)
private def box27686_5_gram770_left : Option (Grid 12) := box27686_5_gram770_leftRows.map Grid.ofRows
private theorem box27686_5_gram770_left_eq : splitChild? row27686Orientation.signs box27686_5_gram770_run0 0 0 1 7 (-75229885023375) false = box27686_5_gram770_left := by decide +kernel

private def box27686_5_gram770_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram770_run0 0 0 1 7 (-75229885023375) true).map Grid.toRows)
private def box27686_5_gram770_right : Option (Grid 12) := box27686_5_gram770_rightRows.map Grid.ofRows
private theorem box27686_5_gram770_right_eq : splitChild? row27686Orientation.signs box27686_5_gram770_run0 0 0 1 7 (-75229885023375) true = box27686_5_gram770_right := by decide +kernel

private def box27686_5_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram770_left.bind (run row27686Orientation.signs 24 0x90a890a4a094a493a983807387a1a341403198a0a940984084a587a380a38493a9838573a073a4715471a37143717031))).map Grid.toRows)
private def box27686_5_gram771_run0 : Option (Grid 12) := box27686_5_gram771_run0Rows.map Grid.ofRows
private theorem box27686_5_gram771_run0_eq : (box27686_5_gram770_left.bind (run row27686Orientation.signs 24 0x90a890a4a094a493a983807387a1a341403198a0a940984084a587a380a38493a9838573a073a4715471a37143717031)) = box27686_5_gram771_run0 := by decide +kernel

private theorem box27686_5_gram771_run : box27686_5_gram770_left.bind (run row27686Orientation.signs 24 0x90a890a4a094a493a983807387a1a341403198a0a940984084a587a380a38493a9838573a073a4715471a37143717031) = box27686_5_gram771_run0 :=
  box27686_5_gram771_run0_eq

def box27686_5_gram771 : Tree 12 := .close 24 0x90a890a4a094a493a983807387a1a341403198a0a940984084a587a380a38493a9838573a073a4715471a37143717031
private theorem box27686_5_gram771_checked : box27686_5_gram771.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram770_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram771_run (by decide +kernel)

private def box27686_5_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram770_right.bind (run row27686Orientation.signs 32 0x409884a7a48780a4a084807387a18741984084a78193807387a187419140917498a384938193a98397839843987184718741403184a08490a9409840974084a787a380a38493a073914387a1a471a371437197417031))).map Grid.toRows)
private def box27686_5_gram772_run0 : Option (Grid 12) := box27686_5_gram772_run0Rows.map Grid.ofRows
private theorem box27686_5_gram772_run0_eq : (box27686_5_gram770_right.bind (run row27686Orientation.signs 32 0x409884a7a48780a4a084807387a18741984084a78193807387a187419140917498a384938193a98397839843987184718741403184a08490a9409840974084a787a380a38493a073914387a1a471a371437197417031)) = box27686_5_gram772_run0 := by decide +kernel

private def box27686_5_gram772_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram772_run0.bind (run row27686Orientation.signs 11 0x409884a7a48780a4a084807387a18741984084a78193))).map Grid.toRows)
private def box27686_5_gram772_run32 : Option (Grid 12) := box27686_5_gram772_run32Rows.map Grid.ofRows
private theorem box27686_5_gram772_run32_eq : (box27686_5_gram772_run0.bind (run row27686Orientation.signs 11 0x409884a7a48780a4a084807387a18741984084a78193)) = box27686_5_gram772_run32 := by decide +kernel

private theorem box27686_5_gram772_run : box27686_5_gram770_right.bind (run row27686Orientation.signs 43 0x409884a7a48780a4a084807387a18741984084a78193807387a187419140917498a384938193a98397839843987184718741403184a08490a9409840974084a787a380a38493a073914387a1a471a371437197417031) = box27686_5_gram772_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x409884a7a48780a4a084807387a18741984084a78193807387a187419140917498a384938193a98397839843987184718741403184a08490a9409840974084a787a380a38493a073914387a1a471a371437197417031 box27686_5_gram772_run0_eq (box27686_5_gram772_run32_eq)

def box27686_5_gram772 : Tree 12 := .close 43 0x409884a7a48780a4a084807387a18741984084a78193807387a187419140917498a384938193a98397839843987184718741403184a08490a9409840974084a787a380a38493a073914387a1a471a371437197417031
private theorem box27686_5_gram772_checked : box27686_5_gram772.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram770_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram772_run (by decide +kernel)

def box27686_5_gram770 : Tree 12 := .split 10 0x9840849384308073914087a3a3414031a3714371 1 7 (-75229885023375) box27686_5_gram771 box27686_5_gram772
private theorem box27686_5_gram770_checked : box27686_5_gram770.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram769_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram770_run box27686_5_gram770_left_eq box27686_5_gram770_right_eq box27686_5_gram771_checked box27686_5_gram772_checked

private def box27686_5_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram769_right.bind (run row27686Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27686_5_gram773_run0 : Option (Grid 12) := box27686_5_gram773_run0Rows.map Grid.ofRows
private theorem box27686_5_gram773_run0_eq : (box27686_5_gram769_right.bind (run row27686Orientation.signs 2 0x40314371)) = box27686_5_gram773_run0 := by decide +kernel

private theorem box27686_5_gram773_run : box27686_5_gram769_right.bind (run row27686Orientation.signs 2 0x40314371) = box27686_5_gram773_run0 :=
  box27686_5_gram773_run0_eq

private def box27686_5_gram773_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram773_run0 0 0 1 7 (-75229885023375) false).map Grid.toRows)
private def box27686_5_gram773_left : Option (Grid 12) := box27686_5_gram773_leftRows.map Grid.ofRows
private theorem box27686_5_gram773_left_eq : splitChild? row27686Orientation.signs box27686_5_gram773_run0 0 0 1 7 (-75229885023375) false = box27686_5_gram773_left := by decide +kernel

private def box27686_5_gram773_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram773_run0 0 0 1 7 (-75229885023375) true).map Grid.toRows)
private def box27686_5_gram773_right : Option (Grid 12) := box27686_5_gram773_rightRows.map Grid.ofRows
private theorem box27686_5_gram773_right_eq : splitChild? row27686Orientation.signs box27686_5_gram773_run0 0 0 1 7 (-75229885023375) true = box27686_5_gram773_right := by decide +kernel

private def box27686_5_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram773_left.bind (run row27686Orientation.signs 20 0x803181a0813080a4a0848493807398a084a0a940984084a787a380a38493a073a471a37143717031))).map Grid.toRows)
private def box27686_5_gram774_run0 : Option (Grid 12) := box27686_5_gram774_run0Rows.map Grid.ofRows
private theorem box27686_5_gram774_run0_eq : (box27686_5_gram773_left.bind (run row27686Orientation.signs 20 0x803181a0813080a4a0848493807398a084a0a940984084a787a380a38493a073a471a37143717031)) = box27686_5_gram774_run0 := by decide +kernel

private theorem box27686_5_gram774_run : box27686_5_gram773_left.bind (run row27686Orientation.signs 20 0x803181a0813080a4a0848493807398a084a0a940984084a787a380a38493a073a471a37143717031) = box27686_5_gram774_run0 :=
  box27686_5_gram774_run0_eq

def box27686_5_gram774 : Tree 12 := .close 20 0x803181a0813080a4a0848493807398a084a0a940984084a787a380a38493a073a471a37143717031
private theorem box27686_5_gram774_checked : box27686_5_gram774.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram773_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram774_run (by decide +kernel)

private def box27686_5_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram773_right.bind (run row27686Orientation.signs 32 0xa78487a1874184a0a4908490a980984090a880a4a08481939173807387a198a084a0a490a940a08484938193a9839783807387a1403198a084a0a940984084a787a380a38493a0739143a471a37143717031))).map Grid.toRows)
private def box27686_5_gram775_run0 : Option (Grid 12) := box27686_5_gram775_run0Rows.map Grid.ofRows
private theorem box27686_5_gram775_run0_eq : (box27686_5_gram773_right.bind (run row27686Orientation.signs 32 0xa78487a1874184a0a4908490a980984090a880a4a08481939173807387a198a084a0a490a940a08484938193a9839783807387a1403198a084a0a940984084a787a380a38493a0739143a471a37143717031)) = box27686_5_gram775_run0 := by decide +kernel

private def box27686_5_gram775_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram775_run0.bind (run row27686Orientation.signs 9 0xa78487a1874184a0a4908490a980984090a8))).map Grid.toRows)
private def box27686_5_gram775_run32 : Option (Grid 12) := box27686_5_gram775_run32Rows.map Grid.ofRows
private theorem box27686_5_gram775_run32_eq : (box27686_5_gram775_run0.bind (run row27686Orientation.signs 9 0xa78487a1874184a0a4908490a980984090a8)) = box27686_5_gram775_run32 := by decide +kernel

private theorem box27686_5_gram775_run : box27686_5_gram773_right.bind (run row27686Orientation.signs 41 0xa78487a1874184a0a4908490a980984090a880a4a08481939173807387a198a084a0a490a940a08484938193a9839783807387a1403198a084a0a940984084a787a380a38493a0739143a471a37143717031) = box27686_5_gram775_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xa78487a1874184a0a4908490a980984090a880a4a08481939173807387a198a084a0a490a940a08484938193a9839783807387a1403198a084a0a940984084a787a380a38493a0739143a471a37143717031 box27686_5_gram775_run0_eq (box27686_5_gram775_run32_eq)

def box27686_5_gram775 : Tree 12 := .close 41 0xa78487a1874184a0a4908490a980984090a880a4a08481939173807387a198a084a0a490a940a08484938193a9839783807387a1403198a084a0a940984084a787a380a38493a0739143a471a37143717031
private theorem box27686_5_gram775_checked : box27686_5_gram775.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram773_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram775_run (by decide +kernel)

def box27686_5_gram773 : Tree 12 := .split 2 0x40314371 1 7 (-75229885023375) box27686_5_gram774 box27686_5_gram775
private theorem box27686_5_gram773_checked : box27686_5_gram773.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram769_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram773_run box27686_5_gram773_left_eq box27686_5_gram773_right_eq box27686_5_gram774_checked box27686_5_gram775_checked

def box27686_5_gram769 : Tree 12 := .split 4 0xa051507375a1a471 3 7 (71905870424373) box27686_5_gram770 box27686_5_gram773
private theorem box27686_5_gram769_checked : box27686_5_gram769.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram768_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram769_run box27686_5_gram769_left_eq box27686_5_gram769_right_eq box27686_5_gram770_checked box27686_5_gram773_checked

private def box27686_5_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram768_right.bind (run row27686Orientation.signs 3 0x923061a575a1))).map Grid.toRows)
private def box27686_5_gram776_run0 : Option (Grid 12) := box27686_5_gram776_run0Rows.map Grid.ofRows
private theorem box27686_5_gram776_run0_eq : (box27686_5_gram768_right.bind (run row27686Orientation.signs 3 0x923061a575a1)) = box27686_5_gram776_run0 := by decide +kernel

private theorem box27686_5_gram776_run : box27686_5_gram768_right.bind (run row27686Orientation.signs 3 0x923061a575a1) = box27686_5_gram776_run0 :=
  box27686_5_gram776_run0_eq

private def box27686_5_gram776_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram776_run0 0 0 3 7 (71905870424373) false).map Grid.toRows)
private def box27686_5_gram776_left : Option (Grid 12) := box27686_5_gram776_leftRows.map Grid.ofRows
private theorem box27686_5_gram776_left_eq : splitChild? row27686Orientation.signs box27686_5_gram776_run0 0 0 3 7 (71905870424373) false = box27686_5_gram776_left := by decide +kernel

private def box27686_5_gram776_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram776_run0 0 0 3 7 (71905870424373) true).map Grid.toRows)
private def box27686_5_gram776_right : Option (Grid 12) := box27686_5_gram776_rightRows.map Grid.ofRows
private theorem box27686_5_gram776_right_eq : splitChild? row27686Orientation.signs box27686_5_gram776_run0 0 0 3 7 (71905870424373) true = box27686_5_gram776_right := by decide +kernel

private theorem box27686_5_gram777_run : box27686_5_gram776_left.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram776_left :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram776_left

private def box27686_5_gram777_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram776_left 0 0 1 7 (-75229885023375) false).map Grid.toRows)
private def box27686_5_gram777_left : Option (Grid 12) := box27686_5_gram777_leftRows.map Grid.ofRows
private theorem box27686_5_gram777_left_eq : splitChild? row27686Orientation.signs box27686_5_gram776_left 0 0 1 7 (-75229885023375) false = box27686_5_gram777_left := by decide +kernel

private def box27686_5_gram777_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram776_left 0 0 1 7 (-75229885023375) true).map Grid.toRows)
private def box27686_5_gram777_right : Option (Grid 12) := box27686_5_gram777_rightRows.map Grid.ofRows
private theorem box27686_5_gram777_right_eq : splitChild? row27686Orientation.signs box27686_5_gram776_left 0 0 1 7 (-75229885023375) true = box27686_5_gram777_right := by decide +kernel

private def box27686_5_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram777_left.bind (run row27686Orientation.signs 29 0x84a787938493807376a2a94098409740914084a787a38493a273a34140313270984084a787a38493a073807350739143a471a371437197317031))).map Grid.toRows)
private def box27686_5_gram778_run0 : Option (Grid 12) := box27686_5_gram778_run0Rows.map Grid.ofRows
private theorem box27686_5_gram778_run0_eq : (box27686_5_gram777_left.bind (run row27686Orientation.signs 29 0x84a787938493807376a2a94098409740914084a787a38493a273a34140313270984084a787a38493a073807350739143a471a371437197317031)) = box27686_5_gram778_run0 := by decide +kernel

private theorem box27686_5_gram778_run : box27686_5_gram777_left.bind (run row27686Orientation.signs 29 0x84a787938493807376a2a94098409740914084a787a38493a273a34140313270984084a787a38493a073807350739143a471a371437197317031) = box27686_5_gram778_run0 :=
  box27686_5_gram778_run0_eq

private def box27686_5_gram778_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram778_run0 0 0 1 10 (145956960933885) false).map Grid.toRows)
private def box27686_5_gram778_left : Option (Grid 12) := box27686_5_gram778_leftRows.map Grid.ofRows
private theorem box27686_5_gram778_left_eq : splitChild? row27686Orientation.signs box27686_5_gram778_run0 0 0 1 10 (145956960933885) false = box27686_5_gram778_left := by decide +kernel

private def box27686_5_gram778_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram778_run0 0 0 1 10 (145956960933885) true).map Grid.toRows)
private def box27686_5_gram778_right : Option (Grid 12) := box27686_5_gram778_rightRows.map Grid.ofRows
private theorem box27686_5_gram778_right_eq : splitChild? row27686Orientation.signs box27686_5_gram778_run0 0 0 1 10 (145956960933885) true = box27686_5_gram778_right := by decide +kernel

private def box27686_5_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram778_left.bind (run row27686Orientation.signs 7 0xa09490a3a983a341a940a471a051))).map Grid.toRows)
private def box27686_5_gram779_run0 : Option (Grid 12) := box27686_5_gram779_run0Rows.map Grid.ofRows
private theorem box27686_5_gram779_run0_eq : (box27686_5_gram778_left.bind (run row27686Orientation.signs 7 0xa09490a3a983a341a940a471a051)) = box27686_5_gram779_run0 := by decide +kernel

private theorem box27686_5_gram779_run : box27686_5_gram778_left.bind (run row27686Orientation.signs 7 0xa09490a3a983a341a940a471a051) = box27686_5_gram779_run0 :=
  box27686_5_gram779_run0_eq

def box27686_5_gram779 : Tree 12 := .close 7 0xa09490a3a983a341a940a471a051
private theorem box27686_5_gram779_checked : box27686_5_gram779.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram778_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram779_run (by decide +kernel)

private def box27686_5_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram778_right.bind (run row27686Orientation.signs 32 0x75b3b7a3ba63b763a6537653ba92b79263527632632192a032a0a940974063b996b8b39861a5b79498a390a3a9839783a27352737692967263725371a3414031a621862192a082a032a021a0a940984084a743a782a732a761a597a387a390a380a38193a983a273a07375a1a471a051a3419840))).map Grid.toRows)
private def box27686_5_gram780_run0 : Option (Grid 12) := box27686_5_gram780_run0Rows.map Grid.ofRows
private theorem box27686_5_gram780_run0_eq : (box27686_5_gram778_right.bind (run row27686Orientation.signs 32 0x75b3b7a3ba63b763a6537653ba92b79263527632632192a032a0a940974063b996b8b39861a5b79498a390a3a9839783a27352737692967263725371a3414031a621862192a082a032a021a0a940984084a743a782a732a761a597a387a390a380a38193a983a273a07375a1a471a051a3419840)) = box27686_5_gram780_run0 := by decide +kernel

private def box27686_5_gram780_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram780_run0.bind (run row27686Orientation.signs 26 0x75b3b7a3ba63b763a6537653ba92b79263527632632192a032a0a940974063b996b8b39861a5b79498a390a3a9839783a2735273))).map Grid.toRows)
private def box27686_5_gram780_run32 : Option (Grid 12) := box27686_5_gram780_run32Rows.map Grid.ofRows
private theorem box27686_5_gram780_run32_eq : (box27686_5_gram780_run0.bind (run row27686Orientation.signs 26 0x75b3b7a3ba63b763a6537653ba92b79263527632632192a032a0a940974063b996b8b39861a5b79498a390a3a9839783a2735273)) = box27686_5_gram780_run32 := by decide +kernel

private theorem box27686_5_gram780_run : box27686_5_gram778_right.bind (run row27686Orientation.signs 58 0x75b3b7a3ba63b763a6537653ba92b79263527632632192a032a0a940974063b996b8b39861a5b79498a390a3a9839783a27352737692967263725371a3414031a621862192a082a032a021a0a940984084a743a782a732a761a597a387a390a380a38193a983a273a07375a1a471a051a3419840) = box27686_5_gram780_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x75b3b7a3ba63b763a6537653ba92b79263527632632192a032a0a940974063b996b8b39861a5b79498a390a3a9839783a27352737692967263725371a3414031a621862192a082a032a021a0a940984084a743a782a732a761a597a387a390a380a38193a983a273a07375a1a471a051a3419840 box27686_5_gram780_run0_eq (box27686_5_gram780_run32_eq)

def box27686_5_gram780 : Tree 12 := .close 58 0x75b3b7a3ba63b763a6537653ba92b79263527632632192a032a0a940974063b996b8b39861a5b79498a390a3a9839783a27352737692967263725371a3414031a621862192a082a032a021a0a940984084a743a782a732a761a597a387a390a380a38193a983a273a07375a1a471a051a3419840
private theorem box27686_5_gram780_checked : box27686_5_gram780.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram778_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram780_run (by decide +kernel)

def box27686_5_gram778 : Tree 12 := .split 29 0x84a787938493807376a2a94098409740914084a787a38493a273a34140313270984084a787a38493a073807350739143a471a371437197317031 1 10 (145956960933885) box27686_5_gram779 box27686_5_gram780
private theorem box27686_5_gram778_checked : box27686_5_gram778.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram777_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram778_run box27686_5_gram778_left_eq box27686_5_gram778_right_eq box27686_5_gram779_checked box27686_5_gram780_checked

private def box27686_5_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram777_right.bind (run row27686Orientation.signs 11 0x97402173a073403132705073a471a371437197317031))).map Grid.toRows)
private def box27686_5_gram781_run0 : Option (Grid 12) := box27686_5_gram781_run0Rows.map Grid.ofRows
private theorem box27686_5_gram781_run0_eq : (box27686_5_gram777_right.bind (run row27686Orientation.signs 11 0x97402173a073403132705073a471a371437197317031)) = box27686_5_gram781_run0 := by decide +kernel

private theorem box27686_5_gram781_run : box27686_5_gram777_right.bind (run row27686Orientation.signs 11 0x97402173a073403132705073a471a371437197317031) = box27686_5_gram781_run0 :=
  box27686_5_gram781_run0_eq

private def box27686_5_gram781_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram781_run0 0 0 1 10 (145956960933885) false).map Grid.toRows)
private def box27686_5_gram781_left : Option (Grid 12) := box27686_5_gram781_leftRows.map Grid.ofRows
private theorem box27686_5_gram781_left_eq : splitChild? row27686Orientation.signs box27686_5_gram781_run0 0 0 1 10 (145956960933885) false = box27686_5_gram781_left := by decide +kernel

private def box27686_5_gram781_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram781_run0 0 0 1 10 (145956960933885) true).map Grid.toRows)
private def box27686_5_gram781_right : Option (Grid 12) := box27686_5_gram781_rightRows.map Grid.ofRows
private theorem box27686_5_gram781_right_eq : splitChild? row27686Orientation.signs box27686_5_gram781_run0 0 0 1 10 (145956960933885) true = box27686_5_gram781_right := by decide +kernel

private def box27686_5_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram781_left.bind (run row27686Orientation.signs 22 0x52b6b2a3b573b79292a0b398b79498a3a98397839873a2735273a34198a0a94087a380a375a1a471a371a051))).map Grid.toRows)
private def box27686_5_gram782_run0 : Option (Grid 12) := box27686_5_gram782_run0Rows.map Grid.ofRows
private theorem box27686_5_gram782_run0_eq : (box27686_5_gram781_left.bind (run row27686Orientation.signs 22 0x52b6b2a3b573b79292a0b398b79498a3a98397839873a2735273a34198a0a94087a380a375a1a471a371a051)) = box27686_5_gram782_run0 := by decide +kernel

private theorem box27686_5_gram782_run : box27686_5_gram781_left.bind (run row27686Orientation.signs 22 0x52b6b2a3b573b79292a0b398b79498a3a98397839873a2735273a34198a0a94087a380a375a1a471a371a051) = box27686_5_gram782_run0 :=
  box27686_5_gram782_run0_eq

def box27686_5_gram782 : Tree 12 := .close 22 0x52b6b2a3b573b79292a0b398b79498a3a98397839873a2735273a34198a0a94087a380a375a1a471a371a051
private theorem box27686_5_gram782_checked : box27686_5_gram782.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram781_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram782_run (by decide +kernel)

private def box27686_5_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram781_right.bind (run row27686Orientation.signs 32 0x862186b996b882a796a561a582a38193a9839873827321739672764295716451a621862192a042a032a0a94098409740914084a761a587a3a27382732173a073807391439043a3414031a62132a043a742a721a761a5a67587a3a27375a154a182a1a471a051a341))).map Grid.toRows)
private def box27686_5_gram783_run0 : Option (Grid 12) := box27686_5_gram783_run0Rows.map Grid.ofRows
private theorem box27686_5_gram783_run0_eq : (box27686_5_gram781_right.bind (run row27686Orientation.signs 32 0x862186b996b882a796a561a582a38193a9839873827321739672764295716451a621862192a042a032a0a94098409740914084a761a587a3a27382732173a073807391439043a3414031a62132a043a742a721a761a5a67587a3a27375a154a182a1a471a051a341)) = box27686_5_gram783_run0 := by decide +kernel

private def box27686_5_gram783_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram783_run0.bind (run row27686Orientation.signs 20 0x862186b996b882a796a561a582a38193a9839873827321739672764295716451a621862192a042a0))).map Grid.toRows)
private def box27686_5_gram783_run32 : Option (Grid 12) := box27686_5_gram783_run32Rows.map Grid.ofRows
private theorem box27686_5_gram783_run32_eq : (box27686_5_gram783_run0.bind (run row27686Orientation.signs 20 0x862186b996b882a796a561a582a38193a9839873827321739672764295716451a621862192a042a0)) = box27686_5_gram783_run32 := by decide +kernel

private theorem box27686_5_gram783_run : box27686_5_gram781_right.bind (run row27686Orientation.signs 52 0x862186b996b882a796a561a582a38193a9839873827321739672764295716451a621862192a042a032a0a94098409740914084a761a587a3a27382732173a073807391439043a3414031a62132a043a742a721a761a5a67587a3a27375a154a182a1a471a051a341) = box27686_5_gram783_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x862186b996b882a796a561a582a38193a9839873827321739672764295716451a621862192a042a032a0a94098409740914084a761a587a3a27382732173a073807391439043a3414031a62132a043a742a721a761a5a67587a3a27375a154a182a1a471a051a341 box27686_5_gram783_run0_eq (box27686_5_gram783_run32_eq)

def box27686_5_gram783 : Tree 12 := .close 52 0x862186b996b882a796a561a582a38193a9839873827321739672764295716451a621862192a042a032a0a94098409740914084a761a587a3a27382732173a073807391439043a3414031a62132a043a742a721a761a5a67587a3a27375a154a182a1a471a051a341
private theorem box27686_5_gram783_checked : box27686_5_gram783.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram781_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram783_run (by decide +kernel)

def box27686_5_gram781 : Tree 12 := .split 11 0x97402173a073403132705073a471a371437197317031 1 10 (145956960933885) box27686_5_gram782 box27686_5_gram783
private theorem box27686_5_gram781_checked : box27686_5_gram781.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram777_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram781_run box27686_5_gram781_left_eq box27686_5_gram781_right_eq box27686_5_gram782_checked box27686_5_gram783_checked

def box27686_5_gram777 : Tree 12 := .split 0 0x0 1 7 (-75229885023375) box27686_5_gram778 box27686_5_gram781
private theorem box27686_5_gram777_checked : box27686_5_gram777.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram776_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram777_run box27686_5_gram777_left_eq box27686_5_gram777_right_eq box27686_5_gram778_checked box27686_5_gram781_checked

private def box27686_5_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram776_right.bind (run row27686Orientation.signs 4 0xa051507397535371))).map Grid.toRows)
private def box27686_5_gram784_run0 : Option (Grid 12) := box27686_5_gram784_run0Rows.map Grid.ofRows
private theorem box27686_5_gram784_run0_eq : (box27686_5_gram776_right.bind (run row27686Orientation.signs 4 0xa051507397535371)) = box27686_5_gram784_run0 := by decide +kernel

private theorem box27686_5_gram784_run : box27686_5_gram776_right.bind (run row27686Orientation.signs 4 0xa051507397535371) = box27686_5_gram784_run0 :=
  box27686_5_gram784_run0_eq

private def box27686_5_gram784_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram784_run0 0 0 1 7 (-75229885023375) false).map Grid.toRows)
private def box27686_5_gram784_left : Option (Grid 12) := box27686_5_gram784_leftRows.map Grid.ofRows
private theorem box27686_5_gram784_left_eq : splitChild? row27686Orientation.signs box27686_5_gram784_run0 0 0 1 7 (-75229885023375) false = box27686_5_gram784_left := by decide +kernel

private def box27686_5_gram784_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram784_run0 0 0 1 7 (-75229885023375) true).map Grid.toRows)
private def box27686_5_gram784_right : Option (Grid 12) := box27686_5_gram784_rightRows.map Grid.ofRows
private theorem box27686_5_gram784_right_eq : splitChild? row27686Orientation.signs box27686_5_gram784_run0 0 0 1 7 (-75229885023375) true = box27686_5_gram784_right := by decide +kernel

private def box27686_5_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram784_left.bind (run row27686Orientation.signs 32 0x98b696a59571a621862182a096b861a591748193978391738073a621862182a082a761a598a387a387938193a98397839873a27321738073a351a6213270a9409840974084a7a37587a380a3a2732173a07353717051a341503140313270a375914375a1a471537143713271705175317031))).map Grid.toRows)
private def box27686_5_gram785_run0 : Option (Grid 12) := box27686_5_gram785_run0Rows.map Grid.ofRows
private theorem box27686_5_gram785_run0_eq : (box27686_5_gram784_left.bind (run row27686Orientation.signs 32 0x98b696a59571a621862182a096b861a591748193978391738073a621862182a082a761a598a387a387938193a98397839873a27321738073a351a6213270a9409840974084a7a37587a380a3a2732173a07353717051a341503140313270a375914375a1a471537143713271705175317031)) = box27686_5_gram785_run0 := by decide +kernel

private def box27686_5_gram785_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram785_run0.bind (run row27686Orientation.signs 25 0x98b696a59571a621862182a096b861a591748193978391738073a621862182a082a761a598a387a387938193a98397839873))).map Grid.toRows)
private def box27686_5_gram785_run32 : Option (Grid 12) := box27686_5_gram785_run32Rows.map Grid.ofRows
private theorem box27686_5_gram785_run32_eq : (box27686_5_gram785_run0.bind (run row27686Orientation.signs 25 0x98b696a59571a621862182a096b861a591748193978391738073a621862182a082a761a598a387a387938193a98397839873)) = box27686_5_gram785_run32 := by decide +kernel

private theorem box27686_5_gram785_run : box27686_5_gram784_left.bind (run row27686Orientation.signs 57 0x98b696a59571a621862182a096b861a591748193978391738073a621862182a082a761a598a387a387938193a98397839873a27321738073a351a6213270a9409840974084a7a37587a380a3a2732173a07353717051a341503140313270a375914375a1a471537143713271705175317031) = box27686_5_gram785_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x98b696a59571a621862182a096b861a591748193978391738073a621862182a082a761a598a387a387938193a98397839873a27321738073a351a6213270a9409840974084a7a37587a380a3a2732173a07353717051a341503140313270a375914375a1a471537143713271705175317031 box27686_5_gram785_run0_eq (box27686_5_gram785_run32_eq)

def box27686_5_gram785 : Tree 12 := .close 57 0x98b696a59571a621862182a096b861a591748193978391738073a621862182a082a761a598a387a387938193a98397839873a27321738073a351a6213270a9409840974084a7a37587a380a3a2732173a07353717051a341503140313270a375914375a1a471537143713271705175317031
private theorem box27686_5_gram785_checked : box27686_5_gram785.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram784_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram785_run (by decide +kernel)

private def box27686_5_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram784_right.bind (run row27686Orientation.signs 23 0x8741849384a098408493a051503184a09840974053714031327084a743a7a073807387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_5_gram786_run0 : Option (Grid 12) := box27686_5_gram786_run0Rows.map Grid.ofRows
private theorem box27686_5_gram786_run0_eq : (box27686_5_gram784_right.bind (run row27686Orientation.signs 23 0x8741849384a098408493a051503184a09840974053714031327084a743a7a073807387a175a1a471a37143717031)) = box27686_5_gram786_run0 := by decide +kernel

private theorem box27686_5_gram786_run : box27686_5_gram784_right.bind (run row27686Orientation.signs 23 0x8741849384a098408493a051503184a09840974053714031327084a743a7a073807387a175a1a471a37143717031) = box27686_5_gram786_run0 :=
  box27686_5_gram786_run0_eq

private def box27686_5_gram786_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram786_run0 0 0 1 10 (145956960933885) false).map Grid.toRows)
private def box27686_5_gram786_left : Option (Grid 12) := box27686_5_gram786_leftRows.map Grid.ofRows
private theorem box27686_5_gram786_left_eq : splitChild? row27686Orientation.signs box27686_5_gram786_run0 0 0 1 10 (145956960933885) false = box27686_5_gram786_left := by decide +kernel

private def box27686_5_gram786_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram786_run0 0 0 1 10 (145956960933885) true).map Grid.toRows)
private def box27686_5_gram786_right : Option (Grid 12) := box27686_5_gram786_rightRows.map Grid.ofRows
private theorem box27686_5_gram786_right_eq : splitChild? row27686Orientation.signs box27686_5_gram786_run0 0 0 1 10 (145956960933885) true = box27686_5_gram786_right := by decide +kernel

private def box27686_5_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram786_left.bind (run row27686Orientation.signs 32 0xb265b573b253b792b562b39852b6b26598a3b2a3b7939783b573a2735273b79292a03270a9409740b39898a387a390a3a9839783a27353717051a341a940984084a743a7b79487a380a3879375a1a471a371a0519840))).map Grid.toRows)
private def box27686_5_gram787_run0 : Option (Grid 12) := box27686_5_gram787_run0Rows.map Grid.ofRows
private theorem box27686_5_gram787_run0_eq : (box27686_5_gram786_left.bind (run row27686Orientation.signs 32 0xb265b573b253b792b562b39852b6b26598a3b2a3b7939783b573a2735273b79292a03270a9409740b39898a387a390a3a9839783a27353717051a341a940984084a743a7b79487a380a3879375a1a471a371a0519840)) = box27686_5_gram787_run0 := by decide +kernel

private def box27686_5_gram787_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram787_run0.bind (run row27686Orientation.signs 11 0xb265b573b253b792b562b39852b6b26598a3b2a3b793))).map Grid.toRows)
private def box27686_5_gram787_run32 : Option (Grid 12) := box27686_5_gram787_run32Rows.map Grid.ofRows
private theorem box27686_5_gram787_run32_eq : (box27686_5_gram787_run0.bind (run row27686Orientation.signs 11 0xb265b573b253b792b562b39852b6b26598a3b2a3b793)) = box27686_5_gram787_run32 := by decide +kernel

private theorem box27686_5_gram787_run : box27686_5_gram786_left.bind (run row27686Orientation.signs 43 0xb265b573b253b792b562b39852b6b26598a3b2a3b7939783b573a2735273b79292a03270a9409740b39898a387a390a3a9839783a27353717051a341a940984084a743a7b79487a380a3879375a1a471a371a0519840) = box27686_5_gram787_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xb265b573b253b792b562b39852b6b26598a3b2a3b7939783b573a2735273b79292a03270a9409740b39898a387a390a3a9839783a27353717051a341a940984084a743a7b79487a380a3879375a1a471a371a0519840 box27686_5_gram787_run0_eq (box27686_5_gram787_run32_eq)

def box27686_5_gram787 : Tree 12 := .close 43 0xb265b573b253b792b562b39852b6b26598a3b2a3b7939783b573a2735273b79292a03270a9409740b39898a387a390a3a9839783a27353717051a341a940984084a743a7b79487a380a3879375a1a471a371a0519840
private theorem box27686_5_gram787_checked : box27686_5_gram787.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram786_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram787_run (by decide +kernel)

private def box27686_5_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram786_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b686a596756375987385739543a6217621984097409540213084a732a761a5217487a3a27376a26372547153717051a34154314031a62142a032a0213043a742a732a761a5a675a27375a1a471a051a341))).map Grid.toRows)
private def box27686_5_gram788_run0 : Option (Grid 12) := box27686_5_gram788_run0Rows.map Grid.ofRows
private theorem box27686_5_gram788_run0_eq : (box27686_5_gram786_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b686a596756375987385739543a6217621984097409540213084a732a761a5217487a3a27376a26372547153717051a34154314031a62142a032a0213043a742a732a761a5a675a27375a1a471a051a341)) = box27686_5_gram788_run0 := by decide +kernel

private def box27686_5_gram788_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram788_run0.bind (run row27686Orientation.signs 12 0x63b996b8b39898b686a596756375987385739543a6217621))).map Grid.toRows)
private def box27686_5_gram788_run32 : Option (Grid 12) := box27686_5_gram788_run32Rows.map Grid.ofRows
private theorem box27686_5_gram788_run32_eq : (box27686_5_gram788_run0.bind (run row27686Orientation.signs 12 0x63b996b8b39898b686a596756375987385739543a6217621)) = box27686_5_gram788_run32 := by decide +kernel

private theorem box27686_5_gram788_run : box27686_5_gram786_right.bind (run row27686Orientation.signs 44 0x63b996b8b39898b686a596756375987385739543a6217621984097409540213084a732a761a5217487a3a27376a26372547153717051a34154314031a62142a032a0213043a742a732a761a5a675a27375a1a471a051a341) = box27686_5_gram788_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x63b996b8b39898b686a596756375987385739543a6217621984097409540213084a732a761a5217487a3a27376a26372547153717051a34154314031a62142a032a0213043a742a732a761a5a675a27375a1a471a051a341 box27686_5_gram788_run0_eq (box27686_5_gram788_run32_eq)

def box27686_5_gram788 : Tree 12 := .close 44 0x63b996b8b39898b686a596756375987385739543a6217621984097409540213084a732a761a5217487a3a27376a26372547153717051a34154314031a62142a032a0213043a742a732a761a5a675a27375a1a471a051a341
private theorem box27686_5_gram788_checked : box27686_5_gram788.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram786_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram788_run (by decide +kernel)

def box27686_5_gram786 : Tree 12 := .split 23 0x8741849384a098408493a051503184a09840974053714031327084a743a7a073807387a175a1a471a37143717031 1 10 (145956960933885) box27686_5_gram787 box27686_5_gram788
private theorem box27686_5_gram786_checked : box27686_5_gram786.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram784_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram786_run box27686_5_gram786_left_eq box27686_5_gram786_right_eq box27686_5_gram787_checked box27686_5_gram788_checked

def box27686_5_gram784 : Tree 12 := .split 4 0xa051507397535371 1 7 (-75229885023375) box27686_5_gram785 box27686_5_gram786
private theorem box27686_5_gram784_checked : box27686_5_gram784.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram776_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram784_run box27686_5_gram784_left_eq box27686_5_gram784_right_eq box27686_5_gram785_checked box27686_5_gram786_checked

def box27686_5_gram776 : Tree 12 := .split 3 0x923061a575a1 3 7 (71905870424373) box27686_5_gram777 box27686_5_gram784
private theorem box27686_5_gram776_checked : box27686_5_gram776.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram768_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram776_run box27686_5_gram776_left_eq box27686_5_gram776_right_eq box27686_5_gram777_checked box27686_5_gram784_checked

def box27686_5_gram768 : Tree 12 := .split 6 0x4351a9419541a47154717031 1 10 (134169114948800) box27686_5_gram769 box27686_5_gram776
private theorem box27686_5_gram768_checked : box27686_5_gram768.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram760_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram768_run box27686_5_gram768_left_eq box27686_5_gram768_right_eq box27686_5_gram769_checked box27686_5_gram776_checked

def box27686_5_gram760 : Tree 12 := .split 0 0x0 1 7 (-87017731008460) box27686_5_gram761 box27686_5_gram768
theorem box27686_5_gram760_checked : box27686_5_gram760.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram759_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram760_run box27686_5_gram760_left_eq box27686_5_gram760_right_eq box27686_5_gram761_checked box27686_5_gram768_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
