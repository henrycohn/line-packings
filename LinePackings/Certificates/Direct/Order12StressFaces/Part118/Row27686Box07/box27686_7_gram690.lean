module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

/-! # Gram checks for row 27686 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_7_gram690_run : box27686_7_gram648_right.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram648_right :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram648_right

private def box27686_7_gram690_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram648_right 0 0 1 7 (-87828585099818) false).map Grid.toRows)
private def box27686_7_gram690_left : Option (Grid 12) := box27686_7_gram690_leftRows.map Grid.ofRows
private theorem box27686_7_gram690_left_eq : splitChild? row27686Orientation.signs box27686_7_gram648_right 0 0 1 7 (-87828585099818) false = box27686_7_gram690_left := by decide +kernel

private def box27686_7_gram690_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram648_right 0 0 1 7 (-87828585099818) true).map Grid.toRows)
private def box27686_7_gram690_right : Option (Grid 12) := box27686_7_gram690_rightRows.map Grid.ofRows
private theorem box27686_7_gram690_right_eq : splitChild? row27686Orientation.signs box27686_7_gram648_right 0 0 1 7 (-87828585099818) true = box27686_7_gram690_right := by decide +kernel

private def box27686_7_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram690_left.bind (run row27686Orientation.signs 12 0x97409741954191405041403143714351a941a47154717031))).map Grid.toRows)
private def box27686_7_gram691_run0 : Option (Grid 12) := box27686_7_gram691_run0Rows.map Grid.ofRows
private theorem box27686_7_gram691_run0_eq : (box27686_7_gram690_left.bind (run row27686Orientation.signs 12 0x97409741954191405041403143714351a941a47154717031)) = box27686_7_gram691_run0 := by decide +kernel

private theorem box27686_7_gram691_run : box27686_7_gram690_left.bind (run row27686Orientation.signs 12 0x97409741954191405041403143714351a941a47154717031) = box27686_7_gram691_run0 :=
  box27686_7_gram691_run0_eq

private def box27686_7_gram691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram691_run0 0 0 1 10 (134803401766387) false).map Grid.toRows)
private def box27686_7_gram691_left : Option (Grid 12) := box27686_7_gram691_leftRows.map Grid.ofRows
private theorem box27686_7_gram691_left_eq : splitChild? row27686Orientation.signs box27686_7_gram691_run0 0 0 1 10 (134803401766387) false = box27686_7_gram691_left := by decide +kernel

private def box27686_7_gram691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram691_run0 0 0 1 10 (134803401766387) true).map Grid.toRows)
private def box27686_7_gram691_right : Option (Grid 12) := box27686_7_gram691_rightRows.map Grid.ofRows
private theorem box27686_7_gram691_right_eq : splitChild? row27686Orientation.signs box27686_7_gram691_run0 0 0 1 10 (134803401766387) true = box27686_7_gram691_right := by decide +kernel

private def box27686_7_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram691_left.bind (run row27686Orientation.signs 21 0x984084a78741a490917497a38493a98398a084a0a490a98380739871a94084a787a3a073a341a471a051))).map Grid.toRows)
private def box27686_7_gram692_run0 : Option (Grid 12) := box27686_7_gram692_run0Rows.map Grid.ofRows
private theorem box27686_7_gram692_run0_eq : (box27686_7_gram691_left.bind (run row27686Orientation.signs 21 0x984084a78741a490917497a38493a98398a084a0a490a98380739871a94084a787a3a073a341a471a051)) = box27686_7_gram692_run0 := by decide +kernel

private theorem box27686_7_gram692_run : box27686_7_gram691_left.bind (run row27686Orientation.signs 21 0x984084a78741a490917497a38493a98398a084a0a490a98380739871a94084a787a3a073a341a471a051) = box27686_7_gram692_run0 :=
  box27686_7_gram692_run0_eq

private def box27686_7_gram692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram692_run0 0 0 3 7 (48448096960337) false).map Grid.toRows)
private def box27686_7_gram692_left : Option (Grid 12) := box27686_7_gram692_leftRows.map Grid.ofRows
private theorem box27686_7_gram692_left_eq : splitChild? row27686Orientation.signs box27686_7_gram692_run0 0 0 3 7 (48448096960337) false = box27686_7_gram692_left := by decide +kernel

private def box27686_7_gram692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram692_run0 0 0 3 7 (48448096960337) true).map Grid.toRows)
private def box27686_7_gram692_right : Option (Grid 12) := box27686_7_gram692_rightRows.map Grid.ofRows
private theorem box27686_7_gram692_right_eq : splitChild? row27686Orientation.signs box27686_7_gram692_run0 0 0 3 7 (48448096960337) true = box27686_7_gram692_right := by decide +kernel

private def box27686_7_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram692_left.bind (run row27686Orientation.signs 30 0xa094a0849074a9839783a073807387a1a091849080a9a398917498a38193a983978398739173a07380738091a34140319740917497a387a343717031))).map Grid.toRows)
private def box27686_7_gram693_run0 : Option (Grid 12) := box27686_7_gram693_run0Rows.map Grid.ofRows
private theorem box27686_7_gram693_run0_eq : (box27686_7_gram692_left.bind (run row27686Orientation.signs 30 0xa094a0849074a9839783a073807387a1a091849080a9a398917498a38193a983978398739173a07380738091a34140319740917497a387a343717031)) = box27686_7_gram693_run0 := by decide +kernel

private theorem box27686_7_gram693_run : box27686_7_gram692_left.bind (run row27686Orientation.signs 30 0xa094a0849074a9839783a073807387a1a091849080a9a398917498a38193a983978398739173a07380738091a34140319740917497a387a343717031) = box27686_7_gram693_run0 :=
  box27686_7_gram693_run0_eq

def box27686_7_gram693 : Tree 12 := .close 30 0xa094a0849074a9839783a073807387a1a091849080a9a398917498a38193a983978398739173a07380738091a34140319740917497a387a343717031
private theorem box27686_7_gram693_checked : box27686_7_gram693.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram692_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram693_run (by decide +kernel)

private def box27686_7_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram692_right.bind (run row27686Orientation.signs 26 0x409884a790a480a4a084a983807387a18741a341403198a084a0a4908490a940984080a4a084849381939173a073807343717031))).map Grid.toRows)
private def box27686_7_gram694_run0 : Option (Grid 12) := box27686_7_gram694_run0Rows.map Grid.ofRows
private theorem box27686_7_gram694_run0_eq : (box27686_7_gram692_right.bind (run row27686Orientation.signs 26 0x409884a790a480a4a084a983807387a18741a341403198a084a0a4908490a940984080a4a084849381939173a073807343717031)) = box27686_7_gram694_run0 := by decide +kernel

private theorem box27686_7_gram694_run : box27686_7_gram692_right.bind (run row27686Orientation.signs 26 0x409884a790a480a4a084a983807387a18741a341403198a084a0a4908490a940984080a4a084849381939173a073807343717031) = box27686_7_gram694_run0 :=
  box27686_7_gram694_run0_eq

def box27686_7_gram694 : Tree 12 := .close 26 0x409884a790a480a4a084a983807387a18741a341403198a084a0a4908490a940984080a4a084849381939173a073807343717031
private theorem box27686_7_gram694_checked : box27686_7_gram694.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram692_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram694_run (by decide +kernel)

def box27686_7_gram692 : Tree 12 := .split 21 0x984084a78741a490917497a38493a98398a084a0a490a98380739871a94084a787a3a073a341a471a051 3 7 (48448096960337) box27686_7_gram693 box27686_7_gram694
private theorem box27686_7_gram692_checked : box27686_7_gram692.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram691_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram692_run box27686_7_gram692_left_eq box27686_7_gram692_right_eq box27686_7_gram693_checked box27686_7_gram694_checked

private def box27686_7_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram691_right.bind (run row27686Orientation.signs 7 0x98a3a341a940a073a471a051a341))).map Grid.toRows)
private def box27686_7_gram695_run0 : Option (Grid 12) := box27686_7_gram695_run0Rows.map Grid.ofRows
private theorem box27686_7_gram695_run0_eq : (box27686_7_gram691_right.bind (run row27686Orientation.signs 7 0x98a3a341a940a073a471a051a341)) = box27686_7_gram695_run0 := by decide +kernel

private theorem box27686_7_gram695_run : box27686_7_gram691_right.bind (run row27686Orientation.signs 7 0x98a3a341a940a073a471a051a341) = box27686_7_gram695_run0 :=
  box27686_7_gram695_run0_eq

private def box27686_7_gram695_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram695_run0 0 0 3 7 (48448096960337) false).map Grid.toRows)
private def box27686_7_gram695_left : Option (Grid 12) := box27686_7_gram695_leftRows.map Grid.ofRows
private theorem box27686_7_gram695_left_eq : splitChild? row27686Orientation.signs box27686_7_gram695_run0 0 0 3 7 (48448096960337) false = box27686_7_gram695_left := by decide +kernel

private def box27686_7_gram695_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram695_run0 0 0 3 7 (48448096960337) true).map Grid.toRows)
private def box27686_7_gram695_right : Option (Grid 12) := box27686_7_gram695_rightRows.map Grid.ofRows
private theorem box27686_7_gram695_right_eq : splitChild? row27686Orientation.signs box27686_7_gram695_run0 0 0 3 7 (48448096960337) true = box27686_7_gram695_right := by decide +kernel

private def box27686_7_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram695_left.bind (run row27686Orientation.signs 19 0xa273984084a787938493984084939840974084a787a384938073a3414031327087a343717031))).map Grid.toRows)
private def box27686_7_gram696_run0 : Option (Grid 12) := box27686_7_gram696_run0Rows.map Grid.ofRows
private theorem box27686_7_gram696_run0_eq : (box27686_7_gram695_left.bind (run row27686Orientation.signs 19 0xa273984084a787938493984084939840974084a787a384938073a3414031327087a343717031)) = box27686_7_gram696_run0 := by decide +kernel

private theorem box27686_7_gram696_run : box27686_7_gram695_left.bind (run row27686Orientation.signs 19 0xa273984084a787938493984084939840974084a787a384938073a3414031327087a343717031) = box27686_7_gram696_run0 :=
  box27686_7_gram696_run0_eq

private def box27686_7_gram696_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram696_run0 0 0 1 10 (146547105933030) false).map Grid.toRows)
private def box27686_7_gram696_left : Option (Grid 12) := box27686_7_gram696_leftRows.map Grid.ofRows
private theorem box27686_7_gram696_left_eq : splitChild? row27686Orientation.signs box27686_7_gram696_run0 0 0 1 10 (146547105933030) false = box27686_7_gram696_left := by decide +kernel

private def box27686_7_gram696_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram696_run0 0 0 1 10 (146547105933030) true).map Grid.toRows)
private def box27686_7_gram696_right : Option (Grid 12) := box27686_7_gram696_rightRows.map Grid.ofRows
private theorem box27686_7_gram696_right_eq : splitChild? row27686Orientation.signs box27686_7_gram696_run0 0 0 1 10 (146547105933030) true = box27686_7_gram696_right := by decide +kernel

private def box27686_7_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram696_left.bind (run row27686Orientation.signs 13 0x93a898a3a9839873a341a490a94087a3a983a073a471a051a341))).map Grid.toRows)
private def box27686_7_gram697_run0 : Option (Grid 12) := box27686_7_gram697_run0Rows.map Grid.ofRows
private theorem box27686_7_gram697_run0_eq : (box27686_7_gram696_left.bind (run row27686Orientation.signs 13 0x93a898a3a9839873a341a490a94087a3a983a073a471a051a341)) = box27686_7_gram697_run0 := by decide +kernel

private theorem box27686_7_gram697_run : box27686_7_gram696_left.bind (run row27686Orientation.signs 13 0x93a898a3a9839873a341a490a94087a3a983a073a471a051a341) = box27686_7_gram697_run0 :=
  box27686_7_gram697_run0_eq

def box27686_7_gram697 : Tree 12 := .close 13 0x93a898a3a9839873a341a490a94087a3a983a073a471a051a341
private theorem box27686_7_gram697_checked : box27686_7_gram697.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram696_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram697_run (by decide +kernel)

private def box27686_7_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram696_right.bind (run row27686Orientation.signs 32 0x98b696a586a595a3a693a983987385739671a341a6217621632132a0a940974043a761a5917497a387a390a3a9839573a2732173a07376a25371a3414031a62132a0a490a94043a761a5a67597a375a390a370a38793a983a2732173a07363725371a341a62132a0a49090a3a983a2732173a073a34132a0a94061a5a273a07375a1a471a051a34132a0))).map Grid.toRows)
private def box27686_7_gram698_run0 : Option (Grid 12) := box27686_7_gram698_run0Rows.map Grid.ofRows
private theorem box27686_7_gram698_run0_eq : (box27686_7_gram696_right.bind (run row27686Orientation.signs 32 0x98b696a586a595a3a693a983987385739671a341a6217621632132a0a940974043a761a5917497a387a390a3a9839573a2732173a07376a25371a3414031a62132a0a490a94043a761a5a67597a375a390a370a38793a983a2732173a07363725371a341a62132a0a49090a3a983a2732173a073a34132a0a94061a5a273a07375a1a471a051a34132a0)) = box27686_7_gram698_run0 := by decide +kernel

private def box27686_7_gram698_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram698_run0.bind (run row27686Orientation.signs 32 0x98b696a586a595a3a693a983987385739671a341a6217621632132a0a940974043a761a5917497a387a390a3a9839573a2732173a07376a25371a3414031a62132a0a490a94043a761a5))).map Grid.toRows)
private def box27686_7_gram698_run32 : Option (Grid 12) := box27686_7_gram698_run32Rows.map Grid.ofRows
private theorem box27686_7_gram698_run32_eq : (box27686_7_gram698_run0.bind (run row27686Orientation.signs 32 0x98b696a586a595a3a693a983987385739671a341a6217621632132a0a940974043a761a5917497a387a390a3a9839573a2732173a07376a25371a3414031a62132a0a490a94043a761a5)) = box27686_7_gram698_run32 := by decide +kernel

private def box27686_7_gram698_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram698_run32.bind (run row27686Orientation.signs 5 0x98b696a586a595a3a693))).map Grid.toRows)
private def box27686_7_gram698_run64 : Option (Grid 12) := box27686_7_gram698_run64Rows.map Grid.ofRows
private theorem box27686_7_gram698_run64_eq : (box27686_7_gram698_run32.bind (run row27686Orientation.signs 5 0x98b696a586a595a3a693)) = box27686_7_gram698_run64 := by decide +kernel

private theorem box27686_7_gram698_run : box27686_7_gram696_right.bind (run row27686Orientation.signs 69 0x98b696a586a595a3a693a983987385739671a341a6217621632132a0a940974043a761a5917497a387a390a3a9839573a2732173a07376a25371a3414031a62132a0a490a94043a761a5a67597a375a390a370a38793a983a2732173a07363725371a341a62132a0a49090a3a983a2732173a073a34132a0a94061a5a273a07375a1a471a051a34132a0) = box27686_7_gram698_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x98b696a586a595a3a693a983987385739671a341a6217621632132a0a940974043a761a5917497a387a390a3a9839573a2732173a07376a25371a3414031a62132a0a490a94043a761a5a67597a375a390a370a38793a983a2732173a07363725371a341a62132a0a49090a3a983a2732173a073a34132a0a94061a5a273a07375a1a471a051a34132a0 box27686_7_gram698_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x98b696a586a595a3a693a983987385739671a341a6217621632132a0a940974043a761a5917497a387a390a3a9839573a2732173a07376a25371a3414031a62132a0a490a94043a761a5 box27686_7_gram698_run32_eq (box27686_7_gram698_run64_eq))

def box27686_7_gram698 : Tree 12 := .close 69 0x98b696a586a595a3a693a983987385739671a341a6217621632132a0a940974043a761a5917497a387a390a3a9839573a2732173a07376a25371a3414031a62132a0a490a94043a761a5a67597a375a390a370a38793a983a2732173a07363725371a341a62132a0a49090a3a983a2732173a073a34132a0a94061a5a273a07375a1a471a051a34132a0
private theorem box27686_7_gram698_checked : box27686_7_gram698.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram696_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram698_run (by decide +kernel)

def box27686_7_gram696 : Tree 12 := .split 19 0xa273984084a787938493984084939840974084a787a384938073a3414031327087a343717031 1 10 (146547105933030) box27686_7_gram697 box27686_7_gram698
private theorem box27686_7_gram696_checked : box27686_7_gram696.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram695_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram696_run box27686_7_gram696_left_eq box27686_7_gram696_right_eq box27686_7_gram697_checked box27686_7_gram698_checked

private def box27686_7_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram695_right.bind (run row27686Orientation.signs 21 0x984084a78793a27332a0984097408493a2738073403132a0984084a787a38493a2738073437175317031))).map Grid.toRows)
private def box27686_7_gram699_run0 : Option (Grid 12) := box27686_7_gram699_run0Rows.map Grid.ofRows
private theorem box27686_7_gram699_run0_eq : (box27686_7_gram695_right.bind (run row27686Orientation.signs 21 0x984084a78793a27332a0984097408493a2738073403132a0984084a787a38493a2738073437175317031)) = box27686_7_gram699_run0 := by decide +kernel

private theorem box27686_7_gram699_run : box27686_7_gram695_right.bind (run row27686Orientation.signs 21 0x984084a78793a27332a0984097408493a2738073403132a0984084a787a38493a2738073437175317031) = box27686_7_gram699_run0 :=
  box27686_7_gram699_run0_eq

private def box27686_7_gram699_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram699_run0 0 0 1 10 (146547105933030) false).map Grid.toRows)
private def box27686_7_gram699_left : Option (Grid 12) := box27686_7_gram699_leftRows.map Grid.ofRows
private theorem box27686_7_gram699_left_eq : splitChild? row27686Orientation.signs box27686_7_gram699_run0 0 0 1 10 (146547105933030) false = box27686_7_gram699_left := by decide +kernel

private def box27686_7_gram699_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram699_run0 0 0 1 10 (146547105933030) true).map Grid.toRows)
private def box27686_7_gram699_right : Option (Grid 12) := box27686_7_gram699_rightRows.map Grid.ofRows
private theorem box27686_7_gram699_right_eq : splitChild? row27686Orientation.signs box27686_7_gram699_run0 0 0 1 10 (146547105933030) true = box27686_7_gram699_right := by decide +kernel

private def box27686_7_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram699_left.bind (run row27686Orientation.signs 12 0x93a898a3a9839873a341a490a94087a3a983a073a471a341))).map Grid.toRows)
private def box27686_7_gram700_run0 : Option (Grid 12) := box27686_7_gram700_run0Rows.map Grid.ofRows
private theorem box27686_7_gram700_run0_eq : (box27686_7_gram699_left.bind (run row27686Orientation.signs 12 0x93a898a3a9839873a341a490a94087a3a983a073a471a341)) = box27686_7_gram700_run0 := by decide +kernel

private theorem box27686_7_gram700_run : box27686_7_gram699_left.bind (run row27686Orientation.signs 12 0x93a898a3a9839873a341a490a94087a3a983a073a471a341) = box27686_7_gram700_run0 :=
  box27686_7_gram700_run0_eq

def box27686_7_gram700 : Tree 12 := .close 12 0x93a898a3a9839873a341a490a94087a3a983a073a471a341
private theorem box27686_7_gram700_checked : box27686_7_gram700.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram699_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram700_run (by decide +kernel)

private def box27686_7_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram699_right.bind (run row27686Orientation.signs 32 0x98b696a586a595a3a9839873957385735371a341a621a490a940974043a761a5a675437597a387a375a390a370a38793a983a27321735371a34154314031a62198a032a0a490a940974043a761a5a67575a390a370a3a983a273217353714351a34132a0a273a07375a154a1a471a051a34132a0))).map Grid.toRows)
private def box27686_7_gram701_run0 : Option (Grid 12) := box27686_7_gram701_run0Rows.map Grid.ofRows
private theorem box27686_7_gram701_run0_eq : (box27686_7_gram699_right.bind (run row27686Orientation.signs 32 0x98b696a586a595a3a9839873957385735371a341a621a490a940974043a761a5a675437597a387a375a390a370a38793a983a27321735371a34154314031a62198a032a0a490a940974043a761a5a67575a390a370a3a983a273217353714351a34132a0a273a07375a154a1a471a051a34132a0)) = box27686_7_gram701_run0 := by decide +kernel

private def box27686_7_gram701_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram701_run0.bind (run row27686Orientation.signs 26 0x98b696a586a595a3a9839873957385735371a341a621a490a940974043a761a5a675437597a387a375a390a370a38793a983a273))).map Grid.toRows)
private def box27686_7_gram701_run32 : Option (Grid 12) := box27686_7_gram701_run32Rows.map Grid.ofRows
private theorem box27686_7_gram701_run32_eq : (box27686_7_gram701_run0.bind (run row27686Orientation.signs 26 0x98b696a586a595a3a9839873957385735371a341a621a490a940974043a761a5a675437597a387a375a390a370a38793a983a273)) = box27686_7_gram701_run32 := by decide +kernel

private theorem box27686_7_gram701_run : box27686_7_gram699_right.bind (run row27686Orientation.signs 58 0x98b696a586a595a3a9839873957385735371a341a621a490a940974043a761a5a675437597a387a375a390a370a38793a983a27321735371a34154314031a62198a032a0a490a940974043a761a5a67575a390a370a3a983a273217353714351a34132a0a273a07375a154a1a471a051a34132a0) = box27686_7_gram701_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x98b696a586a595a3a9839873957385735371a341a621a490a940974043a761a5a675437597a387a375a390a370a38793a983a27321735371a34154314031a62198a032a0a490a940974043a761a5a67575a390a370a3a983a273217353714351a34132a0a273a07375a154a1a471a051a34132a0 box27686_7_gram701_run0_eq (box27686_7_gram701_run32_eq)

def box27686_7_gram701 : Tree 12 := .close 58 0x98b696a586a595a3a9839873957385735371a341a621a490a940974043a761a5a675437597a387a375a390a370a38793a983a27321735371a34154314031a62198a032a0a490a940974043a761a5a67575a390a370a3a983a273217353714351a34132a0a273a07375a154a1a471a051a34132a0
private theorem box27686_7_gram701_checked : box27686_7_gram701.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram699_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram701_run (by decide +kernel)

def box27686_7_gram699 : Tree 12 := .split 21 0x984084a78793a27332a0984097408493a2738073403132a0984084a787a38493a2738073437175317031 1 10 (146547105933030) box27686_7_gram700 box27686_7_gram701
private theorem box27686_7_gram699_checked : box27686_7_gram699.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram695_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram699_run box27686_7_gram699_left_eq box27686_7_gram699_right_eq box27686_7_gram700_checked box27686_7_gram701_checked

def box27686_7_gram695 : Tree 12 := .split 7 0x98a3a341a940a073a471a051a341 3 7 (48448096960337) box27686_7_gram696 box27686_7_gram699
private theorem box27686_7_gram695_checked : box27686_7_gram695.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram691_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram695_run box27686_7_gram695_left_eq box27686_7_gram695_right_eq box27686_7_gram696_checked box27686_7_gram699_checked

def box27686_7_gram691 : Tree 12 := .split 12 0x97409741954191405041403143714351a941a47154717031 1 10 (134803401766387) box27686_7_gram692 box27686_7_gram695
private theorem box27686_7_gram691_checked : box27686_7_gram691.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram690_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram691_run box27686_7_gram691_left_eq box27686_7_gram691_right_eq box27686_7_gram692_checked box27686_7_gram695_checked

private def box27686_7_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram690_right.bind (run row27686Orientation.signs 7 0x9230954143a7a974a4715471a371))).map Grid.toRows)
private def box27686_7_gram702_run0 : Option (Grid 12) := box27686_7_gram702_run0Rows.map Grid.ofRows
private theorem box27686_7_gram702_run0_eq : (box27686_7_gram690_right.bind (run row27686Orientation.signs 7 0x9230954143a7a974a4715471a371)) = box27686_7_gram702_run0 := by decide +kernel

private theorem box27686_7_gram702_run : box27686_7_gram690_right.bind (run row27686Orientation.signs 7 0x9230954143a7a974a4715471a371) = box27686_7_gram702_run0 :=
  box27686_7_gram702_run0_eq

private def box27686_7_gram702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram702_run0 0 0 1 10 (134803401766387) false).map Grid.toRows)
private def box27686_7_gram702_left : Option (Grid 12) := box27686_7_gram702_leftRows.map Grid.ofRows
private theorem box27686_7_gram702_left_eq : splitChild? row27686Orientation.signs box27686_7_gram702_run0 0 0 1 10 (134803401766387) false = box27686_7_gram702_left := by decide +kernel

private def box27686_7_gram702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram702_run0 0 0 1 10 (134803401766387) true).map Grid.toRows)
private def box27686_7_gram702_right : Option (Grid 12) := box27686_7_gram702_rightRows.map Grid.ofRows
private theorem box27686_7_gram702_right_eq : splitChild? row27686Orientation.signs box27686_7_gram702_run0 0 0 1 10 (134803401766387) true = box27686_7_gram702_right := by decide +kernel

private theorem box27686_7_gram703_run : box27686_7_gram702_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram702_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram702_left

private def box27686_7_gram703_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram702_left 0 0 3 7 (48448096960337) false).map Grid.toRows)
private def box27686_7_gram703_left : Option (Grid 12) := box27686_7_gram703_leftRows.map Grid.ofRows
private theorem box27686_7_gram703_left_eq : splitChild? row27686Orientation.signs box27686_7_gram702_left 0 0 3 7 (48448096960337) false = box27686_7_gram703_left := by decide +kernel

private def box27686_7_gram703_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram702_left 0 0 3 7 (48448096960337) true).map Grid.toRows)
private def box27686_7_gram703_right : Option (Grid 12) := box27686_7_gram703_rightRows.map Grid.ofRows
private theorem box27686_7_gram703_right_eq : splitChild? row27686Orientation.signs box27686_7_gram702_left 0 0 3 7 (48448096960337) true = box27686_7_gram703_right := by decide +kernel

private def box27686_7_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram703_left.bind (run row27686Orientation.signs 3 0x914040314371))).map Grid.toRows)
private def box27686_7_gram704_run0 : Option (Grid 12) := box27686_7_gram704_run0Rows.map Grid.ofRows
private theorem box27686_7_gram704_run0_eq : (box27686_7_gram703_left.bind (run row27686Orientation.signs 3 0x914040314371)) = box27686_7_gram704_run0 := by decide +kernel

private theorem box27686_7_gram704_run : box27686_7_gram703_left.bind (run row27686Orientation.signs 3 0x914040314371) = box27686_7_gram704_run0 :=
  box27686_7_gram704_run0_eq

private def box27686_7_gram704_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram704_run0 0 0 1 7 (-76084880933175) false).map Grid.toRows)
private def box27686_7_gram704_left : Option (Grid 12) := box27686_7_gram704_leftRows.map Grid.ofRows
private theorem box27686_7_gram704_left_eq : splitChild? row27686Orientation.signs box27686_7_gram704_run0 0 0 1 7 (-76084880933175) false = box27686_7_gram704_left := by decide +kernel

private def box27686_7_gram704_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram704_run0 0 0 1 7 (-76084880933175) true).map Grid.toRows)
private def box27686_7_gram704_right : Option (Grid 12) := box27686_7_gram704_rightRows.map Grid.ofRows
private theorem box27686_7_gram704_right_eq : splitChild? row27686Orientation.signs box27686_7_gram704_run0 0 0 1 7 (-76084880933175) true = box27686_7_gram704_right := by decide +kernel

private def box27686_7_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram704_left.bind (run row27686Orientation.signs 21 0xa91090a4a094a0848493a9839873a073807380919871a3414031974087a39143a471a371437197417031))).map Grid.toRows)
private def box27686_7_gram705_run0 : Option (Grid 12) := box27686_7_gram705_run0Rows.map Grid.ofRows
private theorem box27686_7_gram705_run0_eq : (box27686_7_gram704_left.bind (run row27686Orientation.signs 21 0xa91090a4a094a0848493a9839873a073807380919871a3414031974087a39143a471a371437197417031)) = box27686_7_gram705_run0 := by decide +kernel

private theorem box27686_7_gram705_run : box27686_7_gram704_left.bind (run row27686Orientation.signs 21 0xa91090a4a094a0848493a9839873a073807380919871a3414031974087a39143a471a371437197417031) = box27686_7_gram705_run0 :=
  box27686_7_gram705_run0_eq

def box27686_7_gram705 : Tree 12 := .close 21 0xa91090a4a094a0848493a9839873a073807380919871a3414031974087a39143a471a371437197417031
private theorem box27686_7_gram705_checked : box27686_7_gram705.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram704_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram705_run (by decide +kernel)

private def box27686_7_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram704_right.bind (run row27686Orientation.signs 32 0xb182b1626152b2a852b6b265b2a3b573a2738273817387a1ba81b7818741a341b398b1989174b1939783817387a187419840b398b79498a3849381939873807384718741903184a0a490a94097409140917487a38493a983978352732173a073807398715371a34197314031327087a3914375a1a471a37143717031))).map Grid.toRows)
private def box27686_7_gram706_run0 : Option (Grid 12) := box27686_7_gram706_run0Rows.map Grid.ofRows
private theorem box27686_7_gram706_run0_eq : (box27686_7_gram704_right.bind (run row27686Orientation.signs 32 0xb182b1626152b2a852b6b265b2a3b573a2738273817387a1ba81b7818741a341b398b1989174b1939783817387a187419840b398b79498a3849381939873807384718741903184a0a490a94097409140917487a38493a983978352732173a073807398715371a34197314031327087a3914375a1a471a37143717031)) = box27686_7_gram706_run0 := by decide +kernel

private def box27686_7_gram706_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram706_run0.bind (run row27686Orientation.signs 30 0xb182b1626152b2a852b6b265b2a3b573a2738273817387a1ba81b7818741a341b398b1989174b1939783817387a187419840b398b79498a384938193))).map Grid.toRows)
private def box27686_7_gram706_run32 : Option (Grid 12) := box27686_7_gram706_run32Rows.map Grid.ofRows
private theorem box27686_7_gram706_run32_eq : (box27686_7_gram706_run0.bind (run row27686Orientation.signs 30 0xb182b1626152b2a852b6b265b2a3b573a2738273817387a1ba81b7818741a341b398b1989174b1939783817387a187419840b398b79498a384938193)) = box27686_7_gram706_run32 := by decide +kernel

private theorem box27686_7_gram706_run : box27686_7_gram704_right.bind (run row27686Orientation.signs 62 0xb182b1626152b2a852b6b265b2a3b573a2738273817387a1ba81b7818741a341b398b1989174b1939783817387a187419840b398b79498a3849381939873807384718741903184a0a490a94097409140917487a38493a983978352732173a073807398715371a34197314031327087a3914375a1a471a37143717031) = box27686_7_gram706_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0xb182b1626152b2a852b6b265b2a3b573a2738273817387a1ba81b7818741a341b398b1989174b1939783817387a187419840b398b79498a3849381939873807384718741903184a0a490a94097409140917487a38493a983978352732173a073807398715371a34197314031327087a3914375a1a471a37143717031 box27686_7_gram706_run0_eq (box27686_7_gram706_run32_eq)

def box27686_7_gram706 : Tree 12 := .close 62 0xb182b1626152b2a852b6b265b2a3b573a2738273817387a1ba81b7818741a341b398b1989174b1939783817387a187419840b398b79498a3849381939873807384718741903184a0a490a94097409140917487a38493a983978352732173a073807398715371a34197314031327087a3914375a1a471a37143717031
private theorem box27686_7_gram706_checked : box27686_7_gram706.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram704_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram706_run (by decide +kernel)

def box27686_7_gram704 : Tree 12 := .split 3 0x914040314371 1 7 (-76084880933175) box27686_7_gram705 box27686_7_gram706
private theorem box27686_7_gram704_checked : box27686_7_gram704.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram703_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram704_run box27686_7_gram704_left_eq box27686_7_gram704_right_eq box27686_7_gram705_checked box27686_7_gram706_checked

private def box27686_7_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram703_right.bind (run row27686Orientation.signs 4 0x9140403191434371))).map Grid.toRows)
private def box27686_7_gram707_run0 : Option (Grid 12) := box27686_7_gram707_run0Rows.map Grid.ofRows
private theorem box27686_7_gram707_run0_eq : (box27686_7_gram703_right.bind (run row27686Orientation.signs 4 0x9140403191434371)) = box27686_7_gram707_run0 := by decide +kernel

private theorem box27686_7_gram707_run : box27686_7_gram703_right.bind (run row27686Orientation.signs 4 0x9140403191434371) = box27686_7_gram707_run0 :=
  box27686_7_gram707_run0_eq

private def box27686_7_gram707_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram707_run0 0 0 1 7 (-76084880933175) false).map Grid.toRows)
private def box27686_7_gram707_left : Option (Grid 12) := box27686_7_gram707_leftRows.map Grid.ofRows
private theorem box27686_7_gram707_left_eq : splitChild? row27686Orientation.signs box27686_7_gram707_run0 0 0 1 7 (-76084880933175) false = box27686_7_gram707_left := by decide +kernel

private def box27686_7_gram707_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram707_run0 0 0 1 7 (-76084880933175) true).map Grid.toRows)
private def box27686_7_gram707_right : Option (Grid 12) := box27686_7_gram707_rightRows.map Grid.ofRows
private theorem box27686_7_gram707_right_eq : splitChild? row27686Orientation.signs box27686_7_gram707_run0 0 0 1 7 (-76084880933175) true = box27686_7_gram707_right := by decide +kernel

private def box27686_7_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram707_left.bind (run row27686Orientation.signs 24 0x10a991a490a4a094a084917497a3a4938493a983a07380739871a3414031a940974087a3a073a471a371437197417031))).map Grid.toRows)
private def box27686_7_gram708_run0 : Option (Grid 12) := box27686_7_gram708_run0Rows.map Grid.ofRows
private theorem box27686_7_gram708_run0_eq : (box27686_7_gram707_left.bind (run row27686Orientation.signs 24 0x10a991a490a4a094a084917497a3a4938493a983a07380739871a3414031a940974087a3a073a471a371437197417031)) = box27686_7_gram708_run0 := by decide +kernel

private theorem box27686_7_gram708_run : box27686_7_gram707_left.bind (run row27686Orientation.signs 24 0x10a991a490a4a094a084917497a3a4938493a983a07380739871a3414031a940974087a3a073a471a371437197417031) = box27686_7_gram708_run0 :=
  box27686_7_gram708_run0_eq

def box27686_7_gram708 : Tree 12 := .close 24 0x10a991a490a4a094a084917497a3a4938493a983a07380739871a3414031a940974087a3a073a471a371437197417031
private theorem box27686_7_gram708_checked : box27686_7_gram708.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram707_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram708_run (by decide +kernel)

private def box27686_7_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram707_right.bind (run row27686Orientation.signs 32 0xa094a084a983a073807387a1a091903184908190981084a7a487a387a0879174a9839783807387a18741903191748193978398738471874197409140843087a3849380739871a3414031974087a39143a471a371437197417031))).map Grid.toRows)
private def box27686_7_gram709_run0 : Option (Grid 12) := box27686_7_gram709_run0Rows.map Grid.ofRows
private theorem box27686_7_gram709_run0_eq : (box27686_7_gram707_right.bind (run row27686Orientation.signs 32 0xa094a084a983a073807387a1a091903184908190981084a7a487a387a0879174a9839783807387a18741903191748193978398738471874197409140843087a3849380739871a3414031974087a39143a471a371437197417031)) = box27686_7_gram709_run0 := by decide +kernel

private def box27686_7_gram709_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram709_run0.bind (run row27686Orientation.signs 13 0xa094a084a983a073807387a1a091903184908190981084a7a487))).map Grid.toRows)
private def box27686_7_gram709_run32 : Option (Grid 12) := box27686_7_gram709_run32Rows.map Grid.ofRows
private theorem box27686_7_gram709_run32_eq : (box27686_7_gram709_run0.bind (run row27686Orientation.signs 13 0xa094a084a983a073807387a1a091903184908190981084a7a487)) = box27686_7_gram709_run32 := by decide +kernel

private theorem box27686_7_gram709_run : box27686_7_gram707_right.bind (run row27686Orientation.signs 45 0xa094a084a983a073807387a1a091903184908190981084a7a487a387a0879174a9839783807387a18741903191748193978398738471874197409140843087a3849380739871a3414031974087a39143a471a371437197417031) = box27686_7_gram709_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0xa094a084a983a073807387a1a091903184908190981084a7a487a387a0879174a9839783807387a18741903191748193978398738471874197409140843087a3849380739871a3414031974087a39143a471a371437197417031 box27686_7_gram709_run0_eq (box27686_7_gram709_run32_eq)

def box27686_7_gram709 : Tree 12 := .close 45 0xa094a084a983a073807387a1a091903184908190981084a7a487a387a0879174a9839783807387a18741903191748193978398738471874197409140843087a3849380739871a3414031974087a39143a471a371437197417031
private theorem box27686_7_gram709_checked : box27686_7_gram709.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram707_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram709_run (by decide +kernel)

def box27686_7_gram707 : Tree 12 := .split 4 0x9140403191434371 1 7 (-76084880933175) box27686_7_gram708 box27686_7_gram709
private theorem box27686_7_gram707_checked : box27686_7_gram707.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram703_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram707_run box27686_7_gram707_left_eq box27686_7_gram707_right_eq box27686_7_gram708_checked box27686_7_gram709_checked

def box27686_7_gram703 : Tree 12 := .split 0 0x0 3 7 (48448096960337) box27686_7_gram704 box27686_7_gram707
private theorem box27686_7_gram703_checked : box27686_7_gram703.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram702_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram703_run box27686_7_gram703_left_eq box27686_7_gram703_right_eq box27686_7_gram704_checked box27686_7_gram707_checked

private theorem box27686_7_gram710_run : box27686_7_gram702_right.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram702_right :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram702_right

private def box27686_7_gram710_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram702_right 0 0 3 7 (48448096960337) false).map Grid.toRows)
private def box27686_7_gram710_left : Option (Grid 12) := box27686_7_gram710_leftRows.map Grid.ofRows
private theorem box27686_7_gram710_left_eq : splitChild? row27686Orientation.signs box27686_7_gram702_right 0 0 3 7 (48448096960337) false = box27686_7_gram710_left := by decide +kernel

private def box27686_7_gram710_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram702_right 0 0 3 7 (48448096960337) true).map Grid.toRows)
private def box27686_7_gram710_right : Option (Grid 12) := box27686_7_gram710_rightRows.map Grid.ofRows
private theorem box27686_7_gram710_right_eq : splitChild? row27686Orientation.signs box27686_7_gram702_right 0 0 3 7 (48448096960337) true = box27686_7_gram710_right := by decide +kernel

private theorem box27686_7_gram711_run : box27686_7_gram710_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram710_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram710_left

private def box27686_7_gram711_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram710_left 0 0 1 7 (-76084880933175) false).map Grid.toRows)
private def box27686_7_gram711_left : Option (Grid 12) := box27686_7_gram711_leftRows.map Grid.ofRows
private theorem box27686_7_gram711_left_eq : splitChild? row27686Orientation.signs box27686_7_gram710_left 0 0 1 7 (-76084880933175) false = box27686_7_gram711_left := by decide +kernel

private def box27686_7_gram711_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram710_left 0 0 1 7 (-76084880933175) true).map Grid.toRows)
private def box27686_7_gram711_right : Option (Grid 12) := box27686_7_gram711_rightRows.map Grid.ofRows
private theorem box27686_7_gram711_right_eq : splitChild? row27686Orientation.signs box27686_7_gram710_left 0 0 1 7 (-76084880933175) true = box27686_7_gram711_right := by decide +kernel

private def box27686_7_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram711_left.bind (run row27686Orientation.signs 23 0x984084938073a940984084a787a3a0738073765363725371a3414031327087a38493507375a1a471a37143717031))).map Grid.toRows)
private def box27686_7_gram712_run0 : Option (Grid 12) := box27686_7_gram712_run0Rows.map Grid.ofRows
private theorem box27686_7_gram712_run0_eq : (box27686_7_gram711_left.bind (run row27686Orientation.signs 23 0x984084938073a940984084a787a3a0738073765363725371a3414031327087a38493507375a1a471a37143717031)) = box27686_7_gram712_run0 := by decide +kernel

private theorem box27686_7_gram712_run : box27686_7_gram711_left.bind (run row27686Orientation.signs 23 0x984084938073a940984084a787a3a0738073765363725371a3414031327087a38493507375a1a471a37143717031) = box27686_7_gram712_run0 :=
  box27686_7_gram712_run0_eq

private def box27686_7_gram712_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram712_run0 0 0 1 10 (146547105933030) false).map Grid.toRows)
private def box27686_7_gram712_left : Option (Grid 12) := box27686_7_gram712_leftRows.map Grid.ofRows
private theorem box27686_7_gram712_left_eq : splitChild? row27686Orientation.signs box27686_7_gram712_run0 0 0 1 10 (146547105933030) false = box27686_7_gram712_left := by decide +kernel

private def box27686_7_gram712_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram712_run0 0 0 1 10 (146547105933030) true).map Grid.toRows)
private def box27686_7_gram712_right : Option (Grid 12) := box27686_7_gram712_rightRows.map Grid.ofRows
private theorem box27686_7_gram712_right_eq : splitChild? row27686Orientation.signs box27686_7_gram712_run0 0 0 1 10 (146547105933030) true = box27686_7_gram712_right := by decide +kernel

private def box27686_7_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram712_left.bind (run row27686Orientation.signs 12 0x93a898a3a341a940984084a787a380a3a983a471a371a051))).map Grid.toRows)
private def box27686_7_gram713_run0 : Option (Grid 12) := box27686_7_gram713_run0Rows.map Grid.ofRows
private theorem box27686_7_gram713_run0_eq : (box27686_7_gram712_left.bind (run row27686Orientation.signs 12 0x93a898a3a341a940984084a787a380a3a983a471a371a051)) = box27686_7_gram713_run0 := by decide +kernel

private theorem box27686_7_gram713_run : box27686_7_gram712_left.bind (run row27686Orientation.signs 12 0x93a898a3a341a940984084a787a380a3a983a471a371a051) = box27686_7_gram713_run0 :=
  box27686_7_gram713_run0_eq

def box27686_7_gram713 : Tree 12 := .close 12 0x93a898a3a341a940984084a787a380a3a983a471a371a051
private theorem box27686_7_gram713_checked : box27686_7_gram713.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram712_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram713_run (by decide +kernel)

private def box27686_7_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram712_right.bind (run row27686Orientation.signs 32 0x63a996b898b696756375987395629671957186217621a940974061a597a387a392a390a38193a983987382732173a65391437692967263525371a341403192a032a0a9409740914043a7a67597a387a392a390a3a983a2735273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_7_gram714_run0 : Option (Grid 12) := box27686_7_gram714_run0Rows.map Grid.ofRows
private theorem box27686_7_gram714_run0_eq : (box27686_7_gram712_right.bind (run row27686Orientation.signs 32 0x63a996b898b696756375987395629671957186217621a940974061a597a387a392a390a38193a983987382732173a65391437692967263525371a341403192a032a0a9409740914043a7a67597a387a392a390a3a983a2735273a07375a1a471a051a341)) = box27686_7_gram714_run0 := by decide +kernel

private def box27686_7_gram714_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram714_run0.bind (run row27686Orientation.signs 18 0x63a996b898b696756375987395629671957186217621a940974061a597a387a392a390a3))).map Grid.toRows)
private def box27686_7_gram714_run32 : Option (Grid 12) := box27686_7_gram714_run32Rows.map Grid.ofRows
private theorem box27686_7_gram714_run32_eq : (box27686_7_gram714_run0.bind (run row27686Orientation.signs 18 0x63a996b898b696756375987395629671957186217621a940974061a597a387a392a390a3)) = box27686_7_gram714_run32 := by decide +kernel

private theorem box27686_7_gram714_run : box27686_7_gram712_right.bind (run row27686Orientation.signs 50 0x63a996b898b696756375987395629671957186217621a940974061a597a387a392a390a38193a983987382732173a65391437692967263525371a341403192a032a0a9409740914043a7a67597a387a392a390a3a983a2735273a07375a1a471a051a341) = box27686_7_gram714_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x63a996b898b696756375987395629671957186217621a940974061a597a387a392a390a38193a983987382732173a65391437692967263525371a341403192a032a0a9409740914043a7a67597a387a392a390a3a983a2735273a07375a1a471a051a341 box27686_7_gram714_run0_eq (box27686_7_gram714_run32_eq)

def box27686_7_gram714 : Tree 12 := .close 50 0x63a996b898b696756375987395629671957186217621a940974061a597a387a392a390a38193a983987382732173a65391437692967263525371a341403192a032a0a9409740914043a7a67597a387a392a390a3a983a2735273a07375a1a471a051a341
private theorem box27686_7_gram714_checked : box27686_7_gram714.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram712_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram714_run (by decide +kernel)

def box27686_7_gram712 : Tree 12 := .split 23 0x984084938073a940984084a787a3a0738073765363725371a3414031327087a38493507375a1a471a37143717031 1 10 (146547105933030) box27686_7_gram713 box27686_7_gram714
private theorem box27686_7_gram712_checked : box27686_7_gram712.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram711_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram712_run box27686_7_gram712_left_eq box27686_7_gram712_right_eq box27686_7_gram713_checked box27686_7_gram714_checked

private def box27686_7_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram711_right.bind (run row27686Orientation.signs 32 0x976196b898b68621984086b984a798b6849380738732826186b998b69671862186b961a59671a621762161a576a2a62161a5a621984061a584938273a6536352973198409740914084a787a3a27352732173807363725371a34197314031327087a3914375a1a471a37143717031))).map Grid.toRows)
private def box27686_7_gram715_run0 : Option (Grid 12) := box27686_7_gram715_run0Rows.map Grid.ofRows
private theorem box27686_7_gram715_run0_eq : (box27686_7_gram711_right.bind (run row27686Orientation.signs 32 0x976196b898b68621984086b984a798b6849380738732826186b998b69671862186b961a59671a621762161a576a2a62161a5a621984061a584938273a6536352973198409740914084a787a3a27352732173807363725371a34197314031327087a3914375a1a471a37143717031)) = box27686_7_gram715_run0 := by decide +kernel

private def box27686_7_gram715_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram715_run0.bind (run row27686Orientation.signs 23 0x976196b898b68621984086b984a798b6849380738732826186b998b69671862186b961a59671a621762161a576a2))).map Grid.toRows)
private def box27686_7_gram715_run32 : Option (Grid 12) := box27686_7_gram715_run32Rows.map Grid.ofRows
private theorem box27686_7_gram715_run32_eq : (box27686_7_gram715_run0.bind (run row27686Orientation.signs 23 0x976196b898b68621984086b984a798b6849380738732826186b998b69671862186b961a59671a621762161a576a2)) = box27686_7_gram715_run32 := by decide +kernel

private theorem box27686_7_gram715_run : box27686_7_gram711_right.bind (run row27686Orientation.signs 55 0x976196b898b68621984086b984a798b6849380738732826186b998b69671862186b961a59671a621762161a576a2a62161a5a621984061a584938273a6536352973198409740914084a787a3a27352732173807363725371a34197314031327087a3914375a1a471a37143717031) = box27686_7_gram715_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x976196b898b68621984086b984a798b6849380738732826186b998b69671862186b961a59671a621762161a576a2a62161a5a621984061a584938273a6536352973198409740914084a787a3a27352732173807363725371a34197314031327087a3914375a1a471a37143717031 box27686_7_gram715_run0_eq (box27686_7_gram715_run32_eq)

def box27686_7_gram715 : Tree 12 := .close 55 0x976196b898b68621984086b984a798b6849380738732826186b998b69671862186b961a59671a621762161a576a2a62161a5a621984061a584938273a6536352973198409740914084a787a3a27352732173807363725371a34197314031327087a3914375a1a471a37143717031
private theorem box27686_7_gram715_checked : box27686_7_gram715.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram711_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram715_run (by decide +kernel)

def box27686_7_gram711 : Tree 12 := .split 0 0x0 1 7 (-76084880933175) box27686_7_gram712 box27686_7_gram715
private theorem box27686_7_gram711_checked : box27686_7_gram711.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram710_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram711_run box27686_7_gram711_left_eq box27686_7_gram711_right_eq box27686_7_gram712_checked box27686_7_gram715_checked

private theorem box27686_7_gram716_run : box27686_7_gram710_right.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram710_right :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram710_right

private def box27686_7_gram716_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram710_right 0 0 1 7 (-76084880933175) false).map Grid.toRows)
private def box27686_7_gram716_left : Option (Grid 12) := box27686_7_gram716_leftRows.map Grid.ofRows
private theorem box27686_7_gram716_left_eq : splitChild? row27686Orientation.signs box27686_7_gram710_right 0 0 1 7 (-76084880933175) false = box27686_7_gram716_left := by decide +kernel

private def box27686_7_gram716_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram710_right 0 0 1 7 (-76084880933175) true).map Grid.toRows)
private def box27686_7_gram716_right : Option (Grid 12) := box27686_7_gram716_rightRows.map Grid.ofRows
private theorem box27686_7_gram716_right_eq : splitChild? row27686Orientation.signs box27686_7_gram710_right 0 0 1 7 (-76084880933175) true = box27686_7_gram716_right := by decide +kernel

private def box27686_7_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram716_left.bind (run row27686Orientation.signs 27 0xa940984084a7879384939840974084a787a384938073765363725371a051a34140313270a073507375a1a471a3716371437197317031))).map Grid.toRows)
private def box27686_7_gram717_run0 : Option (Grid 12) := box27686_7_gram717_run0Rows.map Grid.ofRows
private theorem box27686_7_gram717_run0_eq : (box27686_7_gram716_left.bind (run row27686Orientation.signs 27 0xa940984084a7879384939840974084a787a384938073765363725371a051a34140313270a073507375a1a471a3716371437197317031)) = box27686_7_gram717_run0 := by decide +kernel

private theorem box27686_7_gram717_run : box27686_7_gram716_left.bind (run row27686Orientation.signs 27 0xa940984084a7879384939840974084a787a384938073765363725371a051a34140313270a073507375a1a471a3716371437197317031) = box27686_7_gram717_run0 :=
  box27686_7_gram717_run0_eq

private def box27686_7_gram717_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram717_run0 0 0 1 10 (146547105933030) false).map Grid.toRows)
private def box27686_7_gram717_left : Option (Grid 12) := box27686_7_gram717_leftRows.map Grid.ofRows
private theorem box27686_7_gram717_left_eq : splitChild? row27686Orientation.signs box27686_7_gram717_run0 0 0 1 10 (146547105933030) false = box27686_7_gram717_left := by decide +kernel

private def box27686_7_gram717_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram717_run0 0 0 1 10 (146547105933030) true).map Grid.toRows)
private def box27686_7_gram717_right : Option (Grid 12) := box27686_7_gram717_rightRows.map Grid.ofRows
private theorem box27686_7_gram717_right_eq : splitChild? row27686Orientation.signs box27686_7_gram717_run0 0 0 1 10 (146547105933030) true = box27686_7_gram717_right := by decide +kernel

private def box27686_7_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram717_left.bind (run row27686Orientation.signs 7 0xa09490a3a983a341a940a471a051))).map Grid.toRows)
private def box27686_7_gram718_run0 : Option (Grid 12) := box27686_7_gram718_run0Rows.map Grid.ofRows
private theorem box27686_7_gram718_run0_eq : (box27686_7_gram717_left.bind (run row27686Orientation.signs 7 0xa09490a3a983a341a940a471a051)) = box27686_7_gram718_run0 := by decide +kernel

private theorem box27686_7_gram718_run : box27686_7_gram717_left.bind (run row27686Orientation.signs 7 0xa09490a3a983a341a940a471a051) = box27686_7_gram718_run0 :=
  box27686_7_gram718_run0_eq

def box27686_7_gram718 : Tree 12 := .close 7 0xa09490a3a983a341a940a471a051
private theorem box27686_7_gram718_checked : box27686_7_gram718.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram717_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram718_run (by decide +kernel)

private def box27686_7_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram717_right.bind (run row27686Orientation.signs 32 0x608280726072768160818261862186b961a598a387a396a38193a9839873827321738073a6539143967263525371a34192a032a0a94043a7a67597a387a390a3a983a2735273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_7_gram719_run0 : Option (Grid 12) := box27686_7_gram719_run0Rows.map Grid.ofRows
private theorem box27686_7_gram719_run0_eq : (box27686_7_gram717_right.bind (run row27686Orientation.signs 32 0x608280726072768160818261862186b961a598a387a396a38193a9839873827321738073a6539143967263525371a34192a032a0a94043a7a67597a387a390a3a983a2735273a07375a1a471a051a341)) = box27686_7_gram719_run0 := by decide +kernel

private def box27686_7_gram719_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram719_run0.bind (run row27686Orientation.signs 8 0x608280726072768160818261862186b9))).map Grid.toRows)
private def box27686_7_gram719_run32 : Option (Grid 12) := box27686_7_gram719_run32Rows.map Grid.ofRows
private theorem box27686_7_gram719_run32_eq : (box27686_7_gram719_run0.bind (run row27686Orientation.signs 8 0x608280726072768160818261862186b9)) = box27686_7_gram719_run32 := by decide +kernel

private theorem box27686_7_gram719_run : box27686_7_gram717_right.bind (run row27686Orientation.signs 40 0x608280726072768160818261862186b961a598a387a396a38193a9839873827321738073a6539143967263525371a34192a032a0a94043a7a67597a387a390a3a983a2735273a07375a1a471a051a341) = box27686_7_gram719_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x608280726072768160818261862186b961a598a387a396a38193a9839873827321738073a6539143967263525371a34192a032a0a94043a7a67597a387a390a3a983a2735273a07375a1a471a051a341 box27686_7_gram719_run0_eq (box27686_7_gram719_run32_eq)

def box27686_7_gram719 : Tree 12 := .close 40 0x608280726072768160818261862186b961a598a387a396a38193a9839873827321738073a6539143967263525371a34192a032a0a94043a7a67597a387a390a3a983a2735273a07375a1a471a051a341
private theorem box27686_7_gram719_checked : box27686_7_gram719.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram717_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram719_run (by decide +kernel)

def box27686_7_gram717 : Tree 12 := .split 27 0xa940984084a7879384939840974084a787a384938073765363725371a051a34140313270a073507375a1a471a3716371437197317031 1 10 (146547105933030) box27686_7_gram718 box27686_7_gram719
private theorem box27686_7_gram717_checked : box27686_7_gram717.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram716_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram717_run box27686_7_gram717_left_eq box27686_7_gram717_right_eq box27686_7_gram718_checked box27686_7_gram719_checked

private def box27686_7_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram716_right.bind (run row27686Orientation.signs 12 0x9740a07363729741a341403132709143a072a47143717031))).map Grid.toRows)
private def box27686_7_gram720_run0 : Option (Grid 12) := box27686_7_gram720_run0Rows.map Grid.ofRows
private theorem box27686_7_gram720_run0_eq : (box27686_7_gram716_right.bind (run row27686Orientation.signs 12 0x9740a07363729741a341403132709143a072a47143717031)) = box27686_7_gram720_run0 := by decide +kernel

private theorem box27686_7_gram720_run : box27686_7_gram716_right.bind (run row27686Orientation.signs 12 0x9740a07363729741a341403132709143a072a47143717031) = box27686_7_gram720_run0 :=
  box27686_7_gram720_run0_eq

private def box27686_7_gram720_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram720_run0 0 0 1 10 (146547105933030) false).map Grid.toRows)
private def box27686_7_gram720_left : Option (Grid 12) := box27686_7_gram720_leftRows.map Grid.ofRows
private theorem box27686_7_gram720_left_eq : splitChild? row27686Orientation.signs box27686_7_gram720_run0 0 0 1 10 (146547105933030) false = box27686_7_gram720_left := by decide +kernel

private def box27686_7_gram720_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram720_run0 0 0 1 10 (146547105933030) true).map Grid.toRows)
private def box27686_7_gram720_right : Option (Grid 12) := box27686_7_gram720_rightRows.map Grid.ofRows
private theorem box27686_7_gram720_right_eq : splitChild? row27686Orientation.signs box27686_7_gram720_run0 0 0 1 10 (146547105933030) true = box27686_7_gram720_right := by decide +kernel

private def box27686_7_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram720_left.bind (run row27686Orientation.signs 22 0x52b6b2a3b573b79292a0b398b79498a392a3a9839873a2735273a341a940984084a787a380a375a1a471a371))).map Grid.toRows)
private def box27686_7_gram721_run0 : Option (Grid 12) := box27686_7_gram721_run0Rows.map Grid.ofRows
private theorem box27686_7_gram721_run0_eq : (box27686_7_gram720_left.bind (run row27686Orientation.signs 22 0x52b6b2a3b573b79292a0b398b79498a392a3a9839873a2735273a341a940984084a787a380a375a1a471a371)) = box27686_7_gram721_run0 := by decide +kernel

private theorem box27686_7_gram721_run : box27686_7_gram720_left.bind (run row27686Orientation.signs 22 0x52b6b2a3b573b79292a0b398b79498a392a3a9839873a2735273a341a940984084a787a380a375a1a471a371) = box27686_7_gram721_run0 :=
  box27686_7_gram721_run0_eq

def box27686_7_gram721 : Tree 12 := .close 22 0x52b6b2a3b573b79292a0b398b79498a392a3a9839873a2735273a341a940984084a787a380a375a1a471a371
private theorem box27686_7_gram721_checked : box27686_7_gram721.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram720_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram721_run (by decide +kernel)

private def box27686_7_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram720_right.bind (run row27686Orientation.signs 32 0xa283a273a382826132a086b996a561a58193a9839873827396719571a621a94098409740914084a761a587a380a3a2732173a65376539143904363525371a341403132a043a7a2735273a07375a1a471a341))).map Grid.toRows)
private def box27686_7_gram722_run0 : Option (Grid 12) := box27686_7_gram722_run0Rows.map Grid.ofRows
private theorem box27686_7_gram722_run0_eq : (box27686_7_gram720_right.bind (run row27686Orientation.signs 32 0xa283a273a382826132a086b996a561a58193a9839873827396719571a621a94098409740914084a761a587a380a3a2732173a65376539143904363525371a341403132a043a7a2735273a07375a1a471a341)) = box27686_7_gram722_run0 := by decide +kernel

private def box27686_7_gram722_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram722_run0.bind (run row27686Orientation.signs 9 0xa283a273a382826132a086b996a561a58193))).map Grid.toRows)
private def box27686_7_gram722_run32 : Option (Grid 12) := box27686_7_gram722_run32Rows.map Grid.ofRows
private theorem box27686_7_gram722_run32_eq : (box27686_7_gram722_run0.bind (run row27686Orientation.signs 9 0xa283a273a382826132a086b996a561a58193)) = box27686_7_gram722_run32 := by decide +kernel

private theorem box27686_7_gram722_run : box27686_7_gram720_right.bind (run row27686Orientation.signs 41 0xa283a273a382826132a086b996a561a58193a9839873827396719571a621a94098409740914084a761a587a380a3a2732173a65376539143904363525371a341403132a043a7a2735273a07375a1a471a341) = box27686_7_gram722_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xa283a273a382826132a086b996a561a58193a9839873827396719571a621a94098409740914084a761a587a380a3a2732173a65376539143904363525371a341403132a043a7a2735273a07375a1a471a341 box27686_7_gram722_run0_eq (box27686_7_gram722_run32_eq)

def box27686_7_gram722 : Tree 12 := .close 41 0xa283a273a382826132a086b996a561a58193a9839873827396719571a621a94098409740914084a761a587a380a3a2732173a65376539143904363525371a341403132a043a7a2735273a07375a1a471a341
private theorem box27686_7_gram722_checked : box27686_7_gram722.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram720_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram722_run (by decide +kernel)

def box27686_7_gram720 : Tree 12 := .split 12 0x9740a07363729741a341403132709143a072a47143717031 1 10 (146547105933030) box27686_7_gram721 box27686_7_gram722
private theorem box27686_7_gram720_checked : box27686_7_gram720.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram716_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram720_run box27686_7_gram720_left_eq box27686_7_gram720_right_eq box27686_7_gram721_checked box27686_7_gram722_checked

def box27686_7_gram716 : Tree 12 := .split 0 0x0 1 7 (-76084880933175) box27686_7_gram717 box27686_7_gram720
private theorem box27686_7_gram716_checked : box27686_7_gram716.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram710_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram716_run box27686_7_gram716_left_eq box27686_7_gram716_right_eq box27686_7_gram717_checked box27686_7_gram720_checked

def box27686_7_gram710 : Tree 12 := .split 0 0x0 3 7 (48448096960337) box27686_7_gram711 box27686_7_gram716
private theorem box27686_7_gram710_checked : box27686_7_gram710.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram702_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram710_run box27686_7_gram710_left_eq box27686_7_gram710_right_eq box27686_7_gram711_checked box27686_7_gram716_checked

def box27686_7_gram702 : Tree 12 := .split 7 0x9230954143a7a974a4715471a371 1 10 (134803401766387) box27686_7_gram703 box27686_7_gram710
private theorem box27686_7_gram702_checked : box27686_7_gram702.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram690_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram702_run box27686_7_gram702_left_eq box27686_7_gram702_right_eq box27686_7_gram703_checked box27686_7_gram710_checked

def box27686_7_gram690 : Tree 12 := .split 0 0x0 1 7 (-87828585099818) box27686_7_gram691 box27686_7_gram702
theorem box27686_7_gram690_checked : box27686_7_gram690.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram648_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram690_run box27686_7_gram690_left_eq box27686_7_gram690_right_eq box27686_7_gram691_checked box27686_7_gram702_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
