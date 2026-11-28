module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram1146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1145_left.bind (run row27686Orientation.signs 2 0x87a175a1))).map Grid.toRows)
private def box27686_23_gram1146_run0 : Option (Grid 12) := box27686_23_gram1146_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1146_run0_eq : (box27686_23_gram1145_left.bind (run row27686Orientation.signs 2 0x87a175a1)) = box27686_23_gram1146_run0 := by decide +kernel

private theorem box27686_23_gram1146_run : box27686_23_gram1145_left.bind (run row27686Orientation.signs 2 0x87a175a1) = box27686_23_gram1146_run0 :=
  box27686_23_gram1146_run0_eq

private def box27686_23_gram1146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1146_run0 0 0 3 7 (101695526944653) false).map Grid.toRows)
private def box27686_23_gram1146_left : Option (Grid 12) := box27686_23_gram1146_leftRows.map Grid.ofRows
private theorem box27686_23_gram1146_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1146_run0 0 0 3 7 (101695526944653) false = box27686_23_gram1146_left := by decide +kernel

private def box27686_23_gram1146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1146_run0 0 0 3 7 (101695526944653) true).map Grid.toRows)
private def box27686_23_gram1146_right : Option (Grid 12) := box27686_23_gram1146_rightRows.map Grid.ofRows
private theorem box27686_23_gram1146_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1146_run0 0 0 3 7 (101695526944653) true = box27686_23_gram1146_right := by decide +kernel

private def box27686_23_gram1147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1146_left.bind (run row27686Orientation.signs 17 0x80736372708140819183847381737653637287a18490327098309180817380737031))).map Grid.toRows)
private def box27686_23_gram1147_run0 : Option (Grid 12) := box27686_23_gram1147_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1147_run0_eq : (box27686_23_gram1146_left.bind (run row27686Orientation.signs 17 0x80736372708140819183847381737653637287a18490327098309180817380737031)) = box27686_23_gram1147_run0 := by decide +kernel

private theorem box27686_23_gram1147_run : box27686_23_gram1146_left.bind (run row27686Orientation.signs 17 0x80736372708140819183847381737653637287a18490327098309180817380737031) = box27686_23_gram1147_run0 :=
  box27686_23_gram1147_run0_eq

private def box27686_23_gram1147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1147_run0 0 0 1 7 (-37428029159915) false).map Grid.toRows)
private def box27686_23_gram1147_left : Option (Grid 12) := box27686_23_gram1147_leftRows.map Grid.ofRows
private theorem box27686_23_gram1147_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1147_run0 0 0 1 7 (-37428029159915) false = box27686_23_gram1147_left := by decide +kernel

private def box27686_23_gram1147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1147_run0 0 0 1 7 (-37428029159915) true).map Grid.toRows)
private def box27686_23_gram1147_right : Option (Grid 12) := box27686_23_gram1147_rightRows.map Grid.ofRows
private theorem box27686_23_gram1147_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1147_run0 0 0 1 7 (-37428029159915) true = box27686_23_gram1147_right := by decide +kernel

private def box27686_23_gram1148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1147_left.bind (run row27686Orientation.signs 16 0x81748493817387a143919174817497839183817387a184a19871a47197418490))).map Grid.toRows)
private def box27686_23_gram1148_run0 : Option (Grid 12) := box27686_23_gram1148_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1148_run0_eq : (box27686_23_gram1147_left.bind (run row27686Orientation.signs 16 0x81748493817387a143919174817497839183817387a184a19871a47197418490)) = box27686_23_gram1148_run0 := by decide +kernel

private theorem box27686_23_gram1148_run : box27686_23_gram1147_left.bind (run row27686Orientation.signs 16 0x81748493817387a143919174817497839183817387a184a19871a47197418490) = box27686_23_gram1148_run0 :=
  box27686_23_gram1148_run0_eq

def box27686_23_gram1148 : Tree 12 := .close 16 0x81748493817387a143919174817497839183817387a184a19871a47197418490
private theorem box27686_23_gram1148_checked : box27686_23_gram1148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1147_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1148_run (by decide +kernel)

private def box27686_23_gram1149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1147_right.bind (run row27686Orientation.signs 32 0x408190318490608791838173765353717541983190316370765387a184a14081547163703270b3a89183817380737653607287a175a184a1a471a371537175417031))).map Grid.toRows)
private def box27686_23_gram1149_run0 : Option (Grid 12) := box27686_23_gram1149_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1149_run0_eq : (box27686_23_gram1147_right.bind (run row27686Orientation.signs 32 0x408190318490608791838173765353717541983190316370765387a184a14081547163703270b3a89183817380737653607287a175a184a1a471a371537175417031)) = box27686_23_gram1149_run0 := by decide +kernel

private def box27686_23_gram1149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1149_run0.bind (run row27686Orientation.signs 1 0x4081))).map Grid.toRows)
private def box27686_23_gram1149_run32 : Option (Grid 12) := box27686_23_gram1149_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1149_run32_eq : (box27686_23_gram1149_run0.bind (run row27686Orientation.signs 1 0x4081)) = box27686_23_gram1149_run32 := by decide +kernel

private theorem box27686_23_gram1149_run : box27686_23_gram1147_right.bind (run row27686Orientation.signs 33 0x408190318490608791838173765353717541983190316370765387a184a14081547163703270b3a89183817380737653607287a175a184a1a471a371537175417031) = box27686_23_gram1149_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x408190318490608791838173765353717541983190316370765387a184a14081547163703270b3a89183817380737653607287a175a184a1a471a371537175417031 box27686_23_gram1149_run0_eq (box27686_23_gram1149_run32_eq)

private def box27686_23_gram1149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1149_run32 0 0 1 10 (37428029159914) false).map Grid.toRows)
private def box27686_23_gram1149_left : Option (Grid 12) := box27686_23_gram1149_leftRows.map Grid.ofRows
private theorem box27686_23_gram1149_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1149_run32 0 0 1 10 (37428029159914) false = box27686_23_gram1149_left := by decide +kernel

private def box27686_23_gram1149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1149_run32 0 0 1 10 (37428029159914) true).map Grid.toRows)
private def box27686_23_gram1149_right : Option (Grid 12) := box27686_23_gram1149_rightRows.map Grid.ofRows
private theorem box27686_23_gram1149_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1149_run32 0 0 1 10 (37428029159914) true = box27686_23_gram1149_right := by decide +kernel

private def box27686_23_gram1150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1149_left.bind (run row27686Orientation.signs 32 0x86b996b898b698409640864096b8608764a58073a6537653607287a184a1708140815371a4517541983190318490637098408640608764a5918381738073a653765387a175a184a154a153a1a471a371a4516370))).map Grid.toRows)
private def box27686_23_gram1150_run0 : Option (Grid 12) := box27686_23_gram1150_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1150_run0_eq : (box27686_23_gram1149_left.bind (run row27686Orientation.signs 32 0x86b996b898b698409640864096b8608764a58073a6537653607287a184a1708140815371a4517541983190318490637098408640608764a5918381738073a653765387a175a184a154a153a1a471a371a4516370)) = box27686_23_gram1150_run0 := by decide +kernel

private def box27686_23_gram1150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1150_run0.bind (run row27686Orientation.signs 10 0x86b996b898b698409640864096b8608764a58073))).map Grid.toRows)
private def box27686_23_gram1150_run32 : Option (Grid 12) := box27686_23_gram1150_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1150_run32_eq : (box27686_23_gram1150_run0.bind (run row27686Orientation.signs 10 0x86b996b898b698409640864096b8608764a58073)) = box27686_23_gram1150_run32 := by decide +kernel

private theorem box27686_23_gram1150_run : box27686_23_gram1149_left.bind (run row27686Orientation.signs 42 0x86b996b898b698409640864096b8608764a58073a6537653607287a184a1708140815371a4517541983190318490637098408640608764a5918381738073a653765387a175a184a154a153a1a471a371a4516370) = box27686_23_gram1150_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x86b996b898b698409640864096b8608764a58073a6537653607287a184a1708140815371a4517541983190318490637098408640608764a5918381738073a653765387a175a184a154a153a1a471a371a4516370 box27686_23_gram1150_run0_eq (box27686_23_gram1150_run32_eq)

def box27686_23_gram1150 : Tree 12 := .close 42 0x86b996b898b698409640864096b8608764a58073a6537653607287a184a1708140815371a4517541983190318490637098408640608764a5918381738073a653765387a175a184a154a153a1a471a371a4516370
private theorem box27686_23_gram1150_checked : box27686_23_gram1150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1149_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1150_run (by decide +kernel)

private def box27686_23_gram1151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1149_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b28552a12130328782b6b285b25382b6b586b2538640b5866490864096b86487608776328490864063876087763287a185a163a84081a6719831903163708640608764a5918385738273817361738073a653763287a184a18490637063876087527376534081a671857154716371537163708640608764a5617581738073a653765387a175a184a1a471a3716370))).map Grid.toRows)
private def box27686_23_gram1151_run0 : Option (Grid 12) := box27686_23_gram1151_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1151_run0_eq : (box27686_23_gram1149_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b28552a12130328782b6b285b25382b6b586b2538640b5866490864096b86487608776328490864063876087763287a185a163a84081a6719831903163708640608764a5918385738273817361738073a653763287a184a18490637063876087527376534081a671857154716371537163708640608764a5617581738073a653765387a175a184a1a471a3716370)) = box27686_23_gram1151_run0 := by decide +kernel

private def box27686_23_gram1151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1151_run0.bind (run row27686Orientation.signs 32 0x31203287218782b6b28552a12130328782b6b285b25382b6b586b2538640b5866490864096b86487608776328490864063876087763287a185a163a84081a6719831903163708640608764a591838573827381736173))).map Grid.toRows)
private def box27686_23_gram1151_run32 : Option (Grid 12) := box27686_23_gram1151_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1151_run32_eq : (box27686_23_gram1151_run0.bind (run row27686Orientation.signs 32 0x31203287218782b6b28552a12130328782b6b285b25382b6b586b2538640b5866490864096b86487608776328490864063876087763287a185a163a84081a6719831903163708640608764a591838573827381736173)) = box27686_23_gram1151_run32 := by decide +kernel

private def box27686_23_gram1151_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1151_run32.bind (run row27686Orientation.signs 11 0x31203287218782b6b28552a12130328782b6b285b253))).map Grid.toRows)
private def box27686_23_gram1151_run64 : Option (Grid 12) := box27686_23_gram1151_run64Rows.map Grid.ofRows
private theorem box27686_23_gram1151_run64_eq : (box27686_23_gram1151_run32.bind (run row27686Orientation.signs 11 0x31203287218782b6b28552a12130328782b6b285b253)) = box27686_23_gram1151_run64 := by decide +kernel

private theorem box27686_23_gram1151_run : box27686_23_gram1149_right.bind (run row27686Orientation.signs 75 0x31203287218782b6b28552a12130328782b6b285b25382b6b586b2538640b5866490864096b86487608776328490864063876087763287a185a163a84081a6719831903163708640608764a5918385738273817361738073a653763287a184a18490637063876087527376534081a671857154716371537163708640608764a5617581738073a653765387a175a184a1a471a3716370) = box27686_23_gram1151_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x31203287218782b6b28552a12130328782b6b285b25382b6b586b2538640b5866490864096b86487608776328490864063876087763287a185a163a84081a6719831903163708640608764a5918385738273817361738073a653763287a184a18490637063876087527376534081a671857154716371537163708640608764a5617581738073a653765387a175a184a1a471a3716370 box27686_23_gram1151_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x31203287218782b6b28552a12130328782b6b285b25382b6b586b2538640b5866490864096b86487608776328490864063876087763287a185a163a84081a6719831903163708640608764a591838573827381736173 box27686_23_gram1151_run32_eq (box27686_23_gram1151_run64_eq))

def box27686_23_gram1151 : Tree 12 := .close 75 0x31203287218782b6b28552a12130328782b6b285b25382b6b586b2538640b5866490864096b86487608776328490864063876087763287a185a163a84081a6719831903163708640608764a5918385738273817361738073a653763287a184a18490637063876087527376534081a671857154716371537163708640608764a5617581738073a653765387a175a184a1a471a3716370
private theorem box27686_23_gram1151_checked : box27686_23_gram1151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1149_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1151_run (by decide +kernel)

def box27686_23_gram1149 : Tree 12 := .split 33 0x408190318490608791838173765353717541983190316370765387a184a14081547163703270b3a89183817380737653607287a175a184a1a471a371537175417031 1 10 (37428029159914) box27686_23_gram1150 box27686_23_gram1151
private theorem box27686_23_gram1149_checked : box27686_23_gram1149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1147_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1149_run box27686_23_gram1149_left_eq box27686_23_gram1149_right_eq box27686_23_gram1150_checked box27686_23_gram1151_checked

def box27686_23_gram1147 : Tree 12 := .split 17 0x80736372708140819183847381737653637287a18490327098309180817380737031 1 7 (-37428029159915) box27686_23_gram1148 box27686_23_gram1149
private theorem box27686_23_gram1147_checked : box27686_23_gram1147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1146_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1147_run box27686_23_gram1147_left_eq box27686_23_gram1147_right_eq box27686_23_gram1148_checked box27686_23_gram1149_checked

private def box27686_23_gram1152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1146_right.bind (run row27686Orientation.signs 14 0xb193b183b39898319031b7839183817387a198309173817380737031))).map Grid.toRows)
private def box27686_23_gram1152_run0 : Option (Grid 12) := box27686_23_gram1152_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1152_run0_eq : (box27686_23_gram1146_right.bind (run row27686Orientation.signs 14 0xb193b183b39898319031b7839183817387a198309173817380737031)) = box27686_23_gram1152_run0 := by decide +kernel

private theorem box27686_23_gram1152_run : box27686_23_gram1146_right.bind (run row27686Orientation.signs 14 0xb193b183b39898319031b7839183817387a198309173817380737031) = box27686_23_gram1152_run0 :=
  box27686_23_gram1152_run0_eq

private def box27686_23_gram1152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1152_run0 0 0 1 7 (-37428029159915) false).map Grid.toRows)
private def box27686_23_gram1152_left : Option (Grid 12) := box27686_23_gram1152_leftRows.map Grid.ofRows
private theorem box27686_23_gram1152_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1152_run0 0 0 1 7 (-37428029159915) false = box27686_23_gram1152_left := by decide +kernel

private def box27686_23_gram1152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1152_run0 0 0 1 7 (-37428029159915) true).map Grid.toRows)
private def box27686_23_gram1152_right : Option (Grid 12) := box27686_23_gram1152_rightRows.map Grid.ofRows
private theorem box27686_23_gram1152_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1152_run0 0 0 1 7 (-37428029159915) true = box27686_23_gram1152_right := by decide +kernel

private def box27686_23_gram1153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1152_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490))).map Grid.toRows)
private def box27686_23_gram1153_run0 : Option (Grid 12) := box27686_23_gram1153_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1153_run0_eq : (box27686_23_gram1152_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490)) = box27686_23_gram1153_run0 := by decide +kernel

private theorem box27686_23_gram1153_run : box27686_23_gram1152_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490) = box27686_23_gram1153_run0 :=
  box27686_23_gram1153_run0_eq

def box27686_23_gram1153 : Tree 12 := .close 6 0x8174817387a184a1a4718490
private theorem box27686_23_gram1153_checked : box27686_23_gram1153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1152_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1153_run (by decide +kernel)

private def box27686_23_gram1154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1152_right.bind (run row27686Orientation.signs 24 0x98b0b0988073b072b2a1b781a2719831b1a92173ba81ba71a9713270b197a9839783817387a1b7817081a37197317031))).map Grid.toRows)
private def box27686_23_gram1154_run0 : Option (Grid 12) := box27686_23_gram1154_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1154_run0_eq : (box27686_23_gram1152_right.bind (run row27686Orientation.signs 24 0x98b0b0988073b072b2a1b781a2719831b1a92173ba81ba71a9713270b197a9839783817387a1b7817081a37197317031)) = box27686_23_gram1154_run0 := by decide +kernel

private theorem box27686_23_gram1154_run : box27686_23_gram1152_right.bind (run row27686Orientation.signs 24 0x98b0b0988073b072b2a1b781a2719831b1a92173ba81ba71a9713270b197a9839783817387a1b7817081a37197317031) = box27686_23_gram1154_run0 :=
  box27686_23_gram1154_run0_eq

def box27686_23_gram1154 : Tree 12 := .close 24 0x98b0b0988073b072b2a1b781a2719831b1a92173ba81ba71a9713270b197a9839783817387a1b7817081a37197317031
private theorem box27686_23_gram1154_checked : box27686_23_gram1154.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1152_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1154_run (by decide +kernel)

def box27686_23_gram1152 : Tree 12 := .split 14 0xb193b183b39898319031b7839183817387a198309173817380737031 1 7 (-37428029159915) box27686_23_gram1153 box27686_23_gram1154
private theorem box27686_23_gram1152_checked : box27686_23_gram1152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1146_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1152_run box27686_23_gram1152_left_eq box27686_23_gram1152_right_eq box27686_23_gram1153_checked box27686_23_gram1154_checked

def box27686_23_gram1146 : Tree 12 := .split 2 0x87a175a1 3 7 (101695526944653) box27686_23_gram1147 box27686_23_gram1152
theorem box27686_23_gram1146_checked : box27686_23_gram1146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1145_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1146_run box27686_23_gram1146_left_eq box27686_23_gram1146_right_eq box27686_23_gram1147_checked box27686_23_gram1152_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
