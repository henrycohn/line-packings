module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram1608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1592_right.bind (run row27686Orientation.signs 2 0x403187a3))).map Grid.toRows)
private def box27686_25_gram1608_run0 : Option (Grid 12) := box27686_25_gram1608_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1608_run0_eq : (box27686_25_gram1592_right.bind (run row27686Orientation.signs 2 0x403187a3)) = box27686_25_gram1608_run0 := by decide +kernel

private theorem box27686_25_gram1608_run : box27686_25_gram1592_right.bind (run row27686Orientation.signs 2 0x403187a3) = box27686_25_gram1608_run0 :=
  box27686_25_gram1608_run0_eq

private def box27686_25_gram1608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1608_run0 0 0 1 7 (-106521794291262) false).map Grid.toRows)
private def box27686_25_gram1608_left : Option (Grid 12) := box27686_25_gram1608_leftRows.map Grid.ofRows
private theorem box27686_25_gram1608_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1608_run0 0 0 1 7 (-106521794291262) false = box27686_25_gram1608_left := by decide +kernel

private def box27686_25_gram1608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1608_run0 0 0 1 7 (-106521794291262) true).map Grid.toRows)
private def box27686_25_gram1608_right : Option (Grid 12) := box27686_25_gram1608_rightRows.map Grid.ofRows
private theorem box27686_25_gram1608_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1608_run0 0 0 1 7 (-106521794291262) true = box27686_25_gram1608_right := by decide +kernel

private def box27686_25_gram1609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1608_left.bind (run row27686Orientation.signs 29 0x9173907353717051543150313270a9409840974084a787a375a384935371a3414031984084a784938073507375a1a47163714371327175317031))).map Grid.toRows)
private def box27686_25_gram1609_run0 : Option (Grid 12) := box27686_25_gram1609_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1609_run0_eq : (box27686_25_gram1608_left.bind (run row27686Orientation.signs 29 0x9173907353717051543150313270a9409840974084a787a375a384935371a3414031984084a784938073507375a1a47163714371327175317031)) = box27686_25_gram1609_run0 := by decide +kernel

private theorem box27686_25_gram1609_run : box27686_25_gram1608_left.bind (run row27686Orientation.signs 29 0x9173907353717051543150313270a9409840974084a787a375a384935371a3414031984084a784938073507375a1a47163714371327175317031) = box27686_25_gram1609_run0 :=
  box27686_25_gram1609_run0_eq

private def box27686_25_gram1609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1609_run0 0 0 1 10 (151885685685651) false).map Grid.toRows)
private def box27686_25_gram1609_left : Option (Grid 12) := box27686_25_gram1609_leftRows.map Grid.ofRows
private theorem box27686_25_gram1609_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1609_run0 0 0 1 10 (151885685685651) false = box27686_25_gram1609_left := by decide +kernel

private def box27686_25_gram1609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1609_run0 0 0 1 10 (151885685685651) true).map Grid.toRows)
private def box27686_25_gram1609_right : Option (Grid 12) := box27686_25_gram1609_rightRows.map Grid.ofRows
private theorem box27686_25_gram1609_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1609_run0 0 0 1 10 (151885685685651) true = box27686_25_gram1609_right := by decide +kernel

private def box27686_25_gram1610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1609_left.bind (run row27686Orientation.signs 16 0x91a4a194917497a3a493a9839173a341a490a94097a3a983a073a471a051a341))).map Grid.toRows)
private def box27686_25_gram1610_run0 : Option (Grid 12) := box27686_25_gram1610_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1610_run0_eq : (box27686_25_gram1609_left.bind (run row27686Orientation.signs 16 0x91a4a194917497a3a493a9839173a341a490a94097a3a983a073a471a051a341)) = box27686_25_gram1610_run0 := by decide +kernel

private theorem box27686_25_gram1610_run : box27686_25_gram1609_left.bind (run row27686Orientation.signs 16 0x91a4a194917497a3a493a9839173a341a490a94097a3a983a073a471a051a341) = box27686_25_gram1610_run0 :=
  box27686_25_gram1610_run0_eq

def box27686_25_gram1610 : Tree 12 := .close 16 0x91a4a194917497a3a493a9839173a341a490a94097a3a983a073a471a051a341
private theorem box27686_25_gram1610_checked : box27686_25_gram1610.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1609_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1610_run (by decide +kernel)

private def box27686_25_gram1611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1609_right.bind (run row27686Orientation.signs 32 0x95b6b5869673b57395737653b792763285718621632192a032a0a940974086b996b8b7a8b398639795b661a5ba65b26592a38793819398739673b573a273827352732173907363524031a6218621762132a0a94097409140b7a8b39861a5a675437575a38193ba83b7839873a27392738273527321739073a6536352763253715431403132a097409140b398437587a375a370a387939873a2735273a07390737653637254715371a34132a0974087a375a370a3a273a073a471a051a341))).map Grid.toRows)
private def box27686_25_gram1611_run0 : Option (Grid 12) := box27686_25_gram1611_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1611_run0_eq : (box27686_25_gram1609_right.bind (run row27686Orientation.signs 32 0x95b6b5869673b57395737653b792763285718621632192a032a0a940974086b996b8b7a8b398639795b661a5ba65b26592a38793819398739673b573a273827352732173907363524031a6218621762132a0a94097409140b7a8b39861a5a675437575a38193ba83b7839873a27392738273527321739073a6536352763253715431403132a097409140b398437587a375a370a387939873a2735273a07390737653637254715371a34132a0974087a375a370a3a273a073a471a051a341)) = box27686_25_gram1611_run0 := by decide +kernel

private def box27686_25_gram1611_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1611_run0.bind (run row27686Orientation.signs 32 0x95b6b5869673b57395737653b792763285718621632192a032a0a940974086b996b8b7a8b398639795b661a5ba65b26592a38793819398739673b573a273827352732173907363524031a6218621762132a0a94097409140b7a8b39861a5a675437575a38193ba83b7839873a27392738273527321739073a65363527632))).map Grid.toRows)
private def box27686_25_gram1611_run32 : Option (Grid 12) := box27686_25_gram1611_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1611_run32_eq : (box27686_25_gram1611_run0.bind (run row27686Orientation.signs 32 0x95b6b5869673b57395737653b792763285718621632192a032a0a940974086b996b8b7a8b398639795b661a5ba65b26592a38793819398739673b573a273827352732173907363524031a6218621762132a0a94097409140b7a8b39861a5a675437575a38193ba83b7839873a27392738273527321739073a65363527632)) = box27686_25_gram1611_run32 := by decide +kernel

private def box27686_25_gram1611_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1611_run32.bind (run row27686Orientation.signs 31 0x95b6b5869673b57395737653b792763285718621632192a032a0a940974086b996b8b7a8b398639795b661a5ba65b26592a38793819398739673b573a273))).map Grid.toRows)
private def box27686_25_gram1611_run64 : Option (Grid 12) := box27686_25_gram1611_run64Rows.map Grid.ofRows
private theorem box27686_25_gram1611_run64_eq : (box27686_25_gram1611_run32.bind (run row27686Orientation.signs 31 0x95b6b5869673b57395737653b792763285718621632192a032a0a940974086b996b8b7a8b398639795b661a5ba65b26592a38793819398739673b573a273)) = box27686_25_gram1611_run64 := by decide +kernel

private theorem box27686_25_gram1611_run : box27686_25_gram1609_right.bind (run row27686Orientation.signs 95 0x95b6b5869673b57395737653b792763285718621632192a032a0a940974086b996b8b7a8b398639795b661a5ba65b26592a38793819398739673b573a273827352732173907363524031a6218621762132a0a94097409140b7a8b39861a5a675437575a38193ba83b7839873a27392738273527321739073a6536352763253715431403132a097409140b398437587a375a370a387939873a2735273a07390737653637254715371a34132a0974087a375a370a3a273a073a471a051a341) = box27686_25_gram1611_run64 :=
  run_from_eq row27686Orientation.signs 32 63 0x95b6b5869673b57395737653b792763285718621632192a032a0a940974086b996b8b7a8b398639795b661a5ba65b26592a38793819398739673b573a273827352732173907363524031a6218621762132a0a94097409140b7a8b39861a5a675437575a38193ba83b7839873a27392738273527321739073a6536352763253715431403132a097409140b398437587a375a370a387939873a2735273a07390737653637254715371a34132a0974087a375a370a3a273a073a471a051a341 box27686_25_gram1611_run0_eq (run_from_eq row27686Orientation.signs 32 31 0x95b6b5869673b57395737653b792763285718621632192a032a0a940974086b996b8b7a8b398639795b661a5ba65b26592a38793819398739673b573a273827352732173907363524031a6218621762132a0a94097409140b7a8b39861a5a675437575a38193ba83b7839873a27392738273527321739073a65363527632 box27686_25_gram1611_run32_eq (box27686_25_gram1611_run64_eq))

def box27686_25_gram1611 : Tree 12 := .close 95 0x95b6b5869673b57395737653b792763285718621632192a032a0a940974086b996b8b7a8b398639795b661a5ba65b26592a38793819398739673b573a273827352732173907363524031a6218621762132a0a94097409140b7a8b39861a5a675437575a38193ba83b7839873a27392738273527321739073a6536352763253715431403132a097409140b398437587a375a370a387939873a2735273a07390737653637254715371a34132a0974087a375a370a3a273a073a471a051a341
private theorem box27686_25_gram1611_checked : box27686_25_gram1611.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1609_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1611_run (by decide +kernel)

def box27686_25_gram1609 : Tree 12 := .split 29 0x9173907353717051543150313270a9409840974084a787a375a384935371a3414031984084a784938073507375a1a47163714371327175317031 1 10 (151885685685651) box27686_25_gram1610 box27686_25_gram1611
private theorem box27686_25_gram1609_checked : box27686_25_gram1609.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1608_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1609_run box27686_25_gram1609_left_eq box27686_25_gram1609_right_eq box27686_25_gram1610_checked box27686_25_gram1611_checked

private def box27686_25_gram1612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1608_right.bind (run row27686Orientation.signs 19 0x927387939840974084a787a38493a34140313270984084a784938073507375a1a47143717031))).map Grid.toRows)
private def box27686_25_gram1612_run0 : Option (Grid 12) := box27686_25_gram1612_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1612_run0_eq : (box27686_25_gram1608_right.bind (run row27686Orientation.signs 19 0x927387939840974084a787a38493a34140313270984084a784938073507375a1a47143717031)) = box27686_25_gram1612_run0 := by decide +kernel

private theorem box27686_25_gram1612_run : box27686_25_gram1608_right.bind (run row27686Orientation.signs 19 0x927387939840974084a787a38493a34140313270984084a784938073507375a1a47143717031) = box27686_25_gram1612_run0 :=
  box27686_25_gram1612_run0_eq

private def box27686_25_gram1612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1612_run0 0 0 1 10 (151885685685651) false).map Grid.toRows)
private def box27686_25_gram1612_left : Option (Grid 12) := box27686_25_gram1612_leftRows.map Grid.ofRows
private theorem box27686_25_gram1612_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1612_run0 0 0 1 10 (151885685685651) false = box27686_25_gram1612_left := by decide +kernel

private def box27686_25_gram1612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1612_run0 0 0 1 10 (151885685685651) true).map Grid.toRows)
private def box27686_25_gram1612_right : Option (Grid 12) := box27686_25_gram1612_rightRows.map Grid.ofRows
private theorem box27686_25_gram1612_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1612_run0 0 0 1 10 (151885685685651) true = box27686_25_gram1612_right := by decide +kernel

private def box27686_25_gram1613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1612_left.bind (run row27686Orientation.signs 32 0xb753b562b732b28152b6b1a5b265b5738273ba92b79252b6b265b7a3b2a3b573ba81b781b3a9b7a8b198ba83b18392a032a0a940b3a9b39890a3879381939873a2735273917332a0a9409740914097a387a390a3a9839873a2732173a0735371a341a94087a375a1a471a051a341))).map Grid.toRows)
private def box27686_25_gram1613_run0 : Option (Grid 12) := box27686_25_gram1613_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1613_run0_eq : (box27686_25_gram1612_left.bind (run row27686Orientation.signs 32 0xb753b562b732b28152b6b1a5b265b5738273ba92b79252b6b265b7a3b2a3b573ba81b781b3a9b7a8b198ba83b18392a032a0a940b3a9b39890a3879381939873a2735273917332a0a9409740914097a387a390a3a9839873a2732173a0735371a341a94087a375a1a471a051a341)) = box27686_25_gram1613_run0 := by decide +kernel

private def box27686_25_gram1613_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1613_run0.bind (run row27686Orientation.signs 23 0xb753b562b732b28152b6b1a5b265b5738273ba92b79252b6b265b7a3b2a3b573ba81b781b3a9b7a8b198ba83b183))).map Grid.toRows)
private def box27686_25_gram1613_run32 : Option (Grid 12) := box27686_25_gram1613_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1613_run32_eq : (box27686_25_gram1613_run0.bind (run row27686Orientation.signs 23 0xb753b562b732b28152b6b1a5b265b5738273ba92b79252b6b265b7a3b2a3b573ba81b781b3a9b7a8b198ba83b183)) = box27686_25_gram1613_run32 := by decide +kernel

private theorem box27686_25_gram1613_run : box27686_25_gram1612_left.bind (run row27686Orientation.signs 55 0xb753b562b732b28152b6b1a5b265b5738273ba92b79252b6b265b7a3b2a3b573ba81b781b3a9b7a8b198ba83b18392a032a0a940b3a9b39890a3879381939873a2735273917332a0a9409740914097a387a390a3a9839873a2732173a0735371a341a94087a375a1a471a051a341) = box27686_25_gram1613_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0xb753b562b732b28152b6b1a5b265b5738273ba92b79252b6b265b7a3b2a3b573ba81b781b3a9b7a8b198ba83b18392a032a0a940b3a9b39890a3879381939873a2735273917332a0a9409740914097a387a390a3a9839873a2732173a0735371a341a94087a375a1a471a051a341 box27686_25_gram1613_run0_eq (box27686_25_gram1613_run32_eq)

def box27686_25_gram1613 : Tree 12 := .close 55 0xb753b562b732b28152b6b1a5b265b5738273ba92b79252b6b265b7a3b2a3b573ba81b781b3a9b7a8b198ba83b18392a032a0a940b3a9b39890a3879381939873a2735273917332a0a9409740914097a387a390a3a9839873a2732173a0735371a341a94087a375a1a471a051a341
private theorem box27686_25_gram1613_checked : box27686_25_gram1613.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1612_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1613_run (by decide +kernel)

private def box27686_25_gram1614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1612_right.bind (run row27686Orientation.signs 32 0x869186b996b898b661a59671a6218621762186b961a58193a273827321739671a621762132a061a576a2a62161a5a6759873a27391732173a62132a09740914061a575a390a3a621a273217332a0a940a273a0735371a34132a061a5a67587a3a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_25_gram1614_run0 : Option (Grid 12) := box27686_25_gram1614_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1614_run0_eq : (box27686_25_gram1612_right.bind (run row27686Orientation.signs 32 0x869186b996b898b661a59671a6218621762186b961a58193a273827321739671a621762132a061a576a2a62161a5a6759873a27391732173a62132a09740914061a575a390a3a621a273217332a0a940a273a0735371a34132a061a5a67587a3a273a07375a1a471a051a341)) = box27686_25_gram1614_run0 := by decide +kernel

private def box27686_25_gram1614_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1614_run0.bind (run row27686Orientation.signs 22 0x869186b996b898b661a59671a6218621762186b961a58193a273827321739671a621762132a061a576a2a621))).map Grid.toRows)
private def box27686_25_gram1614_run32 : Option (Grid 12) := box27686_25_gram1614_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1614_run32_eq : (box27686_25_gram1614_run0.bind (run row27686Orientation.signs 22 0x869186b996b898b661a59671a6218621762186b961a58193a273827321739671a621762132a061a576a2a621)) = box27686_25_gram1614_run32 := by decide +kernel

private theorem box27686_25_gram1614_run : box27686_25_gram1612_right.bind (run row27686Orientation.signs 54 0x869186b996b898b661a59671a6218621762186b961a58193a273827321739671a621762132a061a576a2a62161a5a6759873a27391732173a62132a09740914061a575a390a3a621a273217332a0a940a273a0735371a34132a061a5a67587a3a273a07375a1a471a051a341) = box27686_25_gram1614_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x869186b996b898b661a59671a6218621762186b961a58193a273827321739671a621762132a061a576a2a62161a5a6759873a27391732173a62132a09740914061a575a390a3a621a273217332a0a940a273a0735371a34132a061a5a67587a3a273a07375a1a471a051a341 box27686_25_gram1614_run0_eq (box27686_25_gram1614_run32_eq)

def box27686_25_gram1614 : Tree 12 := .close 54 0x869186b996b898b661a59671a6218621762186b961a58193a273827321739671a621762132a061a576a2a62161a5a6759873a27391732173a62132a09740914061a575a390a3a621a273217332a0a940a273a0735371a34132a061a5a67587a3a273a07375a1a471a051a341
private theorem box27686_25_gram1614_checked : box27686_25_gram1614.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1612_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1614_run (by decide +kernel)

def box27686_25_gram1612 : Tree 12 := .split 19 0x927387939840974084a787a38493a34140313270984084a784938073507375a1a47143717031 1 10 (151885685685651) box27686_25_gram1613 box27686_25_gram1614
private theorem box27686_25_gram1612_checked : box27686_25_gram1612.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1608_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1612_run box27686_25_gram1612_left_eq box27686_25_gram1612_right_eq box27686_25_gram1613_checked box27686_25_gram1614_checked

def box27686_25_gram1608 : Tree 12 := .split 2 0x403187a3 1 7 (-106521794291262) box27686_25_gram1609 box27686_25_gram1612
theorem box27686_25_gram1608_checked : box27686_25_gram1608.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1592_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1608_run box27686_25_gram1608_left_eq box27686_25_gram1608_right_eq box27686_25_gram1609_checked box27686_25_gram1612_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
