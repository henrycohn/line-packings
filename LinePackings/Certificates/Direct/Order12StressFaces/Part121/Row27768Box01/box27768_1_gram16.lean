module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box01.Bounds

/-! # Gram checks for row 27768 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27768_1_gram16_run : box27768_1_gram0_right.bind (run row27768Orientation.signs 0 0x0) = box27768_1_gram0_right :=
  run_from_zero row27768Orientation.signs 0 box27768_1_gram0_right

private def box27768_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_1_gram0_right 0 0 1 2 (81845625570824) false).map Grid.toRows)
private def box27768_1_gram16_left : Option (Grid 12) := box27768_1_gram16_leftRows.map Grid.ofRows
private theorem box27768_1_gram16_left_eq : splitChild? row27768Orientation.signs box27768_1_gram0_right 0 0 1 2 (81845625570824) false = box27768_1_gram16_left := by decide +kernel

private def box27768_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_1_gram0_right 0 0 1 2 (81845625570824) true).map Grid.toRows)
private def box27768_1_gram16_right : Option (Grid 12) := box27768_1_gram16_rightRows.map Grid.ofRows
private theorem box27768_1_gram16_right_eq : splitChild? row27768Orientation.signs box27768_1_gram0_right 0 0 1 2 (81845625570824) true = box27768_1_gram16_right := by decide +kernel

private def box27768_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_1_gram16_left.bind (run row27768Orientation.signs 3 0x827182a7a271))).map Grid.toRows)
private def box27768_1_gram17_run0 : Option (Grid 12) := box27768_1_gram17_run0Rows.map Grid.ofRows
private theorem box27768_1_gram17_run0_eq : (box27768_1_gram16_left.bind (run row27768Orientation.signs 3 0x827182a7a271)) = box27768_1_gram17_run0 := by decide +kernel

private theorem box27768_1_gram17_run : box27768_1_gram16_left.bind (run row27768Orientation.signs 3 0x827182a7a271) = box27768_1_gram17_run0 :=
  box27768_1_gram17_run0_eq

private def box27768_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_1_gram17_run0 0 0 0 5 (158265958901298) false).map Grid.toRows)
private def box27768_1_gram17_left : Option (Grid 12) := box27768_1_gram17_leftRows.map Grid.ofRows
private theorem box27768_1_gram17_left_eq : splitChild? row27768Orientation.signs box27768_1_gram17_run0 0 0 0 5 (158265958901298) false = box27768_1_gram17_left := by decide +kernel

private def box27768_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_1_gram17_run0 0 0 0 5 (158265958901298) true).map Grid.toRows)
private def box27768_1_gram17_right : Option (Grid 12) := box27768_1_gram17_rightRows.map Grid.ofRows
private theorem box27768_1_gram17_right_eq : splitChild? row27768Orientation.signs box27768_1_gram17_run0 0 0 0 5 (158265958901298) true = box27768_1_gram17_right := by decide +kernel

private def box27768_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_1_gram17_left.bind (run row27768Orientation.signs 1 0x4051))).map Grid.toRows)
private def box27768_1_gram18_run0 : Option (Grid 12) := box27768_1_gram18_run0Rows.map Grid.ofRows
private theorem box27768_1_gram18_run0_eq : (box27768_1_gram17_left.bind (run row27768Orientation.signs 1 0x4051)) = box27768_1_gram18_run0 := by decide +kernel

private theorem box27768_1_gram18_run : box27768_1_gram17_left.bind (run row27768Orientation.signs 1 0x4051) = box27768_1_gram18_run0 :=
  box27768_1_gram18_run0_eq

private def box27768_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_1_gram18_run0 0 0 1 2 (48263179900232) false).map Grid.toRows)
private def box27768_1_gram18_left : Option (Grid 12) := box27768_1_gram18_leftRows.map Grid.ofRows
private theorem box27768_1_gram18_left_eq : splitChild? row27768Orientation.signs box27768_1_gram18_run0 0 0 1 2 (48263179900232) false = box27768_1_gram18_left := by decide +kernel

private def box27768_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_1_gram18_run0 0 0 1 2 (48263179900232) true).map Grid.toRows)
private def box27768_1_gram18_right : Option (Grid 12) := box27768_1_gram18_rightRows.map Grid.ofRows
private theorem box27768_1_gram18_right_eq : splitChild? row27768Orientation.signs box27768_1_gram18_run0 0 0 1 2 (48263179900232) true = box27768_1_gram18_right := by decide +kernel

private def box27768_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_1_gram18_left.bind (run row27768Orientation.signs 16 0xa4509830b264867260727642a081708180216021a08382a1a271a32142103210))).map Grid.toRows)
private def box27768_1_gram19_run0 : Option (Grid 12) := box27768_1_gram19_run0Rows.map Grid.ofRows
private theorem box27768_1_gram19_run0_eq : (box27768_1_gram18_left.bind (run row27768Orientation.signs 16 0xa4509830b264867260727642a081708180216021a08382a1a271a32142103210)) = box27768_1_gram19_run0 := by decide +kernel

private theorem box27768_1_gram19_run : box27768_1_gram18_left.bind (run row27768Orientation.signs 16 0xa4509830b264867260727642a081708180216021a08382a1a271a32142103210) = box27768_1_gram19_run0 :=
  box27768_1_gram19_run0_eq

private def box27768_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_1_gram19_run0 0 0 0 5 (135135560875757) false).map Grid.toRows)
private def box27768_1_gram19_left : Option (Grid 12) := box27768_1_gram19_leftRows.map Grid.ofRows
private theorem box27768_1_gram19_left_eq : splitChild? row27768Orientation.signs box27768_1_gram19_run0 0 0 0 5 (135135560875757) false = box27768_1_gram19_left := by decide +kernel

private def box27768_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_1_gram19_run0 0 0 0 5 (135135560875757) true).map Grid.toRows)
private def box27768_1_gram19_right : Option (Grid 12) := box27768_1_gram19_rightRows.map Grid.ofRows
private theorem box27768_1_gram19_right_eq : splitChild? row27768Orientation.signs box27768_1_gram19_run0 0 0 0 5 (135135560875757) true = box27768_1_gram19_right := by decide +kernel

private def box27768_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_1_gram19_left.bind (run row27768Orientation.signs 27 0x9154905361826021954082b690538640954084a5a4808490618784a5b264a05485939053983242514051762192509150615053105210))).map Grid.toRows)
private def box27768_1_gram20_run0 : Option (Grid 12) := box27768_1_gram20_run0Rows.map Grid.ofRows
private theorem box27768_1_gram20_run0_eq : (box27768_1_gram19_left.bind (run row27768Orientation.signs 27 0x9154905361826021954082b690538640954084a5a4808490618784a5b264a05485939053983242514051762192509150615053105210)) = box27768_1_gram20_run0 := by decide +kernel

private theorem box27768_1_gram20_run : box27768_1_gram19_left.bind (run row27768Orientation.signs 27 0x9154905361826021954082b690538640954084a5a4808490618784a5b264a05485939053983242514051762192509150615053105210) = box27768_1_gram20_run0 :=
  box27768_1_gram20_run0_eq

private def box27768_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_1_gram20_run0 0 0 1 2 (31471957064936) false).map Grid.toRows)
private def box27768_1_gram20_left : Option (Grid 12) := box27768_1_gram20_leftRows.map Grid.ofRows
private theorem box27768_1_gram20_left_eq : splitChild? row27768Orientation.signs box27768_1_gram20_run0 0 0 1 2 (31471957064936) false = box27768_1_gram20_left := by decide +kernel

private def box27768_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_1_gram20_run0 0 0 1 2 (31471957064936) true).map Grid.toRows)
private def box27768_1_gram20_right : Option (Grid 12) := box27768_1_gram20_rightRows.map Grid.ofRows
private theorem box27768_1_gram20_right_eq : splitChild? row27768Orientation.signs box27768_1_gram20_run0 0 0 1 2 (31471957064936) true = box27768_1_gram20_right := by decide +kernel

private def box27768_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_1_gram20_left.bind (run row27768Orientation.signs 11 0x82b6b285b264859385a2983282a1a271821052104210))).map Grid.toRows)
private def box27768_1_gram21_run0 : Option (Grid 12) := box27768_1_gram21_run0Rows.map Grid.ofRows
private theorem box27768_1_gram21_run0_eq : (box27768_1_gram20_left.bind (run row27768Orientation.signs 11 0x82b6b285b264859385a2983282a1a271821052104210)) = box27768_1_gram21_run0 := by decide +kernel

private theorem box27768_1_gram21_run : box27768_1_gram20_left.bind (run row27768Orientation.signs 11 0x82b6b285b264859385a2983282a1a271821052104210) = box27768_1_gram21_run0 :=
  box27768_1_gram21_run0_eq

def box27768_1_gram21 : Tree 12 := .close 11 0x82b6b285b264859385a2983282a1a271821052104210
private theorem box27768_1_gram21_checked : box27768_1_gram21.checkToFrom row27768Orientation.signs (fun _ => false) box27768_1_gram20_left = true :=
  Tree.checkToFrom_close_eq box27768_1_gram21_run (by decide +kernel)

private def box27768_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_1_gram20_right.bind (run row27768Orientation.signs 26 0x86b996b898b686a585a2a6219650615096b882b686a5b264859361826072983282a1a27142519231a62170216021615052103210))).map Grid.toRows)
private def box27768_1_gram22_run0 : Option (Grid 12) := box27768_1_gram22_run0Rows.map Grid.ofRows
private theorem box27768_1_gram22_run0_eq : (box27768_1_gram20_right.bind (run row27768Orientation.signs 26 0x86b996b898b686a585a2a6219650615096b882b686a5b264859361826072983282a1a27142519231a62170216021615052103210)) = box27768_1_gram22_run0 := by decide +kernel

private theorem box27768_1_gram22_run : box27768_1_gram20_right.bind (run row27768Orientation.signs 26 0x86b996b898b686a585a2a6219650615096b882b686a5b264859361826072983282a1a27142519231a62170216021615052103210) = box27768_1_gram22_run0 :=
  box27768_1_gram22_run0_eq

def box27768_1_gram22 : Tree 12 := .close 26 0x86b996b898b686a585a2a6219650615096b882b686a5b264859361826072983282a1a27142519231a62170216021615052103210
private theorem box27768_1_gram22_checked : box27768_1_gram22.checkToFrom row27768Orientation.signs (fun _ => false) box27768_1_gram20_right = true :=
  Tree.checkToFrom_close_eq box27768_1_gram22_run (by decide +kernel)

def box27768_1_gram20 : Tree 12 := .split 27 0x9154905361826021954082b690538640954084a5a4808490618784a5b264a05485939053983242514051762192509150615053105210 1 2 (31471957064936) box27768_1_gram21 box27768_1_gram22
private theorem box27768_1_gram20_checked : box27768_1_gram20.checkToFrom row27768Orientation.signs (fun _ => false) box27768_1_gram19_left = true :=
  Tree.checkToFrom_split_eq box27768_1_gram20_run box27768_1_gram20_left_eq box27768_1_gram20_right_eq box27768_1_gram21_checked box27768_1_gram22_checked

private def box27768_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_1_gram19_right.bind (run row27768Orientation.signs 32 0x86b996b898b686a5859398435341a62184904390965061509840954096b86187847690438043605184318621762184a0615098304310618782b684a54395a054859390534051862176216021a4504350615095405310))).map Grid.toRows)
private def box27768_1_gram23_run0 : Option (Grid 12) := box27768_1_gram23_run0Rows.map Grid.ofRows
private theorem box27768_1_gram23_run0_eq : (box27768_1_gram19_right.bind (run row27768Orientation.signs 32 0x86b996b898b686a5859398435341a62184904390965061509840954096b86187847690438043605184318621762184a0615098304310618782b684a54395a054859390534051862176216021a4504350615095405310)) = box27768_1_gram23_run0 := by decide +kernel

private def box27768_1_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_1_gram23_run0.bind (run row27768Orientation.signs 11 0x86b996b898b686a5859398435341a621849043909650))).map Grid.toRows)
private def box27768_1_gram23_run32 : Option (Grid 12) := box27768_1_gram23_run32Rows.map Grid.ofRows
private theorem box27768_1_gram23_run32_eq : (box27768_1_gram23_run0.bind (run row27768Orientation.signs 11 0x86b996b898b686a5859398435341a621849043909650)) = box27768_1_gram23_run32 := by decide +kernel

private theorem box27768_1_gram23_run : box27768_1_gram19_right.bind (run row27768Orientation.signs 43 0x86b996b898b686a5859398435341a62184904390965061509840954096b86187847690438043605184318621762184a0615098304310618782b684a54395a054859390534051862176216021a4504350615095405310) = box27768_1_gram23_run32 :=
  run_from_eq row27768Orientation.signs 32 11 0x86b996b898b686a5859398435341a62184904390965061509840954096b86187847690438043605184318621762184a0615098304310618782b684a54395a054859390534051862176216021a4504350615095405310 box27768_1_gram23_run0_eq (box27768_1_gram23_run32_eq)

def box27768_1_gram23 : Tree 12 := .close 43 0x86b996b898b686a5859398435341a62184904390965061509840954096b86187847690438043605184318621762184a0615098304310618782b684a54395a054859390534051862176216021a4504350615095405310
private theorem box27768_1_gram23_checked : box27768_1_gram23.checkToFrom row27768Orientation.signs (fun _ => false) box27768_1_gram19_right = true :=
  Tree.checkToFrom_close_eq box27768_1_gram23_run (by decide +kernel)

def box27768_1_gram19 : Tree 12 := .split 16 0xa4509830b264867260727642a081708180216021a08382a1a271a32142103210 0 5 (135135560875757) box27768_1_gram20 box27768_1_gram23
private theorem box27768_1_gram19_checked : box27768_1_gram19.checkToFrom row27768Orientation.signs (fun _ => false) box27768_1_gram18_left = true :=
  Tree.checkToFrom_split_eq box27768_1_gram19_run box27768_1_gram19_left_eq box27768_1_gram19_right_eq box27768_1_gram20_checked box27768_1_gram23_checked

private def box27768_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_1_gram18_right.bind (run row27768Orientation.signs 9 0xa0217642a032803273a152a1a32163203210))).map Grid.toRows)
private def box27768_1_gram24_run0 : Option (Grid 12) := box27768_1_gram24_run0Rows.map Grid.ofRows
private theorem box27768_1_gram24_run0_eq : (box27768_1_gram18_right.bind (run row27768Orientation.signs 9 0xa0217642a032803273a152a1a32163203210)) = box27768_1_gram24_run0 := by decide +kernel

private theorem box27768_1_gram24_run : box27768_1_gram18_right.bind (run row27768Orientation.signs 9 0xa0217642a032803273a152a1a32163203210) = box27768_1_gram24_run0 :=
  box27768_1_gram24_run0_eq

private def box27768_1_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_1_gram24_run0 0 0 0 5 (135135560875757) false).map Grid.toRows)
private def box27768_1_gram24_left : Option (Grid 12) := box27768_1_gram24_leftRows.map Grid.ofRows
private theorem box27768_1_gram24_left_eq : splitChild? row27768Orientation.signs box27768_1_gram24_run0 0 0 0 5 (135135560875757) false = box27768_1_gram24_left := by decide +kernel

private def box27768_1_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_1_gram24_run0 0 0 0 5 (135135560875757) true).map Grid.toRows)
private def box27768_1_gram24_right : Option (Grid 12) := box27768_1_gram24_rightRows.map Grid.ofRows
private theorem box27768_1_gram24_right_eq : splitChild? row27768Orientation.signs box27768_1_gram24_run0 0 0 0 5 (135135560875757) true = box27768_1_gram24_right := by decide +kernel

private def box27768_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_1_gram24_left.bind (run row27768Orientation.signs 10 0x9053954063409053615240514350915053105210))).map Grid.toRows)
private def box27768_1_gram25_run0 : Option (Grid 12) := box27768_1_gram25_run0Rows.map Grid.ofRows
private theorem box27768_1_gram25_run0_eq : (box27768_1_gram24_left.bind (run row27768Orientation.signs 10 0x9053954063409053615240514350915053105210)) = box27768_1_gram25_run0 := by decide +kernel

private theorem box27768_1_gram25_run : box27768_1_gram24_left.bind (run row27768Orientation.signs 10 0x9053954063409053615240514350915053105210) = box27768_1_gram25_run0 :=
  box27768_1_gram25_run0_eq

private def box27768_1_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_1_gram25_run0 0 0 1 2 (65054402735528) false).map Grid.toRows)
private def box27768_1_gram25_left : Option (Grid 12) := box27768_1_gram25_leftRows.map Grid.ofRows
private theorem box27768_1_gram25_left_eq : splitChild? row27768Orientation.signs box27768_1_gram25_run0 0 0 1 2 (65054402735528) false = box27768_1_gram25_left := by decide +kernel

private def box27768_1_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_1_gram25_run0 0 0 1 2 (65054402735528) true).map Grid.toRows)
private def box27768_1_gram25_right : Option (Grid 12) := box27768_1_gram25_rightRows.map Grid.ofRows
private theorem box27768_1_gram25_right_eq : splitChild? row27768Orientation.signs box27768_1_gram25_run0 0 0 1 2 (65054402735528) true = box27768_1_gram25_right := by decide +kernel

private def box27768_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_1_gram25_left.bind (run row27768Orientation.signs 32 0x409898b6847686a584a58032a6217621a4908490965096b8618786a584a5a0548593a983a653a452635261526052983282a1a27192317621a321602152103210))).map Grid.toRows)
private def box27768_1_gram26_run0 : Option (Grid 12) := box27768_1_gram26_run0Rows.map Grid.ofRows
private theorem box27768_1_gram26_run0_eq : (box27768_1_gram25_left.bind (run row27768Orientation.signs 32 0x409898b6847686a584a58032a6217621a4908490965096b8618786a584a5a0548593a983a653a452635261526052983282a1a27192317621a321602152103210)) = box27768_1_gram26_run0 := by decide +kernel

private theorem box27768_1_gram26_run : box27768_1_gram25_left.bind (run row27768Orientation.signs 32 0x409898b6847686a584a58032a6217621a4908490965096b8618786a584a5a0548593a983a653a452635261526052983282a1a27192317621a321602152103210) = box27768_1_gram26_run0 :=
  box27768_1_gram26_run0_eq

def box27768_1_gram26 : Tree 12 := .close 32 0x409898b6847686a584a58032a6217621a4908490965096b8618786a584a5a0548593a983a653a452635261526052983282a1a27192317621a321602152103210
private theorem box27768_1_gram26_checked : box27768_1_gram26.checkToFrom row27768Orientation.signs (fun _ => false) box27768_1_gram25_left = true :=
  Tree.checkToFrom_close_eq box27768_1_gram26_run (by decide +kernel)

private def box27768_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_1_gram25_right.bind (run row27768Orientation.signs 13 0x63b996b8b39898b6867176216321964061526052983292315210))).map Grid.toRows)
private def box27768_1_gram27_run0 : Option (Grid 12) := box27768_1_gram27_run0Rows.map Grid.ofRows
private theorem box27768_1_gram27_run0_eq : (box27768_1_gram25_right.bind (run row27768Orientation.signs 13 0x63b996b8b39898b6867176216321964061526052983292315210)) = box27768_1_gram27_run0 := by decide +kernel

private theorem box27768_1_gram27_run : box27768_1_gram25_right.bind (run row27768Orientation.signs 13 0x63b996b8b39898b6867176216321964061526052983292315210) = box27768_1_gram27_run0 :=
  box27768_1_gram27_run0_eq

def box27768_1_gram27 : Tree 12 := .close 13 0x63b996b8b39898b6867176216321964061526052983292315210
private theorem box27768_1_gram27_checked : box27768_1_gram27.checkToFrom row27768Orientation.signs (fun _ => false) box27768_1_gram25_right = true :=
  Tree.checkToFrom_close_eq box27768_1_gram27_run (by decide +kernel)

def box27768_1_gram25 : Tree 12 := .split 10 0x9053954063409053615240514350915053105210 1 2 (65054402735528) box27768_1_gram26 box27768_1_gram27
private theorem box27768_1_gram25_checked : box27768_1_gram25.checkToFrom row27768Orientation.signs (fun _ => false) box27768_1_gram24_left = true :=
  Tree.checkToFrom_split_eq box27768_1_gram25_run box27768_1_gram25_left_eq box27768_1_gram25_right_eq box27768_1_gram26_checked box27768_1_gram27_checked

private def box27768_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_1_gram24_right.bind (run row27768Orientation.signs 32 0x8460643086b963b996b8b3a8b39898b66084a3548043867153418431762184a0439098409640431084a5a475a054859390536152605298327532605140519231a45043509150954053105210))).map Grid.toRows)
private def box27768_1_gram28_run0 : Option (Grid 12) := box27768_1_gram28_run0Rows.map Grid.ofRows
private theorem box27768_1_gram28_run0_eq : (box27768_1_gram24_right.bind (run row27768Orientation.signs 32 0x8460643086b963b996b8b3a8b39898b66084a3548043867153418431762184a0439098409640431084a5a475a054859390536152605298327532605140519231a45043509150954053105210)) = box27768_1_gram28_run0 := by decide +kernel

private def box27768_1_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_1_gram28_run0.bind (run row27768Orientation.signs 6 0x8460643086b963b996b8b3a8))).map Grid.toRows)
private def box27768_1_gram28_run32 : Option (Grid 12) := box27768_1_gram28_run32Rows.map Grid.ofRows
private theorem box27768_1_gram28_run32_eq : (box27768_1_gram28_run0.bind (run row27768Orientation.signs 6 0x8460643086b963b996b8b3a8)) = box27768_1_gram28_run32 := by decide +kernel

private theorem box27768_1_gram28_run : box27768_1_gram24_right.bind (run row27768Orientation.signs 38 0x8460643086b963b996b8b3a8b39898b66084a3548043867153418431762184a0439098409640431084a5a475a054859390536152605298327532605140519231a45043509150954053105210) = box27768_1_gram28_run32 :=
  run_from_eq row27768Orientation.signs 32 6 0x8460643086b963b996b8b3a8b39898b66084a3548043867153418431762184a0439098409640431084a5a475a054859390536152605298327532605140519231a45043509150954053105210 box27768_1_gram28_run0_eq (box27768_1_gram28_run32_eq)

def box27768_1_gram28 : Tree 12 := .close 38 0x8460643086b963b996b8b3a8b39898b66084a3548043867153418431762184a0439098409640431084a5a475a054859390536152605298327532605140519231a45043509150954053105210
private theorem box27768_1_gram28_checked : box27768_1_gram28.checkToFrom row27768Orientation.signs (fun _ => false) box27768_1_gram24_right = true :=
  Tree.checkToFrom_close_eq box27768_1_gram28_run (by decide +kernel)

def box27768_1_gram24 : Tree 12 := .split 9 0xa0217642a032803273a152a1a32163203210 0 5 (135135560875757) box27768_1_gram25 box27768_1_gram28
private theorem box27768_1_gram24_checked : box27768_1_gram24.checkToFrom row27768Orientation.signs (fun _ => false) box27768_1_gram18_right = true :=
  Tree.checkToFrom_split_eq box27768_1_gram24_run box27768_1_gram24_left_eq box27768_1_gram24_right_eq box27768_1_gram25_checked box27768_1_gram28_checked

def box27768_1_gram18 : Tree 12 := .split 1 0x4051 1 2 (48263179900232) box27768_1_gram19 box27768_1_gram24
private theorem box27768_1_gram18_checked : box27768_1_gram18.checkToFrom row27768Orientation.signs (fun _ => false) box27768_1_gram17_left = true :=
  Tree.checkToFrom_split_eq box27768_1_gram18_run box27768_1_gram18_left_eq box27768_1_gram18_right_eq box27768_1_gram19_checked box27768_1_gram24_checked

private def box27768_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_1_gram17_right.bind (run row27768Orientation.signs 4 0x4390a05140514350))).map Grid.toRows)
private def box27768_1_gram29_run0 : Option (Grid 12) := box27768_1_gram29_run0Rows.map Grid.ofRows
private theorem box27768_1_gram29_run0_eq : (box27768_1_gram17_right.bind (run row27768Orientation.signs 4 0x4390a05140514350)) = box27768_1_gram29_run0 := by decide +kernel

private theorem box27768_1_gram29_run : box27768_1_gram17_right.bind (run row27768Orientation.signs 4 0x4390a05140514350) = box27768_1_gram29_run0 :=
  box27768_1_gram29_run0_eq

private def box27768_1_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_1_gram29_run0 0 0 1 2 (48263179900232) false).map Grid.toRows)
private def box27768_1_gram29_left : Option (Grid 12) := box27768_1_gram29_leftRows.map Grid.ofRows
private theorem box27768_1_gram29_left_eq : splitChild? row27768Orientation.signs box27768_1_gram29_run0 0 0 1 2 (48263179900232) false = box27768_1_gram29_left := by decide +kernel

private def box27768_1_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_1_gram29_run0 0 0 1 2 (48263179900232) true).map Grid.toRows)
private def box27768_1_gram29_right : Option (Grid 12) := box27768_1_gram29_rightRows.map Grid.ofRows
private theorem box27768_1_gram29_right_eq : splitChild? row27768Orientation.signs box27768_1_gram29_run0 0 0 1 2 (48263179900232) true = box27768_1_gram29_right := by decide +kernel

private def box27768_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_1_gram29_left.bind (run row27768Orientation.signs 32 0x6480841086b996b898b6607280a17081a051405184a081a0a18096408640983096b8a0956084607280a150a1a0817081a05184a081a08490a980a180a450864098308493a9836072843280a13281a08170814231802160219830a0838271a32180213210))).map Grid.toRows)
private def box27768_1_gram30_run0 : Option (Grid 12) := box27768_1_gram30_run0Rows.map Grid.ofRows
private theorem box27768_1_gram30_run0_eq : (box27768_1_gram29_left.bind (run row27768Orientation.signs 32 0x6480841086b996b898b6607280a17081a051405184a081a0a18096408640983096b8a0956084607280a150a1a0817081a05184a081a08490a980a180a450864098308493a9836072843280a13281a08170814231802160219830a0838271a32180213210)) = box27768_1_gram30_run0 := by decide +kernel

private def box27768_1_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_1_gram30_run0.bind (run row27768Orientation.signs 18 0x6480841086b996b898b6607280a17081a051405184a081a0a18096408640983096b8a095))).map Grid.toRows)
private def box27768_1_gram30_run32 : Option (Grid 12) := box27768_1_gram30_run32Rows.map Grid.ofRows
private theorem box27768_1_gram30_run32_eq : (box27768_1_gram30_run0.bind (run row27768Orientation.signs 18 0x6480841086b996b898b6607280a17081a051405184a081a0a18096408640983096b8a095)) = box27768_1_gram30_run32 := by decide +kernel

private theorem box27768_1_gram30_run : box27768_1_gram29_left.bind (run row27768Orientation.signs 50 0x6480841086b996b898b6607280a17081a051405184a081a0a18096408640983096b8a0956084607280a150a1a0817081a05184a081a08490a980a180a450864098308493a9836072843280a13281a08170814231802160219830a0838271a32180213210) = box27768_1_gram30_run32 :=
  run_from_eq row27768Orientation.signs 32 18 0x6480841086b996b898b6607280a17081a051405184a081a0a18096408640983096b8a0956084607280a150a1a0817081a05184a081a08490a980a180a450864098308493a9836072843280a13281a08170814231802160219830a0838271a32180213210 box27768_1_gram30_run0_eq (box27768_1_gram30_run32_eq)

def box27768_1_gram30 : Tree 12 := .close 50 0x6480841086b996b898b6607280a17081a051405184a081a0a18096408640983096b8a0956084607280a150a1a0817081a05184a081a08490a980a180a450864098308493a9836072843280a13281a08170814231802160219830a0838271a32180213210
private theorem box27768_1_gram30_checked : box27768_1_gram30.checkToFrom row27768Orientation.signs (fun _ => false) box27768_1_gram29_left = true :=
  Tree.checkToFrom_close_eq box27768_1_gram30_run (by decide +kernel)

private def box27768_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_1_gram29_right.bind (run row27768Orientation.signs 5 0x30414321425152103210))).map Grid.toRows)
private def box27768_1_gram31_run0 : Option (Grid 12) := box27768_1_gram31_run0Rows.map Grid.ofRows
private theorem box27768_1_gram31_run0_eq : (box27768_1_gram29_right.bind (run row27768Orientation.signs 5 0x30414321425152103210)) = box27768_1_gram31_run0 := by decide +kernel

private theorem box27768_1_gram31_run : box27768_1_gram29_right.bind (run row27768Orientation.signs 5 0x30414321425152103210) = box27768_1_gram31_run0 :=
  box27768_1_gram31_run0_eq

def box27768_1_gram31 : Tree 12 := .close 5 0x30414321425152103210
private theorem box27768_1_gram31_checked : box27768_1_gram31.checkToFrom row27768Orientation.signs (fun _ => false) box27768_1_gram29_right = true :=
  Tree.checkToFrom_close_eq box27768_1_gram31_run (by decide +kernel)

def box27768_1_gram29 : Tree 12 := .split 4 0x4390a05140514350 1 2 (48263179900232) box27768_1_gram30 box27768_1_gram31
private theorem box27768_1_gram29_checked : box27768_1_gram29.checkToFrom row27768Orientation.signs (fun _ => false) box27768_1_gram17_right = true :=
  Tree.checkToFrom_split_eq box27768_1_gram29_run box27768_1_gram29_left_eq box27768_1_gram29_right_eq box27768_1_gram30_checked box27768_1_gram31_checked

def box27768_1_gram17 : Tree 12 := .split 3 0x827182a7a271 0 5 (158265958901298) box27768_1_gram18 box27768_1_gram29
private theorem box27768_1_gram17_checked : box27768_1_gram17.checkToFrom row27768Orientation.signs (fun _ => false) box27768_1_gram16_left = true :=
  Tree.checkToFrom_split_eq box27768_1_gram17_run box27768_1_gram17_left_eq box27768_1_gram17_right_eq box27768_1_gram18_checked box27768_1_gram29_checked

private def box27768_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_1_gram16_right.bind (run row27768Orientation.signs 32 0xa2818261a25121305210321086b996b8618798b6a1757154816261529832753282a152a186718271a25176217321532150219640213073205210321082a7709497549253615276426042753252a1a251425140515021213052103210))).map Grid.toRows)
private def box27768_1_gram32_run0 : Option (Grid 12) := box27768_1_gram32_run0Rows.map Grid.ofRows
private theorem box27768_1_gram32_run0_eq : (box27768_1_gram16_right.bind (run row27768Orientation.signs 32 0xa2818261a25121305210321086b996b8618798b6a1757154816261529832753282a152a186718271a25176217321532150219640213073205210321082a7709497549253615276426042753252a1a251425140515021213052103210)) = box27768_1_gram32_run0 := by decide +kernel

private def box27768_1_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_1_gram32_run0.bind (run row27768Orientation.signs 14 0xa2818261a25121305210321086b996b8618798b6a175715481626152))).map Grid.toRows)
private def box27768_1_gram32_run32 : Option (Grid 12) := box27768_1_gram32_run32Rows.map Grid.ofRows
private theorem box27768_1_gram32_run32_eq : (box27768_1_gram32_run0.bind (run row27768Orientation.signs 14 0xa2818261a25121305210321086b996b8618798b6a175715481626152)) = box27768_1_gram32_run32 := by decide +kernel

private theorem box27768_1_gram32_run : box27768_1_gram16_right.bind (run row27768Orientation.signs 46 0xa2818261a25121305210321086b996b8618798b6a1757154816261529832753282a152a186718271a25176217321532150219640213073205210321082a7709497549253615276426042753252a1a251425140515021213052103210) = box27768_1_gram32_run32 :=
  run_from_eq row27768Orientation.signs 32 14 0xa2818261a25121305210321086b996b8618798b6a1757154816261529832753282a152a186718271a25176217321532150219640213073205210321082a7709497549253615276426042753252a1a251425140515021213052103210 box27768_1_gram32_run0_eq (box27768_1_gram32_run32_eq)

def box27768_1_gram32 : Tree 12 := .close 46 0xa2818261a25121305210321086b996b8618798b6a1757154816261529832753282a152a186718271a25176217321532150219640213073205210321082a7709497549253615276426042753252a1a251425140515021213052103210
private theorem box27768_1_gram32_checked : box27768_1_gram32.checkToFrom row27768Orientation.signs (fun _ => false) box27768_1_gram16_right = true :=
  Tree.checkToFrom_close_eq box27768_1_gram32_run (by decide +kernel)

def box27768_1_gram16 : Tree 12 := .split 0 0x0 1 2 (81845625570824) box27768_1_gram17 box27768_1_gram32
theorem box27768_1_gram16_checked : box27768_1_gram16.checkToFrom row27768Orientation.signs (fun _ => false) box27768_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27768_1_gram16_run box27768_1_gram16_left_eq box27768_1_gram16_right_eq box27768_1_gram17_checked box27768_1_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
