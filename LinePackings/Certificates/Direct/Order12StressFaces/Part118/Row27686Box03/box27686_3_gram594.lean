module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

/-! # Gram checks for row 27686 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_3_gram594_run : box27686_3_gram560_right.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram560_right :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram560_right

private def box27686_3_gram594_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram560_right 0 0 1 7 (-86208089128673) false).map Grid.toRows)
private def box27686_3_gram594_left : Option (Grid 12) := box27686_3_gram594_leftRows.map Grid.ofRows
private theorem box27686_3_gram594_left_eq : splitChild? row27686Orientation.signs box27686_3_gram560_right 0 0 1 7 (-86208089128673) false = box27686_3_gram594_left := by decide +kernel

private def box27686_3_gram594_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram560_right 0 0 1 7 (-86208089128673) true).map Grid.toRows)
private def box27686_3_gram594_right : Option (Grid 12) := box27686_3_gram594_rightRows.map Grid.ofRows
private theorem box27686_3_gram594_right_eq : splitChild? row27686Orientation.signs box27686_3_gram560_right 0 0 1 7 (-86208089128673) true = box27686_3_gram594_right := by decide +kernel

private def box27686_3_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram594_left.bind (run row27686Orientation.signs 9 0x95415041403143714351a941a47154717031))).map Grid.toRows)
private def box27686_3_gram595_run0 : Option (Grid 12) := box27686_3_gram595_run0Rows.map Grid.ofRows
private theorem box27686_3_gram595_run0_eq : (box27686_3_gram594_left.bind (run row27686Orientation.signs 9 0x95415041403143714351a941a47154717031)) = box27686_3_gram595_run0 := by decide +kernel

private theorem box27686_3_gram595_run : box27686_3_gram594_left.bind (run row27686Orientation.signs 9 0x95415041403143714351a941a47154717031) = box27686_3_gram595_run0 :=
  box27686_3_gram595_run0_eq

private def box27686_3_gram595_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram595_run0 0 0 1 10 (133535555458154) false).map Grid.toRows)
private def box27686_3_gram595_left : Option (Grid 12) := box27686_3_gram595_leftRows.map Grid.ofRows
private theorem box27686_3_gram595_left_eq : splitChild? row27686Orientation.signs box27686_3_gram595_run0 0 0 1 10 (133535555458154) false = box27686_3_gram595_left := by decide +kernel

private def box27686_3_gram595_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram595_run0 0 0 1 10 (133535555458154) true).map Grid.toRows)
private def box27686_3_gram595_right : Option (Grid 12) := box27686_3_gram595_rightRows.map Grid.ofRows
private theorem box27686_3_gram595_right_eq : splitChild? row27686Orientation.signs box27686_3_gram595_run0 0 0 1 10 (133535555458154) true = box27686_3_gram595_right := by decide +kernel

private def box27686_3_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram595_left.bind (run row27686Orientation.signs 28 0xa094a08490839873a09180919731a49084909174a9839783847198a084a0983084a58493a9838573807387a1a94087a3a073a341a471a051))).map Grid.toRows)
private def box27686_3_gram596_run0 : Option (Grid 12) := box27686_3_gram596_run0Rows.map Grid.ofRows
private theorem box27686_3_gram596_run0_eq : (box27686_3_gram595_left.bind (run row27686Orientation.signs 28 0xa094a08490839873a09180919731a49084909174a9839783847198a084a0983084a58493a9838573807387a1a94087a3a073a341a471a051)) = box27686_3_gram596_run0 := by decide +kernel

private theorem box27686_3_gram596_run : box27686_3_gram595_left.bind (run row27686Orientation.signs 28 0xa094a08490839873a09180919731a49084909174a9839783847198a084a0983084a58493a9838573807387a1a94087a3a073a341a471a051) = box27686_3_gram596_run0 :=
  box27686_3_gram596_run0_eq

def box27686_3_gram596 : Tree 12 := .close 28 0xa094a08490839873a09180919731a49084909174a9839783847198a084a0983084a58493a9838573807387a1a94087a3a073a341a471a051
private theorem box27686_3_gram596_checked : box27686_3_gram596.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram595_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram596_run (by decide +kernel)

private def box27686_3_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram595_right.bind (run row27686Orientation.signs 10 0x927498a3a34142a0a940a273a073a471a051a341))).map Grid.toRows)
private def box27686_3_gram597_run0 : Option (Grid 12) := box27686_3_gram597_run0Rows.map Grid.ofRows
private theorem box27686_3_gram597_run0_eq : (box27686_3_gram595_right.bind (run row27686Orientation.signs 10 0x927498a3a34142a0a940a273a073a471a051a341)) = box27686_3_gram597_run0 := by decide +kernel

private theorem box27686_3_gram597_run : box27686_3_gram595_right.bind (run row27686Orientation.signs 10 0x927498a3a34142a0a940a273a073a471a051a341) = box27686_3_gram597_run0 :=
  box27686_3_gram597_run0_eq

private def box27686_3_gram597_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram597_run0 0 0 3 7 (47006963527554) false).map Grid.toRows)
private def box27686_3_gram597_left : Option (Grid 12) := box27686_3_gram597_leftRows.map Grid.ofRows
private theorem box27686_3_gram597_left_eq : splitChild? row27686Orientation.signs box27686_3_gram597_run0 0 0 3 7 (47006963527554) false = box27686_3_gram597_left := by decide +kernel

private def box27686_3_gram597_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram597_run0 0 0 3 7 (47006963527554) true).map Grid.toRows)
private def box27686_3_gram597_right : Option (Grid 12) := box27686_3_gram597_rightRows.map Grid.ofRows
private theorem box27686_3_gram597_right_eq : splitChild? row27686Orientation.signs box27686_3_gram597_run0 0 0 3 7 (47006963527554) true = box27686_3_gram597_right := by decide +kernel

private def box27686_3_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram597_left.bind (run row27686Orientation.signs 18 0xa27332a098408493a27332a09840a27380734031327084a787a38493a073507343717031))).map Grid.toRows)
private def box27686_3_gram598_run0 : Option (Grid 12) := box27686_3_gram598_run0Rows.map Grid.ofRows
private theorem box27686_3_gram598_run0_eq : (box27686_3_gram597_left.bind (run row27686Orientation.signs 18 0xa27332a098408493a27332a09840a27380734031327084a787a38493a073507343717031)) = box27686_3_gram598_run0 := by decide +kernel

private theorem box27686_3_gram598_run : box27686_3_gram597_left.bind (run row27686Orientation.signs 18 0xa27332a098408493a27332a09840a27380734031327084a787a38493a073507343717031) = box27686_3_gram598_run0 :=
  box27686_3_gram598_run0_eq

private def box27686_3_gram598_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram598_run0 0 0 1 10 (145367422040525) false).map Grid.toRows)
private def box27686_3_gram598_left : Option (Grid 12) := box27686_3_gram598_leftRows.map Grid.ofRows
private theorem box27686_3_gram598_left_eq : splitChild? row27686Orientation.signs box27686_3_gram598_run0 0 0 1 10 (145367422040525) false = box27686_3_gram598_left := by decide +kernel

private def box27686_3_gram598_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram598_run0 0 0 1 10 (145367422040525) true).map Grid.toRows)
private def box27686_3_gram598_right : Option (Grid 12) := box27686_3_gram598_rightRows.map Grid.ofRows
private theorem box27686_3_gram598_right_eq : splitChild? row27686Orientation.signs box27686_3_gram598_run0 0 0 1 10 (145367422040525) true = box27686_3_gram598_right := by decide +kernel

private def box27686_3_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram598_left.bind (run row27686Orientation.signs 12 0xa09490a3a983a073a34198a0a49080a3a983a471a051a341))).map Grid.toRows)
private def box27686_3_gram599_run0 : Option (Grid 12) := box27686_3_gram599_run0Rows.map Grid.ofRows
private theorem box27686_3_gram599_run0_eq : (box27686_3_gram598_left.bind (run row27686Orientation.signs 12 0xa09490a3a983a073a34198a0a49080a3a983a471a051a341)) = box27686_3_gram599_run0 := by decide +kernel

private theorem box27686_3_gram599_run : box27686_3_gram598_left.bind (run row27686Orientation.signs 12 0xa09490a3a983a073a34198a0a49080a3a983a471a051a341) = box27686_3_gram599_run0 :=
  box27686_3_gram599_run0_eq

def box27686_3_gram599 : Tree 12 := .close 12 0xa09490a3a983a073a34198a0a49080a3a983a471a051a341
private theorem box27686_3_gram599_checked : box27686_3_gram599.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram598_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram599_run (by decide +kernel)

private def box27686_3_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram598_right.bind (run row27686Orientation.signs 32 0x96b898b696a595a3a983987396729562a651a341a621862192a0a490a940974043a782a761a587a390a370a387938193a98398739573a2738273527391732173a073a341a62132a0a490a940974097a387a375a390a3a983a2732173a0735371a34198a032a0a940984084a761a5a983a273a07375a1a471a051a34132a0))).map Grid.toRows)
private def box27686_3_gram600_run0 : Option (Grid 12) := box27686_3_gram600_run0Rows.map Grid.ofRows
private theorem box27686_3_gram600_run0_eq : (box27686_3_gram598_right.bind (run row27686Orientation.signs 32 0x96b898b696a595a3a983987396729562a651a341a621862192a0a490a940974043a782a761a587a390a370a387938193a98398739573a2738273527391732173a073a341a62132a0a490a940974097a387a375a390a3a983a2732173a0735371a34198a032a0a940984084a761a5a983a273a07375a1a471a051a34132a0)) = box27686_3_gram600_run0 := by decide +kernel

private def box27686_3_gram600_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram600_run0.bind (run row27686Orientation.signs 31 0x96b898b696a595a3a983987396729562a651a341a621862192a0a490a940974043a782a761a587a390a370a387938193a98398739573a273827352739173))).map Grid.toRows)
private def box27686_3_gram600_run32 : Option (Grid 12) := box27686_3_gram600_run32Rows.map Grid.ofRows
private theorem box27686_3_gram600_run32_eq : (box27686_3_gram600_run0.bind (run row27686Orientation.signs 31 0x96b898b696a595a3a983987396729562a651a341a621862192a0a490a940974043a782a761a587a390a370a387938193a98398739573a273827352739173)) = box27686_3_gram600_run32 := by decide +kernel

private theorem box27686_3_gram600_run : box27686_3_gram598_right.bind (run row27686Orientation.signs 63 0x96b898b696a595a3a983987396729562a651a341a621862192a0a490a940974043a782a761a587a390a370a387938193a98398739573a2738273527391732173a073a341a62132a0a490a940974097a387a375a390a3a983a2732173a0735371a34198a032a0a940984084a761a5a983a273a07375a1a471a051a34132a0) = box27686_3_gram600_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x96b898b696a595a3a983987396729562a651a341a621862192a0a490a940974043a782a761a587a390a370a387938193a98398739573a2738273527391732173a073a341a62132a0a490a940974097a387a375a390a3a983a2732173a0735371a34198a032a0a940984084a761a5a983a273a07375a1a471a051a34132a0 box27686_3_gram600_run0_eq (box27686_3_gram600_run32_eq)

def box27686_3_gram600 : Tree 12 := .close 63 0x96b898b696a595a3a983987396729562a651a341a621862192a0a490a940974043a782a761a587a390a370a387938193a98398739573a2738273527391732173a073a341a62132a0a490a940974097a387a375a390a3a983a2732173a0735371a34198a032a0a940984084a761a5a983a273a07375a1a471a051a34132a0
private theorem box27686_3_gram600_checked : box27686_3_gram600.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram598_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram600_run (by decide +kernel)

def box27686_3_gram598 : Tree 12 := .split 18 0xa27332a098408493a27332a09840a27380734031327084a787a38493a073507343717031 1 10 (145367422040525) box27686_3_gram599 box27686_3_gram600
private theorem box27686_3_gram598_checked : box27686_3_gram598.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram597_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram598_run box27686_3_gram598_left_eq box27686_3_gram598_right_eq box27686_3_gram599_checked box27686_3_gram600_checked

private def box27686_3_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram597_right.bind (run row27686Orientation.signs 19 0xa490a983a073a3419840849384a0a940a07380734031984084a787a384938073507343717031))).map Grid.toRows)
private def box27686_3_gram601_run0 : Option (Grid 12) := box27686_3_gram601_run0Rows.map Grid.ofRows
private theorem box27686_3_gram601_run0_eq : (box27686_3_gram597_right.bind (run row27686Orientation.signs 19 0xa490a983a073a3419840849384a0a940a07380734031984084a787a384938073507343717031)) = box27686_3_gram601_run0 := by decide +kernel

private theorem box27686_3_gram601_run : box27686_3_gram597_right.bind (run row27686Orientation.signs 19 0xa490a983a073a3419840849384a0a940a07380734031984084a787a384938073507343717031) = box27686_3_gram601_run0 :=
  box27686_3_gram601_run0_eq

private def box27686_3_gram601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram601_run0 0 0 1 10 (145367422040525) false).map Grid.toRows)
private def box27686_3_gram601_left : Option (Grid 12) := box27686_3_gram601_leftRows.map Grid.ofRows
private theorem box27686_3_gram601_left_eq : splitChild? row27686Orientation.signs box27686_3_gram601_run0 0 0 1 10 (145367422040525) false = box27686_3_gram601_left := by decide +kernel

private def box27686_3_gram601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram601_run0 0 0 1 10 (145367422040525) true).map Grid.toRows)
private def box27686_3_gram601_right : Option (Grid 12) := box27686_3_gram601_rightRows.map Grid.ofRows
private theorem box27686_3_gram601_right_eq : splitChild? row27686Orientation.signs box27686_3_gram601_run0 0 0 1 10 (145367422040525) true = box27686_3_gram601_right := by decide +kernel

private def box27686_3_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram601_left.bind (run row27686Orientation.signs 5 0xa09490a3a983a341a471))).map Grid.toRows)
private def box27686_3_gram602_run0 : Option (Grid 12) := box27686_3_gram602_run0Rows.map Grid.ofRows
private theorem box27686_3_gram602_run0_eq : (box27686_3_gram601_left.bind (run row27686Orientation.signs 5 0xa09490a3a983a341a471)) = box27686_3_gram602_run0 := by decide +kernel

private theorem box27686_3_gram602_run : box27686_3_gram601_left.bind (run row27686Orientation.signs 5 0xa09490a3a983a341a471) = box27686_3_gram602_run0 :=
  box27686_3_gram602_run0_eq

def box27686_3_gram602 : Tree 12 := .close 5 0xa09490a3a983a341a471
private theorem box27686_3_gram602_checked : box27686_3_gram602.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram601_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram602_run (by decide +kernel)

private def box27686_3_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram601_right.bind (run row27686Orientation.signs 21 0xa09490a3a983a073a3414031a49043a790a3a983a34198a0a490a94043a790a3a983a073a471a051a341))).map Grid.toRows)
private def box27686_3_gram603_run0 : Option (Grid 12) := box27686_3_gram603_run0Rows.map Grid.ofRows
private theorem box27686_3_gram603_run0_eq : (box27686_3_gram601_right.bind (run row27686Orientation.signs 21 0xa09490a3a983a073a3414031a49043a790a3a983a34198a0a490a94043a790a3a983a073a471a051a341)) = box27686_3_gram603_run0 := by decide +kernel

private theorem box27686_3_gram603_run : box27686_3_gram601_right.bind (run row27686Orientation.signs 21 0xa09490a3a983a073a3414031a49043a790a3a983a34198a0a490a94043a790a3a983a073a471a051a341) = box27686_3_gram603_run0 :=
  box27686_3_gram603_run0_eq

def box27686_3_gram603 : Tree 12 := .close 21 0xa09490a3a983a073a3414031a49043a790a3a983a34198a0a490a94043a790a3a983a073a471a051a341
private theorem box27686_3_gram603_checked : box27686_3_gram603.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram601_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram603_run (by decide +kernel)

def box27686_3_gram601 : Tree 12 := .split 19 0xa490a983a073a3419840849384a0a940a07380734031984084a787a384938073507343717031 1 10 (145367422040525) box27686_3_gram602 box27686_3_gram603
private theorem box27686_3_gram601_checked : box27686_3_gram601.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram597_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram601_run box27686_3_gram601_left_eq box27686_3_gram601_right_eq box27686_3_gram602_checked box27686_3_gram603_checked

def box27686_3_gram597 : Tree 12 := .split 10 0x927498a3a34142a0a940a273a073a471a051a341 3 7 (47006963527554) box27686_3_gram598 box27686_3_gram601
private theorem box27686_3_gram597_checked : box27686_3_gram597.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram595_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram597_run box27686_3_gram597_left_eq box27686_3_gram597_right_eq box27686_3_gram598_checked box27686_3_gram601_checked

def box27686_3_gram595 : Tree 12 := .split 9 0x95415041403143714351a941a47154717031 1 10 (133535555458154) box27686_3_gram596 box27686_3_gram597
private theorem box27686_3_gram595_checked : box27686_3_gram595.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram594_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram595_run box27686_3_gram595_left_eq box27686_3_gram595_right_eq box27686_3_gram596_checked box27686_3_gram597_checked

private def box27686_3_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram594_right.bind (run row27686Orientation.signs 6 0xa9414031437143a7a471a371))).map Grid.toRows)
private def box27686_3_gram604_run0 : Option (Grid 12) := box27686_3_gram604_run0Rows.map Grid.ofRows
private theorem box27686_3_gram604_run0_eq : (box27686_3_gram594_right.bind (run row27686Orientation.signs 6 0xa9414031437143a7a471a371)) = box27686_3_gram604_run0 := by decide +kernel

private theorem box27686_3_gram604_run : box27686_3_gram594_right.bind (run row27686Orientation.signs 6 0xa9414031437143a7a471a371) = box27686_3_gram604_run0 :=
  box27686_3_gram604_run0_eq

private def box27686_3_gram604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram604_run0 0 0 1 10 (133535555458154) false).map Grid.toRows)
private def box27686_3_gram604_left : Option (Grid 12) := box27686_3_gram604_leftRows.map Grid.ofRows
private theorem box27686_3_gram604_left_eq : splitChild? row27686Orientation.signs box27686_3_gram604_run0 0 0 1 10 (133535555458154) false = box27686_3_gram604_left := by decide +kernel

private def box27686_3_gram604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram604_run0 0 0 1 10 (133535555458154) true).map Grid.toRows)
private def box27686_3_gram604_right : Option (Grid 12) := box27686_3_gram604_rightRows.map Grid.ofRows
private theorem box27686_3_gram604_right_eq : splitChild? row27686Orientation.signs box27686_3_gram604_run0 0 0 1 10 (133535555458154) true = box27686_3_gram604_right := by decide +kernel

private def box27686_3_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram604_left.bind (run row27686Orientation.signs 6 0xa05150415471a34175a1a471))).map Grid.toRows)
private def box27686_3_gram605_run0 : Option (Grid 12) := box27686_3_gram605_run0Rows.map Grid.ofRows
private theorem box27686_3_gram605_run0_eq : (box27686_3_gram604_left.bind (run row27686Orientation.signs 6 0xa05150415471a34175a1a471)) = box27686_3_gram605_run0 := by decide +kernel

private theorem box27686_3_gram605_run : box27686_3_gram604_left.bind (run row27686Orientation.signs 6 0xa05150415471a34175a1a471) = box27686_3_gram605_run0 :=
  box27686_3_gram605_run0_eq

private def box27686_3_gram605_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram605_run0 0 0 3 7 (47006963527554) false).map Grid.toRows)
private def box27686_3_gram605_left : Option (Grid 12) := box27686_3_gram605_leftRows.map Grid.ofRows
private theorem box27686_3_gram605_left_eq : splitChild? row27686Orientation.signs box27686_3_gram605_run0 0 0 3 7 (47006963527554) false = box27686_3_gram605_left := by decide +kernel

private def box27686_3_gram605_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram605_run0 0 0 3 7 (47006963527554) true).map Grid.toRows)
private def box27686_3_gram605_right : Option (Grid 12) := box27686_3_gram605_rightRows.map Grid.ofRows
private theorem box27686_3_gram605_right_eq : splitChild? row27686Orientation.signs box27686_3_gram605_run0 0 0 3 7 (47006963527554) true = box27686_3_gram605_right := by decide +kernel

private def box27686_3_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram605_left.bind (run row27686Orientation.signs 32 0x8471874184a7874184a78741a4908493984084a7874184a78493a98397838741984084939840849384a0a94098408430a073807387a1a341403187a38493a37143717031))).map Grid.toRows)
private def box27686_3_gram606_run0 : Option (Grid 12) := box27686_3_gram606_run0Rows.map Grid.ofRows
private theorem box27686_3_gram606_run0_eq : (box27686_3_gram605_left.bind (run row27686Orientation.signs 32 0x8471874184a7874184a78741a4908493984084a7874184a78493a98397838741984084939840849384a0a94098408430a073807387a1a341403187a38493a37143717031)) = box27686_3_gram606_run0 := by decide +kernel

private def box27686_3_gram606_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram606_run0.bind (run row27686Orientation.signs 2 0x84718741))).map Grid.toRows)
private def box27686_3_gram606_run32 : Option (Grid 12) := box27686_3_gram606_run32Rows.map Grid.ofRows
private theorem box27686_3_gram606_run32_eq : (box27686_3_gram606_run0.bind (run row27686Orientation.signs 2 0x84718741)) = box27686_3_gram606_run32 := by decide +kernel

private theorem box27686_3_gram606_run : box27686_3_gram605_left.bind (run row27686Orientation.signs 34 0x8471874184a7874184a78741a4908493984084a7874184a78493a98397838741984084939840849384a0a94098408430a073807387a1a341403187a38493a37143717031) = box27686_3_gram606_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x8471874184a7874184a78741a4908493984084a7874184a78493a98397838741984084939840849384a0a94098408430a073807387a1a341403187a38493a37143717031 box27686_3_gram606_run0_eq (box27686_3_gram606_run32_eq)

private def box27686_3_gram606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram606_run32 0 0 1 7 (-74376222546302) false).map Grid.toRows)
private def box27686_3_gram606_left : Option (Grid 12) := box27686_3_gram606_leftRows.map Grid.ofRows
private theorem box27686_3_gram606_left_eq : splitChild? row27686Orientation.signs box27686_3_gram606_run32 0 0 1 7 (-74376222546302) false = box27686_3_gram606_left := by decide +kernel

private def box27686_3_gram606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram606_run32 0 0 1 7 (-74376222546302) true).map Grid.toRows)
private def box27686_3_gram606_right : Option (Grid 12) := box27686_3_gram606_rightRows.map Grid.ofRows
private theorem box27686_3_gram606_right_eq : splitChild? row27686Orientation.signs box27686_3_gram606_run32 0 0 1 7 (-74376222546302) true = box27686_3_gram606_right := by decide +kernel

private def box27686_3_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram606_left.bind (run row27686Orientation.signs 18 0x10a991a490a4a094a08491748493a9839173a073807387a1a4718471a371437187417031))).map Grid.toRows)
private def box27686_3_gram607_run0 : Option (Grid 12) := box27686_3_gram607_run0Rows.map Grid.ofRows
private theorem box27686_3_gram607_run0_eq : (box27686_3_gram606_left.bind (run row27686Orientation.signs 18 0x10a991a490a4a094a08491748493a9839173a073807387a1a4718471a371437187417031)) = box27686_3_gram607_run0 := by decide +kernel

private theorem box27686_3_gram607_run : box27686_3_gram606_left.bind (run row27686Orientation.signs 18 0x10a991a490a4a094a08491748493a9839173a073807387a1a4718471a371437187417031) = box27686_3_gram607_run0 :=
  box27686_3_gram607_run0_eq

def box27686_3_gram607 : Tree 12 := .close 18 0x10a991a490a4a094a08491748493a9839173a073807387a1a4718471a371437187417031
private theorem box27686_3_gram607_checked : box27686_3_gram607.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram606_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram607_run (by decide +kernel)

private def box27686_3_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram606_right.bind (run row27686Orientation.signs 27 0xa094a084a983a091809184a7a487a387a087917497839173807387a1874181738741403184a787a384938173a471a371437187417031))).map Grid.toRows)
private def box27686_3_gram608_run0 : Option (Grid 12) := box27686_3_gram608_run0Rows.map Grid.ofRows
private theorem box27686_3_gram608_run0_eq : (box27686_3_gram606_right.bind (run row27686Orientation.signs 27 0xa094a084a983a091809184a7a487a387a087917497839173807387a1874181738741403184a787a384938173a471a371437187417031)) = box27686_3_gram608_run0 := by decide +kernel

private theorem box27686_3_gram608_run : box27686_3_gram606_right.bind (run row27686Orientation.signs 27 0xa094a084a983a091809184a7a487a387a087917497839173807387a1874181738741403184a787a384938173a471a371437187417031) = box27686_3_gram608_run0 :=
  box27686_3_gram608_run0_eq

def box27686_3_gram608 : Tree 12 := .close 27 0xa094a084a983a091809184a7a487a387a087917497839173807387a1874181738741403184a787a384938173a471a371437187417031
private theorem box27686_3_gram608_checked : box27686_3_gram608.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram606_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram608_run (by decide +kernel)

def box27686_3_gram606 : Tree 12 := .split 34 0x8471874184a7874184a78741a4908493984084a7874184a78493a98397838741984084939840849384a0a94098408430a073807387a1a341403187a38493a37143717031 1 7 (-74376222546302) box27686_3_gram607 box27686_3_gram608
private theorem box27686_3_gram606_checked : box27686_3_gram606.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram605_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram606_run box27686_3_gram606_left_eq box27686_3_gram606_right_eq box27686_3_gram607_checked box27686_3_gram608_checked

private def box27686_3_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram605_right.bind (run row27686Orientation.signs 32 0x87a1874184908190981084a7719491749783807387a18091a4818741903181939173981091749783807387a187418193917398409174849397838073847187419840849398a084a0a94098408430807387a1403187a38493a983a073a37143717031))).map Grid.toRows)
private def box27686_3_gram609_run0 : Option (Grid 12) := box27686_3_gram609_run0Rows.map Grid.ofRows
private theorem box27686_3_gram609_run0_eq : (box27686_3_gram605_right.bind (run row27686Orientation.signs 32 0x87a1874184908190981084a7719491749783807387a18091a4818741903181939173981091749783807387a187418193917398409174849397838073847187419840849398a084a0a94098408430807387a1403187a38493a983a073a37143717031)) = box27686_3_gram609_run0 := by decide +kernel

private def box27686_3_gram609_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram609_run0.bind (run row27686Orientation.signs 17 0x87a1874184908190981084a7719491749783807387a18091a4818741903181939173))).map Grid.toRows)
private def box27686_3_gram609_run32 : Option (Grid 12) := box27686_3_gram609_run32Rows.map Grid.ofRows
private theorem box27686_3_gram609_run32_eq : (box27686_3_gram609_run0.bind (run row27686Orientation.signs 17 0x87a1874184908190981084a7719491749783807387a18091a4818741903181939173)) = box27686_3_gram609_run32 := by decide +kernel

private theorem box27686_3_gram609_run : box27686_3_gram605_right.bind (run row27686Orientation.signs 49 0x87a1874184908190981084a7719491749783807387a18091a4818741903181939173981091749783807387a187418193917398409174849397838073847187419840849398a084a0a94098408430807387a1403187a38493a983a073a37143717031) = box27686_3_gram609_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x87a1874184908190981084a7719491749783807387a18091a4818741903181939173981091749783807387a187418193917398409174849397838073847187419840849398a084a0a94098408430807387a1403187a38493a983a073a37143717031 box27686_3_gram609_run0_eq (box27686_3_gram609_run32_eq)

def box27686_3_gram609 : Tree 12 := .close 49 0x87a1874184908190981084a7719491749783807387a18091a4818741903181939173981091749783807387a187418193917398409174849397838073847187419840849398a084a0a94098408430807387a1403187a38493a983a073a37143717031
private theorem box27686_3_gram609_checked : box27686_3_gram609.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram605_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram609_run (by decide +kernel)

def box27686_3_gram605 : Tree 12 := .split 6 0xa05150415471a34175a1a471 3 7 (47006963527554) box27686_3_gram606 box27686_3_gram609
private theorem box27686_3_gram605_checked : box27686_3_gram605.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram604_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram605_run box27686_3_gram605_left_eq box27686_3_gram605_right_eq box27686_3_gram606_checked box27686_3_gram609_checked

private theorem box27686_3_gram610_run : box27686_3_gram604_right.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram604_right :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram604_right

private def box27686_3_gram610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram604_right 0 0 3 7 (47006963527554) false).map Grid.toRows)
private def box27686_3_gram610_left : Option (Grid 12) := box27686_3_gram610_leftRows.map Grid.ofRows
private theorem box27686_3_gram610_left_eq : splitChild? row27686Orientation.signs box27686_3_gram604_right 0 0 3 7 (47006963527554) false = box27686_3_gram610_left := by decide +kernel

private def box27686_3_gram610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram604_right 0 0 3 7 (47006963527554) true).map Grid.toRows)
private def box27686_3_gram610_right : Option (Grid 12) := box27686_3_gram610_rightRows.map Grid.ofRows
private theorem box27686_3_gram610_right_eq : splitChild? row27686Orientation.signs box27686_3_gram604_right 0 0 3 7 (47006963527554) true = box27686_3_gram610_right := by decide +kernel

private theorem box27686_3_gram611_run : box27686_3_gram610_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram610_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram610_left

private def box27686_3_gram611_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram610_left 0 0 1 7 (-74376222546302) false).map Grid.toRows)
private def box27686_3_gram611_left : Option (Grid 12) := box27686_3_gram611_leftRows.map Grid.ofRows
private theorem box27686_3_gram611_left_eq : splitChild? row27686Orientation.signs box27686_3_gram610_left 0 0 1 7 (-74376222546302) false = box27686_3_gram611_left := by decide +kernel

private def box27686_3_gram611_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram610_left 0 0 1 7 (-74376222546302) true).map Grid.toRows)
private def box27686_3_gram611_right : Option (Grid 12) := box27686_3_gram611_rightRows.map Grid.ofRows
private theorem box27686_3_gram611_right_eq : splitChild? row27686Orientation.signs box27686_3_gram610_left 0 0 1 7 (-74376222546302) true = box27686_3_gram611_right := by decide +kernel

private def box27686_3_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram611_left.bind (run row27686Orientation.signs 32 0x96b898b69873967186217621914061a5827376a2a62161a597a38793a983a6219840974061a597a384938073a6536352a940984084a787a38493a27352732173a073807363725371a3414031327087a3914375a1a471a37143717031))).map Grid.toRows)
private def box27686_3_gram612_run0 : Option (Grid 12) := box27686_3_gram612_run0Rows.map Grid.ofRows
private theorem box27686_3_gram612_run0_eq : (box27686_3_gram611_left.bind (run row27686Orientation.signs 32 0x96b898b69873967186217621914061a5827376a2a62161a597a38793a983a6219840974061a597a384938073a6536352a940984084a787a38493a27352732173a073807363725371a3414031327087a3914375a1a471a37143717031)) = box27686_3_gram612_run0 := by decide +kernel

private def box27686_3_gram612_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram612_run0.bind (run row27686Orientation.signs 14 0x96b898b69873967186217621914061a5827376a2a62161a597a38793))).map Grid.toRows)
private def box27686_3_gram612_run32 : Option (Grid 12) := box27686_3_gram612_run32Rows.map Grid.ofRows
private theorem box27686_3_gram612_run32_eq : (box27686_3_gram612_run0.bind (run row27686Orientation.signs 14 0x96b898b69873967186217621914061a5827376a2a62161a597a38793)) = box27686_3_gram612_run32 := by decide +kernel

private theorem box27686_3_gram612_run : box27686_3_gram611_left.bind (run row27686Orientation.signs 46 0x96b898b69873967186217621914061a5827376a2a62161a597a38793a983a6219840974061a597a384938073a6536352a940984084a787a38493a27352732173a073807363725371a3414031327087a3914375a1a471a37143717031) = box27686_3_gram612_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x96b898b69873967186217621914061a5827376a2a62161a597a38793a983a6219840974061a597a384938073a6536352a940984084a787a38493a27352732173a073807363725371a3414031327087a3914375a1a471a37143717031 box27686_3_gram612_run0_eq (box27686_3_gram612_run32_eq)

def box27686_3_gram612 : Tree 12 := .close 46 0x96b898b69873967186217621914061a5827376a2a62161a597a38793a983a6219840974061a597a384938073a6536352a940984084a787a38493a27352732173a073807363725371a3414031327087a3914375a1a471a37143717031
private theorem box27686_3_gram612_checked : box27686_3_gram612.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram611_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram612_run (by decide +kernel)

private def box27686_3_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram611_right.bind (run row27686Orientation.signs 32 0xa983a382826132a0a940984086b984a798b687a3a273a073a382873296718261862186b998b661a59671a6218621762161a5849376a2a621984061a5849382738073a6536352973198409740914084a787a38493a27352732173807363725371a34197314031327087a39143a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_3_gram613_run0 : Option (Grid 12) := box27686_3_gram613_run0Rows.map Grid.ofRows
private theorem box27686_3_gram613_run0_eq : (box27686_3_gram611_right.bind (run row27686Orientation.signs 32 0xa983a382826132a0a940984086b984a798b687a3a273a073a382873296718261862186b998b661a59671a6218621762161a5849376a2a621984061a5849382738073a6536352973198409740914084a787a38493a27352732173807363725371a34197314031327087a39143a07275a1a471a37143717031)) = box27686_3_gram613_run0 := by decide +kernel

private def box27686_3_gram613_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram613_run0.bind (run row27686Orientation.signs 28 0xa983a382826132a0a940984086b984a798b687a3a273a073a382873296718261862186b998b661a59671a6218621762161a5849376a2a621))).map Grid.toRows)
private def box27686_3_gram613_run32 : Option (Grid 12) := box27686_3_gram613_run32Rows.map Grid.ofRows
private theorem box27686_3_gram613_run32_eq : (box27686_3_gram613_run0.bind (run row27686Orientation.signs 28 0xa983a382826132a0a940984086b984a798b687a3a273a073a382873296718261862186b998b661a59671a6218621762161a5849376a2a621)) = box27686_3_gram613_run32 := by decide +kernel

private theorem box27686_3_gram613_run : box27686_3_gram611_right.bind (run row27686Orientation.signs 60 0xa983a382826132a0a940984086b984a798b687a3a273a073a382873296718261862186b998b661a59671a6218621762161a5849376a2a621984061a5849382738073a6536352973198409740914084a787a38493a27352732173807363725371a34197314031327087a39143a07275a1a471a37143717031) = box27686_3_gram613_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0xa983a382826132a0a940984086b984a798b687a3a273a073a382873296718261862186b998b661a59671a6218621762161a5849376a2a621984061a5849382738073a6536352973198409740914084a787a38493a27352732173807363725371a34197314031327087a39143a07275a1a471a37143717031 box27686_3_gram613_run0_eq (box27686_3_gram613_run32_eq)

def box27686_3_gram613 : Tree 12 := .close 60 0xa983a382826132a0a940984086b984a798b687a3a273a073a382873296718261862186b998b661a59671a6218621762161a5849376a2a621984061a5849382738073a6536352973198409740914084a787a38493a27352732173807363725371a34197314031327087a39143a07275a1a471a37143717031
private theorem box27686_3_gram613_checked : box27686_3_gram613.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram611_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram613_run (by decide +kernel)

def box27686_3_gram611 : Tree 12 := .split 0 0x0 1 7 (-74376222546302) box27686_3_gram612 box27686_3_gram613
private theorem box27686_3_gram611_checked : box27686_3_gram611.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram610_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram611_run box27686_3_gram611_left_eq box27686_3_gram611_right_eq box27686_3_gram612_checked box27686_3_gram613_checked

private theorem box27686_3_gram614_run : box27686_3_gram610_right.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram610_right :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram610_right

private def box27686_3_gram614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram610_right 0 0 1 7 (-74376222546302) false).map Grid.toRows)
private def box27686_3_gram614_left : Option (Grid 12) := box27686_3_gram614_leftRows.map Grid.ofRows
private theorem box27686_3_gram614_left_eq : splitChild? row27686Orientation.signs box27686_3_gram610_right 0 0 1 7 (-74376222546302) false = box27686_3_gram614_left := by decide +kernel

private def box27686_3_gram614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram610_right 0 0 1 7 (-74376222546302) true).map Grid.toRows)
private def box27686_3_gram614_right : Option (Grid 12) := box27686_3_gram614_rightRows.map Grid.ofRows
private theorem box27686_3_gram614_right_eq : splitChild? row27686Orientation.signs box27686_3_gram610_right 0 0 1 7 (-74376222546302) true = box27686_3_gram614_right := by decide +kernel

private def box27686_3_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram614_left.bind (run row27686Orientation.signs 25 0x81939873a94098409740914084a787a380a38493a3414031984084a787a38493a073807350739143a471a371437197317031))).map Grid.toRows)
private def box27686_3_gram615_run0 : Option (Grid 12) := box27686_3_gram615_run0Rows.map Grid.ofRows
private theorem box27686_3_gram615_run0_eq : (box27686_3_gram614_left.bind (run row27686Orientation.signs 25 0x81939873a94098409740914084a787a380a38493a3414031984084a787a38493a073807350739143a471a371437197317031)) = box27686_3_gram615_run0 := by decide +kernel

private theorem box27686_3_gram615_run : box27686_3_gram614_left.bind (run row27686Orientation.signs 25 0x81939873a94098409740914084a787a380a38493a3414031984084a787a38493a073807350739143a471a371437197317031) = box27686_3_gram615_run0 :=
  box27686_3_gram615_run0_eq

private def box27686_3_gram615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram615_run0 0 0 1 10 (145367422040525) false).map Grid.toRows)
private def box27686_3_gram615_left : Option (Grid 12) := box27686_3_gram615_leftRows.map Grid.ofRows
private theorem box27686_3_gram615_left_eq : splitChild? row27686Orientation.signs box27686_3_gram615_run0 0 0 1 10 (145367422040525) false = box27686_3_gram615_left := by decide +kernel

private def box27686_3_gram615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram615_run0 0 0 1 10 (145367422040525) true).map Grid.toRows)
private def box27686_3_gram615_right : Option (Grid 12) := box27686_3_gram615_rightRows.map Grid.ofRows
private theorem box27686_3_gram615_right_eq : splitChild? row27686Orientation.signs box27686_3_gram615_run0 0 0 1 10 (145367422040525) true = box27686_3_gram615_right := by decide +kernel

private def box27686_3_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram615_left.bind (run row27686Orientation.signs 13 0x10a991a490a4a094917490a3a9839783a07387a1a471a051a341))).map Grid.toRows)
private def box27686_3_gram616_run0 : Option (Grid 12) := box27686_3_gram616_run0Rows.map Grid.ofRows
private theorem box27686_3_gram616_run0_eq : (box27686_3_gram615_left.bind (run row27686Orientation.signs 13 0x10a991a490a4a094917490a3a9839783a07387a1a471a051a341)) = box27686_3_gram616_run0 := by decide +kernel

private theorem box27686_3_gram616_run : box27686_3_gram615_left.bind (run row27686Orientation.signs 13 0x10a991a490a4a094917490a3a9839783a07387a1a471a051a341) = box27686_3_gram616_run0 :=
  box27686_3_gram616_run0_eq

def box27686_3_gram616 : Tree 12 := .close 13 0x10a991a490a4a094917490a3a9839783a07387a1a471a051a341
private theorem box27686_3_gram616_checked : box27686_3_gram616.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram615_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram616_run (by decide +kernel)

private def box27686_3_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram615_right.bind (run row27686Orientation.signs 15 0x93a898a3a983a341a940984084a787a390a380a3a983a073a471a051a341))).map Grid.toRows)
private def box27686_3_gram617_run0 : Option (Grid 12) := box27686_3_gram617_run0Rows.map Grid.ofRows
private theorem box27686_3_gram617_run0_eq : (box27686_3_gram615_right.bind (run row27686Orientation.signs 15 0x93a898a3a983a341a940984084a787a390a380a3a983a073a471a051a341)) = box27686_3_gram617_run0 := by decide +kernel

private theorem box27686_3_gram617_run : box27686_3_gram615_right.bind (run row27686Orientation.signs 15 0x93a898a3a983a341a940984084a787a390a380a3a983a073a471a051a341) = box27686_3_gram617_run0 :=
  box27686_3_gram617_run0_eq

def box27686_3_gram617 : Tree 12 := .close 15 0x93a898a3a983a341a940984084a787a390a380a3a983a073a471a051a341
private theorem box27686_3_gram617_checked : box27686_3_gram617.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram615_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram617_run (by decide +kernel)

def box27686_3_gram615 : Tree 12 := .split 25 0x81939873a94098409740914084a787a380a38493a3414031984084a787a38493a073807350739143a471a371437197317031 1 10 (145367422040525) box27686_3_gram616 box27686_3_gram617
private theorem box27686_3_gram615_checked : box27686_3_gram615.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram614_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram615_run box27686_3_gram615_left_eq box27686_3_gram615_right_eq box27686_3_gram616_checked box27686_3_gram617_checked

private def box27686_3_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram614_right.bind (run row27686Orientation.signs 32 0x409884a798b687a380a3a073a38287329671826186b998b661a596719731a62186217621984061a5849376a2a62198409740914061a5a62161a5a653635282738073637284a787a3a273527321737653637253719741a34140313270914375a1a471a37143717031))).map Grid.toRows)
private def box27686_3_gram618_run0 : Option (Grid 12) := box27686_3_gram618_run0Rows.map Grid.ofRows
private theorem box27686_3_gram618_run0_eq : (box27686_3_gram614_right.bind (run row27686Orientation.signs 32 0x409884a798b687a380a3a073a38287329671826186b998b661a596719731a62186217621984061a5849376a2a62198409740914061a5a62161a5a653635282738073637284a787a3a273527321737653637253719741a34140313270914375a1a471a37143717031)) = box27686_3_gram618_run0 := by decide +kernel

private def box27686_3_gram618_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram618_run0.bind (run row27686Orientation.signs 20 0x409884a798b687a380a3a073a38287329671826186b998b661a596719731a62186217621984061a5))).map Grid.toRows)
private def box27686_3_gram618_run32 : Option (Grid 12) := box27686_3_gram618_run32Rows.map Grid.ofRows
private theorem box27686_3_gram618_run32_eq : (box27686_3_gram618_run0.bind (run row27686Orientation.signs 20 0x409884a798b687a380a3a073a38287329671826186b998b661a596719731a62186217621984061a5)) = box27686_3_gram618_run32 := by decide +kernel

private theorem box27686_3_gram618_run : box27686_3_gram614_right.bind (run row27686Orientation.signs 52 0x409884a798b687a380a3a073a38287329671826186b998b661a596719731a62186217621984061a5849376a2a62198409740914061a5a62161a5a653635282738073637284a787a3a273527321737653637253719741a34140313270914375a1a471a37143717031) = box27686_3_gram618_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x409884a798b687a380a3a073a38287329671826186b998b661a596719731a62186217621984061a5849376a2a62198409740914061a5a62161a5a653635282738073637284a787a3a273527321737653637253719741a34140313270914375a1a471a37143717031 box27686_3_gram618_run0_eq (box27686_3_gram618_run32_eq)

def box27686_3_gram618 : Tree 12 := .close 52 0x409884a798b687a380a3a073a38287329671826186b998b661a596719731a62186217621984061a5849376a2a62198409740914061a5a62161a5a653635282738073637284a787a3a273527321737653637253719741a34140313270914375a1a471a37143717031
private theorem box27686_3_gram618_checked : box27686_3_gram618.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram614_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram618_run (by decide +kernel)

def box27686_3_gram614 : Tree 12 := .split 0 0x0 1 7 (-74376222546302) box27686_3_gram615 box27686_3_gram618
private theorem box27686_3_gram614_checked : box27686_3_gram614.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram610_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram614_run box27686_3_gram614_left_eq box27686_3_gram614_right_eq box27686_3_gram615_checked box27686_3_gram618_checked

def box27686_3_gram610 : Tree 12 := .split 0 0x0 3 7 (47006963527554) box27686_3_gram611 box27686_3_gram614
private theorem box27686_3_gram610_checked : box27686_3_gram610.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram604_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram610_run box27686_3_gram610_left_eq box27686_3_gram610_right_eq box27686_3_gram611_checked box27686_3_gram614_checked

def box27686_3_gram604 : Tree 12 := .split 6 0xa9414031437143a7a471a371 1 10 (133535555458154) box27686_3_gram605 box27686_3_gram610
private theorem box27686_3_gram604_checked : box27686_3_gram604.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram594_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram604_run box27686_3_gram604_left_eq box27686_3_gram604_right_eq box27686_3_gram605_checked box27686_3_gram610_checked

def box27686_3_gram594 : Tree 12 := .split 0 0x0 1 7 (-86208089128673) box27686_3_gram595 box27686_3_gram604
theorem box27686_3_gram594_checked : box27686_3_gram594.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram560_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram594_run box27686_3_gram594_left_eq box27686_3_gram594_right_eq box27686_3_gram595_checked box27686_3_gram604_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
