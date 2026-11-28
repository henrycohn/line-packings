module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box09.Bounds

/-! # Gram checks for row 27785 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram22_right.bind (run row27785Orientation.signs 1 0xa784))).map Grid.toRows)
private def box27785_9_gram36_run0 : Option (Grid 12) := box27785_9_gram36_run0Rows.map Grid.ofRows
private theorem box27785_9_gram36_run0_eq : (box27785_9_gram22_right.bind (run row27785Orientation.signs 1 0xa784)) = box27785_9_gram36_run0 := by decide +kernel

private theorem box27785_9_gram36_run : box27785_9_gram22_right.bind (run row27785Orientation.signs 1 0xa784) = box27785_9_gram36_run0 :=
  box27785_9_gram36_run0_eq

private def box27785_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram36_run0 0 0 3 4 (106029984102529) false).map Grid.toRows)
private def box27785_9_gram36_left : Option (Grid 12) := box27785_9_gram36_leftRows.map Grid.ofRows
private theorem box27785_9_gram36_left_eq : splitChild? row27785Orientation.signs box27785_9_gram36_run0 0 0 3 4 (106029984102529) false = box27785_9_gram36_left := by decide +kernel

private def box27785_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram36_run0 0 0 3 4 (106029984102529) true).map Grid.toRows)
private def box27785_9_gram36_right : Option (Grid 12) := box27785_9_gram36_rightRows.map Grid.ofRows
private theorem box27785_9_gram36_right_eq : splitChild? row27785Orientation.signs box27785_9_gram36_run0 0 0 3 4 (106029984102529) true = box27785_9_gram36_right := by decide +kernel

private def box27785_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram36_left.bind (run row27785Orientation.signs 10 0xa043a0419840a184b193a1939143804354314031))).map Grid.toRows)
private def box27785_9_gram37_run0 : Option (Grid 12) := box27785_9_gram37_run0Rows.map Grid.ofRows
private theorem box27785_9_gram37_run0_eq : (box27785_9_gram36_left.bind (run row27785Orientation.signs 10 0xa043a0419840a184b193a1939143804354314031)) = box27785_9_gram37_run0 := by decide +kernel

private theorem box27785_9_gram37_run : box27785_9_gram36_left.bind (run row27785Orientation.signs 10 0xa043a0419840a184b193a1939143804354314031) = box27785_9_gram37_run0 :=
  box27785_9_gram37_run0_eq

private def box27785_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram37_run0 0 0 4 8 (-76356596274367) false).map Grid.toRows)
private def box27785_9_gram37_left : Option (Grid 12) := box27785_9_gram37_leftRows.map Grid.ofRows
private theorem box27785_9_gram37_left_eq : splitChild? row27785Orientation.signs box27785_9_gram37_run0 0 0 4 8 (-76356596274367) false = box27785_9_gram37_left := by decide +kernel

private def box27785_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram37_run0 0 0 4 8 (-76356596274367) true).map Grid.toRows)
private def box27785_9_gram37_right : Option (Grid 12) := box27785_9_gram37_rightRows.map Grid.ofRows
private theorem box27785_9_gram37_right_eq : splitChild? row27785Orientation.signs box27785_9_gram37_run0 0 0 4 8 (-76356596274367) true = box27785_9_gram37_right := by decide +kernel

private def box27785_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram37_left.bind (run row27785Orientation.signs 14 0x54a1827121808270a28771a470a4a784b384b184a184a08481939843))).map Grid.toRows)
private def box27785_9_gram38_run0 : Option (Grid 12) := box27785_9_gram38_run0Rows.map Grid.ofRows
private theorem box27785_9_gram38_run0_eq : (box27785_9_gram37_left.bind (run row27785Orientation.signs 14 0x54a1827121808270a28771a470a4a784b384b184a184a08481939843)) = box27785_9_gram38_run0 := by decide +kernel

private theorem box27785_9_gram38_run : box27785_9_gram37_left.bind (run row27785Orientation.signs 14 0x54a1827121808270a28771a470a4a784b384b184a184a08481939843) = box27785_9_gram38_run0 :=
  box27785_9_gram38_run0_eq

private def box27785_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram38_run0 0 0 3 4 (96281288155332) false).map Grid.toRows)
private def box27785_9_gram38_left : Option (Grid 12) := box27785_9_gram38_leftRows.map Grid.ofRows
private theorem box27785_9_gram38_left_eq : splitChild? row27785Orientation.signs box27785_9_gram38_run0 0 0 3 4 (96281288155332) false = box27785_9_gram38_left := by decide +kernel

private def box27785_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram38_run0 0 0 3 4 (96281288155332) true).map Grid.toRows)
private def box27785_9_gram38_right : Option (Grid 12) := box27785_9_gram38_rightRows.map Grid.ofRows
private theorem box27785_9_gram38_right_eq : splitChild? row27785Orientation.signs box27785_9_gram38_run0 0 0 3 4 (96281288155332) true = box27785_9_gram38_right := by decide +kernel

private def box27785_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram38_left.bind (run row27785Orientation.signs 19 0x21b6617575a454a3b19376b2b781b28182712180b398b19861a5a38481939843914380435431))).map Grid.toRows)
private def box27785_9_gram39_run0 : Option (Grid 12) := box27785_9_gram39_run0Rows.map Grid.ofRows
private theorem box27785_9_gram39_run0_eq : (box27785_9_gram38_left.bind (run row27785Orientation.signs 19 0x21b6617575a454a3b19376b2b781b28182712180b398b19861a5a38481939843914380435431)) = box27785_9_gram39_run0 := by decide +kernel

private theorem box27785_9_gram39_run : box27785_9_gram38_left.bind (run row27785Orientation.signs 19 0x21b6617575a454a3b19376b2b781b28182712180b398b19861a5a38481939843914380435431) = box27785_9_gram39_run0 :=
  box27785_9_gram39_run0_eq

def box27785_9_gram39 : Tree 12 := .close 19 0x21b6617575a454a3b19376b2b781b28182712180b398b19861a5a38481939843914380435431
private theorem box27785_9_gram39_checked : box27785_9_gram39.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram38_left = true :=
  Tree.checkToFrom_close_eq box27785_9_gram39_run (by decide +kernel)

private def box27785_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram38_right.bind (run row27785Orientation.signs 32 0x7152753252b6b57652a3a273b562b5717621b2a832756175a2536152753252b6b571b7a8ba8452a3a27376b27532b2815341b4903270ba4052b675a47384b08454a352a3b193a273b2818271b541b4902180327073a470a4b384a3847384b084a084b1938193b08398439143a043904380434031))).map Grid.toRows)
private def box27785_9_gram40_run0 : Option (Grid 12) := box27785_9_gram40_run0Rows.map Grid.ofRows
private theorem box27785_9_gram40_run0_eq : (box27785_9_gram38_right.bind (run row27785Orientation.signs 32 0x7152753252b6b57652a3a273b562b5717621b2a832756175a2536152753252b6b571b7a8ba8452a3a27376b27532b2815341b4903270ba4052b675a47384b08454a352a3b193a273b2818271b541b4902180327073a470a4b384a3847384b084a084b1938193b08398439143a043904380434031)) = box27785_9_gram40_run0 := by decide +kernel

private def box27785_9_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram40_run0.bind (run row27785Orientation.signs 26 0x7152753252b6b57652a3a273b562b5717621b2a832756175a2536152753252b6b571b7a8ba8452a3a27376b27532b2815341b490))).map Grid.toRows)
private def box27785_9_gram40_run32 : Option (Grid 12) := box27785_9_gram40_run32Rows.map Grid.ofRows
private theorem box27785_9_gram40_run32_eq : (box27785_9_gram40_run0.bind (run row27785Orientation.signs 26 0x7152753252b6b57652a3a273b562b5717621b2a832756175a2536152753252b6b571b7a8ba8452a3a27376b27532b2815341b490)) = box27785_9_gram40_run32 := by decide +kernel

private theorem box27785_9_gram40_run : box27785_9_gram38_right.bind (run row27785Orientation.signs 58 0x7152753252b6b57652a3a273b562b5717621b2a832756175a2536152753252b6b571b7a8ba8452a3a27376b27532b2815341b4903270ba4052b675a47384b08454a352a3b193a273b2818271b541b4902180327073a470a4b384a3847384b084a084b1938193b08398439143a043904380434031) = box27785_9_gram40_run32 :=
  run_from_eq row27785Orientation.signs 32 26 0x7152753252b6b57652a3a273b562b5717621b2a832756175a2536152753252b6b571b7a8ba8452a3a27376b27532b2815341b4903270ba4052b675a47384b08454a352a3b193a273b2818271b541b4902180327073a470a4b384a3847384b084a084b1938193b08398439143a043904380434031 box27785_9_gram40_run0_eq (box27785_9_gram40_run32_eq)

def box27785_9_gram40 : Tree 12 := .close 58 0x7152753252b6b57652a3a273b562b5717621b2a832756175a2536152753252b6b571b7a8ba8452a3a27376b27532b2815341b4903270ba4052b675a47384b08454a352a3b193a273b2818271b541b4902180327073a470a4b384a3847384b084a084b1938193b08398439143a043904380434031
private theorem box27785_9_gram40_checked : box27785_9_gram40.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram38_right = true :=
  Tree.checkToFrom_close_eq box27785_9_gram40_run (by decide +kernel)

def box27785_9_gram38 : Tree 12 := .split 14 0x54a1827121808270a28771a470a4a784b384b184a184a08481939843 3 4 (96281288155332) box27785_9_gram39 box27785_9_gram40
private theorem box27785_9_gram38_checked : box27785_9_gram38.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram37_left = true :=
  Tree.checkToFrom_split_eq box27785_9_gram38_run box27785_9_gram38_left_eq box27785_9_gram38_right_eq box27785_9_gram39_checked box27785_9_gram40_checked

private def box27785_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram37_right.bind (run row27785Orientation.signs 32 0x43b5b394b384b481b490b576b1766175b072b781b2617621b17661757621752152b66175b571752152b6b571752152b6b281b571827152717621218075a470a454a390a3b7818271a0512180827061a571a470a450a4a784a384b184a184a0848193b08398438043))).map Grid.toRows)
private def box27785_9_gram41_run0 : Option (Grid 12) := box27785_9_gram41_run0Rows.map Grid.ofRows
private theorem box27785_9_gram41_run0_eq : (box27785_9_gram37_right.bind (run row27785Orientation.signs 32 0x43b5b394b384b481b490b576b1766175b072b781b2617621b17661757621752152b66175b571752152b6b571752152b6b281b571827152717621218075a470a454a390a3b7818271a0512180827061a571a470a450a4a784a384b184a184a0848193b08398438043)) = box27785_9_gram41_run0 := by decide +kernel

private def box27785_9_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram41_run0.bind (run row27785Orientation.signs 20 0x43b5b394b384b481b490b576b1766175b072b781b2617621b17661757621752152b66175b5717521))).map Grid.toRows)
private def box27785_9_gram41_run32 : Option (Grid 12) := box27785_9_gram41_run32Rows.map Grid.ofRows
private theorem box27785_9_gram41_run32_eq : (box27785_9_gram41_run0.bind (run row27785Orientation.signs 20 0x43b5b394b384b481b490b576b1766175b072b781b2617621b17661757621752152b66175b5717521)) = box27785_9_gram41_run32 := by decide +kernel

private theorem box27785_9_gram41_run : box27785_9_gram37_right.bind (run row27785Orientation.signs 52 0x43b5b394b384b481b490b576b1766175b072b781b2617621b17661757621752152b66175b571752152b6b571752152b6b281b571827152717621218075a470a454a390a3b7818271a0512180827061a571a470a450a4a784a384b184a184a0848193b08398438043) = box27785_9_gram41_run32 :=
  run_from_eq row27785Orientation.signs 32 20 0x43b5b394b384b481b490b576b1766175b072b781b2617621b17661757621752152b66175b571752152b6b571752152b6b281b571827152717621218075a470a454a390a3b7818271a0512180827061a571a470a450a4a784a384b184a184a0848193b08398438043 box27785_9_gram41_run0_eq (box27785_9_gram41_run32_eq)

def box27785_9_gram41 : Tree 12 := .close 52 0x43b5b394b384b481b490b576b1766175b072b781b2617621b17661757621752152b66175b571752152b6b571752152b6b281b571827152717621218075a470a454a390a3b7818271a0512180827061a571a470a450a4a784a384b184a184a0848193b08398438043
private theorem box27785_9_gram41_checked : box27785_9_gram41.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram37_right = true :=
  Tree.checkToFrom_close_eq box27785_9_gram41_run (by decide +kernel)

def box27785_9_gram37 : Tree 12 := .split 10 0xa043a0419840a184b193a1939143804354314031 4 8 (-76356596274367) box27785_9_gram38 box27785_9_gram41
private theorem box27785_9_gram37_checked : box27785_9_gram37.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram36_left = true :=
  Tree.checkToFrom_split_eq box27785_9_gram37_run box27785_9_gram37_left_eq box27785_9_gram37_right_eq box27785_9_gram38_checked box27785_9_gram41_checked

private def box27785_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram36_right.bind (run row27785Orientation.signs 10 0xa19797b4b490b08454a3b0839143904380434031))).map Grid.toRows)
private def box27785_9_gram42_run0 : Option (Grid 12) := box27785_9_gram42_run0Rows.map Grid.ofRows
private theorem box27785_9_gram42_run0_eq : (box27785_9_gram36_right.bind (run row27785Orientation.signs 10 0xa19797b4b490b08454a3b0839143904380434031)) = box27785_9_gram42_run0 := by decide +kernel

private theorem box27785_9_gram42_run : box27785_9_gram36_right.bind (run row27785Orientation.signs 10 0xa19797b4b490b08454a3b0839143904380434031) = box27785_9_gram42_run0 :=
  box27785_9_gram42_run0_eq

private def box27785_9_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram42_run0 0 0 4 8 (-76356596274367) false).map Grid.toRows)
private def box27785_9_gram42_left : Option (Grid 12) := box27785_9_gram42_leftRows.map Grid.ofRows
private theorem box27785_9_gram42_left_eq : splitChild? row27785Orientation.signs box27785_9_gram42_run0 0 0 4 8 (-76356596274367) false = box27785_9_gram42_left := by decide +kernel

private def box27785_9_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram42_run0 0 0 4 8 (-76356596274367) true).map Grid.toRows)
private def box27785_9_gram42_right : Option (Grid 12) := box27785_9_gram42_rightRows.map Grid.ofRows
private theorem box27785_9_gram42_right_eq : splitChild? row27785Orientation.signs box27785_9_gram42_run0 0 0 4 8 (-76356596274367) true = box27785_9_gram42_right := by decide +kernel

private def box27785_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram42_left.bind (run row27785Orientation.signs 10 0xa3b8ba84ba74a041b490a287a784a184b0848043))).map Grid.toRows)
private def box27785_9_gram43_run0 : Option (Grid 12) := box27785_9_gram43_run0Rows.map Grid.ofRows
private theorem box27785_9_gram43_run0_eq : (box27785_9_gram42_left.bind (run row27785Orientation.signs 10 0xa3b8ba84ba74a041b490a287a784a184b0848043)) = box27785_9_gram43_run0 := by decide +kernel

private theorem box27785_9_gram43_run : box27785_9_gram42_left.bind (run row27785Orientation.signs 10 0xa3b8ba84ba74a041b490a287a784a184b0848043) = box27785_9_gram43_run0 :=
  box27785_9_gram43_run0_eq

private def box27785_9_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram43_run0 0 0 3 4 (115778680049725) false).map Grid.toRows)
private def box27785_9_gram43_left : Option (Grid 12) := box27785_9_gram43_leftRows.map Grid.ofRows
private theorem box27785_9_gram43_left_eq : splitChild? row27785Orientation.signs box27785_9_gram43_run0 0 0 3 4 (115778680049725) false = box27785_9_gram43_left := by decide +kernel

private def box27785_9_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram43_run0 0 0 3 4 (115778680049725) true).map Grid.toRows)
private def box27785_9_gram43_right : Option (Grid 12) := box27785_9_gram43_rightRows.map Grid.ofRows
private theorem box27785_9_gram43_right_eq : splitChild? row27785Orientation.signs box27785_9_gram43_run0 0 0 3 4 (115778680049725) true = box27785_9_gram43_right := by decide +kernel

private def box27785_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram43_left.bind (run row27785Orientation.signs 30 0xa27364b7b7a8534132a0ba4054a3a273a04332a0a3b8a273607232a0ba4070a4a273a043a3b8ba84b490ba407384b0849143b043a043904380434031))).map Grid.toRows)
private def box27785_9_gram44_run0 : Option (Grid 12) := box27785_9_gram44_run0Rows.map Grid.ofRows
private theorem box27785_9_gram44_run0_eq : (box27785_9_gram43_left.bind (run row27785Orientation.signs 30 0xa27364b7b7a8534132a0ba4054a3a273a04332a0a3b8a273607232a0ba4070a4a273a043a3b8ba84b490ba407384b0849143b043a043904380434031)) = box27785_9_gram44_run0 := by decide +kernel

private theorem box27785_9_gram44_run : box27785_9_gram43_left.bind (run row27785Orientation.signs 30 0xa27364b7b7a8534132a0ba4054a3a273a04332a0a3b8a273607232a0ba4070a4a273a043a3b8ba84b490ba407384b0849143b043a043904380434031) = box27785_9_gram44_run0 :=
  box27785_9_gram44_run0_eq

private def box27785_9_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram44_run0 0 0 4 8 (-81660515215612) false).map Grid.toRows)
private def box27785_9_gram44_left : Option (Grid 12) := box27785_9_gram44_leftRows.map Grid.ofRows
private theorem box27785_9_gram44_left_eq : splitChild? row27785Orientation.signs box27785_9_gram44_run0 0 0 4 8 (-81660515215612) false = box27785_9_gram44_left := by decide +kernel

private def box27785_9_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram44_run0 0 0 4 8 (-81660515215612) true).map Grid.toRows)
private def box27785_9_gram44_right : Option (Grid 12) := box27785_9_gram44_rightRows.map Grid.ofRows
private theorem box27785_9_gram44_right_eq : splitChild? row27785Orientation.signs box27785_9_gram44_run0 0 0 4 8 (-81660515215612) true = box27785_9_gram44_right := by decide +kernel

private def box27785_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram44_left.bind (run row27785Orientation.signs 32 0x21b721a5b26552a3a273a253b562b27132a0213052b652a3a273b571b27132a0213075a3a27332a0a3b8b7a873a4ba84b193a27332a0b490a3b875a473a471a4ba84a784b3847384a184b084a273804332a0))).map Grid.toRows)
private def box27785_9_gram45_run0 : Option (Grid 12) := box27785_9_gram45_run0Rows.map Grid.ofRows
private theorem box27785_9_gram45_run0_eq : (box27785_9_gram44_left.bind (run row27785Orientation.signs 32 0x21b721a5b26552a3a273a253b562b27132a0213052b652a3a273b571b27132a0213075a3a27332a0a3b8b7a873a4ba84b193a27332a0b490a3b875a473a471a4ba84a784b3847384a184b084a273804332a0)) = box27785_9_gram45_run0 := by decide +kernel

private def box27785_9_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram45_run0.bind (run row27785Orientation.signs 9 0x21b721a5b26552a3a273a253b562b27132a0))).map Grid.toRows)
private def box27785_9_gram45_run32 : Option (Grid 12) := box27785_9_gram45_run32Rows.map Grid.ofRows
private theorem box27785_9_gram45_run32_eq : (box27785_9_gram45_run0.bind (run row27785Orientation.signs 9 0x21b721a5b26552a3a273a253b562b27132a0)) = box27785_9_gram45_run32 := by decide +kernel

private theorem box27785_9_gram45_run : box27785_9_gram44_left.bind (run row27785Orientation.signs 41 0x21b721a5b26552a3a273a253b562b27132a0213052b652a3a273b571b27132a0213075a3a27332a0a3b8b7a873a4ba84b193a27332a0b490a3b875a473a471a4ba84a784b3847384a184b084a273804332a0) = box27785_9_gram45_run32 :=
  run_from_eq row27785Orientation.signs 32 9 0x21b721a5b26552a3a273a253b562b27132a0213052b652a3a273b571b27132a0213075a3a27332a0a3b8b7a873a4ba84b193a27332a0b490a3b875a473a471a4ba84a784b3847384a184b084a273804332a0 box27785_9_gram45_run0_eq (box27785_9_gram45_run32_eq)

def box27785_9_gram45 : Tree 12 := .close 41 0x21b721a5b26552a3a273a253b562b27132a0213052b652a3a273b571b27132a0213075a3a27332a0a3b8b7a873a4ba84b193a27332a0b490a3b875a473a471a4ba84a784b3847384a184b084a273804332a0
private theorem box27785_9_gram45_checked : box27785_9_gram45.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram44_left = true :=
  Tree.checkToFrom_close_eq box27785_9_gram45_run (by decide +kernel)

private def box27785_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram44_right.bind (run row27785Orientation.signs 29 0xb06464726072706276b164b74287617571a475a3b193a1938270a940762061a560b475a473a470a4a784b384a3847384a184b084a08481438043))).map Grid.toRows)
private def box27785_9_gram46_run0 : Option (Grid 12) := box27785_9_gram46_run0Rows.map Grid.ofRows
private theorem box27785_9_gram46_run0_eq : (box27785_9_gram44_right.bind (run row27785Orientation.signs 29 0xb06464726072706276b164b74287617571a475a3b193a1938270a940762061a560b475a473a470a4a784b384a3847384a184b084a08481438043)) = box27785_9_gram46_run0 := by decide +kernel

private theorem box27785_9_gram46_run : box27785_9_gram44_right.bind (run row27785Orientation.signs 29 0xb06464726072706276b164b74287617571a475a3b193a1938270a940762061a560b475a473a470a4a784b384a3847384a184b084a08481438043) = box27785_9_gram46_run0 :=
  box27785_9_gram46_run0_eq

def box27785_9_gram46 : Tree 12 := .close 29 0xb06464726072706276b164b74287617571a475a3b193a1938270a940762061a560b475a473a470a4a784b384a3847384a184b084a08481438043
private theorem box27785_9_gram46_checked : box27785_9_gram46.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram44_right = true :=
  Tree.checkToFrom_close_eq box27785_9_gram46_run (by decide +kernel)

def box27785_9_gram44 : Tree 12 := .split 30 0xa27364b7b7a8534132a0ba4054a3a273a04332a0a3b8a273607232a0ba4070a4a273a043a3b8ba84b490ba407384b0849143b043a043904380434031 4 8 (-81660515215612) box27785_9_gram45 box27785_9_gram46
private theorem box27785_9_gram44_checked : box27785_9_gram44.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram43_left = true :=
  Tree.checkToFrom_split_eq box27785_9_gram44_run box27785_9_gram44_left_eq box27785_9_gram44_right_eq box27785_9_gram45_checked box27785_9_gram46_checked

private def box27785_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram43_right.bind (run row27785Orientation.signs 32 0xb562b571b24042b752b6b26575a352a342a3b193a273a253b043b5627532b571b27132a02130a3b8b7a852b671a4b394ba8452a3b273a273b57132a0b49075a3b193a193a273b043a04332a0a3b8b7a871a4b394ba84a193b083a2739031b4903270a94075a470a4b3847384b084a0849143b043a043904380434031))).map Grid.toRows)
private def box27785_9_gram47_run0 : Option (Grid 12) := box27785_9_gram47_run0Rows.map Grid.ofRows
private theorem box27785_9_gram47_run0_eq : (box27785_9_gram43_right.bind (run row27785Orientation.signs 32 0xb562b571b24042b752b6b26575a352a342a3b193a273a253b043b5627532b571b27132a02130a3b8b7a852b671a4b394ba8452a3b273a273b57132a0b49075a3b193a193a273b043a04332a0a3b8b7a871a4b394ba84a193b083a2739031b4903270a94075a470a4b3847384b084a0849143b043a043904380434031)) = box27785_9_gram47_run0 := by decide +kernel

private def box27785_9_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram47_run0.bind (run row27785Orientation.signs 30 0xb562b571b24042b752b6b26575a352a342a3b193a273a253b043b5627532b571b27132a02130a3b8b7a852b671a4b394ba8452a3b273a273b57132a0))).map Grid.toRows)
private def box27785_9_gram47_run32 : Option (Grid 12) := box27785_9_gram47_run32Rows.map Grid.ofRows
private theorem box27785_9_gram47_run32_eq : (box27785_9_gram47_run0.bind (run row27785Orientation.signs 30 0xb562b571b24042b752b6b26575a352a342a3b193a273a253b043b5627532b571b27132a02130a3b8b7a852b671a4b394ba8452a3b273a273b57132a0)) = box27785_9_gram47_run32 := by decide +kernel

private theorem box27785_9_gram47_run : box27785_9_gram43_right.bind (run row27785Orientation.signs 62 0xb562b571b24042b752b6b26575a352a342a3b193a273a253b043b5627532b571b27132a02130a3b8b7a852b671a4b394ba8452a3b273a273b57132a0b49075a3b193a193a273b043a04332a0a3b8b7a871a4b394ba84a193b083a2739031b4903270a94075a470a4b3847384b084a0849143b043a043904380434031) = box27785_9_gram47_run32 :=
  run_from_eq row27785Orientation.signs 32 30 0xb562b571b24042b752b6b26575a352a342a3b193a273a253b043b5627532b571b27132a02130a3b8b7a852b671a4b394ba8452a3b273a273b57132a0b49075a3b193a193a273b043a04332a0a3b8b7a871a4b394ba84a193b083a2739031b4903270a94075a470a4b3847384b084a0849143b043a043904380434031 box27785_9_gram47_run0_eq (box27785_9_gram47_run32_eq)

def box27785_9_gram47 : Tree 12 := .close 62 0xb562b571b24042b752b6b26575a352a342a3b193a273a253b043b5627532b571b27132a02130a3b8b7a852b671a4b394ba8452a3b273a273b57132a0b49075a3b193a193a273b043a04332a0a3b8b7a871a4b394ba84a193b083a2739031b4903270a94075a470a4b3847384b084a0849143b043a043904380434031
private theorem box27785_9_gram47_checked : box27785_9_gram47.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram43_right = true :=
  Tree.checkToFrom_close_eq box27785_9_gram47_run (by decide +kernel)

def box27785_9_gram43 : Tree 12 := .split 10 0xa3b8ba84ba74a041b490a287a784a184b0848043 3 4 (115778680049725) box27785_9_gram44 box27785_9_gram47
private theorem box27785_9_gram43_checked : box27785_9_gram43.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram42_left = true :=
  Tree.checkToFrom_split_eq box27785_9_gram43_run box27785_9_gram43_left_eq box27785_9_gram43_right_eq box27785_9_gram44_checked box27785_9_gram47_checked

private def box27785_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram42_right.bind (run row27785Orientation.signs 5 0xa041a28775a4a784a184))).map Grid.toRows)
private def box27785_9_gram48_run0 : Option (Grid 12) := box27785_9_gram48_run0Rows.map Grid.ofRows
private theorem box27785_9_gram48_run0_eq : (box27785_9_gram42_right.bind (run row27785Orientation.signs 5 0xa041a28775a4a784a184)) = box27785_9_gram48_run0 := by decide +kernel

private theorem box27785_9_gram48_run : box27785_9_gram42_right.bind (run row27785Orientation.signs 5 0xa041a28775a4a784a184) = box27785_9_gram48_run0 :=
  box27785_9_gram48_run0_eq

private def box27785_9_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram48_run0 0 0 3 4 (115778680049725) false).map Grid.toRows)
private def box27785_9_gram48_left : Option (Grid 12) := box27785_9_gram48_leftRows.map Grid.ofRows
private theorem box27785_9_gram48_left_eq : splitChild? row27785Orientation.signs box27785_9_gram48_run0 0 0 3 4 (115778680049725) false = box27785_9_gram48_left := by decide +kernel

private def box27785_9_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram48_run0 0 0 3 4 (115778680049725) true).map Grid.toRows)
private def box27785_9_gram48_right : Option (Grid 12) := box27785_9_gram48_rightRows.map Grid.ofRows
private theorem box27785_9_gram48_right_eq : splitChild? row27785Orientation.signs box27785_9_gram48_run0 0 0 3 4 (115778680049725) true = box27785_9_gram48_right := by decide +kernel

private def box27785_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram48_left.bind (run row27785Orientation.signs 32 0xa193a352a152a25132a052b652a3a273b562b571b27132a02180b7a852b671a4738475a352a3b193a193a273b571b271827153413270ba40b7a873a471a4ba84b384a384a184b08475a3a1938193984354a1b49021808270ba40a9409840a34070a47384a184b084a084b193b08391438143a043904380434031))).map Grid.toRows)
private def box27785_9_gram49_run0 : Option (Grid 12) := box27785_9_gram49_run0Rows.map Grid.ofRows
private theorem box27785_9_gram49_run0_eq : (box27785_9_gram48_left.bind (run row27785Orientation.signs 32 0xa193a352a152a25132a052b652a3a273b562b571b27132a02180b7a852b671a4738475a352a3b193a193a273b571b271827153413270ba40b7a873a471a4ba84b384a384a184b08475a3a1938193984354a1b49021808270ba40a9409840a34070a47384a184b084a084b193b08391438143a043904380434031)) = box27785_9_gram49_run0 := by decide +kernel

private def box27785_9_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram49_run0.bind (run row27785Orientation.signs 29 0xa193a352a152a25132a052b652a3a273b562b571b27132a02180b7a852b671a4738475a352a3b193a193a273b571b271827153413270ba40b7a8))).map Grid.toRows)
private def box27785_9_gram49_run32 : Option (Grid 12) := box27785_9_gram49_run32Rows.map Grid.ofRows
private theorem box27785_9_gram49_run32_eq : (box27785_9_gram49_run0.bind (run row27785Orientation.signs 29 0xa193a352a152a25132a052b652a3a273b562b571b27132a02180b7a852b671a4738475a352a3b193a193a273b571b271827153413270ba40b7a8)) = box27785_9_gram49_run32 := by decide +kernel

private theorem box27785_9_gram49_run : box27785_9_gram48_left.bind (run row27785Orientation.signs 61 0xa193a352a152a25132a052b652a3a273b562b571b27132a02180b7a852b671a4738475a352a3b193a193a273b571b271827153413270ba40b7a873a471a4ba84b384a384a184b08475a3a1938193984354a1b49021808270ba40a9409840a34070a47384a184b084a084b193b08391438143a043904380434031) = box27785_9_gram49_run32 :=
  run_from_eq row27785Orientation.signs 32 29 0xa193a352a152a25132a052b652a3a273b562b571b27132a02180b7a852b671a4738475a352a3b193a193a273b571b271827153413270ba40b7a873a471a4ba84b384a384a184b08475a3a1938193984354a1b49021808270ba40a9409840a34070a47384a184b084a084b193b08391438143a043904380434031 box27785_9_gram49_run0_eq (box27785_9_gram49_run32_eq)

def box27785_9_gram49 : Tree 12 := .close 61 0xa193a352a152a25132a052b652a3a273b562b571b27132a02180b7a852b671a4738475a352a3b193a193a273b571b271827153413270ba40b7a873a471a4ba84b384a384a184b08475a3a1938193984354a1b49021808270ba40a9409840a34070a47384a184b084a084b193b08391438143a043904380434031
private theorem box27785_9_gram49_checked : box27785_9_gram49.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram48_left = true :=
  Tree.checkToFrom_close_eq box27785_9_gram49_run (by decide +kernel)

private def box27785_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram48_right.bind (run row27785Orientation.signs 32 0xa193a27332a0a3b8b394ba84a27332a0b490a940a273b043a04332a0a3b8b394ba84b083a273b4903270ba4070a4b3847384b084a0849143b043a043904380434031))).map Grid.toRows)
private def box27785_9_gram50_run0 : Option (Grid 12) := box27785_9_gram50_run0Rows.map Grid.ofRows
private theorem box27785_9_gram50_run0_eq : (box27785_9_gram48_right.bind (run row27785Orientation.signs 32 0xa193a27332a0a3b8b394ba84a27332a0b490a940a273b043a04332a0a3b8b394ba84b083a273b4903270ba4070a4b3847384b084a0849143b043a043904380434031)) = box27785_9_gram50_run0 := by decide +kernel

private def box27785_9_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram50_run0.bind (run row27785Orientation.signs 1 0xa193))).map Grid.toRows)
private def box27785_9_gram50_run32 : Option (Grid 12) := box27785_9_gram50_run32Rows.map Grid.ofRows
private theorem box27785_9_gram50_run32_eq : (box27785_9_gram50_run0.bind (run row27785Orientation.signs 1 0xa193)) = box27785_9_gram50_run32 := by decide +kernel

private theorem box27785_9_gram50_run : box27785_9_gram48_right.bind (run row27785Orientation.signs 33 0xa193a27332a0a3b8b394ba84a27332a0b490a940a273b043a04332a0a3b8b394ba84b083a273b4903270ba4070a4b3847384b084a0849143b043a043904380434031) = box27785_9_gram50_run32 :=
  run_from_eq row27785Orientation.signs 32 1 0xa193a27332a0a3b8b394ba84a27332a0b490a940a273b043a04332a0a3b8b394ba84b083a273b4903270ba4070a4b3847384b084a0849143b043a043904380434031 box27785_9_gram50_run0_eq (box27785_9_gram50_run32_eq)

private def box27785_9_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram50_run32 0 0 4 8 (-71052677333122) false).map Grid.toRows)
private def box27785_9_gram50_left : Option (Grid 12) := box27785_9_gram50_leftRows.map Grid.ofRows
private theorem box27785_9_gram50_left_eq : splitChild? row27785Orientation.signs box27785_9_gram50_run32 0 0 4 8 (-71052677333122) false = box27785_9_gram50_left := by decide +kernel

private def box27785_9_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram50_run32 0 0 4 8 (-71052677333122) true).map Grid.toRows)
private def box27785_9_gram50_right : Option (Grid 12) := box27785_9_gram50_rightRows.map Grid.ofRows
private theorem box27785_9_gram50_right_eq : splitChild? row27785Orientation.signs box27785_9_gram50_run32 0 0 4 8 (-71052677333122) true = box27785_9_gram50_right := by decide +kernel

private def box27785_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram50_left.bind (run row27785Orientation.signs 32 0x52b652a3a273a253b562b57132a0b240a3b8b7a842b752b6b26571a4b394ba8475a352a342a3b193a193a273a253b043a0437532b571b27132a0b4902130a3b8b7a852b671a4b394ba8475a352a3b193a193b083a273a043b571b27132a0b4902130a3b8b7a871a4ba84a784b3847384a184b084a08475a3b193a2738143b043804332a0))).map Grid.toRows)
private def box27785_9_gram51_run0 : Option (Grid 12) := box27785_9_gram51_run0Rows.map Grid.ofRows
private theorem box27785_9_gram51_run0_eq : (box27785_9_gram50_left.bind (run row27785Orientation.signs 32 0x52b652a3a273a253b562b57132a0b240a3b8b7a842b752b6b26571a4b394ba8475a352a342a3b193a193a273a253b043a0437532b571b27132a0b4902130a3b8b7a852b671a4b394ba8475a352a3b193a193b083a273a043b571b27132a0b4902130a3b8b7a871a4ba84a784b3847384a184b084a08475a3b193a2738143b043804332a0)) = box27785_9_gram51_run0 := by decide +kernel

private def box27785_9_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram51_run0.bind (run row27785Orientation.signs 32 0x52b652a3a273a253b562b57132a0b240a3b8b7a842b752b6b26571a4b394ba8475a352a342a3b193a193a273a253b043a0437532b571b27132a0b4902130a3b8b7a852b6))).map Grid.toRows)
private def box27785_9_gram51_run32 : Option (Grid 12) := box27785_9_gram51_run32Rows.map Grid.ofRows
private theorem box27785_9_gram51_run32_eq : (box27785_9_gram51_run0.bind (run row27785Orientation.signs 32 0x52b652a3a273a253b562b57132a0b240a3b8b7a842b752b6b26571a4b394ba8475a352a342a3b193a193a273a253b043a0437532b571b27132a0b4902130a3b8b7a852b6)) = box27785_9_gram51_run32 := by decide +kernel

private def box27785_9_gram51_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram51_run32.bind (run row27785Orientation.signs 2 0x52b652a3))).map Grid.toRows)
private def box27785_9_gram51_run64 : Option (Grid 12) := box27785_9_gram51_run64Rows.map Grid.ofRows
private theorem box27785_9_gram51_run64_eq : (box27785_9_gram51_run32.bind (run row27785Orientation.signs 2 0x52b652a3)) = box27785_9_gram51_run64 := by decide +kernel

private theorem box27785_9_gram51_run : box27785_9_gram50_left.bind (run row27785Orientation.signs 66 0x52b652a3a273a253b562b57132a0b240a3b8b7a842b752b6b26571a4b394ba8475a352a342a3b193a193a273a253b043a0437532b571b27132a0b4902130a3b8b7a852b671a4b394ba8475a352a3b193a193b083a273a043b571b27132a0b4902130a3b8b7a871a4ba84a784b3847384a184b084a08475a3b193a2738143b043804332a0) = box27785_9_gram51_run64 :=
  run_from_eq row27785Orientation.signs 32 34 0x52b652a3a273a253b562b57132a0b240a3b8b7a842b752b6b26571a4b394ba8475a352a342a3b193a193a273a253b043a0437532b571b27132a0b4902130a3b8b7a852b671a4b394ba8475a352a3b193a193b083a273a043b571b27132a0b4902130a3b8b7a871a4ba84a784b3847384a184b084a08475a3b193a2738143b043804332a0 box27785_9_gram51_run0_eq (run_from_eq row27785Orientation.signs 32 2 0x52b652a3a273a253b562b57132a0b240a3b8b7a842b752b6b26571a4b394ba8475a352a342a3b193a193a273a253b043a0437532b571b27132a0b4902130a3b8b7a852b6 box27785_9_gram51_run32_eq (box27785_9_gram51_run64_eq))

def box27785_9_gram51 : Tree 12 := .close 66 0x52b652a3a273a253b562b57132a0b240a3b8b7a842b752b6b26571a4b394ba8475a352a342a3b193a193a273a253b043a0437532b571b27132a0b4902130a3b8b7a852b671a4b394ba8475a352a3b193a193b083a273a043b571b27132a0b4902130a3b8b7a871a4ba84a784b3847384a184b084a08475a3b193a2738143b043804332a0
private theorem box27785_9_gram51_checked : box27785_9_gram51.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram50_left = true :=
  Tree.checkToFrom_close_eq box27785_9_gram51_run (by decide +kernel)

private def box27785_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram50_right.bind (run row27785Orientation.signs 21 0xa152a251213052b652a3b273a273b57132a0b7a873a471a4ba84a784b384a3847384a18475a3b1938143))).map Grid.toRows)
private def box27785_9_gram52_run0 : Option (Grid 12) := box27785_9_gram52_run0Rows.map Grid.ofRows
private theorem box27785_9_gram52_run0_eq : (box27785_9_gram50_right.bind (run row27785Orientation.signs 21 0xa152a251213052b652a3b273a273b57132a0b7a873a471a4ba84a784b384a3847384a18475a3b1938143)) = box27785_9_gram52_run0 := by decide +kernel

private theorem box27785_9_gram52_run : box27785_9_gram50_right.bind (run row27785Orientation.signs 21 0xa152a251213052b652a3b273a273b57132a0b7a873a471a4ba84a784b384a3847384a18475a3b1938143) = box27785_9_gram52_run0 :=
  box27785_9_gram52_run0_eq

def box27785_9_gram52 : Tree 12 := .close 21 0xa152a251213052b652a3b273a273b57132a0b7a873a471a4ba84a784b384a3847384a18475a3b1938143
private theorem box27785_9_gram52_checked : box27785_9_gram52.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram50_right = true :=
  Tree.checkToFrom_close_eq box27785_9_gram52_run (by decide +kernel)

def box27785_9_gram50 : Tree 12 := .split 33 0xa193a27332a0a3b8b394ba84a27332a0b490a940a273b043a04332a0a3b8b394ba84b083a273b4903270ba4070a4b3847384b084a0849143b043a043904380434031 4 8 (-71052677333122) box27785_9_gram51 box27785_9_gram52
private theorem box27785_9_gram50_checked : box27785_9_gram50.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram48_right = true :=
  Tree.checkToFrom_split_eq box27785_9_gram50_run box27785_9_gram50_left_eq box27785_9_gram50_right_eq box27785_9_gram51_checked box27785_9_gram52_checked

def box27785_9_gram48 : Tree 12 := .split 5 0xa041a28775a4a784a184 3 4 (115778680049725) box27785_9_gram49 box27785_9_gram50
private theorem box27785_9_gram48_checked : box27785_9_gram48.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram42_right = true :=
  Tree.checkToFrom_split_eq box27785_9_gram48_run box27785_9_gram48_left_eq box27785_9_gram48_right_eq box27785_9_gram49_checked box27785_9_gram50_checked

def box27785_9_gram42 : Tree 12 := .split 10 0xa19797b4b490b08454a3b0839143904380434031 4 8 (-76356596274367) box27785_9_gram43 box27785_9_gram48
private theorem box27785_9_gram42_checked : box27785_9_gram42.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram36_right = true :=
  Tree.checkToFrom_split_eq box27785_9_gram42_run box27785_9_gram42_left_eq box27785_9_gram42_right_eq box27785_9_gram43_checked box27785_9_gram48_checked

def box27785_9_gram36 : Tree 12 := .split 1 0xa784 3 4 (106029984102529) box27785_9_gram37 box27785_9_gram42
theorem box27785_9_gram36_checked : box27785_9_gram36.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram22_right = true :=
  Tree.checkToFrom_split_eq box27785_9_gram36_run box27785_9_gram36_left_eq box27785_9_gram36_right_eq box27785_9_gram37_checked box27785_9_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
