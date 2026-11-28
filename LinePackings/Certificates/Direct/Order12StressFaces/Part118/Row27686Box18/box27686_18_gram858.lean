module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_18_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram857_left.bind (run row27686Orientation.signs 11 0x76536372708180737653637287a13270817387a175a1))).map Grid.toRows)
private def box27686_18_gram858_run0 : Option (Grid 12) := box27686_18_gram858_run0Rows.map Grid.ofRows
private theorem box27686_18_gram858_run0_eq : (box27686_18_gram857_left.bind (run row27686Orientation.signs 11 0x76536372708180737653637287a13270817387a175a1)) = box27686_18_gram858_run0 := by decide +kernel

private theorem box27686_18_gram858_run : box27686_18_gram857_left.bind (run row27686Orientation.signs 11 0x76536372708180737653637287a13270817387a175a1) = box27686_18_gram858_run0 :=
  box27686_18_gram858_run0_eq

private def box27686_18_gram858_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram858_run0 0 0 3 7 (100117796505132) false).map Grid.toRows)
private def box27686_18_gram858_left : Option (Grid 12) := box27686_18_gram858_leftRows.map Grid.ofRows
private theorem box27686_18_gram858_left_eq : splitChild? row27686Orientation.signs box27686_18_gram858_run0 0 0 3 7 (100117796505132) false = box27686_18_gram858_left := by decide +kernel

private def box27686_18_gram858_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram858_run0 0 0 3 7 (100117796505132) true).map Grid.toRows)
private def box27686_18_gram858_right : Option (Grid 12) := box27686_18_gram858_rightRows.map Grid.ofRows
private theorem box27686_18_gram858_right_eq : splitChild? row27686Orientation.signs box27686_18_gram858_run0 0 0 3 7 (100117796505132) true = box27686_18_gram858_right := by decide +kernel

private def box27686_18_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram858_left.bind (run row27686Orientation.signs 13 0xb7839183b08384736372918032709830b3a881738073a3717031))).map Grid.toRows)
private def box27686_18_gram859_run0 : Option (Grid 12) := box27686_18_gram859_run0Rows.map Grid.ofRows
private theorem box27686_18_gram859_run0_eq : (box27686_18_gram858_left.bind (run row27686Orientation.signs 13 0xb7839183b08384736372918032709830b3a881738073a3717031)) = box27686_18_gram859_run0 := by decide +kernel

private theorem box27686_18_gram859_run : box27686_18_gram858_left.bind (run row27686Orientation.signs 13 0xb7839183b08384736372918032709830b3a881738073a3717031) = box27686_18_gram859_run0 :=
  box27686_18_gram859_run0_eq

private def box27686_18_gram859_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram859_run0 0 0 1 7 (-34816164198943) false).map Grid.toRows)
private def box27686_18_gram859_left : Option (Grid 12) := box27686_18_gram859_leftRows.map Grid.ofRows
private theorem box27686_18_gram859_left_eq : splitChild? row27686Orientation.signs box27686_18_gram859_run0 0 0 1 7 (-34816164198943) false = box27686_18_gram859_left := by decide +kernel

private def box27686_18_gram859_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram859_run0 0 0 1 7 (-34816164198943) true).map Grid.toRows)
private def box27686_18_gram859_right : Option (Grid 12) := box27686_18_gram859_rightRows.map Grid.ofRows
private theorem box27686_18_gram859_right_eq : splitChild? row27686Orientation.signs box27686_18_gram859_run0 0 0 1 7 (-34816164198943) true = box27686_18_gram859_right := by decide +kernel

private def box27686_18_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram859_left.bind (run row27686Orientation.signs 10 0x987197417194917497839183817387a198719741))).map Grid.toRows)
private def box27686_18_gram860_run0 : Option (Grid 12) := box27686_18_gram860_run0Rows.map Grid.ofRows
private theorem box27686_18_gram860_run0_eq : (box27686_18_gram859_left.bind (run row27686Orientation.signs 10 0x987197417194917497839183817387a198719741)) = box27686_18_gram860_run0 := by decide +kernel

private theorem box27686_18_gram860_run : box27686_18_gram859_left.bind (run row27686Orientation.signs 10 0x987197417194917497839183817387a198719741) = box27686_18_gram860_run0 :=
  box27686_18_gram860_run0_eq

def box27686_18_gram860 : Tree 12 := .close 10 0x987197417194917497839183817387a198719741
private theorem box27686_18_gram860_checked : box27686_18_gram860.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram859_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram860_run (by decide +kernel)

private def box27686_18_gram861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram859_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b28582b6b5865286b2767632b780864064876387b06276326387608764a5a653b253763263706387b58676328541849063708640b098638764a5a653763284a1b781983190316370864063a8608764a5857382738173a65376534081a67163708640608764a561a561738073a653765387a184a14081a671849063706087b193b18391835273817361738073765387a140815471537163703270b3a87653607275a184a1a471a371537175417031))).map Grid.toRows)
private def box27686_18_gram861_run0 : Option (Grid 12) := box27686_18_gram861_run0Rows.map Grid.ofRows
private theorem box27686_18_gram861_run0_eq : (box27686_18_gram859_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b28582b6b5865286b2767632b780864064876387b06276326387608764a5a653b253763263706387b58676328541849063708640b098638764a5a653763284a1b781983190316370864063a8608764a5857382738173a65376534081a67163708640608764a561a561738073a653765387a184a14081a671849063706087b193b18391835273817361738073765387a140815471537163703270b3a87653607275a184a1a471a371537175417031)) = box27686_18_gram861_run0 := by decide +kernel

private def box27686_18_gram861_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram861_run0.bind (run row27686Orientation.signs 32 0x31203287218782b6b28582b6b5865286b2767632b780864064876387b06276326387608764a5a653b253763263706387b58676328541849063708640b098638764a5a653763284a1b781983190316370864063a8608764a5857382738173a65376534081a67163708640608764a561a561738073a653))).map Grid.toRows)
private def box27686_18_gram861_run32 : Option (Grid 12) := box27686_18_gram861_run32Rows.map Grid.ofRows
private theorem box27686_18_gram861_run32_eq : (box27686_18_gram861_run0.bind (run row27686Orientation.signs 32 0x31203287218782b6b28582b6b5865286b2767632b780864064876387b06276326387608764a5a653b253763263706387b58676328541849063708640b098638764a5a653763284a1b781983190316370864063a8608764a5857382738173a65376534081a67163708640608764a561a561738073a653)) = box27686_18_gram861_run32 := by decide +kernel

private def box27686_18_gram861_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram861_run32.bind (run row27686Orientation.signs 27 0x31203287218782b6b28582b6b5865286b2767632b780864064876387b06276326387608764a5a653b253763263706387b58676328541))).map Grid.toRows)
private def box27686_18_gram861_run64 : Option (Grid 12) := box27686_18_gram861_run64Rows.map Grid.ofRows
private theorem box27686_18_gram861_run64_eq : (box27686_18_gram861_run32.bind (run row27686Orientation.signs 27 0x31203287218782b6b28582b6b5865286b2767632b780864064876387b06276326387608764a5a653b253763263706387b58676328541)) = box27686_18_gram861_run64 := by decide +kernel

private theorem box27686_18_gram861_run : box27686_18_gram859_right.bind (run row27686Orientation.signs 91 0x31203287218782b6b28582b6b5865286b2767632b780864064876387b06276326387608764a5a653b253763263706387b58676328541849063708640b098638764a5a653763284a1b781983190316370864063a8608764a5857382738173a65376534081a67163708640608764a561a561738073a653765387a184a14081a671849063706087b193b18391835273817361738073765387a140815471537163703270b3a87653607275a184a1a471a371537175417031) = box27686_18_gram861_run64 :=
  run_from_eq row27686Orientation.signs 32 59 0x31203287218782b6b28582b6b5865286b2767632b780864064876387b06276326387608764a5a653b253763263706387b58676328541849063708640b098638764a5a653763284a1b781983190316370864063a8608764a5857382738173a65376534081a67163708640608764a561a561738073a653765387a184a14081a671849063706087b193b18391835273817361738073765387a140815471537163703270b3a87653607275a184a1a471a371537175417031 box27686_18_gram861_run0_eq (run_from_eq row27686Orientation.signs 32 27 0x31203287218782b6b28582b6b5865286b2767632b780864064876387b06276326387608764a5a653b253763263706387b58676328541849063708640b098638764a5a653763284a1b781983190316370864063a8608764a5857382738173a65376534081a67163708640608764a561a561738073a653 box27686_18_gram861_run32_eq (box27686_18_gram861_run64_eq))

def box27686_18_gram861 : Tree 12 := .close 91 0x31203287218782b6b28582b6b5865286b2767632b780864064876387b06276326387608764a5a653b253763263706387b58676328541849063708640b098638764a5a653763284a1b781983190316370864063a8608764a5857382738173a65376534081a67163708640608764a561a561738073a653765387a184a14081a671849063706087b193b18391835273817361738073765387a140815471537163703270b3a87653607275a184a1a471a371537175417031
private theorem box27686_18_gram861_checked : box27686_18_gram861.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram859_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram861_run (by decide +kernel)

def box27686_18_gram859 : Tree 12 := .split 13 0xb7839183b08384736372918032709830b3a881738073a3717031 1 7 (-34816164198943) box27686_18_gram860 box27686_18_gram861
private theorem box27686_18_gram859_checked : box27686_18_gram859.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram858_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram859_run box27686_18_gram859_left_eq box27686_18_gram859_right_eq box27686_18_gram860_checked box27686_18_gram861_checked

private def box27686_18_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram858_right.bind (run row27686Orientation.signs 32 0x64737653637076536370765363707653645163704387b193b1832173765354a1a48140818490439063703270b3989831903180318173607287a170819183b08381737653637287a140818031849032709830b78384738173765391436372437170313270))).map Grid.toRows)
private def box27686_18_gram862_run0 : Option (Grid 12) := box27686_18_gram862_run0Rows.map Grid.ofRows
private theorem box27686_18_gram862_run0_eq : (box27686_18_gram858_right.bind (run row27686Orientation.signs 32 0x64737653637076536370765363707653645163704387b193b1832173765354a1a48140818490439063703270b3989831903180318173607287a170819183b08381737653637287a140818031849032709830b78384738173765391436372437170313270)) = box27686_18_gram862_run0 := by decide +kernel

private def box27686_18_gram862_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram862_run0.bind (run row27686Orientation.signs 18 0x64737653637076536370765363707653645163704387b193b1832173765354a1a4814081))).map Grid.toRows)
private def box27686_18_gram862_run32 : Option (Grid 12) := box27686_18_gram862_run32Rows.map Grid.ofRows
private theorem box27686_18_gram862_run32_eq : (box27686_18_gram862_run0.bind (run row27686Orientation.signs 18 0x64737653637076536370765363707653645163704387b193b1832173765354a1a4814081)) = box27686_18_gram862_run32 := by decide +kernel

private theorem box27686_18_gram862_run : box27686_18_gram858_right.bind (run row27686Orientation.signs 50 0x64737653637076536370765363707653645163704387b193b1832173765354a1a48140818490439063703270b3989831903180318173607287a170819183b08381737653637287a140818031849032709830b78384738173765391436372437170313270) = box27686_18_gram862_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x64737653637076536370765363707653645163704387b193b1832173765354a1a48140818490439063703270b3989831903180318173607287a170819183b08381737653637287a140818031849032709830b78384738173765391436372437170313270 box27686_18_gram862_run0_eq (box27686_18_gram862_run32_eq)

private def box27686_18_gram862_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram862_run32 0 0 1 7 (-34816164198943) false).map Grid.toRows)
private def box27686_18_gram862_left : Option (Grid 12) := box27686_18_gram862_leftRows.map Grid.ofRows
private theorem box27686_18_gram862_left_eq : splitChild? row27686Orientation.signs box27686_18_gram862_run32 0 0 1 7 (-34816164198943) false = box27686_18_gram862_left := by decide +kernel

private def box27686_18_gram862_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram862_run32 0 0 1 7 (-34816164198943) true).map Grid.toRows)
private def box27686_18_gram862_right : Option (Grid 12) := box27686_18_gram862_rightRows.map Grid.ofRows
private theorem box27686_18_gram862_right_eq : splitChild? row27686Orientation.signs box27686_18_gram862_run32 0 0 1 7 (-34816164198943) true = box27686_18_gram862_right := by decide +kernel

private def box27686_18_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram862_left.bind (run row27686Orientation.signs 3 0x817484a1a471))).map Grid.toRows)
private def box27686_18_gram863_run0 : Option (Grid 12) := box27686_18_gram863_run0Rows.map Grid.ofRows
private theorem box27686_18_gram863_run0_eq : (box27686_18_gram862_left.bind (run row27686Orientation.signs 3 0x817484a1a471)) = box27686_18_gram863_run0 := by decide +kernel

private theorem box27686_18_gram863_run : box27686_18_gram862_left.bind (run row27686Orientation.signs 3 0x817484a1a471) = box27686_18_gram863_run0 :=
  box27686_18_gram863_run0_eq

def box27686_18_gram863 : Tree 12 := .close 3 0x817484a1a471
private theorem box27686_18_gram863_checked : box27686_18_gram863.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram862_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram863_run (by decide +kernel)

private def box27686_18_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram862_right.bind (run row27686Orientation.signs 32 0x90b8b062b2a1b1a960b8b09860878073b062763287a1b2a1ba817081ba7163703270864063b996b8b197608764a5a9839783918381738073a6537653607287a175a184a1b7817081a4715471a3715371a27175419731703163708640))).map Grid.toRows)
private def box27686_18_gram864_run0 : Option (Grid 12) := box27686_18_gram864_run0Rows.map Grid.ofRows
private theorem box27686_18_gram864_run0_eq : (box27686_18_gram862_right.bind (run row27686Orientation.signs 32 0x90b8b062b2a1b1a960b8b09860878073b062763287a1b2a1ba817081ba7163703270864063b996b8b197608764a5a9839783918381738073a6537653607287a175a184a1b7817081a4715471a3715371a27175419731703163708640)) = box27686_18_gram864_run0 := by decide +kernel

private def box27686_18_gram864_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram864_run0.bind (run row27686Orientation.signs 14 0x90b8b062b2a1b1a960b8b09860878073b062763287a1b2a1ba817081))).map Grid.toRows)
private def box27686_18_gram864_run32 : Option (Grid 12) := box27686_18_gram864_run32Rows.map Grid.ofRows
private theorem box27686_18_gram864_run32_eq : (box27686_18_gram864_run0.bind (run row27686Orientation.signs 14 0x90b8b062b2a1b1a960b8b09860878073b062763287a1b2a1ba817081)) = box27686_18_gram864_run32 := by decide +kernel

private theorem box27686_18_gram864_run : box27686_18_gram862_right.bind (run row27686Orientation.signs 46 0x90b8b062b2a1b1a960b8b09860878073b062763287a1b2a1ba817081ba7163703270864063b996b8b197608764a5a9839783918381738073a6537653607287a175a184a1b7817081a4715471a3715371a27175419731703163708640) = box27686_18_gram864_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x90b8b062b2a1b1a960b8b09860878073b062763287a1b2a1ba817081ba7163703270864063b996b8b197608764a5a9839783918381738073a6537653607287a175a184a1b7817081a4715471a3715371a27175419731703163708640 box27686_18_gram864_run0_eq (box27686_18_gram864_run32_eq)

def box27686_18_gram864 : Tree 12 := .close 46 0x90b8b062b2a1b1a960b8b09860878073b062763287a1b2a1ba817081ba7163703270864063b996b8b197608764a5a9839783918381738073a6537653607287a175a184a1b7817081a4715471a3715371a27175419731703163708640
private theorem box27686_18_gram864_checked : box27686_18_gram864.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram862_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram864_run (by decide +kernel)

def box27686_18_gram862 : Tree 12 := .split 50 0x64737653637076536370765363707653645163704387b193b1832173765354a1a48140818490439063703270b3989831903180318173607287a170819183b08381737653637287a140818031849032709830b78384738173765391436372437170313270 1 7 (-34816164198943) box27686_18_gram863 box27686_18_gram864
private theorem box27686_18_gram862_checked : box27686_18_gram862.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram858_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram862_run box27686_18_gram862_left_eq box27686_18_gram862_right_eq box27686_18_gram863_checked box27686_18_gram864_checked

def box27686_18_gram858 : Tree 12 := .split 11 0x76536372708180737653637287a13270817387a175a1 3 7 (100117796505132) box27686_18_gram859 box27686_18_gram862
theorem box27686_18_gram858_checked : box27686_18_gram858.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram857_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram858_run box27686_18_gram858_left_eq box27686_18_gram858_right_eq box27686_18_gram859_checked box27686_18_gram862_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
