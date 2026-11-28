module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.Bounds

/-! # Gram checks for row 19941 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_25_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram274_left.bind (run row19941Orientation.signs 4 0x4031435143ba54b1))).map Grid.toRows)
private def box19941_25_gram275_run0 : Option (Grid 12) := box19941_25_gram275_run0Rows.map Grid.ofRows
private theorem box19941_25_gram275_run0_eq : (box19941_25_gram274_left.bind (run row19941Orientation.signs 4 0x4031435143ba54b1)) = box19941_25_gram275_run0 := by decide +kernel

private theorem box19941_25_gram275_run : box19941_25_gram274_left.bind (run row19941Orientation.signs 4 0x4031435143ba54b1) = box19941_25_gram275_run0 :=
  box19941_25_gram275_run0_eq

private def box19941_25_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram275_run0 0 0 1 11 (83839848594065) false).map Grid.toRows)
private def box19941_25_gram275_left : Option (Grid 12) := box19941_25_gram275_leftRows.map Grid.ofRows
private theorem box19941_25_gram275_left_eq : splitChild? row19941Orientation.signs box19941_25_gram275_run0 0 0 1 11 (83839848594065) false = box19941_25_gram275_left := by decide +kernel

private def box19941_25_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram275_run0 0 0 1 11 (83839848594065) true).map Grid.toRows)
private def box19941_25_gram275_right : Option (Grid 12) := box19941_25_gram275_rightRows.map Grid.ofRows
private theorem box19941_25_gram275_right_eq : splitChild? row19941Orientation.signs box19941_25_gram275_run0 0 0 1 11 (83839848594065) true = box19941_25_gram275_right := by decide +kernel

private def box19941_25_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram275_left.bind (run row19941Orientation.signs 4 0xa2b5a5b4b251b051))).map Grid.toRows)
private def box19941_25_gram276_run0 : Option (Grid 12) := box19941_25_gram276_run0Rows.map Grid.ofRows
private theorem box19941_25_gram276_run0_eq : (box19941_25_gram275_left.bind (run row19941Orientation.signs 4 0xa2b5a5b4b251b051)) = box19941_25_gram276_run0 := by decide +kernel

private theorem box19941_25_gram276_run : box19941_25_gram275_left.bind (run row19941Orientation.signs 4 0xa2b5a5b4b251b051) = box19941_25_gram276_run0 :=
  box19941_25_gram276_run0_eq

private def box19941_25_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram276_run0 0 0 3 11 (-106521794291262) false).map Grid.toRows)
private def box19941_25_gram276_left : Option (Grid 12) := box19941_25_gram276_leftRows.map Grid.ofRows
private theorem box19941_25_gram276_left_eq : splitChild? row19941Orientation.signs box19941_25_gram276_run0 0 0 3 11 (-106521794291262) false = box19941_25_gram276_left := by decide +kernel

private def box19941_25_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram276_run0 0 0 3 11 (-106521794291262) true).map Grid.toRows)
private def box19941_25_gram276_right : Option (Grid 12) := box19941_25_gram276_rightRows.map Grid.ofRows
private theorem box19941_25_gram276_right_eq : splitChild? row19941Orientation.signs box19941_25_gram276_run0 0 0 3 11 (-106521794291262) true = box19941_25_gram276_right := by decide +kernel

private def box19941_25_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram276_left.bind (run row19941Orientation.signs 19 0x615265326320b0736052653270b165206320605250b18173b0737081403143ba87b381b3b731))).map Grid.toRows)
private def box19941_25_gram277_run0 : Option (Grid 12) := box19941_25_gram277_run0Rows.map Grid.ofRows
private theorem box19941_25_gram277_run0_eq : (box19941_25_gram276_left.bind (run row19941Orientation.signs 19 0x615265326320b0736052653270b165206320605250b18173b0737081403143ba87b381b3b731)) = box19941_25_gram277_run0 := by decide +kernel

private theorem box19941_25_gram277_run : box19941_25_gram276_left.bind (run row19941Orientation.signs 19 0x615265326320b0736052653270b165206320605250b18173b0737081403143ba87b381b3b731) = box19941_25_gram277_run0 :=
  box19941_25_gram277_run0_eq

private def box19941_25_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram277_run0 0 0 4 11 (38475957199675) false).map Grid.toRows)
private def box19941_25_gram277_left : Option (Grid 12) := box19941_25_gram277_leftRows.map Grid.ofRows
private theorem box19941_25_gram277_left_eq : splitChild? row19941Orientation.signs box19941_25_gram277_run0 0 0 4 11 (38475957199675) false = box19941_25_gram277_left := by decide +kernel

private def box19941_25_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram277_run0 0 0 4 11 (38475957199675) true).map Grid.toRows)
private def box19941_25_gram277_right : Option (Grid 12) := box19941_25_gram277_rightRows.map Grid.ofRows
private theorem box19941_25_gram277_right_eq : splitChild? row19941Orientation.signs box19941_25_gram277_run0 0 0 4 11 (38475957199675) true = box19941_25_gram277_right := by decide +kernel

private def box19941_25_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram277_left.bind (run row19941Orientation.signs 32 0x9064906260526532503164b063a092a0a940b640b63063203210b6a79076a9b4a0b460b49084b7a3b0a380a39753a253954360526532a5b1b671a341534190415031403184b064b0a630a13021306320321043bab6a7a5b4a3b4a0b493849184a8b384b3a0b3b7a32153b043a0436052a67143519541a341534150415431403143baa3b4a1b454b184b0))).map Grid.toRows)
private def box19941_25_gram278_run0 : Option (Grid 12) := box19941_25_gram278_run0Rows.map Grid.ofRows
private theorem box19941_25_gram278_run0_eq : (box19941_25_gram277_left.bind (run row19941Orientation.signs 32 0x9064906260526532503164b063a092a0a940b640b63063203210b6a79076a9b4a0b460b49084b7a3b0a380a39753a253954360526532a5b1b671a341534190415031403184b064b0a630a13021306320321043bab6a7a5b4a3b4a0b493849184a8b384b3a0b3b7a32153b043a0436052a67143519541a341534150415431403143baa3b4a1b454b184b0)) = box19941_25_gram278_run0 := by decide +kernel

private def box19941_25_gram278_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram278_run0.bind (run row19941Orientation.signs 32 0x9064906260526532503164b063a092a0a940b640b63063203210b6a79076a9b4a0b460b49084b7a3b0a380a39753a253954360526532a5b1b671a341534190415031403184b064b0a630))).map Grid.toRows)
private def box19941_25_gram278_run32 : Option (Grid 12) := box19941_25_gram278_run32Rows.map Grid.ofRows
private theorem box19941_25_gram278_run32_eq : (box19941_25_gram278_run0.bind (run row19941Orientation.signs 32 0x9064906260526532503164b063a092a0a940b640b63063203210b6a79076a9b4a0b460b49084b7a3b0a380a39753a253954360526532a5b1b671a341534190415031403184b064b0a630)) = box19941_25_gram278_run32 := by decide +kernel

private def box19941_25_gram278_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram278_run32.bind (run row19941Orientation.signs 5 0x90649062605265325031))).map Grid.toRows)
private def box19941_25_gram278_run64 : Option (Grid 12) := box19941_25_gram278_run64Rows.map Grid.ofRows
private theorem box19941_25_gram278_run64_eq : (box19941_25_gram278_run32.bind (run row19941Orientation.signs 5 0x90649062605265325031)) = box19941_25_gram278_run64 := by decide +kernel

private theorem box19941_25_gram278_run : box19941_25_gram277_left.bind (run row19941Orientation.signs 69 0x9064906260526532503164b063a092a0a940b640b63063203210b6a79076a9b4a0b460b49084b7a3b0a380a39753a253954360526532a5b1b671a341534190415031403184b064b0a630a13021306320321043bab6a7a5b4a3b4a0b493849184a8b384b3a0b3b7a32153b043a0436052a67143519541a341534150415431403143baa3b4a1b454b184b0) = box19941_25_gram278_run64 :=
  run_from_eq row19941Orientation.signs 32 37 0x9064906260526532503164b063a092a0a940b640b63063203210b6a79076a9b4a0b460b49084b7a3b0a380a39753a253954360526532a5b1b671a341534190415031403184b064b0a630a13021306320321043bab6a7a5b4a3b4a0b493849184a8b384b3a0b3b7a32153b043a0436052a67143519541a341534150415431403143baa3b4a1b454b184b0 box19941_25_gram278_run0_eq (run_from_eq row19941Orientation.signs 32 5 0x9064906260526532503164b063a092a0a940b640b63063203210b6a79076a9b4a0b460b49084b7a3b0a380a39753a253954360526532a5b1b671a341534190415031403184b064b0a630 box19941_25_gram278_run32_eq (box19941_25_gram278_run64_eq))

def box19941_25_gram278 : Tree 12 := .close 69 0x9064906260526532503164b063a092a0a940b640b63063203210b6a79076a9b4a0b460b49084b7a3b0a380a39753a253954360526532a5b1b671a341534190415031403184b064b0a630a13021306320321043bab6a7a5b4a3b4a0b493849184a8b384b3a0b3b7a32153b043a0436052a67143519541a341534150415431403143baa3b4a1b454b184b0
private theorem box19941_25_gram278_checked : box19941_25_gram278.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram277_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram278_run (by decide +kernel)

private def box19941_25_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram277_right.bind (run row19941Orientation.signs 23 0x2153605250b1b0a3a05150b14031a8b3a5b3b7a3b0a3a253a3415341a5b3a0b34351a051a34143baa5b4a1b454b1))).map Grid.toRows)
private def box19941_25_gram279_run0 : Option (Grid 12) := box19941_25_gram279_run0Rows.map Grid.ofRows
private theorem box19941_25_gram279_run0_eq : (box19941_25_gram277_right.bind (run row19941Orientation.signs 23 0x2153605250b1b0a3a05150b14031a8b3a5b3b7a3b0a3a253a3415341a5b3a0b34351a051a34143baa5b4a1b454b1)) = box19941_25_gram279_run0 := by decide +kernel

private theorem box19941_25_gram279_run : box19941_25_gram277_right.bind (run row19941Orientation.signs 23 0x2153605250b1b0a3a05150b14031a8b3a5b3b7a3b0a3a253a3415341a5b3a0b34351a051a34143baa5b4a1b454b1) = box19941_25_gram279_run0 :=
  box19941_25_gram279_run0_eq

private def box19941_25_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram279_run0 0 0 4 11 (44146443623974) false).map Grid.toRows)
private def box19941_25_gram279_left : Option (Grid 12) := box19941_25_gram279_leftRows.map Grid.ofRows
private theorem box19941_25_gram279_left_eq : splitChild? row19941Orientation.signs box19941_25_gram279_run0 0 0 4 11 (44146443623974) false = box19941_25_gram279_left := by decide +kernel

private def box19941_25_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram279_run0 0 0 4 11 (44146443623974) true).map Grid.toRows)
private def box19941_25_gram279_right : Option (Grid 12) := box19941_25_gram279_rightRows.map Grid.ofRows
private theorem box19941_25_gram279_right_eq : splitChild? row19941Orientation.signs box19941_25_gram279_run0 0 0 4 11 (44146443623974) true = box19941_25_gram279_right := by decide +kernel

private def box19941_25_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram279_left.bind (run row19941Orientation.signs 32 0x809480a3906260526532923184b021306320321060b493849184a8b3b0a380a321536052a051a34153415031403184b064b0b6802130321043bab6a760b48694a8b3b7a3b0a380a321536052a632b6714351a051a341534190415041403184b064b021306320321043bab6a7a5b4a3b4a1b49184b0a380a3a25321536152a632653254b1b671a05184b0213063203210))).map Grid.toRows)
private def box19941_25_gram280_run0 : Option (Grid 12) := box19941_25_gram280_run0Rows.map Grid.ofRows
private theorem box19941_25_gram280_run0_eq : (box19941_25_gram279_left.bind (run row19941Orientation.signs 32 0x809480a3906260526532923184b021306320321060b493849184a8b3b0a380a321536052a051a34153415031403184b064b0b6802130321043bab6a760b48694a8b3b7a3b0a380a321536052a632b6714351a051a341534190415041403184b064b021306320321043bab6a7a5b4a3b4a1b49184b0a380a3a25321536152a632653254b1b671a05184b0213063203210)) = box19941_25_gram280_run0 := by decide +kernel

private def box19941_25_gram280_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram280_run0.bind (run row19941Orientation.signs 32 0x809480a3906260526532923184b021306320321060b493849184a8b3b0a380a321536052a051a34153415031403184b064b0b6802130321043bab6a760b48694a8b3b7a3b0a380a321536052a632b671))).map Grid.toRows)
private def box19941_25_gram280_run32 : Option (Grid 12) := box19941_25_gram280_run32Rows.map Grid.ofRows
private theorem box19941_25_gram280_run32_eq : (box19941_25_gram280_run0.bind (run row19941Orientation.signs 32 0x809480a3906260526532923184b021306320321060b493849184a8b3b0a380a321536052a051a34153415031403184b064b0b6802130321043bab6a760b48694a8b3b7a3b0a380a321536052a632b671)) = box19941_25_gram280_run32 := by decide +kernel

private def box19941_25_gram280_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram280_run32.bind (run row19941Orientation.signs 8 0x809480a3906260526532923184b02130))).map Grid.toRows)
private def box19941_25_gram280_run64 : Option (Grid 12) := box19941_25_gram280_run64Rows.map Grid.ofRows
private theorem box19941_25_gram280_run64_eq : (box19941_25_gram280_run32.bind (run row19941Orientation.signs 8 0x809480a3906260526532923184b02130)) = box19941_25_gram280_run64 := by decide +kernel

private theorem box19941_25_gram280_run : box19941_25_gram279_left.bind (run row19941Orientation.signs 72 0x809480a3906260526532923184b021306320321060b493849184a8b3b0a380a321536052a051a34153415031403184b064b0b6802130321043bab6a760b48694a8b3b7a3b0a380a321536052a632b6714351a051a341534190415041403184b064b021306320321043bab6a7a5b4a3b4a1b49184b0a380a3a25321536152a632653254b1b671a05184b0213063203210) = box19941_25_gram280_run64 :=
  run_from_eq row19941Orientation.signs 32 40 0x809480a3906260526532923184b021306320321060b493849184a8b3b0a380a321536052a051a34153415031403184b064b0b6802130321043bab6a760b48694a8b3b7a3b0a380a321536052a632b6714351a051a341534190415041403184b064b021306320321043bab6a7a5b4a3b4a1b49184b0a380a3a25321536152a632653254b1b671a05184b0213063203210 box19941_25_gram280_run0_eq (run_from_eq row19941Orientation.signs 32 8 0x809480a3906260526532923184b021306320321060b493849184a8b3b0a380a321536052a051a34153415031403184b064b0b6802130321043bab6a760b48694a8b3b7a3b0a380a321536052a632b671 box19941_25_gram280_run32_eq (box19941_25_gram280_run64_eq))

def box19941_25_gram280 : Tree 12 := .close 72 0x809480a3906260526532923184b021306320321060b493849184a8b3b0a380a321536052a051a34153415031403184b064b0b6802130321043bab6a760b48694a8b3b7a3b0a380a321536052a632b6714351a051a341534190415041403184b064b021306320321043bab6a7a5b4a3b4a1b49184b0a380a3a25321536152a632653254b1b671a05184b0213063203210
private theorem box19941_25_gram280_checked : box19941_25_gram280.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram279_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram280_run (by decide +kernel)

private def box19941_25_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram279_right.bind (run row19941Orientation.signs 32 0xb063b05353625062b6526052653250b1b34163b043b032a0b2404296928660b48694b054a0b3b6a382a3b0a3a263a063a653a253506260526532b051a051a3414031a8b084b064b063b043b0b63060b4b054506264b0b68060b48694b6546052653284b064b0b68063203210b6a78694b0a380a3215360526532a051503184b064b0a630213063203210b6a7a0b480a321536052a632603250b1b67153414031b730213063203210a3b4a8b3b0a3a25321536152653243b14351a0517051a341534121306320321075ba43baa5b4a1b454b1))).map Grid.toRows)
private def box19941_25_gram281_run0 : Option (Grid 12) := box19941_25_gram281_run0Rows.map Grid.ofRows
private theorem box19941_25_gram281_run0_eq : (box19941_25_gram279_right.bind (run row19941Orientation.signs 32 0xb063b05353625062b6526052653250b1b34163b043b032a0b2404296928660b48694b054a0b3b6a382a3b0a3a263a063a653a253506260526532b051a051a3414031a8b084b064b063b043b0b63060b4b054506264b0b68060b48694b6546052653284b064b0b68063203210b6a78694b0a380a3215360526532a051503184b064b0a630213063203210b6a7a0b480a321536052a632603250b1b67153414031b730213063203210a3b4a8b3b0a3a25321536152653243b14351a0517051a341534121306320321075ba43baa5b4a1b454b1)) = box19941_25_gram281_run0 := by decide +kernel

private def box19941_25_gram281_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram281_run0.bind (run row19941Orientation.signs 32 0xb063b05353625062b6526052653250b1b34163b043b032a0b2404296928660b48694b054a0b3b6a382a3b0a3a263a063a653a253506260526532b051a051a3414031a8b084b064b063b043b0b63060b4b054506264b0b68060b48694b6546052653284b064b0b68063203210b6a78694b0a380a3215360526532a051503184b064b0a630213063203210b6a7a0b480a32153))).map Grid.toRows)
private def box19941_25_gram281_run32 : Option (Grid 12) := box19941_25_gram281_run32Rows.map Grid.ofRows
private theorem box19941_25_gram281_run32_eq : (box19941_25_gram281_run0.bind (run row19941Orientation.signs 32 0xb063b05353625062b6526052653250b1b34163b043b032a0b2404296928660b48694b054a0b3b6a382a3b0a3a263a063a653a253506260526532b051a051a3414031a8b084b064b063b043b0b63060b4b054506264b0b68060b48694b6546052653284b064b0b68063203210b6a78694b0a380a3215360526532a051503184b064b0a630213063203210b6a7a0b480a32153)) = box19941_25_gram281_run32 := by decide +kernel

private def box19941_25_gram281_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram281_run32.bind (run row19941Orientation.signs 32 0xb063b05353625062b6526052653250b1b34163b043b032a0b2404296928660b48694b054a0b3b6a382a3b0a3a263a063a653a253506260526532b051a051a3414031a8b084b064b063b043b0b63060b4b054))).map Grid.toRows)
private def box19941_25_gram281_run64 : Option (Grid 12) := box19941_25_gram281_run64Rows.map Grid.ofRows
private theorem box19941_25_gram281_run64_eq : (box19941_25_gram281_run32.bind (run row19941Orientation.signs 32 0xb063b05353625062b6526052653250b1b34163b043b032a0b2404296928660b48694b054a0b3b6a382a3b0a3a263a063a653a253506260526532b051a051a3414031a8b084b064b063b043b0b63060b4b054)) = box19941_25_gram281_run64 := by decide +kernel

private def box19941_25_gram281_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram281_run64.bind (run row19941Orientation.signs 9 0xb063b05353625062b6526052653250b1b341))).map Grid.toRows)
private def box19941_25_gram281_run96 : Option (Grid 12) := box19941_25_gram281_run96Rows.map Grid.ofRows
private theorem box19941_25_gram281_run96_eq : (box19941_25_gram281_run64.bind (run row19941Orientation.signs 9 0xb063b05353625062b6526052653250b1b341)) = box19941_25_gram281_run96 := by decide +kernel

private theorem box19941_25_gram281_run : box19941_25_gram279_right.bind (run row19941Orientation.signs 105 0xb063b05353625062b6526052653250b1b34163b043b032a0b2404296928660b48694b054a0b3b6a382a3b0a3a263a063a653a253506260526532b051a051a3414031a8b084b064b063b043b0b63060b4b054506264b0b68060b48694b6546052653284b064b0b68063203210b6a78694b0a380a3215360526532a051503184b064b0a630213063203210b6a7a0b480a321536052a632603250b1b67153414031b730213063203210a3b4a8b3b0a3a25321536152653243b14351a0517051a341534121306320321075ba43baa5b4a1b454b1) = box19941_25_gram281_run96 :=
  run_from_eq row19941Orientation.signs 32 73 0xb063b05353625062b6526052653250b1b34163b043b032a0b2404296928660b48694b054a0b3b6a382a3b0a3a263a063a653a253506260526532b051a051a3414031a8b084b064b063b043b0b63060b4b054506264b0b68060b48694b6546052653284b064b0b68063203210b6a78694b0a380a3215360526532a051503184b064b0a630213063203210b6a7a0b480a321536052a632603250b1b67153414031b730213063203210a3b4a8b3b0a3a25321536152653243b14351a0517051a341534121306320321075ba43baa5b4a1b454b1 box19941_25_gram281_run0_eq (run_from_eq row19941Orientation.signs 32 41 0xb063b05353625062b6526052653250b1b34163b043b032a0b2404296928660b48694b054a0b3b6a382a3b0a3a263a063a653a253506260526532b051a051a3414031a8b084b064b063b043b0b63060b4b054506264b0b68060b48694b6546052653284b064b0b68063203210b6a78694b0a380a3215360526532a051503184b064b0a630213063203210b6a7a0b480a32153 box19941_25_gram281_run32_eq (run_from_eq row19941Orientation.signs 32 9 0xb063b05353625062b6526052653250b1b34163b043b032a0b2404296928660b48694b054a0b3b6a382a3b0a3a263a063a653a253506260526532b051a051a3414031a8b084b064b063b043b0b63060b4b054 box19941_25_gram281_run64_eq (box19941_25_gram281_run96_eq)))

def box19941_25_gram281 : Tree 12 := .close 105 0xb063b05353625062b6526052653250b1b34163b043b032a0b2404296928660b48694b054a0b3b6a382a3b0a3a263a063a653a253506260526532b051a051a3414031a8b084b064b063b043b0b63060b4b054506264b0b68060b48694b6546052653284b064b0b68063203210b6a78694b0a380a3215360526532a051503184b064b0a630213063203210b6a7a0b480a321536052a632603250b1b67153414031b730213063203210a3b4a8b3b0a3a25321536152653243b14351a0517051a341534121306320321075ba43baa5b4a1b454b1
private theorem box19941_25_gram281_checked : box19941_25_gram281.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram279_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram281_run (by decide +kernel)

def box19941_25_gram279 : Tree 12 := .split 23 0x2153605250b1b0a3a05150b14031a8b3a5b3b7a3b0a3a253a3415341a5b3a0b34351a051a34143baa5b4a1b454b1 4 11 (44146443623974) box19941_25_gram280 box19941_25_gram281
private theorem box19941_25_gram279_checked : box19941_25_gram279.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram277_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram279_run box19941_25_gram279_left_eq box19941_25_gram279_right_eq box19941_25_gram280_checked box19941_25_gram281_checked

def box19941_25_gram277 : Tree 12 := .split 19 0x615265326320b0736052653270b165206320605250b18173b0737081403143ba87b381b3b731 4 11 (38475957199675) box19941_25_gram278 box19941_25_gram279
private theorem box19941_25_gram277_checked : box19941_25_gram277.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram276_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram277_run box19941_25_gram277_left_eq box19941_25_gram277_right_eq box19941_25_gram278_checked box19941_25_gram279_checked

private def box19941_25_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram276_right.bind (run row19941Orientation.signs 3 0xb45353b143b1))).map Grid.toRows)
private def box19941_25_gram282_run0 : Option (Grid 12) := box19941_25_gram282_run0Rows.map Grid.ofRows
private theorem box19941_25_gram282_run0_eq : (box19941_25_gram276_right.bind (run row19941Orientation.signs 3 0xb45353b143b1)) = box19941_25_gram282_run0 := by decide +kernel

private theorem box19941_25_gram282_run : box19941_25_gram276_right.bind (run row19941Orientation.signs 3 0xb45353b143b1) = box19941_25_gram282_run0 :=
  box19941_25_gram282_run0_eq

def box19941_25_gram282 : Tree 12 := .close 3 0xb45353b143b1
private theorem box19941_25_gram282_checked : box19941_25_gram282.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram276_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram282_run (by decide +kernel)

def box19941_25_gram276 : Tree 12 := .split 4 0xa2b5a5b4b251b051 3 11 (-106521794291262) box19941_25_gram277 box19941_25_gram282
private theorem box19941_25_gram276_checked : box19941_25_gram276.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram275_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram276_run box19941_25_gram276_left_eq box19941_25_gram276_right_eq box19941_25_gram277_checked box19941_25_gram282_checked

private def box19941_25_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram275_right.bind (run row19941Orientation.signs 13 0xa043a341b0414031657143516120a1b4605254b150b1b051b041))).map Grid.toRows)
private def box19941_25_gram283_run0 : Option (Grid 12) := box19941_25_gram283_run0Rows.map Grid.ofRows
private theorem box19941_25_gram283_run0_eq : (box19941_25_gram275_right.bind (run row19941Orientation.signs 13 0xa043a341b0414031657143516120a1b4605254b150b1b051b041)) = box19941_25_gram283_run0 := by decide +kernel

private theorem box19941_25_gram283_run : box19941_25_gram275_right.bind (run row19941Orientation.signs 13 0xa043a341b0414031657143516120a1b4605254b150b1b051b041) = box19941_25_gram283_run0 :=
  box19941_25_gram283_run0_eq

private def box19941_25_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram283_run0 0 0 3 11 (-106521794291262) false).map Grid.toRows)
private def box19941_25_gram283_left : Option (Grid 12) := box19941_25_gram283_leftRows.map Grid.ofRows
private theorem box19941_25_gram283_left_eq : splitChild? row19941Orientation.signs box19941_25_gram283_run0 0 0 3 11 (-106521794291262) false = box19941_25_gram283_left := by decide +kernel

private def box19941_25_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram283_run0 0 0 3 11 (-106521794291262) true).map Grid.toRows)
private def box19941_25_gram283_right : Option (Grid 12) := box19941_25_gram283_rightRows.map Grid.ofRows
private theorem box19941_25_gram283_right_eq : splitChild? row19941Orientation.signs box19941_25_gram283_run0 0 0 3 11 (-106521794291262) true = box19941_25_gram283_right := by decide +kernel

private def box19941_25_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram283_left.bind (run row19941Orientation.signs 32 0xb6a78694215364b0b680a63060b4869464b0b6a7a630632084b080a38173b07360526532a5b17081b671954153415041a0314031632043baa8b387b3a1b381b3a0b3b7a3))).map Grid.toRows)
private def box19941_25_gram284_run0 : Option (Grid 12) := box19941_25_gram284_run0Rows.map Grid.ofRows
private theorem box19941_25_gram284_run0_eq : (box19941_25_gram283_left.bind (run row19941Orientation.signs 32 0xb6a78694215364b0b680a63060b4869464b0b6a7a630632084b080a38173b07360526532a5b17081b671954153415041a0314031632043baa8b387b3a1b381b3a0b3b7a3)) = box19941_25_gram284_run0 := by decide +kernel

private def box19941_25_gram284_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram284_run0.bind (run row19941Orientation.signs 2 0xb6a78694))).map Grid.toRows)
private def box19941_25_gram284_run32 : Option (Grid 12) := box19941_25_gram284_run32Rows.map Grid.ofRows
private theorem box19941_25_gram284_run32_eq : (box19941_25_gram284_run0.bind (run row19941Orientation.signs 2 0xb6a78694)) = box19941_25_gram284_run32 := by decide +kernel

private theorem box19941_25_gram284_run : box19941_25_gram283_left.bind (run row19941Orientation.signs 34 0xb6a78694215364b0b680a63060b4869464b0b6a7a630632084b080a38173b07360526532a5b17081b671954153415041a0314031632043baa8b387b3a1b381b3a0b3b7a3) = box19941_25_gram284_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0xb6a78694215364b0b680a63060b4869464b0b6a7a630632084b080a38173b07360526532a5b17081b671954153415041a0314031632043baa8b387b3a1b381b3a0b3b7a3 box19941_25_gram284_run0_eq (box19941_25_gram284_run32_eq)

private def box19941_25_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram284_run32 0 0 4 11 (38475957199675) false).map Grid.toRows)
private def box19941_25_gram284_left : Option (Grid 12) := box19941_25_gram284_leftRows.map Grid.ofRows
private theorem box19941_25_gram284_left_eq : splitChild? row19941Orientation.signs box19941_25_gram284_run32 0 0 4 11 (38475957199675) false = box19941_25_gram284_left := by decide +kernel

private def box19941_25_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram284_run32 0 0 4 11 (38475957199675) true).map Grid.toRows)
private def box19941_25_gram284_right : Option (Grid 12) := box19941_25_gram284_rightRows.map Grid.ofRows
private theorem box19941_25_gram284_right_eq : splitChild? row19941Orientation.signs box19941_25_gram284_run32 0 0 4 11 (38475957199675) true = box19941_25_gram284_right := by decide +kernel

private def box19941_25_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram284_left.bind (run row19941Orientation.signs 32 0x54204296928550b495749764b05485b385a375a374a382a3b0a3a2539543506293714351b341a3415341a5315431a031403164b0b680a130321075ba74ba43ba71baa5b4a3b4a1b4a0b460b4869491846052653254b143b150b140b1b04184b064b0b680))).map Grid.toRows)
private def box19941_25_gram285_run0 : Option (Grid 12) := box19941_25_gram285_run0Rows.map Grid.ofRows
private theorem box19941_25_gram285_run0_eq : (box19941_25_gram284_left.bind (run row19941Orientation.signs 32 0x54204296928550b495749764b05485b385a375a374a382a3b0a3a2539543506293714351b341a3415341a5315431a031403164b0b680a130321075ba74ba43ba71baa5b4a3b4a1b4a0b460b4869491846052653254b143b150b140b1b04184b064b0b680)) = box19941_25_gram285_run0 := by decide +kernel

private def box19941_25_gram285_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram285_run0.bind (run row19941Orientation.signs 18 0x54204296928550b495749764b05485b385a375a374a382a3b0a3a2539543506293714351))).map Grid.toRows)
private def box19941_25_gram285_run32 : Option (Grid 12) := box19941_25_gram285_run32Rows.map Grid.ofRows
private theorem box19941_25_gram285_run32_eq : (box19941_25_gram285_run0.bind (run row19941Orientation.signs 18 0x54204296928550b495749764b05485b385a375a374a382a3b0a3a2539543506293714351)) = box19941_25_gram285_run32 := by decide +kernel

private theorem box19941_25_gram285_run : box19941_25_gram284_left.bind (run row19941Orientation.signs 50 0x54204296928550b495749764b05485b385a375a374a382a3b0a3a2539543506293714351b341a3415341a5315431a031403164b0b680a130321075ba74ba43ba71baa5b4a3b4a1b4a0b460b4869491846052653254b143b150b140b1b04184b064b0b680) = box19941_25_gram285_run32 :=
  run_from_eq row19941Orientation.signs 32 18 0x54204296928550b495749764b05485b385a375a374a382a3b0a3a2539543506293714351b341a3415341a5315431a031403164b0b680a130321075ba74ba43ba71baa5b4a3b4a1b4a0b460b4869491846052653254b143b150b140b1b04184b064b0b680 box19941_25_gram285_run0_eq (box19941_25_gram285_run32_eq)

def box19941_25_gram285 : Tree 12 := .close 50 0x54204296928550b495749764b05485b385a375a374a382a3b0a3a2539543506293714351b341a3415341a5315431a031403164b0b680a130321075ba74ba43ba71baa5b4a3b4a1b4a0b460b4869491846052653254b143b150b140b1b04184b064b0b680
private theorem box19941_25_gram285_checked : box19941_25_gram285.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram284_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram285_run (by decide +kernel)

private def box19941_25_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram284_right.bind (run row19941Orientation.signs 32 0x809480a3a063906292b184b063b0b9809184b654b05490625062653292b16351b25184b064b0b9806180b94021303210907660b486949084b0a380a32153605265329781a051a341534190415041403164b0b680321043baa5b4a1b48694918454b184b064b0))).map Grid.toRows)
private def box19941_25_gram286_run0 : Option (Grid 12) := box19941_25_gram286_run0Rows.map Grid.ofRows
private theorem box19941_25_gram286_run0_eq : (box19941_25_gram284_right.bind (run row19941Orientation.signs 32 0x809480a3a063906292b184b063b0b9809184b654b05490625062653292b16351b25184b064b0b9806180b94021303210907660b486949084b0a380a32153605265329781a051a341534190415041403164b0b680321043baa5b4a1b48694918454b184b064b0)) = box19941_25_gram286_run0 := by decide +kernel

private def box19941_25_gram286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram286_run0.bind (run row19941Orientation.signs 19 0x809480a3a063906292b184b063b0b9809184b654b05490625062653292b16351b25184b064b0))).map Grid.toRows)
private def box19941_25_gram286_run32 : Option (Grid 12) := box19941_25_gram286_run32Rows.map Grid.ofRows
private theorem box19941_25_gram286_run32_eq : (box19941_25_gram286_run0.bind (run row19941Orientation.signs 19 0x809480a3a063906292b184b063b0b9809184b654b05490625062653292b16351b25184b064b0)) = box19941_25_gram286_run32 := by decide +kernel

private theorem box19941_25_gram286_run : box19941_25_gram284_right.bind (run row19941Orientation.signs 51 0x809480a3a063906292b184b063b0b9809184b654b05490625062653292b16351b25184b064b0b9806180b94021303210907660b486949084b0a380a32153605265329781a051a341534190415041403164b0b680321043baa5b4a1b48694918454b184b064b0) = box19941_25_gram286_run32 :=
  run_from_eq row19941Orientation.signs 32 19 0x809480a3a063906292b184b063b0b9809184b654b05490625062653292b16351b25184b064b0b9806180b94021303210907660b486949084b0a380a32153605265329781a051a341534190415041403164b0b680321043baa5b4a1b48694918454b184b064b0 box19941_25_gram286_run0_eq (box19941_25_gram286_run32_eq)

def box19941_25_gram286 : Tree 12 := .close 51 0x809480a3a063906292b184b063b0b9809184b654b05490625062653292b16351b25184b064b0b9806180b94021303210907660b486949084b0a380a32153605265329781a051a341534190415041403164b0b680321043baa5b4a1b48694918454b184b064b0
private theorem box19941_25_gram286_checked : box19941_25_gram286.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram284_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram286_run (by decide +kernel)

def box19941_25_gram284 : Tree 12 := .split 34 0xb6a78694215364b0b680a63060b4869464b0b6a7a630632084b080a38173b07360526532a5b17081b671954153415041a0314031632043baa8b387b3a1b381b3a0b3b7a3 4 11 (38475957199675) box19941_25_gram285 box19941_25_gram286
private theorem box19941_25_gram284_checked : box19941_25_gram284.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram283_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram284_run box19941_25_gram284_left_eq box19941_25_gram284_right_eq box19941_25_gram285_checked box19941_25_gram286_checked

private def box19941_25_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram283_right.bind (run row19941Orientation.signs 13 0xa541a53154baa1b5a5b353626532321021b5b253b251534143ba))).map Grid.toRows)
private def box19941_25_gram287_run0 : Option (Grid 12) := box19941_25_gram287_run0Rows.map Grid.ofRows
private theorem box19941_25_gram287_run0_eq : (box19941_25_gram283_right.bind (run row19941Orientation.signs 13 0xa541a53154baa1b5a5b353626532321021b5b253b251534143ba)) = box19941_25_gram287_run0 := by decide +kernel

private theorem box19941_25_gram287_run : box19941_25_gram283_right.bind (run row19941Orientation.signs 13 0xa541a53154baa1b5a5b353626532321021b5b253b251534143ba) = box19941_25_gram287_run0 :=
  box19941_25_gram287_run0_eq

def box19941_25_gram287 : Tree 12 := .close 13 0xa541a53154baa1b5a5b353626532321021b5b253b251534143ba
private theorem box19941_25_gram287_checked : box19941_25_gram287.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram283_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram287_run (by decide +kernel)

def box19941_25_gram283 : Tree 12 := .split 13 0xa043a341b0414031657143516120a1b4605254b150b1b051b041 3 11 (-106521794291262) box19941_25_gram284 box19941_25_gram287
private theorem box19941_25_gram283_checked : box19941_25_gram283.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram275_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram283_run box19941_25_gram283_left_eq box19941_25_gram283_right_eq box19941_25_gram284_checked box19941_25_gram287_checked

def box19941_25_gram275 : Tree 12 := .split 4 0x4031435143ba54b1 1 11 (83839848594065) box19941_25_gram276 box19941_25_gram283
theorem box19941_25_gram275_checked : box19941_25_gram275.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram274_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram275_run box19941_25_gram275_left_eq box19941_25_gram275_right_eq box19941_25_gram276_checked box19941_25_gram283_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
