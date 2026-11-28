module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.Bounds

/-! # Gram checks for row 19941 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_27_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram250_left.bind (run row19941Orientation.signs 4 0x4031435143ba54b1))).map Grid.toRows)
private def box19941_27_gram251_run0 : Option (Grid 12) := box19941_27_gram251_run0Rows.map Grid.ofRows
private theorem box19941_27_gram251_run0_eq : (box19941_27_gram250_left.bind (run row19941Orientation.signs 4 0x4031435143ba54b1)) = box19941_27_gram251_run0 := by decide +kernel

private theorem box19941_27_gram251_run : box19941_27_gram250_left.bind (run row19941Orientation.signs 4 0x4031435143ba54b1) = box19941_27_gram251_run0 :=
  box19941_27_gram251_run0_eq

private def box19941_27_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram251_run0 0 0 1 11 (84708178831131) false).map Grid.toRows)
private def box19941_27_gram251_left : Option (Grid 12) := box19941_27_gram251_leftRows.map Grid.ofRows
private theorem box19941_27_gram251_left_eq : splitChild? row19941Orientation.signs box19941_27_gram251_run0 0 0 1 11 (84708178831131) false = box19941_27_gram251_left := by decide +kernel

private def box19941_27_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram251_run0 0 0 1 11 (84708178831131) true).map Grid.toRows)
private def box19941_27_gram251_right : Option (Grid 12) := box19941_27_gram251_rightRows.map Grid.ofRows
private theorem box19941_27_gram251_right_eq : splitChild? row19941Orientation.signs box19941_27_gram251_run0 0 0 1 11 (84708178831131) true = box19941_27_gram251_right := by decide +kernel

private def box19941_27_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram251_left.bind (run row19941Orientation.signs 6 0xa341a2b5a5b4a1b4b251b051))).map Grid.toRows)
private def box19941_27_gram252_run0 : Option (Grid 12) := box19941_27_gram252_run0Rows.map Grid.ofRows
private theorem box19941_27_gram252_run0_eq : (box19941_27_gram251_left.bind (run row19941Orientation.signs 6 0xa341a2b5a5b4a1b4b251b051)) = box19941_27_gram252_run0 := by decide +kernel

private theorem box19941_27_gram252_run : box19941_27_gram251_left.bind (run row19941Orientation.signs 6 0xa341a2b5a5b4a1b4b251b051) = box19941_27_gram252_run0 :=
  box19941_27_gram252_run0_eq

private def box19941_27_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram252_run0 0 0 3 11 (-107299416468304) false).map Grid.toRows)
private def box19941_27_gram252_left : Option (Grid 12) := box19941_27_gram252_leftRows.map Grid.ofRows
private theorem box19941_27_gram252_left_eq : splitChild? row19941Orientation.signs box19941_27_gram252_run0 0 0 3 11 (-107299416468304) false = box19941_27_gram252_left := by decide +kernel

private def box19941_27_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram252_run0 0 0 3 11 (-107299416468304) true).map Grid.toRows)
private def box19941_27_gram252_right : Option (Grid 12) := box19941_27_gram252_rightRows.map Grid.ofRows
private theorem box19941_27_gram252_right_eq : splitChild? row19941Orientation.signs box19941_27_gram252_run0 0 0 3 11 (-107299416468304) true = box19941_27_gram252_right := by decide +kernel

private def box19941_27_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram252_left.bind (run row19941Orientation.signs 13 0x6532657163206120605250b1b0737081a8b387b3a1b381b3b731))).map Grid.toRows)
private def box19941_27_gram253_run0 : Option (Grid 12) := box19941_27_gram253_run0Rows.map Grid.ofRows
private theorem box19941_27_gram253_run0_eq : (box19941_27_gram252_left.bind (run row19941Orientation.signs 13 0x6532657163206120605250b1b0737081a8b387b3a1b381b3b731)) = box19941_27_gram253_run0 := by decide +kernel

private theorem box19941_27_gram253_run : box19941_27_gram252_left.bind (run row19941Orientation.signs 13 0x6532657163206120605250b1b0737081a8b387b3a1b381b3b731) = box19941_27_gram253_run0 :=
  box19941_27_gram253_run0_eq

private def box19941_27_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram253_run0 0 0 4 11 (39525703556789) false).map Grid.toRows)
private def box19941_27_gram253_left : Option (Grid 12) := box19941_27_gram253_leftRows.map Grid.ofRows
private theorem box19941_27_gram253_left_eq : splitChild? row19941Orientation.signs box19941_27_gram253_run0 0 0 4 11 (39525703556789) false = box19941_27_gram253_left := by decide +kernel

private def box19941_27_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram253_run0 0 0 4 11 (39525703556789) true).map Grid.toRows)
private def box19941_27_gram253_right : Option (Grid 12) := box19941_27_gram253_rightRows.map Grid.ofRows
private theorem box19941_27_gram253_right_eq : splitChild? row19941Orientation.signs box19941_27_gram253_run0 0 0 4 11 (39525703556789) true = box19941_27_gram253_right := by decide +kernel

private def box19941_27_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram253_left.bind (run row19941Orientation.signs 32 0x906460a39062605265325031403164b063b092a0a940b640b630a6306320321043bab6a763a79076a9b4a0b460b49084b7a3b0a380a39753a2532153954360526532a5b1b671a341534190415031403184b064b0a630a13021306320321043bab6a7a5b4a3b4a0b493849184a8b384b3a0b3b7a380a32153b043a0436052a67143519541a341534150415431a031403143baa3b4a1b454b184b0))).map Grid.toRows)
private def box19941_27_gram254_run0 : Option (Grid 12) := box19941_27_gram254_run0Rows.map Grid.ofRows
private theorem box19941_27_gram254_run0_eq : (box19941_27_gram253_left.bind (run row19941Orientation.signs 32 0x906460a39062605265325031403164b063b092a0a940b640b630a6306320321043bab6a763a79076a9b4a0b460b49084b7a3b0a380a39753a2532153954360526532a5b1b671a341534190415031403184b064b0a630a13021306320321043bab6a7a5b4a3b4a0b493849184a8b384b3a0b3b7a380a32153b043a0436052a67143519541a341534150415431a031403143baa3b4a1b454b184b0)) = box19941_27_gram254_run0 := by decide +kernel

private def box19941_27_gram254_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram254_run0.bind (run row19941Orientation.signs 32 0x906460a39062605265325031403164b063b092a0a940b640b630a6306320321043bab6a763a79076a9b4a0b460b49084b7a3b0a380a39753a2532153954360526532a5b1b671a341534190415031403184b064b0a630a1302130))).map Grid.toRows)
private def box19941_27_gram254_run32 : Option (Grid 12) := box19941_27_gram254_run32Rows.map Grid.ofRows
private theorem box19941_27_gram254_run32_eq : (box19941_27_gram254_run0.bind (run row19941Orientation.signs 32 0x906460a39062605265325031403164b063b092a0a940b640b630a6306320321043bab6a763a79076a9b4a0b460b49084b7a3b0a380a39753a2532153954360526532a5b1b671a341534190415031403184b064b0a630a1302130)) = box19941_27_gram254_run32 := by decide +kernel

private def box19941_27_gram254_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram254_run32.bind (run row19941Orientation.signs 13 0x906460a39062605265325031403164b063b092a0a940b640b630))).map Grid.toRows)
private def box19941_27_gram254_run64 : Option (Grid 12) := box19941_27_gram254_run64Rows.map Grid.ofRows
private theorem box19941_27_gram254_run64_eq : (box19941_27_gram254_run32.bind (run row19941Orientation.signs 13 0x906460a39062605265325031403164b063b092a0a940b640b630)) = box19941_27_gram254_run64 := by decide +kernel

private theorem box19941_27_gram254_run : box19941_27_gram253_left.bind (run row19941Orientation.signs 77 0x906460a39062605265325031403164b063b092a0a940b640b630a6306320321043bab6a763a79076a9b4a0b460b49084b7a3b0a380a39753a2532153954360526532a5b1b671a341534190415031403184b064b0a630a13021306320321043bab6a7a5b4a3b4a0b493849184a8b384b3a0b3b7a380a32153b043a0436052a67143519541a341534150415431a031403143baa3b4a1b454b184b0) = box19941_27_gram254_run64 :=
  run_from_eq row19941Orientation.signs 32 45 0x906460a39062605265325031403164b063b092a0a940b640b630a6306320321043bab6a763a79076a9b4a0b460b49084b7a3b0a380a39753a2532153954360526532a5b1b671a341534190415031403184b064b0a630a13021306320321043bab6a7a5b4a3b4a0b493849184a8b384b3a0b3b7a380a32153b043a0436052a67143519541a341534150415431a031403143baa3b4a1b454b184b0 box19941_27_gram254_run0_eq (run_from_eq row19941Orientation.signs 32 13 0x906460a39062605265325031403164b063b092a0a940b640b630a6306320321043bab6a763a79076a9b4a0b460b49084b7a3b0a380a39753a2532153954360526532a5b1b671a341534190415031403184b064b0a630a1302130 box19941_27_gram254_run32_eq (box19941_27_gram254_run64_eq))

def box19941_27_gram254 : Tree 12 := .close 77 0x906460a39062605265325031403164b063b092a0a940b640b630a6306320321043bab6a763a79076a9b4a0b460b49084b7a3b0a380a39753a2532153954360526532a5b1b671a341534190415031403184b064b0a630a13021306320321043bab6a7a5b4a3b4a0b493849184a8b384b3a0b3b7a380a32153b043a0436052a67143519541a341534150415431a031403143baa3b4a1b454b184b0
private theorem box19941_27_gram254_checked : box19941_27_gram254.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram253_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram254_run (by decide +kernel)

private def box19941_27_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram253_right.bind (run row19941Orientation.signs 31 0x605250b1b0a3a2532153a051213050b1b0a3a05150b1b0a3a05150b13210a8b3b0a32153a34121303210a5b3a0b321534351a051534143baa5b4a1b454b1))).map Grid.toRows)
private def box19941_27_gram255_run0 : Option (Grid 12) := box19941_27_gram255_run0Rows.map Grid.ofRows
private theorem box19941_27_gram255_run0_eq : (box19941_27_gram253_right.bind (run row19941Orientation.signs 31 0x605250b1b0a3a2532153a051213050b1b0a3a05150b1b0a3a05150b13210a8b3b0a32153a34121303210a5b3a0b321534351a051534143baa5b4a1b454b1)) = box19941_27_gram255_run0 := by decide +kernel

private theorem box19941_27_gram255_run : box19941_27_gram253_right.bind (run row19941Orientation.signs 31 0x605250b1b0a3a2532153a051213050b1b0a3a05150b1b0a3a05150b13210a8b3b0a32153a34121303210a5b3a0b321534351a051534143baa5b4a1b454b1) = box19941_27_gram255_run0 :=
  box19941_27_gram255_run0_eq

private def box19941_27_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram255_run0 0 0 4 11 (45173512966082) false).map Grid.toRows)
private def box19941_27_gram255_left : Option (Grid 12) := box19941_27_gram255_leftRows.map Grid.ofRows
private theorem box19941_27_gram255_left_eq : splitChild? row19941Orientation.signs box19941_27_gram255_run0 0 0 4 11 (45173512966082) false = box19941_27_gram255_left := by decide +kernel

private def box19941_27_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram255_run0 0 0 4 11 (45173512966082) true).map Grid.toRows)
private def box19941_27_gram255_right : Option (Grid 12) := box19941_27_gram255_rightRows.map Grid.ofRows
private theorem box19941_27_gram255_right_eq : splitChild? row19941Orientation.signs box19941_27_gram255_run0 0 0 4 11 (45173512966082) true = box19941_27_gram255_right := by decide +kernel

private def box19941_27_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram255_left.bind (run row19941Orientation.signs 32 0xb840843043104098809480a390626052653292315031403184b021306320321043baa0b460b493849184a8b381a3b0a380a3215360526532b671a051a341534190415031403184b064b021306120321043bab6a7a3b4a0b460b49184a8b3b7a3b0a380a32153a632b6714351a051a34153415041403184b064b0612043bab6a7a5b4a3b4a1b4a632603254b16320))).map Grid.toRows)
private def box19941_27_gram256_run0 : Option (Grid 12) := box19941_27_gram256_run0Rows.map Grid.ofRows
private theorem box19941_27_gram256_run0_eq : (box19941_27_gram255_left.bind (run row19941Orientation.signs 32 0xb840843043104098809480a390626052653292315031403184b021306320321043baa0b460b493849184a8b381a3b0a380a3215360526532b671a051a341534190415031403184b064b021306120321043bab6a7a3b4a0b460b49184a8b3b7a3b0a380a32153a632b6714351a051a34153415041403184b064b0612043bab6a7a5b4a3b4a1b4a632603254b16320)) = box19941_27_gram256_run0 := by decide +kernel

private def box19941_27_gram256_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram256_run0.bind (run row19941Orientation.signs 32 0xb840843043104098809480a390626052653292315031403184b021306320321043baa0b460b493849184a8b381a3b0a380a3215360526532b671a051a341534190415031403184b064b021306120))).map Grid.toRows)
private def box19941_27_gram256_run32 : Option (Grid 12) := box19941_27_gram256_run32Rows.map Grid.ofRows
private theorem box19941_27_gram256_run32_eq : (box19941_27_gram256_run0.bind (run row19941Orientation.signs 32 0xb840843043104098809480a390626052653292315031403184b021306320321043baa0b460b493849184a8b381a3b0a380a3215360526532b671a051a341534190415031403184b064b021306120)) = box19941_27_gram256_run32 := by decide +kernel

private def box19941_27_gram256_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram256_run32.bind (run row19941Orientation.signs 7 0xb840843043104098809480a39062))).map Grid.toRows)
private def box19941_27_gram256_run64 : Option (Grid 12) := box19941_27_gram256_run64Rows.map Grid.ofRows
private theorem box19941_27_gram256_run64_eq : (box19941_27_gram256_run32.bind (run row19941Orientation.signs 7 0xb840843043104098809480a39062)) = box19941_27_gram256_run64 := by decide +kernel

private theorem box19941_27_gram256_run : box19941_27_gram255_left.bind (run row19941Orientation.signs 71 0xb840843043104098809480a390626052653292315031403184b021306320321043baa0b460b493849184a8b381a3b0a380a3215360526532b671a051a341534190415031403184b064b021306120321043bab6a7a3b4a0b460b49184a8b3b7a3b0a380a32153a632b6714351a051a34153415041403184b064b0612043bab6a7a5b4a3b4a1b4a632603254b16320) = box19941_27_gram256_run64 :=
  run_from_eq row19941Orientation.signs 32 39 0xb840843043104098809480a390626052653292315031403184b021306320321043baa0b460b493849184a8b381a3b0a380a3215360526532b671a051a341534190415031403184b064b021306120321043bab6a7a3b4a0b460b49184a8b3b7a3b0a380a32153a632b6714351a051a34153415041403184b064b0612043bab6a7a5b4a3b4a1b4a632603254b16320 box19941_27_gram256_run0_eq (run_from_eq row19941Orientation.signs 32 7 0xb840843043104098809480a390626052653292315031403184b021306320321043baa0b460b493849184a8b381a3b0a380a3215360526532b671a051a341534190415031403184b064b021306120 box19941_27_gram256_run32_eq (box19941_27_gram256_run64_eq))

def box19941_27_gram256 : Tree 12 := .close 71 0xb840843043104098809480a390626052653292315031403184b021306320321043baa0b460b493849184a8b381a3b0a380a3215360526532b671a051a341534190415031403184b064b021306120321043bab6a7a3b4a0b460b49184a8b3b7a3b0a380a32153a632b6714351a051a34153415041403184b064b0612043bab6a7a5b4a3b4a1b4a632603254b16320
private theorem box19941_27_gram256_checked : box19941_27_gram256.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram255_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram256_run (by decide +kernel)

private def box19941_27_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram255_right.bind (run row19941Orientation.signs 32 0xb6a760b48694b054b0a380a35062605250b1a05184b064b0b680b730b6a760b48694b054b0a380a35062605250b1a05184b064b0b680b73060b48694b0a380a35062605250b1b051a05184b064b0b68060b48694b0a380a35062b051a05164b0b68060b486945062605250b184b064b0b68060b48694b0a380a3a05184b064b0b6808694b0a380a3605250b1a05184b064b0b6808694b0a380a3605250b1a05184b064b0b680b6a760b48694b0a380a3605250b1b671a051403184b064b0a63063206120321043bab6a760b4a8b3b7a3b0a380a321536052a63250b1b671a051a34153415031403121306320321043bab6a7a8b370b3b7a3b0a3a2532153615265324351a0517051a3415341a6306320321075ba43baa5b4a1b4215354b121303210))).map Grid.toRows)
private def box19941_27_gram257_run0 : Option (Grid 12) := box19941_27_gram257_run0Rows.map Grid.ofRows
private theorem box19941_27_gram257_run0_eq : (box19941_27_gram255_right.bind (run row19941Orientation.signs 32 0xb6a760b48694b054b0a380a35062605250b1a05184b064b0b680b730b6a760b48694b054b0a380a35062605250b1a05184b064b0b680b73060b48694b0a380a35062605250b1b051a05184b064b0b68060b48694b0a380a35062b051a05164b0b68060b486945062605250b184b064b0b68060b48694b0a380a3a05184b064b0b6808694b0a380a3605250b1a05184b064b0b6808694b0a380a3605250b1a05184b064b0b680b6a760b48694b0a380a3605250b1b671a051403184b064b0a63063206120321043bab6a760b4a8b3b7a3b0a380a321536052a63250b1b671a051a34153415031403121306320321043bab6a7a8b370b3b7a3b0a3a2532153615265324351a0517051a3415341a6306320321075ba43baa5b4a1b4215354b121303210)) = box19941_27_gram257_run0 := by decide +kernel

private def box19941_27_gram257_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram257_run0.bind (run row19941Orientation.signs 32 0xb6a760b48694b054b0a380a35062605250b1a05184b064b0b680b730b6a760b48694b054b0a380a35062605250b1a05184b064b0b680b73060b48694b0a380a35062605250b1b051a05184b064b0b68060b48694b0a380a35062b051a05164b0b68060b486945062605250b184b064b0b68060b48694b0a380a3a05184b064b0b6808694b0a380a3605250b1a05184b064b0b6808694b0a380a3605250b1a05184b064b0b680b6a760b48694b0a380a3605250b1b671a051403184b064b0a63063206120321043bab6a760b4a8b3b7a3b0a380a321536052a63250b1b671a051a341))).map Grid.toRows)
private def box19941_27_gram257_run32 : Option (Grid 12) := box19941_27_gram257_run32Rows.map Grid.ofRows
private theorem box19941_27_gram257_run32_eq : (box19941_27_gram257_run0.bind (run row19941Orientation.signs 32 0xb6a760b48694b054b0a380a35062605250b1a05184b064b0b680b730b6a760b48694b054b0a380a35062605250b1a05184b064b0b680b73060b48694b0a380a35062605250b1b051a05184b064b0b68060b48694b0a380a35062b051a05164b0b68060b486945062605250b184b064b0b68060b48694b0a380a3a05184b064b0b6808694b0a380a3605250b1a05184b064b0b6808694b0a380a3605250b1a05184b064b0b680b6a760b48694b0a380a3605250b1b671a051403184b064b0a63063206120321043bab6a760b4a8b3b7a3b0a380a321536052a63250b1b671a051a341)) = box19941_27_gram257_run32 := by decide +kernel

private def box19941_27_gram257_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram257_run32.bind (run row19941Orientation.signs 32 0xb6a760b48694b054b0a380a35062605250b1a05184b064b0b680b730b6a760b48694b054b0a380a35062605250b1a05184b064b0b680b73060b48694b0a380a35062605250b1b051a05184b064b0b68060b48694b0a380a35062b051a05164b0b68060b486945062605250b184b064b0b68060b48694b0a380a3a05184b064b0b6808694b0a380a3605250b1a05184b064b0b6808694b0a380a3605250b1a05184b0))).map Grid.toRows)
private def box19941_27_gram257_run64 : Option (Grid 12) := box19941_27_gram257_run64Rows.map Grid.ofRows
private theorem box19941_27_gram257_run64_eq : (box19941_27_gram257_run32.bind (run row19941Orientation.signs 32 0xb6a760b48694b054b0a380a35062605250b1a05184b064b0b680b730b6a760b48694b054b0a380a35062605250b1a05184b064b0b680b73060b48694b0a380a35062605250b1b051a05184b064b0b68060b48694b0a380a35062b051a05164b0b68060b486945062605250b184b064b0b68060b48694b0a380a3a05184b064b0b6808694b0a380a3605250b1a05184b064b0b6808694b0a380a3605250b1a05184b0)) = box19941_27_gram257_run64 := by decide +kernel

private def box19941_27_gram257_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram257_run64.bind (run row19941Orientation.signs 32 0xb6a760b48694b054b0a380a35062605250b1a05184b064b0b680b730b6a760b48694b054b0a380a35062605250b1a05184b064b0b680b73060b48694b0a380a35062605250b1b051a05184b064b0b68060b48694b0a380a35062b051a05164b0b680))).map Grid.toRows)
private def box19941_27_gram257_run96 : Option (Grid 12) := box19941_27_gram257_run96Rows.map Grid.ofRows
private theorem box19941_27_gram257_run96_eq : (box19941_27_gram257_run64.bind (run row19941Orientation.signs 32 0xb6a760b48694b054b0a380a35062605250b1a05184b064b0b680b730b6a760b48694b054b0a380a35062605250b1a05184b064b0b680b73060b48694b0a380a35062605250b1b051a05184b064b0b68060b48694b0a380a35062b051a05164b0b680)) = box19941_27_gram257_run96 := by decide +kernel

private def box19941_27_gram257_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram257_run96.bind (run row19941Orientation.signs 17 0xb6a760b48694b054b0a380a35062605250b1a05184b064b0b680b730b6a760b48694))).map Grid.toRows)
private def box19941_27_gram257_run128 : Option (Grid 12) := box19941_27_gram257_run128Rows.map Grid.ofRows
private theorem box19941_27_gram257_run128_eq : (box19941_27_gram257_run96.bind (run row19941Orientation.signs 17 0xb6a760b48694b054b0a380a35062605250b1a05184b064b0b680b730b6a760b48694)) = box19941_27_gram257_run128 := by decide +kernel

private theorem box19941_27_gram257_run : box19941_27_gram255_right.bind (run row19941Orientation.signs 145 0xb6a760b48694b054b0a380a35062605250b1a05184b064b0b680b730b6a760b48694b054b0a380a35062605250b1a05184b064b0b680b73060b48694b0a380a35062605250b1b051a05184b064b0b68060b48694b0a380a35062b051a05164b0b68060b486945062605250b184b064b0b68060b48694b0a380a3a05184b064b0b6808694b0a380a3605250b1a05184b064b0b6808694b0a380a3605250b1a05184b064b0b680b6a760b48694b0a380a3605250b1b671a051403184b064b0a63063206120321043bab6a760b4a8b3b7a3b0a380a321536052a63250b1b671a051a34153415031403121306320321043bab6a7a8b370b3b7a3b0a3a2532153615265324351a0517051a3415341a6306320321075ba43baa5b4a1b4215354b121303210) = box19941_27_gram257_run128 :=
  run_from_eq row19941Orientation.signs 32 113 0xb6a760b48694b054b0a380a35062605250b1a05184b064b0b680b730b6a760b48694b054b0a380a35062605250b1a05184b064b0b680b73060b48694b0a380a35062605250b1b051a05184b064b0b68060b48694b0a380a35062b051a05164b0b68060b486945062605250b184b064b0b68060b48694b0a380a3a05184b064b0b6808694b0a380a3605250b1a05184b064b0b6808694b0a380a3605250b1a05184b064b0b680b6a760b48694b0a380a3605250b1b671a051403184b064b0a63063206120321043bab6a760b4a8b3b7a3b0a380a321536052a63250b1b671a051a34153415031403121306320321043bab6a7a8b370b3b7a3b0a3a2532153615265324351a0517051a3415341a6306320321075ba43baa5b4a1b4215354b121303210 box19941_27_gram257_run0_eq (run_from_eq row19941Orientation.signs 32 81 0xb6a760b48694b054b0a380a35062605250b1a05184b064b0b680b730b6a760b48694b054b0a380a35062605250b1a05184b064b0b680b73060b48694b0a380a35062605250b1b051a05184b064b0b68060b48694b0a380a35062b051a05164b0b68060b486945062605250b184b064b0b68060b48694b0a380a3a05184b064b0b6808694b0a380a3605250b1a05184b064b0b6808694b0a380a3605250b1a05184b064b0b680b6a760b48694b0a380a3605250b1b671a051403184b064b0a63063206120321043bab6a760b4a8b3b7a3b0a380a321536052a63250b1b671a051a341 box19941_27_gram257_run32_eq (run_from_eq row19941Orientation.signs 32 49 0xb6a760b48694b054b0a380a35062605250b1a05184b064b0b680b730b6a760b48694b054b0a380a35062605250b1a05184b064b0b680b73060b48694b0a380a35062605250b1b051a05184b064b0b68060b48694b0a380a35062b051a05164b0b68060b486945062605250b184b064b0b68060b48694b0a380a3a05184b064b0b6808694b0a380a3605250b1a05184b064b0b6808694b0a380a3605250b1a05184b0 box19941_27_gram257_run64_eq (run_from_eq row19941Orientation.signs 32 17 0xb6a760b48694b054b0a380a35062605250b1a05184b064b0b680b730b6a760b48694b054b0a380a35062605250b1a05184b064b0b680b73060b48694b0a380a35062605250b1b051a05184b064b0b68060b48694b0a380a35062b051a05164b0b680 box19941_27_gram257_run96_eq (box19941_27_gram257_run128_eq))))

private def box19941_27_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram257_run128 0 0 1 11 (79060369421838) false).map Grid.toRows)
private def box19941_27_gram257_left : Option (Grid 12) := box19941_27_gram257_leftRows.map Grid.ofRows
private theorem box19941_27_gram257_left_eq : splitChild? row19941Orientation.signs box19941_27_gram257_run128 0 0 1 11 (79060369421838) false = box19941_27_gram257_left := by decide +kernel

private def box19941_27_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram257_run128 0 0 1 11 (79060369421838) true).map Grid.toRows)
private def box19941_27_gram257_right : Option (Grid 12) := box19941_27_gram257_rightRows.map Grid.ofRows
private theorem box19941_27_gram257_right_eq : splitChild? row19941Orientation.signs box19941_27_gram257_run128 0 0 1 11 (79060369421838) true = box19941_27_gram257_right := by decide +kernel

private def box19941_27_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram257_left.bind (run row19941Orientation.signs 15 0x65306510531061b460b45062605250b140b1b051b03164b0b68065206120))).map Grid.toRows)
private def box19941_27_gram258_run0 : Option (Grid 12) := box19941_27_gram258_run0Rows.map Grid.ofRows
private theorem box19941_27_gram258_run0_eq : (box19941_27_gram257_left.bind (run row19941Orientation.signs 15 0x65306510531061b460b45062605250b140b1b051b03164b0b68065206120)) = box19941_27_gram258_run0 := by decide +kernel

private theorem box19941_27_gram258_run : box19941_27_gram257_left.bind (run row19941Orientation.signs 15 0x65306510531061b460b45062605250b140b1b051b03164b0b68065206120) = box19941_27_gram258_run0 :=
  box19941_27_gram258_run0_eq

def box19941_27_gram258 : Tree 12 := .close 15 0x65306510531061b460b45062605250b140b1b051b03164b0b68065206120
private theorem box19941_27_gram258_checked : box19941_27_gram258.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram257_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram258_run (by decide +kernel)

private def box19941_27_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram257_right.bind (run row19941Orientation.signs 25 0x809480a3a063a653906260526532a051a34192314031a8b084b063b043b0b6302130a1b49384918481b350b140b1b05184b0))).map Grid.toRows)
private def box19941_27_gram259_run0 : Option (Grid 12) := box19941_27_gram259_run0Rows.map Grid.ofRows
private theorem box19941_27_gram259_run0_eq : (box19941_27_gram257_right.bind (run row19941Orientation.signs 25 0x809480a3a063a653906260526532a051a34192314031a8b084b063b043b0b6302130a1b49384918481b350b140b1b05184b0)) = box19941_27_gram259_run0 := by decide +kernel

private theorem box19941_27_gram259_run : box19941_27_gram257_right.bind (run row19941Orientation.signs 25 0x809480a3a063a653906260526532a051a34192314031a8b084b063b043b0b6302130a1b49384918481b350b140b1b05184b0) = box19941_27_gram259_run0 :=
  box19941_27_gram259_run0_eq

def box19941_27_gram259 : Tree 12 := .close 25 0x809480a3a063a653906260526532a051a34192314031a8b084b063b043b0b6302130a1b49384918481b350b140b1b05184b0
private theorem box19941_27_gram259_checked : box19941_27_gram259.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram257_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram259_run (by decide +kernel)

def box19941_27_gram257 : Tree 12 := .split 145 0xb6a760b48694b054b0a380a35062605250b1a05184b064b0b680b730b6a760b48694b054b0a380a35062605250b1a05184b064b0b680b73060b48694b0a380a35062605250b1b051a05184b064b0b68060b48694b0a380a35062b051a05164b0b68060b486945062605250b184b064b0b68060b48694b0a380a3a05184b064b0b6808694b0a380a3605250b1a05184b064b0b6808694b0a380a3605250b1a05184b064b0b680b6a760b48694b0a380a3605250b1b671a051403184b064b0a63063206120321043bab6a760b4a8b3b7a3b0a380a321536052a63250b1b671a051a34153415031403121306320321043bab6a7a8b370b3b7a3b0a3a2532153615265324351a0517051a3415341a6306320321075ba43baa5b4a1b4215354b121303210 1 11 (79060369421838) box19941_27_gram258 box19941_27_gram259
private theorem box19941_27_gram257_checked : box19941_27_gram257.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram255_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram257_run box19941_27_gram257_left_eq box19941_27_gram257_right_eq box19941_27_gram258_checked box19941_27_gram259_checked

def box19941_27_gram255 : Tree 12 := .split 31 0x605250b1b0a3a2532153a051213050b1b0a3a05150b1b0a3a05150b13210a8b3b0a32153a34121303210a5b3a0b321534351a051534143baa5b4a1b454b1 4 11 (45173512966082) box19941_27_gram256 box19941_27_gram257
private theorem box19941_27_gram255_checked : box19941_27_gram255.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram253_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram255_run box19941_27_gram255_left_eq box19941_27_gram255_right_eq box19941_27_gram256_checked box19941_27_gram257_checked

def box19941_27_gram253 : Tree 12 := .split 13 0x6532657163206120605250b1b0737081a8b387b3a1b381b3b731 4 11 (39525703556789) box19941_27_gram254 box19941_27_gram255
private theorem box19941_27_gram253_checked : box19941_27_gram253.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram252_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram253_run box19941_27_gram253_left_eq box19941_27_gram253_right_eq box19941_27_gram254_checked box19941_27_gram255_checked

private def box19941_27_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram252_right.bind (run row19941Orientation.signs 3 0x10b3b04343b1))).map Grid.toRows)
private def box19941_27_gram260_run0 : Option (Grid 12) := box19941_27_gram260_run0Rows.map Grid.ofRows
private theorem box19941_27_gram260_run0_eq : (box19941_27_gram252_right.bind (run row19941Orientation.signs 3 0x10b3b04343b1)) = box19941_27_gram260_run0 := by decide +kernel

private theorem box19941_27_gram260_run : box19941_27_gram252_right.bind (run row19941Orientation.signs 3 0x10b3b04343b1) = box19941_27_gram260_run0 :=
  box19941_27_gram260_run0_eq

def box19941_27_gram260 : Tree 12 := .close 3 0x10b3b04343b1
private theorem box19941_27_gram260_checked : box19941_27_gram260.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram252_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram260_run (by decide +kernel)

def box19941_27_gram252 : Tree 12 := .split 6 0xa341a2b5a5b4a1b4b251b051 3 11 (-107299416468304) box19941_27_gram253 box19941_27_gram260
private theorem box19941_27_gram252_checked : box19941_27_gram252.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram251_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram252_run box19941_27_gram252_left_eq box19941_27_gram252_right_eq box19941_27_gram253_checked box19941_27_gram260_checked

private def box19941_27_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram251_right.bind (run row19941Orientation.signs 22 0xa0b3a04360526532a341b0415041403165714351a05163206120a2b5a5b4a1b4605254b150b1b251b051b041))).map Grid.toRows)
private def box19941_27_gram261_run0 : Option (Grid 12) := box19941_27_gram261_run0Rows.map Grid.ofRows
private theorem box19941_27_gram261_run0_eq : (box19941_27_gram251_right.bind (run row19941Orientation.signs 22 0xa0b3a04360526532a341b0415041403165714351a05163206120a2b5a5b4a1b4605254b150b1b251b051b041)) = box19941_27_gram261_run0 := by decide +kernel

private theorem box19941_27_gram261_run : box19941_27_gram251_right.bind (run row19941Orientation.signs 22 0xa0b3a04360526532a341b0415041403165714351a05163206120a2b5a5b4a1b4605254b150b1b251b051b041) = box19941_27_gram261_run0 :=
  box19941_27_gram261_run0_eq

private def box19941_27_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram261_run0 0 0 3 11 (-107299416468304) false).map Grid.toRows)
private def box19941_27_gram261_left : Option (Grid 12) := box19941_27_gram261_leftRows.map Grid.ofRows
private theorem box19941_27_gram261_left_eq : splitChild? row19941Orientation.signs box19941_27_gram261_run0 0 0 3 11 (-107299416468304) false = box19941_27_gram261_left := by decide +kernel

private def box19941_27_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram261_run0 0 0 3 11 (-107299416468304) true).map Grid.toRows)
private def box19941_27_gram261_right : Option (Grid 12) := box19941_27_gram261_rightRows.map Grid.ofRows
private theorem box19941_27_gram261_right_eq : splitChild? row19941Orientation.signs box19941_27_gram261_run0 0 0 3 11 (-107299416468304) true = box19941_27_gram261_right := by decide +kernel

private def box19941_27_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram261_left.bind (run row19941Orientation.signs 22 0x64b0b6a7a63060b4b0a380a3817360527081b6715041a031403143bab6a7a8b387b3a1b381b3b731a6306320))).map Grid.toRows)
private def box19941_27_gram262_run0 : Option (Grid 12) := box19941_27_gram262_run0Rows.map Grid.ofRows
private theorem box19941_27_gram262_run0_eq : (box19941_27_gram261_left.bind (run row19941Orientation.signs 22 0x64b0b6a7a63060b4b0a380a3817360527081b6715041a031403143bab6a7a8b387b3a1b381b3b731a6306320)) = box19941_27_gram262_run0 := by decide +kernel

private theorem box19941_27_gram262_run : box19941_27_gram261_left.bind (run row19941Orientation.signs 22 0x64b0b6a7a63060b4b0a380a3817360527081b6715041a031403143bab6a7a8b387b3a1b381b3b731a6306320) = box19941_27_gram262_run0 :=
  box19941_27_gram262_run0_eq

private def box19941_27_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram262_run0 0 0 4 11 (39525703556789) false).map Grid.toRows)
private def box19941_27_gram262_left : Option (Grid 12) := box19941_27_gram262_leftRows.map Grid.ofRows
private theorem box19941_27_gram262_left_eq : splitChild? row19941Orientation.signs box19941_27_gram262_run0 0 0 4 11 (39525703556789) false = box19941_27_gram262_left := by decide +kernel

private def box19941_27_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram262_run0 0 0 4 11 (39525703556789) true).map Grid.toRows)
private def box19941_27_gram262_right : Option (Grid 12) := box19941_27_gram262_rightRows.map Grid.ofRows
private theorem box19941_27_gram262_right_eq : splitChild? row19941Orientation.signs box19941_27_gram262_run0 0 0 4 11 (39525703556789) true = box19941_27_gram262_right := by decide +kernel

private def box19941_27_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram262_left.bind (run row19941Orientation.signs 6 0xa5b3b3415341a53143baa1b4))).map Grid.toRows)
private def box19941_27_gram263_run0 : Option (Grid 12) := box19941_27_gram263_run0Rows.map Grid.ofRows
private theorem box19941_27_gram263_run0_eq : (box19941_27_gram262_left.bind (run row19941Orientation.signs 6 0xa5b3b3415341a53143baa1b4)) = box19941_27_gram263_run0 := by decide +kernel

private theorem box19941_27_gram263_run : box19941_27_gram262_left.bind (run row19941Orientation.signs 6 0xa5b3b3415341a53143baa1b4) = box19941_27_gram263_run0 :=
  box19941_27_gram263_run0_eq

def box19941_27_gram263 : Tree 12 := .close 6 0xa5b3b3415341a53143baa1b4
private theorem box19941_27_gram263_checked : box19941_27_gram263.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram262_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram263_run (by decide +kernel)

private def box19941_27_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram262_right.bind (run row19941Orientation.signs 32 0x908480a3a063a65390626052653240b1b05184b063b092a08490a94060b49084b654b054a8b3b0a380a3a253906250626052653292b16351b251a3415041403184b064b0b9806180b9402130321043ba907660b48694b0a380a3215360526532978163514351a051a341534190415041403164b0b680618043baa5b4a1b48694918454b184b0))).map Grid.toRows)
private def box19941_27_gram264_run0 : Option (Grid 12) := box19941_27_gram264_run0Rows.map Grid.ofRows
private theorem box19941_27_gram264_run0_eq : (box19941_27_gram262_right.bind (run row19941Orientation.signs 32 0x908480a3a063a65390626052653240b1b05184b063b092a08490a94060b49084b654b054a8b3b0a380a3a253906250626052653292b16351b251a3415041403184b064b0b9806180b9402130321043ba907660b48694b0a380a3215360526532978163514351a051a341534190415041403164b0b680618043baa5b4a1b48694918454b184b0)) = box19941_27_gram264_run0 := by decide +kernel

private def box19941_27_gram264_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram264_run0.bind (run row19941Orientation.signs 32 0x908480a3a063a65390626052653240b1b05184b063b092a08490a94060b49084b654b054a8b3b0a380a3a253906250626052653292b16351b251a3415041403184b064b0b980))).map Grid.toRows)
private def box19941_27_gram264_run32 : Option (Grid 12) := box19941_27_gram264_run32Rows.map Grid.ofRows
private theorem box19941_27_gram264_run32_eq : (box19941_27_gram264_run0.bind (run row19941Orientation.signs 32 0x908480a3a063a65390626052653240b1b05184b063b092a08490a94060b49084b654b054a8b3b0a380a3a253906250626052653292b16351b251a3415041403184b064b0b980)) = box19941_27_gram264_run32 := by decide +kernel

private def box19941_27_gram264_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram264_run32.bind (run row19941Orientation.signs 3 0x908480a3a063))).map Grid.toRows)
private def box19941_27_gram264_run64 : Option (Grid 12) := box19941_27_gram264_run64Rows.map Grid.ofRows
private theorem box19941_27_gram264_run64_eq : (box19941_27_gram264_run32.bind (run row19941Orientation.signs 3 0x908480a3a063)) = box19941_27_gram264_run64 := by decide +kernel

private theorem box19941_27_gram264_run : box19941_27_gram262_right.bind (run row19941Orientation.signs 67 0x908480a3a063a65390626052653240b1b05184b063b092a08490a94060b49084b654b054a8b3b0a380a3a253906250626052653292b16351b251a3415041403184b064b0b9806180b9402130321043ba907660b48694b0a380a3215360526532978163514351a051a341534190415041403164b0b680618043baa5b4a1b48694918454b184b0) = box19941_27_gram264_run64 :=
  run_from_eq row19941Orientation.signs 32 35 0x908480a3a063a65390626052653240b1b05184b063b092a08490a94060b49084b654b054a8b3b0a380a3a253906250626052653292b16351b251a3415041403184b064b0b9806180b9402130321043ba907660b48694b0a380a3215360526532978163514351a051a341534190415041403164b0b680618043baa5b4a1b48694918454b184b0 box19941_27_gram264_run0_eq (run_from_eq row19941Orientation.signs 32 3 0x908480a3a063a65390626052653240b1b05184b063b092a08490a94060b49084b654b054a8b3b0a380a3a253906250626052653292b16351b251a3415041403184b064b0b980 box19941_27_gram264_run32_eq (box19941_27_gram264_run64_eq))

def box19941_27_gram264 : Tree 12 := .close 67 0x908480a3a063a65390626052653240b1b05184b063b092a08490a94060b49084b654b054a8b3b0a380a3a253906250626052653292b16351b251a3415041403184b064b0b9806180b9402130321043ba907660b48694b0a380a3215360526532978163514351a051a341534190415041403164b0b680618043baa5b4a1b48694918454b184b0
private theorem box19941_27_gram264_checked : box19941_27_gram264.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram262_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram264_run (by decide +kernel)

def box19941_27_gram262 : Tree 12 := .split 22 0x64b0b6a7a63060b4b0a380a3817360527081b6715041a031403143bab6a7a8b387b3a1b381b3b731a6306320 4 11 (39525703556789) box19941_27_gram263 box19941_27_gram264
private theorem box19941_27_gram262_checked : box19941_27_gram262.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram261_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram262_run box19941_27_gram262_left_eq box19941_27_gram262_right_eq box19941_27_gram263_checked box19941_27_gram264_checked

private def box19941_27_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram261_right.bind (run row19941Orientation.signs 32 0x32a5a5b3a2635362a63263b063203210b6a721b5b0a3b2536052653250b1a630213063203210a0b460b4b2a3b0a3a25321536052b67153415041a031403143bab6a7a1b5a5b3a0b3b7a3a63063206120))).map Grid.toRows)
private def box19941_27_gram265_run0 : Option (Grid 12) := box19941_27_gram265_run0Rows.map Grid.ofRows
private theorem box19941_27_gram265_run0_eq : (box19941_27_gram261_right.bind (run row19941Orientation.signs 32 0x32a5a5b3a2635362a63263b063203210b6a721b5b0a3b2536052653250b1a630213063203210a0b460b4b2a3b0a3a25321536052b67153415041a031403143bab6a7a1b5a5b3a0b3b7a3a63063206120)) = box19941_27_gram265_run0 := by decide +kernel

private def box19941_27_gram265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram265_run0.bind (run row19941Orientation.signs 8 0x32a5a5b3a2635362a63263b063203210))).map Grid.toRows)
private def box19941_27_gram265_run32 : Option (Grid 12) := box19941_27_gram265_run32Rows.map Grid.ofRows
private theorem box19941_27_gram265_run32_eq : (box19941_27_gram265_run0.bind (run row19941Orientation.signs 8 0x32a5a5b3a2635362a63263b063203210)) = box19941_27_gram265_run32 := by decide +kernel

private theorem box19941_27_gram265_run : box19941_27_gram261_right.bind (run row19941Orientation.signs 40 0x32a5a5b3a2635362a63263b063203210b6a721b5b0a3b2536052653250b1a630213063203210a0b460b4b2a3b0a3a25321536052b67153415041a031403143bab6a7a1b5a5b3a0b3b7a3a63063206120) = box19941_27_gram265_run32 :=
  run_from_eq row19941Orientation.signs 32 8 0x32a5a5b3a2635362a63263b063203210b6a721b5b0a3b2536052653250b1a630213063203210a0b460b4b2a3b0a3a25321536052b67153415041a031403143bab6a7a1b5a5b3a0b3b7a3a63063206120 box19941_27_gram265_run0_eq (box19941_27_gram265_run32_eq)

def box19941_27_gram265 : Tree 12 := .close 40 0x32a5a5b3a2635362a63263b063203210b6a721b5b0a3b2536052653250b1a630213063203210a0b460b4b2a3b0a3a25321536052b67153415041a031403143bab6a7a1b5a5b3a0b3b7a3a63063206120
private theorem box19941_27_gram265_checked : box19941_27_gram265.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram261_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram265_run (by decide +kernel)

def box19941_27_gram261 : Tree 12 := .split 22 0xa0b3a04360526532a341b0415041403165714351a05163206120a2b5a5b4a1b4605254b150b1b251b051b041 3 11 (-107299416468304) box19941_27_gram262 box19941_27_gram265
private theorem box19941_27_gram261_checked : box19941_27_gram261.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram251_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram261_run box19941_27_gram261_left_eq box19941_27_gram261_right_eq box19941_27_gram262_checked box19941_27_gram265_checked

def box19941_27_gram251 : Tree 12 := .split 4 0x4031435143ba54b1 1 11 (84708178831131) box19941_27_gram252 box19941_27_gram261
theorem box19941_27_gram251_checked : box19941_27_gram251.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram250_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram251_run box19941_27_gram251_left_eq box19941_27_gram251_right_eq box19941_27_gram252_checked box19941_27_gram261_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
