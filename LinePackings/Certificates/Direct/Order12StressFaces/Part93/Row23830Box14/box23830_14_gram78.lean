module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box14.Bounds

/-! # Gram checks for row 23830 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box23830_14_gram78_run : box23830_14_gram77_left.bind (run row23830Orientation.signs 0 0x0) = box23830_14_gram77_left :=
  run_from_zero row23830Orientation.signs 0 box23830_14_gram77_left

private def box23830_14_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram77_left 0 0 1 11 (103251776723324) false).map Grid.toRows)
private def box23830_14_gram78_left : Option (Grid 12) := box23830_14_gram78_leftRows.map Grid.ofRows
private theorem box23830_14_gram78_left_eq : splitChild? row23830Orientation.signs box23830_14_gram77_left 0 0 1 11 (103251776723324) false = box23830_14_gram78_left := by decide +kernel

private def box23830_14_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram77_left 0 0 1 11 (103251776723324) true).map Grid.toRows)
private def box23830_14_gram78_right : Option (Grid 12) := box23830_14_gram78_rightRows.map Grid.ofRows
private theorem box23830_14_gram78_right_eq : splitChild? row23830Orientation.signs box23830_14_gram77_left 0 0 1 11 (103251776723324) true = box23830_14_gram78_right := by decide +kernel

private def box23830_14_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram78_left.bind (run row23830Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23830_14_gram79_run0 : Option (Grid 12) := box23830_14_gram79_run0Rows.map Grid.ofRows
private theorem box23830_14_gram79_run0_eq : (box23830_14_gram78_left.bind (run row23830Orientation.signs 1 0x54b1)) = box23830_14_gram79_run0 := by decide +kernel

private theorem box23830_14_gram79_run : box23830_14_gram78_left.bind (run row23830Orientation.signs 1 0x54b1) = box23830_14_gram79_run0 :=
  box23830_14_gram79_run0_eq

private def box23830_14_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram79_run0 0 0 0 5 (193216745072153) false).map Grid.toRows)
private def box23830_14_gram79_left : Option (Grid 12) := box23830_14_gram79_leftRows.map Grid.ofRows
private theorem box23830_14_gram79_left_eq : splitChild? row23830Orientation.signs box23830_14_gram79_run0 0 0 0 5 (193216745072153) false = box23830_14_gram79_left := by decide +kernel

private def box23830_14_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram79_run0 0 0 0 5 (193216745072153) true).map Grid.toRows)
private def box23830_14_gram79_right : Option (Grid 12) := box23830_14_gram79_rightRows.map Grid.ofRows
private theorem box23830_14_gram79_right_eq : splitChild? row23830Orientation.signs box23830_14_gram79_run0 0 0 0 5 (193216745072153) true = box23830_14_gram79_right := by decide +kernel

private def box23830_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram79_left.bind (run row23830Orientation.signs 28 0x9043a37294b090437052753294b073859043753294b07385a39490437532703294b0712032107385703243514251b0514051325021505310))).map Grid.toRows)
private def box23830_14_gram80_run0 : Option (Grid 12) := box23830_14_gram80_run0Rows.map Grid.ofRows
private theorem box23830_14_gram80_run0_eq : (box23830_14_gram79_left.bind (run row23830Orientation.signs 28 0x9043a37294b090437052753294b073859043753294b07385a39490437532703294b0712032107385703243514251b0514051325021505310)) = box23830_14_gram80_run0 := by decide +kernel

private theorem box23830_14_gram80_run : box23830_14_gram79_left.bind (run row23830Orientation.signs 28 0x9043a37294b090437052753294b073859043753294b07385a39490437532703294b0712032107385703243514251b0514051325021505310) = box23830_14_gram80_run0 :=
  box23830_14_gram80_run0_eq

private def box23830_14_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram80_run0 0 0 1 11 (97932247118708) false).map Grid.toRows)
private def box23830_14_gram80_left : Option (Grid 12) := box23830_14_gram80_leftRows.map Grid.ofRows
private theorem box23830_14_gram80_left_eq : splitChild? row23830Orientation.signs box23830_14_gram80_run0 0 0 1 11 (97932247118708) false = box23830_14_gram80_left := by decide +kernel

private def box23830_14_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram80_run0 0 0 1 11 (97932247118708) true).map Grid.toRows)
private def box23830_14_gram80_right : Option (Grid 12) := box23830_14_gram80_rightRows.map Grid.ofRows
private theorem box23830_14_gram80_right_eq : splitChild? row23830Orientation.signs box23830_14_gram80_run0 0 0 1 11 (97932247118708) true = box23830_14_gram80_right := by decide +kernel

private def box23830_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram80_left.bind (run row23830Orientation.signs 32 0x976191b061b0b6909740b64097b864a771b670b674a676a4904361b261726072b762764294b064b0b690b76064a774a676a4904360727642743294b064b0b6906490742076a498b34253904374324351405194b064b0b6907420425354b1b351b251b051))).map Grid.toRows)
private def box23830_14_gram81_run0 : Option (Grid 12) := box23830_14_gram81_run0Rows.map Grid.ofRows
private theorem box23830_14_gram81_run0_eq : (box23830_14_gram80_left.bind (run row23830Orientation.signs 32 0x976191b061b0b6909740b64097b864a771b670b674a676a4904361b261726072b762764294b064b0b690b76064a774a676a4904360727642743294b064b0b6906490742076a498b34253904374324351405194b064b0b6907420425354b1b351b251b051)) = box23830_14_gram81_run0 := by decide +kernel

private def box23830_14_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram81_run0.bind (run row23830Orientation.signs 18 0x976191b061b0b6909740b64097b864a771b670b674a676a4904361b261726072b7627642))).map Grid.toRows)
private def box23830_14_gram81_run32 : Option (Grid 12) := box23830_14_gram81_run32Rows.map Grid.ofRows
private theorem box23830_14_gram81_run32_eq : (box23830_14_gram81_run0.bind (run row23830Orientation.signs 18 0x976191b061b0b6909740b64097b864a771b670b674a676a4904361b261726072b7627642)) = box23830_14_gram81_run32 := by decide +kernel

private theorem box23830_14_gram81_run : box23830_14_gram80_left.bind (run row23830Orientation.signs 50 0x976191b061b0b6909740b64097b864a771b670b674a676a4904361b261726072b762764294b064b0b690b76064a774a676a4904360727642743294b064b0b6906490742076a498b34253904374324351405194b064b0b6907420425354b1b351b251b051) = box23830_14_gram81_run32 :=
  run_from_eq row23830Orientation.signs 32 18 0x976191b061b0b6909740b64097b864a771b670b674a676a4904361b261726072b762764294b064b0b690b76064a774a676a4904360727642743294b064b0b6906490742076a498b34253904374324351405194b064b0b6907420425354b1b351b251b051 box23830_14_gram81_run0_eq (box23830_14_gram81_run32_eq)

def box23830_14_gram81 : Tree 12 := .close 50 0x976191b061b0b6909740b64097b864a771b670b674a676a4904361b261726072b762764294b064b0b690b76064a774a676a4904360727642743294b064b0b6906490742076a498b34253904374324351405194b064b0b6907420425354b1b351b251b051
private theorem box23830_14_gram81_checked : box23830_14_gram81.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram80_left = true :=
  Tree.checkToFrom_close_eq box23830_14_gram81_run (by decide +kernel)

private def box23830_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram80_right.bind (run row23830Orientation.signs 32 0xa094a964a07264b064a0b690a296a27676a460a4a094a07294b064b0b690a960a940924064a774a6a29676a4a964a2439043a372a0727642743294b064b0b6906490924074204253a2439043a3724351405194b04253a24354b142b1b251b051))).map Grid.toRows)
private def box23830_14_gram82_run0 : Option (Grid 12) := box23830_14_gram82_run0Rows.map Grid.ofRows
private theorem box23830_14_gram82_run0_eq : (box23830_14_gram80_right.bind (run row23830Orientation.signs 32 0xa094a964a07264b064a0b690a296a27676a460a4a094a07294b064b0b690a960a940924064a774a6a29676a4a964a2439043a372a0727642743294b064b0b6906490924074204253a2439043a3724351405194b04253a24354b142b1b251b051)) = box23830_14_gram82_run0 := by decide +kernel

private def box23830_14_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram82_run0.bind (run row23830Orientation.signs 16 0xa094a964a07264b064a0b690a296a27676a460a4a094a07294b064b0b690a960))).map Grid.toRows)
private def box23830_14_gram82_run32 : Option (Grid 12) := box23830_14_gram82_run32Rows.map Grid.ofRows
private theorem box23830_14_gram82_run32_eq : (box23830_14_gram82_run0.bind (run row23830Orientation.signs 16 0xa094a964a07264b064a0b690a296a27676a460a4a094a07294b064b0b690a960)) = box23830_14_gram82_run32 := by decide +kernel

private theorem box23830_14_gram82_run : box23830_14_gram80_right.bind (run row23830Orientation.signs 48 0xa094a964a07264b064a0b690a296a27676a460a4a094a07294b064b0b690a960a940924064a774a6a29676a4a964a2439043a372a0727642743294b064b0b6906490924074204253a2439043a3724351405194b04253a24354b142b1b251b051) = box23830_14_gram82_run32 :=
  run_from_eq row23830Orientation.signs 32 16 0xa094a964a07264b064a0b690a296a27676a460a4a094a07294b064b0b690a960a940924064a774a6a29676a4a964a2439043a372a0727642743294b064b0b6906490924074204253a2439043a3724351405194b04253a24354b142b1b251b051 box23830_14_gram82_run0_eq (box23830_14_gram82_run32_eq)

def box23830_14_gram82 : Tree 12 := .close 48 0xa094a964a07264b064a0b690a296a27676a460a4a094a07294b064b0b690a960a940924064a774a6a29676a4a964a2439043a372a0727642743294b064b0b6906490924074204253a2439043a3724351405194b04253a24354b142b1b251b051
private theorem box23830_14_gram82_checked : box23830_14_gram82.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram80_right = true :=
  Tree.checkToFrom_close_eq box23830_14_gram82_run (by decide +kernel)

def box23830_14_gram80 : Tree 12 := .split 28 0x9043a37294b090437052753294b073859043753294b07385a39490437532703294b0712032107385703243514251b0514051325021505310 1 11 (97932247118708) box23830_14_gram81 box23830_14_gram82
private theorem box23830_14_gram80_checked : box23830_14_gram80.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram79_left = true :=
  Tree.checkToFrom_split_eq box23830_14_gram80_run box23830_14_gram80_left_eq box23830_14_gram80_right_eq box23830_14_gram81_checked box23830_14_gram82_checked

private def box23830_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram79_right.bind (run row23830Orientation.signs 30 0xa372705275327385a2439043a372753294b0738582534253a2439043a3727532703294b0712032107385a394703243514251b0514051325021505310))).map Grid.toRows)
private def box23830_14_gram83_run0 : Option (Grid 12) := box23830_14_gram83_run0Rows.map Grid.ofRows
private theorem box23830_14_gram83_run0_eq : (box23830_14_gram79_right.bind (run row23830Orientation.signs 30 0xa372705275327385a2439043a372753294b0738582534253a2439043a3727532703294b0712032107385a394703243514251b0514051325021505310)) = box23830_14_gram83_run0 := by decide +kernel

private theorem box23830_14_gram83_run : box23830_14_gram79_right.bind (run row23830Orientation.signs 30 0xa372705275327385a2439043a372753294b0738582534253a2439043a3727532703294b0712032107385a394703243514251b0514051325021505310) = box23830_14_gram83_run0 :=
  box23830_14_gram83_run0_eq

private def box23830_14_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram83_run0 0 0 1 11 (97932247118708) false).map Grid.toRows)
private def box23830_14_gram83_left : Option (Grid 12) := box23830_14_gram83_leftRows.map Grid.ofRows
private theorem box23830_14_gram83_left_eq : splitChild? row23830Orientation.signs box23830_14_gram83_run0 0 0 1 11 (97932247118708) false = box23830_14_gram83_left := by decide +kernel

private def box23830_14_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram83_run0 0 0 1 11 (97932247118708) true).map Grid.toRows)
private def box23830_14_gram83_right : Option (Grid 12) := box23830_14_gram83_rightRows.map Grid.ofRows
private theorem box23830_14_gram83_right_eq : splitChild? row23830Orientation.signs box23830_14_gram83_run0 0 0 1 11 (97932247118708) true = box23830_14_gram83_right := by decide +kernel

private def box23830_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram83_left.bind (run row23830Orientation.signs 32 0xa394a964a372a27194b064b0a1b064a0b690ba60ba40a24071ba73b8a087a296a875a8b4a5b4a1b4a0b480b4b7a47094a8749043b7629762972194b091b0b690ba60ba409240843074a680b476a4a094a9649043a0727052764275328432743294b064b0b690649032407420a296ba944253a243924390434351405194b04253805354b1b351b251b051))).map Grid.toRows)
private def box23830_14_gram84_run0 : Option (Grid 12) := box23830_14_gram84_run0Rows.map Grid.ofRows
private theorem box23830_14_gram84_run0_eq : (box23830_14_gram83_left.bind (run row23830Orientation.signs 32 0xa394a964a372a27194b064b0a1b064a0b690ba60ba40a24071ba73b8a087a296a875a8b4a5b4a1b4a0b480b4b7a47094a8749043b7629762972194b091b0b690ba60ba409240843074a680b476a4a094a9649043a0727052764275328432743294b064b0b690649032407420a296ba944253a243924390434351405194b04253805354b1b351b251b051)) = box23830_14_gram84_run0 := by decide +kernel

private def box23830_14_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram84_run0.bind (run row23830Orientation.signs 32 0xa394a964a372a27194b064b0a1b064a0b690ba60ba40a24071ba73b8a087a296a875a8b4a5b4a1b4a0b480b4b7a47094a8749043b7629762972194b091b0b690ba60ba409240843074a6))).map Grid.toRows)
private def box23830_14_gram84_run32 : Option (Grid 12) := box23830_14_gram84_run32Rows.map Grid.ofRows
private theorem box23830_14_gram84_run32_eq : (box23830_14_gram84_run0.bind (run row23830Orientation.signs 32 0xa394a964a372a27194b064b0a1b064a0b690ba60ba40a24071ba73b8a087a296a875a8b4a5b4a1b4a0b480b4b7a47094a8749043b7629762972194b091b0b690ba60ba409240843074a6)) = box23830_14_gram84_run32 := by decide +kernel

private def box23830_14_gram84_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram84_run32.bind (run row23830Orientation.signs 5 0xa394a964a372a27194b0))).map Grid.toRows)
private def box23830_14_gram84_run64 : Option (Grid 12) := box23830_14_gram84_run64Rows.map Grid.ofRows
private theorem box23830_14_gram84_run64_eq : (box23830_14_gram84_run32.bind (run row23830Orientation.signs 5 0xa394a964a372a27194b0)) = box23830_14_gram84_run64 := by decide +kernel

private theorem box23830_14_gram84_run : box23830_14_gram83_left.bind (run row23830Orientation.signs 69 0xa394a964a372a27194b064b0a1b064a0b690ba60ba40a24071ba73b8a087a296a875a8b4a5b4a1b4a0b480b4b7a47094a8749043b7629762972194b091b0b690ba60ba409240843074a680b476a4a094a9649043a0727052764275328432743294b064b0b690649032407420a296ba944253a243924390434351405194b04253805354b1b351b251b051) = box23830_14_gram84_run64 :=
  run_from_eq row23830Orientation.signs 32 37 0xa394a964a372a27194b064b0a1b064a0b690ba60ba40a24071ba73b8a087a296a875a8b4a5b4a1b4a0b480b4b7a47094a8749043b7629762972194b091b0b690ba60ba409240843074a680b476a4a094a9649043a0727052764275328432743294b064b0b690649032407420a296ba944253a243924390434351405194b04253805354b1b351b251b051 box23830_14_gram84_run0_eq (run_from_eq row23830Orientation.signs 32 5 0xa394a964a372a27194b064b0a1b064a0b690ba60ba40a24071ba73b8a087a296a875a8b4a5b4a1b4a0b480b4b7a47094a8749043b7629762972194b091b0b690ba60ba409240843074a6 box23830_14_gram84_run32_eq (box23830_14_gram84_run64_eq))

def box23830_14_gram84 : Tree 12 := .close 69 0xa394a964a372a27194b064b0a1b064a0b690ba60ba40a24071ba73b8a087a296a875a8b4a5b4a1b4a0b480b4b7a47094a8749043b7629762972194b091b0b690ba60ba409240843074a680b476a4a094a9649043a0727052764275328432743294b064b0b690649032407420a296ba944253a243924390434351405194b04253805354b1b351b251b051
private theorem box23830_14_gram84_checked : box23830_14_gram84.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram83_left = true :=
  Tree.checkToFrom_close_eq box23830_14_gram84_run (by decide +kernel)

private def box23830_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram83_right.bind (run row23830Orientation.signs 32 0x21a882a781a7a18771a6a296a276a875a8b4a5b4a1b476a461b26172764285b164a0ba60ba40a940924074a676a4a09481539043a07294b064b0b6906490a96074a6a29676a4a964a2439043a372a07276428432743285b194b064b0b690649092407420738542538153a2439043a37285b14351405194b04253a24354b142b1b251b051))).map Grid.toRows)
private def box23830_14_gram85_run0 : Option (Grid 12) := box23830_14_gram85_run0Rows.map Grid.ofRows
private theorem box23830_14_gram85_run0_eq : (box23830_14_gram83_right.bind (run row23830Orientation.signs 32 0x21a882a781a7a18771a6a296a276a875a8b4a5b4a1b476a461b26172764285b164a0ba60ba40a940924074a676a4a09481539043a07294b064b0b6906490a96074a6a29676a4a964a2439043a372a07276428432743285b194b064b0b690649092407420738542538153a2439043a37285b14351405194b04253a24354b142b1b251b051)) = box23830_14_gram85_run0 := by decide +kernel

private def box23830_14_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram85_run0.bind (run row23830Orientation.signs 32 0x21a882a781a7a18771a6a296a276a875a8b4a5b4a1b476a461b26172764285b164a0ba60ba40a940924074a676a4a09481539043a07294b064b0b6906490a96074a6a296))).map Grid.toRows)
private def box23830_14_gram85_run32 : Option (Grid 12) := box23830_14_gram85_run32Rows.map Grid.ofRows
private theorem box23830_14_gram85_run32_eq : (box23830_14_gram85_run0.bind (run row23830Orientation.signs 32 0x21a882a781a7a18771a6a296a276a875a8b4a5b4a1b476a461b26172764285b164a0ba60ba40a940924074a676a4a09481539043a07294b064b0b6906490a96074a6a296)) = box23830_14_gram85_run32 := by decide +kernel

private def box23830_14_gram85_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram85_run32.bind (run row23830Orientation.signs 2 0x21a882a7))).map Grid.toRows)
private def box23830_14_gram85_run64 : Option (Grid 12) := box23830_14_gram85_run64Rows.map Grid.ofRows
private theorem box23830_14_gram85_run64_eq : (box23830_14_gram85_run32.bind (run row23830Orientation.signs 2 0x21a882a7)) = box23830_14_gram85_run64 := by decide +kernel

private theorem box23830_14_gram85_run : box23830_14_gram83_right.bind (run row23830Orientation.signs 66 0x21a882a781a7a18771a6a296a276a875a8b4a5b4a1b476a461b26172764285b164a0ba60ba40a940924074a676a4a09481539043a07294b064b0b6906490a96074a6a29676a4a964a2439043a372a07276428432743285b194b064b0b690649092407420738542538153a2439043a37285b14351405194b04253a24354b142b1b251b051) = box23830_14_gram85_run64 :=
  run_from_eq row23830Orientation.signs 32 34 0x21a882a781a7a18771a6a296a276a875a8b4a5b4a1b476a461b26172764285b164a0ba60ba40a940924074a676a4a09481539043a07294b064b0b6906490a96074a6a29676a4a964a2439043a372a07276428432743285b194b064b0b690649092407420738542538153a2439043a37285b14351405194b04253a24354b142b1b251b051 box23830_14_gram85_run0_eq (run_from_eq row23830Orientation.signs 32 2 0x21a882a781a7a18771a6a296a276a875a8b4a5b4a1b476a461b26172764285b164a0ba60ba40a940924074a676a4a09481539043a07294b064b0b6906490a96074a6a296 box23830_14_gram85_run32_eq (box23830_14_gram85_run64_eq))

def box23830_14_gram85 : Tree 12 := .close 66 0x21a882a781a7a18771a6a296a276a875a8b4a5b4a1b476a461b26172764285b164a0ba60ba40a940924074a676a4a09481539043a07294b064b0b6906490a96074a6a29676a4a964a2439043a372a07276428432743285b194b064b0b690649092407420738542538153a2439043a37285b14351405194b04253a24354b142b1b251b051
private theorem box23830_14_gram85_checked : box23830_14_gram85.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram83_right = true :=
  Tree.checkToFrom_close_eq box23830_14_gram85_run (by decide +kernel)

def box23830_14_gram83 : Tree 12 := .split 30 0xa372705275327385a2439043a372753294b0738582534253a2439043a3727532703294b0712032107385a394703243514251b0514051325021505310 1 11 (97932247118708) box23830_14_gram84 box23830_14_gram85
private theorem box23830_14_gram83_checked : box23830_14_gram83.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram79_right = true :=
  Tree.checkToFrom_split_eq box23830_14_gram83_run box23830_14_gram83_left_eq box23830_14_gram83_right_eq box23830_14_gram84_checked box23830_14_gram85_checked

def box23830_14_gram79 : Tree 12 := .split 1 0x54b1 0 5 (193216745072153) box23830_14_gram80 box23830_14_gram83
private theorem box23830_14_gram79_checked : box23830_14_gram79.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram78_left = true :=
  Tree.checkToFrom_split_eq box23830_14_gram79_run box23830_14_gram79_left_eq box23830_14_gram79_right_eq box23830_14_gram80_checked box23830_14_gram83_checked

private def box23830_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram78_right.bind (run row23830Orientation.signs 2 0x98b154b1))).map Grid.toRows)
private def box23830_14_gram86_run0 : Option (Grid 12) := box23830_14_gram86_run0Rows.map Grid.ofRows
private theorem box23830_14_gram86_run0_eq : (box23830_14_gram78_right.bind (run row23830Orientation.signs 2 0x98b154b1)) = box23830_14_gram86_run0 := by decide +kernel

private theorem box23830_14_gram86_run : box23830_14_gram78_right.bind (run row23830Orientation.signs 2 0x98b154b1) = box23830_14_gram86_run0 :=
  box23830_14_gram86_run0_eq

private def box23830_14_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram86_run0 0 0 0 5 (193216745072153) false).map Grid.toRows)
private def box23830_14_gram86_left : Option (Grid 12) := box23830_14_gram86_leftRows.map Grid.ofRows
private theorem box23830_14_gram86_left_eq : splitChild? row23830Orientation.signs box23830_14_gram86_run0 0 0 0 5 (193216745072153) false = box23830_14_gram86_left := by decide +kernel

private def box23830_14_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram86_run0 0 0 0 5 (193216745072153) true).map Grid.toRows)
private def box23830_14_gram86_right : Option (Grid 12) := box23830_14_gram86_rightRows.map Grid.ofRows
private theorem box23830_14_gram86_right_eq : splitChild? row23830Orientation.signs box23830_14_gram86_run0 0 0 0 5 (193216745072153) true = box23830_14_gram86_right := by decide +kernel

private def box23830_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram86_left.bind (run row23830Orientation.signs 32 0xa072a243a372a243a3727385a243a372705275327385a243a37275327385a243a37275327385a394a96442537532703294b064b0b69032107385908380534351b051405121505310))).map Grid.toRows)
private def box23830_14_gram87_run0 : Option (Grid 12) := box23830_14_gram87_run0Rows.map Grid.ofRows
private theorem box23830_14_gram87_run0_eq : (box23830_14_gram86_left.bind (run row23830Orientation.signs 32 0xa072a243a372a243a3727385a243a372705275327385a243a37275327385a243a37275327385a394a96442537532703294b064b0b69032107385908380534351b051405121505310)) = box23830_14_gram87_run0 := by decide +kernel

private def box23830_14_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram87_run0.bind (run row23830Orientation.signs 4 0xa072a243a372a243))).map Grid.toRows)
private def box23830_14_gram87_run32 : Option (Grid 12) := box23830_14_gram87_run32Rows.map Grid.ofRows
private theorem box23830_14_gram87_run32_eq : (box23830_14_gram87_run0.bind (run row23830Orientation.signs 4 0xa072a243a372a243)) = box23830_14_gram87_run32 := by decide +kernel

private theorem box23830_14_gram87_run : box23830_14_gram86_left.bind (run row23830Orientation.signs 36 0xa072a243a372a243a3727385a243a372705275327385a243a37275327385a243a37275327385a394a96442537532703294b064b0b69032107385908380534351b051405121505310) = box23830_14_gram87_run32 :=
  run_from_eq row23830Orientation.signs 32 4 0xa072a243a372a243a3727385a243a372705275327385a243a37275327385a243a37275327385a394a96442537532703294b064b0b69032107385908380534351b051405121505310 box23830_14_gram87_run0_eq (box23830_14_gram87_run32_eq)

private def box23830_14_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram87_run32 0 0 1 11 (108571306327939) false).map Grid.toRows)
private def box23830_14_gram87_left : Option (Grid 12) := box23830_14_gram87_leftRows.map Grid.ofRows
private theorem box23830_14_gram87_left_eq : splitChild? row23830Orientation.signs box23830_14_gram87_run32 0 0 1 11 (108571306327939) false = box23830_14_gram87_left := by decide +kernel

private def box23830_14_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram87_run32 0 0 1 11 (108571306327939) true).map Grid.toRows)
private def box23830_14_gram87_right : Option (Grid 12) := box23830_14_gram87_rightRows.map Grid.ofRows
private theorem box23830_14_gram87_right_eq : splitChild? row23830Orientation.signs box23830_14_gram87_run32 0 0 1 11 (108571306327939) true = box23830_14_gram87_right := by decide +kernel

private def box23830_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram87_left.bind (run row23830Orientation.signs 32 0xa064a07264a06490a29660a4a094a243a372a07294b064b0a960a9409240a296a9644253a2439243904343514051a9b094b0b690ba40425360b254b1b251b051))).map Grid.toRows)
private def box23830_14_gram88_run0 : Option (Grid 12) := box23830_14_gram88_run0Rows.map Grid.ofRows
private theorem box23830_14_gram88_run0_eq : (box23830_14_gram87_left.bind (run row23830Orientation.signs 32 0xa064a07264a06490a29660a4a094a243a372a07294b064b0a960a9409240a296a9644253a2439243904343514051a9b094b0b690ba40425360b254b1b251b051)) = box23830_14_gram88_run0 := by decide +kernel

private theorem box23830_14_gram88_run : box23830_14_gram87_left.bind (run row23830Orientation.signs 32 0xa064a07264a06490a29660a4a094a243a372a07294b064b0a960a9409240a296a9644253a2439243904343514051a9b094b0b690ba40425360b254b1b251b051) = box23830_14_gram88_run0 :=
  box23830_14_gram88_run0_eq

def box23830_14_gram88 : Tree 12 := .close 32 0xa064a07264a06490a29660a4a094a243a372a07294b064b0a960a9409240a296a9644253a2439243904343514051a9b094b0b690ba40425360b254b1b251b051
private theorem box23830_14_gram88_checked : box23830_14_gram88.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram87_left = true :=
  Tree.checkToFrom_close_eq box23830_14_gram88_run (by decide +kernel)

private def box23830_14_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram87_right.bind (run row23830Orientation.signs 28 0x42a6a296a294a9649264a9b094b064b064a0b690ba409240a0944253904360b2a0724351405194b0b690a960a24360b254b142b1b251b051))).map Grid.toRows)
private def box23830_14_gram89_run0 : Option (Grid 12) := box23830_14_gram89_run0Rows.map Grid.ofRows
private theorem box23830_14_gram89_run0_eq : (box23830_14_gram87_right.bind (run row23830Orientation.signs 28 0x42a6a296a294a9649264a9b094b064b064a0b690ba409240a0944253904360b2a0724351405194b0b690a960a24360b254b142b1b251b051)) = box23830_14_gram89_run0 := by decide +kernel

private theorem box23830_14_gram89_run : box23830_14_gram87_right.bind (run row23830Orientation.signs 28 0x42a6a296a294a9649264a9b094b064b064a0b690ba409240a0944253904360b2a0724351405194b0b690a960a24360b254b142b1b251b051) = box23830_14_gram89_run0 :=
  box23830_14_gram89_run0_eq

def box23830_14_gram89 : Tree 12 := .close 28 0x42a6a296a294a9649264a9b094b064b064a0b690ba409240a0944253904360b2a0724351405194b0b690a960a24360b254b142b1b251b051
private theorem box23830_14_gram89_checked : box23830_14_gram89.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram87_right = true :=
  Tree.checkToFrom_close_eq box23830_14_gram89_run (by decide +kernel)

def box23830_14_gram87 : Tree 12 := .split 36 0xa072a243a372a243a3727385a243a372705275327385a243a37275327385a243a37275327385a394a96442537532703294b064b0b69032107385908380534351b051405121505310 1 11 (108571306327939) box23830_14_gram88 box23830_14_gram89
private theorem box23830_14_gram87_checked : box23830_14_gram87.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram86_left = true :=
  Tree.checkToFrom_split_eq box23830_14_gram87_run box23830_14_gram87_left_eq box23830_14_gram87_right_eq box23830_14_gram88_checked box23830_14_gram89_checked

private def box23830_14_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram86_right.bind (run row23830Orientation.signs 32 0xa072a243a372a243a372705275327385a243a37275327385a9644253a243a3727532703294b064b0b69032107385a3949083425380534351b0514051325021505310))).map Grid.toRows)
private def box23830_14_gram90_run0 : Option (Grid 12) := box23830_14_gram90_run0Rows.map Grid.ofRows
private theorem box23830_14_gram90_run0_eq : (box23830_14_gram86_right.bind (run row23830Orientation.signs 32 0xa072a243a372a243a372705275327385a243a37275327385a9644253a243a3727532703294b064b0b69032107385a3949083425380534351b0514051325021505310)) = box23830_14_gram90_run0 := by decide +kernel

private def box23830_14_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram90_run0.bind (run row23830Orientation.signs 1 0xa072))).map Grid.toRows)
private def box23830_14_gram90_run32 : Option (Grid 12) := box23830_14_gram90_run32Rows.map Grid.ofRows
private theorem box23830_14_gram90_run32_eq : (box23830_14_gram90_run0.bind (run row23830Orientation.signs 1 0xa072)) = box23830_14_gram90_run32 := by decide +kernel

private theorem box23830_14_gram90_run : box23830_14_gram86_right.bind (run row23830Orientation.signs 33 0xa072a243a372a243a372705275327385a243a37275327385a9644253a243a3727532703294b064b0b69032107385a3949083425380534351b0514051325021505310) = box23830_14_gram90_run32 :=
  run_from_eq row23830Orientation.signs 32 1 0xa072a243a372a243a372705275327385a243a37275327385a9644253a243a3727532703294b064b0b69032107385a3949083425380534351b0514051325021505310 box23830_14_gram90_run0_eq (box23830_14_gram90_run32_eq)

private def box23830_14_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram90_run32 0 0 1 11 (108571306327939) false).map Grid.toRows)
private def box23830_14_gram90_left : Option (Grid 12) := box23830_14_gram90_leftRows.map Grid.ofRows
private theorem box23830_14_gram90_left_eq : splitChild? row23830Orientation.signs box23830_14_gram90_run32 0 0 1 11 (108571306327939) false = box23830_14_gram90_left := by decide +kernel

private def box23830_14_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram90_run32 0 0 1 11 (108571306327939) true).map Grid.toRows)
private def box23830_14_gram90_right : Option (Grid 12) := box23830_14_gram90_rightRows.map Grid.ofRows
private theorem box23830_14_gram90_right_eq : splitChild? row23830Orientation.signs box23830_14_gram90_run32 0 0 1 11 (108571306327939) true = box23830_14_gram90_right := by decide +kernel

private def box23830_14_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram90_left.bind (run row23830Orientation.signs 29 0x60a4a07264b0b6a0b690ba40a296a094a243904360b2a372a07294b0b690a960a94092404253a24390434351405194b0425360b254b1b251b051))).map Grid.toRows)
private def box23830_14_gram91_run0 : Option (Grid 12) := box23830_14_gram91_run0Rows.map Grid.ofRows
private theorem box23830_14_gram91_run0_eq : (box23830_14_gram90_left.bind (run row23830Orientation.signs 29 0x60a4a07264b0b6a0b690ba40a296a094a243904360b2a372a07294b0b690a960a94092404253a24390434351405194b0425360b254b1b251b051)) = box23830_14_gram91_run0 := by decide +kernel

private theorem box23830_14_gram91_run : box23830_14_gram90_left.bind (run row23830Orientation.signs 29 0x60a4a07264b0b6a0b690ba40a296a094a243904360b2a372a07294b0b690a960a94092404253a24390434351405194b0425360b254b1b251b051) = box23830_14_gram91_run0 :=
  box23830_14_gram91_run0_eq

def box23830_14_gram91 : Tree 12 := .close 29 0x60a4a07264b0b6a0b690ba40a296a094a243904360b2a372a07294b0b690a960a94092404253a24390434351405194b0425360b254b1b251b051
private theorem box23830_14_gram91_checked : box23830_14_gram91.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram90_left = true :=
  Tree.checkToFrom_close_eq box23830_14_gram91_run (by decide +kernel)

private def box23830_14_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram90_right.bind (run row23830Orientation.signs 32 0xa342a321324042a6a296a375a5b4a1b4a394a29464b064a0b690ba60a960ba40a9409240a0944253904360b2a0724351405194b0b690a960a24360b254b142b1b251b051))).map Grid.toRows)
private def box23830_14_gram92_run0 : Option (Grid 12) := box23830_14_gram92_run0Rows.map Grid.ofRows
private theorem box23830_14_gram92_run0_eq : (box23830_14_gram90_right.bind (run row23830Orientation.signs 32 0xa342a321324042a6a296a375a5b4a1b4a394a29464b064a0b690ba60a960ba40a9409240a0944253904360b2a0724351405194b0b690a960a24360b254b142b1b251b051)) = box23830_14_gram92_run0 := by decide +kernel

private def box23830_14_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram92_run0.bind (run row23830Orientation.signs 2 0xa342a321))).map Grid.toRows)
private def box23830_14_gram92_run32 : Option (Grid 12) := box23830_14_gram92_run32Rows.map Grid.ofRows
private theorem box23830_14_gram92_run32_eq : (box23830_14_gram92_run0.bind (run row23830Orientation.signs 2 0xa342a321)) = box23830_14_gram92_run32 := by decide +kernel

private theorem box23830_14_gram92_run : box23830_14_gram90_right.bind (run row23830Orientation.signs 34 0xa342a321324042a6a296a375a5b4a1b4a394a29464b064a0b690ba60a960ba40a9409240a0944253904360b2a0724351405194b0b690a960a24360b254b142b1b251b051) = box23830_14_gram92_run32 :=
  run_from_eq row23830Orientation.signs 32 2 0xa342a321324042a6a296a375a5b4a1b4a394a29464b064a0b690ba60a960ba40a9409240a0944253904360b2a0724351405194b0b690a960a24360b254b142b1b251b051 box23830_14_gram92_run0_eq (box23830_14_gram92_run32_eq)

def box23830_14_gram92 : Tree 12 := .close 34 0xa342a321324042a6a296a375a5b4a1b4a394a29464b064a0b690ba60a960ba40a9409240a0944253904360b2a0724351405194b0b690a960a24360b254b142b1b251b051
private theorem box23830_14_gram92_checked : box23830_14_gram92.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram90_right = true :=
  Tree.checkToFrom_close_eq box23830_14_gram92_run (by decide +kernel)

def box23830_14_gram90 : Tree 12 := .split 33 0xa072a243a372a243a372705275327385a243a37275327385a9644253a243a3727532703294b064b0b69032107385a3949083425380534351b0514051325021505310 1 11 (108571306327939) box23830_14_gram91 box23830_14_gram92
private theorem box23830_14_gram90_checked : box23830_14_gram90.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram86_right = true :=
  Tree.checkToFrom_split_eq box23830_14_gram90_run box23830_14_gram90_left_eq box23830_14_gram90_right_eq box23830_14_gram91_checked box23830_14_gram92_checked

def box23830_14_gram86 : Tree 12 := .split 2 0x98b154b1 0 5 (193216745072153) box23830_14_gram87 box23830_14_gram90
private theorem box23830_14_gram86_checked : box23830_14_gram86.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram78_right = true :=
  Tree.checkToFrom_split_eq box23830_14_gram86_run box23830_14_gram86_left_eq box23830_14_gram86_right_eq box23830_14_gram87_checked box23830_14_gram90_checked

def box23830_14_gram78 : Tree 12 := .split 0 0x0 1 11 (103251776723324) box23830_14_gram79 box23830_14_gram86
theorem box23830_14_gram78_checked : box23830_14_gram78.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram77_left = true :=
  Tree.checkToFrom_split_eq box23830_14_gram78_run box23830_14_gram78_left_eq box23830_14_gram78_right_eq box23830_14_gram79_checked box23830_14_gram86_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
