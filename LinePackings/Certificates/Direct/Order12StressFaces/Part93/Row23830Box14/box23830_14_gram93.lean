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
private theorem box23830_14_gram93_run : box23830_14_gram77_right.bind (run row23830Orientation.signs 0 0x0) = box23830_14_gram77_right :=
  run_from_zero row23830Orientation.signs 0 box23830_14_gram77_right

private def box23830_14_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram77_right 0 0 1 11 (103251776723324) false).map Grid.toRows)
private def box23830_14_gram93_left : Option (Grid 12) := box23830_14_gram93_leftRows.map Grid.ofRows
private theorem box23830_14_gram93_left_eq : splitChild? row23830Orientation.signs box23830_14_gram77_right 0 0 1 11 (103251776723324) false = box23830_14_gram93_left := by decide +kernel

private def box23830_14_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram77_right 0 0 1 11 (103251776723324) true).map Grid.toRows)
private def box23830_14_gram93_right : Option (Grid 12) := box23830_14_gram93_rightRows.map Grid.ofRows
private theorem box23830_14_gram93_right_eq : splitChild? row23830Orientation.signs box23830_14_gram77_right 0 0 1 11 (103251776723324) true = box23830_14_gram93_right := by decide +kernel

private def box23830_14_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram93_left.bind (run row23830Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23830_14_gram94_run0 : Option (Grid 12) := box23830_14_gram94_run0Rows.map Grid.ofRows
private theorem box23830_14_gram94_run0_eq : (box23830_14_gram93_left.bind (run row23830Orientation.signs 1 0x54b1)) = box23830_14_gram94_run0 := by decide +kernel

private theorem box23830_14_gram94_run : box23830_14_gram93_left.bind (run row23830Orientation.signs 1 0x54b1) = box23830_14_gram94_run0 :=
  box23830_14_gram94_run0_eq

private def box23830_14_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram94_run0 0 0 0 5 (203958529519055) false).map Grid.toRows)
private def box23830_14_gram94_left : Option (Grid 12) := box23830_14_gram94_leftRows.map Grid.ofRows
private theorem box23830_14_gram94_left_eq : splitChild? row23830Orientation.signs box23830_14_gram94_run0 0 0 0 5 (203958529519055) false = box23830_14_gram94_left := by decide +kernel

private def box23830_14_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram94_run0 0 0 0 5 (203958529519055) true).map Grid.toRows)
private def box23830_14_gram94_right : Option (Grid 12) := box23830_14_gram94_rightRows.map Grid.ofRows
private theorem box23830_14_gram94_right_eq : splitChild? row23830Orientation.signs box23830_14_gram94_run0 0 0 0 5 (203958529519055) true = box23830_14_gram94_right := by decide +kernel

private def box23830_14_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram94_left.bind (run row23830Orientation.signs 29 0x9043a372753294b07385a2439043a372753294b07385a2439043a372a39442537532703294b071203210738570324351b0514051325021505310))).map Grid.toRows)
private def box23830_14_gram95_run0 : Option (Grid 12) := box23830_14_gram95_run0Rows.map Grid.ofRows
private theorem box23830_14_gram95_run0_eq : (box23830_14_gram94_left.bind (run row23830Orientation.signs 29 0x9043a372753294b07385a2439043a372753294b07385a2439043a372a39442537532703294b071203210738570324351b0514051325021505310)) = box23830_14_gram95_run0 := by decide +kernel

private theorem box23830_14_gram95_run : box23830_14_gram94_left.bind (run row23830Orientation.signs 29 0x9043a372753294b07385a2439043a372753294b07385a2439043a372a39442537532703294b071203210738570324351b0514051325021505310) = box23830_14_gram95_run0 :=
  box23830_14_gram95_run0_eq

private def box23830_14_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram95_run0 0 0 1 11 (97932247118708) false).map Grid.toRows)
private def box23830_14_gram95_left : Option (Grid 12) := box23830_14_gram95_leftRows.map Grid.ofRows
private theorem box23830_14_gram95_left_eq : splitChild? row23830Orientation.signs box23830_14_gram95_run0 0 0 1 11 (97932247118708) false = box23830_14_gram95_left := by decide +kernel

private def box23830_14_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram95_run0 0 0 1 11 (97932247118708) true).map Grid.toRows)
private def box23830_14_gram95_right : Option (Grid 12) := box23830_14_gram95_rightRows.map Grid.ofRows
private theorem box23830_14_gram95_right_eq : splitChild? row23830Orientation.signs box23830_14_gram95_run0 0 0 1 11 (97932247118708) true = box23830_14_gram95_right := by decide +kernel

private def box23830_14_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram95_left.bind (run row23830Orientation.signs 32 0x60a46094a072a271a231a1b064a071baa3b8a087a296a875a8b4a5b4a1b480b4a394a094a874ba60a960ba409240843074a680b476a4a094a9644253a072b76270527642753285b194b064b0b690649084307420a296ba94a24392439043a37294b03240a296738580b34253a2439243904374324351405194b042538153805385b154b1b351b251b051))).map Grid.toRows)
private def box23830_14_gram96_run0 : Option (Grid 12) := box23830_14_gram96_run0Rows.map Grid.ofRows
private theorem box23830_14_gram96_run0_eq : (box23830_14_gram95_left.bind (run row23830Orientation.signs 32 0x60a46094a072a271a231a1b064a071baa3b8a087a296a875a8b4a5b4a1b480b4a394a094a874ba60a960ba409240843074a680b476a4a094a9644253a072b76270527642753285b194b064b0b690649084307420a296ba94a24392439043a37294b03240a296738580b34253a2439243904374324351405194b042538153805385b154b1b351b251b051)) = box23830_14_gram96_run0 := by decide +kernel

private def box23830_14_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram96_run0.bind (run row23830Orientation.signs 32 0x60a46094a072a271a231a1b064a071baa3b8a087a296a875a8b4a5b4a1b480b4a394a094a874ba60a960ba409240843074a680b476a4a094a9644253a072b76270527642753285b194b0))).map Grid.toRows)
private def box23830_14_gram96_run32 : Option (Grid 12) := box23830_14_gram96_run32Rows.map Grid.ofRows
private theorem box23830_14_gram96_run32_eq : (box23830_14_gram96_run0.bind (run row23830Orientation.signs 32 0x60a46094a072a271a231a1b064a071baa3b8a087a296a875a8b4a5b4a1b480b4a394a094a874ba60a960ba409240843074a680b476a4a094a9644253a072b76270527642753285b194b0)) = box23830_14_gram96_run32 := by decide +kernel

private def box23830_14_gram96_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram96_run32.bind (run row23830Orientation.signs 5 0x60a46094a072a271a231))).map Grid.toRows)
private def box23830_14_gram96_run64 : Option (Grid 12) := box23830_14_gram96_run64Rows.map Grid.ofRows
private theorem box23830_14_gram96_run64_eq : (box23830_14_gram96_run32.bind (run row23830Orientation.signs 5 0x60a46094a072a271a231)) = box23830_14_gram96_run64 := by decide +kernel

private theorem box23830_14_gram96_run : box23830_14_gram95_left.bind (run row23830Orientation.signs 69 0x60a46094a072a271a231a1b064a071baa3b8a087a296a875a8b4a5b4a1b480b4a394a094a874ba60a960ba409240843074a680b476a4a094a9644253a072b76270527642753285b194b064b0b690649084307420a296ba94a24392439043a37294b03240a296738580b34253a2439243904374324351405194b042538153805385b154b1b351b251b051) = box23830_14_gram96_run64 :=
  run_from_eq row23830Orientation.signs 32 37 0x60a46094a072a271a231a1b064a071baa3b8a087a296a875a8b4a5b4a1b480b4a394a094a874ba60a960ba409240843074a680b476a4a094a9644253a072b76270527642753285b194b064b0b690649084307420a296ba94a24392439043a37294b03240a296738580b34253a2439243904374324351405194b042538153805385b154b1b351b251b051 box23830_14_gram96_run0_eq (run_from_eq row23830Orientation.signs 32 5 0x60a46094a072a271a231a1b064a071baa3b8a087a296a875a8b4a5b4a1b480b4a394a094a874ba60a960ba409240843074a680b476a4a094a9644253a072b76270527642753285b194b0 box23830_14_gram96_run32_eq (box23830_14_gram96_run64_eq))

def box23830_14_gram96 : Tree 12 := .close 69 0x60a46094a072a271a231a1b064a071baa3b8a087a296a875a8b4a5b4a1b480b4a394a094a874ba60a960ba409240843074a680b476a4a094a9644253a072b76270527642753285b194b064b0b690649084307420a296ba94a24392439043a37294b03240a296738580b34253a2439243904374324351405194b042538153805385b154b1b351b251b051
private theorem box23830_14_gram96_checked : box23830_14_gram96.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram95_left = true :=
  Tree.checkToFrom_close_eq box23830_14_gram96_run (by decide +kernel)

private def box23830_14_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram95_right.bind (run row23830Orientation.signs 32 0xa273a253a54373a2a372a532a231a321a3b873b8a296a875a8b4a5b4a1b4b7a4a394ba60a960ba40a94092408430742074a680b476a49043a072764285b1a0b194b064b0b6906490ba4074a6a29676a4ba94a194a16442538153a2439043a372a072705276427532743285b194b064b091b061b0b69064909240324084307420a296a3944253a243924390434351405194b0738542538153805385b154b1b351b051))).map Grid.toRows)
private def box23830_14_gram97_run0 : Option (Grid 12) := box23830_14_gram97_run0Rows.map Grid.ofRows
private theorem box23830_14_gram97_run0_eq : (box23830_14_gram95_right.bind (run row23830Orientation.signs 32 0xa273a253a54373a2a372a532a231a321a3b873b8a296a875a8b4a5b4a1b4b7a4a394ba60a960ba40a94092408430742074a680b476a49043a072764285b1a0b194b064b0b6906490ba4074a6a29676a4ba94a194a16442538153a2439043a372a072705276427532743285b194b064b091b061b0b69064909240324084307420a296a3944253a243924390434351405194b0738542538153805385b154b1b351b051)) = box23830_14_gram97_run0 := by decide +kernel

private def box23830_14_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram97_run0.bind (run row23830Orientation.signs 32 0xa273a253a54373a2a372a532a231a321a3b873b8a296a875a8b4a5b4a1b4b7a4a394ba60a960ba40a94092408430742074a680b476a49043a072764285b1a0b194b064b0b6906490ba4074a6a29676a4ba94a194a16442538153a2439043a372a072))).map Grid.toRows)
private def box23830_14_gram97_run32 : Option (Grid 12) := box23830_14_gram97_run32Rows.map Grid.ofRows
private theorem box23830_14_gram97_run32_eq : (box23830_14_gram97_run0.bind (run row23830Orientation.signs 32 0xa273a253a54373a2a372a532a231a321a3b873b8a296a875a8b4a5b4a1b4b7a4a394ba60a960ba40a94092408430742074a680b476a49043a072764285b1a0b194b064b0b6906490ba4074a6a29676a4ba94a194a16442538153a2439043a372a072)) = box23830_14_gram97_run32 := by decide +kernel

private def box23830_14_gram97_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram97_run32.bind (run row23830Orientation.signs 17 0xa273a253a54373a2a372a532a231a321a3b873b8a296a875a8b4a5b4a1b4b7a4a394))).map Grid.toRows)
private def box23830_14_gram97_run64 : Option (Grid 12) := box23830_14_gram97_run64Rows.map Grid.ofRows
private theorem box23830_14_gram97_run64_eq : (box23830_14_gram97_run32.bind (run row23830Orientation.signs 17 0xa273a253a54373a2a372a532a231a321a3b873b8a296a875a8b4a5b4a1b4b7a4a394)) = box23830_14_gram97_run64 := by decide +kernel

private theorem box23830_14_gram97_run : box23830_14_gram95_right.bind (run row23830Orientation.signs 81 0xa273a253a54373a2a372a532a231a321a3b873b8a296a875a8b4a5b4a1b4b7a4a394ba60a960ba40a94092408430742074a680b476a49043a072764285b1a0b194b064b0b6906490ba4074a6a29676a4ba94a194a16442538153a2439043a372a072705276427532743285b194b064b091b061b0b69064909240324084307420a296a3944253a243924390434351405194b0738542538153805385b154b1b351b051) = box23830_14_gram97_run64 :=
  run_from_eq row23830Orientation.signs 32 49 0xa273a253a54373a2a372a532a231a321a3b873b8a296a875a8b4a5b4a1b4b7a4a394ba60a960ba40a94092408430742074a680b476a49043a072764285b1a0b194b064b0b6906490ba4074a6a29676a4ba94a194a16442538153a2439043a372a072705276427532743285b194b064b091b061b0b69064909240324084307420a296a3944253a243924390434351405194b0738542538153805385b154b1b351b051 box23830_14_gram97_run0_eq (run_from_eq row23830Orientation.signs 32 17 0xa273a253a54373a2a372a532a231a321a3b873b8a296a875a8b4a5b4a1b4b7a4a394ba60a960ba40a94092408430742074a680b476a49043a072764285b1a0b194b064b0b6906490ba4074a6a29676a4ba94a194a16442538153a2439043a372a072 box23830_14_gram97_run32_eq (box23830_14_gram97_run64_eq))

def box23830_14_gram97 : Tree 12 := .close 81 0xa273a253a54373a2a372a532a231a321a3b873b8a296a875a8b4a5b4a1b4b7a4a394ba60a960ba40a94092408430742074a680b476a49043a072764285b1a0b194b064b0b6906490ba4074a6a29676a4ba94a194a16442538153a2439043a372a072705276427532743285b194b064b091b061b0b69064909240324084307420a296a3944253a243924390434351405194b0738542538153805385b154b1b351b051
private theorem box23830_14_gram97_checked : box23830_14_gram97.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram95_right = true :=
  Tree.checkToFrom_close_eq box23830_14_gram97_run (by decide +kernel)

def box23830_14_gram95 : Tree 12 := .split 29 0x9043a372753294b07385a2439043a372753294b07385a2439043a372a39442537532703294b071203210738570324351b0514051325021505310 1 11 (97932247118708) box23830_14_gram96 box23830_14_gram97
private theorem box23830_14_gram95_checked : box23830_14_gram95.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram94_left = true :=
  Tree.checkToFrom_split_eq box23830_14_gram95_run box23830_14_gram95_left_eq box23830_14_gram95_right_eq box23830_14_gram96_checked box23830_14_gram97_checked

private def box23830_14_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram94_right.bind (run row23830Orientation.signs 18 0xa3727385a243a3727532a39481533210738598b342537032b35143514051325021505310))).map Grid.toRows)
private def box23830_14_gram98_run0 : Option (Grid 12) := box23830_14_gram98_run0Rows.map Grid.ofRows
private theorem box23830_14_gram98_run0_eq : (box23830_14_gram94_right.bind (run row23830Orientation.signs 18 0xa3727385a243a3727532a39481533210738598b342537032b35143514051325021505310)) = box23830_14_gram98_run0 := by decide +kernel

private theorem box23830_14_gram98_run : box23830_14_gram94_right.bind (run row23830Orientation.signs 18 0xa3727385a243a3727532a39481533210738598b342537032b35143514051325021505310) = box23830_14_gram98_run0 :=
  box23830_14_gram98_run0_eq

private def box23830_14_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram98_run0 0 0 1 11 (97932247118708) false).map Grid.toRows)
private def box23830_14_gram98_left : Option (Grid 12) := box23830_14_gram98_leftRows.map Grid.ofRows
private theorem box23830_14_gram98_left_eq : splitChild? row23830Orientation.signs box23830_14_gram98_run0 0 0 1 11 (97932247118708) false = box23830_14_gram98_left := by decide +kernel

private def box23830_14_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram98_run0 0 0 1 11 (97932247118708) true).map Grid.toRows)
private def box23830_14_gram98_right : Option (Grid 12) := box23830_14_gram98_rightRows.map Grid.ofRows
private theorem box23830_14_gram98_right_eq : splitChild? row23830Orientation.signs box23830_14_gram98_run0 0 0 1 11 (97932247118708) true = box23830_14_gram98_right := by decide +kernel

private def box23830_14_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram98_left.bind (run row23830Orientation.signs 32 0x30b8b3a880a7a08770a6a875a8b480b476a460a4a394a094a5439043a072765285b1ba60a960ba4084307420a375a5b480b4a394a294a094425381536490ba60a960ba409240a094a964a072a09194b064b0b69064908430a296738580b4a194a964a164a2439243904365b2a372a0727052753285b194b064b091b061b0b690649032408430a296ba94a39442538153a2439243904385b14351405194b080b3908342538153805385b154b1b351b251b051))).map Grid.toRows)
private def box23830_14_gram99_run0 : Option (Grid 12) := box23830_14_gram99_run0Rows.map Grid.ofRows
private theorem box23830_14_gram99_run0_eq : (box23830_14_gram98_left.bind (run row23830Orientation.signs 32 0x30b8b3a880a7a08770a6a875a8b480b476a460a4a394a094a5439043a072765285b1ba60a960ba4084307420a375a5b480b4a394a294a094425381536490ba60a960ba409240a094a964a072a09194b064b0b69064908430a296738580b4a194a964a164a2439243904365b2a372a0727052753285b194b064b091b061b0b690649032408430a296ba94a39442538153a2439243904385b14351405194b080b3908342538153805385b154b1b351b251b051)) = box23830_14_gram99_run0 := by decide +kernel

private def box23830_14_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram99_run0.bind (run row23830Orientation.signs 32 0x30b8b3a880a7a08770a6a875a8b480b476a460a4a394a094a5439043a072765285b1ba60a960ba4084307420a375a5b480b4a394a294a094425381536490ba60a960ba409240a094a964a072a09194b064b0b69064908430a296738580b4a194a964a164a2439243904365b2a372a0727052))).map Grid.toRows)
private def box23830_14_gram99_run32 : Option (Grid 12) := box23830_14_gram99_run32Rows.map Grid.ofRows
private theorem box23830_14_gram99_run32_eq : (box23830_14_gram99_run0.bind (run row23830Orientation.signs 32 0x30b8b3a880a7a08770a6a875a8b480b476a460a4a394a094a5439043a072765285b1ba60a960ba4084307420a375a5b480b4a394a294a094425381536490ba60a960ba409240a094a964a072a09194b064b0b69064908430a296738580b4a194a964a164a2439243904365b2a372a0727052)) = box23830_14_gram99_run32 := by decide +kernel

private def box23830_14_gram99_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram99_run32.bind (run row23830Orientation.signs 25 0x30b8b3a880a7a08770a6a875a8b480b476a460a4a394a094a5439043a072765285b1ba60a960ba4084307420a375a5b480b4))).map Grid.toRows)
private def box23830_14_gram99_run64 : Option (Grid 12) := box23830_14_gram99_run64Rows.map Grid.ofRows
private theorem box23830_14_gram99_run64_eq : (box23830_14_gram99_run32.bind (run row23830Orientation.signs 25 0x30b8b3a880a7a08770a6a875a8b480b476a460a4a394a094a5439043a072765285b1ba60a960ba4084307420a375a5b480b4)) = box23830_14_gram99_run64 := by decide +kernel

private theorem box23830_14_gram99_run : box23830_14_gram98_left.bind (run row23830Orientation.signs 89 0x30b8b3a880a7a08770a6a875a8b480b476a460a4a394a094a5439043a072765285b1ba60a960ba4084307420a375a5b480b4a394a294a094425381536490ba60a960ba409240a094a964a072a09194b064b0b69064908430a296738580b4a194a964a164a2439243904365b2a372a0727052753285b194b064b091b061b0b690649032408430a296ba94a39442538153a2439243904385b14351405194b080b3908342538153805385b154b1b351b251b051) = box23830_14_gram99_run64 :=
  run_from_eq row23830Orientation.signs 32 57 0x30b8b3a880a7a08770a6a875a8b480b476a460a4a394a094a5439043a072765285b1ba60a960ba4084307420a375a5b480b4a394a294a094425381536490ba60a960ba409240a094a964a072a09194b064b0b69064908430a296738580b4a194a964a164a2439243904365b2a372a0727052753285b194b064b091b061b0b690649032408430a296ba94a39442538153a2439243904385b14351405194b080b3908342538153805385b154b1b351b251b051 box23830_14_gram99_run0_eq (run_from_eq row23830Orientation.signs 32 25 0x30b8b3a880a7a08770a6a875a8b480b476a460a4a394a094a5439043a072765285b1ba60a960ba4084307420a375a5b480b4a394a294a094425381536490ba60a960ba409240a094a964a072a09194b064b0b69064908430a296738580b4a194a964a164a2439243904365b2a372a0727052 box23830_14_gram99_run32_eq (box23830_14_gram99_run64_eq))

def box23830_14_gram99 : Tree 12 := .close 89 0x30b8b3a880a7a08770a6a875a8b480b476a460a4a394a094a5439043a072765285b1ba60a960ba4084307420a375a5b480b4a394a294a094425381536490ba60a960ba409240a094a964a072a09194b064b0b69064908430a296738580b4a194a964a164a2439243904365b2a372a0727052753285b194b064b091b061b0b690649032408430a296ba94a39442538153a2439243904385b14351405194b080b3908342538153805385b154b1b351b251b051
private theorem box23830_14_gram99_checked : box23830_14_gram99.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram98_left = true :=
  Tree.checkToFrom_close_eq box23830_14_gram99_run (by decide +kernel)

private def box23830_14_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram98_right.bind (run row23830Orientation.signs 32 0x60a4a072a240a296a094a0726490a960a9409240a2964253a2439043a372a072a0b194b0ba409240a2967385ba94a194a164a24392439043a372a0727052753294b064b091b061b0b69064903240a2964253a243924390434351405194b090834253805385b154b1b051))).map Grid.toRows)
private def box23830_14_gram100_run0 : Option (Grid 12) := box23830_14_gram100_run0Rows.map Grid.ofRows
private theorem box23830_14_gram100_run0_eq : (box23830_14_gram98_right.bind (run row23830Orientation.signs 32 0x60a4a072a240a296a094a0726490a960a9409240a2964253a2439043a372a072a0b194b0ba409240a2967385ba94a194a164a24392439043a372a0727052753294b064b091b061b0b69064903240a2964253a243924390434351405194b090834253805385b154b1b051)) = box23830_14_gram100_run0 := by decide +kernel

private def box23830_14_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram100_run0.bind (run row23830Orientation.signs 21 0x60a4a072a240a296a094a0726490a960a9409240a2964253a2439043a372a072a0b194b0ba409240a296))).map Grid.toRows)
private def box23830_14_gram100_run32 : Option (Grid 12) := box23830_14_gram100_run32Rows.map Grid.ofRows
private theorem box23830_14_gram100_run32_eq : (box23830_14_gram100_run0.bind (run row23830Orientation.signs 21 0x60a4a072a240a296a094a0726490a960a9409240a2964253a2439043a372a072a0b194b0ba409240a296)) = box23830_14_gram100_run32 := by decide +kernel

private theorem box23830_14_gram100_run : box23830_14_gram98_right.bind (run row23830Orientation.signs 53 0x60a4a072a240a296a094a0726490a960a9409240a2964253a2439043a372a072a0b194b0ba409240a2967385ba94a194a164a24392439043a372a0727052753294b064b091b061b0b69064903240a2964253a243924390434351405194b090834253805385b154b1b051) = box23830_14_gram100_run32 :=
  run_from_eq row23830Orientation.signs 32 21 0x60a4a072a240a296a094a0726490a960a9409240a2964253a2439043a372a072a0b194b0ba409240a2967385ba94a194a164a24392439043a372a0727052753294b064b091b061b0b69064903240a2964253a243924390434351405194b090834253805385b154b1b051 box23830_14_gram100_run0_eq (box23830_14_gram100_run32_eq)

def box23830_14_gram100 : Tree 12 := .close 53 0x60a4a072a240a296a094a0726490a960a9409240a2964253a2439043a372a072a0b194b0ba409240a2967385ba94a194a164a24392439043a372a0727052753294b064b091b061b0b69064903240a2964253a243924390434351405194b090834253805385b154b1b051
private theorem box23830_14_gram100_checked : box23830_14_gram100.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram98_right = true :=
  Tree.checkToFrom_close_eq box23830_14_gram100_run (by decide +kernel)

def box23830_14_gram98 : Tree 12 := .split 18 0xa3727385a243a3727532a39481533210738598b342537032b35143514051325021505310 1 11 (97932247118708) box23830_14_gram99 box23830_14_gram100
private theorem box23830_14_gram98_checked : box23830_14_gram98.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram94_right = true :=
  Tree.checkToFrom_split_eq box23830_14_gram98_run box23830_14_gram98_left_eq box23830_14_gram98_right_eq box23830_14_gram99_checked box23830_14_gram100_checked

def box23830_14_gram94 : Tree 12 := .split 1 0x54b1 0 5 (203958529519055) box23830_14_gram95 box23830_14_gram98
private theorem box23830_14_gram94_checked : box23830_14_gram94.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram93_left = true :=
  Tree.checkToFrom_split_eq box23830_14_gram94_run box23830_14_gram94_left_eq box23830_14_gram94_right_eq box23830_14_gram95_checked box23830_14_gram98_checked

private def box23830_14_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram93_right.bind (run row23830Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23830_14_gram101_run0 : Option (Grid 12) := box23830_14_gram101_run0Rows.map Grid.ofRows
private theorem box23830_14_gram101_run0_eq : (box23830_14_gram93_right.bind (run row23830Orientation.signs 1 0x54b1)) = box23830_14_gram101_run0 := by decide +kernel

private theorem box23830_14_gram101_run : box23830_14_gram93_right.bind (run row23830Orientation.signs 1 0x54b1) = box23830_14_gram101_run0 :=
  box23830_14_gram101_run0_eq

private def box23830_14_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram101_run0 0 0 0 5 (203958529519055) false).map Grid.toRows)
private def box23830_14_gram101_left : Option (Grid 12) := box23830_14_gram101_leftRows.map Grid.ofRows
private theorem box23830_14_gram101_left_eq : splitChild? row23830Orientation.signs box23830_14_gram101_run0 0 0 0 5 (203958529519055) false = box23830_14_gram101_left := by decide +kernel

private def box23830_14_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram101_run0 0 0 0 5 (203958529519055) true).map Grid.toRows)
private def box23830_14_gram101_right : Option (Grid 12) := box23830_14_gram101_rightRows.map Grid.ofRows
private theorem box23830_14_gram101_right_eq : splitChild? row23830Orientation.signs box23830_14_gram101_run0 0 0 0 5 (203958529519055) true = box23830_14_gram101_right := by decide +kernel

private def box23830_14_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram101_left.bind (run row23830Orientation.signs 32 0xa172a0727052a964a243a37264b0b69064909083a243a372738580b4ba94753284327132703294b0712032107385a39498b38253425380537032b3514351b0514051325021505310))).map Grid.toRows)
private def box23830_14_gram102_run0 : Option (Grid 12) := box23830_14_gram102_run0Rows.map Grid.ofRows
private theorem box23830_14_gram102_run0_eq : (box23830_14_gram101_left.bind (run row23830Orientation.signs 32 0xa172a0727052a964a243a37264b0b69064909083a243a372738580b4ba94753284327132703294b0712032107385a39498b38253425380537032b3514351b0514051325021505310)) = box23830_14_gram102_run0 := by decide +kernel

private def box23830_14_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram102_run0.bind (run row23830Orientation.signs 4 0xa172a0727052a964))).map Grid.toRows)
private def box23830_14_gram102_run32 : Option (Grid 12) := box23830_14_gram102_run32Rows.map Grid.ofRows
private theorem box23830_14_gram102_run32_eq : (box23830_14_gram102_run0.bind (run row23830Orientation.signs 4 0xa172a0727052a964)) = box23830_14_gram102_run32 := by decide +kernel

private theorem box23830_14_gram102_run : box23830_14_gram101_left.bind (run row23830Orientation.signs 36 0xa172a0727052a964a243a37264b0b69064909083a243a372738580b4ba94753284327132703294b0712032107385a39498b38253425380537032b3514351b0514051325021505310) = box23830_14_gram102_run32 :=
  run_from_eq row23830Orientation.signs 32 4 0xa172a0727052a964a243a37264b0b69064909083a243a372738580b4ba94753284327132703294b0712032107385a39498b38253425380537032b3514351b0514051325021505310 box23830_14_gram102_run0_eq (box23830_14_gram102_run32_eq)

private def box23830_14_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram102_run32 0 0 1 11 (108571306327939) false).map Grid.toRows)
private def box23830_14_gram102_left : Option (Grid 12) := box23830_14_gram102_leftRows.map Grid.ofRows
private theorem box23830_14_gram102_left_eq : splitChild? row23830Orientation.signs box23830_14_gram102_run32 0 0 1 11 (108571306327939) false = box23830_14_gram102_left := by decide +kernel

private def box23830_14_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram102_run32 0 0 1 11 (108571306327939) true).map Grid.toRows)
private def box23830_14_gram102_right : Option (Grid 12) := box23830_14_gram102_rightRows.map Grid.ofRows
private theorem box23830_14_gram102_right_eq : splitChild? row23830Orientation.signs box23830_14_gram102_run32 0 0 1 11 (108571306327939) true = box23830_14_gram102_right := by decide +kernel

private def box23830_14_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram102_left.bind (run row23830Orientation.signs 32 0xa432a231a3213240a3b842a6a296a875a8b4a5b4a1b4a394a294ba60a960ba40a9409240843080b4a094904360b2a07285b194b0b6906490a960843080b442538153a243904360b2a372843285b1a0b14351405194b0b690ba40b310a1b44253815360b254b1b251b051))).map Grid.toRows)
private def box23830_14_gram103_run0 : Option (Grid 12) := box23830_14_gram103_run0Rows.map Grid.ofRows
private theorem box23830_14_gram103_run0_eq : (box23830_14_gram102_left.bind (run row23830Orientation.signs 32 0xa432a231a3213240a3b842a6a296a875a8b4a5b4a1b4a394a294ba60a960ba40a9409240843080b4a094904360b2a07285b194b0b6906490a960843080b442538153a243904360b2a372843285b1a0b14351405194b0b690ba40b310a1b44253815360b254b1b251b051)) = box23830_14_gram103_run0 := by decide +kernel

private def box23830_14_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram103_run0.bind (run row23830Orientation.signs 21 0xa432a231a3213240a3b842a6a296a875a8b4a5b4a1b4a394a294ba60a960ba40a9409240843080b4a094))).map Grid.toRows)
private def box23830_14_gram103_run32 : Option (Grid 12) := box23830_14_gram103_run32Rows.map Grid.ofRows
private theorem box23830_14_gram103_run32_eq : (box23830_14_gram103_run0.bind (run row23830Orientation.signs 21 0xa432a231a3213240a3b842a6a296a875a8b4a5b4a1b4a394a294ba60a960ba40a9409240843080b4a094)) = box23830_14_gram103_run32 := by decide +kernel

private theorem box23830_14_gram103_run : box23830_14_gram102_left.bind (run row23830Orientation.signs 53 0xa432a231a3213240a3b842a6a296a875a8b4a5b4a1b4a394a294ba60a960ba40a9409240843080b4a094904360b2a07285b194b0b6906490a960843080b442538153a243904360b2a372843285b1a0b14351405194b0b690ba40b310a1b44253815360b254b1b251b051) = box23830_14_gram103_run32 :=
  run_from_eq row23830Orientation.signs 32 21 0xa432a231a3213240a3b842a6a296a875a8b4a5b4a1b4a394a294ba60a960ba40a9409240843080b4a094904360b2a07285b194b0b6906490a960843080b442538153a243904360b2a372843285b1a0b14351405194b0b690ba40b310a1b44253815360b254b1b251b051 box23830_14_gram103_run0_eq (box23830_14_gram103_run32_eq)

def box23830_14_gram103 : Tree 12 := .close 53 0xa432a231a3213240a3b842a6a296a875a8b4a5b4a1b4a394a294ba60a960ba40a9409240843080b4a094904360b2a07285b194b0b6906490a960843080b442538153a243904360b2a372843285b1a0b14351405194b0b690ba40b310a1b44253815360b254b1b251b051
private theorem box23830_14_gram103_checked : box23830_14_gram103.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram102_left = true :=
  Tree.checkToFrom_close_eq box23830_14_gram103_run (by decide +kernel)

private def box23830_14_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram102_right.bind (run row23830Orientation.signs 31 0xa09660a4a094a96464b0b6a064a0ba40a94060a4a094a07294b064b0b690a960a243904360b2a0b14351405194b0b690ba40a1b4425360b254b1b251b051))).map Grid.toRows)
private def box23830_14_gram104_run0 : Option (Grid 12) := box23830_14_gram104_run0Rows.map Grid.ofRows
private theorem box23830_14_gram104_run0_eq : (box23830_14_gram102_right.bind (run row23830Orientation.signs 31 0xa09660a4a094a96464b0b6a064a0ba40a94060a4a094a07294b064b0b690a960a243904360b2a0b14351405194b0b690ba40a1b4425360b254b1b251b051)) = box23830_14_gram104_run0 := by decide +kernel

private theorem box23830_14_gram104_run : box23830_14_gram102_right.bind (run row23830Orientation.signs 31 0xa09660a4a094a96464b0b6a064a0ba40a94060a4a094a07294b064b0b690a960a243904360b2a0b14351405194b0b690ba40a1b4425360b254b1b251b051) = box23830_14_gram104_run0 :=
  box23830_14_gram104_run0_eq

def box23830_14_gram104 : Tree 12 := .close 31 0xa09660a4a094a96464b0b6a064a0ba40a94060a4a094a07294b064b0b690a960a243904360b2a0b14351405194b0b690ba40a1b4425360b254b1b251b051
private theorem box23830_14_gram104_checked : box23830_14_gram104.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram102_right = true :=
  Tree.checkToFrom_close_eq box23830_14_gram104_run (by decide +kernel)

def box23830_14_gram102 : Tree 12 := .split 36 0xa172a0727052a964a243a37264b0b69064909083a243a372738580b4ba94753284327132703294b0712032107385a39498b38253425380537032b3514351b0514051325021505310 1 11 (108571306327939) box23830_14_gram103 box23830_14_gram104
private theorem box23830_14_gram102_checked : box23830_14_gram102.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram101_left = true :=
  Tree.checkToFrom_split_eq box23830_14_gram102_run box23830_14_gram102_left_eq box23830_14_gram102_right_eq box23830_14_gram103_checked box23830_14_gram104_checked

private def box23830_14_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram101_right.bind (run row23830Orientation.signs 32 0xa172a072a243a3727385a964a243a37270527532713264b0b690a243a37264907385ba9490834253a243a3727532703294b0712032107385a39498b380b34253815380537032b3514351b0514051325021505310))).map Grid.toRows)
private def box23830_14_gram105_run0 : Option (Grid 12) := box23830_14_gram105_run0Rows.map Grid.ofRows
private theorem box23830_14_gram105_run0_eq : (box23830_14_gram101_right.bind (run row23830Orientation.signs 32 0xa172a072a243a3727385a964a243a37270527532713264b0b690a243a37264907385ba9490834253a243a3727532703294b0712032107385a39498b380b34253815380537032b3514351b0514051325021505310)) = box23830_14_gram105_run0 := by decide +kernel

private def box23830_14_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram105_run0.bind (run row23830Orientation.signs 10 0xa172a072a243a3727385a964a243a37270527532))).map Grid.toRows)
private def box23830_14_gram105_run32 : Option (Grid 12) := box23830_14_gram105_run32Rows.map Grid.ofRows
private theorem box23830_14_gram105_run32_eq : (box23830_14_gram105_run0.bind (run row23830Orientation.signs 10 0xa172a072a243a3727385a964a243a37270527532)) = box23830_14_gram105_run32 := by decide +kernel

private theorem box23830_14_gram105_run : box23830_14_gram101_right.bind (run row23830Orientation.signs 42 0xa172a072a243a3727385a964a243a37270527532713264b0b690a243a37264907385ba9490834253a243a3727532703294b0712032107385a39498b380b34253815380537032b3514351b0514051325021505310) = box23830_14_gram105_run32 :=
  run_from_eq row23830Orientation.signs 32 10 0xa172a072a243a3727385a964a243a37270527532713264b0b690a243a37264907385ba9490834253a243a3727532703294b0712032107385a39498b380b34253815380537032b3514351b0514051325021505310 box23830_14_gram105_run0_eq (box23830_14_gram105_run32_eq)

private def box23830_14_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram105_run32 0 0 1 11 (108571306327939) false).map Grid.toRows)
private def box23830_14_gram105_left : Option (Grid 12) := box23830_14_gram105_leftRows.map Grid.ofRows
private theorem box23830_14_gram105_left_eq : splitChild? row23830Orientation.signs box23830_14_gram105_run32 0 0 1 11 (108571306327939) false = box23830_14_gram105_left := by decide +kernel

private def box23830_14_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram105_run32 0 0 1 11 (108571306327939) true).map Grid.toRows)
private def box23830_14_gram105_right : Option (Grid 12) := box23830_14_gram105_rightRows.map Grid.ofRows
private theorem box23830_14_gram105_right_eq : splitChild? row23830Orientation.signs box23830_14_gram105_run32 0 0 1 11 (108571306327939) true = box23830_14_gram105_right := by decide +kernel

private def box23830_14_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram105_left.bind (run row23830Orientation.signs 32 0x43a2a342a321324042a6a296a375a5b4a1b4a394a29464a06490ba60a960ba40a9409240a09442539043a07294b0b690a9603240a2439043a0b14351405194b0ba40a1b4425354b1b051))).map Grid.toRows)
private def box23830_14_gram106_run0 : Option (Grid 12) := box23830_14_gram106_run0Rows.map Grid.ofRows
private theorem box23830_14_gram106_run0_eq : (box23830_14_gram105_left.bind (run row23830Orientation.signs 32 0x43a2a342a321324042a6a296a375a5b4a1b4a394a29464a06490ba60a960ba40a9409240a09442539043a07294b0b690a9603240a2439043a0b14351405194b0ba40a1b4425354b1b051)) = box23830_14_gram106_run0 := by decide +kernel

private def box23830_14_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram106_run0.bind (run row23830Orientation.signs 5 0x43a2a342a321324042a6))).map Grid.toRows)
private def box23830_14_gram106_run32 : Option (Grid 12) := box23830_14_gram106_run32Rows.map Grid.ofRows
private theorem box23830_14_gram106_run32_eq : (box23830_14_gram106_run0.bind (run row23830Orientation.signs 5 0x43a2a342a321324042a6)) = box23830_14_gram106_run32 := by decide +kernel

private theorem box23830_14_gram106_run : box23830_14_gram105_left.bind (run row23830Orientation.signs 37 0x43a2a342a321324042a6a296a375a5b4a1b4a394a29464a06490ba60a960ba40a9409240a09442539043a07294b0b690a9603240a2439043a0b14351405194b0ba40a1b4425354b1b051) = box23830_14_gram106_run32 :=
  run_from_eq row23830Orientation.signs 32 5 0x43a2a342a321324042a6a296a375a5b4a1b4a394a29464a06490ba60a960ba40a9409240a09442539043a07294b0b690a9603240a2439043a0b14351405194b0ba40a1b4425354b1b051 box23830_14_gram106_run0_eq (box23830_14_gram106_run32_eq)

def box23830_14_gram106 : Tree 12 := .close 37 0x43a2a342a321324042a6a296a375a5b4a1b4a394a29464a06490ba60a960ba40a9409240a09442539043a07294b0b690a9603240a2439043a0b14351405194b0ba40a1b4425354b1b051
private theorem box23830_14_gram106_checked : box23830_14_gram106.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram105_left = true :=
  Tree.checkToFrom_close_eq box23830_14_gram106_run (by decide +kernel)

private def box23830_14_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram105_right.bind (run row23830Orientation.signs 32 0xa09660a4a094a964a07264b0b6a064a0b690ba40a94060a4a094a243a372a07294b064b0b690a960324090834253a24360b2a0b143514051b690ba40a1b480b39083b2534253805360b285b154b1b351b251b051))).map Grid.toRows)
private def box23830_14_gram107_run0 : Option (Grid 12) := box23830_14_gram107_run0Rows.map Grid.ofRows
private theorem box23830_14_gram107_run0_eq : (box23830_14_gram105_right.bind (run row23830Orientation.signs 32 0xa09660a4a094a964a07264b0b6a064a0b690ba40a94060a4a094a243a372a07294b064b0b690a960324090834253a24360b2a0b143514051b690ba40a1b480b39083b2534253805360b285b154b1b351b251b051)) = box23830_14_gram107_run0 := by decide +kernel

private def box23830_14_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram107_run0.bind (run row23830Orientation.signs 10 0xa09660a4a094a964a07264b0b6a064a0b690ba40))).map Grid.toRows)
private def box23830_14_gram107_run32 : Option (Grid 12) := box23830_14_gram107_run32Rows.map Grid.ofRows
private theorem box23830_14_gram107_run32_eq : (box23830_14_gram107_run0.bind (run row23830Orientation.signs 10 0xa09660a4a094a964a07264b0b6a064a0b690ba40)) = box23830_14_gram107_run32 := by decide +kernel

private theorem box23830_14_gram107_run : box23830_14_gram105_right.bind (run row23830Orientation.signs 42 0xa09660a4a094a964a07264b0b6a064a0b690ba40a94060a4a094a243a372a07294b064b0b690a960324090834253a24360b2a0b143514051b690ba40a1b480b39083b2534253805360b285b154b1b351b251b051) = box23830_14_gram107_run32 :=
  run_from_eq row23830Orientation.signs 32 10 0xa09660a4a094a964a07264b0b6a064a0b690ba40a94060a4a094a243a372a07294b064b0b690a960324090834253a24360b2a0b143514051b690ba40a1b480b39083b2534253805360b285b154b1b351b251b051 box23830_14_gram107_run0_eq (box23830_14_gram107_run32_eq)

def box23830_14_gram107 : Tree 12 := .close 42 0xa09660a4a094a964a07264b0b6a064a0b690ba40a94060a4a094a243a372a07294b064b0b690a960324090834253a24360b2a0b143514051b690ba40a1b480b39083b2534253805360b285b154b1b351b251b051
private theorem box23830_14_gram107_checked : box23830_14_gram107.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram105_right = true :=
  Tree.checkToFrom_close_eq box23830_14_gram107_run (by decide +kernel)

def box23830_14_gram105 : Tree 12 := .split 42 0xa172a072a243a3727385a964a243a37270527532713264b0b690a243a37264907385ba9490834253a243a3727532703294b0712032107385a39498b380b34253815380537032b3514351b0514051325021505310 1 11 (108571306327939) box23830_14_gram106 box23830_14_gram107
private theorem box23830_14_gram105_checked : box23830_14_gram105.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram101_right = true :=
  Tree.checkToFrom_split_eq box23830_14_gram105_run box23830_14_gram105_left_eq box23830_14_gram105_right_eq box23830_14_gram106_checked box23830_14_gram107_checked

def box23830_14_gram101 : Tree 12 := .split 1 0x54b1 0 5 (203958529519055) box23830_14_gram102 box23830_14_gram105
private theorem box23830_14_gram101_checked : box23830_14_gram101.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram93_right = true :=
  Tree.checkToFrom_split_eq box23830_14_gram101_run box23830_14_gram101_left_eq box23830_14_gram101_right_eq box23830_14_gram102_checked box23830_14_gram105_checked

def box23830_14_gram93 : Tree 12 := .split 0 0x0 1 11 (103251776723324) box23830_14_gram94 box23830_14_gram101
theorem box23830_14_gram93_checked : box23830_14_gram93.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram77_right = true :=
  Tree.checkToFrom_split_eq box23830_14_gram93_run box23830_14_gram93_left_eq box23830_14_gram93_right_eq box23830_14_gram94_checked box23830_14_gram101_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
