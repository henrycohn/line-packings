module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box14.Bounds

/-! # Gram checks for row 27136 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27136_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram7_left.bind (run row27136Orientation.signs 3 0x719470949374))).map Grid.toRows)
private def box27136_14_gram8_run0 : Option (Grid 12) := box27136_14_gram8_run0Rows.map Grid.ofRows
private theorem box27136_14_gram8_run0_eq : (box27136_14_gram7_left.bind (run row27136Orientation.signs 3 0x719470949374)) = box27136_14_gram8_run0 := by decide +kernel

private theorem box27136_14_gram8_run : box27136_14_gram7_left.bind (run row27136Orientation.signs 3 0x719470949374) = box27136_14_gram8_run0 :=
  box27136_14_gram8_run0_eq

private def box27136_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram8_run0 0 0 3 7 (98946982422611) false).map Grid.toRows)
private def box27136_14_gram8_left : Option (Grid 12) := box27136_14_gram8_leftRows.map Grid.ofRows
private theorem box27136_14_gram8_left_eq : splitChild? row27136Orientation.signs box27136_14_gram8_run0 0 0 3 7 (98946982422611) false = box27136_14_gram8_left := by decide +kernel

private def box27136_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram8_run0 0 0 3 7 (98946982422611) true).map Grid.toRows)
private def box27136_14_gram8_right : Option (Grid 12) := box27136_14_gram8_rightRows.map Grid.ofRows
private theorem box27136_14_gram8_right_eq : splitChild? row27136Orientation.signs box27136_14_gram8_run0 0 0 3 7 (98946982422611) true = box27136_14_gram8_right := by decide +kernel

private def box27136_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram8_left.bind (run row27136Orientation.signs 2 0xb783b973))).map Grid.toRows)
private def box27136_14_gram9_run0 : Option (Grid 12) := box27136_14_gram9_run0Rows.map Grid.ofRows
private theorem box27136_14_gram9_run0_eq : (box27136_14_gram8_left.bind (run row27136Orientation.signs 2 0xb783b973)) = box27136_14_gram9_run0 := by decide +kernel

private theorem box27136_14_gram9_run : box27136_14_gram8_left.bind (run row27136Orientation.signs 2 0xb783b973) = box27136_14_gram9_run0 :=
  box27136_14_gram9_run0_eq

private def box27136_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram9_run0 0 0 4 7 (-93263619511665) false).map Grid.toRows)
private def box27136_14_gram9_left : Option (Grid 12) := box27136_14_gram9_leftRows.map Grid.ofRows
private theorem box27136_14_gram9_left_eq : splitChild? row27136Orientation.signs box27136_14_gram9_run0 0 0 4 7 (-93263619511665) false = box27136_14_gram9_left := by decide +kernel

private def box27136_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram9_run0 0 0 4 7 (-93263619511665) true).map Grid.toRows)
private def box27136_14_gram9_right : Option (Grid 12) := box27136_14_gram9_rightRows.map Grid.ofRows
private theorem box27136_14_gram9_right_eq : splitChild? row27136Orientation.signs box27136_14_gram9_run0 0 0 4 7 (-93263619511665) true = box27136_14_gram9_right := by decide +kernel

private def box27136_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram9_left.bind (run row27136Orientation.signs 29 0xb2a3ba73a273327032ba73a9b7a893a7b2a7a897a397a297a974b7a397a3ba53ba517041b19893a7a397a19797a471a4a19471947094a9749374))).map Grid.toRows)
private def box27136_14_gram10_run0 : Option (Grid 12) := box27136_14_gram10_run0Rows.map Grid.ofRows
private theorem box27136_14_gram10_run0_eq : (box27136_14_gram9_left.bind (run row27136Orientation.signs 29 0xb2a3ba73a273327032ba73a9b7a893a7b2a7a897a397a297a974b7a397a3ba53ba517041b19893a7a397a19797a471a4a19471947094a9749374)) = box27136_14_gram10_run0 := by decide +kernel

private theorem box27136_14_gram10_run : box27136_14_gram9_left.bind (run row27136Orientation.signs 29 0xb2a3ba73a273327032ba73a9b7a893a7b2a7a897a397a297a974b7a397a3ba53ba517041b19893a7a397a19797a471a4a19471947094a9749374) = box27136_14_gram10_run0 :=
  box27136_14_gram10_run0_eq

def box27136_14_gram10 : Tree 12 := .close 29 0xb2a3ba73a273327032ba73a9b7a893a7b2a7a897a397a297a974b7a397a3ba53ba517041b19893a7a397a19797a471a4a19471947094a9749374
private theorem box27136_14_gram10_checked : box27136_14_gram10.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box27136_14_gram10_run (by decide +kernel)

private def box27136_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram9_right.bind (run row27136Orientation.signs 10 0x40a7a07470437041743171a4a194a094a9747143))).map Grid.toRows)
private def box27136_14_gram11_run0 : Option (Grid 12) := box27136_14_gram11_run0Rows.map Grid.ofRows
private theorem box27136_14_gram11_run0_eq : (box27136_14_gram9_right.bind (run row27136Orientation.signs 10 0x40a7a07470437041743171a4a194a094a9747143)) = box27136_14_gram11_run0 := by decide +kernel

private theorem box27136_14_gram11_run : box27136_14_gram9_right.bind (run row27136Orientation.signs 10 0x40a7a07470437041743171a4a194a094a9747143) = box27136_14_gram11_run0 :=
  box27136_14_gram11_run0_eq

def box27136_14_gram11 : Tree 12 := .close 10 0x40a7a07470437041743171a4a194a094a9747143
private theorem box27136_14_gram11_checked : box27136_14_gram11.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box27136_14_gram11_run (by decide +kernel)

def box27136_14_gram9 : Tree 12 := .split 2 0xb783b973 4 7 (-93263619511665) box27136_14_gram10 box27136_14_gram11
private theorem box27136_14_gram9_checked : box27136_14_gram9.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram8_left = true :=
  Tree.checkToFrom_split_eq box27136_14_gram9_run box27136_14_gram9_left_eq box27136_14_gram9_right_eq box27136_14_gram10_checked box27136_14_gram11_checked

private theorem box27136_14_gram12_run : box27136_14_gram8_right.bind (run row27136Orientation.signs 0 0x0) = box27136_14_gram8_right :=
  run_from_zero row27136Orientation.signs 0 box27136_14_gram8_right

private def box27136_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram8_right 0 0 4 7 (-93263619511665) false).map Grid.toRows)
private def box27136_14_gram12_left : Option (Grid 12) := box27136_14_gram12_leftRows.map Grid.ofRows
private theorem box27136_14_gram12_left_eq : splitChild? row27136Orientation.signs box27136_14_gram8_right 0 0 4 7 (-93263619511665) false = box27136_14_gram12_left := by decide +kernel

private def box27136_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram8_right 0 0 4 7 (-93263619511665) true).map Grid.toRows)
private def box27136_14_gram12_right : Option (Grid 12) := box27136_14_gram12_rightRows.map Grid.ofRows
private theorem box27136_14_gram12_right_eq : splitChild? row27136Orientation.signs box27136_14_gram8_right 0 0 4 7 (-93263619511665) true = box27136_14_gram12_right := by decide +kernel

private def box27136_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram12_left.bind (run row27136Orientation.signs 27 0x706276a960a9a697a6b3ba53ba51762063a960a9b198a697a974a174b97376926072a09797a471a4a19471947094a974937490747043))).map Grid.toRows)
private def box27136_14_gram13_run0 : Option (Grid 12) := box27136_14_gram13_run0Rows.map Grid.ofRows
private theorem box27136_14_gram13_run0_eq : (box27136_14_gram12_left.bind (run row27136Orientation.signs 27 0x706276a960a9a697a6b3ba53ba51762063a960a9b198a697a974a174b97376926072a09797a471a4a19471947094a974937490747043)) = box27136_14_gram13_run0 := by decide +kernel

private theorem box27136_14_gram13_run : box27136_14_gram12_left.bind (run row27136Orientation.signs 27 0x706276a960a9a697a6b3ba53ba51762063a960a9b198a697a974a174b97376926072a09797a471a4a19471947094a974937490747043) = box27136_14_gram13_run0 :=
  box27136_14_gram13_run0_eq

def box27136_14_gram13 : Tree 12 := .close 27 0x706276a960a9a697a6b3ba53ba51762063a960a9b198a697a974a174b97376926072a09797a471a4a19471947094a974937490747043
private theorem box27136_14_gram13_checked : box27136_14_gram13.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box27136_14_gram13_run (by decide +kernel)

private def box27136_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram12_right.bind (run row27136Orientation.signs 7 0xa041b1a5a174904371a4a194a974))).map Grid.toRows)
private def box27136_14_gram14_run0 : Option (Grid 12) := box27136_14_gram14_run0Rows.map Grid.ofRows
private theorem box27136_14_gram14_run0_eq : (box27136_14_gram12_right.bind (run row27136Orientation.signs 7 0xa041b1a5a174904371a4a194a974)) = box27136_14_gram14_run0 := by decide +kernel

private theorem box27136_14_gram14_run : box27136_14_gram12_right.bind (run row27136Orientation.signs 7 0xa041b1a5a174904371a4a194a974) = box27136_14_gram14_run0 :=
  box27136_14_gram14_run0_eq

private def box27136_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram14_run0 0 0 3 7 (109985226354600) false).map Grid.toRows)
private def box27136_14_gram14_left : Option (Grid 12) := box27136_14_gram14_leftRows.map Grid.ofRows
private theorem box27136_14_gram14_left_eq : splitChild? row27136Orientation.signs box27136_14_gram14_run0 0 0 3 7 (109985226354600) false = box27136_14_gram14_left := by decide +kernel

private def box27136_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram14_run0 0 0 3 7 (109985226354600) true).map Grid.toRows)
private def box27136_14_gram14_right : Option (Grid 12) := box27136_14_gram14_rightRows.map Grid.ofRows
private theorem box27136_14_gram14_right_eq : splitChild? row27136Orientation.signs box27136_14_gram14_run0 0 0 3 7 (109985226354600) true = box27136_14_gram14_right := by decide +kernel

private def box27136_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram14_left.bind (run row27136Orientation.signs 10 0x75bab9a3b7a3b0a3ba53ba51b051b198b783b973))).map Grid.toRows)
private def box27136_14_gram15_run0 : Option (Grid 12) := box27136_14_gram15_run0Rows.map Grid.ofRows
private theorem box27136_14_gram15_run0_eq : (box27136_14_gram14_left.bind (run row27136Orientation.signs 10 0x75bab9a3b7a3b0a3ba53ba51b051b198b783b973)) = box27136_14_gram15_run0 := by decide +kernel

private theorem box27136_14_gram15_run : box27136_14_gram14_left.bind (run row27136Orientation.signs 10 0x75bab9a3b7a3b0a3ba53ba51b051b198b783b973) = box27136_14_gram15_run0 :=
  box27136_14_gram15_run0_eq

private def box27136_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram15_run0 0 0 4 7 (-82516076636173) false).map Grid.toRows)
private def box27136_14_gram15_left : Option (Grid 12) := box27136_14_gram15_leftRows.map Grid.ofRows
private theorem box27136_14_gram15_left_eq : splitChild? row27136Orientation.signs box27136_14_gram15_run0 0 0 4 7 (-82516076636173) false = box27136_14_gram15_left := by decide +kernel

private def box27136_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram15_run0 0 0 4 7 (-82516076636173) true).map Grid.toRows)
private def box27136_14_gram15_right : Option (Grid 12) := box27136_14_gram15_rightRows.map Grid.ofRows
private theorem box27136_14_gram15_right_eq : splitChild? row27136Orientation.signs box27136_14_gram15_run0 0 0 4 7 (-82516076636173) true = box27136_14_gram15_right := by decide +kernel

private def box27136_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram15_left.bind (run row27136Orientation.signs 32 0xba74ba73b471b4a0b740b7a9b0a9b1a5a97497a3b073ba53a3419341b9a0b4a0b0a9b498b19870a4a974a1749174a07490748173b073704197a471a471947094))).map Grid.toRows)
private def box27136_14_gram16_run0 : Option (Grid 12) := box27136_14_gram16_run0Rows.map Grid.ofRows
private theorem box27136_14_gram16_run0_eq : (box27136_14_gram15_left.bind (run row27136Orientation.signs 32 0xba74ba73b471b4a0b740b7a9b0a9b1a5a97497a3b073ba53a3419341b9a0b4a0b0a9b498b19870a4a974a1749174a07490748173b073704197a471a471947094)) = box27136_14_gram16_run0 := by decide +kernel

private theorem box27136_14_gram16_run : box27136_14_gram15_left.bind (run row27136Orientation.signs 32 0xba74ba73b471b4a0b740b7a9b0a9b1a5a97497a3b073ba53a3419341b9a0b4a0b0a9b498b19870a4a974a1749174a07490748173b073704197a471a471947094) = box27136_14_gram16_run0 :=
  box27136_14_gram16_run0_eq

def box27136_14_gram16 : Tree 12 := .close 32 0xba74ba73b471b4a0b740b7a9b0a9b1a5a97497a3b073ba53a3419341b9a0b4a0b0a9b498b19870a4a974a1749174a07490748173b073704197a471a471947094
private theorem box27136_14_gram16_checked : box27136_14_gram16.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box27136_14_gram16_run (by decide +kernel)

private def box27136_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram15_right.bind (run row27136Orientation.signs 22 0x705475a374a350a3a07375b154a153a1b7a0a340b0a9b198b1a571a470a4a974a1749174a074817371437043))).map Grid.toRows)
private def box27136_14_gram17_run0 : Option (Grid 12) := box27136_14_gram17_run0Rows.map Grid.ofRows
private theorem box27136_14_gram17_run0_eq : (box27136_14_gram15_right.bind (run row27136Orientation.signs 22 0x705475a374a350a3a07375b154a153a1b7a0a340b0a9b198b1a571a470a4a974a1749174a074817371437043)) = box27136_14_gram17_run0 := by decide +kernel

private theorem box27136_14_gram17_run : box27136_14_gram15_right.bind (run row27136Orientation.signs 22 0x705475a374a350a3a07375b154a153a1b7a0a340b0a9b198b1a571a470a4a974a1749174a074817371437043) = box27136_14_gram17_run0 :=
  box27136_14_gram17_run0_eq

def box27136_14_gram17 : Tree 12 := .close 22 0x705475a374a350a3a07375b154a153a1b7a0a340b0a9b198b1a571a470a4a974a1749174a074817371437043
private theorem box27136_14_gram17_checked : box27136_14_gram17.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box27136_14_gram17_run (by decide +kernel)

def box27136_14_gram15 : Tree 12 := .split 10 0x75bab9a3b7a3b0a3ba53ba51b051b198b783b973 4 7 (-82516076636173) box27136_14_gram16 box27136_14_gram17
private theorem box27136_14_gram15_checked : box27136_14_gram15.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box27136_14_gram15_run box27136_14_gram15_left_eq box27136_14_gram15_right_eq box27136_14_gram16_checked box27136_14_gram17_checked

private def box27136_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram14_right.bind (run row27136Orientation.signs 4 0xb051b198b9739374))).map Grid.toRows)
private def box27136_14_gram18_run0 : Option (Grid 12) := box27136_14_gram18_run0Rows.map Grid.ofRows
private theorem box27136_14_gram18_run0_eq : (box27136_14_gram14_right.bind (run row27136Orientation.signs 4 0xb051b198b9739374)) = box27136_14_gram18_run0 := by decide +kernel

private theorem box27136_14_gram18_run : box27136_14_gram14_right.bind (run row27136Orientation.signs 4 0xb051b198b9739374) = box27136_14_gram18_run0 :=
  box27136_14_gram18_run0_eq

private def box27136_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram18_run0 0 0 4 7 (-82516076636173) false).map Grid.toRows)
private def box27136_14_gram18_left : Option (Grid 12) := box27136_14_gram18_leftRows.map Grid.ofRows
private theorem box27136_14_gram18_left_eq : splitChild? row27136Orientation.signs box27136_14_gram18_run0 0 0 4 7 (-82516076636173) false = box27136_14_gram18_left := by decide +kernel

private def box27136_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram18_run0 0 0 4 7 (-82516076636173) true).map Grid.toRows)
private def box27136_14_gram18_right : Option (Grid 12) := box27136_14_gram18_rightRows.map Grid.ofRows
private theorem box27136_14_gram18_right_eq : splitChild? row27136Orientation.signs box27136_14_gram18_run0 0 0 4 7 (-82516076636173) true = box27136_14_gram18_right := by decide +kernel

private def box27136_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram18_left.bind (run row27136Orientation.signs 32 0xa1b5ba74b783b4a0b740b0a9b084ba53a341b4a0b498b198b098a974a174a074b9a3b0a38073ba538143904380438491ba51b19897a4719470949374a174917484737043))).map Grid.toRows)
private def box27136_14_gram19_run0 : Option (Grid 12) := box27136_14_gram19_run0Rows.map Grid.ofRows
private theorem box27136_14_gram19_run0_eq : (box27136_14_gram18_left.bind (run row27136Orientation.signs 32 0xa1b5ba74b783b4a0b740b0a9b084ba53a341b4a0b498b198b098a974a174a074b9a3b0a38073ba538143904380438491ba51b19897a4719470949374a174917484737043)) = box27136_14_gram19_run0 := by decide +kernel

private def box27136_14_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram19_run0.bind (run row27136Orientation.signs 2 0xa1b5ba74))).map Grid.toRows)
private def box27136_14_gram19_run32 : Option (Grid 12) := box27136_14_gram19_run32Rows.map Grid.ofRows
private theorem box27136_14_gram19_run32_eq : (box27136_14_gram19_run0.bind (run row27136Orientation.signs 2 0xa1b5ba74)) = box27136_14_gram19_run32 := by decide +kernel

private theorem box27136_14_gram19_run : box27136_14_gram18_left.bind (run row27136Orientation.signs 34 0xa1b5ba74b783b4a0b740b0a9b084ba53a341b4a0b498b198b098a974a174a074b9a3b0a38073ba538143904380438491ba51b19897a4719470949374a174917484737043) = box27136_14_gram19_run32 :=
  run_from_eq row27136Orientation.signs 32 2 0xa1b5ba74b783b4a0b740b0a9b084ba53a341b4a0b498b198b098a974a174a074b9a3b0a38073ba538143904380438491ba51b19897a4719470949374a174917484737043 box27136_14_gram19_run0_eq (box27136_14_gram19_run32_eq)

def box27136_14_gram19 : Tree 12 := .close 34 0xa1b5ba74b783b4a0b740b0a9b084ba53a341b4a0b498b198b098a974a174a074b9a3b0a38073ba538143904380438491ba51b19897a4719470949374a174917484737043
private theorem box27136_14_gram19_checked : box27136_14_gram19.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box27136_14_gram19_run (by decide +kernel)

private def box27136_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram18_right.bind (run row27136Orientation.signs 9 0xb4a5b9a3ba5354a1ba51b19871a4a1749174))).map Grid.toRows)
private def box27136_14_gram20_run0 : Option (Grid 12) := box27136_14_gram20_run0Rows.map Grid.ofRows
private theorem box27136_14_gram20_run0_eq : (box27136_14_gram18_right.bind (run row27136Orientation.signs 9 0xb4a5b9a3ba5354a1ba51b19871a4a1749174)) = box27136_14_gram20_run0 := by decide +kernel

private theorem box27136_14_gram20_run : box27136_14_gram18_right.bind (run row27136Orientation.signs 9 0xb4a5b9a3ba5354a1ba51b19871a4a1749174) = box27136_14_gram20_run0 :=
  box27136_14_gram20_run0_eq

private def box27136_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram20_run0 0 0 3 7 (115504348320595) false).map Grid.toRows)
private def box27136_14_gram20_left : Option (Grid 12) := box27136_14_gram20_leftRows.map Grid.ofRows
private theorem box27136_14_gram20_left_eq : splitChild? row27136Orientation.signs box27136_14_gram20_run0 0 0 3 7 (115504348320595) false = box27136_14_gram20_left := by decide +kernel

private def box27136_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram20_run0 0 0 3 7 (115504348320595) true).map Grid.toRows)
private def box27136_14_gram20_right : Option (Grid 12) := box27136_14_gram20_rightRows.map Grid.ofRows
private theorem box27136_14_gram20_right_eq : splitChild? row27136Orientation.signs box27136_14_gram20_run0 0 0 3 7 (115504348320595) true = box27136_14_gram20_right := by decide +kernel

private def box27136_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram20_left.bind (run row27136Orientation.signs 24 0xb7a4ba74b4a0b740b0a9b498a97490748473b073b78197818471ba51b4a0b198b1a570a4a174a0748173b07371437043))).map Grid.toRows)
private def box27136_14_gram21_run0 : Option (Grid 12) := box27136_14_gram21_run0Rows.map Grid.ofRows
private theorem box27136_14_gram21_run0_eq : (box27136_14_gram20_left.bind (run row27136Orientation.signs 24 0xb7a4ba74b4a0b740b0a9b498a97490748473b073b78197818471ba51b4a0b198b1a570a4a174a0748173b07371437043)) = box27136_14_gram21_run0 := by decide +kernel

private theorem box27136_14_gram21_run : box27136_14_gram20_left.bind (run row27136Orientation.signs 24 0xb7a4ba74b4a0b740b0a9b498a97490748473b073b78197818471ba51b4a0b198b1a570a4a174a0748173b07371437043) = box27136_14_gram21_run0 :=
  box27136_14_gram21_run0_eq

def box27136_14_gram21 : Tree 12 := .close 24 0xb7a4ba74b4a0b740b0a9b498a97490748473b073b78197818471ba51b4a0b198b1a570a4a174a0748173b07371437043
private theorem box27136_14_gram21_checked : box27136_14_gram21.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box27136_14_gram21_run (by decide +kernel)

private def box27136_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram20_right.bind (run row27136Orientation.signs 4 0xb4838473b0737043))).map Grid.toRows)
private def box27136_14_gram22_run0 : Option (Grid 12) := box27136_14_gram22_run0Rows.map Grid.ofRows
private theorem box27136_14_gram22_run0_eq : (box27136_14_gram20_right.bind (run row27136Orientation.signs 4 0xb4838473b0737043)) = box27136_14_gram22_run0 := by decide +kernel

private theorem box27136_14_gram22_run : box27136_14_gram20_right.bind (run row27136Orientation.signs 4 0xb4838473b0737043) = box27136_14_gram22_run0 :=
  box27136_14_gram22_run0_eq

private def box27136_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram22_run0 0 0 4 7 (-77142305198427) false).map Grid.toRows)
private def box27136_14_gram22_left : Option (Grid 12) := box27136_14_gram22_leftRows.map Grid.ofRows
private theorem box27136_14_gram22_left_eq : splitChild? row27136Orientation.signs box27136_14_gram22_run0 0 0 4 7 (-77142305198427) false = box27136_14_gram22_left := by decide +kernel

private def box27136_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram22_run0 0 0 4 7 (-77142305198427) true).map Grid.toRows)
private def box27136_14_gram22_right : Option (Grid 12) := box27136_14_gram22_rightRows.map Grid.ofRows
private theorem box27136_14_gram22_right_eq : splitChild? row27136Orientation.signs box27136_14_gram22_run0 0 0 4 7 (-77142305198427) true = box27136_14_gram22_right := by decide +kernel

private def box27136_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram22_left.bind (run row27136Orientation.signs 31 0xb1a5ba74b4a0b740b0a9b498b198b084b783ba538491a341b4a0b084a974a1749174a074978381738073b4a0719470949374a0749074b483847371437043))).map Grid.toRows)
private def box27136_14_gram23_run0 : Option (Grid 12) := box27136_14_gram23_run0Rows.map Grid.ofRows
private theorem box27136_14_gram23_run0_eq : (box27136_14_gram22_left.bind (run row27136Orientation.signs 31 0xb1a5ba74b4a0b740b0a9b498b198b084b783ba538491a341b4a0b084a974a1749174a074978381738073b4a0719470949374a0749074b483847371437043)) = box27136_14_gram23_run0 := by decide +kernel

private theorem box27136_14_gram23_run : box27136_14_gram22_left.bind (run row27136Orientation.signs 31 0xb1a5ba74b4a0b740b0a9b498b198b084b783ba538491a341b4a0b084a974a1749174a074978381738073b4a0719470949374a0749074b483847371437043) = box27136_14_gram23_run0 :=
  box27136_14_gram23_run0_eq

def box27136_14_gram23 : Tree 12 := .close 31 0xb1a5ba74b4a0b740b0a9b498b198b084b783ba538491a341b4a0b084a974a1749174a074978381738073b4a0719470949374a0749074b483847371437043
private theorem box27136_14_gram23_checked : box27136_14_gram23.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram22_left = true :=
  Tree.checkToFrom_close_eq box27136_14_gram23_run (by decide +kernel)

private def box27136_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram22_right.bind (run row27136Orientation.signs 25 0xb7a4ba74b781ba51b4a0ba40b740b0a9b498b198b1a5b084a9748473817397818471b4a071a4a174a0748173807371437043))).map Grid.toRows)
private def box27136_14_gram24_run0 : Option (Grid 12) := box27136_14_gram24_run0Rows.map Grid.ofRows
private theorem box27136_14_gram24_run0_eq : (box27136_14_gram22_right.bind (run row27136Orientation.signs 25 0xb7a4ba74b781ba51b4a0ba40b740b0a9b498b198b1a5b084a9748473817397818471b4a071a4a174a0748173807371437043)) = box27136_14_gram24_run0 := by decide +kernel

private theorem box27136_14_gram24_run : box27136_14_gram22_right.bind (run row27136Orientation.signs 25 0xb7a4ba74b781ba51b4a0ba40b740b0a9b498b198b1a5b084a9748473817397818471b4a071a4a174a0748173807371437043) = box27136_14_gram24_run0 :=
  box27136_14_gram24_run0_eq

def box27136_14_gram24 : Tree 12 := .close 25 0xb7a4ba74b781ba51b4a0ba40b740b0a9b498b198b1a5b084a9748473817397818471b4a071a4a174a0748173807371437043
private theorem box27136_14_gram24_checked : box27136_14_gram24.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram22_right = true :=
  Tree.checkToFrom_close_eq box27136_14_gram24_run (by decide +kernel)

def box27136_14_gram22 : Tree 12 := .split 4 0xb4838473b0737043 4 7 (-77142305198427) box27136_14_gram23 box27136_14_gram24
private theorem box27136_14_gram22_checked : box27136_14_gram22.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram20_right = true :=
  Tree.checkToFrom_split_eq box27136_14_gram22_run box27136_14_gram22_left_eq box27136_14_gram22_right_eq box27136_14_gram23_checked box27136_14_gram24_checked

def box27136_14_gram20 : Tree 12 := .split 9 0xb4a5b9a3ba5354a1ba51b19871a4a1749174 3 7 (115504348320595) box27136_14_gram21 box27136_14_gram22
private theorem box27136_14_gram20_checked : box27136_14_gram20.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram18_right = true :=
  Tree.checkToFrom_split_eq box27136_14_gram20_run box27136_14_gram20_left_eq box27136_14_gram20_right_eq box27136_14_gram21_checked box27136_14_gram22_checked

def box27136_14_gram18 : Tree 12 := .split 4 0xb051b198b9739374 4 7 (-82516076636173) box27136_14_gram19 box27136_14_gram20
private theorem box27136_14_gram18_checked : box27136_14_gram18.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram14_right = true :=
  Tree.checkToFrom_split_eq box27136_14_gram18_run box27136_14_gram18_left_eq box27136_14_gram18_right_eq box27136_14_gram19_checked box27136_14_gram20_checked

def box27136_14_gram14 : Tree 12 := .split 7 0xa041b1a5a174904371a4a194a974 3 7 (109985226354600) box27136_14_gram15 box27136_14_gram18
private theorem box27136_14_gram14_checked : box27136_14_gram14.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box27136_14_gram14_run box27136_14_gram14_left_eq box27136_14_gram14_right_eq box27136_14_gram15_checked box27136_14_gram18_checked

def box27136_14_gram12 : Tree 12 := .split 0 0x0 4 7 (-93263619511665) box27136_14_gram13 box27136_14_gram14
private theorem box27136_14_gram12_checked : box27136_14_gram12.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box27136_14_gram12_run box27136_14_gram12_left_eq box27136_14_gram12_right_eq box27136_14_gram13_checked box27136_14_gram14_checked

def box27136_14_gram8 : Tree 12 := .split 3 0x719470949374 3 7 (98946982422611) box27136_14_gram9 box27136_14_gram12
theorem box27136_14_gram8_checked : box27136_14_gram8.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram7_left = true :=
  Tree.checkToFrom_split_eq box27136_14_gram8_run box27136_14_gram8_left_eq box27136_14_gram8_right_eq box27136_14_gram9_checked box27136_14_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
