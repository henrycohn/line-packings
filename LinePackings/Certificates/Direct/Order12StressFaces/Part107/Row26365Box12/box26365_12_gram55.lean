module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box12.Bounds

/-! # Gram checks for row 26365 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26365_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram54_left.bind (run row26365Orientation.signs 1 0xa297))).map Grid.toRows)
private def box26365_12_gram55_run0 : Option (Grid 12) := box26365_12_gram55_run0Rows.map Grid.ofRows
private theorem box26365_12_gram55_run0_eq : (box26365_12_gram54_left.bind (run row26365Orientation.signs 1 0xa297)) = box26365_12_gram55_run0 := by decide +kernel

private theorem box26365_12_gram55_run : box26365_12_gram54_left.bind (run row26365Orientation.signs 1 0xa297) = box26365_12_gram55_run0 :=
  box26365_12_gram55_run0_eq

private def box26365_12_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram55_run0 0 0 2 4 (-123152357067096) false).map Grid.toRows)
private def box26365_12_gram55_left : Option (Grid 12) := box26365_12_gram55_leftRows.map Grid.ofRows
private theorem box26365_12_gram55_left_eq : splitChild? row26365Orientation.signs box26365_12_gram55_run0 0 0 2 4 (-123152357067096) false = box26365_12_gram55_left := by decide +kernel

private def box26365_12_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram55_run0 0 0 2 4 (-123152357067096) true).map Grid.toRows)
private def box26365_12_gram55_right : Option (Grid 12) := box26365_12_gram55_rightRows.map Grid.ofRows
private theorem box26365_12_gram55_right_eq : splitChild? row26365Orientation.signs box26365_12_gram55_run0 0 0 2 4 (-123152357067096) true = box26365_12_gram55_right := by decide +kernel

private def box26365_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram55_left.bind (run row26365Orientation.signs 19 0x5321a1865293a8215321a297a165704265a1a951a2519041a186529374929132a82132402140))).map Grid.toRows)
private def box26365_12_gram56_run0 : Option (Grid 12) := box26365_12_gram56_run0Rows.map Grid.ofRows
private theorem box26365_12_gram56_run0_eq : (box26365_12_gram55_left.bind (run row26365Orientation.signs 19 0x5321a1865293a8215321a297a165704265a1a951a2519041a186529374929132a82132402140)) = box26365_12_gram56_run0 := by decide +kernel

private theorem box26365_12_gram56_run : box26365_12_gram55_left.bind (run row26365Orientation.signs 19 0x5321a1865293a8215321a297a165704265a1a951a2519041a186529374929132a82132402140) = box26365_12_gram56_run0 :=
  box26365_12_gram56_run0_eq

private def box26365_12_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram56_run0 0 0 2 9 (-151714803539834) false).map Grid.toRows)
private def box26365_12_gram56_left : Option (Grid 12) := box26365_12_gram56_leftRows.map Grid.ofRows
private theorem box26365_12_gram56_left_eq : splitChild? row26365Orientation.signs box26365_12_gram56_run0 0 0 2 9 (-151714803539834) false = box26365_12_gram56_left := by decide +kernel

private def box26365_12_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram56_run0 0 0 2 9 (-151714803539834) true).map Grid.toRows)
private def box26365_12_gram56_right : Option (Grid 12) := box26365_12_gram56_rightRows.map Grid.ofRows
private theorem box26365_12_gram56_right_eq : splitChild? row26365Orientation.signs box26365_12_gram56_run0 0 0 2 9 (-151714803539834) true = box26365_12_gram56_right := by decide +kernel

private def box26365_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram56_left.bind (run row26365Orientation.signs 1 0x9072))).map Grid.toRows)
private def box26365_12_gram57_run0 : Option (Grid 12) := box26365_12_gram57_run0Rows.map Grid.ofRows
private theorem box26365_12_gram57_run0_eq : (box26365_12_gram56_left.bind (run row26365Orientation.signs 1 0x9072)) = box26365_12_gram57_run0 := by decide +kernel

private theorem box26365_12_gram57_run : box26365_12_gram56_left.bind (run row26365Orientation.signs 1 0x9072) = box26365_12_gram57_run0 :=
  box26365_12_gram57_run0_eq

private def box26365_12_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram57_run0 0 0 2 4 (-131015488189820) false).map Grid.toRows)
private def box26365_12_gram57_left : Option (Grid 12) := box26365_12_gram57_leftRows.map Grid.ofRows
private theorem box26365_12_gram57_left_eq : splitChild? row26365Orientation.signs box26365_12_gram57_run0 0 0 2 4 (-131015488189820) false = box26365_12_gram57_left := by decide +kernel

private def box26365_12_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram57_run0 0 0 2 4 (-131015488189820) true).map Grid.toRows)
private def box26365_12_gram57_right : Option (Grid 12) := box26365_12_gram57_rightRows.map Grid.ofRows
private theorem box26365_12_gram57_right_eq : splitChild? row26365Orientation.signs box26365_12_gram57_run0 0 0 2 4 (-131015488189820) true = box26365_12_gram57_right := by decide +kernel

private def box26365_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram57_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_12_gram58_run0 : Option (Grid 12) := box26365_12_gram58_run0Rows.map Grid.ofRows
private theorem box26365_12_gram58_run0_eq : (box26365_12_gram57_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_12_gram58_run0 := by decide +kernel

private theorem box26365_12_gram58_run : box26365_12_gram57_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_12_gram58_run0 :=
  box26365_12_gram58_run0_eq

def box26365_12_gram58 : Tree 12 := .close 1 0x4120
private theorem box26365_12_gram58_checked : box26365_12_gram58.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram57_left = true :=
  Tree.checkToFrom_close_eq box26365_12_gram58_run (by decide +kernel)

private def box26365_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram57_right.bind (run row26365Orientation.signs 6 0x532191405293a25132402140))).map Grid.toRows)
private def box26365_12_gram59_run0 : Option (Grid 12) := box26365_12_gram59_run0Rows.map Grid.ofRows
private theorem box26365_12_gram59_run0_eq : (box26365_12_gram57_right.bind (run row26365Orientation.signs 6 0x532191405293a25132402140)) = box26365_12_gram59_run0 := by decide +kernel

private theorem box26365_12_gram59_run : box26365_12_gram57_right.bind (run row26365Orientation.signs 6 0x532191405293a25132402140) = box26365_12_gram59_run0 :=
  box26365_12_gram59_run0_eq

private def box26365_12_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram59_run0 0 0 2 9 (-157402378178715) false).map Grid.toRows)
private def box26365_12_gram59_left : Option (Grid 12) := box26365_12_gram59_leftRows.map Grid.ofRows
private theorem box26365_12_gram59_left_eq : splitChild? row26365Orientation.signs box26365_12_gram59_run0 0 0 2 9 (-157402378178715) false = box26365_12_gram59_left := by decide +kernel

private def box26365_12_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram59_run0 0 0 2 9 (-157402378178715) true).map Grid.toRows)
private def box26365_12_gram59_right : Option (Grid 12) := box26365_12_gram59_rightRows.map Grid.ofRows
private theorem box26365_12_gram59_right_eq : splitChild? row26365Orientation.signs box26365_12_gram59_run0 0 0 2 9 (-157402378178715) true = box26365_12_gram59_right := by decide +kernel

private def box26365_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram59_left.bind (run row26365Orientation.signs 32 0xb392b382b972b281934182b7b287b1a6a186b1a591a5a195619487b2b692b972a962b532b2818761a251532191407140a297b28782a6b1a67196a186b1a591a5a1656194219487b27092a962b53265a18761a2519041a821b3219140a297b28782a6b1a67196a186b1a591a5a1657194619487b2a962a742b53265a18761a2519041a821b3219140a297b28782a6b1a6a186b1a591a5a1656194529387b2a96265a19041a8215321a297b28791a5a16587b2a962a742b53265a18761a251a297b287a186a165619491a587b2a962a7428761a251a297b287a186719461945293a962a74265a18761a25153219140a297a186a1657194619452939072a74271427042a251a821652153219140a18661945293b69276927492907296429042))).map Grid.toRows)
private def box26365_12_gram60_run0 : Option (Grid 12) := box26365_12_gram60_run0Rows.map Grid.ofRows
private theorem box26365_12_gram60_run0_eq : (box26365_12_gram59_left.bind (run row26365Orientation.signs 32 0xb392b382b972b281934182b7b287b1a6a186b1a591a5a195619487b2b692b972a962b532b2818761a251532191407140a297b28782a6b1a67196a186b1a591a5a1656194219487b27092a962b53265a18761a2519041a821b3219140a297b28782a6b1a67196a186b1a591a5a1657194619487b2a962a742b53265a18761a2519041a821b3219140a297b28782a6b1a6a186b1a591a5a1656194529387b2a96265a19041a8215321a297b28791a5a16587b2a962a742b53265a18761a251a297b287a186a165619491a587b2a962a7428761a251a297b287a186719461945293a962a74265a18761a25153219140a297a186a1657194619452939072a74271427042a251a821652153219140a18661945293b69276927492907296429042)) = box26365_12_gram60_run0 := by decide +kernel

private def box26365_12_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram60_run0.bind (run row26365Orientation.signs 32 0xb392b382b972b281934182b7b287b1a6a186b1a591a5a195619487b2b692b972a962b532b2818761a251532191407140a297b28782a6b1a67196a186b1a591a5a1656194219487b27092a962b53265a18761a2519041a821b3219140a297b28782a6b1a67196a186b1a591a5a1657194619487b2a962a742b53265a18761a2519041a821b3219140a297b28782a6b1a6a186b1a591a5a1656194529387b2a96265a19041a8215321a297b28791a5a16587b2a962a742b53265a18761a251a297b287a186a165619491a587b2a962a7428761a251a297b287a18671946194))).map Grid.toRows)
private def box26365_12_gram60_run32 : Option (Grid 12) := box26365_12_gram60_run32Rows.map Grid.ofRows
private theorem box26365_12_gram60_run32_eq : (box26365_12_gram60_run0.bind (run row26365Orientation.signs 32 0xb392b382b972b281934182b7b287b1a6a186b1a591a5a195619487b2b692b972a962b532b2818761a251532191407140a297b28782a6b1a67196a186b1a591a5a1656194219487b27092a962b53265a18761a2519041a821b3219140a297b28782a6b1a67196a186b1a591a5a1657194619487b2a962a742b53265a18761a2519041a821b3219140a297b28782a6b1a6a186b1a591a5a1656194529387b2a96265a19041a8215321a297b28791a5a16587b2a962a742b53265a18761a251a297b287a186a165619491a587b2a962a7428761a251a297b287a18671946194)) = box26365_12_gram60_run32 := by decide +kernel

private def box26365_12_gram60_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram60_run32.bind (run row26365Orientation.signs 32 0xb392b382b972b281934182b7b287b1a6a186b1a591a5a195619487b2b692b972a962b532b2818761a251532191407140a297b28782a6b1a67196a186b1a591a5a1656194219487b27092a962b53265a18761a2519041a821b3219140a297b28782a6b1a67196a186b1a591a5a1657194619487b2a962a742b53265a18761a2519041a821b3219140a297b28782a6b1a6a186b1a591a5a1656194529387b2))).map Grid.toRows)
private def box26365_12_gram60_run64 : Option (Grid 12) := box26365_12_gram60_run64Rows.map Grid.ofRows
private theorem box26365_12_gram60_run64_eq : (box26365_12_gram60_run32.bind (run row26365Orientation.signs 32 0xb392b382b972b281934182b7b287b1a6a186b1a591a5a195619487b2b692b972a962b532b2818761a251532191407140a297b28782a6b1a67196a186b1a591a5a1656194219487b27092a962b53265a18761a2519041a821b3219140a297b28782a6b1a67196a186b1a591a5a1657194619487b2a962a742b53265a18761a2519041a821b3219140a297b28782a6b1a6a186b1a591a5a1656194529387b2)) = box26365_12_gram60_run64 := by decide +kernel

private def box26365_12_gram60_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram60_run64.bind (run row26365Orientation.signs 32 0xb392b382b972b281934182b7b287b1a6a186b1a591a5a195619487b2b692b972a962b532b2818761a251532191407140a297b28782a6b1a67196a186b1a591a5a1656194219487b27092a962b53265a18761a2519041a821b3219140a297))).map Grid.toRows)
private def box26365_12_gram60_run96 : Option (Grid 12) := box26365_12_gram60_run96Rows.map Grid.ofRows
private theorem box26365_12_gram60_run96_eq : (box26365_12_gram60_run64.bind (run row26365Orientation.signs 32 0xb392b382b972b281934182b7b287b1a6a186b1a591a5a195619487b2b692b972a962b532b2818761a251532191407140a297b28782a6b1a67196a186b1a591a5a1656194219487b27092a962b53265a18761a2519041a821b3219140a297)) = box26365_12_gram60_run96 := by decide +kernel

private def box26365_12_gram60_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram60_run96.bind (run row26365Orientation.signs 15 0xb392b382b972b281934182b7b287b1a6a186b1a591a5a195619487b2b692))).map Grid.toRows)
private def box26365_12_gram60_run128 : Option (Grid 12) := box26365_12_gram60_run128Rows.map Grid.ofRows
private theorem box26365_12_gram60_run128_eq : (box26365_12_gram60_run96.bind (run row26365Orientation.signs 15 0xb392b382b972b281934182b7b287b1a6a186b1a591a5a195619487b2b692)) = box26365_12_gram60_run128 := by decide +kernel

private theorem box26365_12_gram60_run : box26365_12_gram59_left.bind (run row26365Orientation.signs 143 0xb392b382b972b281934182b7b287b1a6a186b1a591a5a195619487b2b692b972a962b532b2818761a251532191407140a297b28782a6b1a67196a186b1a591a5a1656194219487b27092a962b53265a18761a2519041a821b3219140a297b28782a6b1a67196a186b1a591a5a1657194619487b2a962a742b53265a18761a2519041a821b3219140a297b28782a6b1a6a186b1a591a5a1656194529387b2a96265a19041a8215321a297b28791a5a16587b2a962a742b53265a18761a251a297b287a186a165619491a587b2a962a7428761a251a297b287a186719461945293a962a74265a18761a25153219140a297a186a1657194619452939072a74271427042a251a821652153219140a18661945293b69276927492907296429042) = box26365_12_gram60_run128 :=
  run_from_eq row26365Orientation.signs 32 111 0xb392b382b972b281934182b7b287b1a6a186b1a591a5a195619487b2b692b972a962b532b2818761a251532191407140a297b28782a6b1a67196a186b1a591a5a1656194219487b27092a962b53265a18761a2519041a821b3219140a297b28782a6b1a67196a186b1a591a5a1657194619487b2a962a742b53265a18761a2519041a821b3219140a297b28782a6b1a6a186b1a591a5a1656194529387b2a96265a19041a8215321a297b28791a5a16587b2a962a742b53265a18761a251a297b287a186a165619491a587b2a962a7428761a251a297b287a186719461945293a962a74265a18761a25153219140a297a186a1657194619452939072a74271427042a251a821652153219140a18661945293b69276927492907296429042 box26365_12_gram60_run0_eq (run_from_eq row26365Orientation.signs 32 79 0xb392b382b972b281934182b7b287b1a6a186b1a591a5a195619487b2b692b972a962b532b2818761a251532191407140a297b28782a6b1a67196a186b1a591a5a1656194219487b27092a962b53265a18761a2519041a821b3219140a297b28782a6b1a67196a186b1a591a5a1657194619487b2a962a742b53265a18761a2519041a821b3219140a297b28782a6b1a6a186b1a591a5a1656194529387b2a96265a19041a8215321a297b28791a5a16587b2a962a742b53265a18761a251a297b287a186a165619491a587b2a962a7428761a251a297b287a18671946194 box26365_12_gram60_run32_eq (run_from_eq row26365Orientation.signs 32 47 0xb392b382b972b281934182b7b287b1a6a186b1a591a5a195619487b2b692b972a962b532b2818761a251532191407140a297b28782a6b1a67196a186b1a591a5a1656194219487b27092a962b53265a18761a2519041a821b3219140a297b28782a6b1a67196a186b1a591a5a1657194619487b2a962a742b53265a18761a2519041a821b3219140a297b28782a6b1a6a186b1a591a5a1656194529387b2 box26365_12_gram60_run64_eq (run_from_eq row26365Orientation.signs 32 15 0xb392b382b972b281934182b7b287b1a6a186b1a591a5a195619487b2b692b972a962b532b2818761a251532191407140a297b28782a6b1a67196a186b1a591a5a1656194219487b27092a962b53265a18761a2519041a821b3219140a297 box26365_12_gram60_run96_eq (box26365_12_gram60_run128_eq))))

def box26365_12_gram60 : Tree 12 := .close 143 0xb392b382b972b281934182b7b287b1a6a186b1a591a5a195619487b2b692b972a962b532b2818761a251532191407140a297b28782a6b1a67196a186b1a591a5a1656194219487b27092a962b53265a18761a2519041a821b3219140a297b28782a6b1a67196a186b1a591a5a1657194619487b2a962a742b53265a18761a2519041a821b3219140a297b28782a6b1a6a186b1a591a5a1656194529387b2a96265a19041a8215321a297b28791a5a16587b2a962a742b53265a18761a251a297b287a186a165619491a587b2a962a7428761a251a297b287a186719461945293a962a74265a18761a25153219140a297a186a1657194619452939072a74271427042a251a821652153219140a18661945293b69276927492907296429042
private theorem box26365_12_gram60_checked : box26365_12_gram60.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram59_left = true :=
  Tree.checkToFrom_close_eq box26365_12_gram60_run (by decide +kernel)

private def box26365_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram59_right.bind (run row26365Orientation.signs 32 0x8231321082a681a6a296a19561942194a953a962a25193419140a297a18691a5a39561945293a9539072a962a7427042a251a821a32153219140a297a386a186639461945293749263929072a9629642))).map Grid.toRows)
private def box26365_12_gram61_run0 : Option (Grid 12) := box26365_12_gram61_run0Rows.map Grid.ofRows
private theorem box26365_12_gram61_run0_eq : (box26365_12_gram59_right.bind (run row26365Orientation.signs 32 0x8231321082a681a6a296a19561942194a953a962a25193419140a297a18691a5a39561945293a9539072a962a7427042a251a821a32153219140a297a386a186639461945293749263929072a9629642)) = box26365_12_gram61_run0 := by decide +kernel

private def box26365_12_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram61_run0.bind (run row26365Orientation.signs 8 0x8231321082a681a6a296a19561942194))).map Grid.toRows)
private def box26365_12_gram61_run32 : Option (Grid 12) := box26365_12_gram61_run32Rows.map Grid.ofRows
private theorem box26365_12_gram61_run32_eq : (box26365_12_gram61_run0.bind (run row26365Orientation.signs 8 0x8231321082a681a6a296a19561942194)) = box26365_12_gram61_run32 := by decide +kernel

private theorem box26365_12_gram61_run : box26365_12_gram59_right.bind (run row26365Orientation.signs 40 0x8231321082a681a6a296a19561942194a953a962a25193419140a297a18691a5a39561945293a9539072a962a7427042a251a821a32153219140a297a386a186639461945293749263929072a9629642) = box26365_12_gram61_run32 :=
  run_from_eq row26365Orientation.signs 32 8 0x8231321082a681a6a296a19561942194a953a962a25193419140a297a18691a5a39561945293a9539072a962a7427042a251a821a32153219140a297a386a186639461945293749263929072a9629642 box26365_12_gram61_run0_eq (box26365_12_gram61_run32_eq)

def box26365_12_gram61 : Tree 12 := .close 40 0x8231321082a681a6a296a19561942194a953a962a25193419140a297a18691a5a39561945293a9539072a962a7427042a251a821a32153219140a297a386a186639461945293749263929072a9629642
private theorem box26365_12_gram61_checked : box26365_12_gram61.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram59_right = true :=
  Tree.checkToFrom_close_eq box26365_12_gram61_run (by decide +kernel)

def box26365_12_gram59 : Tree 12 := .split 6 0x532191405293a25132402140 2 9 (-157402378178715) box26365_12_gram60 box26365_12_gram61
private theorem box26365_12_gram59_checked : box26365_12_gram59.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram57_right = true :=
  Tree.checkToFrom_split_eq box26365_12_gram59_run box26365_12_gram59_left_eq box26365_12_gram59_right_eq box26365_12_gram60_checked box26365_12_gram61_checked

def box26365_12_gram57 : Tree 12 := .split 1 0x9072 2 4 (-131015488189820) box26365_12_gram58 box26365_12_gram59
private theorem box26365_12_gram57_checked : box26365_12_gram57.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram56_left = true :=
  Tree.checkToFrom_split_eq box26365_12_gram57_run box26365_12_gram57_left_eq box26365_12_gram57_right_eq box26365_12_gram58_checked box26365_12_gram59_checked

private def box26365_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram56_right.bind (run row26365Orientation.signs 15 0xa297a953a962a321a297a953a251a3219140a38663945293639290729642))).map Grid.toRows)
private def box26365_12_gram62_run0 : Option (Grid 12) := box26365_12_gram62_run0Rows.map Grid.ofRows
private theorem box26365_12_gram62_run0_eq : (box26365_12_gram56_right.bind (run row26365Orientation.signs 15 0xa297a953a962a321a297a953a251a3219140a38663945293639290729642)) = box26365_12_gram62_run0 := by decide +kernel

private theorem box26365_12_gram62_run : box26365_12_gram56_right.bind (run row26365Orientation.signs 15 0xa297a953a962a321a297a953a251a3219140a38663945293639290729642) = box26365_12_gram62_run0 :=
  box26365_12_gram62_run0_eq

private def box26365_12_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram62_run0 0 0 2 4 (-131015488189820) false).map Grid.toRows)
private def box26365_12_gram62_left : Option (Grid 12) := box26365_12_gram62_leftRows.map Grid.ofRows
private theorem box26365_12_gram62_left_eq : splitChild? row26365Orientation.signs box26365_12_gram62_run0 0 0 2 4 (-131015488189820) false = box26365_12_gram62_left := by decide +kernel

private def box26365_12_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram62_run0 0 0 2 4 (-131015488189820) true).map Grid.toRows)
private def box26365_12_gram62_right : Option (Grid 12) := box26365_12_gram62_rightRows.map Grid.ofRows
private theorem box26365_12_gram62_right_eq : splitChild? row26365Orientation.signs box26365_12_gram62_run0 0 0 2 4 (-131015488189820) true = box26365_12_gram62_right := by decide +kernel

private def box26365_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram62_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_12_gram63_run0 : Option (Grid 12) := box26365_12_gram63_run0Rows.map Grid.ofRows
private theorem box26365_12_gram63_run0_eq : (box26365_12_gram62_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_12_gram63_run0 := by decide +kernel

private theorem box26365_12_gram63_run : box26365_12_gram62_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_12_gram63_run0 :=
  box26365_12_gram63_run0_eq

def box26365_12_gram63 : Tree 12 := .close 1 0x4120
private theorem box26365_12_gram63_checked : box26365_12_gram63.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram62_left = true :=
  Tree.checkToFrom_close_eq box26365_12_gram63_run (by decide +kernel)

private def box26365_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram62_right.bind (run row26365Orientation.signs 32 0x86a1a86181a6a186a1956194a962a2519140a297a18691a5619421945293a953a962a25190415321a297a386a18691a5639461945293a9536392a9629642a251a821a321532132402140))).map Grid.toRows)
private def box26365_12_gram64_run0 : Option (Grid 12) := box26365_12_gram64_run0Rows.map Grid.ofRows
private theorem box26365_12_gram64_run0_eq : (box26365_12_gram62_right.bind (run row26365Orientation.signs 32 0x86a1a86181a6a186a1956194a962a2519140a297a18691a5619421945293a953a962a25190415321a297a386a18691a5639461945293a9536392a9629642a251a821a321532132402140)) = box26365_12_gram64_run0 := by decide +kernel

private def box26365_12_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram64_run0.bind (run row26365Orientation.signs 5 0x86a1a86181a6a186a195))).map Grid.toRows)
private def box26365_12_gram64_run32 : Option (Grid 12) := box26365_12_gram64_run32Rows.map Grid.ofRows
private theorem box26365_12_gram64_run32_eq : (box26365_12_gram64_run0.bind (run row26365Orientation.signs 5 0x86a1a86181a6a186a195)) = box26365_12_gram64_run32 := by decide +kernel

private theorem box26365_12_gram64_run : box26365_12_gram62_right.bind (run row26365Orientation.signs 37 0x86a1a86181a6a186a1956194a962a2519140a297a18691a5619421945293a953a962a25190415321a297a386a18691a5639461945293a9536392a9629642a251a821a321532132402140) = box26365_12_gram64_run32 :=
  run_from_eq row26365Orientation.signs 32 5 0x86a1a86181a6a186a1956194a962a2519140a297a18691a5619421945293a953a962a25190415321a297a386a18691a5639461945293a9536392a9629642a251a821a321532132402140 box26365_12_gram64_run0_eq (box26365_12_gram64_run32_eq)

def box26365_12_gram64 : Tree 12 := .close 37 0x86a1a86181a6a186a1956194a962a2519140a297a18691a5619421945293a953a962a25190415321a297a386a18691a5639461945293a9536392a9629642a251a821a321532132402140
private theorem box26365_12_gram64_checked : box26365_12_gram64.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram62_right = true :=
  Tree.checkToFrom_close_eq box26365_12_gram64_run (by decide +kernel)

def box26365_12_gram62 : Tree 12 := .split 15 0xa297a953a962a321a297a953a251a3219140a38663945293639290729642 2 4 (-131015488189820) box26365_12_gram63 box26365_12_gram64
private theorem box26365_12_gram62_checked : box26365_12_gram62.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram56_right = true :=
  Tree.checkToFrom_split_eq box26365_12_gram62_run box26365_12_gram62_left_eq box26365_12_gram62_right_eq box26365_12_gram63_checked box26365_12_gram64_checked

def box26365_12_gram56 : Tree 12 := .split 19 0x5321a1865293a8215321a297a165704265a1a951a2519041a186529374929132a82132402140 2 9 (-151714803539834) box26365_12_gram57 box26365_12_gram62
private theorem box26365_12_gram56_checked : box26365_12_gram56.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram55_left = true :=
  Tree.checkToFrom_split_eq box26365_12_gram56_run box26365_12_gram56_left_eq box26365_12_gram56_right_eq box26365_12_gram57_checked box26365_12_gram62_checked

private theorem box26365_12_gram65_run : box26365_12_gram55_right.bind (run row26365Orientation.signs 0 0x0) = box26365_12_gram55_right :=
  run_from_zero row26365Orientation.signs 0 box26365_12_gram55_right

private def box26365_12_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram55_right 0 0 2 9 (-151714803539834) false).map Grid.toRows)
private def box26365_12_gram65_left : Option (Grid 12) := box26365_12_gram65_leftRows.map Grid.ofRows
private theorem box26365_12_gram65_left_eq : splitChild? row26365Orientation.signs box26365_12_gram55_right 0 0 2 9 (-151714803539834) false = box26365_12_gram65_left := by decide +kernel

private def box26365_12_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram55_right 0 0 2 9 (-151714803539834) true).map Grid.toRows)
private def box26365_12_gram65_right : Option (Grid 12) := box26365_12_gram65_rightRows.map Grid.ofRows
private theorem box26365_12_gram65_right_eq : splitChild? row26365Orientation.signs box26365_12_gram55_right 0 0 2 9 (-151714803539834) true = box26365_12_gram65_right := by decide +kernel

private def box26365_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram65_left.bind (run row26365Orientation.signs 8 0xa261a18690727042a8216340a2977492))).map Grid.toRows)
private def box26365_12_gram66_run0 : Option (Grid 12) := box26365_12_gram66_run0Rows.map Grid.ofRows
private theorem box26365_12_gram66_run0_eq : (box26365_12_gram65_left.bind (run row26365Orientation.signs 8 0xa261a18690727042a8216340a2977492)) = box26365_12_gram66_run0 := by decide +kernel

private theorem box26365_12_gram66_run : box26365_12_gram65_left.bind (run row26365Orientation.signs 8 0xa261a18690727042a8216340a2977492) = box26365_12_gram66_run0 :=
  box26365_12_gram66_run0_eq

private def box26365_12_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram66_run0 0 0 2 4 (-115289225944372) false).map Grid.toRows)
private def box26365_12_gram66_left : Option (Grid 12) := box26365_12_gram66_leftRows.map Grid.ofRows
private theorem box26365_12_gram66_left_eq : splitChild? row26365Orientation.signs box26365_12_gram66_run0 0 0 2 4 (-115289225944372) false = box26365_12_gram66_left := by decide +kernel

private def box26365_12_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram66_run0 0 0 2 4 (-115289225944372) true).map Grid.toRows)
private def box26365_12_gram66_right : Option (Grid 12) := box26365_12_gram66_rightRows.map Grid.ofRows
private theorem box26365_12_gram66_right_eq : splitChild? row26365Orientation.signs box26365_12_gram66_run0 0 0 2 4 (-115289225944372) true = box26365_12_gram66_right := by decide +kernel

private def box26365_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram66_left.bind (run row26365Orientation.signs 9 0x9041a8219130a2979072a742704232402140))).map Grid.toRows)
private def box26365_12_gram67_run0 : Option (Grid 12) := box26365_12_gram67_run0Rows.map Grid.ofRows
private theorem box26365_12_gram67_run0_eq : (box26365_12_gram66_left.bind (run row26365Orientation.signs 9 0x9041a8219130a2979072a742704232402140)) = box26365_12_gram67_run0 := by decide +kernel

private theorem box26365_12_gram67_run : box26365_12_gram66_left.bind (run row26365Orientation.signs 9 0x9041a8219130a2979072a742704232402140) = box26365_12_gram67_run0 :=
  box26365_12_gram67_run0_eq

private def box26365_12_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram67_run0 0 0 2 9 (-157402378178715) false).map Grid.toRows)
private def box26365_12_gram67_left : Option (Grid 12) := box26365_12_gram67_leftRows.map Grid.ofRows
private theorem box26365_12_gram67_left_eq : splitChild? row26365Orientation.signs box26365_12_gram67_run0 0 0 2 9 (-157402378178715) false = box26365_12_gram67_left := by decide +kernel

private def box26365_12_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram67_run0 0 0 2 9 (-157402378178715) true).map Grid.toRows)
private def box26365_12_gram67_right : Option (Grid 12) := box26365_12_gram67_rightRows.map Grid.ofRows
private theorem box26365_12_gram67_right_eq : splitChild? row26365Orientation.signs box26365_12_gram67_run0 0 0 2 9 (-157402378178715) true = box26365_12_gram67_right := by decide +kernel

private def box26365_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram67_left.bind (run row26365Orientation.signs 2 0x52939072))).map Grid.toRows)
private def box26365_12_gram68_run0 : Option (Grid 12) := box26365_12_gram68_run0Rows.map Grid.ofRows
private theorem box26365_12_gram68_run0_eq : (box26365_12_gram67_left.bind (run row26365Orientation.signs 2 0x52939072)) = box26365_12_gram68_run0 := by decide +kernel

private theorem box26365_12_gram68_run : box26365_12_gram67_left.bind (run row26365Orientation.signs 2 0x52939072) = box26365_12_gram68_run0 :=
  box26365_12_gram68_run0_eq

private def box26365_12_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram68_run0 0 0 2 4 (-119220791505734) false).map Grid.toRows)
private def box26365_12_gram68_left : Option (Grid 12) := box26365_12_gram68_leftRows.map Grid.ofRows
private theorem box26365_12_gram68_left_eq : splitChild? row26365Orientation.signs box26365_12_gram68_run0 0 0 2 4 (-119220791505734) false = box26365_12_gram68_left := by decide +kernel

private def box26365_12_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram68_run0 0 0 2 4 (-119220791505734) true).map Grid.toRows)
private def box26365_12_gram68_right : Option (Grid 12) := box26365_12_gram68_rightRows.map Grid.ofRows
private theorem box26365_12_gram68_right_eq : splitChild? row26365Orientation.signs box26365_12_gram68_run0 0 0 2 4 (-119220791505734) true = box26365_12_gram68_right := by decide +kernel

private def box26365_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram68_left.bind (run row26365Orientation.signs 32 0xb972b962b681b281b297b1a5a165b692b582b932b532853265a1b321532185ba82b7b287b1a5a165529387b2b382b53265a18761a821532182b7b287b1a6a186a165617465a18761714071946194876452937642714270429140749296428432532132402140))).map Grid.toRows)
private def box26365_12_gram69_run0 : Option (Grid 12) := box26365_12_gram69_run0Rows.map Grid.ofRows
private theorem box26365_12_gram69_run0_eq : (box26365_12_gram68_left.bind (run row26365Orientation.signs 32 0xb972b962b681b281b297b1a5a165b692b582b932b532853265a1b321532185ba82b7b287b1a5a165529387b2b382b53265a18761a821532182b7b287b1a6a186a165617465a18761714071946194876452937642714270429140749296428432532132402140)) = box26365_12_gram69_run0 := by decide +kernel

private def box26365_12_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram69_run0.bind (run row26365Orientation.signs 19 0xb972b962b681b281b297b1a5a165b692b582b932b532853265a1b321532185ba82b7b287b1a5))).map Grid.toRows)
private def box26365_12_gram69_run32 : Option (Grid 12) := box26365_12_gram69_run32Rows.map Grid.ofRows
private theorem box26365_12_gram69_run32_eq : (box26365_12_gram69_run0.bind (run row26365Orientation.signs 19 0xb972b962b681b281b297b1a5a165b692b582b932b532853265a1b321532185ba82b7b287b1a5)) = box26365_12_gram69_run32 := by decide +kernel

private theorem box26365_12_gram69_run : box26365_12_gram68_left.bind (run row26365Orientation.signs 51 0xb972b962b681b281b297b1a5a165b692b582b932b532853265a1b321532185ba82b7b287b1a5a165529387b2b382b53265a18761a821532182b7b287b1a6a186a165617465a18761714071946194876452937642714270429140749296428432532132402140) = box26365_12_gram69_run32 :=
  run_from_eq row26365Orientation.signs 32 19 0xb972b962b681b281b297b1a5a165b692b582b932b532853265a1b321532185ba82b7b287b1a5a165529387b2b382b53265a18761a821532182b7b287b1a6a186a165617465a18761714071946194876452937642714270429140749296428432532132402140 box26365_12_gram69_run0_eq (box26365_12_gram69_run32_eq)

def box26365_12_gram69 : Tree 12 := .close 51 0xb972b962b681b281b297b1a5a165b692b582b932b532853265a1b321532185ba82b7b287b1a5a165529387b2b382b53265a18761a821532182b7b287b1a6a186a165617465a18761714071946194876452937642714270429140749296428432532132402140
private theorem box26365_12_gram69_checked : box26365_12_gram69.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram68_left = true :=
  Tree.checkToFrom_close_eq box26365_12_gram69_run (by decide +kernel)

private def box26365_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram68_right.bind (run row26365Orientation.signs 10 0x61a56593532193406340a1866394609496429042))).map Grid.toRows)
private def box26365_12_gram70_run0 : Option (Grid 12) := box26365_12_gram70_run0Rows.map Grid.ofRows
private theorem box26365_12_gram70_run0_eq : (box26365_12_gram68_right.bind (run row26365Orientation.signs 10 0x61a56593532193406340a1866394609496429042)) = box26365_12_gram70_run0 := by decide +kernel

private theorem box26365_12_gram70_run : box26365_12_gram68_right.bind (run row26365Orientation.signs 10 0x61a56593532193406340a1866394609496429042) = box26365_12_gram70_run0 :=
  box26365_12_gram70_run0_eq

def box26365_12_gram70 : Tree 12 := .close 10 0x61a56593532193406340a1866394609496429042
private theorem box26365_12_gram70_checked : box26365_12_gram70.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram68_right = true :=
  Tree.checkToFrom_close_eq box26365_12_gram70_run (by decide +kernel)

def box26365_12_gram68 : Tree 12 := .split 2 0x52939072 2 4 (-119220791505734) box26365_12_gram69 box26365_12_gram70
private theorem box26365_12_gram68_checked : box26365_12_gram68.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram67_left = true :=
  Tree.checkToFrom_split_eq box26365_12_gram68_run box26365_12_gram68_left_eq box26365_12_gram68_right_eq box26365_12_gram69_checked box26365_12_gram70_checked

private def box26365_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram67_right.bind (run row26365Orientation.signs 30 0xa2975293a953a3215321a165529365a15321a297a165529365a15321a1655293a74265a1a2615321a1866194a9519140a38663945293639290729642))).map Grid.toRows)
private def box26365_12_gram71_run0 : Option (Grid 12) := box26365_12_gram71_run0Rows.map Grid.ofRows
private theorem box26365_12_gram71_run0_eq : (box26365_12_gram67_right.bind (run row26365Orientation.signs 30 0xa2975293a953a3215321a165529365a15321a297a165529365a15321a1655293a74265a1a2615321a1866194a9519140a38663945293639290729642)) = box26365_12_gram71_run0 := by decide +kernel

private theorem box26365_12_gram71_run : box26365_12_gram67_right.bind (run row26365Orientation.signs 30 0xa2975293a953a3215321a165529365a15321a297a165529365a15321a1655293a74265a1a2615321a1866194a9519140a38663945293639290729642) = box26365_12_gram71_run0 :=
  box26365_12_gram71_run0_eq

private def box26365_12_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram71_run0 0 0 2 4 (-119220791505734) false).map Grid.toRows)
private def box26365_12_gram71_left : Option (Grid 12) := box26365_12_gram71_leftRows.map Grid.ofRows
private theorem box26365_12_gram71_left_eq : splitChild? row26365Orientation.signs box26365_12_gram71_run0 0 0 2 4 (-119220791505734) false = box26365_12_gram71_left := by decide +kernel

private def box26365_12_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram71_run0 0 0 2 4 (-119220791505734) true).map Grid.toRows)
private def box26365_12_gram71_right : Option (Grid 12) := box26365_12_gram71_rightRows.map Grid.ofRows
private theorem box26365_12_gram71_right_eq : splitChild? row26365Orientation.signs box26365_12_gram71_run0 0 0 2 4 (-119220791505734) true = box26365_12_gram71_right := by decide +kernel

private def box26365_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram71_left.bind (run row26365Orientation.signs 32 0x80318021214082a681a6a296a19561942194a962a951a2519140a297a18691a5a19561945293a953a962a25190415321a297a386a18691a5639461945293a9536392a962a7429642a251a321532132402140))).map Grid.toRows)
private def box26365_12_gram72_run0 : Option (Grid 12) := box26365_12_gram72_run0Rows.map Grid.ofRows
private theorem box26365_12_gram72_run0_eq : (box26365_12_gram71_left.bind (run row26365Orientation.signs 32 0x80318021214082a681a6a296a19561942194a962a951a2519140a297a18691a5a19561945293a953a962a25190415321a297a386a18691a5639461945293a9536392a962a7429642a251a321532132402140)) = box26365_12_gram72_run0 := by decide +kernel

private def box26365_12_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram72_run0.bind (run row26365Orientation.signs 9 0x80318021214082a681a6a296a19561942194))).map Grid.toRows)
private def box26365_12_gram72_run32 : Option (Grid 12) := box26365_12_gram72_run32Rows.map Grid.ofRows
private theorem box26365_12_gram72_run32_eq : (box26365_12_gram72_run0.bind (run row26365Orientation.signs 9 0x80318021214082a681a6a296a19561942194)) = box26365_12_gram72_run32 := by decide +kernel

private theorem box26365_12_gram72_run : box26365_12_gram71_left.bind (run row26365Orientation.signs 41 0x80318021214082a681a6a296a19561942194a962a951a2519140a297a18691a5a19561945293a953a962a25190415321a297a386a18691a5639461945293a9536392a962a7429642a251a321532132402140) = box26365_12_gram72_run32 :=
  run_from_eq row26365Orientation.signs 32 9 0x80318021214082a681a6a296a19561942194a962a951a2519140a297a18691a5a19561945293a953a962a25190415321a297a386a18691a5639461945293a9536392a962a7429642a251a321532132402140 box26365_12_gram72_run0_eq (box26365_12_gram72_run32_eq)

def box26365_12_gram72 : Tree 12 := .close 41 0x80318021214082a681a6a296a19561942194a962a951a2519140a297a18691a5a19561945293a953a962a25190415321a297a386a18691a5639461945293a9536392a962a7429642a251a321532132402140
private theorem box26365_12_gram72_checked : box26365_12_gram72.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram71_left = true :=
  Tree.checkToFrom_close_eq box26365_12_gram72_run (by decide +kernel)

private def box26365_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram71_right.bind (run row26365Orientation.signs 15 0xa165659365a153212160934063406140a186639461946094964290426042))).map Grid.toRows)
private def box26365_12_gram73_run0 : Option (Grid 12) := box26365_12_gram73_run0Rows.map Grid.ofRows
private theorem box26365_12_gram73_run0_eq : (box26365_12_gram71_right.bind (run row26365Orientation.signs 15 0xa165659365a153212160934063406140a186639461946094964290426042)) = box26365_12_gram73_run0 := by decide +kernel

private theorem box26365_12_gram73_run : box26365_12_gram71_right.bind (run row26365Orientation.signs 15 0xa165659365a153212160934063406140a186639461946094964290426042) = box26365_12_gram73_run0 :=
  box26365_12_gram73_run0_eq

def box26365_12_gram73 : Tree 12 := .close 15 0xa165659365a153212160934063406140a186639461946094964290426042
private theorem box26365_12_gram73_checked : box26365_12_gram73.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram71_right = true :=
  Tree.checkToFrom_close_eq box26365_12_gram73_run (by decide +kernel)

def box26365_12_gram71 : Tree 12 := .split 30 0xa2975293a953a3215321a165529365a15321a297a165529365a15321a1655293a74265a1a2615321a1866194a9519140a38663945293639290729642 2 4 (-119220791505734) box26365_12_gram72 box26365_12_gram73
private theorem box26365_12_gram71_checked : box26365_12_gram71.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram67_right = true :=
  Tree.checkToFrom_split_eq box26365_12_gram71_run box26365_12_gram71_left_eq box26365_12_gram71_right_eq box26365_12_gram72_checked box26365_12_gram73_checked

def box26365_12_gram67 : Tree 12 := .split 9 0x9041a8219130a2979072a742704232402140 2 9 (-157402378178715) box26365_12_gram68 box26365_12_gram71
private theorem box26365_12_gram67_checked : box26365_12_gram67.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram66_left = true :=
  Tree.checkToFrom_split_eq box26365_12_gram67_run box26365_12_gram67_left_eq box26365_12_gram67_right_eq box26365_12_gram68_checked box26365_12_gram71_checked

private def box26365_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram66_right.bind (run row26365Orientation.signs 28 0x91a4a462a15252a1a261a951a2512140a186a1656194219465935293a82132909340634091409130a297a165639460946593a74296429042))).map Grid.toRows)
private def box26365_12_gram74_run0 : Option (Grid 12) := box26365_12_gram74_run0Rows.map Grid.ofRows
private theorem box26365_12_gram74_run0_eq : (box26365_12_gram66_right.bind (run row26365Orientation.signs 28 0x91a4a462a15252a1a261a951a2512140a186a1656194219465935293a82132909340634091409130a297a165639460946593a74296429042)) = box26365_12_gram74_run0 := by decide +kernel

private theorem box26365_12_gram74_run : box26365_12_gram66_right.bind (run row26365Orientation.signs 28 0x91a4a462a15252a1a261a951a2512140a186a1656194219465935293a82132909340634091409130a297a165639460946593a74296429042) = box26365_12_gram74_run0 :=
  box26365_12_gram74_run0_eq

def box26365_12_gram74 : Tree 12 := .close 28 0x91a4a462a15252a1a261a951a2512140a186a1656194219465935293a82132909340634091409130a297a165639460946593a74296429042
private theorem box26365_12_gram74_checked : box26365_12_gram74.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram66_right = true :=
  Tree.checkToFrom_close_eq box26365_12_gram74_run (by decide +kernel)

def box26365_12_gram66 : Tree 12 := .split 8 0xa261a18690727042a8216340a2977492 2 4 (-115289225944372) box26365_12_gram67 box26365_12_gram74
private theorem box26365_12_gram66_checked : box26365_12_gram66.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram65_left = true :=
  Tree.checkToFrom_split_eq box26365_12_gram66_run box26365_12_gram66_left_eq box26365_12_gram66_right_eq box26365_12_gram67_checked box26365_12_gram74_checked

private def box26365_12_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram65_right.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_12_gram75_run0 : Option (Grid 12) := box26365_12_gram75_run0Rows.map Grid.ofRows
private theorem box26365_12_gram75_run0_eq : (box26365_12_gram65_right.bind (run row26365Orientation.signs 1 0x7492)) = box26365_12_gram75_run0 := by decide +kernel

private theorem box26365_12_gram75_run : box26365_12_gram65_right.bind (run row26365Orientation.signs 1 0x7492) = box26365_12_gram75_run0 :=
  box26365_12_gram75_run0_eq

private def box26365_12_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram75_run0 0 0 2 4 (-115289225944372) false).map Grid.toRows)
private def box26365_12_gram75_left : Option (Grid 12) := box26365_12_gram75_leftRows.map Grid.ofRows
private theorem box26365_12_gram75_left_eq : splitChild? row26365Orientation.signs box26365_12_gram75_run0 0 0 2 4 (-115289225944372) false = box26365_12_gram75_left := by decide +kernel

private def box26365_12_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram75_run0 0 0 2 4 (-115289225944372) true).map Grid.toRows)
private def box26365_12_gram75_right : Option (Grid 12) := box26365_12_gram75_rightRows.map Grid.ofRows
private theorem box26365_12_gram75_right_eq : splitChild? row26365Orientation.signs box26365_12_gram75_run0 0 0 2 4 (-115289225944372) true = box26365_12_gram75_right := by decide +kernel

private def box26365_12_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram75_left.bind (run row26365Orientation.signs 25 0xa8215321a297a165529365a1a951a251a1866194a821532191409130a297a165659352939072a96296427042a26132402140))).map Grid.toRows)
private def box26365_12_gram76_run0 : Option (Grid 12) := box26365_12_gram76_run0Rows.map Grid.ofRows
private theorem box26365_12_gram76_run0_eq : (box26365_12_gram75_left.bind (run row26365Orientation.signs 25 0xa8215321a297a165529365a1a951a251a1866194a821532191409130a297a165659352939072a96296427042a26132402140)) = box26365_12_gram76_run0 := by decide +kernel

private theorem box26365_12_gram76_run : box26365_12_gram75_left.bind (run row26365Orientation.signs 25 0xa8215321a297a165529365a1a951a251a1866194a821532191409130a297a165659352939072a96296427042a26132402140) = box26365_12_gram76_run0 :=
  box26365_12_gram76_run0_eq

private def box26365_12_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram76_run0 0 0 2 9 (-146027228900953) false).map Grid.toRows)
private def box26365_12_gram76_left : Option (Grid 12) := box26365_12_gram76_leftRows.map Grid.ofRows
private theorem box26365_12_gram76_left_eq : splitChild? row26365Orientation.signs box26365_12_gram76_run0 0 0 2 9 (-146027228900953) false = box26365_12_gram76_left := by decide +kernel

private def box26365_12_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram76_run0 0 0 2 9 (-146027228900953) true).map Grid.toRows)
private def box26365_12_gram76_right : Option (Grid 12) := box26365_12_gram76_rightRows.map Grid.ofRows
private theorem box26365_12_gram76_right_eq : splitChild? row26365Orientation.signs box26365_12_gram76_run0 0 0 2 9 (-146027228900953) true = box26365_12_gram76_right := by decide +kernel

private def box26365_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram76_left.bind (run row26365Orientation.signs 13 0xa251a1866194529353219140a297a38663945293639290729642))).map Grid.toRows)
private def box26365_12_gram77_run0 : Option (Grid 12) := box26365_12_gram77_run0Rows.map Grid.ofRows
private theorem box26365_12_gram77_run0_eq : (box26365_12_gram76_left.bind (run row26365Orientation.signs 13 0xa251a1866194529353219140a297a38663945293639290729642)) = box26365_12_gram77_run0 := by decide +kernel

private theorem box26365_12_gram77_run : box26365_12_gram76_left.bind (run row26365Orientation.signs 13 0xa251a1866194529353219140a297a38663945293639290729642) = box26365_12_gram77_run0 :=
  box26365_12_gram77_run0_eq

private def box26365_12_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram77_run0 0 0 2 4 (-119220791505734) false).map Grid.toRows)
private def box26365_12_gram77_left : Option (Grid 12) := box26365_12_gram77_leftRows.map Grid.ofRows
private theorem box26365_12_gram77_left_eq : splitChild? row26365Orientation.signs box26365_12_gram77_run0 0 0 2 4 (-119220791505734) false = box26365_12_gram77_left := by decide +kernel

private def box26365_12_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram77_run0 0 0 2 4 (-119220791505734) true).map Grid.toRows)
private def box26365_12_gram77_right : Option (Grid 12) := box26365_12_gram77_rightRows.map Grid.ofRows
private theorem box26365_12_gram77_right_eq : splitChild? row26365Orientation.signs box26365_12_gram77_run0 0 0 2 4 (-119220791505734) true = box26365_12_gram77_right := by decide +kernel

private def box26365_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram77_left.bind (run row26365Orientation.signs 18 0xa186a1956194a962a251a297a18691a561945293a953a9629642a251a321532132402140))).map Grid.toRows)
private def box26365_12_gram78_run0 : Option (Grid 12) := box26365_12_gram78_run0Rows.map Grid.ofRows
private theorem box26365_12_gram78_run0_eq : (box26365_12_gram77_left.bind (run row26365Orientation.signs 18 0xa186a1956194a962a251a297a18691a561945293a953a9629642a251a321532132402140)) = box26365_12_gram78_run0 := by decide +kernel

private theorem box26365_12_gram78_run : box26365_12_gram77_left.bind (run row26365Orientation.signs 18 0xa186a1956194a962a251a297a18691a561945293a953a9629642a251a321532132402140) = box26365_12_gram78_run0 :=
  box26365_12_gram78_run0_eq

def box26365_12_gram78 : Tree 12 := .close 18 0xa186a1956194a962a251a297a18691a561945293a953a9629642a251a321532132402140
private theorem box26365_12_gram78_checked : box26365_12_gram78.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram77_left = true :=
  Tree.checkToFrom_close_eq box26365_12_gram78_run (by decide +kernel)

private def box26365_12_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram77_right.bind (run row26365Orientation.signs 7 0x209770929042904191a5a9629642))).map Grid.toRows)
private def box26365_12_gram79_run0 : Option (Grid 12) := box26365_12_gram79_run0Rows.map Grid.ofRows
private theorem box26365_12_gram79_run0_eq : (box26365_12_gram77_right.bind (run row26365Orientation.signs 7 0x209770929042904191a5a9629642)) = box26365_12_gram79_run0 := by decide +kernel

private theorem box26365_12_gram79_run : box26365_12_gram77_right.bind (run row26365Orientation.signs 7 0x209770929042904191a5a9629642) = box26365_12_gram79_run0 :=
  box26365_12_gram79_run0_eq

def box26365_12_gram79 : Tree 12 := .close 7 0x209770929042904191a5a9629642
private theorem box26365_12_gram79_checked : box26365_12_gram79.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram77_right = true :=
  Tree.checkToFrom_close_eq box26365_12_gram79_run (by decide +kernel)

def box26365_12_gram77 : Tree 12 := .split 13 0xa251a1866194529353219140a297a38663945293639290729642 2 4 (-119220791505734) box26365_12_gram78 box26365_12_gram79
private theorem box26365_12_gram77_checked : box26365_12_gram77.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram76_left = true :=
  Tree.checkToFrom_split_eq box26365_12_gram77_run box26365_12_gram77_left_eq box26365_12_gram77_right_eq box26365_12_gram78_checked box26365_12_gram79_checked

private def box26365_12_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram76_right.bind (run row26365Orientation.signs 31 0xa195a962a2519140a297a186619421945293a9629042a951a25190415321a297a18691a5a1956194a962a951a2519140a297a18661942194529390729642))).map Grid.toRows)
private def box26365_12_gram80_run0 : Option (Grid 12) := box26365_12_gram80_run0Rows.map Grid.ofRows
private theorem box26365_12_gram80_run0_eq : (box26365_12_gram76_right.bind (run row26365Orientation.signs 31 0xa195a962a2519140a297a186619421945293a9629042a951a25190415321a297a18691a5a1956194a962a951a2519140a297a18661942194529390729642)) = box26365_12_gram80_run0 := by decide +kernel

private theorem box26365_12_gram80_run : box26365_12_gram76_right.bind (run row26365Orientation.signs 31 0xa195a962a2519140a297a186619421945293a9629042a951a25190415321a297a18691a5a1956194a962a951a2519140a297a18661942194529390729642) = box26365_12_gram80_run0 :=
  box26365_12_gram80_run0_eq

def box26365_12_gram80 : Tree 12 := .close 31 0xa195a962a2519140a297a186619421945293a9629042a951a25190415321a297a18691a5a1956194a962a951a2519140a297a18661942194529390729642
private theorem box26365_12_gram80_checked : box26365_12_gram80.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram76_right = true :=
  Tree.checkToFrom_close_eq box26365_12_gram80_run (by decide +kernel)

def box26365_12_gram76 : Tree 12 := .split 25 0xa8215321a297a165529365a1a951a251a1866194a821532191409130a297a165659352939072a96296427042a26132402140 2 9 (-146027228900953) box26365_12_gram77 box26365_12_gram80
private theorem box26365_12_gram76_checked : box26365_12_gram76.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram75_left = true :=
  Tree.checkToFrom_split_eq box26365_12_gram76_run box26365_12_gram76_left_eq box26365_12_gram76_right_eq box26365_12_gram77_checked box26365_12_gram80_checked

private def box26365_12_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram75_right.bind (run row26365Orientation.signs 32 0xa297a186a16565a1a951a821a297a186a16565a1a261a951a821a297a186a16565a1a261a951a821a186a165619465a1a2619140a186619490729041a82191409130a297a165659370929072a962704290416340913063946094a2647492907296427042))).map Grid.toRows)
private def box26365_12_gram81_run0 : Option (Grid 12) := box26365_12_gram81_run0Rows.map Grid.ofRows
private theorem box26365_12_gram81_run0_eq : (box26365_12_gram75_right.bind (run row26365Orientation.signs 32 0xa297a186a16565a1a951a821a297a186a16565a1a261a951a821a297a186a16565a1a261a951a821a186a165619465a1a2619140a186619490729041a82191409130a297a165659370929072a962704290416340913063946094a2647492907296427042)) = box26365_12_gram81_run0 := by decide +kernel

private def box26365_12_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram81_run0.bind (run row26365Orientation.signs 18 0xa297a186a16565a1a951a821a297a186a16565a1a261a951a821a297a186a16565a1a261))).map Grid.toRows)
private def box26365_12_gram81_run32 : Option (Grid 12) := box26365_12_gram81_run32Rows.map Grid.ofRows
private theorem box26365_12_gram81_run32_eq : (box26365_12_gram81_run0.bind (run row26365Orientation.signs 18 0xa297a186a16565a1a951a821a297a186a16565a1a261a951a821a297a186a16565a1a261)) = box26365_12_gram81_run32 := by decide +kernel

private theorem box26365_12_gram81_run : box26365_12_gram75_right.bind (run row26365Orientation.signs 50 0xa297a186a16565a1a951a821a297a186a16565a1a261a951a821a297a186a16565a1a261a951a821a186a165619465a1a2619140a186619490729041a82191409130a297a165659370929072a962704290416340913063946094a2647492907296427042) = box26365_12_gram81_run32 :=
  run_from_eq row26365Orientation.signs 32 18 0xa297a186a16565a1a951a821a297a186a16565a1a261a951a821a297a186a16565a1a261a951a821a186a165619465a1a2619140a186619490729041a82191409130a297a165659370929072a962704290416340913063946094a2647492907296427042 box26365_12_gram81_run0_eq (box26365_12_gram81_run32_eq)

private def box26365_12_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram81_run32 0 0 2 9 (-146027228900953) false).map Grid.toRows)
private def box26365_12_gram81_left : Option (Grid 12) := box26365_12_gram81_leftRows.map Grid.ofRows
private theorem box26365_12_gram81_left_eq : splitChild? row26365Orientation.signs box26365_12_gram81_run32 0 0 2 9 (-146027228900953) false = box26365_12_gram81_left := by decide +kernel

private def box26365_12_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram81_run32 0 0 2 9 (-146027228900953) true).map Grid.toRows)
private def box26365_12_gram81_right : Option (Grid 12) := box26365_12_gram81_rightRows.map Grid.ofRows
private theorem box26365_12_gram81_right_eq : splitChild? row26365Orientation.signs box26365_12_gram81_run32 0 0 2 9 (-146027228900953) true = box26365_12_gram81_right := by decide +kernel

private def box26365_12_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram81_left.bind (run row26365Orientation.signs 22 0x60a5a0946593509365a15391a061a9519340634091406140a186a16563946194609460929642904265a1a821))).map Grid.toRows)
private def box26365_12_gram82_run0 : Option (Grid 12) := box26365_12_gram82_run0Rows.map Grid.ofRows
private theorem box26365_12_gram82_run0_eq : (box26365_12_gram81_left.bind (run row26365Orientation.signs 22 0x60a5a0946593509365a15391a061a9519340634091406140a186a16563946194609460929642904265a1a821)) = box26365_12_gram82_run0 := by decide +kernel

private theorem box26365_12_gram82_run : box26365_12_gram81_left.bind (run row26365Orientation.signs 22 0x60a5a0946593509365a15391a061a9519340634091406140a186a16563946194609460929642904265a1a821) = box26365_12_gram82_run0 :=
  box26365_12_gram82_run0_eq

def box26365_12_gram82 : Tree 12 := .close 22 0x60a5a0946593509365a15391a061a9519340634091406140a186a16563946194609460929642904265a1a821
private theorem box26365_12_gram82_checked : box26365_12_gram82.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram81_left = true :=
  Tree.checkToFrom_close_eq box26365_12_gram82_run (by decide +kernel)

private def box26365_12_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram81_right.bind (run row26365Orientation.signs 3 0x942090429072))).map Grid.toRows)
private def box26365_12_gram83_run0 : Option (Grid 12) := box26365_12_gram83_run0Rows.map Grid.ofRows
private theorem box26365_12_gram83_run0_eq : (box26365_12_gram81_right.bind (run row26365Orientation.signs 3 0x942090429072)) = box26365_12_gram83_run0 := by decide +kernel

private theorem box26365_12_gram83_run : box26365_12_gram81_right.bind (run row26365Orientation.signs 3 0x942090429072) = box26365_12_gram83_run0 :=
  box26365_12_gram83_run0_eq

def box26365_12_gram83 : Tree 12 := .close 3 0x942090429072
private theorem box26365_12_gram83_checked : box26365_12_gram83.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram81_right = true :=
  Tree.checkToFrom_close_eq box26365_12_gram83_run (by decide +kernel)

def box26365_12_gram81 : Tree 12 := .split 50 0xa297a186a16565a1a951a821a297a186a16565a1a261a951a821a297a186a16565a1a261a951a821a186a165619465a1a2619140a186619490729041a82191409130a297a165659370929072a962704290416340913063946094a2647492907296427042 2 9 (-146027228900953) box26365_12_gram82 box26365_12_gram83
private theorem box26365_12_gram81_checked : box26365_12_gram81.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram75_right = true :=
  Tree.checkToFrom_split_eq box26365_12_gram81_run box26365_12_gram81_left_eq box26365_12_gram81_right_eq box26365_12_gram82_checked box26365_12_gram83_checked

def box26365_12_gram75 : Tree 12 := .split 1 0x7492 2 4 (-115289225944372) box26365_12_gram76 box26365_12_gram81
private theorem box26365_12_gram75_checked : box26365_12_gram75.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram65_right = true :=
  Tree.checkToFrom_split_eq box26365_12_gram75_run box26365_12_gram75_left_eq box26365_12_gram75_right_eq box26365_12_gram76_checked box26365_12_gram81_checked

def box26365_12_gram65 : Tree 12 := .split 0 0x0 2 9 (-151714803539834) box26365_12_gram66 box26365_12_gram75
private theorem box26365_12_gram65_checked : box26365_12_gram65.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram55_right = true :=
  Tree.checkToFrom_split_eq box26365_12_gram65_run box26365_12_gram65_left_eq box26365_12_gram65_right_eq box26365_12_gram66_checked box26365_12_gram75_checked

def box26365_12_gram55 : Tree 12 := .split 1 0xa297 2 4 (-123152357067096) box26365_12_gram56 box26365_12_gram65
theorem box26365_12_gram55_checked : box26365_12_gram55.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram54_left = true :=
  Tree.checkToFrom_split_eq box26365_12_gram55_run box26365_12_gram55_left_eq box26365_12_gram55_right_eq box26365_12_gram56_checked box26365_12_gram65_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
