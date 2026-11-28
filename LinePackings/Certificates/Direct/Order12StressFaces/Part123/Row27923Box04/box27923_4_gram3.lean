module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box04.Bounds

/-! # Gram checks for row 27923 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27923_4_gram3_run : box27923_4_gram2_left.bind (run row27923Orientation.signs 0 0x0) = box27923_4_gram2_left :=
  run_from_zero row27923Orientation.signs 0 box27923_4_gram2_left

private def box27923_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_4_gram2_left 0 0 1 7 (-64837470614227) false).map Grid.toRows)
private def box27923_4_gram3_left : Option (Grid 12) := box27923_4_gram3_leftRows.map Grid.ofRows
private theorem box27923_4_gram3_left_eq : splitChild? row27923Orientation.signs box27923_4_gram2_left 0 0 1 7 (-64837470614227) false = box27923_4_gram3_left := by decide +kernel

private def box27923_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_4_gram2_left 0 0 1 7 (-64837470614227) true).map Grid.toRows)
private def box27923_4_gram3_right : Option (Grid 12) := box27923_4_gram3_rightRows.map Grid.ofRows
private theorem box27923_4_gram3_right_eq : splitChild? row27923Orientation.signs box27923_4_gram2_left 0 0 1 7 (-64837470614227) true = box27923_4_gram3_right := by decide +kernel

private theorem box27923_4_gram4_run : box27923_4_gram3_left.bind (run row27923Orientation.signs 0 0x0) = box27923_4_gram3_left :=
  run_from_zero row27923Orientation.signs 0 box27923_4_gram3_left

private def box27923_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_4_gram3_left 0 0 3 7 (68282247473649) false).map Grid.toRows)
private def box27923_4_gram4_left : Option (Grid 12) := box27923_4_gram4_leftRows.map Grid.ofRows
private theorem box27923_4_gram4_left_eq : splitChild? row27923Orientation.signs box27923_4_gram3_left 0 0 3 7 (68282247473649) false = box27923_4_gram4_left := by decide +kernel

private def box27923_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_4_gram3_left 0 0 3 7 (68282247473649) true).map Grid.toRows)
private def box27923_4_gram4_right : Option (Grid 12) := box27923_4_gram4_rightRows.map Grid.ofRows
private theorem box27923_4_gram4_right_eq : splitChild? row27923Orientation.signs box27923_4_gram3_left 0 0 3 7 (68282247473649) true = box27923_4_gram4_right := by decide +kernel

private def box27923_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_4_gram4_left.bind (run row27923Orientation.signs 2 0x73b8b753))).map Grid.toRows)
private def box27923_4_gram5_run0 : Option (Grid 12) := box27923_4_gram5_run0Rows.map Grid.ofRows
private theorem box27923_4_gram5_run0_eq : (box27923_4_gram4_left.bind (run row27923Orientation.signs 2 0x73b8b753)) = box27923_4_gram5_run0 := by decide +kernel

private theorem box27923_4_gram5_run : box27923_4_gram4_left.bind (run row27923Orientation.signs 2 0x73b8b753) = box27923_4_gram5_run0 :=
  box27923_4_gram5_run0_eq

def box27923_4_gram5 : Tree 12 := .close 2 0x73b8b753
private theorem box27923_4_gram5_checked : box27923_4_gram5.checkToFrom row27923Orientation.signs (fun _ => false) box27923_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box27923_4_gram5_run (by decide +kernel)

private def box27923_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_4_gram4_right.bind (run row27923Orientation.signs 1 0xb753))).map Grid.toRows)
private def box27923_4_gram6_run0 : Option (Grid 12) := box27923_4_gram6_run0Rows.map Grid.ofRows
private theorem box27923_4_gram6_run0_eq : (box27923_4_gram4_right.bind (run row27923Orientation.signs 1 0xb753)) = box27923_4_gram6_run0 := by decide +kernel

private theorem box27923_4_gram6_run : box27923_4_gram4_right.bind (run row27923Orientation.signs 1 0xb753) = box27923_4_gram6_run0 :=
  box27923_4_gram6_run0_eq

private def box27923_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_4_gram6_run0 0 0 1 7 (-88303735957386) false).map Grid.toRows)
private def box27923_4_gram6_left : Option (Grid 12) := box27923_4_gram6_leftRows.map Grid.ofRows
private theorem box27923_4_gram6_left_eq : splitChild? row27923Orientation.signs box27923_4_gram6_run0 0 0 1 7 (-88303735957386) false = box27923_4_gram6_left := by decide +kernel

private def box27923_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_4_gram6_run0 0 0 1 7 (-88303735957386) true).map Grid.toRows)
private def box27923_4_gram6_right : Option (Grid 12) := box27923_4_gram6_rightRows.map Grid.ofRows
private theorem box27923_4_gram6_right_eq : splitChild? row27923Orientation.signs box27923_4_gram6_run0 0 0 1 7 (-88303735957386) true = box27923_4_gram6_right := by decide +kernel

private def box27923_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_4_gram6_left.bind (run row27923Orientation.signs 18 0xb781b152213032109283b253213032102130321085718541213032102173547182713271))).map Grid.toRows)
private def box27923_4_gram7_run0 : Option (Grid 12) := box27923_4_gram7_run0Rows.map Grid.ofRows
private theorem box27923_4_gram7_run0_eq : (box27923_4_gram6_left.bind (run row27923Orientation.signs 18 0xb781b152213032109283b253213032102130321085718541213032102173547182713271)) = box27923_4_gram7_run0 := by decide +kernel

private theorem box27923_4_gram7_run : box27923_4_gram6_left.bind (run row27923Orientation.signs 18 0xb781b152213032109283b253213032102130321085718541213032102173547182713271) = box27923_4_gram7_run0 :=
  box27923_4_gram7_run0_eq

private def box27923_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_4_gram7_run0 0 0 3 7 (91174383340237) false).map Grid.toRows)
private def box27923_4_gram7_left : Option (Grid 12) := box27923_4_gram7_leftRows.map Grid.ofRows
private theorem box27923_4_gram7_left_eq : splitChild? row27923Orientation.signs box27923_4_gram7_run0 0 0 3 7 (91174383340237) false = box27923_4_gram7_left := by decide +kernel

private def box27923_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_4_gram7_run0 0 0 3 7 (91174383340237) true).map Grid.toRows)
private def box27923_4_gram7_right : Option (Grid 12) := box27923_4_gram7_rightRows.map Grid.ofRows
private theorem box27923_4_gram7_right_eq : splitChild? row27923Orientation.signs box27923_4_gram7_run0 0 0 3 7 (91174383340237) true = box27923_4_gram7_right := by decide +kernel

private def box27923_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_4_gram7_left.bind (run row27923Orientation.signs 32 0x43b8b3985297329792b6b475b17565b3b783b9739573b2739273b7536352b15232b1b231532196502130321095b8b398b17565b3b783b9738573b2739073b75365b260b26352b15232b170b1b251b0517051b23153215021213063203210b398b175b783b973b753b152605232b1b251b231532121303210b398b175b783b973b753b15232b150b1b231b031532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b15232b1b2312130b398b175b783b973b273b15232b1b231b398b175b783b973b273b152b231b398b175b7839783b973b073b7537031))).map Grid.toRows)
private def box27923_4_gram8_run0 : Option (Grid 12) := box27923_4_gram8_run0Rows.map Grid.ofRows
private theorem box27923_4_gram8_run0_eq : (box27923_4_gram7_left.bind (run row27923Orientation.signs 32 0x43b8b3985297329792b6b475b17565b3b783b9739573b2739273b7536352b15232b1b231532196502130321095b8b398b17565b3b783b9738573b2739073b75365b260b26352b15232b170b1b251b0517051b23153215021213063203210b398b175b783b973b753b152605232b1b251b231532121303210b398b175b783b973b753b15232b150b1b231b031532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b15232b1b2312130b398b175b783b973b273b15232b1b231b398b175b783b973b273b152b231b398b175b7839783b973b073b7537031)) = box27923_4_gram8_run0 := by decide +kernel

private def box27923_4_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_4_gram8_run0.bind (run row27923Orientation.signs 32 0x43b8b3985297329792b6b475b17565b3b783b9739573b2739273b7536352b15232b1b231532196502130321095b8b398b17565b3b783b9738573b2739073b75365b260b26352b15232b170b1b251b0517051b23153215021213063203210b398b175b783b973b753b152605232b1b251b231532121303210b398b175b783b973b753b15232b150b1b231b031532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b753b15232b1b231532121303210))).map Grid.toRows)
private def box27923_4_gram8_run32 : Option (Grid 12) := box27923_4_gram8_run32Rows.map Grid.ofRows
private theorem box27923_4_gram8_run32_eq : (box27923_4_gram8_run0.bind (run row27923Orientation.signs 32 0x43b8b3985297329792b6b475b17565b3b783b9739573b2739273b7536352b15232b1b231532196502130321095b8b398b17565b3b783b9738573b2739073b75365b260b26352b15232b170b1b251b0517051b23153215021213063203210b398b175b783b973b753b152605232b1b251b231532121303210b398b175b783b973b753b15232b150b1b231b031532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b753b15232b1b231532121303210)) = box27923_4_gram8_run32 := by decide +kernel

private def box27923_4_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_4_gram8_run32.bind (run row27923Orientation.signs 32 0x43b8b3985297329792b6b475b17565b3b783b9739573b2739273b7536352b15232b1b231532196502130321095b8b398b17565b3b783b9738573b2739073b75365b260b26352b15232b170b1b251b0517051b23153215021213063203210b398b175b783b973b753b152605232b1b251b231532121303210b398b175b783b973b753b15232b150b1b231b031532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973))).map Grid.toRows)
private def box27923_4_gram8_run64 : Option (Grid 12) := box27923_4_gram8_run64Rows.map Grid.ofRows
private theorem box27923_4_gram8_run64_eq : (box27923_4_gram8_run32.bind (run row27923Orientation.signs 32 0x43b8b3985297329792b6b475b17565b3b783b9739573b2739273b7536352b15232b1b231532196502130321095b8b398b17565b3b783b9738573b2739073b75365b260b26352b15232b170b1b251b0517051b23153215021213063203210b398b175b783b973b753b152605232b1b251b231532121303210b398b175b783b973b753b15232b150b1b231b031532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973)) = box27923_4_gram8_run64 := by decide +kernel

private def box27923_4_gram8_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_4_gram8_run64.bind (run row27923Orientation.signs 32 0x43b8b3985297329792b6b475b17565b3b783b9739573b2739273b7536352b15232b1b231532196502130321095b8b398b17565b3b783b9738573b2739073b75365b260b26352b15232b170b1b251b0517051b23153215021213063203210b398b175b783b973b753b152605232b1b251b231))).map Grid.toRows)
private def box27923_4_gram8_run96 : Option (Grid 12) := box27923_4_gram8_run96Rows.map Grid.ofRows
private theorem box27923_4_gram8_run96_eq : (box27923_4_gram8_run64.bind (run row27923Orientation.signs 32 0x43b8b3985297329792b6b475b17565b3b783b9739573b2739273b7536352b15232b1b231532196502130321095b8b398b17565b3b783b9738573b2739073b75365b260b26352b15232b170b1b251b0517051b23153215021213063203210b398b175b783b973b753b152605232b1b251b231)) = box27923_4_gram8_run96 := by decide +kernel

private def box27923_4_gram8_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_4_gram8_run96.bind (run row27923Orientation.signs 25 0x43b8b3985297329792b6b475b17565b3b783b9739573b2739273b7536352b15232b1b231532196502130321095b8b398b175))).map Grid.toRows)
private def box27923_4_gram8_run128 : Option (Grid 12) := box27923_4_gram8_run128Rows.map Grid.ofRows
private theorem box27923_4_gram8_run128_eq : (box27923_4_gram8_run96.bind (run row27923Orientation.signs 25 0x43b8b3985297329792b6b475b17565b3b783b9739573b2739273b7536352b15232b1b231532196502130321095b8b398b175)) = box27923_4_gram8_run128 := by decide +kernel

private theorem box27923_4_gram8_run : box27923_4_gram7_left.bind (run row27923Orientation.signs 153 0x43b8b3985297329792b6b475b17565b3b783b9739573b2739273b7536352b15232b1b231532196502130321095b8b398b17565b3b783b9738573b2739073b75365b260b26352b15232b170b1b251b0517051b23153215021213063203210b398b175b783b973b753b152605232b1b251b231532121303210b398b175b783b973b753b15232b150b1b231b031532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b15232b1b2312130b398b175b783b973b273b15232b1b231b398b175b783b973b273b152b231b398b175b7839783b973b073b7537031) = box27923_4_gram8_run128 :=
  run_from_eq row27923Orientation.signs 32 121 0x43b8b3985297329792b6b475b17565b3b783b9739573b2739273b7536352b15232b1b231532196502130321095b8b398b17565b3b783b9738573b2739073b75365b260b26352b15232b170b1b251b0517051b23153215021213063203210b398b175b783b973b753b152605232b1b251b231532121303210b398b175b783b973b753b15232b150b1b231b031532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b15232b1b2312130b398b175b783b973b273b15232b1b231b398b175b783b973b273b152b231b398b175b7839783b973b073b7537031 box27923_4_gram8_run0_eq (run_from_eq row27923Orientation.signs 32 89 0x43b8b3985297329792b6b475b17565b3b783b9739573b2739273b7536352b15232b1b231532196502130321095b8b398b17565b3b783b9738573b2739073b75365b260b26352b15232b170b1b251b0517051b23153215021213063203210b398b175b783b973b753b152605232b1b251b231532121303210b398b175b783b973b753b15232b150b1b231b031532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b753b15232b1b231532121303210 box27923_4_gram8_run32_eq (run_from_eq row27923Orientation.signs 32 57 0x43b8b3985297329792b6b475b17565b3b783b9739573b2739273b7536352b15232b1b231532196502130321095b8b398b17565b3b783b9738573b2739073b75365b260b26352b15232b170b1b251b0517051b23153215021213063203210b398b175b783b973b753b152605232b1b251b231532121303210b398b175b783b973b753b15232b150b1b231b031532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973 box27923_4_gram8_run64_eq (run_from_eq row27923Orientation.signs 32 25 0x43b8b3985297329792b6b475b17565b3b783b9739573b2739273b7536352b15232b1b231532196502130321095b8b398b17565b3b783b9738573b2739073b75365b260b26352b15232b170b1b251b0517051b23153215021213063203210b398b175b783b973b753b152605232b1b251b231 box27923_4_gram8_run96_eq (box27923_4_gram8_run128_eq))))

private def box27923_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_4_gram8_run128 0 0 1 7 (-100036868628965) false).map Grid.toRows)
private def box27923_4_gram8_left : Option (Grid 12) := box27923_4_gram8_leftRows.map Grid.ofRows
private theorem box27923_4_gram8_left_eq : splitChild? row27923Orientation.signs box27923_4_gram8_run128 0 0 1 7 (-100036868628965) false = box27923_4_gram8_left := by decide +kernel

private def box27923_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_4_gram8_run128 0 0 1 7 (-100036868628965) true).map Grid.toRows)
private def box27923_4_gram8_right : Option (Grid 12) := box27923_4_gram8_rightRows.map Grid.ofRows
private theorem box27923_4_gram8_right_eq : splitChild? row27923Orientation.signs box27923_4_gram8_run128 0 0 1 7 (-100036868628965) true = box27923_4_gram8_right := by decide +kernel

private def box27923_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_4_gram8_left.bind (run row27923Orientation.signs 23 0x3120329792b696a464b3b283b973b75363b2947296526352b481b4714371b2718271527142714251532143502130))).map Grid.toRows)
private def box27923_4_gram9_run0 : Option (Grid 12) := box27923_4_gram9_run0Rows.map Grid.ofRows
private theorem box27923_4_gram9_run0_eq : (box27923_4_gram8_left.bind (run row27923Orientation.signs 23 0x3120329792b696a464b3b283b973b75363b2947296526352b481b4714371b2718271527142714251532143502130)) = box27923_4_gram9_run0 := by decide +kernel

private theorem box27923_4_gram9_run : box27923_4_gram8_left.bind (run row27923Orientation.signs 23 0x3120329792b696a464b3b283b973b75363b2947296526352b481b4714371b2718271527142714251532143502130) = box27923_4_gram9_run0 :=
  box27923_4_gram9_run0_eq

def box27923_4_gram9 : Tree 12 := .close 23 0x3120329792b696a464b3b283b973b75363b2947296526352b481b4714371b2718271527142714251532143502130
private theorem box27923_4_gram9_checked : box27923_4_gram9.checkToFrom row27923Orientation.signs (fun _ => false) box27923_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box27923_4_gram9_run (by decide +kernel)

private def box27923_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_4_gram8_right.bind (run row27923Orientation.signs 28 0x32103297219792b696a464b3b483b9739173b75363b2947296526352b471b3714371b271527142714251b731b23153214350913021303210))).map Grid.toRows)
private def box27923_4_gram10_run0 : Option (Grid 12) := box27923_4_gram10_run0Rows.map Grid.ofRows
private theorem box27923_4_gram10_run0_eq : (box27923_4_gram8_right.bind (run row27923Orientation.signs 28 0x32103297219792b696a464b3b483b9739173b75363b2947296526352b471b3714371b271527142714251b731b23153214350913021303210)) = box27923_4_gram10_run0 := by decide +kernel

private theorem box27923_4_gram10_run : box27923_4_gram8_right.bind (run row27923Orientation.signs 28 0x32103297219792b696a464b3b483b9739173b75363b2947296526352b471b3714371b271527142714251b731b23153214350913021303210) = box27923_4_gram10_run0 :=
  box27923_4_gram10_run0_eq

def box27923_4_gram10 : Tree 12 := .close 28 0x32103297219792b696a464b3b483b9739173b75363b2947296526352b471b3714371b271527142714251b731b23153214350913021303210
private theorem box27923_4_gram10_checked : box27923_4_gram10.checkToFrom row27923Orientation.signs (fun _ => false) box27923_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box27923_4_gram10_run (by decide +kernel)

def box27923_4_gram8 : Tree 12 := .split 153 0x43b8b3985297329792b6b475b17565b3b783b9739573b2739273b7536352b15232b1b231532196502130321095b8b398b17565b3b783b9738573b2739073b75365b260b26352b15232b170b1b251b0517051b23153215021213063203210b398b175b783b973b753b152605232b1b251b231532121303210b398b175b783b973b753b15232b150b1b231b031532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b15232b1b2312130b398b175b783b973b273b15232b1b231b398b175b783b973b273b152b231b398b175b7839783b973b073b7537031 1 7 (-100036868628965) box27923_4_gram9 box27923_4_gram10
private theorem box27923_4_gram8_checked : box27923_4_gram8.checkToFrom row27923Orientation.signs (fun _ => false) box27923_4_gram7_left = true :=
  Tree.checkToFrom_split_eq box27923_4_gram8_run box27923_4_gram8_left_eq box27923_4_gram8_right_eq box27923_4_gram9_checked box27923_4_gram10_checked

private def box27923_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_4_gram7_right.bind (run row27923Orientation.signs 32 0x973232103297926565b3957396526352527173215321965021303210b3985097609565b397839283b97395739073b75365b263527132732153215021213063203210b283b2536052527153212130321095b89783b973827321735043437132717031))).map Grid.toRows)
private def box27923_4_gram11_run0 : Option (Grid 12) := box27923_4_gram11_run0Rows.map Grid.ofRows
private theorem box27923_4_gram11_run0_eq : (box27923_4_gram7_right.bind (run row27923Orientation.signs 32 0x973232103297926565b3957396526352527173215321965021303210b3985097609565b397839283b97395739073b75365b263527132732153215021213063203210b283b2536052527153212130321095b89783b973827321735043437132717031)) = box27923_4_gram11_run0 := by decide +kernel

private def box27923_4_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_4_gram11_run0.bind (run row27923Orientation.signs 17 0x973232103297926565b3957396526352527173215321965021303210b39850976095))).map Grid.toRows)
private def box27923_4_gram11_run32 : Option (Grid 12) := box27923_4_gram11_run32Rows.map Grid.ofRows
private theorem box27923_4_gram11_run32_eq : (box27923_4_gram11_run0.bind (run row27923Orientation.signs 17 0x973232103297926565b3957396526352527173215321965021303210b39850976095)) = box27923_4_gram11_run32 := by decide +kernel

private theorem box27923_4_gram11_run : box27923_4_gram7_right.bind (run row27923Orientation.signs 49 0x973232103297926565b3957396526352527173215321965021303210b3985097609565b397839283b97395739073b75365b263527132732153215021213063203210b283b2536052527153212130321095b89783b973827321735043437132717031) = box27923_4_gram11_run32 :=
  run_from_eq row27923Orientation.signs 32 17 0x973232103297926565b3957396526352527173215321965021303210b3985097609565b397839283b97395739073b75365b263527132732153215021213063203210b283b2536052527153212130321095b89783b973827321735043437132717031 box27923_4_gram11_run0_eq (box27923_4_gram11_run32_eq)

def box27923_4_gram11 : Tree 12 := .close 49 0x973232103297926565b3957396526352527173215321965021303210b3985097609565b397839283b97395739073b75365b263527132732153215021213063203210b283b2536052527153212130321095b89783b973827321735043437132717031
private theorem box27923_4_gram11_checked : box27923_4_gram11.checkToFrom row27923Orientation.signs (fun _ => false) box27923_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box27923_4_gram11_run (by decide +kernel)

def box27923_4_gram7 : Tree 12 := .split 18 0xb781b152213032109283b253213032102130321085718541213032102173547182713271 3 7 (91174383340237) box27923_4_gram8 box27923_4_gram11
private theorem box27923_4_gram7_checked : box27923_4_gram7.checkToFrom row27923Orientation.signs (fun _ => false) box27923_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box27923_4_gram7_run box27923_4_gram7_left_eq box27923_4_gram7_right_eq box27923_4_gram8_checked box27923_4_gram11_checked

private def box27923_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_4_gram6_right.bind (run row27923Orientation.signs 2 0x85415471))).map Grid.toRows)
private def box27923_4_gram12_run0 : Option (Grid 12) := box27923_4_gram12_run0Rows.map Grid.ofRows
private theorem box27923_4_gram12_run0_eq : (box27923_4_gram6_right.bind (run row27923Orientation.signs 2 0x85415471)) = box27923_4_gram12_run0 := by decide +kernel

private theorem box27923_4_gram12_run : box27923_4_gram6_right.bind (run row27923Orientation.signs 2 0x85415471) = box27923_4_gram12_run0 :=
  box27923_4_gram12_run0_eq

private def box27923_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_4_gram12_run0 0 0 3 7 (91174383340237) false).map Grid.toRows)
private def box27923_4_gram12_left : Option (Grid 12) := box27923_4_gram12_leftRows.map Grid.ofRows
private theorem box27923_4_gram12_left_eq : splitChild? row27923Orientation.signs box27923_4_gram12_run0 0 0 3 7 (91174383340237) false = box27923_4_gram12_left := by decide +kernel

private def box27923_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_4_gram12_run0 0 0 3 7 (91174383340237) true).map Grid.toRows)
private def box27923_4_gram12_right : Option (Grid 12) := box27923_4_gram12_rightRows.map Grid.ofRows
private theorem box27923_4_gram12_right_eq : splitChild? row27923Orientation.signs box27923_4_gram12_run0 0 0 3 7 (91174383340237) true = box27923_4_gram12_right := by decide +kernel

private def box27923_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_4_gram12_left.bind (run row27923Orientation.signs 27 0x94b8b173b398b475b175b783b97391b8b398b175b783b973b398b9739173b073b3984375b78397839283b97382738173b75353717031))).map Grid.toRows)
private def box27923_4_gram13_run0 : Option (Grid 12) := box27923_4_gram13_run0Rows.map Grid.ofRows
private theorem box27923_4_gram13_run0_eq : (box27923_4_gram12_left.bind (run row27923Orientation.signs 27 0x94b8b173b398b475b175b783b97391b8b398b175b783b973b398b9739173b073b3984375b78397839283b97382738173b75353717031)) = box27923_4_gram13_run0 := by decide +kernel

private theorem box27923_4_gram13_run : box27923_4_gram12_left.bind (run row27923Orientation.signs 27 0x94b8b173b398b475b175b783b97391b8b398b175b783b973b398b9739173b073b3984375b78397839283b97382738173b75353717031) = box27923_4_gram13_run0 :=
  box27923_4_gram13_run0_eq

private def box27923_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_4_gram13_run0 0 0 1 7 (-76570603285807) false).map Grid.toRows)
private def box27923_4_gram13_left : Option (Grid 12) := box27923_4_gram13_leftRows.map Grid.ofRows
private theorem box27923_4_gram13_left_eq : splitChild? row27923Orientation.signs box27923_4_gram13_run0 0 0 1 7 (-76570603285807) false = box27923_4_gram13_left := by decide +kernel

private def box27923_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_4_gram13_run0 0 0 1 7 (-76570603285807) true).map Grid.toRows)
private def box27923_4_gram13_right : Option (Grid 12) := box27923_4_gram13_rightRows.map Grid.ofRows
private theorem box27923_4_gram13_right_eq : splitChild? row27923Orientation.signs box27923_4_gram13_run0 0 0 1 7 (-76570603285807) true = box27923_4_gram13_right := by decide +kernel

private def box27923_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_4_gram13_left.bind (run row27923Orientation.signs 32 0x8120821021a991b8a2b6b17580b4a194a18491b38193b783b27392739173b753ba43b97194718471b3714371927132715341b731b431b031403121b0327073b843b891b7b475b175b084b783b273b17381738073b75384715471537143718271b0317031))).map Grid.toRows)
private def box27923_4_gram14_run0 : Option (Grid 12) := box27923_4_gram14_run0Rows.map Grid.ofRows
private theorem box27923_4_gram14_run0_eq : (box27923_4_gram13_left.bind (run row27923Orientation.signs 32 0x8120821021a991b8a2b6b17580b4a194a18491b38193b783b27392739173b753ba43b97194718471b3714371927132715341b731b431b031403121b0327073b843b891b7b475b175b084b783b273b17381738073b75384715471537143718271b0317031)) = box27923_4_gram14_run0 := by decide +kernel

private def box27923_4_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_4_gram14_run0.bind (run row27923Orientation.signs 18 0x8120821021a991b8a2b6b17580b4a194a18491b38193b783b27392739173b753ba43b971))).map Grid.toRows)
private def box27923_4_gram14_run32 : Option (Grid 12) := box27923_4_gram14_run32Rows.map Grid.ofRows
private theorem box27923_4_gram14_run32_eq : (box27923_4_gram14_run0.bind (run row27923Orientation.signs 18 0x8120821021a991b8a2b6b17580b4a194a18491b38193b783b27392739173b753ba43b971)) = box27923_4_gram14_run32 := by decide +kernel

private theorem box27923_4_gram14_run : box27923_4_gram13_left.bind (run row27923Orientation.signs 50 0x8120821021a991b8a2b6b17580b4a194a18491b38193b783b27392739173b753ba43b97194718471b3714371927132715341b731b431b031403121b0327073b843b891b7b475b175b084b783b273b17381738073b75384715471537143718271b0317031) = box27923_4_gram14_run32 :=
  run_from_eq row27923Orientation.signs 32 18 0x8120821021a991b8a2b6b17580b4a194a18491b38193b783b27392739173b753ba43b97194718471b3714371927132715341b731b431b031403121b0327073b843b891b7b475b175b084b783b273b17381738073b75384715471537143718271b0317031 box27923_4_gram14_run0_eq (box27923_4_gram14_run32_eq)

def box27923_4_gram14 : Tree 12 := .close 50 0x8120821021a991b8a2b6b17580b4a194a18491b38193b783b27392739173b753ba43b97194718471b3714371927132715341b731b431b031403121b0327073b843b891b7b475b175b084b783b273b17381738073b75384715471537143718271b0317031
private theorem box27923_4_gram14_checked : box27923_4_gram14.checkToFrom row27923Orientation.signs (fun _ => false) box27923_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box27923_4_gram14_run (by decide +kernel)

private def box27923_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_4_gram13_right.bind (run row27923Orientation.signs 32 0x21a991b7b197a2b692b6b175a194a27491b3b7839783b273927391734253ba43a791b9719471b371537143719271b73121b0327096b894b873b891b7b475b175a194b084b783b973b2739173807394715471b371b731b0317031))).map Grid.toRows)
private def box27923_4_gram15_run0 : Option (Grid 12) := box27923_4_gram15_run0Rows.map Grid.ofRows
private theorem box27923_4_gram15_run0_eq : (box27923_4_gram13_right.bind (run row27923Orientation.signs 32 0x21a991b7b197a2b692b6b175a194a27491b3b7839783b273927391734253ba43a791b9719471b371537143719271b73121b0327096b894b873b891b7b475b175a194b084b783b973b2739173807394715471b371b731b0317031)) = box27923_4_gram15_run0 := by decide +kernel

private def box27923_4_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_4_gram15_run0.bind (run row27923Orientation.signs 13 0x21a991b7b197a2b692b6b175a194a27491b3b7839783b2739273))).map Grid.toRows)
private def box27923_4_gram15_run32 : Option (Grid 12) := box27923_4_gram15_run32Rows.map Grid.ofRows
private theorem box27923_4_gram15_run32_eq : (box27923_4_gram15_run0.bind (run row27923Orientation.signs 13 0x21a991b7b197a2b692b6b175a194a27491b3b7839783b2739273)) = box27923_4_gram15_run32 := by decide +kernel

private theorem box27923_4_gram15_run : box27923_4_gram13_right.bind (run row27923Orientation.signs 45 0x21a991b7b197a2b692b6b175a194a27491b3b7839783b273927391734253ba43a791b9719471b371537143719271b73121b0327096b894b873b891b7b475b175a194b084b783b973b2739173807394715471b371b731b0317031) = box27923_4_gram15_run32 :=
  run_from_eq row27923Orientation.signs 32 13 0x21a991b7b197a2b692b6b175a194a27491b3b7839783b273927391734253ba43a791b9719471b371537143719271b73121b0327096b894b873b891b7b475b175a194b084b783b973b2739173807394715471b371b731b0317031 box27923_4_gram15_run0_eq (box27923_4_gram15_run32_eq)

def box27923_4_gram15 : Tree 12 := .close 45 0x21a991b7b197a2b692b6b175a194a27491b3b7839783b273927391734253ba43a791b9719471b371537143719271b73121b0327096b894b873b891b7b475b175a194b084b783b973b2739173807394715471b371b731b0317031
private theorem box27923_4_gram15_checked : box27923_4_gram15.checkToFrom row27923Orientation.signs (fun _ => false) box27923_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box27923_4_gram15_run (by decide +kernel)

def box27923_4_gram13 : Tree 12 := .split 27 0x94b8b173b398b475b175b783b97391b8b398b175b783b973b398b9739173b073b3984375b78397839283b97382738173b75353717031 1 7 (-76570603285807) box27923_4_gram14 box27923_4_gram15
private theorem box27923_4_gram13_checked : box27923_4_gram13.checkToFrom row27923Orientation.signs (fun _ => false) box27923_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box27923_4_gram13_run box27923_4_gram13_left_eq box27923_4_gram13_right_eq box27923_4_gram14_checked box27923_4_gram15_checked

private def box27923_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_4_gram12_right.bind (run row27923Orientation.signs 8 0x321095b897839283b973827321733271))).map Grid.toRows)
private def box27923_4_gram16_run0 : Option (Grid 12) := box27923_4_gram16_run0Rows.map Grid.ofRows
private theorem box27923_4_gram16_run0_eq : (box27923_4_gram12_right.bind (run row27923Orientation.signs 8 0x321095b897839283b973827321733271)) = box27923_4_gram16_run0 := by decide +kernel

private theorem box27923_4_gram16_run : box27923_4_gram12_right.bind (run row27923Orientation.signs 8 0x321095b897839283b973827321733271) = box27923_4_gram16_run0 :=
  box27923_4_gram16_run0_eq

private def box27923_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_4_gram16_run0 0 0 1 7 (-76570603285807) false).map Grid.toRows)
private def box27923_4_gram16_left : Option (Grid 12) := box27923_4_gram16_leftRows.map Grid.ofRows
private theorem box27923_4_gram16_left_eq : splitChild? row27923Orientation.signs box27923_4_gram16_run0 0 0 1 7 (-76570603285807) false = box27923_4_gram16_left := by decide +kernel

private def box27923_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_4_gram16_run0 0 0 1 7 (-76570603285807) true).map Grid.toRows)
private def box27923_4_gram16_right : Option (Grid 12) := box27923_4_gram16_rightRows.map Grid.ofRows
private theorem box27923_4_gram16_right_eq : splitChild? row27923Orientation.signs box27923_4_gram16_run0 0 0 1 7 (-76570603285807) true = box27923_4_gram16_right := by decide +kernel

private def box27923_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_4_gram16_left.bind (run row27923Orientation.signs 14 0x52714271532150212130321043502130321042515021213054713271))).map Grid.toRows)
private def box27923_4_gram17_run0 : Option (Grid 12) := box27923_4_gram17_run0Rows.map Grid.ofRows
private theorem box27923_4_gram17_run0_eq : (box27923_4_gram16_left.bind (run row27923Orientation.signs 14 0x52714271532150212130321043502130321042515021213054713271)) = box27923_4_gram17_run0 := by decide +kernel

private theorem box27923_4_gram17_run : box27923_4_gram16_left.bind (run row27923Orientation.signs 14 0x52714271532150212130321043502130321042515021213054713271) = box27923_4_gram17_run0 :=
  box27923_4_gram17_run0_eq

private def box27923_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_4_gram17_run0 0 0 3 7 (102620451273531) false).map Grid.toRows)
private def box27923_4_gram17_left : Option (Grid 12) := box27923_4_gram17_leftRows.map Grid.ofRows
private theorem box27923_4_gram17_left_eq : splitChild? row27923Orientation.signs box27923_4_gram17_run0 0 0 3 7 (102620451273531) false = box27923_4_gram17_left := by decide +kernel

private def box27923_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_4_gram17_run0 0 0 3 7 (102620451273531) true).map Grid.toRows)
private def box27923_4_gram17_right : Option (Grid 12) := box27923_4_gram17_rightRows.map Grid.ofRows
private theorem box27923_4_gram17_right_eq : splitChild? row27923Orientation.signs box27923_4_gram17_run0 0 0 3 7 (102620451273531) true = box27923_4_gram17_right := by decide +kernel

private def box27923_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_4_gram17_left.bind (run row27923Orientation.signs 29 0x90a4a072a742a791a291a2819271a041a2b6a19492739173ba4394714031b398a897b475b7839783b973827391739073b753b253537143717031))).map Grid.toRows)
private def box27923_4_gram18_run0 : Option (Grid 12) := box27923_4_gram18_run0Rows.map Grid.ofRows
private theorem box27923_4_gram18_run0_eq : (box27923_4_gram17_left.bind (run row27923Orientation.signs 29 0x90a4a072a742a791a291a2819271a041a2b6a19492739173ba4394714031b398a897b475b7839783b973827391739073b753b253537143717031)) = box27923_4_gram18_run0 := by decide +kernel

private theorem box27923_4_gram18_run : box27923_4_gram17_left.bind (run row27923Orientation.signs 29 0x90a4a072a742a791a291a2819271a041a2b6a19492739173ba4394714031b398a897b475b7839783b973827391739073b753b253537143717031) = box27923_4_gram18_run0 :=
  box27923_4_gram18_run0_eq

def box27923_4_gram18 : Tree 12 := .close 29 0x90a4a072a742a791a291a2819271a041a2b6a19492739173ba4394714031b398a897b475b7839783b973827391739073b753b253537143717031
private theorem box27923_4_gram18_checked : box27923_4_gram18.checkToFrom row27923Orientation.signs (fun _ => false) box27923_4_gram17_left = true :=
  Tree.checkToFrom_close_eq box27923_4_gram18_run (by decide +kernel)

private def box27923_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_4_gram17_right.bind (run row27923Orientation.signs 32 0x96a464b3b4539652635252715321948021303210b398b475947565b3b9739573927390738073b7536352653270329271527140515321213063203210b398b9739173b7536052437152714350213050979783957390737032537132717031))).map Grid.toRows)
private def box27923_4_gram19_run0 : Option (Grid 12) := box27923_4_gram19_run0Rows.map Grid.ofRows
private theorem box27923_4_gram19_run0_eq : (box27923_4_gram17_right.bind (run row27923Orientation.signs 32 0x96a464b3b4539652635252715321948021303210b398b475947565b3b9739573927390738073b7536352653270329271527140515321213063203210b398b9739173b7536052437152714350213050979783957390737032537132717031)) = box27923_4_gram19_run0 := by decide +kernel

private def box27923_4_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_4_gram19_run0.bind (run row27923Orientation.signs 15 0x96a464b3b4539652635252715321948021303210b398b475947565b3b973))).map Grid.toRows)
private def box27923_4_gram19_run32 : Option (Grid 12) := box27923_4_gram19_run32Rows.map Grid.ofRows
private theorem box27923_4_gram19_run32_eq : (box27923_4_gram19_run0.bind (run row27923Orientation.signs 15 0x96a464b3b4539652635252715321948021303210b398b475947565b3b973)) = box27923_4_gram19_run32 := by decide +kernel

private theorem box27923_4_gram19_run : box27923_4_gram17_right.bind (run row27923Orientation.signs 47 0x96a464b3b4539652635252715321948021303210b398b475947565b3b9739573927390738073b7536352653270329271527140515321213063203210b398b9739173b7536052437152714350213050979783957390737032537132717031) = box27923_4_gram19_run32 :=
  run_from_eq row27923Orientation.signs 32 15 0x96a464b3b4539652635252715321948021303210b398b475947565b3b9739573927390738073b7536352653270329271527140515321213063203210b398b9739173b7536052437152714350213050979783957390737032537132717031 box27923_4_gram19_run0_eq (box27923_4_gram19_run32_eq)

def box27923_4_gram19 : Tree 12 := .close 47 0x96a464b3b4539652635252715321948021303210b398b475947565b3b9739573927390738073b7536352653270329271527140515321213063203210b398b9739173b7536052437152714350213050979783957390737032537132717031
private theorem box27923_4_gram19_checked : box27923_4_gram19.checkToFrom row27923Orientation.signs (fun _ => false) box27923_4_gram17_right = true :=
  Tree.checkToFrom_close_eq box27923_4_gram19_run (by decide +kernel)

def box27923_4_gram17 : Tree 12 := .split 14 0x52714271532150212130321043502130321042515021213054713271 3 7 (102620451273531) box27923_4_gram18 box27923_4_gram19
private theorem box27923_4_gram17_checked : box27923_4_gram17.checkToFrom row27923Orientation.signs (fun _ => false) box27923_4_gram16_left = true :=
  Tree.checkToFrom_split_eq box27923_4_gram17_run box27923_4_gram17_left_eq box27923_4_gram17_right_eq box27923_4_gram18_checked box27923_4_gram19_checked

private def box27923_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_4_gram16_right.bind (run row27923Orientation.signs 3 0x437554715371))).map Grid.toRows)
private def box27923_4_gram20_run0 : Option (Grid 12) := box27923_4_gram20_run0Rows.map Grid.ofRows
private theorem box27923_4_gram20_run0_eq : (box27923_4_gram16_right.bind (run row27923Orientation.signs 3 0x437554715371)) = box27923_4_gram20_run0 := by decide +kernel

private theorem box27923_4_gram20_run : box27923_4_gram16_right.bind (run row27923Orientation.signs 3 0x437554715371) = box27923_4_gram20_run0 :=
  box27923_4_gram20_run0_eq

private def box27923_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_4_gram20_run0 0 0 3 7 (102620451273531) false).map Grid.toRows)
private def box27923_4_gram20_left : Option (Grid 12) := box27923_4_gram20_leftRows.map Grid.ofRows
private theorem box27923_4_gram20_left_eq : splitChild? row27923Orientation.signs box27923_4_gram20_run0 0 0 3 7 (102620451273531) false = box27923_4_gram20_left := by decide +kernel

private def box27923_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_4_gram20_run0 0 0 3 7 (102620451273531) true).map Grid.toRows)
private def box27923_4_gram20_right : Option (Grid 12) := box27923_4_gram20_rightRows.map Grid.ofRows
private theorem box27923_4_gram20_right_eq : splitChild? row27923Orientation.signs box27923_4_gram20_run0 0 0 3 7 (102620451273531) true = box27923_4_gram20_right := by decide +kernel

private def box27923_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_4_gram20_left.bind (run row27923Orientation.signs 32 0x90a4a082a072a891a791a291a28192718271a0412180a897a2b6a194a184b273927391739073ba43947184718271403121803270b398b475b7839783b9738273917381738073b753537143717031))).map Grid.toRows)
private def box27923_4_gram21_run0 : Option (Grid 12) := box27923_4_gram21_run0Rows.map Grid.ofRows
private theorem box27923_4_gram21_run0_eq : (box27923_4_gram20_left.bind (run row27923Orientation.signs 32 0x90a4a082a072a891a791a291a28192718271a0412180a897a2b6a194a184b273927391739073ba43947184718271403121803270b398b475b7839783b9738273917381738073b753537143717031)) = box27923_4_gram21_run0 := by decide +kernel

private def box27923_4_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_4_gram21_run0.bind (run row27923Orientation.signs 7 0x90a4a082a072a891a791a291a281))).map Grid.toRows)
private def box27923_4_gram21_run32 : Option (Grid 12) := box27923_4_gram21_run32Rows.map Grid.ofRows
private theorem box27923_4_gram21_run32_eq : (box27923_4_gram21_run0.bind (run row27923Orientation.signs 7 0x90a4a082a072a891a791a291a281)) = box27923_4_gram21_run32 := by decide +kernel

private theorem box27923_4_gram21_run : box27923_4_gram20_left.bind (run row27923Orientation.signs 39 0x90a4a082a072a891a791a291a28192718271a0412180a897a2b6a194a184b273927391739073ba43947184718271403121803270b398b475b7839783b9738273917381738073b753537143717031) = box27923_4_gram21_run32 :=
  run_from_eq row27923Orientation.signs 32 7 0x90a4a082a072a891a791a291a28192718271a0412180a897a2b6a194a184b273927391739073ba43947184718271403121803270b398b475b7839783b9738273917381738073b753537143717031 box27923_4_gram21_run0_eq (box27923_4_gram21_run32_eq)

def box27923_4_gram21 : Tree 12 := .close 39 0x90a4a082a072a891a791a291a28192718271a0412180a897a2b6a194a184b273927391739073ba43947184718271403121803270b398b475b7839783b9738273917381738073b753537143717031
private theorem box27923_4_gram21_checked : box27923_4_gram21.checkToFrom row27923Orientation.signs (fun _ => false) box27923_4_gram20_left = true :=
  Tree.checkToFrom_close_eq box27923_4_gram21_run (by decide +kernel)

private def box27923_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_4_gram20_right.bind (run row27923Orientation.signs 32 0x92a5a295a574a5b3a7939273ba53a543ba62a352a7425271427121303210b3983297b2a692a5a395a295a574a274b9739273b253ba43a791a39121303210b475a194a18495739173b7539571947184714371927142512180b398437581939783b9739573827391738073b753537132717031))).map Grid.toRows)
private def box27923_4_gram22_run0 : Option (Grid 12) := box27923_4_gram22_run0Rows.map Grid.ofRows
private theorem box27923_4_gram22_run0_eq : (box27923_4_gram20_right.bind (run row27923Orientation.signs 32 0x92a5a295a574a5b3a7939273ba53a543ba62a352a7425271427121303210b3983297b2a692a5a395a295a574a274b9739273b253ba43a791a39121303210b475a194a18495739173b7539571947184714371927142512180b398437581939783b9739573827391738073b753537132717031)) = box27923_4_gram22_run0 := by decide +kernel

private def box27923_4_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_4_gram22_run0.bind (run row27923Orientation.signs 25 0x92a5a295a574a5b3a7939273ba53a543ba62a352a7425271427121303210b3983297b2a692a5a395a295a574a274b9739273))).map Grid.toRows)
private def box27923_4_gram22_run32 : Option (Grid 12) := box27923_4_gram22_run32Rows.map Grid.ofRows
private theorem box27923_4_gram22_run32_eq : (box27923_4_gram22_run0.bind (run row27923Orientation.signs 25 0x92a5a295a574a5b3a7939273ba53a543ba62a352a7425271427121303210b3983297b2a692a5a395a295a574a274b9739273)) = box27923_4_gram22_run32 := by decide +kernel

private theorem box27923_4_gram22_run : box27923_4_gram20_right.bind (run row27923Orientation.signs 57 0x92a5a295a574a5b3a7939273ba53a543ba62a352a7425271427121303210b3983297b2a692a5a395a295a574a274b9739273b253ba43a791a39121303210b475a194a18495739173b7539571947184714371927142512180b398437581939783b9739573827391738073b753537132717031) = box27923_4_gram22_run32 :=
  run_from_eq row27923Orientation.signs 32 25 0x92a5a295a574a5b3a7939273ba53a543ba62a352a7425271427121303210b3983297b2a692a5a395a295a574a274b9739273b253ba43a791a39121303210b475a194a18495739173b7539571947184714371927142512180b398437581939783b9739573827391738073b753537132717031 box27923_4_gram22_run0_eq (box27923_4_gram22_run32_eq)

def box27923_4_gram22 : Tree 12 := .close 57 0x92a5a295a574a5b3a7939273ba53a543ba62a352a7425271427121303210b3983297b2a692a5a395a295a574a274b9739273b253ba43a791a39121303210b475a194a18495739173b7539571947184714371927142512180b398437581939783b9739573827391738073b753537132717031
private theorem box27923_4_gram22_checked : box27923_4_gram22.checkToFrom row27923Orientation.signs (fun _ => false) box27923_4_gram20_right = true :=
  Tree.checkToFrom_close_eq box27923_4_gram22_run (by decide +kernel)

def box27923_4_gram20 : Tree 12 := .split 3 0x437554715371 3 7 (102620451273531) box27923_4_gram21 box27923_4_gram22
private theorem box27923_4_gram20_checked : box27923_4_gram20.checkToFrom row27923Orientation.signs (fun _ => false) box27923_4_gram16_right = true :=
  Tree.checkToFrom_split_eq box27923_4_gram20_run box27923_4_gram20_left_eq box27923_4_gram20_right_eq box27923_4_gram21_checked box27923_4_gram22_checked

def box27923_4_gram16 : Tree 12 := .split 8 0x321095b897839283b973827321733271 1 7 (-76570603285807) box27923_4_gram17 box27923_4_gram20
private theorem box27923_4_gram16_checked : box27923_4_gram16.checkToFrom row27923Orientation.signs (fun _ => false) box27923_4_gram12_right = true :=
  Tree.checkToFrom_split_eq box27923_4_gram16_run box27923_4_gram16_left_eq box27923_4_gram16_right_eq box27923_4_gram17_checked box27923_4_gram20_checked

def box27923_4_gram12 : Tree 12 := .split 2 0x85415471 3 7 (91174383340237) box27923_4_gram13 box27923_4_gram16
private theorem box27923_4_gram12_checked : box27923_4_gram12.checkToFrom row27923Orientation.signs (fun _ => false) box27923_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box27923_4_gram12_run box27923_4_gram12_left_eq box27923_4_gram12_right_eq box27923_4_gram13_checked box27923_4_gram16_checked

def box27923_4_gram6 : Tree 12 := .split 1 0xb753 1 7 (-88303735957386) box27923_4_gram7 box27923_4_gram12
private theorem box27923_4_gram6_checked : box27923_4_gram6.checkToFrom row27923Orientation.signs (fun _ => false) box27923_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box27923_4_gram6_run box27923_4_gram6_left_eq box27923_4_gram6_right_eq box27923_4_gram7_checked box27923_4_gram12_checked

def box27923_4_gram4 : Tree 12 := .split 0 0x0 3 7 (68282247473649) box27923_4_gram5 box27923_4_gram6
private theorem box27923_4_gram4_checked : box27923_4_gram4.checkToFrom row27923Orientation.signs (fun _ => false) box27923_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box27923_4_gram4_run box27923_4_gram4_left_eq box27923_4_gram4_right_eq box27923_4_gram5_checked box27923_4_gram6_checked

private def box27923_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_4_gram3_right.bind (run row27923Orientation.signs 17 0x715454717154547173b87154b7535471b78571548571547171545471854171545471))).map Grid.toRows)
private def box27923_4_gram23_run0 : Option (Grid 12) := box27923_4_gram23_run0Rows.map Grid.ofRows
private theorem box27923_4_gram23_run0_eq : (box27923_4_gram3_right.bind (run row27923Orientation.signs 17 0x715454717154547173b87154b7535471b78571548571547171545471854171545471)) = box27923_4_gram23_run0 := by decide +kernel

private theorem box27923_4_gram23_run : box27923_4_gram3_right.bind (run row27923Orientation.signs 17 0x715454717154547173b87154b7535471b78571548571547171545471854171545471) = box27923_4_gram23_run0 :=
  box27923_4_gram23_run0_eq

private def box27923_4_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_4_gram23_run0 0 0 3 7 (71756470271784) false).map Grid.toRows)
private def box27923_4_gram23_left : Option (Grid 12) := box27923_4_gram23_leftRows.map Grid.ofRows
private theorem box27923_4_gram23_left_eq : splitChild? row27923Orientation.signs box27923_4_gram23_run0 0 0 3 7 (71756470271784) false = box27923_4_gram23_left := by decide +kernel

private def box27923_4_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_4_gram23_run0 0 0 3 7 (71756470271784) true).map Grid.toRows)
private def box27923_4_gram23_right : Option (Grid 12) := box27923_4_gram23_rightRows.map Grid.ofRows
private theorem box27923_4_gram23_right_eq : splitChild? row27923Orientation.signs box27923_4_gram23_run0 0 0 3 7 (71756470271784) true = box27923_4_gram23_right := by decide +kernel

private def box27923_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_4_gram23_left.bind (run row27923Orientation.signs 5 0xb38773b5b783b7535371))).map Grid.toRows)
private def box27923_4_gram24_run0 : Option (Grid 12) := box27923_4_gram24_run0Rows.map Grid.ofRows
private theorem box27923_4_gram24_run0_eq : (box27923_4_gram23_left.bind (run row27923Orientation.signs 5 0xb38773b5b783b7535371)) = box27923_4_gram24_run0 := by decide +kernel

private theorem box27923_4_gram24_run : box27923_4_gram23_left.bind (run row27923Orientation.signs 5 0xb38773b5b783b7535371) = box27923_4_gram24_run0 :=
  box27923_4_gram24_run0_eq

def box27923_4_gram24 : Tree 12 := .close 5 0xb38773b5b783b7535371
private theorem box27923_4_gram24_checked : box27923_4_gram24.checkToFrom row27923Orientation.signs (fun _ => false) box27923_4_gram23_left = true :=
  Tree.checkToFrom_close_eq box27923_4_gram24_run (by decide +kernel)

private def box27923_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_4_gram23_right.bind (run row27923Orientation.signs 32 0xba62ba52a532a28182713271a5212130321032b7a2b6b2a632a5a395a184a574a893a253ba43a352a79184712130a2b632a5a395a574a1748193b253a253ba43a7913270a3959175a394a194a184a574703195b894b8b475a791b7819571857194718471b1759175a19471548193b753947154714371534195b894b8b4759175715495739173b78185715471437195b84375b17571549783b973b753857154715371))).map Grid.toRows)
private def box27923_4_gram25_run0 : Option (Grid 12) := box27923_4_gram25_run0Rows.map Grid.ofRows
private theorem box27923_4_gram25_run0_eq : (box27923_4_gram23_right.bind (run row27923Orientation.signs 32 0xba62ba52a532a28182713271a5212130321032b7a2b6b2a632a5a395a184a574a893a253ba43a352a79184712130a2b632a5a395a574a1748193b253a253ba43a7913270a3959175a394a194a184a574703195b894b8b475a791b7819571857194718471b1759175a19471548193b753947154714371534195b894b8b4759175715495739173b78185715471437195b84375b17571549783b973b753857154715371)) = box27923_4_gram25_run0 := by decide +kernel

private def box27923_4_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_4_gram25_run0.bind (run row27923Orientation.signs 32 0xba62ba52a532a28182713271a5212130321032b7a2b6b2a632a5a395a184a574a893a253ba43a352a79184712130a2b632a5a395a574a1748193b253a253ba43a7913270a3959175a394a194a184a574703195b894b8b475a791b781957185719471))).map Grid.toRows)
private def box27923_4_gram25_run32 : Option (Grid 12) := box27923_4_gram25_run32Rows.map Grid.ofRows
private theorem box27923_4_gram25_run32_eq : (box27923_4_gram25_run0.bind (run row27923Orientation.signs 32 0xba62ba52a532a28182713271a5212130321032b7a2b6b2a632a5a395a184a574a893a253ba43a352a79184712130a2b632a5a395a574a1748193b253a253ba43a7913270a3959175a394a194a184a574703195b894b8b475a791b781957185719471)) = box27923_4_gram25_run32 := by decide +kernel

private def box27923_4_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_4_gram25_run32.bind (run row27923Orientation.signs 17 0xba62ba52a532a28182713271a5212130321032b7a2b6b2a632a5a395a184a574a893))).map Grid.toRows)
private def box27923_4_gram25_run64 : Option (Grid 12) := box27923_4_gram25_run64Rows.map Grid.ofRows
private theorem box27923_4_gram25_run64_eq : (box27923_4_gram25_run32.bind (run row27923Orientation.signs 17 0xba62ba52a532a28182713271a5212130321032b7a2b6b2a632a5a395a184a574a893)) = box27923_4_gram25_run64 := by decide +kernel

private theorem box27923_4_gram25_run : box27923_4_gram23_right.bind (run row27923Orientation.signs 81 0xba62ba52a532a28182713271a5212130321032b7a2b6b2a632a5a395a184a574a893a253ba43a352a79184712130a2b632a5a395a574a1748193b253a253ba43a7913270a3959175a394a194a184a574703195b894b8b475a791b7819571857194718471b1759175a19471548193b753947154714371534195b894b8b4759175715495739173b78185715471437195b84375b17571549783b973b753857154715371) = box27923_4_gram25_run64 :=
  run_from_eq row27923Orientation.signs 32 49 0xba62ba52a532a28182713271a5212130321032b7a2b6b2a632a5a395a184a574a893a253ba43a352a79184712130a2b632a5a395a574a1748193b253a253ba43a7913270a3959175a394a194a184a574703195b894b8b475a791b7819571857194718471b1759175a19471548193b753947154714371534195b894b8b4759175715495739173b78185715471437195b84375b17571549783b973b753857154715371 box27923_4_gram25_run0_eq (run_from_eq row27923Orientation.signs 32 17 0xba62ba52a532a28182713271a5212130321032b7a2b6b2a632a5a395a184a574a893a253ba43a352a79184712130a2b632a5a395a574a1748193b253a253ba43a7913270a3959175a394a194a184a574703195b894b8b475a791b781957185719471 box27923_4_gram25_run32_eq (box27923_4_gram25_run64_eq))

def box27923_4_gram25 : Tree 12 := .close 81 0xba62ba52a532a28182713271a5212130321032b7a2b6b2a632a5a395a184a574a893a253ba43a352a79184712130a2b632a5a395a574a1748193b253a253ba43a7913270a3959175a394a194a184a574703195b894b8b475a791b7819571857194718471b1759175a19471548193b753947154714371534195b894b8b4759175715495739173b78185715471437195b84375b17571549783b973b753857154715371
private theorem box27923_4_gram25_checked : box27923_4_gram25.checkToFrom row27923Orientation.signs (fun _ => false) box27923_4_gram23_right = true :=
  Tree.checkToFrom_close_eq box27923_4_gram25_run (by decide +kernel)

def box27923_4_gram23 : Tree 12 := .split 17 0x715454717154547173b87154b7535471b78571548571547171545471854171545471 3 7 (71756470271784) box27923_4_gram24 box27923_4_gram25
private theorem box27923_4_gram23_checked : box27923_4_gram23.checkToFrom row27923Orientation.signs (fun _ => false) box27923_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box27923_4_gram23_run box27923_4_gram23_left_eq box27923_4_gram23_right_eq box27923_4_gram24_checked box27923_4_gram25_checked

def box27923_4_gram3 : Tree 12 := .split 0 0x0 1 7 (-64837470614227) box27923_4_gram4 box27923_4_gram23
theorem box27923_4_gram3_checked : box27923_4_gram3.checkToFrom row27923Orientation.signs (fun _ => false) box27923_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box27923_4_gram3_run box27923_4_gram3_left_eq box27923_4_gram3_right_eq box27923_4_gram4_checked box27923_4_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
