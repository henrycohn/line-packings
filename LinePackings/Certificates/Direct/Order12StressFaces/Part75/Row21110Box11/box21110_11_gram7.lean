module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box11.Bounds

/-! # Gram checks for row 21110 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21110_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_11_gram6_left.bind (run row21110Orientation.signs 9 0x634090419132927392539573735175207120))).map Grid.toRows)
private def box21110_11_gram7_run0 : Option (Grid 12) := box21110_11_gram7_run0Rows.map Grid.ofRows
private theorem box21110_11_gram7_run0_eq : (box21110_11_gram6_left.bind (run row21110Orientation.signs 9 0x634090419132927392539573735175207120)) = box21110_11_gram7_run0 := by decide +kernel

private theorem box21110_11_gram7_run : box21110_11_gram6_left.bind (run row21110Orientation.signs 9 0x634090419132927392539573735175207120) = box21110_11_gram7_run0 :=
  box21110_11_gram7_run0_eq

private def box21110_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_11_gram7_run0 0 0 1 2 (69939485011014) false).map Grid.toRows)
private def box21110_11_gram7_left : Option (Grid 12) := box21110_11_gram7_leftRows.map Grid.ofRows
private theorem box21110_11_gram7_left_eq : splitChild? row21110Orientation.signs box21110_11_gram7_run0 0 0 1 2 (69939485011014) false = box21110_11_gram7_left := by decide +kernel

private def box21110_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_11_gram7_run0 0 0 1 2 (69939485011014) true).map Grid.toRows)
private def box21110_11_gram7_right : Option (Grid 12) := box21110_11_gram7_rightRows.map Grid.ofRows
private theorem box21110_11_gram7_right_eq : splitChild? row21110Orientation.signs box21110_11_gram7_run0 0 0 1 2 (69939485011014) true = box21110_11_gram7_right := by decide +kernel

private def box21110_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_11_gram7_left.bind (run row21110Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21110_11_gram8_run0 : Option (Grid 12) := box21110_11_gram8_run0Rows.map Grid.ofRows
private theorem box21110_11_gram8_run0_eq : (box21110_11_gram7_left.bind (run row21110Orientation.signs 2 0x31203251)) = box21110_11_gram8_run0 := by decide +kernel

private theorem box21110_11_gram8_run : box21110_11_gram7_left.bind (run row21110Orientation.signs 2 0x31203251) = box21110_11_gram8_run0 :=
  box21110_11_gram8_run0_eq

def box21110_11_gram8 : Tree 12 := .close 2 0x31203251
private theorem box21110_11_gram8_checked : box21110_11_gram8.checkToFrom row21110Orientation.signs (fun _ => false) box21110_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box21110_11_gram8_run (by decide +kernel)

private def box21110_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_11_gram7_right.bind (run row21110Orientation.signs 32 0x937093409073904373909370934070949074749073907094907473649354764295327690749096406340748592739073605293429042927374536543853275328271543182314231762173215321712042103210))).map Grid.toRows)
private def box21110_11_gram9_run0 : Option (Grid 12) := box21110_11_gram9_run0Rows.map Grid.ofRows
private theorem box21110_11_gram9_run0_eq : (box21110_11_gram7_right.bind (run row21110Orientation.signs 32 0x937093409073904373909370934070949074749073907094907473649354764295327690749096406340748592739073605293429042927374536543853275328271543182314231762173215321712042103210)) = box21110_11_gram9_run0 := by decide +kernel

private def box21110_11_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_11_gram9_run0.bind (run row21110Orientation.signs 10 0x9370934090739043739093709340709490747490))).map Grid.toRows)
private def box21110_11_gram9_run32 : Option (Grid 12) := box21110_11_gram9_run32Rows.map Grid.ofRows
private theorem box21110_11_gram9_run32_eq : (box21110_11_gram9_run0.bind (run row21110Orientation.signs 10 0x9370934090739043739093709340709490747490)) = box21110_11_gram9_run32 := by decide +kernel

private theorem box21110_11_gram9_run : box21110_11_gram7_right.bind (run row21110Orientation.signs 42 0x937093409073904373909370934070949074749073907094907473649354764295327690749096406340748592739073605293429042927374536543853275328271543182314231762173215321712042103210) = box21110_11_gram9_run32 :=
  run_from_eq row21110Orientation.signs 32 10 0x937093409073904373909370934070949074749073907094907473649354764295327690749096406340748592739073605293429042927374536543853275328271543182314231762173215321712042103210 box21110_11_gram9_run0_eq (box21110_11_gram9_run32_eq)

def box21110_11_gram9 : Tree 12 := .close 42 0x937093409073904373909370934070949074749073907094907473649354764295327690749096406340748592739073605293429042927374536543853275328271543182314231762173215321712042103210
private theorem box21110_11_gram9_checked : box21110_11_gram9.checkToFrom row21110Orientation.signs (fun _ => false) box21110_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box21110_11_gram9_run (by decide +kernel)

def box21110_11_gram7 : Tree 12 := .split 9 0x634090419132927392539573735175207120 1 2 (69939485011014) box21110_11_gram8 box21110_11_gram9
theorem box21110_11_gram7_checked : box21110_11_gram7.checkToFrom row21110Orientation.signs (fun _ => false) box21110_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box21110_11_gram7_run box21110_11_gram7_left_eq box21110_11_gram7_right_eq box21110_11_gram8_checked box21110_11_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
