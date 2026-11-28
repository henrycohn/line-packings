module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27517Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27517Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27517 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27517_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27517Pattern row27517Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box27517_9_start : Option (Grid 12) := box27517_9_startRows.map Grid.ofRows
private theorem box27517_9_start_eq : (some (angleStart row27517Pattern row27517Cuts (207851678114774, 208221114021707))) = box27517_9_start := by decide +kernel

private def box27517_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_9_start.bind (run row27517Orientation.signs 4 0xb3975481b2615261))).map Grid.toRows)
private def box27517_9_gram0_run0 : Option (Grid 12) := box27517_9_gram0_run0Rows.map Grid.ofRows
private theorem box27517_9_gram0_run0_eq : (box27517_9_start.bind (run row27517Orientation.signs 4 0xb3975481b2615261)) = box27517_9_gram0_run0 := by decide +kernel

private theorem box27517_9_gram0_run : box27517_9_start.bind (run row27517Orientation.signs 4 0xb3975481b2615261) = box27517_9_gram0_run0 :=
  box27517_9_gram0_run0_eq

private def box27517_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_9_gram0_run0 0 0 4 10 (115688162351394) false).map Grid.toRows)
private def box27517_9_gram0_left : Option (Grid 12) := box27517_9_gram0_leftRows.map Grid.ofRows
private theorem box27517_9_gram0_left_eq : splitChild? row27517Orientation.signs box27517_9_gram0_run0 0 0 4 10 (115688162351394) false = box27517_9_gram0_left := by decide +kernel

private def box27517_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_9_gram0_run0 0 0 4 10 (115688162351394) true).map Grid.toRows)
private def box27517_9_gram0_right : Option (Grid 12) := box27517_9_gram0_rightRows.map Grid.ofRows
private theorem box27517_9_gram0_right_eq : splitChild? row27517Orientation.signs box27517_9_gram0_run0 0 0 4 10 (115688162351394) true = box27517_9_gram0_right := by decide +kernel

private def box27517_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_9_gram0_left.bind (run row27517Orientation.signs 1 0x42a7))).map Grid.toRows)
private def box27517_9_gram1_run0 : Option (Grid 12) := box27517_9_gram1_run0Rows.map Grid.ofRows
private theorem box27517_9_gram1_run0_eq : (box27517_9_gram0_left.bind (run row27517Orientation.signs 1 0x42a7)) = box27517_9_gram1_run0 := by decide +kernel

private theorem box27517_9_gram1_run : box27517_9_gram0_left.bind (run row27517Orientation.signs 1 0x42a7) = box27517_9_gram1_run0 :=
  box27517_9_gram1_run0_eq

private def box27517_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_9_gram1_run0 0 0 4 11 (-97631010656134) false).map Grid.toRows)
private def box27517_9_gram1_left : Option (Grid 12) := box27517_9_gram1_leftRows.map Grid.ofRows
private theorem box27517_9_gram1_left_eq : splitChild? row27517Orientation.signs box27517_9_gram1_run0 0 0 4 11 (-97631010656134) false = box27517_9_gram1_left := by decide +kernel

private def box27517_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_9_gram1_run0 0 0 4 11 (-97631010656134) true).map Grid.toRows)
private def box27517_9_gram1_right : Option (Grid 12) := box27517_9_gram1_rightRows.map Grid.ofRows
private theorem box27517_9_gram1_right_eq : splitChild? row27517Orientation.signs box27517_9_gram1_run0 0 0 4 11 (-97631010656134) true = box27517_9_gram1_right := by decide +kernel

private def box27517_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_9_gram1_left.bind (run row27517Orientation.signs 11 0x92b696b4b264b431543143b942b6a1b5b094b184b041))).map Grid.toRows)
private def box27517_9_gram2_run0 : Option (Grid 12) := box27517_9_gram2_run0Rows.map Grid.ofRows
private theorem box27517_9_gram2_run0_eq : (box27517_9_gram1_left.bind (run row27517Orientation.signs 11 0x92b696b4b264b431543143b942b6a1b5b094b184b041)) = box27517_9_gram2_run0 := by decide +kernel

private theorem box27517_9_gram2_run : box27517_9_gram1_left.bind (run row27517Orientation.signs 11 0x92b696b4b264b431543143b942b6a1b5b094b184b041) = box27517_9_gram2_run0 :=
  box27517_9_gram2_run0_eq

private def box27517_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_9_gram2_run0 0 0 4 10 (72656125637078) false).map Grid.toRows)
private def box27517_9_gram2_left : Option (Grid 12) := box27517_9_gram2_leftRows.map Grid.ofRows
private theorem box27517_9_gram2_left_eq : splitChild? row27517Orientation.signs box27517_9_gram2_run0 0 0 4 10 (72656125637078) false = box27517_9_gram2_left := by decide +kernel

private def box27517_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_9_gram2_run0 0 0 4 10 (72656125637078) true).map Grid.toRows)
private def box27517_9_gram2_right : Option (Grid 12) := box27517_9_gram2_rightRows.map Grid.ofRows
private theorem box27517_9_gram2_right_eq : splitChild? row27517Orientation.signs box27517_9_gram2_run0 0 0 4 10 (72656125637078) true = box27517_9_gram2_right := by decide +kernel

private def box27517_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_9_gram2_left.bind (run row27517Orientation.signs 24 0x321021baa1b5b1a53295b264a1b2b1a2b4622130321052ba329552a421a4b264a264926496727642924054ba42a742a6))).map Grid.toRows)
private def box27517_9_gram3_run0 : Option (Grid 12) := box27517_9_gram3_run0Rows.map Grid.ofRows
private theorem box27517_9_gram3_run0_eq : (box27517_9_gram2_left.bind (run row27517Orientation.signs 24 0x321021baa1b5b1a53295b264a1b2b1a2b4622130321052ba329552a421a4b264a264926496727642924054ba42a742a6)) = box27517_9_gram3_run0 := by decide +kernel

private theorem box27517_9_gram3_run : box27517_9_gram2_left.bind (run row27517Orientation.signs 24 0x321021baa1b5b1a53295b264a1b2b1a2b4622130321052ba329552a421a4b264a264926496727642924054ba42a742a6) = box27517_9_gram3_run0 :=
  box27517_9_gram3_run0_eq

def box27517_9_gram3 : Tree 12 := .close 24 0x321021baa1b5b1a53295b264a1b2b1a2b4622130321052ba329552a421a4b264a264926496727642924054ba42a742a6
private theorem box27517_9_gram3_checked : box27517_9_gram3.checkToFrom row27517Orientation.signs (fun _ => false) box27517_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box27517_9_gram3_run (by decide +kernel)

private def box27517_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_9_gram2_right.bind (run row27517Orientation.signs 20 0x6094906460a2a6b1a0514031a1b5b1a5438596b485a4a4b150b1b4a154ba84a7a1b5b1a5a1b4a0b4))).map Grid.toRows)
private def box27517_9_gram4_run0 : Option (Grid 12) := box27517_9_gram4_run0Rows.map Grid.ofRows
private theorem box27517_9_gram4_run0_eq : (box27517_9_gram2_right.bind (run row27517Orientation.signs 20 0x6094906460a2a6b1a0514031a1b5b1a5438596b485a4a4b150b1b4a154ba84a7a1b5b1a5a1b4a0b4)) = box27517_9_gram4_run0 := by decide +kernel

private theorem box27517_9_gram4_run : box27517_9_gram2_right.bind (run row27517Orientation.signs 20 0x6094906460a2a6b1a0514031a1b5b1a5438596b485a4a4b150b1b4a154ba84a7a1b5b1a5a1b4a0b4) = box27517_9_gram4_run0 :=
  box27517_9_gram4_run0_eq

def box27517_9_gram4 : Tree 12 := .close 20 0x6094906460a2a6b1a0514031a1b5b1a5438596b485a4a4b150b1b4a154ba84a7a1b5b1a5a1b4a0b4
private theorem box27517_9_gram4_checked : box27517_9_gram4.checkToFrom row27517Orientation.signs (fun _ => false) box27517_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box27517_9_gram4_run (by decide +kernel)

def box27517_9_gram2 : Tree 12 := .split 11 0x92b696b4b264b431543143b942b6a1b5b094b184b041 4 10 (72656125637078) box27517_9_gram3 box27517_9_gram4
private theorem box27517_9_gram2_checked : box27517_9_gram2.checkToFrom row27517Orientation.signs (fun _ => false) box27517_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box27517_9_gram2_run box27517_9_gram2_left_eq box27517_9_gram2_right_eq box27517_9_gram3_checked box27517_9_gram4_checked

private def box27517_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_9_gram1_right.bind (run row27517Orientation.signs 2 0xb06196b4))).map Grid.toRows)
private def box27517_9_gram5_run0 : Option (Grid 12) := box27517_9_gram5_run0Rows.map Grid.ofRows
private theorem box27517_9_gram5_run0_eq : (box27517_9_gram1_right.bind (run row27517Orientation.signs 2 0xb06196b4)) = box27517_9_gram5_run0 := by decide +kernel

private theorem box27517_9_gram5_run : box27517_9_gram1_right.bind (run row27517Orientation.signs 2 0xb06196b4) = box27517_9_gram5_run0 :=
  box27517_9_gram5_run0_eq

private def box27517_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_9_gram5_run0 0 0 4 10 (72656125637078) false).map Grid.toRows)
private def box27517_9_gram5_left : Option (Grid 12) := box27517_9_gram5_leftRows.map Grid.ofRows
private theorem box27517_9_gram5_left_eq : splitChild? row27517Orientation.signs box27517_9_gram5_run0 0 0 4 10 (72656125637078) false = box27517_9_gram5_left := by decide +kernel

private def box27517_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_9_gram5_run0 0 0 4 10 (72656125637078) true).map Grid.toRows)
private def box27517_9_gram5_right : Option (Grid 12) := box27517_9_gram5_rightRows.map Grid.ofRows
private theorem box27517_9_gram5_right_eq : splitChild? row27517Orientation.signs box27517_9_gram5_run0 0 0 4 10 (72656125637078) true = box27517_9_gram5_right := by decide +kernel

private def box27517_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_9_gram5_left.bind (run row27517Orientation.signs 23 0x973273203210329792733270213073203210709221303210329552a421a49764a2649264a472764254ba42a742a6))).map Grid.toRows)
private def box27517_9_gram6_run0 : Option (Grid 12) := box27517_9_gram6_run0Rows.map Grid.ofRows
private theorem box27517_9_gram6_run0_eq : (box27517_9_gram5_left.bind (run row27517Orientation.signs 23 0x973273203210329792733270213073203210709221303210329552a421a49764a2649264a472764254ba42a742a6)) = box27517_9_gram6_run0 := by decide +kernel

private theorem box27517_9_gram6_run : box27517_9_gram5_left.bind (run row27517Orientation.signs 23 0x973273203210329792733270213073203210709221303210329552a421a49764a2649264a472764254ba42a742a6) = box27517_9_gram6_run0 :=
  box27517_9_gram6_run0_eq

def box27517_9_gram6 : Tree 12 := .close 23 0x973273203210329792733270213073203210709221303210329552a421a49764a2649264a472764254ba42a742a6
private theorem box27517_9_gram6_checked : box27517_9_gram6.checkToFrom row27517Orientation.signs (fun _ => false) box27517_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box27517_9_gram6_run (by decide +kernel)

private def box27517_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_9_gram5_right.bind (run row27517Orientation.signs 12 0xa1b5b1a5a1b5b1a5a1b5b1a5a1b5b1a5a1848054548184a7))).map Grid.toRows)
private def box27517_9_gram7_run0 : Option (Grid 12) := box27517_9_gram7_run0Rows.map Grid.ofRows
private theorem box27517_9_gram7_run0_eq : (box27517_9_gram5_right.bind (run row27517Orientation.signs 12 0xa1b5b1a5a1b5b1a5a1b5b1a5a1b5b1a5a1848054548184a7)) = box27517_9_gram7_run0 := by decide +kernel

private theorem box27517_9_gram7_run : box27517_9_gram5_right.bind (run row27517Orientation.signs 12 0xa1b5b1a5a1b5b1a5a1b5b1a5a1b5b1a5a1848054548184a7) = box27517_9_gram7_run0 :=
  box27517_9_gram7_run0_eq

private def box27517_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_9_gram7_run0 0 0 4 11 (-61563490530616) false).map Grid.toRows)
private def box27517_9_gram7_left : Option (Grid 12) := box27517_9_gram7_leftRows.map Grid.ofRows
private theorem box27517_9_gram7_left_eq : splitChild? row27517Orientation.signs box27517_9_gram7_run0 0 0 4 11 (-61563490530616) false = box27517_9_gram7_left := by decide +kernel

private def box27517_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_9_gram7_run0 0 0 4 11 (-61563490530616) true).map Grid.toRows)
private def box27517_9_gram7_right : Option (Grid 12) := box27517_9_gram7_rightRows.map Grid.ofRows
private theorem box27517_9_gram7_right_eq : splitChild? row27517Orientation.signs box27517_9_gram7_run0 0 0 4 11 (-61563490530616) true = box27517_9_gram7_right := by decide +kernel

private def box27517_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_9_gram7_left.bind (run row27517Orientation.signs 8 0xa0512160a0626094a084a0b171b4b094))).map Grid.toRows)
private def box27517_9_gram8_run0 : Option (Grid 12) := box27517_9_gram8_run0Rows.map Grid.ofRows
private theorem box27517_9_gram8_run0_eq : (box27517_9_gram7_left.bind (run row27517Orientation.signs 8 0xa0512160a0626094a084a0b171b4b094)) = box27517_9_gram8_run0 := by decide +kernel

private theorem box27517_9_gram8_run : box27517_9_gram7_left.bind (run row27517Orientation.signs 8 0xa0512160a0626094a084a0b171b4b094) = box27517_9_gram8_run0 :=
  box27517_9_gram8_run0_eq

private def box27517_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_9_gram8_run0 0 0 4 10 (94172143994236) false).map Grid.toRows)
private def box27517_9_gram8_left : Option (Grid 12) := box27517_9_gram8_leftRows.map Grid.ofRows
private theorem box27517_9_gram8_left_eq : splitChild? row27517Orientation.signs box27517_9_gram8_run0 0 0 4 10 (94172143994236) false = box27517_9_gram8_left := by decide +kernel

private def box27517_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_9_gram8_run0 0 0 4 10 (94172143994236) true).map Grid.toRows)
private def box27517_9_gram8_right : Option (Grid 12) := box27517_9_gram8_rightRows.map Grid.ofRows
private theorem box27517_9_gram8_right_eq : splitChild? row27517Orientation.signs box27517_9_gram8_run0 0 0 4 10 (94172143994236) true = box27517_9_gram8_right := by decide +kernel

private def box27517_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_9_gram8_left.bind (run row27517Orientation.signs 32 0x3210329792b621a6a1b5b1a561949764a6b1b2a1b26192a021a0a94073a892b6a1b5b1a591b476a461949184986498538672a062a6b1a051a34191b7a1b5b1a5438576a485a482a481a471a46094a184a6b176b154a140a15481a05184a742a7a1b5b1a585a481a471a450a4a184))).map Grid.toRows)
private def box27517_9_gram9_run0 : Option (Grid 12) := box27517_9_gram9_run0Rows.map Grid.ofRows
private theorem box27517_9_gram9_run0_eq : (box27517_9_gram8_left.bind (run row27517Orientation.signs 32 0x3210329792b621a6a1b5b1a561949764a6b1b2a1b26192a021a0a94073a892b6a1b5b1a591b476a461949184986498538672a062a6b1a051a34191b7a1b5b1a5438576a485a482a481a471a46094a184a6b176b154a140a15481a05184a742a7a1b5b1a585a481a471a450a4a184)) = box27517_9_gram9_run0 := by decide +kernel

private def box27517_9_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_9_gram9_run0.bind (run row27517Orientation.signs 23 0x3210329792b621a6a1b5b1a561949764a6b1b2a1b26192a021a0a94073a892b6a1b5b1a591b476a4619491849864))).map Grid.toRows)
private def box27517_9_gram9_run32 : Option (Grid 12) := box27517_9_gram9_run32Rows.map Grid.ofRows
private theorem box27517_9_gram9_run32_eq : (box27517_9_gram9_run0.bind (run row27517Orientation.signs 23 0x3210329792b621a6a1b5b1a561949764a6b1b2a1b26192a021a0a94073a892b6a1b5b1a591b476a4619491849864)) = box27517_9_gram9_run32 := by decide +kernel

private theorem box27517_9_gram9_run : box27517_9_gram8_left.bind (run row27517Orientation.signs 55 0x3210329792b621a6a1b5b1a561949764a6b1b2a1b26192a021a0a94073a892b6a1b5b1a591b476a461949184986498538672a062a6b1a051a34191b7a1b5b1a5438576a485a482a481a471a46094a184a6b176b154a140a15481a05184a742a7a1b5b1a585a481a471a450a4a184) = box27517_9_gram9_run32 :=
  run_from_eq row27517Orientation.signs 32 23 0x3210329792b621a6a1b5b1a561949764a6b1b2a1b26192a021a0a94073a892b6a1b5b1a591b476a461949184986498538672a062a6b1a051a34191b7a1b5b1a5438576a485a482a481a471a46094a184a6b176b154a140a15481a05184a742a7a1b5b1a585a481a471a450a4a184 box27517_9_gram9_run0_eq (box27517_9_gram9_run32_eq)

def box27517_9_gram9 : Tree 12 := .close 55 0x3210329792b621a6a1b5b1a561949764a6b1b2a1b26192a021a0a94073a892b6a1b5b1a591b476a461949184986498538672a062a6b1a051a34191b7a1b5b1a5438576a485a482a481a471a46094a184a6b176b154a140a15481a05184a742a7a1b5b1a585a481a471a450a4a184
private theorem box27517_9_gram9_checked : box27517_9_gram9.checkToFrom row27517Orientation.signs (fun _ => false) box27517_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box27517_9_gram9_run (by decide +kernel)

private def box27517_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_9_gram8_right.bind (run row27517Orientation.signs 32 0x70646072706276b170b1b7a140a1a481b081b871a0518031762121a071a884a781a7a1b5b1a571a46094a184a062a6b1b7a140a1a481a05171a884a781a7a1b5b1a571a450a4a184))).map Grid.toRows)
private def box27517_9_gram10_run0 : Option (Grid 12) := box27517_9_gram10_run0Rows.map Grid.ofRows
private theorem box27517_9_gram10_run0_eq : (box27517_9_gram8_right.bind (run row27517Orientation.signs 32 0x70646072706276b170b1b7a140a1a481b081b871a0518031762121a071a884a781a7a1b5b1a571a46094a184a062a6b1b7a140a1a481a05171a884a781a7a1b5b1a571a450a4a184)) = box27517_9_gram10_run0 := by decide +kernel

private def box27517_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_9_gram10_run0.bind (run row27517Orientation.signs 4 0x70646072706276b1))).map Grid.toRows)
private def box27517_9_gram10_run32 : Option (Grid 12) := box27517_9_gram10_run32Rows.map Grid.ofRows
private theorem box27517_9_gram10_run32_eq : (box27517_9_gram10_run0.bind (run row27517Orientation.signs 4 0x70646072706276b1)) = box27517_9_gram10_run32 := by decide +kernel

private theorem box27517_9_gram10_run : box27517_9_gram8_right.bind (run row27517Orientation.signs 36 0x70646072706276b170b1b7a140a1a481b081b871a0518031762121a071a884a781a7a1b5b1a571a46094a184a062a6b1b7a140a1a481a05171a884a781a7a1b5b1a571a450a4a184) = box27517_9_gram10_run32 :=
  run_from_eq row27517Orientation.signs 32 4 0x70646072706276b170b1b7a140a1a481b081b871a0518031762121a071a884a781a7a1b5b1a571a46094a184a062a6b1b7a140a1a481a05171a884a781a7a1b5b1a571a450a4a184 box27517_9_gram10_run0_eq (box27517_9_gram10_run32_eq)

def box27517_9_gram10 : Tree 12 := .close 36 0x70646072706276b170b1b7a140a1a481b081b871a0518031762121a071a884a781a7a1b5b1a571a46094a184a062a6b1b7a140a1a481a05171a884a781a7a1b5b1a571a450a4a184
private theorem box27517_9_gram10_checked : box27517_9_gram10.checkToFrom row27517Orientation.signs (fun _ => false) box27517_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box27517_9_gram10_run (by decide +kernel)

def box27517_9_gram8 : Tree 12 := .split 8 0xa0512160a0626094a084a0b171b4b094 4 10 (94172143994236) box27517_9_gram9 box27517_9_gram10
private theorem box27517_9_gram8_checked : box27517_9_gram8.checkToFrom row27517Orientation.signs (fun _ => false) box27517_9_gram7_left = true :=
  Tree.checkToFrom_split_eq box27517_9_gram8_run box27517_9_gram8_left_eq box27517_9_gram8_right_eq box27517_9_gram9_checked box27517_9_gram10_checked

private def box27517_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_9_gram7_right.bind (run row27517Orientation.signs 1 0x96b4))).map Grid.toRows)
private def box27517_9_gram11_run0 : Option (Grid 12) := box27517_9_gram11_run0Rows.map Grid.ofRows
private theorem box27517_9_gram11_run0_eq : (box27517_9_gram7_right.bind (run row27517Orientation.signs 1 0x96b4)) = box27517_9_gram11_run0 := by decide +kernel

private theorem box27517_9_gram11_run : box27517_9_gram7_right.bind (run row27517Orientation.signs 1 0x96b4) = box27517_9_gram11_run0 :=
  box27517_9_gram11_run0_eq

def box27517_9_gram11 : Tree 12 := .close 1 0x96b4
private theorem box27517_9_gram11_checked : box27517_9_gram11.checkToFrom row27517Orientation.signs (fun _ => false) box27517_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box27517_9_gram11_run (by decide +kernel)

def box27517_9_gram7 : Tree 12 := .split 12 0xa1b5b1a5a1b5b1a5a1b5b1a5a1b5b1a5a1848054548184a7 4 11 (-61563490530616) box27517_9_gram8 box27517_9_gram11
private theorem box27517_9_gram7_checked : box27517_9_gram7.checkToFrom row27517Orientation.signs (fun _ => false) box27517_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box27517_9_gram7_run box27517_9_gram7_left_eq box27517_9_gram7_right_eq box27517_9_gram8_checked box27517_9_gram11_checked

def box27517_9_gram5 : Tree 12 := .split 2 0xb06196b4 4 10 (72656125637078) box27517_9_gram6 box27517_9_gram7
private theorem box27517_9_gram5_checked : box27517_9_gram5.checkToFrom row27517Orientation.signs (fun _ => false) box27517_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box27517_9_gram5_run box27517_9_gram5_left_eq box27517_9_gram5_right_eq box27517_9_gram6_checked box27517_9_gram7_checked

def box27517_9_gram1 : Tree 12 := .split 1 0x42a7 4 11 (-97631010656134) box27517_9_gram2 box27517_9_gram5
private theorem box27517_9_gram1_checked : box27517_9_gram1.checkToFrom row27517Orientation.signs (fun _ => false) box27517_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box27517_9_gram1_run box27517_9_gram1_left_eq box27517_9_gram1_right_eq box27517_9_gram2_checked box27517_9_gram5_checked

private def box27517_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_9_gram0_right.bind (run row27517Orientation.signs 8 0xa1b5b1a5b4a1a1b5b1a5a1b5b1a5a164))).map Grid.toRows)
private def box27517_9_gram12_run0 : Option (Grid 12) := box27517_9_gram12_run0Rows.map Grid.ofRows
private theorem box27517_9_gram12_run0_eq : (box27517_9_gram0_right.bind (run row27517Orientation.signs 8 0xa1b5b1a5b4a1a1b5b1a5a1b5b1a5a164)) = box27517_9_gram12_run0 := by decide +kernel

private theorem box27517_9_gram12_run : box27517_9_gram0_right.bind (run row27517Orientation.signs 8 0xa1b5b1a5b4a1a1b5b1a5a1b5b1a5a164) = box27517_9_gram12_run0 :=
  box27517_9_gram12_run0_eq

private def box27517_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_9_gram12_run0 0 0 4 11 (-67158922014402) false).map Grid.toRows)
private def box27517_9_gram12_left : Option (Grid 12) := box27517_9_gram12_leftRows.map Grid.ofRows
private theorem box27517_9_gram12_left_eq : splitChild? row27517Orientation.signs box27517_9_gram12_run0 0 0 4 11 (-67158922014402) false = box27517_9_gram12_left := by decide +kernel

private def box27517_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_9_gram12_run0 0 0 4 11 (-67158922014402) true).map Grid.toRows)
private def box27517_9_gram12_right : Option (Grid 12) := box27517_9_gram12_rightRows.map Grid.ofRows
private theorem box27517_9_gram12_right_eq : splitChild? row27517Orientation.signs box27517_9_gram12_run0 0 0 4 11 (-67158922014402) true = box27517_9_gram12_right := by decide +kernel

private def box27517_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_9_gram12_left.bind (run row27517Orientation.signs 9 0xa47171a881a7a1b5b1a5a1b471b471a4a4b1))).map Grid.toRows)
private def box27517_9_gram13_run0 : Option (Grid 12) := box27517_9_gram13_run0Rows.map Grid.ofRows
private theorem box27517_9_gram13_run0_eq : (box27517_9_gram12_left.bind (run row27517Orientation.signs 9 0xa47171a881a7a1b5b1a5a1b471b471a4a4b1)) = box27517_9_gram13_run0 := by decide +kernel

private theorem box27517_9_gram13_run : box27517_9_gram12_left.bind (run row27517Orientation.signs 9 0xa47171a881a7a1b5b1a5a1b471b471a4a4b1) = box27517_9_gram13_run0 :=
  box27517_9_gram13_run0_eq

def box27517_9_gram13 : Tree 12 := .close 9 0xa47171a881a7a1b5b1a5a1b471b471a4a4b1
private theorem box27517_9_gram13_checked : box27517_9_gram13.checkToFrom row27517Orientation.signs (fun _ => false) box27517_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box27517_9_gram13_run (by decide +kernel)

private def box27517_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_9_gram12_right.bind (run row27517Orientation.signs 2 0x94b696b4))).map Grid.toRows)
private def box27517_9_gram14_run0 : Option (Grid 12) := box27517_9_gram14_run0Rows.map Grid.ofRows
private theorem box27517_9_gram14_run0_eq : (box27517_9_gram12_right.bind (run row27517Orientation.signs 2 0x94b696b4)) = box27517_9_gram14_run0 := by decide +kernel

private theorem box27517_9_gram14_run : box27517_9_gram12_right.bind (run row27517Orientation.signs 2 0x94b696b4) = box27517_9_gram14_run0 :=
  box27517_9_gram14_run0_eq

def box27517_9_gram14 : Tree 12 := .close 2 0x94b696b4
private theorem box27517_9_gram14_checked : box27517_9_gram14.checkToFrom row27517Orientation.signs (fun _ => false) box27517_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box27517_9_gram14_run (by decide +kernel)

def box27517_9_gram12 : Tree 12 := .split 8 0xa1b5b1a5b4a1a1b5b1a5a1b5b1a5a164 4 11 (-67158922014402) box27517_9_gram13 box27517_9_gram14
private theorem box27517_9_gram12_checked : box27517_9_gram12.checkToFrom row27517Orientation.signs (fun _ => false) box27517_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27517_9_gram12_run box27517_9_gram12_left_eq box27517_9_gram12_right_eq box27517_9_gram13_checked box27517_9_gram14_checked

def box27517_9_gram0 : Tree 12 := .split 4 0xb3975481b2615261 4 10 (115688162351394) box27517_9_gram1 box27517_9_gram12
private theorem box27517_9_gram0_checked : box27517_9_gram0.checkToFrom row27517Orientation.signs (fun _ => false) box27517_9_start = true :=
  Tree.checkToFrom_split_eq box27517_9_gram0_run box27517_9_gram0_left_eq box27517_9_gram0_right_eq box27517_9_gram1_checked box27517_9_gram12_checked

def box27517_9 : CoherenceTree 12 := .box box27517_9_gram0

theorem box27517_9_checked : box27517_9.withAngles row27517Pattern row27517Orientation.signs row27517Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27517Pattern) (s := row27517Orientation.signs) (cuts := row27517Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27517_9_gram0)
    box27517_9_start_eq box27517_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
