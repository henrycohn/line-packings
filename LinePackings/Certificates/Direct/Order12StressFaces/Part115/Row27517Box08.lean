module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27517Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27517Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27517 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27517_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27517Pattern row27517Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box27517_8_start : Option (Grid 12) := box27517_8_startRows.map Grid.ofRows
private theorem box27517_8_start_eq : (some (angleStart row27517Pattern row27517Cuts (207482242207841, 207851678114774))) = box27517_8_start := by decide +kernel

private def box27517_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_8_start.bind (run row27517Orientation.signs 8 0xb397a1b5b16598535481b26152618641))).map Grid.toRows)
private def box27517_8_gram0_run0 : Option (Grid 12) := box27517_8_gram0_run0Rows.map Grid.ofRows
private theorem box27517_8_gram0_run0_eq : (box27517_8_start.bind (run row27517Orientation.signs 8 0xb397a1b5b16598535481b26152618641)) = box27517_8_gram0_run0 := by decide +kernel

private theorem box27517_8_gram0_run : box27517_8_start.bind (run row27517Orientation.signs 8 0xb397a1b5b16598535481b26152618641) = box27517_8_gram0_run0 :=
  box27517_8_gram0_run0_eq

private def box27517_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_8_gram0_run0 0 0 4 10 (115619683091268) false).map Grid.toRows)
private def box27517_8_gram0_left : Option (Grid 12) := box27517_8_gram0_leftRows.map Grid.ofRows
private theorem box27517_8_gram0_left_eq : splitChild? row27517Orientation.signs box27517_8_gram0_run0 0 0 4 10 (115619683091268) false = box27517_8_gram0_left := by decide +kernel

private def box27517_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_8_gram0_run0 0 0 4 10 (115619683091268) true).map Grid.toRows)
private def box27517_8_gram0_right : Option (Grid 12) := box27517_8_gram0_rightRows.map Grid.ofRows
private theorem box27517_8_gram0_right_eq : splitChild? row27517Orientation.signs box27517_8_gram0_run0 0 0 4 10 (115619683091268) true = box27517_8_gram0_right := by decide +kernel

private def box27517_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_8_gram0_left.bind (run row27517Orientation.signs 1 0x42a7))).map Grid.toRows)
private def box27517_8_gram1_run0 : Option (Grid 12) := box27517_8_gram1_run0Rows.map Grid.ofRows
private theorem box27517_8_gram1_run0_eq : (box27517_8_gram0_left.bind (run row27517Orientation.signs 1 0x42a7)) = box27517_8_gram1_run0 := by decide +kernel

private theorem box27517_8_gram1_run : box27517_8_gram0_left.bind (run row27517Orientation.signs 1 0x42a7) = box27517_8_gram1_run0 :=
  box27517_8_gram1_run0_eq

private def box27517_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_8_gram1_run0 0 0 4 11 (-98146426819915) false).map Grid.toRows)
private def box27517_8_gram1_left : Option (Grid 12) := box27517_8_gram1_leftRows.map Grid.ofRows
private theorem box27517_8_gram1_left_eq : splitChild? row27517Orientation.signs box27517_8_gram1_run0 0 0 4 11 (-98146426819915) false = box27517_8_gram1_left := by decide +kernel

private def box27517_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_8_gram1_run0 0 0 4 11 (-98146426819915) true).map Grid.toRows)
private def box27517_8_gram1_right : Option (Grid 12) := box27517_8_gram1_rightRows.map Grid.ofRows
private theorem box27517_8_gram1_right_eq : splitChild? row27517Orientation.signs box27517_8_gram1_run0 0 0 4 11 (-98146426819915) true = box27517_8_gram1_right := by decide +kernel

private def box27517_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_8_gram1_left.bind (run row27517Orientation.signs 10 0x926496b4b431543143b942b6a1b5b094b184b041))).map Grid.toRows)
private def box27517_8_gram2_run0 : Option (Grid 12) := box27517_8_gram2_run0Rows.map Grid.ofRows
private theorem box27517_8_gram2_run0_eq : (box27517_8_gram1_left.bind (run row27517Orientation.signs 10 0x926496b4b431543143b942b6a1b5b094b184b041)) = box27517_8_gram2_run0 := by decide +kernel

private theorem box27517_8_gram2_run : box27517_8_gram1_left.bind (run row27517Orientation.signs 10 0x926496b4b431543143b942b6a1b5b094b184b041) = box27517_8_gram2_run0 :=
  box27517_8_gram2_run0_eq

private def box27517_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_8_gram2_run0 0 0 4 10 (72108931745805) false).map Grid.toRows)
private def box27517_8_gram2_left : Option (Grid 12) := box27517_8_gram2_leftRows.map Grid.ofRows
private theorem box27517_8_gram2_left_eq : splitChild? row27517Orientation.signs box27517_8_gram2_run0 0 0 4 10 (72108931745805) false = box27517_8_gram2_left := by decide +kernel

private def box27517_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_8_gram2_run0 0 0 4 10 (72108931745805) true).map Grid.toRows)
private def box27517_8_gram2_right : Option (Grid 12) := box27517_8_gram2_rightRows.map Grid.ofRows
private theorem box27517_8_gram2_right_eq : splitChild? row27517Orientation.signs box27517_8_gram2_run0 0 0 4 10 (72108931745805) true = box27517_8_gram2_right := by decide +kernel

private def box27517_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_8_gram2_left.bind (run row27517Orientation.signs 32 0xb1a6a1b5b1a5a6846184a1b2b1a28672a4727642b2a12130321084a642a6a186a1b5329586a452a421a4b184b864b264a264926496728672a472a6427642924054ba42a7a28742a682a4))).map Grid.toRows)
private def box27517_8_gram3_run0 : Option (Grid 12) := box27517_8_gram3_run0Rows.map Grid.ofRows
private theorem box27517_8_gram3_run0_eq : (box27517_8_gram2_left.bind (run row27517Orientation.signs 32 0xb1a6a1b5b1a5a6846184a1b2b1a28672a4727642b2a12130321084a642a6a186a1b5329586a452a421a4b184b864b264a264926496728672a472a6427642924054ba42a7a28742a682a4)) = box27517_8_gram3_run0 := by decide +kernel

private def box27517_8_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_8_gram3_run0.bind (run row27517Orientation.signs 5 0xb1a6a1b5b1a5a6846184))).map Grid.toRows)
private def box27517_8_gram3_run32 : Option (Grid 12) := box27517_8_gram3_run32Rows.map Grid.ofRows
private theorem box27517_8_gram3_run32_eq : (box27517_8_gram3_run0.bind (run row27517Orientation.signs 5 0xb1a6a1b5b1a5a6846184)) = box27517_8_gram3_run32 := by decide +kernel

private theorem box27517_8_gram3_run : box27517_8_gram2_left.bind (run row27517Orientation.signs 37 0xb1a6a1b5b1a5a6846184a1b2b1a28672a4727642b2a12130321084a642a6a186a1b5329586a452a421a4b184b864b264a264926496728672a472a6427642924054ba42a7a28742a682a4) = box27517_8_gram3_run32 :=
  run_from_eq row27517Orientation.signs 32 5 0xb1a6a1b5b1a5a6846184a1b2b1a28672a4727642b2a12130321084a642a6a186a1b5329586a452a421a4b184b864b264a264926496728672a472a6427642924054ba42a7a28742a682a4 box27517_8_gram3_run0_eq (box27517_8_gram3_run32_eq)

def box27517_8_gram3 : Tree 12 := .close 37 0xb1a6a1b5b1a5a6846184a1b2b1a28672a4727642b2a12130321084a642a6a186a1b5329586a452a421a4b184b864b264a264926496728672a472a6427642924054ba42a7a28742a682a4
private theorem box27517_8_gram3_checked : box27517_8_gram3.checkToFrom row27517Orientation.signs (fun _ => false) box27517_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box27517_8_gram3_run (by decide +kernel)

private def box27517_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_8_gram2_right.bind (run row27517Orientation.signs 17 0x906460a2a6b1a0514031a1b5b1a5438596b4a0b450b1b4a154ba84a7a1b5b1a5a1b4))).map Grid.toRows)
private def box27517_8_gram4_run0 : Option (Grid 12) := box27517_8_gram4_run0Rows.map Grid.ofRows
private theorem box27517_8_gram4_run0_eq : (box27517_8_gram2_right.bind (run row27517Orientation.signs 17 0x906460a2a6b1a0514031a1b5b1a5438596b4a0b450b1b4a154ba84a7a1b5b1a5a1b4)) = box27517_8_gram4_run0 := by decide +kernel

private theorem box27517_8_gram4_run : box27517_8_gram2_right.bind (run row27517Orientation.signs 17 0x906460a2a6b1a0514031a1b5b1a5438596b4a0b450b1b4a154ba84a7a1b5b1a5a1b4) = box27517_8_gram4_run0 :=
  box27517_8_gram4_run0_eq

def box27517_8_gram4 : Tree 12 := .close 17 0x906460a2a6b1a0514031a1b5b1a5438596b4a0b450b1b4a154ba84a7a1b5b1a5a1b4
private theorem box27517_8_gram4_checked : box27517_8_gram4.checkToFrom row27517Orientation.signs (fun _ => false) box27517_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box27517_8_gram4_run (by decide +kernel)

def box27517_8_gram2 : Tree 12 := .split 10 0x926496b4b431543143b942b6a1b5b094b184b041 4 10 (72108931745805) box27517_8_gram3 box27517_8_gram4
private theorem box27517_8_gram2_checked : box27517_8_gram2.checkToFrom row27517Orientation.signs (fun _ => false) box27517_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box27517_8_gram2_run box27517_8_gram2_left_eq box27517_8_gram2_right_eq box27517_8_gram3_checked box27517_8_gram4_checked

private def box27517_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_8_gram1_right.bind (run row27517Orientation.signs 2 0x609496b4))).map Grid.toRows)
private def box27517_8_gram5_run0 : Option (Grid 12) := box27517_8_gram5_run0Rows.map Grid.ofRows
private theorem box27517_8_gram5_run0_eq : (box27517_8_gram1_right.bind (run row27517Orientation.signs 2 0x609496b4)) = box27517_8_gram5_run0 := by decide +kernel

private theorem box27517_8_gram5_run : box27517_8_gram1_right.bind (run row27517Orientation.signs 2 0x609496b4) = box27517_8_gram5_run0 :=
  box27517_8_gram5_run0_eq

private def box27517_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_8_gram5_run0 0 0 4 10 (72108931745805) false).map Grid.toRows)
private def box27517_8_gram5_left : Option (Grid 12) := box27517_8_gram5_leftRows.map Grid.ofRows
private theorem box27517_8_gram5_left_eq : splitChild? row27517Orientation.signs box27517_8_gram5_run0 0 0 4 10 (72108931745805) false = box27517_8_gram5_left := by decide +kernel

private def box27517_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_8_gram5_run0 0 0 4 10 (72108931745805) true).map Grid.toRows)
private def box27517_8_gram5_right : Option (Grid 12) := box27517_8_gram5_rightRows.map Grid.ofRows
private theorem box27517_8_gram5_right_eq : splitChild? row27517Orientation.signs box27517_8_gram5_run0 0 0 4 10 (72108931745805) true = box27517_8_gram5_right := by decide +kernel

private def box27517_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_8_gram5_left.bind (run row27517Orientation.signs 23 0x9732732032109287329582a452a4a27492537092a47221303210329552a421a49764a2649264764254ba42a742a6))).map Grid.toRows)
private def box27517_8_gram6_run0 : Option (Grid 12) := box27517_8_gram6_run0Rows.map Grid.ofRows
private theorem box27517_8_gram6_run0_eq : (box27517_8_gram5_left.bind (run row27517Orientation.signs 23 0x9732732032109287329582a452a4a27492537092a47221303210329552a421a49764a2649264764254ba42a742a6)) = box27517_8_gram6_run0 := by decide +kernel

private theorem box27517_8_gram6_run : box27517_8_gram5_left.bind (run row27517Orientation.signs 23 0x9732732032109287329582a452a4a27492537092a47221303210329552a421a49764a2649264764254ba42a742a6) = box27517_8_gram6_run0 :=
  box27517_8_gram6_run0_eq

def box27517_8_gram6 : Tree 12 := .close 23 0x9732732032109287329582a452a4a27492537092a47221303210329552a421a49764a2649264764254ba42a742a6
private theorem box27517_8_gram6_checked : box27517_8_gram6.checkToFrom row27517Orientation.signs (fun _ => false) box27517_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box27517_8_gram6_run (by decide +kernel)

private def box27517_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_8_gram5_right.bind (run row27517Orientation.signs 32 0x92b6a1b5b1a554a1b2a1a05121a0216050a4a062a084a072706276b165b1a051805171a8a1b5b1a571a47384508454a1a1b5b1a54385a184548184a7a1b5b1a5a184))).map Grid.toRows)
private def box27517_8_gram7_run0 : Option (Grid 12) := box27517_8_gram7_run0Rows.map Grid.ofRows
private theorem box27517_8_gram7_run0_eq : (box27517_8_gram5_right.bind (run row27517Orientation.signs 32 0x92b6a1b5b1a554a1b2a1a05121a0216050a4a062a084a072706276b165b1a051805171a8a1b5b1a571a47384508454a1a1b5b1a54385a184548184a7a1b5b1a5a184)) = box27517_8_gram7_run0 := by decide +kernel

private def box27517_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_8_gram7_run0.bind (run row27517Orientation.signs 1 0x92b6))).map Grid.toRows)
private def box27517_8_gram7_run32 : Option (Grid 12) := box27517_8_gram7_run32Rows.map Grid.ofRows
private theorem box27517_8_gram7_run32_eq : (box27517_8_gram7_run0.bind (run row27517Orientation.signs 1 0x92b6)) = box27517_8_gram7_run32 := by decide +kernel

private theorem box27517_8_gram7_run : box27517_8_gram5_right.bind (run row27517Orientation.signs 33 0x92b6a1b5b1a554a1b2a1a05121a0216050a4a062a084a072706276b165b1a051805171a8a1b5b1a571a47384508454a1a1b5b1a54385a184548184a7a1b5b1a5a184) = box27517_8_gram7_run32 :=
  run_from_eq row27517Orientation.signs 32 1 0x92b6a1b5b1a554a1b2a1a05121a0216050a4a062a084a072706276b165b1a051805171a8a1b5b1a571a47384508454a1a1b5b1a54385a184548184a7a1b5b1a5a184 box27517_8_gram7_run0_eq (box27517_8_gram7_run32_eq)

private def box27517_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_8_gram7_run32 0 0 4 11 (-61276072842083) false).map Grid.toRows)
private def box27517_8_gram7_left : Option (Grid 12) := box27517_8_gram7_leftRows.map Grid.ofRows
private theorem box27517_8_gram7_left_eq : splitChild? row27517Orientation.signs box27517_8_gram7_run32 0 0 4 11 (-61276072842083) false = box27517_8_gram7_left := by decide +kernel

private def box27517_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_8_gram7_run32 0 0 4 11 (-61276072842083) true).map Grid.toRows)
private def box27517_8_gram7_right : Option (Grid 12) := box27517_8_gram7_rightRows.map Grid.ofRows
private theorem box27517_8_gram7_right_eq : splitChild? row27517Orientation.signs box27517_8_gram7_run32 0 0 4 11 (-61276072842083) true = box27517_8_gram7_right := by decide +kernel

private def box27517_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_8_gram7_left.bind (run row27517Orientation.signs 3 0x43b942b68695))).map Grid.toRows)
private def box27517_8_gram8_run0 : Option (Grid 12) := box27517_8_gram8_run0Rows.map Grid.ofRows
private theorem box27517_8_gram8_run0_eq : (box27517_8_gram7_left.bind (run row27517Orientation.signs 3 0x43b942b68695)) = box27517_8_gram8_run0 := by decide +kernel

private theorem box27517_8_gram8_run : box27517_8_gram7_left.bind (run row27517Orientation.signs 3 0x43b942b68695) = box27517_8_gram8_run0 :=
  box27517_8_gram8_run0_eq

private def box27517_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_8_gram8_run0 0 0 4 10 (93864307418536) false).map Grid.toRows)
private def box27517_8_gram8_left : Option (Grid 12) := box27517_8_gram8_leftRows.map Grid.ofRows
private theorem box27517_8_gram8_left_eq : splitChild? row27517Orientation.signs box27517_8_gram8_run0 0 0 4 10 (93864307418536) false = box27517_8_gram8_left := by decide +kernel

private def box27517_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_8_gram8_run0 0 0 4 10 (93864307418536) true).map Grid.toRows)
private def box27517_8_gram8_right : Option (Grid 12) := box27517_8_gram8_rightRows.map Grid.ofRows
private theorem box27517_8_gram8_right_eq : splitChild? row27517Orientation.signs box27517_8_gram8_run0 0 0 4 10 (93864307418536) true = box27517_8_gram8_right := by decide +kernel

private def box27517_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_8_gram8_left.bind (run row27517Orientation.signs 32 0x90649083807360a27062a6b1a2b1b2a140a1b261a051803121a073a8a387a1b5b1a5738576a485a475a481a480a461946094a1849184986498538672a062a6b176b140a15481a051a34191b784a7a1b5b1a5438576a485a482a471a46094a18440a1))).map Grid.toRows)
private def box27517_8_gram9_run0 : Option (Grid 12) := box27517_8_gram9_run0Rows.map Grid.ofRows
private theorem box27517_8_gram9_run0_eq : (box27517_8_gram8_left.bind (run row27517Orientation.signs 32 0x90649083807360a27062a6b1a2b1b2a140a1b261a051803121a073a8a387a1b5b1a5738576a485a475a481a480a461946094a1849184986498538672a062a6b176b140a15481a051a34191b784a7a1b5b1a5438576a485a482a471a46094a18440a1)) = box27517_8_gram9_run0 := by decide +kernel

private def box27517_8_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_8_gram9_run0.bind (run row27517Orientation.signs 17 0x90649083807360a27062a6b1a2b1b2a140a1b261a051803121a073a8a387a1b5b1a5))).map Grid.toRows)
private def box27517_8_gram9_run32 : Option (Grid 12) := box27517_8_gram9_run32Rows.map Grid.ofRows
private theorem box27517_8_gram9_run32_eq : (box27517_8_gram9_run0.bind (run row27517Orientation.signs 17 0x90649083807360a27062a6b1a2b1b2a140a1b261a051803121a073a8a387a1b5b1a5)) = box27517_8_gram9_run32 := by decide +kernel

private theorem box27517_8_gram9_run : box27517_8_gram8_left.bind (run row27517Orientation.signs 49 0x90649083807360a27062a6b1a2b1b2a140a1b261a051803121a073a8a387a1b5b1a5738576a485a475a481a480a461946094a1849184986498538672a062a6b176b140a15481a051a34191b784a7a1b5b1a5438576a485a482a471a46094a18440a1) = box27517_8_gram9_run32 :=
  run_from_eq row27517Orientation.signs 32 17 0x90649083807360a27062a6b1a2b1b2a140a1b261a051803121a073a8a387a1b5b1a5738576a485a475a481a480a461946094a1849184986498538672a062a6b176b140a15481a051a34191b784a7a1b5b1a5438576a485a482a471a46094a18440a1 box27517_8_gram9_run0_eq (box27517_8_gram9_run32_eq)

def box27517_8_gram9 : Tree 12 := .close 49 0x90649083807360a27062a6b1a2b1b2a140a1b261a051803121a073a8a387a1b5b1a5738576a485a475a481a480a461946094a1849184986498538672a062a6b176b140a15481a051a34191b784a7a1b5b1a5438576a485a482a471a46094a18440a1
private theorem box27517_8_gram9_checked : box27517_8_gram9.checkToFrom row27517Orientation.signs (fun _ => false) box27517_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box27517_8_gram9_run (by decide +kernel)

private def box27517_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_8_gram8_right.bind (run row27517Orientation.signs 32 0x3210329792b621a6a1b5b1a5738585a475a46194a184918491749764a6b176b1b7a154a1b2a1a4815481b26121a071a884a781a7a1b5b1a576a471a4a18492a0a940))).map Grid.toRows)
private def box27517_8_gram10_run0 : Option (Grid 12) := box27517_8_gram10_run0Rows.map Grid.ofRows
private theorem box27517_8_gram10_run0_eq : (box27517_8_gram8_right.bind (run row27517Orientation.signs 32 0x3210329792b621a6a1b5b1a5738585a475a46194a184918491749764a6b176b1b7a154a1b2a1a4815481b26121a071a884a781a7a1b5b1a576a471a4a18492a0a940)) = box27517_8_gram10_run0 := by decide +kernel

private def box27517_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_8_gram10_run0.bind (run row27517Orientation.signs 1 0x3210))).map Grid.toRows)
private def box27517_8_gram10_run32 : Option (Grid 12) := box27517_8_gram10_run32Rows.map Grid.ofRows
private theorem box27517_8_gram10_run32_eq : (box27517_8_gram10_run0.bind (run row27517Orientation.signs 1 0x3210)) = box27517_8_gram10_run32 := by decide +kernel

private theorem box27517_8_gram10_run : box27517_8_gram8_right.bind (run row27517Orientation.signs 33 0x3210329792b621a6a1b5b1a5738585a475a46194a184918491749764a6b176b1b7a154a1b2a1a4815481b26121a071a884a781a7a1b5b1a576a471a4a18492a0a940) = box27517_8_gram10_run32 :=
  run_from_eq row27517Orientation.signs 32 1 0x3210329792b621a6a1b5b1a5738585a475a46194a184918491749764a6b176b1b7a154a1b2a1a4815481b26121a071a884a781a7a1b5b1a576a471a4a18492a0a940 box27517_8_gram10_run0_eq (box27517_8_gram10_run32_eq)

def box27517_8_gram10 : Tree 12 := .close 33 0x3210329792b621a6a1b5b1a5738585a475a46194a184918491749764a6b176b1b7a154a1b2a1a4815481b26121a071a884a781a7a1b5b1a576a471a4a18492a0a940
private theorem box27517_8_gram10_checked : box27517_8_gram10.checkToFrom row27517Orientation.signs (fun _ => false) box27517_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box27517_8_gram10_run (by decide +kernel)

def box27517_8_gram8 : Tree 12 := .split 3 0x43b942b68695 4 10 (93864307418536) box27517_8_gram9 box27517_8_gram10
private theorem box27517_8_gram8_checked : box27517_8_gram8.checkToFrom row27517Orientation.signs (fun _ => false) box27517_8_gram7_left = true :=
  Tree.checkToFrom_split_eq box27517_8_gram8_run box27517_8_gram8_left_eq box27517_8_gram8_right_eq box27517_8_gram9_checked box27517_8_gram10_checked

private def box27517_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_8_gram7_right.bind (run row27517Orientation.signs 1 0x96b4))).map Grid.toRows)
private def box27517_8_gram11_run0 : Option (Grid 12) := box27517_8_gram11_run0Rows.map Grid.ofRows
private theorem box27517_8_gram11_run0_eq : (box27517_8_gram7_right.bind (run row27517Orientation.signs 1 0x96b4)) = box27517_8_gram11_run0 := by decide +kernel

private theorem box27517_8_gram11_run : box27517_8_gram7_right.bind (run row27517Orientation.signs 1 0x96b4) = box27517_8_gram11_run0 :=
  box27517_8_gram11_run0_eq

def box27517_8_gram11 : Tree 12 := .close 1 0x96b4
private theorem box27517_8_gram11_checked : box27517_8_gram11.checkToFrom row27517Orientation.signs (fun _ => false) box27517_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box27517_8_gram11_run (by decide +kernel)

def box27517_8_gram7 : Tree 12 := .split 33 0x92b6a1b5b1a554a1b2a1a05121a0216050a4a062a084a072706276b165b1a051805171a8a1b5b1a571a47384508454a1a1b5b1a54385a184548184a7a1b5b1a5a184 4 11 (-61276072842083) box27517_8_gram8 box27517_8_gram11
private theorem box27517_8_gram7_checked : box27517_8_gram7.checkToFrom row27517Orientation.signs (fun _ => false) box27517_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box27517_8_gram7_run box27517_8_gram7_left_eq box27517_8_gram7_right_eq box27517_8_gram8_checked box27517_8_gram11_checked

def box27517_8_gram5 : Tree 12 := .split 2 0x609496b4 4 10 (72108931745805) box27517_8_gram6 box27517_8_gram7
private theorem box27517_8_gram5_checked : box27517_8_gram5.checkToFrom row27517Orientation.signs (fun _ => false) box27517_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box27517_8_gram5_run box27517_8_gram5_left_eq box27517_8_gram5_right_eq box27517_8_gram6_checked box27517_8_gram7_checked

def box27517_8_gram1 : Tree 12 := .split 1 0x42a7 4 11 (-98146426819915) box27517_8_gram2 box27517_8_gram5
private theorem box27517_8_gram1_checked : box27517_8_gram1.checkToFrom row27517Orientation.signs (fun _ => false) box27517_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box27517_8_gram1_run box27517_8_gram1_left_eq box27517_8_gram1_right_eq box27517_8_gram2_checked box27517_8_gram5_checked

private def box27517_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_8_gram0_right.bind (run row27517Orientation.signs 10 0x84a7a1b5b1a5b4a1a461a1b5b1a5a1b5b1a5a164))).map Grid.toRows)
private def box27517_8_gram12_run0 : Option (Grid 12) := box27517_8_gram12_run0Rows.map Grid.ofRows
private theorem box27517_8_gram12_run0_eq : (box27517_8_gram0_right.bind (run row27517Orientation.signs 10 0x84a7a1b5b1a5b4a1a461a1b5b1a5a1b5b1a5a164)) = box27517_8_gram12_run0 := by decide +kernel

private theorem box27517_8_gram12_run : box27517_8_gram0_right.bind (run row27517Orientation.signs 10 0x84a7a1b5b1a5b4a1a461a1b5b1a5a1b5b1a5a164) = box27517_8_gram12_run0 :=
  box27517_8_gram12_run0_eq

private def box27517_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_8_gram12_run0 0 0 4 11 (-67572398427556) false).map Grid.toRows)
private def box27517_8_gram12_left : Option (Grid 12) := box27517_8_gram12_leftRows.map Grid.ofRows
private theorem box27517_8_gram12_left_eq : splitChild? row27517Orientation.signs box27517_8_gram12_run0 0 0 4 11 (-67572398427556) false = box27517_8_gram12_left := by decide +kernel

private def box27517_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_8_gram12_run0 0 0 4 11 (-67572398427556) true).map Grid.toRows)
private def box27517_8_gram12_right : Option (Grid 12) := box27517_8_gram12_rightRows.map Grid.ofRows
private theorem box27517_8_gram12_right_eq : splitChild? row27517Orientation.signs box27517_8_gram12_run0 0 0 4 11 (-67572398427556) true = box27517_8_gram12_right := by decide +kernel

private def box27517_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_8_gram12_left.bind (run row27517Orientation.signs 10 0xa74171a881a7a1b5b1a5a1b471b471a4a184a4b1))).map Grid.toRows)
private def box27517_8_gram13_run0 : Option (Grid 12) := box27517_8_gram13_run0Rows.map Grid.ofRows
private theorem box27517_8_gram13_run0_eq : (box27517_8_gram12_left.bind (run row27517Orientation.signs 10 0xa74171a881a7a1b5b1a5a1b471b471a4a184a4b1)) = box27517_8_gram13_run0 := by decide +kernel

private theorem box27517_8_gram13_run : box27517_8_gram12_left.bind (run row27517Orientation.signs 10 0xa74171a881a7a1b5b1a5a1b471b471a4a184a4b1) = box27517_8_gram13_run0 :=
  box27517_8_gram13_run0_eq

def box27517_8_gram13 : Tree 12 := .close 10 0xa74171a881a7a1b5b1a5a1b471b471a4a184a4b1
private theorem box27517_8_gram13_checked : box27517_8_gram13.checkToFrom row27517Orientation.signs (fun _ => false) box27517_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box27517_8_gram13_run (by decide +kernel)

private def box27517_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_8_gram12_right.bind (run row27517Orientation.signs 2 0x94b696b4))).map Grid.toRows)
private def box27517_8_gram14_run0 : Option (Grid 12) := box27517_8_gram14_run0Rows.map Grid.ofRows
private theorem box27517_8_gram14_run0_eq : (box27517_8_gram12_right.bind (run row27517Orientation.signs 2 0x94b696b4)) = box27517_8_gram14_run0 := by decide +kernel

private theorem box27517_8_gram14_run : box27517_8_gram12_right.bind (run row27517Orientation.signs 2 0x94b696b4) = box27517_8_gram14_run0 :=
  box27517_8_gram14_run0_eq

def box27517_8_gram14 : Tree 12 := .close 2 0x94b696b4
private theorem box27517_8_gram14_checked : box27517_8_gram14.checkToFrom row27517Orientation.signs (fun _ => false) box27517_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box27517_8_gram14_run (by decide +kernel)

def box27517_8_gram12 : Tree 12 := .split 10 0x84a7a1b5b1a5b4a1a461a1b5b1a5a1b5b1a5a164 4 11 (-67572398427556) box27517_8_gram13 box27517_8_gram14
private theorem box27517_8_gram12_checked : box27517_8_gram12.checkToFrom row27517Orientation.signs (fun _ => false) box27517_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27517_8_gram12_run box27517_8_gram12_left_eq box27517_8_gram12_right_eq box27517_8_gram13_checked box27517_8_gram14_checked

def box27517_8_gram0 : Tree 12 := .split 8 0xb397a1b5b16598535481b26152618641 4 10 (115619683091268) box27517_8_gram1 box27517_8_gram12
private theorem box27517_8_gram0_checked : box27517_8_gram0.checkToFrom row27517Orientation.signs (fun _ => false) box27517_8_start = true :=
  Tree.checkToFrom_split_eq box27517_8_gram0_run box27517_8_gram0_left_eq box27517_8_gram0_right_eq box27517_8_gram1_checked box27517_8_gram12_checked

def box27517_8 : CoherenceTree 12 := .box box27517_8_gram0

theorem box27517_8_checked : box27517_8.withAngles row27517Pattern row27517Orientation.signs row27517Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27517Pattern) (s := row27517Orientation.signs) (cuts := row27517Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27517_8_gram0)
    box27517_8_start_eq box27517_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
