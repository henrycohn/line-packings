module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27517Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27517Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27517 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27517_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27517Pattern row27517Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box27517_6_start : Option (Grid 12) := box27517_6_startRows.map Grid.ofRows
private theorem box27517_6_start_eq : (some (angleStart row27517Pattern row27517Cuts (206743370393976, 207112806300908))) = box27517_6_start := by decide +kernel

private def box27517_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_6_start.bind (run row27517Orientation.signs 9 0xa1b5b18450849853b4815481b26152618641))).map Grid.toRows)
private def box27517_6_gram0_run0 : Option (Grid 12) := box27517_6_gram0_run0Rows.map Grid.ofRows
private theorem box27517_6_gram0_run0_eq : (box27517_6_start.bind (run row27517Orientation.signs 9 0xa1b5b18450849853b4815481b26152618641)) = box27517_6_gram0_run0 := by decide +kernel

private theorem box27517_6_gram0_run : box27517_6_start.bind (run row27517Orientation.signs 9 0xa1b5b18450849853b4815481b26152618641) = box27517_6_gram0_run0 :=
  box27517_6_gram0_run0_eq

private def box27517_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_6_gram0_run0 0 0 4 10 (115467011413866) false).map Grid.toRows)
private def box27517_6_gram0_left : Option (Grid 12) := box27517_6_gram0_leftRows.map Grid.ofRows
private theorem box27517_6_gram0_left_eq : splitChild? row27517Orientation.signs box27517_6_gram0_run0 0 0 4 10 (115467011413866) false = box27517_6_gram0_left := by decide +kernel

private def box27517_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_6_gram0_run0 0 0 4 10 (115467011413866) true).map Grid.toRows)
private def box27517_6_gram0_right : Option (Grid 12) := box27517_6_gram0_rightRows.map Grid.ofRows
private theorem box27517_6_gram0_right_eq : splitChild? row27517Orientation.signs box27517_6_gram0_run0 0 0 4 10 (115467011413866) true = box27517_6_gram0_right := by decide +kernel

private def box27517_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_6_gram0_left.bind (run row27517Orientation.signs 1 0x42a7))).map Grid.toRows)
private def box27517_6_gram1_run0 : Option (Grid 12) := box27517_6_gram1_run0Rows.map Grid.ofRows
private theorem box27517_6_gram1_run0_eq : (box27517_6_gram0_left.bind (run row27517Orientation.signs 1 0x42a7)) = box27517_6_gram1_run0 := by decide +kernel

private theorem box27517_6_gram1_run : box27517_6_gram0_left.bind (run row27517Orientation.signs 1 0x42a7) = box27517_6_gram1_run0 :=
  box27517_6_gram1_run0_eq

private def box27517_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_6_gram1_run0 0 0 4 11 (-99085261509570) false).map Grid.toRows)
private def box27517_6_gram1_left : Option (Grid 12) := box27517_6_gram1_leftRows.map Grid.ofRows
private theorem box27517_6_gram1_left_eq : splitChild? row27517Orientation.signs box27517_6_gram1_run0 0 0 4 11 (-99085261509570) false = box27517_6_gram1_left := by decide +kernel

private def box27517_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_6_gram1_run0 0 0 4 11 (-99085261509570) true).map Grid.toRows)
private def box27517_6_gram1_right : Option (Grid 12) := box27517_6_gram1_rightRows.map Grid.ofRows
private theorem box27517_6_gram1_right_eq : splitChild? row27517Orientation.signs box27517_6_gram1_run0 0 0 4 11 (-99085261509570) true = box27517_6_gram1_right := by decide +kernel

private def box27517_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_6_gram1_left.bind (run row27517Orientation.signs 7 0x926496b442b6a1b5b184b841b041))).map Grid.toRows)
private def box27517_6_gram2_run0 : Option (Grid 12) := box27517_6_gram2_run0Rows.map Grid.ofRows
private theorem box27517_6_gram2_run0_eq : (box27517_6_gram1_left.bind (run row27517Orientation.signs 7 0x926496b442b6a1b5b184b841b041)) = box27517_6_gram2_run0 := by decide +kernel

private theorem box27517_6_gram2_run : box27517_6_gram1_left.bind (run row27517Orientation.signs 7 0x926496b442b6a1b5b184b841b041) = box27517_6_gram2_run0 :=
  box27517_6_gram2_run0_eq

private def box27517_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_6_gram2_run0 0 0 4 10 (71010625505894) false).map Grid.toRows)
private def box27517_6_gram2_left : Option (Grid 12) := box27517_6_gram2_leftRows.map Grid.ofRows
private theorem box27517_6_gram2_left_eq : splitChild? row27517Orientation.signs box27517_6_gram2_run0 0 0 4 10 (71010625505894) false = box27517_6_gram2_left := by decide +kernel

private def box27517_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_6_gram2_run0 0 0 4 10 (71010625505894) true).map Grid.toRows)
private def box27517_6_gram2_right : Option (Grid 12) := box27517_6_gram2_rightRows.map Grid.ofRows
private theorem box27517_6_gram2_right_eq : splitChild? row27517Orientation.signs box27517_6_gram2_run0 0 0 4 10 (71010625505894) true = box27517_6_gram2_right := by decide +kernel

private def box27517_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_6_gram2_left.bind (run row27517Orientation.signs 23 0x321021bab2a6a186a1b5329552a421a4b184b864b264a264926496728672a472a6427642924042a7a28742a682a4))).map Grid.toRows)
private def box27517_6_gram3_run0 : Option (Grid 12) := box27517_6_gram3_run0Rows.map Grid.ofRows
private theorem box27517_6_gram3_run0_eq : (box27517_6_gram2_left.bind (run row27517Orientation.signs 23 0x321021bab2a6a186a1b5329552a421a4b184b864b264a264926496728672a472a6427642924042a7a28742a682a4)) = box27517_6_gram3_run0 := by decide +kernel

private theorem box27517_6_gram3_run : box27517_6_gram2_left.bind (run row27517Orientation.signs 23 0x321021bab2a6a186a1b5329552a421a4b184b864b264a264926496728672a472a6427642924042a7a28742a682a4) = box27517_6_gram3_run0 :=
  box27517_6_gram3_run0_eq

def box27517_6_gram3 : Tree 12 := .close 23 0x321021bab2a6a186a1b5329552a421a4b184b864b264a264926496728672a472a6427642924042a7a28742a682a4
private theorem box27517_6_gram3_checked : box27517_6_gram3.checkToFrom row27517Orientation.signs (fun _ => false) box27517_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box27517_6_gram3_run (by decide +kernel)

private def box27517_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_6_gram2_right.bind (run row27517Orientation.signs 21 0x906460a2a6b1a0515041403143b9b1a5b385438596b4a0b4b8a4b094b8a1b4a1548184a7a1b5b1a5a1b4))).map Grid.toRows)
private def box27517_6_gram4_run0 : Option (Grid 12) := box27517_6_gram4_run0Rows.map Grid.ofRows
private theorem box27517_6_gram4_run0_eq : (box27517_6_gram2_right.bind (run row27517Orientation.signs 21 0x906460a2a6b1a0515041403143b9b1a5b385438596b4a0b4b8a4b094b8a1b4a1548184a7a1b5b1a5a1b4)) = box27517_6_gram4_run0 := by decide +kernel

private theorem box27517_6_gram4_run : box27517_6_gram2_right.bind (run row27517Orientation.signs 21 0x906460a2a6b1a0515041403143b9b1a5b385438596b4a0b4b8a4b094b8a1b4a1548184a7a1b5b1a5a1b4) = box27517_6_gram4_run0 :=
  box27517_6_gram4_run0_eq

def box27517_6_gram4 : Tree 12 := .close 21 0x906460a2a6b1a0515041403143b9b1a5b385438596b4a0b4b8a4b094b8a1b4a1548184a7a1b5b1a5a1b4
private theorem box27517_6_gram4_checked : box27517_6_gram4.checkToFrom row27517Orientation.signs (fun _ => false) box27517_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box27517_6_gram4_run (by decide +kernel)

def box27517_6_gram2 : Tree 12 := .split 7 0x926496b442b6a1b5b184b841b041 4 10 (71010625505894) box27517_6_gram3 box27517_6_gram4
private theorem box27517_6_gram2_checked : box27517_6_gram2.checkToFrom row27517Orientation.signs (fun _ => false) box27517_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box27517_6_gram2_run box27517_6_gram2_left_eq box27517_6_gram2_right_eq box27517_6_gram3_checked box27517_6_gram4_checked

private def box27517_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_6_gram1_right.bind (run row27517Orientation.signs 2 0x609496b4))).map Grid.toRows)
private def box27517_6_gram5_run0 : Option (Grid 12) := box27517_6_gram5_run0Rows.map Grid.ofRows
private theorem box27517_6_gram5_run0_eq : (box27517_6_gram1_right.bind (run row27517Orientation.signs 2 0x609496b4)) = box27517_6_gram5_run0 := by decide +kernel

private theorem box27517_6_gram5_run : box27517_6_gram1_right.bind (run row27517Orientation.signs 2 0x609496b4) = box27517_6_gram5_run0 :=
  box27517_6_gram5_run0_eq

private def box27517_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_6_gram5_run0 0 0 4 10 (71010625505894) false).map Grid.toRows)
private def box27517_6_gram5_left : Option (Grid 12) := box27517_6_gram5_leftRows.map Grid.ofRows
private theorem box27517_6_gram5_left_eq : splitChild? row27517Orientation.signs box27517_6_gram5_run0 0 0 4 10 (71010625505894) false = box27517_6_gram5_left := by decide +kernel

private def box27517_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_6_gram5_run0 0 0 4 10 (71010625505894) true).map Grid.toRows)
private def box27517_6_gram5_right : Option (Grid 12) := box27517_6_gram5_rightRows.map Grid.ofRows
private theorem box27517_6_gram5_right_eq : splitChild? row27517Orientation.signs box27517_6_gram5_run0 0 0 4 10 (71010625505894) true = box27517_6_gram5_right := by decide +kernel

private def box27517_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_6_gram5_left.bind (run row27517Orientation.signs 17 0x98729732732032109287329582a452a421a49764a2649264a4627062764242a742a6))).map Grid.toRows)
private def box27517_6_gram6_run0 : Option (Grid 12) := box27517_6_gram6_run0Rows.map Grid.ofRows
private theorem box27517_6_gram6_run0_eq : (box27517_6_gram5_left.bind (run row27517Orientation.signs 17 0x98729732732032109287329582a452a421a49764a2649264a4627062764242a742a6)) = box27517_6_gram6_run0 := by decide +kernel

private theorem box27517_6_gram6_run : box27517_6_gram5_left.bind (run row27517Orientation.signs 17 0x98729732732032109287329582a452a421a49764a2649264a4627062764242a742a6) = box27517_6_gram6_run0 :=
  box27517_6_gram6_run0_eq

def box27517_6_gram6 : Tree 12 := .close 17 0x98729732732032109287329582a452a421a49764a2649264a4627062764242a742a6
private theorem box27517_6_gram6_checked : box27517_6_gram6.checkToFrom row27517Orientation.signs (fun _ => false) box27517_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box27517_6_gram6_run (by decide +kernel)

private def box27517_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_6_gram5_right.bind (run row27517Orientation.signs 32 0x321021ba32b9b39892b69864b3a2a2b1b8a1b2a1b861b361b2618621632192a032a021a0a9406120a3106310321092b621a6a1b5b1a5639586946194a184918498648264a062a6b165b1a481a051216091b7a1b5b1a5869571a463945084985460a2a072706276b165b154a1a05171a8a1b5b1a5438586a471a4a1845084548184a7a1b5b1a5a184))).map Grid.toRows)
private def box27517_6_gram7_run0 : Option (Grid 12) := box27517_6_gram7_run0Rows.map Grid.ofRows
private theorem box27517_6_gram7_run0_eq : (box27517_6_gram5_right.bind (run row27517Orientation.signs 32 0x321021ba32b9b39892b69864b3a2a2b1b8a1b2a1b861b361b2618621632192a032a021a0a9406120a3106310321092b621a6a1b5b1a5639586946194a184918498648264a062a6b165b1a481a051216091b7a1b5b1a5869571a463945084985460a2a072706276b165b154a1a05171a8a1b5b1a5438586a471a4a1845084548184a7a1b5b1a5a184)) = box27517_6_gram7_run0 := by decide +kernel

private def box27517_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_6_gram7_run0.bind (run row27517Orientation.signs 32 0x321021ba32b9b39892b69864b3a2a2b1b8a1b2a1b861b361b2618621632192a032a021a0a9406120a3106310321092b621a6a1b5b1a5639586946194a184918498648264a062a6b1))).map Grid.toRows)
private def box27517_6_gram7_run32 : Option (Grid 12) := box27517_6_gram7_run32Rows.map Grid.ofRows
private theorem box27517_6_gram7_run32_eq : (box27517_6_gram7_run0.bind (run row27517Orientation.signs 32 0x321021ba32b9b39892b69864b3a2a2b1b8a1b2a1b861b361b2618621632192a032a021a0a9406120a3106310321092b621a6a1b5b1a5639586946194a184918498648264a062a6b1)) = box27517_6_gram7_run32 := by decide +kernel

private def box27517_6_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_6_gram7_run32.bind (run row27517Orientation.signs 4 0x321021ba32b9b398))).map Grid.toRows)
private def box27517_6_gram7_run64 : Option (Grid 12) := box27517_6_gram7_run64Rows.map Grid.ofRows
private theorem box27517_6_gram7_run64_eq : (box27517_6_gram7_run32.bind (run row27517Orientation.signs 4 0x321021ba32b9b398)) = box27517_6_gram7_run64 := by decide +kernel

private theorem box27517_6_gram7_run : box27517_6_gram5_right.bind (run row27517Orientation.signs 68 0x321021ba32b9b39892b69864b3a2a2b1b8a1b2a1b861b361b2618621632192a032a021a0a9406120a3106310321092b621a6a1b5b1a5639586946194a184918498648264a062a6b165b1a481a051216091b7a1b5b1a5869571a463945084985460a2a072706276b165b154a1a05171a8a1b5b1a5438586a471a4a1845084548184a7a1b5b1a5a184) = box27517_6_gram7_run64 :=
  run_from_eq row27517Orientation.signs 32 36 0x321021ba32b9b39892b69864b3a2a2b1b8a1b2a1b861b361b2618621632192a032a021a0a9406120a3106310321092b621a6a1b5b1a5639586946194a184918498648264a062a6b165b1a481a051216091b7a1b5b1a5869571a463945084985460a2a072706276b165b154a1a05171a8a1b5b1a5438586a471a4a1845084548184a7a1b5b1a5a184 box27517_6_gram7_run0_eq (run_from_eq row27517Orientation.signs 32 4 0x321021ba32b9b39892b69864b3a2a2b1b8a1b2a1b861b361b2618621632192a032a021a0a9406120a3106310321092b621a6a1b5b1a5639586946194a184918498648264a062a6b1 box27517_6_gram7_run32_eq (box27517_6_gram7_run64_eq))

def box27517_6_gram7 : Tree 12 := .close 68 0x321021ba32b9b39892b69864b3a2a2b1b8a1b2a1b861b361b2618621632192a032a021a0a9406120a3106310321092b621a6a1b5b1a5639586946194a184918498648264a062a6b165b1a481a051216091b7a1b5b1a5869571a463945084985460a2a072706276b165b154a1a05171a8a1b5b1a5438586a471a4a1845084548184a7a1b5b1a5a184
private theorem box27517_6_gram7_checked : box27517_6_gram7.checkToFrom row27517Orientation.signs (fun _ => false) box27517_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box27517_6_gram7_run (by decide +kernel)

def box27517_6_gram5 : Tree 12 := .split 2 0x609496b4 4 10 (71010625505894) box27517_6_gram6 box27517_6_gram7
private theorem box27517_6_gram5_checked : box27517_6_gram5.checkToFrom row27517Orientation.signs (fun _ => false) box27517_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box27517_6_gram5_run box27517_6_gram5_left_eq box27517_6_gram5_right_eq box27517_6_gram6_checked box27517_6_gram7_checked

def box27517_6_gram1 : Tree 12 := .split 1 0x42a7 4 11 (-99085261509570) box27517_6_gram2 box27517_6_gram5
private theorem box27517_6_gram1_checked : box27517_6_gram1.checkToFrom row27517Orientation.signs (fun _ => false) box27517_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27517_6_gram1_run box27517_6_gram1_left_eq box27517_6_gram1_right_eq box27517_6_gram2_checked box27517_6_gram5_checked

private def box27517_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_6_gram0_right.bind (run row27517Orientation.signs 32 0x73a8a39898647092a36163a9a39884a792b6869586a4986492a363a265b1b2a1b261a4512130321084a792b632a6b2a15481a361a4512130321063a9a39884a732a6a1b58695a09596b486a4986463a27062a45121a0a940a310321065a963a9a39884a7b4a5b1a58695a095638596b486a46394986465b15481a451635121a0a94065a984a7a1b5b4a5b1a58695a095438596b486a465b154a1a451a940864065a998a7a1b5b4a5b1a5a09596b454a154818051a94050a984a7a451a0512160a94050a9a1b5b4a5b1a5a06254a1548184a7a064a461a051a1b5b1a56094a1b5b1a596a4a974a164))).map Grid.toRows)
private def box27517_6_gram8_run0 : Option (Grid 12) := box27517_6_gram8_run0Rows.map Grid.ofRows
private theorem box27517_6_gram8_run0_eq : (box27517_6_gram0_right.bind (run row27517Orientation.signs 32 0x73a8a39898647092a36163a9a39884a792b6869586a4986492a363a265b1b2a1b261a4512130321084a792b632a6b2a15481a361a4512130321063a9a39884a732a6a1b58695a09596b486a4986463a27062a45121a0a940a310321065a963a9a39884a7b4a5b1a58695a095638596b486a46394986465b15481a451635121a0a94065a984a7a1b5b4a5b1a58695a095438596b486a465b154a1a451a940864065a998a7a1b5b4a5b1a5a09596b454a154818051a94050a984a7a451a0512160a94050a9a1b5b4a5b1a5a06254a1548184a7a064a461a051a1b5b1a56094a1b5b1a596a4a974a164)) = box27517_6_gram8_run0 := by decide +kernel

private def box27517_6_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_6_gram8_run0.bind (run row27517Orientation.signs 32 0x73a8a39898647092a36163a9a39884a792b6869586a4986492a363a265b1b2a1b261a4512130321084a792b632a6b2a15481a361a4512130321063a9a39884a732a6a1b58695a09596b486a4986463a27062a45121a0a940a310321065a963a9a39884a7b4a5b1a58695a095638596b486a46394986465b15481a451635121a0a94065a984a7a1b5b4a5b1a58695a095438596b486a465b154a1a451a940864065a998a7a1b5b4a5))).map Grid.toRows)
private def box27517_6_gram8_run32 : Option (Grid 12) := box27517_6_gram8_run32Rows.map Grid.ofRows
private theorem box27517_6_gram8_run32_eq : (box27517_6_gram8_run0.bind (run row27517Orientation.signs 32 0x73a8a39898647092a36163a9a39884a792b6869586a4986492a363a265b1b2a1b261a4512130321084a792b632a6b2a15481a361a4512130321063a9a39884a732a6a1b58695a09596b486a4986463a27062a45121a0a940a310321065a963a9a39884a7b4a5b1a58695a095638596b486a46394986465b15481a451635121a0a94065a984a7a1b5b4a5b1a58695a095438596b486a465b154a1a451a940864065a998a7a1b5b4a5)) = box27517_6_gram8_run32 := by decide +kernel

private def box27517_6_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_6_gram8_run32.bind (run row27517Orientation.signs 32 0x73a8a39898647092a36163a9a39884a792b6869586a4986492a363a265b1b2a1b261a4512130321084a792b632a6b2a15481a361a4512130321063a9a39884a732a6a1b58695a09596b486a4986463a27062a45121a0a940a310321065a963a9a39884a7b4a5b1a5))).map Grid.toRows)
private def box27517_6_gram8_run64 : Option (Grid 12) := box27517_6_gram8_run64Rows.map Grid.ofRows
private theorem box27517_6_gram8_run64_eq : (box27517_6_gram8_run32.bind (run row27517Orientation.signs 32 0x73a8a39898647092a36163a9a39884a792b6869586a4986492a363a265b1b2a1b261a4512130321084a792b632a6b2a15481a361a4512130321063a9a39884a732a6a1b58695a09596b486a4986463a27062a45121a0a940a310321065a963a9a39884a7b4a5b1a5)) = box27517_6_gram8_run64 := by decide +kernel

private def box27517_6_gram8_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_6_gram8_run64.bind (run row27517Orientation.signs 20 0x73a8a39898647092a36163a9a39884a792b6869586a4986492a363a265b1b2a1b261a45121303210))).map Grid.toRows)
private def box27517_6_gram8_run96 : Option (Grid 12) := box27517_6_gram8_run96Rows.map Grid.ofRows
private theorem box27517_6_gram8_run96_eq : (box27517_6_gram8_run64.bind (run row27517Orientation.signs 20 0x73a8a39898647092a36163a9a39884a792b6869586a4986492a363a265b1b2a1b261a45121303210)) = box27517_6_gram8_run96 := by decide +kernel

private theorem box27517_6_gram8_run : box27517_6_gram0_right.bind (run row27517Orientation.signs 116 0x73a8a39898647092a36163a9a39884a792b6869586a4986492a363a265b1b2a1b261a4512130321084a792b632a6b2a15481a361a4512130321063a9a39884a732a6a1b58695a09596b486a4986463a27062a45121a0a940a310321065a963a9a39884a7b4a5b1a58695a095638596b486a46394986465b15481a451635121a0a94065a984a7a1b5b4a5b1a58695a095438596b486a465b154a1a451a940864065a998a7a1b5b4a5b1a5a09596b454a154818051a94050a984a7a451a0512160a94050a9a1b5b4a5b1a5a06254a1548184a7a064a461a051a1b5b1a56094a1b5b1a596a4a974a164) = box27517_6_gram8_run96 :=
  run_from_eq row27517Orientation.signs 32 84 0x73a8a39898647092a36163a9a39884a792b6869586a4986492a363a265b1b2a1b261a4512130321084a792b632a6b2a15481a361a4512130321063a9a39884a732a6a1b58695a09596b486a4986463a27062a45121a0a940a310321065a963a9a39884a7b4a5b1a58695a095638596b486a46394986465b15481a451635121a0a94065a984a7a1b5b4a5b1a58695a095438596b486a465b154a1a451a940864065a998a7a1b5b4a5b1a5a09596b454a154818051a94050a984a7a451a0512160a94050a9a1b5b4a5b1a5a06254a1548184a7a064a461a051a1b5b1a56094a1b5b1a596a4a974a164 box27517_6_gram8_run0_eq (run_from_eq row27517Orientation.signs 32 52 0x73a8a39898647092a36163a9a39884a792b6869586a4986492a363a265b1b2a1b261a4512130321084a792b632a6b2a15481a361a4512130321063a9a39884a732a6a1b58695a09596b486a4986463a27062a45121a0a940a310321065a963a9a39884a7b4a5b1a58695a095638596b486a46394986465b15481a451635121a0a94065a984a7a1b5b4a5b1a58695a095438596b486a465b154a1a451a940864065a998a7a1b5b4a5 box27517_6_gram8_run32_eq (run_from_eq row27517Orientation.signs 32 20 0x73a8a39898647092a36163a9a39884a792b6869586a4986492a363a265b1b2a1b261a4512130321084a792b632a6b2a15481a361a4512130321063a9a39884a732a6a1b58695a09596b486a4986463a27062a45121a0a940a310321065a963a9a39884a7b4a5b1a5 box27517_6_gram8_run64_eq (box27517_6_gram8_run96_eq)))

private def box27517_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_6_gram8_run96 0 0 4 11 (-67503027912082) false).map Grid.toRows)
private def box27517_6_gram8_left : Option (Grid 12) := box27517_6_gram8_leftRows.map Grid.ofRows
private theorem box27517_6_gram8_left_eq : splitChild? row27517Orientation.signs box27517_6_gram8_run96 0 0 4 11 (-67503027912082) false = box27517_6_gram8_left := by decide +kernel

private def box27517_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_6_gram8_run96 0 0 4 11 (-67503027912082) true).map Grid.toRows)
private def box27517_6_gram8_right : Option (Grid 12) := box27517_6_gram8_rightRows.map Grid.ofRows
private theorem box27517_6_gram8_right_eq : splitChild? row27517Orientation.signs box27517_6_gram8_run96 0 0 4 11 (-67503027912082) true = box27517_6_gram8_right := by decide +kernel

private def box27517_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_6_gram8_left.bind (run row27517Orientation.signs 9 0xa74171a881a7a1b5b1a5a1b471a4a184a4b1))).map Grid.toRows)
private def box27517_6_gram9_run0 : Option (Grid 12) := box27517_6_gram9_run0Rows.map Grid.ofRows
private theorem box27517_6_gram9_run0_eq : (box27517_6_gram8_left.bind (run row27517Orientation.signs 9 0xa74171a881a7a1b5b1a5a1b471a4a184a4b1)) = box27517_6_gram9_run0 := by decide +kernel

private theorem box27517_6_gram9_run : box27517_6_gram8_left.bind (run row27517Orientation.signs 9 0xa74171a881a7a1b5b1a5a1b471a4a184a4b1) = box27517_6_gram9_run0 :=
  box27517_6_gram9_run0_eq

def box27517_6_gram9 : Tree 12 := .close 9 0xa74171a881a7a1b5b1a5a1b471a4a184a4b1
private theorem box27517_6_gram9_checked : box27517_6_gram9.checkToFrom row27517Orientation.signs (fun _ => false) box27517_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box27517_6_gram9_run (by decide +kernel)

private def box27517_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_6_gram8_right.bind (run row27517Orientation.signs 11 0xa1b5b1a5a17471a881a7a1b5b1a571a4a174a4707130))).map Grid.toRows)
private def box27517_6_gram10_run0 : Option (Grid 12) := box27517_6_gram10_run0Rows.map Grid.ofRows
private theorem box27517_6_gram10_run0_eq : (box27517_6_gram8_right.bind (run row27517Orientation.signs 11 0xa1b5b1a5a17471a881a7a1b5b1a571a4a174a4707130)) = box27517_6_gram10_run0 := by decide +kernel

private theorem box27517_6_gram10_run : box27517_6_gram8_right.bind (run row27517Orientation.signs 11 0xa1b5b1a5a17471a881a7a1b5b1a571a4a174a4707130) = box27517_6_gram10_run0 :=
  box27517_6_gram10_run0_eq

def box27517_6_gram10 : Tree 12 := .close 11 0xa1b5b1a5a17471a881a7a1b5b1a571a4a174a4707130
private theorem box27517_6_gram10_checked : box27517_6_gram10.checkToFrom row27517Orientation.signs (fun _ => false) box27517_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box27517_6_gram10_run (by decide +kernel)

def box27517_6_gram8 : Tree 12 := .split 116 0x73a8a39898647092a36163a9a39884a792b6869586a4986492a363a265b1b2a1b261a4512130321084a792b632a6b2a15481a361a4512130321063a9a39884a732a6a1b58695a09596b486a4986463a27062a45121a0a940a310321065a963a9a39884a7b4a5b1a58695a095638596b486a46394986465b15481a451635121a0a94065a984a7a1b5b4a5b1a58695a095438596b486a465b154a1a451a940864065a998a7a1b5b4a5b1a5a09596b454a154818051a94050a984a7a451a0512160a94050a9a1b5b4a5b1a5a06254a1548184a7a064a461a051a1b5b1a56094a1b5b1a596a4a974a164 4 11 (-67503027912082) box27517_6_gram9 box27517_6_gram10
private theorem box27517_6_gram8_checked : box27517_6_gram8.checkToFrom row27517Orientation.signs (fun _ => false) box27517_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27517_6_gram8_run box27517_6_gram8_left_eq box27517_6_gram8_right_eq box27517_6_gram9_checked box27517_6_gram10_checked

def box27517_6_gram0 : Tree 12 := .split 9 0xa1b5b18450849853b4815481b26152618641 4 10 (115467011413866) box27517_6_gram1 box27517_6_gram8
private theorem box27517_6_gram0_checked : box27517_6_gram0.checkToFrom row27517Orientation.signs (fun _ => false) box27517_6_start = true :=
  Tree.checkToFrom_split_eq box27517_6_gram0_run box27517_6_gram0_left_eq box27517_6_gram0_right_eq box27517_6_gram1_checked box27517_6_gram8_checked

def box27517_6 : CoherenceTree 12 := .box box27517_6_gram0

theorem box27517_6_checked : box27517_6.withAngles row27517Pattern row27517Orientation.signs row27517Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27517Pattern) (s := row27517Orientation.signs) (cuts := row27517Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27517_6_gram0)
    box27517_6_start_eq box27517_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
