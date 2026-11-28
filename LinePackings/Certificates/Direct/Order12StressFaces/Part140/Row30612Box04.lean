module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30612 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30612_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30612Pattern row30612Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box30612_4_start : Option (Grid 12) := box30612_4_startRows.map Grid.ofRows
private theorem box30612_4_start_eq : (some (angleStart row30612Pattern row30612Cuts (207851678114774, 208221114021707))) = box30612_4_start := by decide +kernel

private def box30612_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_4_start.bind (run row30612Orientation.signs 10 0xb69595b7a2b7a897a29774a3914395b240613160))).map Grid.toRows)
private def box30612_4_gram0_run0 : Option (Grid 12) := box30612_4_gram0_run0Rows.map Grid.ofRows
private theorem box30612_4_gram0_run0_eq : (box30612_4_start.bind (run row30612Orientation.signs 10 0xb69595b7a2b7a897a29774a3914395b240613160)) = box30612_4_gram0_run0 := by decide +kernel

private theorem box30612_4_gram0_run : box30612_4_start.bind (run row30612Orientation.signs 10 0xb69595b7a2b7a897a29774a3914395b240613160) = box30612_4_gram0_run0 :=
  box30612_4_gram0_run0_eq

private def box30612_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_4_gram0_run0 0 0 8 10 (-115052523533645) false).map Grid.toRows)
private def box30612_4_gram0_left : Option (Grid 12) := box30612_4_gram0_leftRows.map Grid.ofRows
private theorem box30612_4_gram0_left_eq : splitChild? row30612Orientation.signs box30612_4_gram0_run0 0 0 8 10 (-115052523533645) false = box30612_4_gram0_left := by decide +kernel

private def box30612_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_4_gram0_run0 0 0 8 10 (-115052523533645) true).map Grid.toRows)
private def box30612_4_gram0_right : Option (Grid 12) := box30612_4_gram0_rightRows.map Grid.ofRows
private theorem box30612_4_gram0_right_eq : splitChild? row30612Orientation.signs box30612_4_gram0_run0 0 0 8 10 (-115052523533645) true = box30612_4_gram0_right := by decide +kernel

private def box30612_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_4_gram0_left.bind (run row30612Orientation.signs 7 0x42a798b2423032b9b3a898a782a7))).map Grid.toRows)
private def box30612_4_gram1_run0 : Option (Grid 12) := box30612_4_gram1_run0Rows.map Grid.ofRows
private theorem box30612_4_gram1_run0_eq : (box30612_4_gram0_left.bind (run row30612Orientation.signs 7 0x42a798b2423032b9b3a898a782a7)) = box30612_4_gram1_run0 := by decide +kernel

private theorem box30612_4_gram1_run : box30612_4_gram0_left.bind (run row30612Orientation.signs 7 0x42a798b2423032b9b3a898a782a7) = box30612_4_gram1_run0 :=
  box30612_4_gram1_run0_eq

private def box30612_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_4_gram1_run0 0 0 8 9 (78716824180266) false).map Grid.toRows)
private def box30612_4_gram1_left : Option (Grid 12) := box30612_4_gram1_leftRows.map Grid.ofRows
private theorem box30612_4_gram1_left_eq : splitChild? row30612Orientation.signs box30612_4_gram1_run0 0 0 8 9 (78716824180266) false = box30612_4_gram1_left := by decide +kernel

private def box30612_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_4_gram1_run0 0 0 8 9 (78716824180266) true).map Grid.toRows)
private def box30612_4_gram1_right : Option (Grid 12) := box30612_4_gram1_rightRows.map Grid.ofRows
private theorem box30612_4_gram1_right_eq : splitChild? row30612Orientation.signs box30612_4_gram1_run0 0 0 8 9 (78716824180266) true = box30612_4_gram1_right := by decide +kernel

private def box30612_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_4_gram1_left.bind (run row30612Orientation.signs 32 0x8642863286314230312032b921b882a742a792a686b581a4a284b183a16374929482a382423032b982a742a7a89792a6b18581a4a28498b3a163423032b9b398329885a7a897a38792a6a28498b373b9b3988297))).map Grid.toRows)
private def box30612_4_gram2_run0 : Option (Grid 12) := box30612_4_gram2_run0Rows.map Grid.ofRows
private theorem box30612_4_gram2_run0_eq : (box30612_4_gram1_left.bind (run row30612Orientation.signs 32 0x8642863286314230312032b921b882a742a792a686b581a4a284b183a16374929482a382423032b982a742a7a89792a6b18581a4a28498b3a163423032b9b398329885a7a897a38792a6a28498b373b9b3988297)) = box30612_4_gram2_run0 := by decide +kernel

private def box30612_4_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_4_gram2_run0.bind (run row30612Orientation.signs 10 0x8642863286314230312032b921b882a742a792a6))).map Grid.toRows)
private def box30612_4_gram2_run32 : Option (Grid 12) := box30612_4_gram2_run32Rows.map Grid.ofRows
private theorem box30612_4_gram2_run32_eq : (box30612_4_gram2_run0.bind (run row30612Orientation.signs 10 0x8642863286314230312032b921b882a742a792a6)) = box30612_4_gram2_run32 := by decide +kernel

private theorem box30612_4_gram2_run : box30612_4_gram1_left.bind (run row30612Orientation.signs 42 0x8642863286314230312032b921b882a742a792a686b581a4a284b183a16374929482a382423032b982a742a7a89792a6b18581a4a28498b3a163423032b9b398329885a7a897a38792a6a28498b373b9b3988297) = box30612_4_gram2_run32 :=
  run_from_eq row30612Orientation.signs 32 10 0x8642863286314230312032b921b882a742a792a686b581a4a284b183a16374929482a382423032b982a742a7a89792a6b18581a4a28498b3a163423032b9b398329885a7a897a38792a6a28498b373b9b3988297 box30612_4_gram2_run0_eq (box30612_4_gram2_run32_eq)

def box30612_4_gram2 : Tree 12 := .close 42 0x8642863286314230312032b921b882a742a792a686b581a4a284b183a16374929482a382423032b982a742a7a89792a6b18581a4a28498b3a163423032b9b398329885a7a897a38792a6a28498b373b9b3988297
private theorem box30612_4_gram2_checked : box30612_4_gram2.checkToFrom row30612Orientation.signs (fun _ => false) box30612_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box30612_4_gram2_run (by decide +kernel)

private def box30612_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_4_gram1_right.bind (run row30612Orientation.signs 32 0x942042a882a7a28792a682a4a284908394a2a84290428061423032b986a782a742a7a28792a681a4a284a16376a294a274928230423032b982a7a28792a6a386a28480618230423032b986a7a28792a676a294a280618631423082b932b986a742a7a28792a681a4a16398b276a282b9a28792a6a38698b282b986a7a28792a698b276a282b99487a28786a398b282b9a3b874a882a7a897))).map Grid.toRows)
private def box30612_4_gram3_run0 : Option (Grid 12) := box30612_4_gram3_run0Rows.map Grid.ofRows
private theorem box30612_4_gram3_run0_eq : (box30612_4_gram1_right.bind (run row30612Orientation.signs 32 0x942042a882a7a28792a682a4a284908394a2a84290428061423032b986a782a742a7a28792a681a4a284a16376a294a274928230423032b982a7a28792a6a386a28480618230423032b986a7a28792a676a294a280618631423082b932b986a742a7a28792a681a4a16398b276a282b9a28792a6a38698b282b986a7a28792a698b276a282b99487a28786a398b282b9a3b874a882a7a897)) = box30612_4_gram3_run0 := by decide +kernel

private def box30612_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_4_gram3_run0.bind (run row30612Orientation.signs 32 0x942042a882a7a28792a682a4a284908394a2a84290428061423032b986a782a742a7a28792a681a4a284a16376a294a274928230423032b982a7a28792a6a386a28480618230423032b986a7a28792a676a294a280618631))).map Grid.toRows)
private def box30612_4_gram3_run32 : Option (Grid 12) := box30612_4_gram3_run32Rows.map Grid.ofRows
private theorem box30612_4_gram3_run32_eq : (box30612_4_gram3_run0.bind (run row30612Orientation.signs 32 0x942042a882a7a28792a682a4a284908394a2a84290428061423032b986a782a742a7a28792a681a4a284a16376a294a274928230423032b982a7a28792a6a386a28480618230423032b986a7a28792a676a294a280618631)) = box30612_4_gram3_run32 := by decide +kernel

private def box30612_4_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_4_gram3_run32.bind (run row30612Orientation.signs 12 0x942042a882a7a28792a682a4a284908394a2a84290428061))).map Grid.toRows)
private def box30612_4_gram3_run64 : Option (Grid 12) := box30612_4_gram3_run64Rows.map Grid.ofRows
private theorem box30612_4_gram3_run64_eq : (box30612_4_gram3_run32.bind (run row30612Orientation.signs 12 0x942042a882a7a28792a682a4a284908394a2a84290428061)) = box30612_4_gram3_run64 := by decide +kernel

private theorem box30612_4_gram3_run : box30612_4_gram1_right.bind (run row30612Orientation.signs 76 0x942042a882a7a28792a682a4a284908394a2a84290428061423032b986a782a742a7a28792a681a4a284a16376a294a274928230423032b982a7a28792a6a386a28480618230423032b986a7a28792a676a294a280618631423082b932b986a742a7a28792a681a4a16398b276a282b9a28792a6a38698b282b986a7a28792a698b276a282b99487a28786a398b282b9a3b874a882a7a897) = box30612_4_gram3_run64 :=
  run_from_eq row30612Orientation.signs 32 44 0x942042a882a7a28792a682a4a284908394a2a84290428061423032b986a782a742a7a28792a681a4a284a16376a294a274928230423032b982a7a28792a6a386a28480618230423032b986a7a28792a676a294a280618631423082b932b986a742a7a28792a681a4a16398b276a282b9a28792a6a38698b282b986a7a28792a698b276a282b99487a28786a398b282b9a3b874a882a7a897 box30612_4_gram3_run0_eq (run_from_eq row30612Orientation.signs 32 12 0x942042a882a7a28792a682a4a284908394a2a84290428061423032b986a782a742a7a28792a681a4a284a16376a294a274928230423032b982a7a28792a6a386a28480618230423032b986a7a28792a676a294a280618631 box30612_4_gram3_run32_eq (box30612_4_gram3_run64_eq))

def box30612_4_gram3 : Tree 12 := .close 76 0x942042a882a7a28792a682a4a284908394a2a84290428061423032b986a782a742a7a28792a681a4a284a16376a294a274928230423032b982a7a28792a6a386a28480618230423032b986a7a28792a676a294a280618631423082b932b986a742a7a28792a681a4a16398b276a282b9a28792a6a38698b282b986a7a28792a698b276a282b99487a28786a398b282b9a3b874a882a7a897
private theorem box30612_4_gram3_checked : box30612_4_gram3.checkToFrom row30612Orientation.signs (fun _ => false) box30612_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box30612_4_gram3_run (by decide +kernel)

def box30612_4_gram1 : Tree 12 := .split 7 0x42a798b2423032b9b3a898a782a7 8 9 (78716824180266) box30612_4_gram2 box30612_4_gram3
private theorem box30612_4_gram1_checked : box30612_4_gram1.checkToFrom row30612Orientation.signs (fun _ => false) box30612_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box30612_4_gram1_run box30612_4_gram1_left_eq box30612_4_gram1_right_eq box30612_4_gram2_checked box30612_4_gram3_checked

private def box30612_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_4_gram0_right.bind (run row30612Orientation.signs 1 0x86a4))).map Grid.toRows)
private def box30612_4_gram4_run0 : Option (Grid 12) := box30612_4_gram4_run0Rows.map Grid.ofRows
private theorem box30612_4_gram4_run0_eq : (box30612_4_gram0_right.bind (run row30612Orientation.signs 1 0x86a4)) = box30612_4_gram4_run0 := by decide +kernel

private theorem box30612_4_gram4_run : box30612_4_gram0_right.bind (run row30612Orientation.signs 1 0x86a4) = box30612_4_gram4_run0 :=
  box30612_4_gram4_run0_eq

private def box30612_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_4_gram4_run0 0 0 8 9 (113624103092562) false).map Grid.toRows)
private def box30612_4_gram4_left : Option (Grid 12) := box30612_4_gram4_leftRows.map Grid.ofRows
private theorem box30612_4_gram4_left_eq : splitChild? row30612Orientation.signs box30612_4_gram4_run0 0 0 8 9 (113624103092562) false = box30612_4_gram4_left := by decide +kernel

private def box30612_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_4_gram4_run0 0 0 8 9 (113624103092562) true).map Grid.toRows)
private def box30612_4_gram4_right : Option (Grid 12) := box30612_4_gram4_rightRows.map Grid.ofRows
private theorem box30612_4_gram4_right_eq : splitChild? row30612Orientation.signs box30612_4_gram4_run0 0 0 8 9 (113624103092562) true = box30612_4_gram4_right := by decide +kernel

private def box30612_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_4_gram4_left.bind (run row30612Orientation.signs 3 0x423032b9b398))).map Grid.toRows)
private def box30612_4_gram5_run0 : Option (Grid 12) := box30612_4_gram5_run0Rows.map Grid.ofRows
private theorem box30612_4_gram5_run0_eq : (box30612_4_gram4_left.bind (run row30612Orientation.signs 3 0x423032b9b398)) = box30612_4_gram5_run0 := by decide +kernel

private theorem box30612_4_gram5_run : box30612_4_gram4_left.bind (run row30612Orientation.signs 3 0x423032b9b398) = box30612_4_gram5_run0 :=
  box30612_4_gram5_run0_eq

private def box30612_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_4_gram5_run0 0 0 8 10 (-70274246969372) false).map Grid.toRows)
private def box30612_4_gram5_left : Option (Grid 12) := box30612_4_gram5_leftRows.map Grid.ofRows
private theorem box30612_4_gram5_left_eq : splitChild? row30612Orientation.signs box30612_4_gram5_run0 0 0 8 10 (-70274246969372) false = box30612_4_gram5_left := by decide +kernel

private def box30612_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_4_gram5_run0 0 0 8 10 (-70274246969372) true).map Grid.toRows)
private def box30612_4_gram5_right : Option (Grid 12) := box30612_4_gram5_rightRows.map Grid.ofRows
private theorem box30612_4_gram5_right_eq : splitChild? row30612Orientation.signs box30612_4_gram5_run0 0 0 8 10 (-70274246969372) true = box30612_4_gram5_right := by decide +kernel

private def box30612_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_4_gram5_left.bind (run row30612Orientation.signs 3 0x829774a882a7))).map Grid.toRows)
private def box30612_4_gram6_run0 : Option (Grid 12) := box30612_4_gram6_run0Rows.map Grid.ofRows
private theorem box30612_4_gram6_run0_eq : (box30612_4_gram5_left.bind (run row30612Orientation.signs 3 0x829774a882a7)) = box30612_4_gram6_run0 := by decide +kernel

private theorem box30612_4_gram6_run : box30612_4_gram5_left.bind (run row30612Orientation.signs 3 0x829774a882a7) = box30612_4_gram6_run0 :=
  box30612_4_gram6_run0_eq

private def box30612_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_4_gram6_run0 0 0 8 9 (69560036748830) false).map Grid.toRows)
private def box30612_4_gram6_left : Option (Grid 12) := box30612_4_gram6_leftRows.map Grid.ofRows
private theorem box30612_4_gram6_left_eq : splitChild? row30612Orientation.signs box30612_4_gram6_run0 0 0 8 9 (69560036748830) false = box30612_4_gram6_left := by decide +kernel

private def box30612_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_4_gram6_run0 0 0 8 9 (69560036748830) true).map Grid.toRows)
private def box30612_4_gram6_right : Option (Grid 12) := box30612_4_gram6_rightRows.map Grid.ofRows
private theorem box30612_4_gram6_right_eq : splitChild? row30612Orientation.signs box30612_4_gram6_run0 0 0 8 9 (69560036748830) true = box30612_4_gram6_right := by decide +kernel

private def box30612_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_4_gram6_left.bind (run row30612Orientation.signs 5 0xa98686a986a776848693))).map Grid.toRows)
private def box30612_4_gram7_run0 : Option (Grid 12) := box30612_4_gram7_run0Rows.map Grid.ofRows
private theorem box30612_4_gram7_run0_eq : (box30612_4_gram6_left.bind (run row30612Orientation.signs 5 0xa98686a986a776848693)) = box30612_4_gram7_run0 := by decide +kernel

private theorem box30612_4_gram7_run : box30612_4_gram6_left.bind (run row30612Orientation.signs 5 0xa98686a986a776848693) = box30612_4_gram7_run0 :=
  box30612_4_gram7_run0_eq

def box30612_4_gram7 : Tree 12 := .close 5 0xa98686a986a776848693
private theorem box30612_4_gram7_checked : box30612_4_gram7.checkToFrom row30612Orientation.signs (fun _ => false) box30612_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box30612_4_gram7_run (by decide +kernel)

private theorem box30612_4_gram8_run : box30612_4_gram6_right.bind (run row30612Orientation.signs 0 0x0) = box30612_4_gram6_right :=
  run_from_zero row30612Orientation.signs 0 box30612_4_gram6_right

private def box30612_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_4_gram6_right 0 0 8 10 (-92663385251509) false).map Grid.toRows)
private def box30612_4_gram8_left : Option (Grid 12) := box30612_4_gram8_leftRows.map Grid.ofRows
private theorem box30612_4_gram8_left_eq : splitChild? row30612Orientation.signs box30612_4_gram6_right 0 0 8 10 (-92663385251509) false = box30612_4_gram8_left := by decide +kernel

private def box30612_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_4_gram6_right 0 0 8 10 (-92663385251509) true).map Grid.toRows)
private def box30612_4_gram8_right : Option (Grid 12) := box30612_4_gram8_rightRows.map Grid.ofRows
private theorem box30612_4_gram8_right_eq : splitChild? row30612Orientation.signs box30612_4_gram6_right 0 0 8 10 (-92663385251509) true = box30612_4_gram8_right := by decide +kernel

private def box30612_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_4_gram8_left.bind (run row30612Orientation.signs 2 0x74a885a7))).map Grid.toRows)
private def box30612_4_gram9_run0 : Option (Grid 12) := box30612_4_gram9_run0Rows.map Grid.ofRows
private theorem box30612_4_gram9_run0_eq : (box30612_4_gram8_left.bind (run row30612Orientation.signs 2 0x74a885a7)) = box30612_4_gram9_run0 := by decide +kernel

private theorem box30612_4_gram9_run : box30612_4_gram8_left.bind (run row30612Orientation.signs 2 0x74a885a7) = box30612_4_gram9_run0 :=
  box30612_4_gram9_run0_eq

private def box30612_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_4_gram9_run0 0 0 8 9 (91592069920696) false).map Grid.toRows)
private def box30612_4_gram9_left : Option (Grid 12) := box30612_4_gram9_leftRows.map Grid.ofRows
private theorem box30612_4_gram9_left_eq : splitChild? row30612Orientation.signs box30612_4_gram9_run0 0 0 8 9 (91592069920696) false = box30612_4_gram9_left := by decide +kernel

private def box30612_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_4_gram9_run0 0 0 8 9 (91592069920696) true).map Grid.toRows)
private def box30612_4_gram9_right : Option (Grid 12) := box30612_4_gram9_rightRows.map Grid.ofRows
private theorem box30612_4_gram9_right_eq : splitChild? row30612Orientation.signs box30612_4_gram9_run0 0 0 8 9 (91592069920696) true = box30612_4_gram9_right := by decide +kernel

private def box30612_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_4_gram9_left.bind (run row30612Orientation.signs 9 0xb68376a286b986a7a28776b582b9b3988297))).map Grid.toRows)
private def box30612_4_gram10_run0 : Option (Grid 12) := box30612_4_gram10_run0Rows.map Grid.ofRows
private theorem box30612_4_gram10_run0_eq : (box30612_4_gram9_left.bind (run row30612Orientation.signs 9 0xb68376a286b986a7a28776b582b9b3988297)) = box30612_4_gram10_run0 := by decide +kernel

private theorem box30612_4_gram10_run : box30612_4_gram9_left.bind (run row30612Orientation.signs 9 0xb68376a286b986a7a28776b582b9b3988297) = box30612_4_gram10_run0 :=
  box30612_4_gram10_run0_eq

private def box30612_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_4_gram10_run0 0 0 8 10 (-103857954392577) false).map Grid.toRows)
private def box30612_4_gram10_left : Option (Grid 12) := box30612_4_gram10_leftRows.map Grid.ofRows
private theorem box30612_4_gram10_left_eq : splitChild? row30612Orientation.signs box30612_4_gram10_run0 0 0 8 10 (-103857954392577) false = box30612_4_gram10_left := by decide +kernel

private def box30612_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_4_gram10_run0 0 0 8 10 (-103857954392577) true).map Grid.toRows)
private def box30612_4_gram10_right : Option (Grid 12) := box30612_4_gram10_rightRows.map Grid.ofRows
private theorem box30612_4_gram10_right_eq : splitChild? row30612Orientation.signs box30612_4_gram10_run0 0 0 8 10 (-103857954392577) true = box30612_4_gram10_right := by decide +kernel

private def box30612_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_4_gram10_left.bind (run row30612Orientation.signs 32 0xb741b721b42171b021b0b480b1702170b71021b74087b17571a4a184b083a163806370b2605270b1b0715071806171b0b470b1708160716031b8709850b786a7a386b17581a471a4a184b0839083a163806370b280617631816086b931b8709886a7a386b17571a4a184b683b083908381638063b0428061763186b986a74287b18581a471a4a184b683b083a1638163764373b9b7a8b4a874a873a8a39886a7))).map Grid.toRows)
private def box30612_4_gram11_run0 : Option (Grid 12) := box30612_4_gram11_run0Rows.map Grid.ofRows
private theorem box30612_4_gram11_run0_eq : (box30612_4_gram10_left.bind (run row30612Orientation.signs 32 0xb741b721b42171b021b0b480b1702170b71021b74087b17571a4a184b083a163806370b2605270b1b0715071806171b0b470b1708160716031b8709850b786a7a386b17581a471a4a184b0839083a163806370b280617631816086b931b8709886a7a386b17571a4a184b683b083908381638063b0428061763186b986a74287b18581a471a4a184b683b083a1638163764373b9b7a8b4a874a873a8a39886a7)) = box30612_4_gram11_run0 := by decide +kernel

private def box30612_4_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_4_gram11_run0.bind (run row30612Orientation.signs 32 0xb741b721b42171b021b0b480b1702170b71021b74087b17571a4a184b083a163806370b2605270b1b0715071806171b0b470b1708160716031b8709850b786a7a386b17581a471a4a184b0839083a163806370b280617631816086b931b87098))).map Grid.toRows)
private def box30612_4_gram11_run32 : Option (Grid 12) := box30612_4_gram11_run32Rows.map Grid.ofRows
private theorem box30612_4_gram11_run32_eq : (box30612_4_gram11_run0.bind (run row30612Orientation.signs 32 0xb741b721b42171b021b0b480b1702170b71021b74087b17571a4a184b083a163806370b2605270b1b0715071806171b0b470b1708160716031b8709850b786a7a386b17581a471a4a184b0839083a163806370b280617631816086b931b87098)) = box30612_4_gram11_run32 := by decide +kernel

private def box30612_4_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_4_gram11_run32.bind (run row30612Orientation.signs 16 0xb741b721b42171b021b0b480b1702170b71021b74087b17571a4a184b083a163))).map Grid.toRows)
private def box30612_4_gram11_run64 : Option (Grid 12) := box30612_4_gram11_run64Rows.map Grid.ofRows
private theorem box30612_4_gram11_run64_eq : (box30612_4_gram11_run32.bind (run row30612Orientation.signs 16 0xb741b721b42171b021b0b480b1702170b71021b74087b17571a4a184b083a163)) = box30612_4_gram11_run64 := by decide +kernel

private theorem box30612_4_gram11_run : box30612_4_gram10_left.bind (run row30612Orientation.signs 80 0xb741b721b42171b021b0b480b1702170b71021b74087b17571a4a184b083a163806370b2605270b1b0715071806171b0b470b1708160716031b8709850b786a7a386b17581a471a4a184b0839083a163806370b280617631816086b931b8709886a7a386b17571a4a184b683b083908381638063b0428061763186b986a74287b18581a471a4a184b683b083a1638163764373b9b7a8b4a874a873a8a39886a7) = box30612_4_gram11_run64 :=
  run_from_eq row30612Orientation.signs 32 48 0xb741b721b42171b021b0b480b1702170b71021b74087b17571a4a184b083a163806370b2605270b1b0715071806171b0b470b1708160716031b8709850b786a7a386b17581a471a4a184b0839083a163806370b280617631816086b931b8709886a7a386b17571a4a184b683b083908381638063b0428061763186b986a74287b18581a471a4a184b683b083a1638163764373b9b7a8b4a874a873a8a39886a7 box30612_4_gram11_run0_eq (run_from_eq row30612Orientation.signs 32 16 0xb741b721b42171b021b0b480b1702170b71021b74087b17571a4a184b083a163806370b2605270b1b0715071806171b0b470b1708160716031b8709850b786a7a386b17581a471a4a184b0839083a163806370b280617631816086b931b87098 box30612_4_gram11_run32_eq (box30612_4_gram11_run64_eq))

def box30612_4_gram11 : Tree 12 := .close 80 0xb741b721b42171b021b0b480b1702170b71021b74087b17571a4a184b083a163806370b2605270b1b0715071806171b0b470b1708160716031b8709850b786a7a386b17581a471a4a184b0839083a163806370b280617631816086b931b8709886a7a386b17571a4a184b683b083908381638063b0428061763186b986a74287b18581a471a4a184b683b083a1638163764373b9b7a8b4a874a873a8a39886a7
private theorem box30612_4_gram11_checked : box30612_4_gram11.checkToFrom row30612Orientation.signs (fun _ => false) box30612_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box30612_4_gram11_run (by decide +kernel)

private def box30612_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_4_gram10_right.bind (run row30612Orientation.signs 9 0x31a6a386a184816386a986a776b9b7a897a8))).map Grid.toRows)
private def box30612_4_gram12_run0 : Option (Grid 12) := box30612_4_gram12_run0Rows.map Grid.ofRows
private theorem box30612_4_gram12_run0_eq : (box30612_4_gram10_right.bind (run row30612Orientation.signs 9 0x31a6a386a184816386a986a776b9b7a897a8)) = box30612_4_gram12_run0 := by decide +kernel

private theorem box30612_4_gram12_run : box30612_4_gram10_right.bind (run row30612Orientation.signs 9 0x31a6a386a184816386a986a776b9b7a897a8) = box30612_4_gram12_run0 :=
  box30612_4_gram12_run0_eq

def box30612_4_gram12 : Tree 12 := .close 9 0x31a6a386a184816386a986a776b9b7a897a8
private theorem box30612_4_gram12_checked : box30612_4_gram12.checkToFrom row30612Orientation.signs (fun _ => false) box30612_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box30612_4_gram12_run (by decide +kernel)

def box30612_4_gram10 : Tree 12 := .split 9 0xb68376a286b986a7a28776b582b9b3988297 8 10 (-103857954392577) box30612_4_gram11 box30612_4_gram12
private theorem box30612_4_gram10_checked : box30612_4_gram10.checkToFrom row30612Orientation.signs (fun _ => false) box30612_4_gram9_left = true :=
  Tree.checkToFrom_split_eq box30612_4_gram10_run box30612_4_gram10_left_eq box30612_4_gram10_right_eq box30612_4_gram11_checked box30612_4_gram12_checked

private def box30612_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_4_gram9_right.bind (run row30612Orientation.signs 32 0x216561a4a184a15481939183a153914394a25462645242515341543121b081602130312021ba53b831b8a2874287a596b185917581a471a4a184b09380939083a16381635462b04290426042806181603160423085ba86b985b963b982b932b995b886a785a7829792a6a596b69581a4b0938093a163406376a295a294a29042604263b995b8a2874287b695423085b982b932b995b894a8b498b398a398))).map Grid.toRows)
private def box30612_4_gram13_run0 : Option (Grid 12) := box30612_4_gram13_run0Rows.map Grid.ofRows
private theorem box30612_4_gram13_run0_eq : (box30612_4_gram9_right.bind (run row30612Orientation.signs 32 0x216561a4a184a15481939183a153914394a25462645242515341543121b081602130312021ba53b831b8a2874287a596b185917581a471a4a184b09380939083a16381635462b04290426042806181603160423085ba86b985b963b982b932b995b886a785a7829792a6a596b69581a4b0938093a163406376a295a294a29042604263b995b8a2874287b695423085b982b932b995b894a8b498b398a398)) = box30612_4_gram13_run0 := by decide +kernel

private def box30612_4_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_4_gram13_run0.bind (run row30612Orientation.signs 32 0x216561a4a184a15481939183a153914394a25462645242515341543121b081602130312021ba53b831b8a2874287a596b185917581a471a4a184b09380939083a16381635462b04290426042806181603160423085ba86b985b963b982b9))).map Grid.toRows)
private def box30612_4_gram13_run32 : Option (Grid 12) := box30612_4_gram13_run32Rows.map Grid.ofRows
private theorem box30612_4_gram13_run32_eq : (box30612_4_gram13_run0.bind (run row30612Orientation.signs 32 0x216561a4a184a15481939183a153914394a25462645242515341543121b081602130312021ba53b831b8a2874287a596b185917581a471a4a184b09380939083a16381635462b04290426042806181603160423085ba86b985b963b982b9)) = box30612_4_gram13_run32 := by decide +kernel

private def box30612_4_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_4_gram13_run32.bind (run row30612Orientation.signs 15 0x216561a4a184a15481939183a153914394a25462645242515341543121b0))).map Grid.toRows)
private def box30612_4_gram13_run64 : Option (Grid 12) := box30612_4_gram13_run64Rows.map Grid.ofRows
private theorem box30612_4_gram13_run64_eq : (box30612_4_gram13_run32.bind (run row30612Orientation.signs 15 0x216561a4a184a15481939183a153914394a25462645242515341543121b0)) = box30612_4_gram13_run64 := by decide +kernel

private theorem box30612_4_gram13_run : box30612_4_gram9_right.bind (run row30612Orientation.signs 79 0x216561a4a184a15481939183a153914394a25462645242515341543121b081602130312021ba53b831b8a2874287a596b185917581a471a4a184b09380939083a16381635462b04290426042806181603160423085ba86b985b963b982b932b995b886a785a7829792a6a596b69581a4b0938093a163406376a295a294a29042604263b995b8a2874287b695423085b982b932b995b894a8b498b398a398) = box30612_4_gram13_run64 :=
  run_from_eq row30612Orientation.signs 32 47 0x216561a4a184a15481939183a153914394a25462645242515341543121b081602130312021ba53b831b8a2874287a596b185917581a471a4a184b09380939083a16381635462b04290426042806181603160423085ba86b985b963b982b932b995b886a785a7829792a6a596b69581a4b0938093a163406376a295a294a29042604263b995b8a2874287b695423085b982b932b995b894a8b498b398a398 box30612_4_gram13_run0_eq (run_from_eq row30612Orientation.signs 32 15 0x216561a4a184a15481939183a153914394a25462645242515341543121b081602130312021ba53b831b8a2874287a596b185917581a471a4a184b09380939083a16381635462b04290426042806181603160423085ba86b985b963b982b9 box30612_4_gram13_run32_eq (box30612_4_gram13_run64_eq))

def box30612_4_gram13 : Tree 12 := .close 79 0x216561a4a184a15481939183a153914394a25462645242515341543121b081602130312021ba53b831b8a2874287a596b185917581a471a4a184b09380939083a16381635462b04290426042806181603160423085ba86b985b963b982b932b995b886a785a7829792a6a596b69581a4b0938093a163406376a295a294a29042604263b995b8a2874287b695423085b982b932b995b894a8b498b398a398
private theorem box30612_4_gram13_checked : box30612_4_gram13.checkToFrom row30612Orientation.signs (fun _ => false) box30612_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box30612_4_gram13_run (by decide +kernel)

def box30612_4_gram9 : Tree 12 := .split 2 0x74a885a7 8 9 (91592069920696) box30612_4_gram10 box30612_4_gram13
private theorem box30612_4_gram9_checked : box30612_4_gram9.checkToFrom row30612Orientation.signs (fun _ => false) box30612_4_gram8_left = true :=
  Tree.checkToFrom_split_eq box30612_4_gram9_run box30612_4_gram9_left_eq box30612_4_gram9_right_eq box30612_4_gram10_checked box30612_4_gram13_checked

private def box30612_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_4_gram8_right.bind (run row30612Orientation.signs 4 0x86a776a285ba85a7))).map Grid.toRows)
private def box30612_4_gram14_run0 : Option (Grid 12) := box30612_4_gram14_run0Rows.map Grid.ofRows
private theorem box30612_4_gram14_run0_eq : (box30612_4_gram8_right.bind (run row30612Orientation.signs 4 0x86a776a285ba85a7)) = box30612_4_gram14_run0 := by decide +kernel

private theorem box30612_4_gram14_run : box30612_4_gram8_right.bind (run row30612Orientation.signs 4 0x86a776a285ba85a7) = box30612_4_gram14_run0 :=
  box30612_4_gram14_run0_eq

private def box30612_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_4_gram14_run0 0 0 8 9 (91592069920696) false).map Grid.toRows)
private def box30612_4_gram14_left : Option (Grid 12) := box30612_4_gram14_leftRows.map Grid.ofRows
private theorem box30612_4_gram14_left_eq : splitChild? row30612Orientation.signs box30612_4_gram14_run0 0 0 8 9 (91592069920696) false = box30612_4_gram14_left := by decide +kernel

private def box30612_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_4_gram14_run0 0 0 8 9 (91592069920696) true).map Grid.toRows)
private def box30612_4_gram14_right : Option (Grid 12) := box30612_4_gram14_rightRows.map Grid.ofRows
private theorem box30612_4_gram14_right_eq : splitChild? row30612Orientation.signs box30612_4_gram14_run0 0 0 8 9 (91592069920696) true = box30612_4_gram14_right := by decide +kernel

private def box30612_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_4_gram14_left.bind (run row30612Orientation.signs 4 0x986586b986a995b8))).map Grid.toRows)
private def box30612_4_gram15_run0 : Option (Grid 12) := box30612_4_gram15_run0Rows.map Grid.ofRows
private theorem box30612_4_gram15_run0_eq : (box30612_4_gram14_left.bind (run row30612Orientation.signs 4 0x986586b986a995b8)) = box30612_4_gram15_run0 := by decide +kernel

private theorem box30612_4_gram15_run : box30612_4_gram14_left.bind (run row30612Orientation.signs 4 0x986586b986a995b8) = box30612_4_gram15_run0 :=
  box30612_4_gram15_run0_eq

def box30612_4_gram15 : Tree 12 := .close 4 0x986586b986a995b8
private theorem box30612_4_gram15_checked : box30612_4_gram15.checkToFrom row30612Orientation.signs (fun _ => false) box30612_4_gram14_left = true :=
  Tree.checkToFrom_close_eq box30612_4_gram15_run (by decide +kernel)

private def box30612_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_4_gram14_right.bind (run row30612Orientation.signs 1 0xb398))).map Grid.toRows)
private def box30612_4_gram16_run0 : Option (Grid 12) := box30612_4_gram16_run0Rows.map Grid.ofRows
private theorem box30612_4_gram16_run0_eq : (box30612_4_gram14_right.bind (run row30612Orientation.signs 1 0xb398)) = box30612_4_gram16_run0 := by decide +kernel

private theorem box30612_4_gram16_run : box30612_4_gram14_right.bind (run row30612Orientation.signs 1 0xb398) = box30612_4_gram16_run0 :=
  box30612_4_gram16_run0_eq

private def box30612_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_4_gram16_run0 0 0 8 10 (-81468816110441) false).map Grid.toRows)
private def box30612_4_gram16_left : Option (Grid 12) := box30612_4_gram16_leftRows.map Grid.ofRows
private theorem box30612_4_gram16_left_eq : splitChild? row30612Orientation.signs box30612_4_gram16_run0 0 0 8 10 (-81468816110441) false = box30612_4_gram16_left := by decide +kernel

private def box30612_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_4_gram16_run0 0 0 8 10 (-81468816110441) true).map Grid.toRows)
private def box30612_4_gram16_right : Option (Grid 12) := box30612_4_gram16_rightRows.map Grid.ofRows
private theorem box30612_4_gram16_right_eq : splitChild? row30612Orientation.signs box30612_4_gram16_run0 0 0 8 10 (-81468816110441) true = box30612_4_gram16_right := by decide +kernel

private def box30612_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_4_gram16_left.bind (run row30612Orientation.signs 16 0x5431316063b954b853b843b8b4a885a7b4a7a587b69595b8b7a875a874a885a7))).map Grid.toRows)
private def box30612_4_gram17_run0 : Option (Grid 12) := box30612_4_gram17_run0Rows.map Grid.ofRows
private theorem box30612_4_gram17_run0_eq : (box30612_4_gram16_left.bind (run row30612Orientation.signs 16 0x5431316063b954b853b843b8b4a885a7b4a7a587b69595b8b7a875a874a885a7)) = box30612_4_gram17_run0 := by decide +kernel

private theorem box30612_4_gram17_run : box30612_4_gram16_left.bind (run row30612Orientation.signs 16 0x5431316063b954b853b843b8b4a885a7b4a7a587b69595b8b7a875a874a885a7) = box30612_4_gram17_run0 :=
  box30612_4_gram17_run0_eq

def box30612_4_gram17 : Tree 12 := .close 16 0x5431316063b954b853b843b8b4a885a7b4a7a587b69595b8b7a875a874a885a7
private theorem box30612_4_gram17_checked : box30612_4_gram17.checkToFrom row30612Orientation.signs (fun _ => false) box30612_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box30612_4_gram17_run (by decide +kernel)

private def box30612_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_4_gram16_right.bind (run row30612Orientation.signs 22 0x645353415431316063b953b843b8b6a8b4a8b6a786a785a7b4a754a7a587768485ba86b9b7a875a874a8ba98))).map Grid.toRows)
private def box30612_4_gram18_run0 : Option (Grid 12) := box30612_4_gram18_run0Rows.map Grid.ofRows
private theorem box30612_4_gram18_run0_eq : (box30612_4_gram16_right.bind (run row30612Orientation.signs 22 0x645353415431316063b953b843b8b6a8b4a8b6a786a785a7b4a754a7a587768485ba86b9b7a875a874a8ba98)) = box30612_4_gram18_run0 := by decide +kernel

private theorem box30612_4_gram18_run : box30612_4_gram16_right.bind (run row30612Orientation.signs 22 0x645353415431316063b953b843b8b6a8b4a8b6a786a785a7b4a754a7a587768485ba86b9b7a875a874a8ba98) = box30612_4_gram18_run0 :=
  box30612_4_gram18_run0_eq

def box30612_4_gram18 : Tree 12 := .close 22 0x645353415431316063b953b843b8b6a8b4a8b6a786a785a7b4a754a7a587768485ba86b9b7a875a874a8ba98
private theorem box30612_4_gram18_checked : box30612_4_gram18.checkToFrom row30612Orientation.signs (fun _ => false) box30612_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box30612_4_gram18_run (by decide +kernel)

def box30612_4_gram16 : Tree 12 := .split 1 0xb398 8 10 (-81468816110441) box30612_4_gram17 box30612_4_gram18
private theorem box30612_4_gram16_checked : box30612_4_gram16.checkToFrom row30612Orientation.signs (fun _ => false) box30612_4_gram14_right = true :=
  Tree.checkToFrom_split_eq box30612_4_gram16_run box30612_4_gram16_left_eq box30612_4_gram16_right_eq box30612_4_gram17_checked box30612_4_gram18_checked

def box30612_4_gram14 : Tree 12 := .split 4 0x86a776a285ba85a7 8 9 (91592069920696) box30612_4_gram15 box30612_4_gram16
private theorem box30612_4_gram14_checked : box30612_4_gram14.checkToFrom row30612Orientation.signs (fun _ => false) box30612_4_gram8_right = true :=
  Tree.checkToFrom_split_eq box30612_4_gram14_run box30612_4_gram14_left_eq box30612_4_gram14_right_eq box30612_4_gram15_checked box30612_4_gram16_checked

def box30612_4_gram8 : Tree 12 := .split 0 0x0 8 10 (-92663385251509) box30612_4_gram9 box30612_4_gram14
private theorem box30612_4_gram8_checked : box30612_4_gram8.checkToFrom row30612Orientation.signs (fun _ => false) box30612_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box30612_4_gram8_run box30612_4_gram8_left_eq box30612_4_gram8_right_eq box30612_4_gram9_checked box30612_4_gram14_checked

def box30612_4_gram6 : Tree 12 := .split 3 0x829774a882a7 8 9 (69560036748830) box30612_4_gram7 box30612_4_gram8
private theorem box30612_4_gram6_checked : box30612_4_gram6.checkToFrom row30612Orientation.signs (fun _ => false) box30612_4_gram5_left = true :=
  Tree.checkToFrom_split_eq box30612_4_gram6_run box30612_4_gram6_left_eq box30612_4_gram6_right_eq box30612_4_gram7_checked box30612_4_gram8_checked

private def box30612_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_4_gram5_right.bind (run row30612Orientation.signs 15 0xa598958798a685969586869586b985a995a885a798a5a87485ba74a886a4))).map Grid.toRows)
private def box30612_4_gram19_run0 : Option (Grid 12) := box30612_4_gram19_run0Rows.map Grid.ofRows
private theorem box30612_4_gram19_run0_eq : (box30612_4_gram5_right.bind (run row30612Orientation.signs 15 0xa598958798a685969586869586b985a995a885a798a5a87485ba74a886a4)) = box30612_4_gram19_run0 := by decide +kernel

private theorem box30612_4_gram19_run : box30612_4_gram5_right.bind (run row30612Orientation.signs 15 0xa598958798a685969586869586b985a995a885a798a5a87485ba74a886a4) = box30612_4_gram19_run0 :=
  box30612_4_gram19_run0_eq

def box30612_4_gram19 : Tree 12 := .close 15 0xa598958798a685969586869586b985a995a885a798a5a87485ba74a886a4
private theorem box30612_4_gram19_checked : box30612_4_gram19.checkToFrom row30612Orientation.signs (fun _ => false) box30612_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box30612_4_gram19_run (by decide +kernel)

def box30612_4_gram5 : Tree 12 := .split 3 0x423032b9b398 8 10 (-70274246969372) box30612_4_gram6 box30612_4_gram19
private theorem box30612_4_gram5_checked : box30612_4_gram5.checkToFrom row30612Orientation.signs (fun _ => false) box30612_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box30612_4_gram5_run box30612_4_gram5_left_eq box30612_4_gram5_right_eq box30612_4_gram6_checked box30612_4_gram19_checked

private theorem box30612_4_gram20_run : box30612_4_gram4_right.bind (run row30612Orientation.signs 0 0x0) = box30612_4_gram4_right :=
  run_from_zero row30612Orientation.signs 0 box30612_4_gram4_right

private def box30612_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_4_gram4_right 0 0 8 10 (-70274246969372) false).map Grid.toRows)
private def box30612_4_gram20_left : Option (Grid 12) := box30612_4_gram20_leftRows.map Grid.ofRows
private theorem box30612_4_gram20_left_eq : splitChild? row30612Orientation.signs box30612_4_gram4_right 0 0 8 10 (-70274246969372) false = box30612_4_gram20_left := by decide +kernel

private def box30612_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_4_gram4_right 0 0 8 10 (-70274246969372) true).map Grid.toRows)
private def box30612_4_gram20_right : Option (Grid 12) := box30612_4_gram20_rightRows.map Grid.ofRows
private theorem box30612_4_gram20_right_eq : splitChild? row30612Orientation.signs box30612_4_gram4_right 0 0 8 10 (-70274246969372) true = box30612_4_gram20_right := by decide +kernel

private def box30612_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_4_gram20_left.bind (run row30612Orientation.signs 2 0x85a782a7))).map Grid.toRows)
private def box30612_4_gram21_run0 : Option (Grid 12) := box30612_4_gram21_run0Rows.map Grid.ofRows
private theorem box30612_4_gram21_run0_eq : (box30612_4_gram20_left.bind (run row30612Orientation.signs 2 0x85a782a7)) = box30612_4_gram21_run0 := by decide +kernel

private theorem box30612_4_gram21_run : box30612_4_gram20_left.bind (run row30612Orientation.signs 2 0x85a782a7) = box30612_4_gram21_run0 :=
  box30612_4_gram21_run0_eq

private def box30612_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_4_gram21_run0 0 0 8 9 (151363181069525) false).map Grid.toRows)
private def box30612_4_gram21_left : Option (Grid 12) := box30612_4_gram21_leftRows.map Grid.ofRows
private theorem box30612_4_gram21_left_eq : splitChild? row30612Orientation.signs box30612_4_gram21_run0 0 0 8 9 (151363181069525) false = box30612_4_gram21_left := by decide +kernel

private def box30612_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_4_gram21_run0 0 0 8 9 (151363181069525) true).map Grid.toRows)
private def box30612_4_gram21_right : Option (Grid 12) := box30612_4_gram21_rightRows.map Grid.ofRows
private theorem box30612_4_gram21_right_eq : splitChild? row30612Orientation.signs box30612_4_gram21_run0 0 0 8 9 (151363181069525) true = box30612_4_gram21_right := by decide +kernel

private def box30612_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_4_gram21_left.bind (run row30612Orientation.signs 2 0x85b982b9))).map Grid.toRows)
private def box30612_4_gram22_run0 : Option (Grid 12) := box30612_4_gram22_run0Rows.map Grid.ofRows
private theorem box30612_4_gram22_run0_eq : (box30612_4_gram21_left.bind (run row30612Orientation.signs 2 0x85b982b9)) = box30612_4_gram22_run0 := by decide +kernel

private theorem box30612_4_gram22_run : box30612_4_gram21_left.bind (run row30612Orientation.signs 2 0x85b982b9) = box30612_4_gram22_run0 :=
  box30612_4_gram22_run0_eq

private def box30612_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_4_gram22_run0 0 0 8 10 (-92663385251509) false).map Grid.toRows)
private def box30612_4_gram22_left : Option (Grid 12) := box30612_4_gram22_leftRows.map Grid.ofRows
private theorem box30612_4_gram22_left_eq : splitChild? row30612Orientation.signs box30612_4_gram22_run0 0 0 8 10 (-92663385251509) false = box30612_4_gram22_left := by decide +kernel

private def box30612_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_4_gram22_run0 0 0 8 10 (-92663385251509) true).map Grid.toRows)
private def box30612_4_gram22_right : Option (Grid 12) := box30612_4_gram22_rightRows.map Grid.ofRows
private theorem box30612_4_gram22_right_eq : splitChild? row30612Orientation.signs box30612_4_gram22_run0 0 0 8 10 (-92663385251509) true = box30612_4_gram22_right := by decide +kernel

private def box30612_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_4_gram22_left.bind (run row30612Orientation.signs 1 0xa098))).map Grid.toRows)
private def box30612_4_gram23_run0 : Option (Grid 12) := box30612_4_gram23_run0Rows.map Grid.ofRows
private theorem box30612_4_gram23_run0_eq : (box30612_4_gram22_left.bind (run row30612Orientation.signs 1 0xa098)) = box30612_4_gram23_run0 := by decide +kernel

private theorem box30612_4_gram23_run : box30612_4_gram22_left.bind (run row30612Orientation.signs 1 0xa098) = box30612_4_gram23_run0 :=
  box30612_4_gram23_run0_eq

def box30612_4_gram23 : Tree 12 := .close 1 0xa098
private theorem box30612_4_gram23_checked : box30612_4_gram23.checkToFrom row30612Orientation.signs (fun _ => false) box30612_4_gram22_left = true :=
  Tree.checkToFrom_close_eq box30612_4_gram23_run (by decide +kernel)

private def box30612_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_4_gram22_right.bind (run row30612Orientation.signs 32 0x946242919271946121b091a06490b098a0964096b1759175609471849083a052b0618061b051a04181bab1a85086a185b175a184718481648160864086b9b695809395b84287906485ba94a874a8))).map Grid.toRows)
private def box30612_4_gram24_run0 : Option (Grid 12) := box30612_4_gram24_run0Rows.map Grid.ofRows
private theorem box30612_4_gram24_run0_eq : (box30612_4_gram22_right.bind (run row30612Orientation.signs 32 0x946242919271946121b091a06490b098a0964096b1759175609471849083a052b0618061b051a04181bab1a85086a185b175a184718481648160864086b9b695809395b84287906485ba94a874a8)) = box30612_4_gram24_run0 := by decide +kernel

private def box30612_4_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_4_gram24_run0.bind (run row30612Orientation.signs 7 0x946242919271946121b091a06490))).map Grid.toRows)
private def box30612_4_gram24_run32 : Option (Grid 12) := box30612_4_gram24_run32Rows.map Grid.ofRows
private theorem box30612_4_gram24_run32_eq : (box30612_4_gram24_run0.bind (run row30612Orientation.signs 7 0x946242919271946121b091a06490)) = box30612_4_gram24_run32 := by decide +kernel

private theorem box30612_4_gram24_run : box30612_4_gram22_right.bind (run row30612Orientation.signs 39 0x946242919271946121b091a06490b098a0964096b1759175609471849083a052b0618061b051a04181bab1a85086a185b175a184718481648160864086b9b695809395b84287906485ba94a874a8) = box30612_4_gram24_run32 :=
  run_from_eq row30612Orientation.signs 32 7 0x946242919271946121b091a06490b098a0964096b1759175609471849083a052b0618061b051a04181bab1a85086a185b175a184718481648160864086b9b695809395b84287906485ba94a874a8 box30612_4_gram24_run0_eq (box30612_4_gram24_run32_eq)

def box30612_4_gram24 : Tree 12 := .close 39 0x946242919271946121b091a06490b098a0964096b1759175609471849083a052b0618061b051a04181bab1a85086a185b175a184718481648160864086b9b695809395b84287906485ba94a874a8
private theorem box30612_4_gram24_checked : box30612_4_gram24.checkToFrom row30612Orientation.signs (fun _ => false) box30612_4_gram22_right = true :=
  Tree.checkToFrom_close_eq box30612_4_gram24_run (by decide +kernel)

def box30612_4_gram22 : Tree 12 := .split 2 0x85b982b9 8 10 (-92663385251509) box30612_4_gram23 box30612_4_gram24
private theorem box30612_4_gram22_checked : box30612_4_gram22.checkToFrom row30612Orientation.signs (fun _ => false) box30612_4_gram21_left = true :=
  Tree.checkToFrom_split_eq box30612_4_gram22_run box30612_4_gram22_left_eq box30612_4_gram22_right_eq box30612_4_gram23_checked box30612_4_gram24_checked

private def box30612_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_4_gram21_right.bind (run row30612Orientation.signs 1 0xa098))).map Grid.toRows)
private def box30612_4_gram25_run0 : Option (Grid 12) := box30612_4_gram25_run0Rows.map Grid.ofRows
private theorem box30612_4_gram25_run0_eq : (box30612_4_gram21_right.bind (run row30612Orientation.signs 1 0xa098)) = box30612_4_gram25_run0 := by decide +kernel

private theorem box30612_4_gram25_run : box30612_4_gram21_right.bind (run row30612Orientation.signs 1 0xa098) = box30612_4_gram25_run0 :=
  box30612_4_gram25_run0_eq

def box30612_4_gram25 : Tree 12 := .close 1 0xa098
private theorem box30612_4_gram25_checked : box30612_4_gram25.checkToFrom row30612Orientation.signs (fun _ => false) box30612_4_gram21_right = true :=
  Tree.checkToFrom_close_eq box30612_4_gram25_run (by decide +kernel)

def box30612_4_gram21 : Tree 12 := .split 2 0x85a782a7 8 9 (151363181069525) box30612_4_gram22 box30612_4_gram25
private theorem box30612_4_gram21_checked : box30612_4_gram21.checkToFrom row30612Orientation.signs (fun _ => false) box30612_4_gram20_left = true :=
  Tree.checkToFrom_split_eq box30612_4_gram21_run box30612_4_gram21_left_eq box30612_4_gram21_right_eq box30612_4_gram22_checked box30612_4_gram25_checked

private def box30612_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_4_gram20_right.bind (run row30612Orientation.signs 5 0x74a8a87474a8a87474a8))).map Grid.toRows)
private def box30612_4_gram26_run0 : Option (Grid 12) := box30612_4_gram26_run0Rows.map Grid.ofRows
private theorem box30612_4_gram26_run0_eq : (box30612_4_gram20_right.bind (run row30612Orientation.signs 5 0x74a8a87474a8a87474a8)) = box30612_4_gram26_run0 := by decide +kernel

private theorem box30612_4_gram26_run : box30612_4_gram20_right.bind (run row30612Orientation.signs 5 0x74a8a87474a8a87474a8) = box30612_4_gram26_run0 :=
  box30612_4_gram26_run0_eq

def box30612_4_gram26 : Tree 12 := .close 5 0x74a8a87474a8a87474a8
private theorem box30612_4_gram26_checked : box30612_4_gram26.checkToFrom row30612Orientation.signs (fun _ => false) box30612_4_gram20_right = true :=
  Tree.checkToFrom_close_eq box30612_4_gram26_run (by decide +kernel)

def box30612_4_gram20 : Tree 12 := .split 0 0x0 8 10 (-70274246969372) box30612_4_gram21 box30612_4_gram26
private theorem box30612_4_gram20_checked : box30612_4_gram20.checkToFrom row30612Orientation.signs (fun _ => false) box30612_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box30612_4_gram20_run box30612_4_gram20_left_eq box30612_4_gram20_right_eq box30612_4_gram21_checked box30612_4_gram26_checked

def box30612_4_gram4 : Tree 12 := .split 1 0x86a4 8 9 (113624103092562) box30612_4_gram5 box30612_4_gram20
private theorem box30612_4_gram4_checked : box30612_4_gram4.checkToFrom row30612Orientation.signs (fun _ => false) box30612_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box30612_4_gram4_run box30612_4_gram4_left_eq box30612_4_gram4_right_eq box30612_4_gram5_checked box30612_4_gram20_checked

def box30612_4_gram0 : Tree 12 := .split 10 0xb69595b7a2b7a897a29774a3914395b240613160 8 10 (-115052523533645) box30612_4_gram1 box30612_4_gram4
private theorem box30612_4_gram0_checked : box30612_4_gram0.checkToFrom row30612Orientation.signs (fun _ => false) box30612_4_start = true :=
  Tree.checkToFrom_split_eq box30612_4_gram0_run box30612_4_gram0_left_eq box30612_4_gram0_right_eq box30612_4_gram1_checked box30612_4_gram4_checked

def box30612_4 : CoherenceTree 12 := .box box30612_4_gram0

theorem box30612_4_checked : box30612_4.withAngles row30612Pattern row30612Orientation.signs row30612Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30612Pattern) (s := row30612Orientation.signs) (cuts := row30612Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box30612_4_gram0)
    box30612_4_start_eq box30612_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
