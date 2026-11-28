module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part116.Row27519Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part116.Row27519Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27519 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27519_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27519Pattern row27519Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box27519_1_start : Option (Grid 12) := box27519_1_startRows.map Grid.ofRows
private theorem box27519_1_start_eq : (some (angleStart row27519Pattern row27519Cuts (204157319045446, 204526754952379))) = box27519_1_start := by decide +kernel

private def box27519_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_1_start.bind (run row27519Orientation.signs 1 0x84a7))).map Grid.toRows)
private def box27519_1_gram0_run0 : Option (Grid 12) := box27519_1_gram0_run0Rows.map Grid.ofRows
private theorem box27519_1_gram0_run0_eq : (box27519_1_start.bind (run row27519Orientation.signs 1 0x84a7)) = box27519_1_gram0_run0 := by decide +kernel

private theorem box27519_1_gram0_run : box27519_1_start.bind (run row27519Orientation.signs 1 0x84a7) = box27519_1_gram0_run0 :=
  box27519_1_gram0_run0_eq

private def box27519_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_1_gram0_run0 0 0 5 9 (-100534476884739) false).map Grid.toRows)
private def box27519_1_gram0_left : Option (Grid 12) := box27519_1_gram0_leftRows.map Grid.ofRows
private theorem box27519_1_gram0_left_eq : splitChild? row27519Orientation.signs box27519_1_gram0_run0 0 0 5 9 (-100534476884739) false = box27519_1_gram0_left := by decide +kernel

private def box27519_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_1_gram0_run0 0 0 5 9 (-100534476884739) true).map Grid.toRows)
private def box27519_1_gram0_right : Option (Grid 12) := box27519_1_gram0_rightRows.map Grid.ofRows
private theorem box27519_1_gram0_right_eq : splitChild? row27519Orientation.signs box27519_1_gram0_run0 0 0 5 9 (-100534476884739) true = box27519_1_gram0_right := by decide +kernel

private def box27519_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_1_gram0_left.bind (run row27519Orientation.signs 6 0x917460949671719471849153))).map Grid.toRows)
private def box27519_1_gram1_run0 : Option (Grid 12) := box27519_1_gram1_run0Rows.map Grid.ofRows
private theorem box27519_1_gram1_run0_eq : (box27519_1_gram0_left.bind (run row27519Orientation.signs 6 0x917460949671719471849153)) = box27519_1_gram1_run0 := by decide +kernel

private theorem box27519_1_gram1_run : box27519_1_gram0_left.bind (run row27519Orientation.signs 6 0x917460949671719471849153) = box27519_1_gram1_run0 :=
  box27519_1_gram1_run0_eq

private def box27519_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_1_gram1_run0 0 0 1 9 (99765139966773) false).map Grid.toRows)
private def box27519_1_gram1_left : Option (Grid 12) := box27519_1_gram1_leftRows.map Grid.ofRows
private theorem box27519_1_gram1_left_eq : splitChild? row27519Orientation.signs box27519_1_gram1_run0 0 0 1 9 (99765139966773) false = box27519_1_gram1_left := by decide +kernel

private def box27519_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_1_gram1_run0 0 0 1 9 (99765139966773) true).map Grid.toRows)
private def box27519_1_gram1_right : Option (Grid 12) := box27519_1_gram1_rightRows.map Grid.ofRows
private theorem box27519_1_gram1_right_eq : splitChild? row27519Orientation.signs box27519_1_gram1_run0 0 0 1 9 (99765139966773) true = box27519_1_gram1_right := by decide +kernel

private def box27519_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_1_gram1_left.bind (run row27519Orientation.signs 18 0x706460727062769170919761719076206094718484936072706276914391709196719831))).map Grid.toRows)
private def box27519_1_gram2_run0 : Option (Grid 12) := box27519_1_gram2_run0Rows.map Grid.ofRows
private theorem box27519_1_gram2_run0_eq : (box27519_1_gram1_left.bind (run row27519Orientation.signs 18 0x706460727062769170919761719076206094718484936072706276914391709196719831)) = box27519_1_gram2_run0 := by decide +kernel

private theorem box27519_1_gram2_run : box27519_1_gram1_left.bind (run row27519Orientation.signs 18 0x706460727062769170919761719076206094718484936072706276914391709196719831) = box27519_1_gram2_run0 :=
  box27519_1_gram2_run0_eq

def box27519_1_gram2 : Tree 12 := .close 18 0x706460727062769170919761719076206094718484936072706276914391709196719831
private theorem box27519_1_gram2_checked : box27519_1_gram2.checkToFrom row27519Orientation.signs (fun _ => false) box27519_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box27519_1_gram2_run (by decide +kernel)

private def box27519_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_1_gram1_right.bind (run row27519Orientation.signs 25 0x6094a7847184a674706284a176919671321065b9ba95b195a195718484a121609510a1956394609443915091967190319510))).map Grid.toRows)
private def box27519_1_gram3_run0 : Option (Grid 12) := box27519_1_gram3_run0Rows.map Grid.ofRows
private theorem box27519_1_gram3_run0_eq : (box27519_1_gram1_right.bind (run row27519Orientation.signs 25 0x6094a7847184a674706284a176919671321065b9ba95b195a195718484a121609510a1956394609443915091967190319510)) = box27519_1_gram3_run0 := by decide +kernel

private theorem box27519_1_gram3_run : box27519_1_gram1_right.bind (run row27519Orientation.signs 25 0x6094a7847184a674706284a176919671321065b9ba95b195a195718484a121609510a1956394609443915091967190319510) = box27519_1_gram3_run0 :=
  box27519_1_gram3_run0_eq

private def box27519_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_1_gram3_run0 0 0 1 9 (124108373998285) false).map Grid.toRows)
private def box27519_1_gram3_left : Option (Grid 12) := box27519_1_gram3_leftRows.map Grid.ofRows
private theorem box27519_1_gram3_left_eq : splitChild? row27519Orientation.signs box27519_1_gram3_run0 0 0 1 9 (124108373998285) false = box27519_1_gram3_left := by decide +kernel

private def box27519_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_1_gram3_run0 0 0 1 9 (124108373998285) true).map Grid.toRows)
private def box27519_1_gram3_right : Option (Grid 12) := box27519_1_gram3_rightRows.map Grid.ofRows
private theorem box27519_1_gram3_right_eq : splitChild? row27519Orientation.signs box27519_1_gram3_run0 0 0 1 9 (124108373998285) true = box27519_1_gram3_right := by decide +kernel

private def box27519_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_1_gram3_left.bind (run row27519Orientation.signs 32 0xa621213061203210a6b9a287a2b5ba953265a165639461946094a784a76465b363727691a671967184718271a761b261526173414031719021607620612095105210a6b96394609465b3637260727062769173914391709150914091967190317190))).map Grid.toRows)
private def box27519_1_gram4_run0 : Option (Grid 12) := box27519_1_gram4_run0Rows.map Grid.ofRows
private theorem box27519_1_gram4_run0_eq : (box27519_1_gram3_left.bind (run row27519Orientation.signs 32 0xa621213061203210a6b9a287a2b5ba953265a165639461946094a784a76465b363727691a671967184718271a761b261526173414031719021607620612095105210a6b96394609465b3637260727062769173914391709150914091967190317190)) = box27519_1_gram4_run0 := by decide +kernel

private def box27519_1_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_1_gram4_run0.bind (run row27519Orientation.signs 17 0xa621213061203210a6b9a287a2b5ba953265a165639461946094a784a76465b36372))).map Grid.toRows)
private def box27519_1_gram4_run32 : Option (Grid 12) := box27519_1_gram4_run32Rows.map Grid.ofRows
private theorem box27519_1_gram4_run32_eq : (box27519_1_gram4_run0.bind (run row27519Orientation.signs 17 0xa621213061203210a6b9a287a2b5ba953265a165639461946094a784a76465b36372)) = box27519_1_gram4_run32 := by decide +kernel

private theorem box27519_1_gram4_run : box27519_1_gram3_left.bind (run row27519Orientation.signs 49 0xa621213061203210a6b9a287a2b5ba953265a165639461946094a784a76465b363727691a671967184718271a761b261526173414031719021607620612095105210a6b96394609465b3637260727062769173914391709150914091967190317190) = box27519_1_gram4_run32 :=
  run_from_eq row27519Orientation.signs 32 17 0xa621213061203210a6b9a287a2b5ba953265a165639461946094a784a76465b363727691a671967184718271a761b261526173414031719021607620612095105210a6b96394609465b3637260727062769173914391709150914091967190317190 box27519_1_gram4_run0_eq (box27519_1_gram4_run32_eq)

def box27519_1_gram4 : Tree 12 := .close 49 0xa621213061203210a6b9a287a2b5ba953265a165639461946094a784a76465b363727691a671967184718271a761b261526173414031719021607620612095105210a6b96394609465b3637260727062769173914391709150914091967190317190
private theorem box27519_1_gram4_checked : box27519_1_gram4.checkToFrom row27519Orientation.signs (fun _ => false) box27519_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box27519_1_gram4_run (by decide +kernel)

private def box27519_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_1_gram3_right.bind (run row27519Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27519_1_gram5_run0 : Option (Grid 12) := box27519_1_gram5_run0Rows.map Grid.ofRows
private theorem box27519_1_gram5_run0_eq : (box27519_1_gram3_right.bind (run row27519Orientation.signs 1 0x9051)) = box27519_1_gram5_run0 := by decide +kernel

private theorem box27519_1_gram5_run : box27519_1_gram3_right.bind (run row27519Orientation.signs 1 0x9051) = box27519_1_gram5_run0 :=
  box27519_1_gram5_run0_eq

def box27519_1_gram5 : Tree 12 := .close 1 0x9051
private theorem box27519_1_gram5_checked : box27519_1_gram5.checkToFrom row27519Orientation.signs (fun _ => false) box27519_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box27519_1_gram5_run (by decide +kernel)

def box27519_1_gram3 : Tree 12 := .split 25 0x6094a7847184a674706284a176919671321065b9ba95b195a195718484a121609510a1956394609443915091967190319510 1 9 (124108373998285) box27519_1_gram4 box27519_1_gram5
private theorem box27519_1_gram3_checked : box27519_1_gram3.checkToFrom row27519Orientation.signs (fun _ => false) box27519_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box27519_1_gram3_run box27519_1_gram3_left_eq box27519_1_gram3_right_eq box27519_1_gram4_checked box27519_1_gram5_checked

def box27519_1_gram1 : Tree 12 := .split 6 0x917460949671719471849153 1 9 (99765139966773) box27519_1_gram2 box27519_1_gram3
private theorem box27519_1_gram1_checked : box27519_1_gram1.checkToFrom row27519Orientation.signs (fun _ => false) box27519_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27519_1_gram1_run box27519_1_gram1_left_eq box27519_1_gram1_right_eq box27519_1_gram2_checked box27519_1_gram3_checked

private def box27519_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_1_gram0_right.bind (run row27519Orientation.signs 3 0x718484a1a184))).map Grid.toRows)
private def box27519_1_gram6_run0 : Option (Grid 12) := box27519_1_gram6_run0Rows.map Grid.ofRows
private theorem box27519_1_gram6_run0_eq : (box27519_1_gram0_right.bind (run row27519Orientation.signs 3 0x718484a1a184)) = box27519_1_gram6_run0 := by decide +kernel

private theorem box27519_1_gram6_run : box27519_1_gram0_right.bind (run row27519Orientation.signs 3 0x718484a1a184) = box27519_1_gram6_run0 :=
  box27519_1_gram6_run0_eq

private def box27519_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_1_gram6_run0 0 0 1 9 (127802713428064) false).map Grid.toRows)
private def box27519_1_gram6_left : Option (Grid 12) := box27519_1_gram6_leftRows.map Grid.ofRows
private theorem box27519_1_gram6_left_eq : splitChild? row27519Orientation.signs box27519_1_gram6_run0 0 0 1 9 (127802713428064) false = box27519_1_gram6_left := by decide +kernel

private def box27519_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_1_gram6_run0 0 0 1 9 (127802713428064) true).map Grid.toRows)
private def box27519_1_gram6_right : Option (Grid 12) := box27519_1_gram6_rightRows.map Grid.ofRows
private theorem box27519_1_gram6_right_eq : splitChild? row27519Orientation.signs box27519_1_gram6_run0 0 0 1 9 (127802713428064) true = box27519_1_gram6_right := by decide +kernel

private def box27519_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_1_gram6_left.bind (run row27519Orientation.signs 32 0x60947184917470627691967184717190327021303210609471849174706276919671847171903270213032106094718491747062769196718471719032706094718470627691967184717190609470627691967171906094706276919671719060949174967171907062769160949671))).map Grid.toRows)
private def box27519_1_gram7_run0 : Option (Grid 12) := box27519_1_gram7_run0Rows.map Grid.ofRows
private theorem box27519_1_gram7_run0_eq : (box27519_1_gram6_left.bind (run row27519Orientation.signs 32 0x60947184917470627691967184717190327021303210609471849174706276919671847171903270213032106094718491747062769196718471719032706094718470627691967184717190609470627691967171906094706276919671719060949174967171907062769160949671)) = box27519_1_gram7_run0 := by decide +kernel

private def box27519_1_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_1_gram7_run0.bind (run row27519Orientation.signs 24 0x609471849174706276919671847171903270213032106094718491747062769196718471719032702130321060947184))).map Grid.toRows)
private def box27519_1_gram7_run32 : Option (Grid 12) := box27519_1_gram7_run32Rows.map Grid.ofRows
private theorem box27519_1_gram7_run32_eq : (box27519_1_gram7_run0.bind (run row27519Orientation.signs 24 0x609471849174706276919671847171903270213032106094718491747062769196718471719032702130321060947184)) = box27519_1_gram7_run32 := by decide +kernel

private theorem box27519_1_gram7_run : box27519_1_gram6_left.bind (run row27519Orientation.signs 56 0x60947184917470627691967184717190327021303210609471849174706276919671847171903270213032106094718491747062769196718471719032706094718470627691967184717190609470627691967171906094706276919671719060949174967171907062769160949671) = box27519_1_gram7_run32 :=
  run_from_eq row27519Orientation.signs 32 24 0x60947184917470627691967184717190327021303210609471849174706276919671847171903270213032106094718491747062769196718471719032706094718470627691967184717190609470627691967171906094706276919671719060949174967171907062769160949671 box27519_1_gram7_run0_eq (box27519_1_gram7_run32_eq)

private def box27519_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_1_gram7_run32 0 0 5 9 (-57607605557190) false).map Grid.toRows)
private def box27519_1_gram7_left : Option (Grid 12) := box27519_1_gram7_leftRows.map Grid.ofRows
private theorem box27519_1_gram7_left_eq : splitChild? row27519Orientation.signs box27519_1_gram7_run32 0 0 5 9 (-57607605557190) false = box27519_1_gram7_left := by decide +kernel

private def box27519_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_1_gram7_run32 0 0 5 9 (-57607605557190) true).map Grid.toRows)
private def box27519_1_gram7_right : Option (Grid 12) := box27519_1_gram7_rightRows.map Grid.ofRows
private theorem box27519_1_gram7_right_eq : splitChild? row27519Orientation.signs box27519_1_gram7_run32 0 0 5 9 (-57607605557190) true = box27519_1_gram7_right := by decide +kernel

private def box27519_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_1_gram7_left.bind (run row27519Orientation.signs 32 0xa06460a2a062a681a281a651a051a041504181a6a186a165867254a182a1a281a261a62186216021502121303210a6b9a287a1b5a76465b3b16396538672637282a176918271a2615261a251719032709740213073203210a6b9a287a165a7849174a76465b396536372706284a1769182715261719032709740213073203210a6b9a1b5b16571849174b16396536372706284a17691719032709740213073203210a16563947184917465b36372706276914391847171903270213073203210a6b96394609471849174965363727062769184717190327021307320321060947184917465b3637270627691967184717190327021307320321065b9ba956394609471849174706276914391967184717190327021303210))).map Grid.toRows)
private def box27519_1_gram8_run0 : Option (Grid 12) := box27519_1_gram8_run0Rows.map Grid.ofRows
private theorem box27519_1_gram8_run0_eq : (box27519_1_gram7_left.bind (run row27519Orientation.signs 32 0xa06460a2a062a681a281a651a051a041504181a6a186a165867254a182a1a281a261a62186216021502121303210a6b9a287a1b5a76465b3b16396538672637282a176918271a2615261a251719032709740213073203210a6b9a287a165a7849174a76465b396536372706284a1769182715261719032709740213073203210a6b9a1b5b16571849174b16396536372706284a17691719032709740213073203210a16563947184917465b36372706276914391847171903270213073203210a6b96394609471849174965363727062769184717190327021307320321060947184917465b3637270627691967184717190327021307320321065b9ba956394609471849174706276914391967184717190327021303210)) = box27519_1_gram8_run0 := by decide +kernel

private def box27519_1_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_1_gram8_run0.bind (run row27519Orientation.signs 32 0xa06460a2a062a681a281a651a051a041504181a6a186a165867254a182a1a281a261a62186216021502121303210a6b9a287a1b5a76465b3b16396538672637282a176918271a2615261a251719032709740213073203210a6b9a287a165a7849174a76465b396536372706284a1769182715261719032709740213073203210a6b9a1b5b16571849174b16396536372706284a17691719032709740213073203210a16563947184917465b36372706276914391847171903270213073203210a6b963946094718491749653637270627691847171903270))).map Grid.toRows)
private def box27519_1_gram8_run32 : Option (Grid 12) := box27519_1_gram8_run32Rows.map Grid.ofRows
private theorem box27519_1_gram8_run32_eq : (box27519_1_gram8_run0.bind (run row27519Orientation.signs 32 0xa06460a2a062a681a281a651a051a041504181a6a186a165867254a182a1a281a261a62186216021502121303210a6b9a287a1b5a76465b3b16396538672637282a176918271a2615261a251719032709740213073203210a6b9a287a165a7849174a76465b396536372706284a1769182715261719032709740213073203210a6b9a1b5b16571849174b16396536372706284a17691719032709740213073203210a16563947184917465b36372706276914391847171903270213073203210a6b963946094718491749653637270627691847171903270)) = box27519_1_gram8_run32 := by decide +kernel

private def box27519_1_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_1_gram8_run32.bind (run row27519Orientation.signs 32 0xa06460a2a062a681a281a651a051a041504181a6a186a165867254a182a1a281a261a62186216021502121303210a6b9a287a1b5a76465b3b16396538672637282a176918271a2615261a251719032709740213073203210a6b9a287a165a7849174a76465b396536372706284a1769182715261719032709740213073203210a6b9a1b5b16571849174b16396536372706284a176917190))).map Grid.toRows)
private def box27519_1_gram8_run64 : Option (Grid 12) := box27519_1_gram8_run64Rows.map Grid.ofRows
private theorem box27519_1_gram8_run64_eq : (box27519_1_gram8_run32.bind (run row27519Orientation.signs 32 0xa06460a2a062a681a281a651a051a041504181a6a186a165867254a182a1a281a261a62186216021502121303210a6b9a287a1b5a76465b3b16396538672637282a176918271a2615261a251719032709740213073203210a6b9a287a165a7849174a76465b396536372706284a1769182715261719032709740213073203210a6b9a1b5b16571849174b16396536372706284a176917190)) = box27519_1_gram8_run64 := by decide +kernel

private def box27519_1_gram8_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_1_gram8_run64.bind (run row27519Orientation.signs 32 0xa06460a2a062a681a281a651a051a041504181a6a186a165867254a182a1a281a261a62186216021502121303210a6b9a287a1b5a76465b3b16396538672637282a176918271a2615261a251719032709740213073203210))).map Grid.toRows)
private def box27519_1_gram8_run96 : Option (Grid 12) := box27519_1_gram8_run96Rows.map Grid.ofRows
private theorem box27519_1_gram8_run96_eq : (box27519_1_gram8_run64.bind (run row27519Orientation.signs 32 0xa06460a2a062a681a281a651a051a041504181a6a186a165867254a182a1a281a261a62186216021502121303210a6b9a287a1b5a76465b3b16396538672637282a176918271a2615261a251719032709740213073203210)) = box27519_1_gram8_run96 := by decide +kernel

private def box27519_1_gram8_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_1_gram8_run96.bind (run row27519Orientation.signs 12 0xa06460a2a062a681a281a651a051a041504181a6a186a165))).map Grid.toRows)
private def box27519_1_gram8_run128 : Option (Grid 12) := box27519_1_gram8_run128Rows.map Grid.ofRows
private theorem box27519_1_gram8_run128_eq : (box27519_1_gram8_run96.bind (run row27519Orientation.signs 12 0xa06460a2a062a681a281a651a051a041504181a6a186a165)) = box27519_1_gram8_run128 := by decide +kernel

private theorem box27519_1_gram8_run : box27519_1_gram7_left.bind (run row27519Orientation.signs 140 0xa06460a2a062a681a281a651a051a041504181a6a186a165867254a182a1a281a261a62186216021502121303210a6b9a287a1b5a76465b3b16396538672637282a176918271a2615261a251719032709740213073203210a6b9a287a165a7849174a76465b396536372706284a1769182715261719032709740213073203210a6b9a1b5b16571849174b16396536372706284a17691719032709740213073203210a16563947184917465b36372706276914391847171903270213073203210a6b96394609471849174965363727062769184717190327021307320321060947184917465b3637270627691967184717190327021307320321065b9ba956394609471849174706276914391967184717190327021303210) = box27519_1_gram8_run128 :=
  run_from_eq row27519Orientation.signs 32 108 0xa06460a2a062a681a281a651a051a041504181a6a186a165867254a182a1a281a261a62186216021502121303210a6b9a287a1b5a76465b3b16396538672637282a176918271a2615261a251719032709740213073203210a6b9a287a165a7849174a76465b396536372706284a1769182715261719032709740213073203210a6b9a1b5b16571849174b16396536372706284a17691719032709740213073203210a16563947184917465b36372706276914391847171903270213073203210a6b96394609471849174965363727062769184717190327021307320321060947184917465b3637270627691967184717190327021307320321065b9ba956394609471849174706276914391967184717190327021303210 box27519_1_gram8_run0_eq (run_from_eq row27519Orientation.signs 32 76 0xa06460a2a062a681a281a651a051a041504181a6a186a165867254a182a1a281a261a62186216021502121303210a6b9a287a1b5a76465b3b16396538672637282a176918271a2615261a251719032709740213073203210a6b9a287a165a7849174a76465b396536372706284a1769182715261719032709740213073203210a6b9a1b5b16571849174b16396536372706284a17691719032709740213073203210a16563947184917465b36372706276914391847171903270213073203210a6b963946094718491749653637270627691847171903270 box27519_1_gram8_run32_eq (run_from_eq row27519Orientation.signs 32 44 0xa06460a2a062a681a281a651a051a041504181a6a186a165867254a182a1a281a261a62186216021502121303210a6b9a287a1b5a76465b3b16396538672637282a176918271a2615261a251719032709740213073203210a6b9a287a165a7849174a76465b396536372706284a1769182715261719032709740213073203210a6b9a1b5b16571849174b16396536372706284a176917190 box27519_1_gram8_run64_eq (run_from_eq row27519Orientation.signs 32 12 0xa06460a2a062a681a281a651a051a041504181a6a186a165867254a182a1a281a261a62186216021502121303210a6b9a287a1b5a76465b3b16396538672637282a176918271a2615261a251719032709740213073203210 box27519_1_gram8_run96_eq (box27519_1_gram8_run128_eq))))

def box27519_1_gram8 : Tree 12 := .close 140 0xa06460a2a062a681a281a651a051a041504181a6a186a165867254a182a1a281a261a62186216021502121303210a6b9a287a1b5a76465b3b16396538672637282a176918271a2615261a251719032709740213073203210a6b9a287a165a7849174a76465b396536372706284a1769182715261719032709740213073203210a6b9a1b5b16571849174b16396536372706284a17691719032709740213073203210a16563947184917465b36372706276914391847171903270213073203210a6b96394609471849174965363727062769184717190327021307320321060947184917465b3637270627691967184717190327021307320321065b9ba956394609471849174706276914391967184717190327021303210
private theorem box27519_1_gram8_checked : box27519_1_gram8.checkToFrom row27519Orientation.signs (fun _ => false) box27519_1_gram7_left = true :=
  Tree.checkToFrom_close_eq box27519_1_gram8_run (by decide +kernel)

private def box27519_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_1_gram7_right.bind (run row27519Orientation.signs 2 0x95baba95))).map Grid.toRows)
private def box27519_1_gram9_run0 : Option (Grid 12) := box27519_1_gram9_run0Rows.map Grid.ofRows
private theorem box27519_1_gram9_run0_eq : (box27519_1_gram7_right.bind (run row27519Orientation.signs 2 0x95baba95)) = box27519_1_gram9_run0 := by decide +kernel

private theorem box27519_1_gram9_run : box27519_1_gram7_right.bind (run row27519Orientation.signs 2 0x95baba95) = box27519_1_gram9_run0 :=
  box27519_1_gram9_run0_eq

def box27519_1_gram9 : Tree 12 := .close 2 0x95baba95
private theorem box27519_1_gram9_checked : box27519_1_gram9.checkToFrom row27519Orientation.signs (fun _ => false) box27519_1_gram7_right = true :=
  Tree.checkToFrom_close_eq box27519_1_gram9_run (by decide +kernel)

def box27519_1_gram7 : Tree 12 := .split 56 0x60947184917470627691967184717190327021303210609471849174706276919671847171903270213032106094718491747062769196718471719032706094718470627691967184717190609470627691967171906094706276919671719060949174967171907062769160949671 5 9 (-57607605557190) box27519_1_gram8 box27519_1_gram9
private theorem box27519_1_gram7_checked : box27519_1_gram7.checkToFrom row27519Orientation.signs (fun _ => false) box27519_1_gram6_left = true :=
  Tree.checkToFrom_split_eq box27519_1_gram7_run box27519_1_gram7_left_eq box27519_1_gram7_right_eq box27519_1_gram8_checked box27519_1_gram9_checked

private def box27519_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_1_gram6_right.bind (run row27519Orientation.signs 2 0x96b198a1))).map Grid.toRows)
private def box27519_1_gram10_run0 : Option (Grid 12) := box27519_1_gram10_run0Rows.map Grid.ofRows
private theorem box27519_1_gram10_run0_eq : (box27519_1_gram6_right.bind (run row27519Orientation.signs 2 0x96b198a1)) = box27519_1_gram10_run0 := by decide +kernel

private theorem box27519_1_gram10_run : box27519_1_gram6_right.bind (run row27519Orientation.signs 2 0x96b198a1) = box27519_1_gram10_run0 :=
  box27519_1_gram10_run0_eq

private def box27519_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_1_gram10_run0 0 0 5 9 (-57607605557190) false).map Grid.toRows)
private def box27519_1_gram10_left : Option (Grid 12) := box27519_1_gram10_leftRows.map Grid.ofRows
private theorem box27519_1_gram10_left_eq : splitChild? row27519Orientation.signs box27519_1_gram10_run0 0 0 5 9 (-57607605557190) false = box27519_1_gram10_left := by decide +kernel

private def box27519_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_1_gram10_run0 0 0 5 9 (-57607605557190) true).map Grid.toRows)
private def box27519_1_gram10_right : Option (Grid 12) := box27519_1_gram10_rightRows.map Grid.ofRows
private theorem box27519_1_gram10_right_eq : splitChild? row27519Orientation.signs box27519_1_gram10_run0 0 0 5 9 (-57607605557190) true = box27519_1_gram10_right := by decide +kernel

private def box27519_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_1_gram10_left.bind (run row27519Orientation.signs 3 0xb8a9ba95b195))).map Grid.toRows)
private def box27519_1_gram11_run0 : Option (Grid 12) := box27519_1_gram11_run0Rows.map Grid.ofRows
private theorem box27519_1_gram11_run0_eq : (box27519_1_gram10_left.bind (run row27519Orientation.signs 3 0xb8a9ba95b195)) = box27519_1_gram11_run0 := by decide +kernel

private theorem box27519_1_gram11_run : box27519_1_gram10_left.bind (run row27519Orientation.signs 3 0xb8a9ba95b195) = box27519_1_gram11_run0 :=
  box27519_1_gram11_run0_eq

private def box27519_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_1_gram11_run0 0 0 1 9 (155552262866714) false).map Grid.toRows)
private def box27519_1_gram11_left : Option (Grid 12) := box27519_1_gram11_leftRows.map Grid.ofRows
private theorem box27519_1_gram11_left_eq : splitChild? row27519Orientation.signs box27519_1_gram11_run0 0 0 1 9 (155552262866714) false = box27519_1_gram11_left := by decide +kernel

private def box27519_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_1_gram11_run0 0 0 1 9 (155552262866714) true).map Grid.toRows)
private def box27519_1_gram11_right : Option (Grid 12) := box27519_1_gram11_rightRows.map Grid.ofRows
private theorem box27519_1_gram11_right_eq : splitChild? row27519Orientation.signs box27519_1_gram11_run0 0 0 1 9 (155552262866714) true = box27519_1_gram11_right := by decide +kernel

private def box27519_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_1_gram11_left.bind (run row27519Orientation.signs 32 0x54a160212160b3a9a3b5718465b3a1936372706284a13210b3a9a3b5a193b3a9a3b560217390216061206094706265b17691a3414031602121605210639471946194609481934391509140919031))).map Grid.toRows)
private def box27519_1_gram12_run0 : Option (Grid 12) := box27519_1_gram12_run0Rows.map Grid.ofRows
private theorem box27519_1_gram12_run0_eq : (box27519_1_gram11_left.bind (run row27519Orientation.signs 32 0x54a160212160b3a9a3b5718465b3a1936372706284a13210b3a9a3b5a193b3a9a3b560217390216061206094706265b17691a3414031602121605210639471946194609481934391509140919031)) = box27519_1_gram12_run0 := by decide +kernel

private def box27519_1_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_1_gram12_run0.bind (run row27519Orientation.signs 7 0x54a160212160b3a9a3b5718465b3))).map Grid.toRows)
private def box27519_1_gram12_run32 : Option (Grid 12) := box27519_1_gram12_run32Rows.map Grid.ofRows
private theorem box27519_1_gram12_run32_eq : (box27519_1_gram12_run0.bind (run row27519Orientation.signs 7 0x54a160212160b3a9a3b5718465b3)) = box27519_1_gram12_run32 := by decide +kernel

private theorem box27519_1_gram12_run : box27519_1_gram11_left.bind (run row27519Orientation.signs 39 0x54a160212160b3a9a3b5718465b3a1936372706284a13210b3a9a3b5a193b3a9a3b560217390216061206094706265b17691a3414031602121605210639471946194609481934391509140919031) = box27519_1_gram12_run32 :=
  run_from_eq row27519Orientation.signs 32 7 0x54a160212160b3a9a3b5718465b3a1936372706284a13210b3a9a3b5a193b3a9a3b560217390216061206094706265b17691a3414031602121605210639471946194609481934391509140919031 box27519_1_gram12_run0_eq (box27519_1_gram12_run32_eq)

private def box27519_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_1_gram12_run32 0 0 5 9 (-79071041220965) false).map Grid.toRows)
private def box27519_1_gram12_left : Option (Grid 12) := box27519_1_gram12_leftRows.map Grid.ofRows
private theorem box27519_1_gram12_left_eq : splitChild? row27519Orientation.signs box27519_1_gram12_run32 0 0 5 9 (-79071041220965) false = box27519_1_gram12_left := by decide +kernel

private def box27519_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_1_gram12_run32 0 0 5 9 (-79071041220965) true).map Grid.toRows)
private def box27519_1_gram12_right : Option (Grid 12) := box27519_1_gram12_rightRows.map Grid.ofRows
private theorem box27519_1_gram12_right_eq : splitChild? row27519Orientation.signs box27519_1_gram12_run32 0 0 5 9 (-79071041220965) true = box27519_1_gram12_right := by decide +kernel

private def box27519_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_1_gram12_left.bind (run row27519Orientation.signs 28 0x653263b132b1b2615261215065205310b21052103210b3a9b0a9ba95a395b195b095a05465b363727691549150915261a051739071902160))).map Grid.toRows)
private def box27519_1_gram13_run0 : Option (Grid 12) := box27519_1_gram13_run0Rows.map Grid.ofRows
private theorem box27519_1_gram13_run0_eq : (box27519_1_gram12_left.bind (run row27519Orientation.signs 28 0x653263b132b1b2615261215065205310b21052103210b3a9b0a9ba95a395b195b095a05465b363727691549150915261a051739071902160)) = box27519_1_gram13_run0 := by decide +kernel

private theorem box27519_1_gram13_run : box27519_1_gram12_left.bind (run row27519Orientation.signs 28 0x653263b132b1b2615261215065205310b21052103210b3a9b0a9ba95a395b195b095a05465b363727691549150915261a051739071902160) = box27519_1_gram13_run0 :=
  box27519_1_gram13_run0_eq

def box27519_1_gram13 : Tree 12 := .close 28 0x653263b132b1b2615261215065205310b21052103210b3a9b0a9ba95a395b195b095a05465b363727691549150915261a051739071902160
private theorem box27519_1_gram13_checked : box27519_1_gram13.checkToFrom row27519Orientation.signs (fun _ => false) box27519_1_gram12_left = true :=
  Tree.checkToFrom_close_eq box27519_1_gram13_run (by decide +kernel)

private def box27519_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_1_gram12_right.bind (run row27519Orientation.signs 32 0x321032652165619465b352b321b3b2639653637263b132b176a1b281a761b26152612130612073a86094a78465b3a19396536372a6b163b182b132b1b8a184a1a781b2818271b261719097403210a6b9b3a973a8ba95a395b19565b3a19363727062b8a17691a781534173907190216097403210))).map Grid.toRows)
private def box27519_1_gram14_run0 : Option (Grid 12) := box27519_1_gram14_run0Rows.map Grid.ofRows
private theorem box27519_1_gram14_run0_eq : (box27519_1_gram12_right.bind (run row27519Orientation.signs 32 0x321032652165619465b352b321b3b2639653637263b132b176a1b281a761b26152612130612073a86094a78465b3a19396536372a6b163b182b132b1b8a184a1a781b2818271b261719097403210a6b9b3a973a8ba95a395b19565b3a19363727062b8a17691a781534173907190216097403210)) = box27519_1_gram14_run0 := by decide +kernel

private def box27519_1_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_1_gram14_run0.bind (run row27519Orientation.signs 26 0x321032652165619465b352b321b3b2639653637263b132b176a1b281a761b26152612130612073a86094a78465b3a19396536372))).map Grid.toRows)
private def box27519_1_gram14_run32 : Option (Grid 12) := box27519_1_gram14_run32Rows.map Grid.ofRows
private theorem box27519_1_gram14_run32_eq : (box27519_1_gram14_run0.bind (run row27519Orientation.signs 26 0x321032652165619465b352b321b3b2639653637263b132b176a1b281a761b26152612130612073a86094a78465b3a19396536372)) = box27519_1_gram14_run32 := by decide +kernel

private theorem box27519_1_gram14_run : box27519_1_gram12_right.bind (run row27519Orientation.signs 58 0x321032652165619465b352b321b3b2639653637263b132b176a1b281a761b26152612130612073a86094a78465b3a19396536372a6b163b182b132b1b8a184a1a781b2818271b261719097403210a6b9b3a973a8ba95a395b19565b3a19363727062b8a17691a781534173907190216097403210) = box27519_1_gram14_run32 :=
  run_from_eq row27519Orientation.signs 32 26 0x321032652165619465b352b321b3b2639653637263b132b176a1b281a761b26152612130612073a86094a78465b3a19396536372a6b163b182b132b1b8a184a1a781b2818271b261719097403210a6b9b3a973a8ba95a395b19565b3a19363727062b8a17691a781534173907190216097403210 box27519_1_gram14_run0_eq (box27519_1_gram14_run32_eq)

def box27519_1_gram14 : Tree 12 := .close 58 0x321032652165619465b352b321b3b2639653637263b132b176a1b281a761b26152612130612073a86094a78465b3a19396536372a6b163b182b132b1b8a184a1a781b2818271b261719097403210a6b9b3a973a8ba95a395b19565b3a19363727062b8a17691a781534173907190216097403210
private theorem box27519_1_gram14_checked : box27519_1_gram14.checkToFrom row27519Orientation.signs (fun _ => false) box27519_1_gram12_right = true :=
  Tree.checkToFrom_close_eq box27519_1_gram14_run (by decide +kernel)

def box27519_1_gram12 : Tree 12 := .split 39 0x54a160212160b3a9a3b5718465b3a1936372706284a13210b3a9a3b5a193b3a9a3b560217390216061206094706265b17691a3414031602121605210639471946194609481934391509140919031 5 9 (-79071041220965) box27519_1_gram13 box27519_1_gram14
private theorem box27519_1_gram12_checked : box27519_1_gram12.checkToFrom row27519Orientation.signs (fun _ => false) box27519_1_gram11_left = true :=
  Tree.checkToFrom_split_eq box27519_1_gram12_run box27519_1_gram12_left_eq box27519_1_gram12_right_eq box27519_1_gram13_checked box27519_1_gram14_checked

private def box27519_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_1_gram11_right.bind (run row27519Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27519_1_gram15_run0 : Option (Grid 12) := box27519_1_gram15_run0Rows.map Grid.ofRows
private theorem box27519_1_gram15_run0_eq : (box27519_1_gram11_right.bind (run row27519Orientation.signs 1 0x9051)) = box27519_1_gram15_run0 := by decide +kernel

private theorem box27519_1_gram15_run : box27519_1_gram11_right.bind (run row27519Orientation.signs 1 0x9051) = box27519_1_gram15_run0 :=
  box27519_1_gram15_run0_eq

def box27519_1_gram15 : Tree 12 := .close 1 0x9051
private theorem box27519_1_gram15_checked : box27519_1_gram15.checkToFrom row27519Orientation.signs (fun _ => false) box27519_1_gram11_right = true :=
  Tree.checkToFrom_close_eq box27519_1_gram15_run (by decide +kernel)

def box27519_1_gram11 : Tree 12 := .split 3 0xb8a9ba95b195 1 9 (155552262866714) box27519_1_gram12 box27519_1_gram15
private theorem box27519_1_gram11_checked : box27519_1_gram11.checkToFrom row27519Orientation.signs (fun _ => false) box27519_1_gram10_left = true :=
  Tree.checkToFrom_split_eq box27519_1_gram11_run box27519_1_gram11_left_eq box27519_1_gram11_right_eq box27519_1_gram12_checked box27519_1_gram15_checked

private def box27519_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_1_gram10_right.bind (run row27519Orientation.signs 2 0x95baba95))).map Grid.toRows)
private def box27519_1_gram16_run0 : Option (Grid 12) := box27519_1_gram16_run0Rows.map Grid.ofRows
private theorem box27519_1_gram16_run0_eq : (box27519_1_gram10_right.bind (run row27519Orientation.signs 2 0x95baba95)) = box27519_1_gram16_run0 := by decide +kernel

private theorem box27519_1_gram16_run : box27519_1_gram10_right.bind (run row27519Orientation.signs 2 0x95baba95) = box27519_1_gram16_run0 :=
  box27519_1_gram16_run0_eq

def box27519_1_gram16 : Tree 12 := .close 2 0x95baba95
private theorem box27519_1_gram16_checked : box27519_1_gram16.checkToFrom row27519Orientation.signs (fun _ => false) box27519_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box27519_1_gram16_run (by decide +kernel)

def box27519_1_gram10 : Tree 12 := .split 2 0x96b198a1 5 9 (-57607605557190) box27519_1_gram11 box27519_1_gram16
private theorem box27519_1_gram10_checked : box27519_1_gram10.checkToFrom row27519Orientation.signs (fun _ => false) box27519_1_gram6_right = true :=
  Tree.checkToFrom_split_eq box27519_1_gram10_run box27519_1_gram10_left_eq box27519_1_gram10_right_eq box27519_1_gram11_checked box27519_1_gram16_checked

def box27519_1_gram6 : Tree 12 := .split 3 0x718484a1a184 1 9 (127802713428064) box27519_1_gram7 box27519_1_gram10
private theorem box27519_1_gram6_checked : box27519_1_gram6.checkToFrom row27519Orientation.signs (fun _ => false) box27519_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27519_1_gram6_run box27519_1_gram6_left_eq box27519_1_gram6_right_eq box27519_1_gram7_checked box27519_1_gram10_checked

def box27519_1_gram0 : Tree 12 := .split 1 0x84a7 5 9 (-100534476884739) box27519_1_gram1 box27519_1_gram6
private theorem box27519_1_gram0_checked : box27519_1_gram0.checkToFrom row27519Orientation.signs (fun _ => false) box27519_1_start = true :=
  Tree.checkToFrom_split_eq box27519_1_gram0_run box27519_1_gram0_left_eq box27519_1_gram0_right_eq box27519_1_gram1_checked box27519_1_gram6_checked

def box27519_1 : CoherenceTree 12 := .box box27519_1_gram0

theorem box27519_1_checked : box27519_1.withAngles row27519Pattern row27519Orientation.signs row27519Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27519Pattern) (s := row27519Orientation.signs) (cuts := row27519Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27519_1_gram0)
    box27519_1_start_eq box27519_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
