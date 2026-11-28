module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21991 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21991_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21991Pattern row21991Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box21991_5_start : Option (Grid 12) := box21991_5_startRows.map Grid.ofRows
private theorem box21991_5_start_eq : (some (angleStart row21991Pattern row21991Cuts (206004498580110, 206373934487043))) = box21991_5_start := by decide +kernel

private def box21991_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_5_start.bind (run row21991Orientation.signs 31 0x73b882a7b37597a3215370322130321073b8b375a27321538051502121303210b4a57385438554812130321097baa5b785b7a587a2872153946021303210))).map Grid.toRows)
private def box21991_5_gram0_run0 : Option (Grid 12) := box21991_5_gram0_run0Rows.map Grid.ofRows
private theorem box21991_5_gram0_run0_eq : (box21991_5_start.bind (run row21991Orientation.signs 31 0x73b882a7b37597a3215370322130321073b8b375a27321538051502121303210b4a57385438554812130321097baa5b785b7a587a2872153946021303210)) = box21991_5_gram0_run0 := by decide +kernel

private theorem box21991_5_gram0_run : box21991_5_start.bind (run row21991Orientation.signs 31 0x73b882a7b37597a3215370322130321073b8b375a27321538051502121303210b4a57385438554812130321097baa5b785b7a587a2872153946021303210) = box21991_5_gram0_run0 :=
  box21991_5_gram0_run0_eq

private def box21991_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_5_gram0_run0 0 0 0 7 (129757209628700) false).map Grid.toRows)
private def box21991_5_gram0_left : Option (Grid 12) := box21991_5_gram0_leftRows.map Grid.ofRows
private theorem box21991_5_gram0_left_eq : splitChild? row21991Orientation.signs box21991_5_gram0_run0 0 0 0 7 (129757209628700) false = box21991_5_gram0_left := by decide +kernel

private def box21991_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_5_gram0_run0 0 0 0 7 (129757209628700) true).map Grid.toRows)
private def box21991_5_gram0_right : Option (Grid 12) := box21991_5_gram0_rightRows.map Grid.ofRows
private theorem box21991_5_gram0_right_eq : splitChild? row21991Orientation.signs box21991_5_gram0_run0 0 0 0 7 (129757209628700) true = box21991_5_gram0_right := by decide +kernel

private def box21991_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_5_gram0_left.bind (run row21991Orientation.signs 32 0xa09690a3a043a640431040b7b4a7a084a67474b0b07570b4b0545073b4a770b4b05474b0b4a7b084b054a07280727490b4a782a7b08797a3b083a273507380727032749076203210))).map Grid.toRows)
private def box21991_5_gram1_run0 : Option (Grid 12) := box21991_5_gram1_run0Rows.map Grid.ofRows
private theorem box21991_5_gram1_run0_eq : (box21991_5_gram0_left.bind (run row21991Orientation.signs 32 0xa09690a3a043a640431040b7b4a7a084a67474b0b07570b4b0545073b4a770b4b05474b0b4a7b084b054a07280727490b4a782a7b08797a3b083a273507380727032749076203210)) = box21991_5_gram1_run0 := by decide +kernel

private def box21991_5_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_5_gram1_run0.bind (run row21991Orientation.signs 4 0xa09690a3a043a640))).map Grid.toRows)
private def box21991_5_gram1_run32 : Option (Grid 12) := box21991_5_gram1_run32Rows.map Grid.ofRows
private theorem box21991_5_gram1_run32_eq : (box21991_5_gram1_run0.bind (run row21991Orientation.signs 4 0xa09690a3a043a640)) = box21991_5_gram1_run32 := by decide +kernel

private theorem box21991_5_gram1_run : box21991_5_gram0_left.bind (run row21991Orientation.signs 36 0xa09690a3a043a640431040b7b4a7a084a67474b0b07570b4b0545073b4a770b4b05474b0b4a7b084b054a07280727490b4a782a7b08797a3b083a273507380727032749076203210) = box21991_5_gram1_run32 :=
  run_from_eq row21991Orientation.signs 32 4 0xa09690a3a043a640431040b7b4a7a084a67474b0b07570b4b0545073b4a770b4b05474b0b4a7b084b054a07280727490b4a782a7b08797a3b083a273507380727032749076203210 box21991_5_gram1_run0_eq (box21991_5_gram1_run32_eq)

def box21991_5_gram1 : Tree 12 := .close 36 0xa09690a3a043a640431040b7b4a7a084a67474b0b07570b4b0545073b4a770b4b05474b0b4a7b084b054a07280727490b4a782a7b08797a3b083a273507380727032749076203210
private theorem box21991_5_gram1_checked : box21991_5_gram1.checkToFrom row21991Orientation.signs (fun _ => false) box21991_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box21991_5_gram1_run (by decide +kernel)

private theorem box21991_5_gram2_run : box21991_5_gram0_right.bind (run row21991Orientation.signs 0 0x0) = box21991_5_gram0_right :=
  run_from_zero row21991Orientation.signs 0 box21991_5_gram0_right

private def box21991_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_5_gram0_right 0 0 0 8 (152459173774915) false).map Grid.toRows)
private def box21991_5_gram2_left : Option (Grid 12) := box21991_5_gram2_leftRows.map Grid.ofRows
private theorem box21991_5_gram2_left_eq : splitChild? row21991Orientation.signs box21991_5_gram0_right 0 0 0 8 (152459173774915) false = box21991_5_gram2_left := by decide +kernel

private def box21991_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_5_gram0_right 0 0 0 8 (152459173774915) true).map Grid.toRows)
private def box21991_5_gram2_right : Option (Grid 12) := box21991_5_gram2_rightRows.map Grid.ofRows
private theorem box21991_5_gram2_right_eq : splitChild? row21991Orientation.signs box21991_5_gram0_right 0 0 0 8 (152459173774915) true = box21991_5_gram2_right := by decide +kernel

private def box21991_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_5_gram2_left.bind (run row21991Orientation.signs 28 0xa264a273423132a0a69021807320431040a970a8a0949083a27382534381805194a094609840813053103210a08790835081805198408130))).map Grid.toRows)
private def box21991_5_gram3_run0 : Option (Grid 12) := box21991_5_gram3_run0Rows.map Grid.ofRows
private theorem box21991_5_gram3_run0_eq : (box21991_5_gram2_left.bind (run row21991Orientation.signs 28 0xa264a273423132a0a69021807320431040a970a8a0949083a27382534381805194a094609840813053103210a08790835081805198408130)) = box21991_5_gram3_run0 := by decide +kernel

private theorem box21991_5_gram3_run : box21991_5_gram2_left.bind (run row21991Orientation.signs 28 0xa264a273423132a0a69021807320431040a970a8a0949083a27382534381805194a094609840813053103210a08790835081805198408130) = box21991_5_gram3_run0 :=
  box21991_5_gram3_run0_eq

def box21991_5_gram3 : Tree 12 := .close 28 0xa264a273423132a0a69021807320431040a970a8a0949083a27382534381805194a094609840813053103210a08790835081805198408130
private theorem box21991_5_gram3_checked : box21991_5_gram3.checkToFrom row21991Orientation.signs (fun _ => false) box21991_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box21991_5_gram3_run (by decide +kernel)

private def box21991_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_5_gram2_right.bind (run row21991Orientation.signs 4 0xb6a9a690a087b083))).map Grid.toRows)
private def box21991_5_gram4_run0 : Option (Grid 12) := box21991_5_gram4_run0Rows.map Grid.ofRows
private theorem box21991_5_gram4_run0_eq : (box21991_5_gram2_right.bind (run row21991Orientation.signs 4 0xb6a9a690a087b083)) = box21991_5_gram4_run0 := by decide +kernel

private theorem box21991_5_gram4_run : box21991_5_gram2_right.bind (run row21991Orientation.signs 4 0xb6a9a690a087b083) = box21991_5_gram4_run0 :=
  box21991_5_gram4_run0_eq

private def box21991_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_5_gram4_run0 0 0 0 7 (168065572057871) false).map Grid.toRows)
private def box21991_5_gram4_left : Option (Grid 12) := box21991_5_gram4_leftRows.map Grid.ofRows
private theorem box21991_5_gram4_left_eq : splitChild? row21991Orientation.signs box21991_5_gram4_run0 0 0 0 7 (168065572057871) false = box21991_5_gram4_left := by decide +kernel

private def box21991_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_5_gram4_run0 0 0 0 7 (168065572057871) true).map Grid.toRows)
private def box21991_5_gram4_right : Option (Grid 12) := box21991_5_gram4_rightRows.map Grid.ofRows
private theorem box21991_5_gram4_right_eq : splitChild? row21991Orientation.signs box21991_5_gram4_run0 0 0 0 7 (168065572057871) true = box21991_5_gram4_right := by decide +kernel

private def box21991_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_5_gram4_left.bind (run row21991Orientation.signs 10 0xa960a640a09490a3607276b094a0b690b087a087))).map Grid.toRows)
private def box21991_5_gram5_run0 : Option (Grid 12) := box21991_5_gram5_run0Rows.map Grid.ofRows
private theorem box21991_5_gram5_run0_eq : (box21991_5_gram4_left.bind (run row21991Orientation.signs 10 0xa960a640a09490a3607276b094a0b690b087a087)) = box21991_5_gram5_run0 := by decide +kernel

private theorem box21991_5_gram5_run : box21991_5_gram4_left.bind (run row21991Orientation.signs 10 0xa960a640a09490a3607276b094a0b690b087a087) = box21991_5_gram5_run0 :=
  box21991_5_gram5_run0_eq

def box21991_5_gram5 : Tree 12 := .close 10 0xa960a640a09490a3607276b094a0b690b087a087
private theorem box21991_5_gram5_checked : box21991_5_gram5.checkToFrom row21991Orientation.signs (fun _ => false) box21991_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box21991_5_gram5_run (by decide +kernel)

private def box21991_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_5_gram4_right.bind (run row21991Orientation.signs 13 0x82a7a094a27394a0946073b8b375a09490a373b8a087b3757320))).map Grid.toRows)
private def box21991_5_gram6_run0 : Option (Grid 12) := box21991_5_gram6_run0Rows.map Grid.ofRows
private theorem box21991_5_gram6_run0_eq : (box21991_5_gram4_right.bind (run row21991Orientation.signs 13 0x82a7a094a27394a0946073b8b375a09490a373b8a087b3757320)) = box21991_5_gram6_run0 := by decide +kernel

private theorem box21991_5_gram6_run : box21991_5_gram4_right.bind (run row21991Orientation.signs 13 0x82a7a094a27394a0946073b8b375a09490a373b8a087b3757320) = box21991_5_gram6_run0 :=
  box21991_5_gram6_run0_eq

private def box21991_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_5_gram6_run0 0 0 0 8 (179416554130979) false).map Grid.toRows)
private def box21991_5_gram6_left : Option (Grid 12) := box21991_5_gram6_leftRows.map Grid.ofRows
private theorem box21991_5_gram6_left_eq : splitChild? row21991Orientation.signs box21991_5_gram6_run0 0 0 0 8 (179416554130979) false = box21991_5_gram6_left := by decide +kernel

private def box21991_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_5_gram6_run0 0 0 0 8 (179416554130979) true).map Grid.toRows)
private def box21991_5_gram6_right : Option (Grid 12) := box21991_5_gram6_rightRows.map Grid.ofRows
private theorem box21991_5_gram6_right_eq : splitChild? row21991Orientation.signs box21991_5_gram6_run0 0 0 0 8 (179416554130979) true = box21991_5_gram6_right := by decide +kernel

private def box21991_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_5_gram6_left.bind (run row21991Orientation.signs 24 0x432132a02130431040a921a6429661a4a694a094a27394a092a032a0a6909460a640a130a087a0949083438198408130))).map Grid.toRows)
private def box21991_5_gram7_run0 : Option (Grid 12) := box21991_5_gram7_run0Rows.map Grid.ofRows
private theorem box21991_5_gram7_run0_eq : (box21991_5_gram6_left.bind (run row21991Orientation.signs 24 0x432132a02130431040a921a6429661a4a694a094a27394a092a032a0a6909460a640a130a087a0949083438198408130)) = box21991_5_gram7_run0 := by decide +kernel

private theorem box21991_5_gram7_run : box21991_5_gram6_left.bind (run row21991Orientation.signs 24 0x432132a02130431040a921a6429661a4a694a094a27394a092a032a0a6909460a640a130a087a0949083438198408130) = box21991_5_gram7_run0 :=
  box21991_5_gram7_run0_eq

def box21991_5_gram7 : Tree 12 := .close 24 0x432132a02130431040a921a6429661a4a694a094a27394a092a032a0a6909460a640a130a087a0949083438198408130
private theorem box21991_5_gram7_checked : box21991_5_gram7.checkToFrom row21991Orientation.signs (fun _ => false) box21991_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box21991_5_gram7_run (by decide +kernel)

private def box21991_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_5_gram6_right.bind (run row21991Orientation.signs 32 0x906494a390a3a943a04343a2a3826072a962a6427642428182414031432194a032a02130321084bab4a7429674b5b475a094218492a375325481403194a032a0b4909460213073b885b754b7a287429674b5b475b375a09492a343a27532403194a032a074ba54ba73b8b4a782a7a28742967485b375a09492a343a27532428194a032a0b4909460213073b882a7a2874296b375a09492a390a394a032a082a7a287b087a087b4a5548182308130))).map Grid.toRows)
private def box21991_5_gram8_run0 : Option (Grid 12) := box21991_5_gram8_run0Rows.map Grid.ofRows
private theorem box21991_5_gram8_run0_eq : (box21991_5_gram6_right.bind (run row21991Orientation.signs 32 0x906494a390a3a943a04343a2a3826072a962a6427642428182414031432194a032a02130321084bab4a7429674b5b475a094218492a375325481403194a032a0b4909460213073b885b754b7a287429674b5b475b375a09492a343a27532403194a032a074ba54ba73b8b4a782a7a28742967485b375a09492a343a27532428194a032a0b4909460213073b882a7a2874296b375a09492a390a394a032a082a7a287b087a087b4a5548182308130)) = box21991_5_gram8_run0 := by decide +kernel

private def box21991_5_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_5_gram8_run0.bind (run row21991Orientation.signs 32 0x906494a390a3a943a04343a2a3826072a962a6427642428182414031432194a032a02130321084bab4a7429674b5b475a094218492a375325481403194a032a0b4909460213073b885b754b7a287429674b5b475b375a09492a343a27532403194a032a074ba54ba73b8b4a782a7))).map Grid.toRows)
private def box21991_5_gram8_run32 : Option (Grid 12) := box21991_5_gram8_run32Rows.map Grid.ofRows
private theorem box21991_5_gram8_run32_eq : (box21991_5_gram8_run0.bind (run row21991Orientation.signs 32 0x906494a390a3a943a04343a2a3826072a962a6427642428182414031432194a032a02130321084bab4a7429674b5b475a094218492a375325481403194a032a0b4909460213073b885b754b7a287429674b5b475b375a09492a343a27532403194a032a074ba54ba73b8b4a782a7)) = box21991_5_gram8_run32 := by decide +kernel

private def box21991_5_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_5_gram8_run32.bind (run row21991Orientation.signs 23 0x906494a390a3a943a04343a2a3826072a962a6427642428182414031432194a032a02130321084bab4a7429674b5))).map Grid.toRows)
private def box21991_5_gram8_run64 : Option (Grid 12) := box21991_5_gram8_run64Rows.map Grid.ofRows
private theorem box21991_5_gram8_run64_eq : (box21991_5_gram8_run32.bind (run row21991Orientation.signs 23 0x906494a390a3a943a04343a2a3826072a962a6427642428182414031432194a032a02130321084bab4a7429674b5)) = box21991_5_gram8_run64 := by decide +kernel

private theorem box21991_5_gram8_run : box21991_5_gram6_right.bind (run row21991Orientation.signs 87 0x906494a390a3a943a04343a2a3826072a962a6427642428182414031432194a032a02130321084bab4a7429674b5b475a094218492a375325481403194a032a0b4909460213073b885b754b7a287429674b5b475b375a09492a343a27532403194a032a074ba54ba73b8b4a782a7a28742967485b375a09492a343a27532428194a032a0b4909460213073b882a7a2874296b375a09492a390a394a032a082a7a287b087a087b4a5548182308130) = box21991_5_gram8_run64 :=
  run_from_eq row21991Orientation.signs 32 55 0x906494a390a3a943a04343a2a3826072a962a6427642428182414031432194a032a02130321084bab4a7429674b5b475a094218492a375325481403194a032a0b4909460213073b885b754b7a287429674b5b475b375a09492a343a27532403194a032a074ba54ba73b8b4a782a7a28742967485b375a09492a343a27532428194a032a0b4909460213073b882a7a2874296b375a09492a390a394a032a082a7a287b087a087b4a5548182308130 box21991_5_gram8_run0_eq (run_from_eq row21991Orientation.signs 32 23 0x906494a390a3a943a04343a2a3826072a962a6427642428182414031432194a032a02130321084bab4a7429674b5b475a094218492a375325481403194a032a0b4909460213073b885b754b7a287429674b5b475b375a09492a343a27532403194a032a074ba54ba73b8b4a782a7 box21991_5_gram8_run32_eq (box21991_5_gram8_run64_eq))

def box21991_5_gram8 : Tree 12 := .close 87 0x906494a390a3a943a04343a2a3826072a962a6427642428182414031432194a032a02130321084bab4a7429674b5b475a094218492a375325481403194a032a0b4909460213073b885b754b7a287429674b5b475b375a09492a343a27532403194a032a074ba54ba73b8b4a782a7a28742967485b375a09492a343a27532428194a032a0b4909460213073b882a7a2874296b375a09492a390a394a032a082a7a287b087a087b4a5548182308130
private theorem box21991_5_gram8_checked : box21991_5_gram8.checkToFrom row21991Orientation.signs (fun _ => false) box21991_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box21991_5_gram8_run (by decide +kernel)

def box21991_5_gram6 : Tree 12 := .split 13 0x82a7a094a27394a0946073b8b375a09490a373b8a087b3757320 0 8 (179416554130979) box21991_5_gram7 box21991_5_gram8
private theorem box21991_5_gram6_checked : box21991_5_gram6.checkToFrom row21991Orientation.signs (fun _ => false) box21991_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box21991_5_gram6_run box21991_5_gram6_left_eq box21991_5_gram6_right_eq box21991_5_gram7_checked box21991_5_gram8_checked

def box21991_5_gram4 : Tree 12 := .split 4 0xb6a9a690a087b083 0 7 (168065572057871) box21991_5_gram5 box21991_5_gram6
private theorem box21991_5_gram4_checked : box21991_5_gram4.checkToFrom row21991Orientation.signs (fun _ => false) box21991_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box21991_5_gram4_run box21991_5_gram4_left_eq box21991_5_gram4_right_eq box21991_5_gram5_checked box21991_5_gram6_checked

def box21991_5_gram2 : Tree 12 := .split 0 0x0 0 8 (152459173774915) box21991_5_gram3 box21991_5_gram4
private theorem box21991_5_gram2_checked : box21991_5_gram2.checkToFrom row21991Orientation.signs (fun _ => false) box21991_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box21991_5_gram2_run box21991_5_gram2_left_eq box21991_5_gram2_right_eq box21991_5_gram3_checked box21991_5_gram4_checked

def box21991_5_gram0 : Tree 12 := .split 31 0x73b882a7b37597a3215370322130321073b8b375a27321538051502121303210b4a57385438554812130321097baa5b785b7a587a2872153946021303210 0 7 (129757209628700) box21991_5_gram1 box21991_5_gram2
private theorem box21991_5_gram0_checked : box21991_5_gram0.checkToFrom row21991Orientation.signs (fun _ => false) box21991_5_start = true :=
  Tree.checkToFrom_split_eq box21991_5_gram0_run box21991_5_gram0_left_eq box21991_5_gram0_right_eq box21991_5_gram1_checked box21991_5_gram2_checked

def box21991_5 : CoherenceTree 12 := .box box21991_5_gram0

theorem box21991_5_checked : box21991_5.withAngles row21991Pattern row21991Orientation.signs row21991Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21991Pattern) (s := row21991Orientation.signs) (cuts := row21991Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box21991_5_gram0)
    box21991_5_start_eq box21991_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
