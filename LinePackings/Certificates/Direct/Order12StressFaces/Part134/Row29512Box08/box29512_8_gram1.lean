module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box08.Bounds

/-! # Gram checks for row 29512 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29512_8_gram1_run : box29512_8_gram0_left.bind (run row29512Orientation.signs 0 0x0) = box29512_8_gram0_left :=
  run_from_zero row29512Orientation.signs 0 box29512_8_gram0_left

private def box29512_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram0_left 0 0 0 8 (116833522949415) false).map Grid.toRows)
private def box29512_8_gram1_left : Option (Grid 12) := box29512_8_gram1_leftRows.map Grid.ofRows
private theorem box29512_8_gram1_left_eq : splitChild? row29512Orientation.signs box29512_8_gram0_left 0 0 0 8 (116833522949415) false = box29512_8_gram1_left := by decide +kernel

private def box29512_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram0_left 0 0 0 8 (116833522949415) true).map Grid.toRows)
private def box29512_8_gram1_right : Option (Grid 12) := box29512_8_gram1_rightRows.map Grid.ofRows
private theorem box29512_8_gram1_right_eq : splitChild? row29512Orientation.signs box29512_8_gram0_left 0 0 0 8 (116833522949415) true = box29512_8_gram1_right := by decide +kernel

private def box29512_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram1_left.bind (run row29512Orientation.signs 3 0x8130a0828340))).map Grid.toRows)
private def box29512_8_gram2_run0 : Option (Grid 12) := box29512_8_gram2_run0Rows.map Grid.ofRows
private theorem box29512_8_gram2_run0_eq : (box29512_8_gram1_left.bind (run row29512Orientation.signs 3 0x8130a0828340)) = box29512_8_gram2_run0 := by decide +kernel

private theorem box29512_8_gram2_run : box29512_8_gram1_left.bind (run row29512Orientation.signs 3 0x8130a0828340) = box29512_8_gram2_run0 :=
  box29512_8_gram2_run0_eq

private def box29512_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram2_run0 0 0 4 8 (-160892363325204) false).map Grid.toRows)
private def box29512_8_gram2_left : Option (Grid 12) := box29512_8_gram2_leftRows.map Grid.ofRows
private theorem box29512_8_gram2_left_eq : splitChild? row29512Orientation.signs box29512_8_gram2_run0 0 0 4 8 (-160892363325204) false = box29512_8_gram2_left := by decide +kernel

private def box29512_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram2_run0 0 0 4 8 (-160892363325204) true).map Grid.toRows)
private def box29512_8_gram2_right : Option (Grid 12) := box29512_8_gram2_rightRows.map Grid.ofRows
private theorem box29512_8_gram2_right_eq : splitChild? row29512Orientation.signs box29512_8_gram2_run0 0 0 4 8 (-160892363325204) true = box29512_8_gram2_right := by decide +kernel

private def box29512_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram2_left.bind (run row29512Orientation.signs 8 0x80a4a083a082a283a253328083408043))).map Grid.toRows)
private def box29512_8_gram3_run0 : Option (Grid 12) := box29512_8_gram3_run0Rows.map Grid.ofRows
private theorem box29512_8_gram3_run0_eq : (box29512_8_gram2_left.bind (run row29512Orientation.signs 8 0x80a4a083a082a283a253328083408043)) = box29512_8_gram3_run0 := by decide +kernel

private theorem box29512_8_gram3_run : box29512_8_gram2_left.bind (run row29512Orientation.signs 8 0x80a4a083a082a283a253328083408043) = box29512_8_gram3_run0 :=
  box29512_8_gram3_run0_eq

def box29512_8_gram3 : Tree 12 := .close 8 0x80a4a083a082a283a253328083408043
private theorem box29512_8_gram3_checked : box29512_8_gram3.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box29512_8_gram3_run (by decide +kernel)

private def box29512_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram2_right.bind (run row29512Orientation.signs 18 0x70a8a09890439481804187a0813087a481a4a084a0828041a740a14081a4a784a284a084))).map Grid.toRows)
private def box29512_8_gram4_run0 : Option (Grid 12) := box29512_8_gram4_run0Rows.map Grid.ofRows
private theorem box29512_8_gram4_run0_eq : (box29512_8_gram2_right.bind (run row29512Orientation.signs 18 0x70a8a09890439481804187a0813087a481a4a084a0828041a740a14081a4a784a284a084)) = box29512_8_gram4_run0 := by decide +kernel

private theorem box29512_8_gram4_run : box29512_8_gram2_right.bind (run row29512Orientation.signs 18 0x70a8a09890439481804187a0813087a481a4a084a0828041a740a14081a4a784a284a084) = box29512_8_gram4_run0 :=
  box29512_8_gram4_run0_eq

def box29512_8_gram4 : Tree 12 := .close 18 0x70a8a09890439481804187a0813087a481a4a084a0828041a740a14081a4a784a284a084
private theorem box29512_8_gram4_checked : box29512_8_gram4.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box29512_8_gram4_run (by decide +kernel)

def box29512_8_gram2 : Tree 12 := .split 3 0x8130a0828340 4 8 (-160892363325204) box29512_8_gram3 box29512_8_gram4
private theorem box29512_8_gram2_checked : box29512_8_gram2.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box29512_8_gram2_run box29512_8_gram2_left_eq box29512_8_gram2_right_eq box29512_8_gram3_checked box29512_8_gram4_checked

private theorem box29512_8_gram5_run : box29512_8_gram1_right.bind (run row29512Orientation.signs 0 0x0) = box29512_8_gram1_right :=
  run_from_zero row29512Orientation.signs 0 box29512_8_gram1_right

private def box29512_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram1_right 0 0 4 8 (-160892363325204) false).map Grid.toRows)
private def box29512_8_gram5_left : Option (Grid 12) := box29512_8_gram5_leftRows.map Grid.ofRows
private theorem box29512_8_gram5_left_eq : splitChild? row29512Orientation.signs box29512_8_gram1_right 0 0 4 8 (-160892363325204) false = box29512_8_gram5_left := by decide +kernel

private def box29512_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram1_right 0 0 4 8 (-160892363325204) true).map Grid.toRows)
private def box29512_8_gram5_right : Option (Grid 12) := box29512_8_gram5_rightRows.map Grid.ofRows
private theorem box29512_8_gram5_right_eq : splitChild? row29512Orientation.signs box29512_8_gram1_right 0 0 4 8 (-160892363325204) true = box29512_8_gram5_right := by decide +kernel

private def box29512_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram5_left.bind (run row29512Orientation.signs 32 0x70646093908364737692708260828672803287919671976187613270974076407340714076b964b963b994a86498639896b7b497b397a986618581a4837485a36093978370828672a1328032879176819671876132709740734071402130618581a481948374a17485a397839483a2839283a2537082803276818761328073407140618581a48374a17452836183708276328032734063858194a784837485a3948370828032639887a4908483748740))).map Grid.toRows)
private def box29512_8_gram6_run0 : Option (Grid 12) := box29512_8_gram6_run0Rows.map Grid.ofRows
private theorem box29512_8_gram6_run0_eq : (box29512_8_gram5_left.bind (run row29512Orientation.signs 32 0x70646093908364737692708260828672803287919671976187613270974076407340714076b964b963b994a86498639896b7b497b397a986618581a4837485a36093978370828672a1328032879176819671876132709740734071402130618581a481948374a17485a397839483a2839283a2537082803276818761328073407140618581a48374a17452836183708276328032734063858194a784837485a3948370828032639887a4908483748740)) = box29512_8_gram6_run0 := by decide +kernel

private def box29512_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram6_run0.bind (run row29512Orientation.signs 32 0x70646093908364737692708260828672803287919671976187613270974076407340714076b964b963b994a86498639896b7b497b397a986618581a4837485a36093978370828672a1328032879176819671876132709740734071402130618581a481948374a17485a397839483a283))).map Grid.toRows)
private def box29512_8_gram6_run32 : Option (Grid 12) := box29512_8_gram6_run32Rows.map Grid.ofRows
private theorem box29512_8_gram6_run32_eq : (box29512_8_gram6_run0.bind (run row29512Orientation.signs 32 0x70646093908364737692708260828672803287919671976187613270974076407340714076b964b963b994a86498639896b7b497b397a986618581a4837485a36093978370828672a1328032879176819671876132709740734071402130618581a481948374a17485a397839483a283)) = box29512_8_gram6_run32 := by decide +kernel

private def box29512_8_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram6_run32.bind (run row29512Orientation.signs 24 0x70646093908364737692708260828672803287919671976187613270974076407340714076b964b963b994a864986398))).map Grid.toRows)
private def box29512_8_gram6_run64 : Option (Grid 12) := box29512_8_gram6_run64Rows.map Grid.ofRows
private theorem box29512_8_gram6_run64_eq : (box29512_8_gram6_run32.bind (run row29512Orientation.signs 24 0x70646093908364737692708260828672803287919671976187613270974076407340714076b964b963b994a864986398)) = box29512_8_gram6_run64 := by decide +kernel

private theorem box29512_8_gram6_run : box29512_8_gram5_left.bind (run row29512Orientation.signs 88 0x70646093908364737692708260828672803287919671976187613270974076407340714076b964b963b994a86498639896b7b497b397a986618581a4837485a36093978370828672a1328032879176819671876132709740734071402130618581a481948374a17485a397839483a2839283a2537082803276818761328073407140618581a48374a17452836183708276328032734063858194a784837485a3948370828032639887a4908483748740) = box29512_8_gram6_run64 :=
  run_from_eq row29512Orientation.signs 32 56 0x70646093908364737692708260828672803287919671976187613270974076407340714076b964b963b994a86498639896b7b497b397a986618581a4837485a36093978370828672a1328032879176819671876132709740734071402130618581a481948374a17485a397839483a2839283a2537082803276818761328073407140618581a48374a17452836183708276328032734063858194a784837485a3948370828032639887a4908483748740 box29512_8_gram6_run0_eq (run_from_eq row29512Orientation.signs 32 24 0x70646093908364737692708260828672803287919671976187613270974076407340714076b964b963b994a86498639896b7b497b397a986618581a4837485a36093978370828672a1328032879176819671876132709740734071402130618581a481948374a17485a397839483a283 box29512_8_gram6_run32_eq (box29512_8_gram6_run64_eq))

def box29512_8_gram6 : Tree 12 := .close 88 0x70646093908364737692708260828672803287919671976187613270974076407340714076b964b963b994a86498639896b7b497b397a986618581a4837485a36093978370828672a1328032879176819671876132709740734071402130618581a481948374a17485a397839483a2839283a2537082803276818761328073407140618581a48374a17452836183708276328032734063858194a784837485a3948370828032639887a4908483748740
private theorem box29512_8_gram6_checked : box29512_8_gram6.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box29512_8_gram6_run (by decide +kernel)

private theorem box29512_8_gram7_run : box29512_8_gram5_right.bind (run row29512Orientation.signs 0 0x0) = box29512_8_gram5_right :=
  run_from_zero row29512Orientation.signs 0 box29512_8_gram5_right

private def box29512_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram5_right 0 0 0 8 (161973164625161) false).map Grid.toRows)
private def box29512_8_gram7_left : Option (Grid 12) := box29512_8_gram7_leftRows.map Grid.ofRows
private theorem box29512_8_gram7_left_eq : splitChild? row29512Orientation.signs box29512_8_gram5_right 0 0 0 8 (161973164625161) false = box29512_8_gram7_left := by decide +kernel

private def box29512_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram5_right 0 0 0 8 (161973164625161) true).map Grid.toRows)
private def box29512_8_gram7_right : Option (Grid 12) := box29512_8_gram7_rightRows.map Grid.ofRows
private theorem box29512_8_gram7_right_eq : splitChild? row29512Orientation.signs box29512_8_gram5_right 0 0 0 8 (161973164625161) true = box29512_8_gram7_right := by decide +kernel

private def box29512_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram7_left.bind (run row29512Orientation.signs 2 0x81308340))).map Grid.toRows)
private def box29512_8_gram8_run0 : Option (Grid 12) := box29512_8_gram8_run0Rows.map Grid.ofRows
private theorem box29512_8_gram8_run0_eq : (box29512_8_gram7_left.bind (run row29512Orientation.signs 2 0x81308340)) = box29512_8_gram8_run0 := by decide +kernel

private theorem box29512_8_gram8_run : box29512_8_gram7_left.bind (run row29512Orientation.signs 2 0x81308340) = box29512_8_gram8_run0 :=
  box29512_8_gram8_run0_eq

private def box29512_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram8_run0 0 0 4 8 (-137782141837352) false).map Grid.toRows)
private def box29512_8_gram8_left : Option (Grid 12) := box29512_8_gram8_leftRows.map Grid.ofRows
private theorem box29512_8_gram8_left_eq : splitChild? row29512Orientation.signs box29512_8_gram8_run0 0 0 4 8 (-137782141837352) false = box29512_8_gram8_left := by decide +kernel

private def box29512_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram8_run0 0 0 4 8 (-137782141837352) true).map Grid.toRows)
private def box29512_8_gram8_right : Option (Grid 12) := box29512_8_gram8_rightRows.map Grid.ofRows
private theorem box29512_8_gram8_right_eq : splitChild? row29512Orientation.signs box29512_8_gram8_run0 0 0 4 8 (-137782141837352) true = box29512_8_gram8_right := by decide +kernel

private def box29512_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram8_left.bind (run row29512Orientation.signs 7 0xa283213085a4a284837432808340))).map Grid.toRows)
private def box29512_8_gram9_run0 : Option (Grid 12) := box29512_8_gram9_run0Rows.map Grid.ofRows
private theorem box29512_8_gram9_run0_eq : (box29512_8_gram8_left.bind (run row29512Orientation.signs 7 0xa283213085a4a284837432808340)) = box29512_8_gram9_run0 := by decide +kernel

private theorem box29512_8_gram9_run : box29512_8_gram8_left.bind (run row29512Orientation.signs 7 0xa283213085a4a284837432808340) = box29512_8_gram9_run0 :=
  box29512_8_gram9_run0_eq

private def box29512_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram9_run0 0 0 0 8 (139403343787288) false).map Grid.toRows)
private def box29512_8_gram9_left : Option (Grid 12) := box29512_8_gram9_leftRows.map Grid.ofRows
private theorem box29512_8_gram9_left_eq : splitChild? row29512Orientation.signs box29512_8_gram9_run0 0 0 0 8 (139403343787288) false = box29512_8_gram9_left := by decide +kernel

private def box29512_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram9_run0 0 0 0 8 (139403343787288) true).map Grid.toRows)
private def box29512_8_gram9_right : Option (Grid 12) := box29512_8_gram9_rightRows.map Grid.ofRows
private theorem box29512_8_gram9_right_eq : splitChild? row29512Orientation.signs box29512_8_gram9_run0 0 0 0 8 (139403343787288) true = box29512_8_gram9_right := by decide +kernel

private def box29512_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram9_left.bind (run row29512Orientation.signs 2 0xa084a082))).map Grid.toRows)
private def box29512_8_gram10_run0 : Option (Grid 12) := box29512_8_gram10_run0Rows.map Grid.ofRows
private theorem box29512_8_gram10_run0_eq : (box29512_8_gram9_left.bind (run row29512Orientation.signs 2 0xa084a082)) = box29512_8_gram10_run0 := by decide +kernel

private theorem box29512_8_gram10_run : box29512_8_gram9_left.bind (run row29512Orientation.signs 2 0xa084a082) = box29512_8_gram10_run0 :=
  box29512_8_gram10_run0_eq

def box29512_8_gram10 : Tree 12 := .close 2 0xa084a082
private theorem box29512_8_gram10_checked : box29512_8_gram10.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box29512_8_gram10_run (by decide +kernel)

private def box29512_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram9_right.bind (run row29512Orientation.signs 16 0x8671874080a4a08470828761a041618581a4a18485a3a1323280834081408130))).map Grid.toRows)
private def box29512_8_gram11_run0 : Option (Grid 12) := box29512_8_gram11_run0Rows.map Grid.ofRows
private theorem box29512_8_gram11_run0_eq : (box29512_8_gram9_right.bind (run row29512Orientation.signs 16 0x8671874080a4a08470828761a041618581a4a18485a3a1323280834081408130)) = box29512_8_gram11_run0 := by decide +kernel

private theorem box29512_8_gram11_run : box29512_8_gram9_right.bind (run row29512Orientation.signs 16 0x8671874080a4a08470828761a041618581a4a18485a3a1323280834081408130) = box29512_8_gram11_run0 :=
  box29512_8_gram11_run0_eq

def box29512_8_gram11 : Tree 12 := .close 16 0x8671874080a4a08470828761a041618581a4a18485a3a1323280834081408130
private theorem box29512_8_gram11_checked : box29512_8_gram11.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box29512_8_gram11_run (by decide +kernel)

def box29512_8_gram9 : Tree 12 := .split 7 0xa283213085a4a284837432808340 0 8 (139403343787288) box29512_8_gram10 box29512_8_gram11
private theorem box29512_8_gram9_checked : box29512_8_gram9.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram8_left = true :=
  Tree.checkToFrom_split_eq box29512_8_gram9_run box29512_8_gram9_left_eq box29512_8_gram9_right_eq box29512_8_gram10_checked box29512_8_gram11_checked

private def box29512_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram8_right.bind (run row29512Orientation.signs 2 0xa784a284))).map Grid.toRows)
private def box29512_8_gram12_run0 : Option (Grid 12) := box29512_8_gram12_run0Rows.map Grid.ofRows
private theorem box29512_8_gram12_run0_eq : (box29512_8_gram8_right.bind (run row29512Orientation.signs 2 0xa784a284)) = box29512_8_gram12_run0 := by decide +kernel

private theorem box29512_8_gram12_run : box29512_8_gram8_right.bind (run row29512Orientation.signs 2 0xa784a284) = box29512_8_gram12_run0 :=
  box29512_8_gram12_run0_eq

private def box29512_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram12_run0 0 0 0 8 (139403343787288) false).map Grid.toRows)
private def box29512_8_gram12_left : Option (Grid 12) := box29512_8_gram12_leftRows.map Grid.ofRows
private theorem box29512_8_gram12_left_eq : splitChild? row29512Orientation.signs box29512_8_gram12_run0 0 0 0 8 (139403343787288) false = box29512_8_gram12_left := by decide +kernel

private def box29512_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram12_run0 0 0 0 8 (139403343787288) true).map Grid.toRows)
private def box29512_8_gram12_right : Option (Grid 12) := box29512_8_gram12_rightRows.map Grid.ofRows
private theorem box29512_8_gram12_right_eq : splitChild? row29512Orientation.signs box29512_8_gram12_run0 0 0 0 8 (139403343787288) true = box29512_8_gram12_right := by decide +kernel

private def box29512_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram12_left.bind (run row29512Orientation.signs 4 0xa874a78087408720))).map Grid.toRows)
private def box29512_8_gram13_run0 : Option (Grid 12) := box29512_8_gram13_run0Rows.map Grid.ofRows
private theorem box29512_8_gram13_run0_eq : (box29512_8_gram12_left.bind (run row29512Orientation.signs 4 0xa874a78087408720)) = box29512_8_gram13_run0 := by decide +kernel

private theorem box29512_8_gram13_run : box29512_8_gram12_left.bind (run row29512Orientation.signs 4 0xa874a78087408720) = box29512_8_gram13_run0 :=
  box29512_8_gram13_run0_eq

def box29512_8_gram13 : Tree 12 := .close 4 0xa874a78087408720
private theorem box29512_8_gram13_checked : box29512_8_gram13.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box29512_8_gram13_run (by decide +kernel)

private def box29512_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram12_right.bind (run row29512Orientation.signs 10 0x84a0a084a041a184a1322130a283328083408140))).map Grid.toRows)
private def box29512_8_gram14_run0 : Option (Grid 12) := box29512_8_gram14_run0Rows.map Grid.ofRows
private theorem box29512_8_gram14_run0_eq : (box29512_8_gram12_right.bind (run row29512Orientation.signs 10 0x84a0a084a041a184a1322130a283328083408140)) = box29512_8_gram14_run0 := by decide +kernel

private theorem box29512_8_gram14_run : box29512_8_gram12_right.bind (run row29512Orientation.signs 10 0x84a0a084a041a184a1322130a283328083408140) = box29512_8_gram14_run0 :=
  box29512_8_gram14_run0_eq

def box29512_8_gram14 : Tree 12 := .close 10 0x84a0a084a041a184a1322130a283328083408140
private theorem box29512_8_gram14_checked : box29512_8_gram14.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box29512_8_gram14_run (by decide +kernel)

def box29512_8_gram12 : Tree 12 := .split 2 0xa784a284 0 8 (139403343787288) box29512_8_gram13 box29512_8_gram14
private theorem box29512_8_gram12_checked : box29512_8_gram12.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box29512_8_gram12_run box29512_8_gram12_left_eq box29512_8_gram12_right_eq box29512_8_gram13_checked box29512_8_gram14_checked

def box29512_8_gram8 : Tree 12 := .split 2 0x81308340 4 8 (-137782141837352) box29512_8_gram9 box29512_8_gram12
private theorem box29512_8_gram8_checked : box29512_8_gram8.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram7_left = true :=
  Tree.checkToFrom_split_eq box29512_8_gram8_run box29512_8_gram8_left_eq box29512_8_gram8_right_eq box29512_8_gram9_checked box29512_8_gram12_checked

private def box29512_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram7_right.bind (run row29512Orientation.signs 1 0x8320))).map Grid.toRows)
private def box29512_8_gram15_run0 : Option (Grid 12) := box29512_8_gram15_run0Rows.map Grid.ofRows
private theorem box29512_8_gram15_run0_eq : (box29512_8_gram7_right.bind (run row29512Orientation.signs 1 0x8320)) = box29512_8_gram15_run0 := by decide +kernel

private theorem box29512_8_gram15_run : box29512_8_gram7_right.bind (run row29512Orientation.signs 1 0x8320) = box29512_8_gram15_run0 :=
  box29512_8_gram15_run0_eq

private def box29512_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram15_run0 0 0 4 8 (-137782141837352) false).map Grid.toRows)
private def box29512_8_gram15_left : Option (Grid 12) := box29512_8_gram15_leftRows.map Grid.ofRows
private theorem box29512_8_gram15_left_eq : splitChild? row29512Orientation.signs box29512_8_gram15_run0 0 0 4 8 (-137782141837352) false = box29512_8_gram15_left := by decide +kernel

private def box29512_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram15_run0 0 0 4 8 (-137782141837352) true).map Grid.toRows)
private def box29512_8_gram15_right : Option (Grid 12) := box29512_8_gram15_rightRows.map Grid.ofRows
private theorem box29512_8_gram15_right_eq : splitChild? row29512Orientation.signs box29512_8_gram15_run0 0 0 4 8 (-137782141837352) true = box29512_8_gram15_right := by decide +kernel

private def box29512_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram15_left.bind (run row29512Orientation.signs 3 0x85a4a2849084))).map Grid.toRows)
private def box29512_8_gram16_run0 : Option (Grid 12) := box29512_8_gram16_run0Rows.map Grid.ofRows
private theorem box29512_8_gram16_run0_eq : (box29512_8_gram15_left.bind (run row29512Orientation.signs 3 0x85a4a2849084)) = box29512_8_gram16_run0 := by decide +kernel

private theorem box29512_8_gram16_run : box29512_8_gram15_left.bind (run row29512Orientation.signs 3 0x85a4a2849084) = box29512_8_gram16_run0 :=
  box29512_8_gram16_run0_eq

private def box29512_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram16_run0 0 0 0 8 (184542985463034) false).map Grid.toRows)
private def box29512_8_gram16_left : Option (Grid 12) := box29512_8_gram16_leftRows.map Grid.ofRows
private theorem box29512_8_gram16_left_eq : splitChild? row29512Orientation.signs box29512_8_gram16_run0 0 0 0 8 (184542985463034) false = box29512_8_gram16_left := by decide +kernel

private def box29512_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram16_run0 0 0 0 8 (184542985463034) true).map Grid.toRows)
private def box29512_8_gram16_right : Option (Grid 12) := box29512_8_gram16_rightRows.map Grid.ofRows
private theorem box29512_8_gram16_right_eq : splitChild? row29512Orientation.signs box29512_8_gram16_run0 0 0 0 8 (184542985463034) true = box29512_8_gram16_right := by decide +kernel

private def box29512_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram16_left.bind (run row29512Orientation.signs 10 0x8194948181a4a1322130632085a3a28332808340))).map Grid.toRows)
private def box29512_8_gram17_run0 : Option (Grid 12) := box29512_8_gram17_run0Rows.map Grid.ofRows
private theorem box29512_8_gram17_run0_eq : (box29512_8_gram16_left.bind (run row29512Orientation.signs 10 0x8194948181a4a1322130632085a3a28332808340)) = box29512_8_gram17_run0 := by decide +kernel

private theorem box29512_8_gram17_run : box29512_8_gram16_left.bind (run row29512Orientation.signs 10 0x8194948181a4a1322130632085a3a28332808340) = box29512_8_gram17_run0 :=
  box29512_8_gram17_run0_eq

private def box29512_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram17_run0 0 0 4 8 (-149337252581278) false).map Grid.toRows)
private def box29512_8_gram17_left : Option (Grid 12) := box29512_8_gram17_leftRows.map Grid.ofRows
private theorem box29512_8_gram17_left_eq : splitChild? row29512Orientation.signs box29512_8_gram17_run0 0 0 4 8 (-149337252581278) false = box29512_8_gram17_left := by decide +kernel

private def box29512_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram17_run0 0 0 4 8 (-149337252581278) true).map Grid.toRows)
private def box29512_8_gram17_right : Option (Grid 12) := box29512_8_gram17_rightRows.map Grid.ofRows
private theorem box29512_8_gram17_right_eq : splitChild? row29512Orientation.signs box29512_8_gram17_run0 0 0 4 8 (-149337252581278) true = box29512_8_gram17_right := by decide +kernel

private def box29512_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram17_left.bind (run row29512Orientation.signs 32 0x609490746074647370826082879197817681648163819671867197618761762197407340714063b9b397618587948194837485a3708286726172879197819681768153819671876197407340714094309130213076b86498618581a48194908485a3218370829481328087408340))).map Grid.toRows)
private def box29512_8_gram18_run0 : Option (Grid 12) := box29512_8_gram18_run0Rows.map Grid.ofRows
private theorem box29512_8_gram18_run0_eq : (box29512_8_gram17_left.bind (run row29512Orientation.signs 32 0x609490746074647370826082879197817681648163819671867197618761762197407340714063b9b397618587948194837485a3708286726172879197819681768153819671876197407340714094309130213076b86498618581a48194908485a3218370829481328087408340)) = box29512_8_gram18_run0 := by decide +kernel

private def box29512_8_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram18_run0.bind (run row29512Orientation.signs 23 0x609490746074647370826082879197817681648163819671867197618761762197407340714063b9b39761858794))).map Grid.toRows)
private def box29512_8_gram18_run32 : Option (Grid 12) := box29512_8_gram18_run32Rows.map Grid.ofRows
private theorem box29512_8_gram18_run32_eq : (box29512_8_gram18_run0.bind (run row29512Orientation.signs 23 0x609490746074647370826082879197817681648163819671867197618761762197407340714063b9b39761858794)) = box29512_8_gram18_run32 := by decide +kernel

private theorem box29512_8_gram18_run : box29512_8_gram17_left.bind (run row29512Orientation.signs 55 0x609490746074647370826082879197817681648163819671867197618761762197407340714063b9b397618587948194837485a3708286726172879197819681768153819671876197407340714094309130213076b86498618581a48194908485a3218370829481328087408340) = box29512_8_gram18_run32 :=
  run_from_eq row29512Orientation.signs 32 23 0x609490746074647370826082879197817681648163819671867197618761762197407340714063b9b397618587948194837485a3708286726172879197819681768153819671876197407340714094309130213076b86498618581a48194908485a3218370829481328087408340 box29512_8_gram18_run0_eq (box29512_8_gram18_run32_eq)

def box29512_8_gram18 : Tree 12 := .close 55 0x609490746074647370826082879197817681648163819671867197618761762197407340714063b9b397618587948194837485a3708286726172879197819681768153819671876197407340714094309130213076b86498618581a48194908485a3218370829481328087408340
private theorem box29512_8_gram18_checked : box29512_8_gram18.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box29512_8_gram18_run (by decide +kernel)

private def box29512_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram17_right.bind (run row29512Orientation.signs 32 0x63b773b6b386b876b38583746374b583638264727681648163815381b8718671876187407340714064a561a5a685b16587a47082a672879154818761a7409740a1407140a084708276818761a0416185a18485a3879176815381814061858194948161a581a44280))).map Grid.toRows)
private def box29512_8_gram19_run0 : Option (Grid 12) := box29512_8_gram19_run0Rows.map Grid.ofRows
private theorem box29512_8_gram19_run0_eq : (box29512_8_gram17_right.bind (run row29512Orientation.signs 32 0x63b773b6b386b876b38583746374b583638264727681648163815381b8718671876187407340714064a561a5a685b16587a47082a672879154818761a7409740a1407140a084708276818761a0416185a18485a3879176815381814061858194948161a581a44280)) = box29512_8_gram19_run0 := by decide +kernel

private def box29512_8_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram19_run0.bind (run row29512Orientation.signs 20 0x63b773b6b386b876b38583746374b583638264727681648163815381b87186718761874073407140))).map Grid.toRows)
private def box29512_8_gram19_run32 : Option (Grid 12) := box29512_8_gram19_run32Rows.map Grid.ofRows
private theorem box29512_8_gram19_run32_eq : (box29512_8_gram19_run0.bind (run row29512Orientation.signs 20 0x63b773b6b386b876b38583746374b583638264727681648163815381b87186718761874073407140)) = box29512_8_gram19_run32 := by decide +kernel

private theorem box29512_8_gram19_run : box29512_8_gram17_right.bind (run row29512Orientation.signs 52 0x63b773b6b386b876b38583746374b583638264727681648163815381b8718671876187407340714064a561a5a685b16587a47082a672879154818761a7409740a1407140a084708276818761a0416185a18485a3879176815381814061858194948161a581a44280) = box29512_8_gram19_run32 :=
  run_from_eq row29512Orientation.signs 32 20 0x63b773b6b386b876b38583746374b583638264727681648163815381b8718671876187407340714064a561a5a685b16587a47082a672879154818761a7409740a1407140a084708276818761a0416185a18485a3879176815381814061858194948161a581a44280 box29512_8_gram19_run0_eq (box29512_8_gram19_run32_eq)

def box29512_8_gram19 : Tree 12 := .close 52 0x63b773b6b386b876b38583746374b583638264727681648163815381b8718671876187407340714064a561a5a685b16587a47082a672879154818761a7409740a1407140a084708276818761a0416185a18485a3879176815381814061858194948161a581a44280
private theorem box29512_8_gram19_checked : box29512_8_gram19.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box29512_8_gram19_run (by decide +kernel)

def box29512_8_gram17 : Tree 12 := .split 10 0x8194948181a4a1322130632085a3a28332808340 4 8 (-149337252581278) box29512_8_gram18 box29512_8_gram19
private theorem box29512_8_gram17_checked : box29512_8_gram17.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram16_left = true :=
  Tree.checkToFrom_split_eq box29512_8_gram17_run box29512_8_gram17_left_eq box29512_8_gram17_right_eq box29512_8_gram18_checked box29512_8_gram19_checked

private def box29512_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram16_right.bind (run row29512Orientation.signs 4 0x3084832030848320))).map Grid.toRows)
private def box29512_8_gram20_run0 : Option (Grid 12) := box29512_8_gram20_run0Rows.map Grid.ofRows
private theorem box29512_8_gram20_run0_eq : (box29512_8_gram16_right.bind (run row29512Orientation.signs 4 0x3084832030848320)) = box29512_8_gram20_run0 := by decide +kernel

private theorem box29512_8_gram20_run : box29512_8_gram16_right.bind (run row29512Orientation.signs 4 0x3084832030848320) = box29512_8_gram20_run0 :=
  box29512_8_gram20_run0_eq

def box29512_8_gram20 : Tree 12 := .close 4 0x3084832030848320
private theorem box29512_8_gram20_checked : box29512_8_gram20.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box29512_8_gram20_run (by decide +kernel)

def box29512_8_gram16 : Tree 12 := .split 3 0x85a4a2849084 0 8 (184542985463034) box29512_8_gram17 box29512_8_gram20
private theorem box29512_8_gram16_checked : box29512_8_gram16.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram15_left = true :=
  Tree.checkToFrom_split_eq box29512_8_gram16_run box29512_8_gram16_left_eq box29512_8_gram16_right_eq box29512_8_gram17_checked box29512_8_gram20_checked

private theorem box29512_8_gram21_run : box29512_8_gram15_right.bind (run row29512Orientation.signs 0 0x0) = box29512_8_gram15_right :=
  run_from_zero row29512Orientation.signs 0 box29512_8_gram15_right

private def box29512_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram15_right 0 0 0 8 (184542985463034) false).map Grid.toRows)
private def box29512_8_gram21_left : Option (Grid 12) := box29512_8_gram21_leftRows.map Grid.ofRows
private theorem box29512_8_gram21_left_eq : splitChild? row29512Orientation.signs box29512_8_gram15_right 0 0 0 8 (184542985463034) false = box29512_8_gram21_left := by decide +kernel

private def box29512_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram15_right 0 0 0 8 (184542985463034) true).map Grid.toRows)
private def box29512_8_gram21_right : Option (Grid 12) := box29512_8_gram21_rightRows.map Grid.ofRows
private theorem box29512_8_gram21_right_eq : splitChild? row29512Orientation.signs box29512_8_gram15_right 0 0 0 8 (184542985463034) true = box29512_8_gram21_right := by decide +kernel

private def box29512_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram21_left.bind (run row29512Orientation.signs 7 0xa28381302130a284428032808340))).map Grid.toRows)
private def box29512_8_gram22_run0 : Option (Grid 12) := box29512_8_gram22_run0Rows.map Grid.ofRows
private theorem box29512_8_gram22_run0_eq : (box29512_8_gram21_left.bind (run row29512Orientation.signs 7 0xa28381302130a284428032808340)) = box29512_8_gram22_run0 := by decide +kernel

private theorem box29512_8_gram22_run : box29512_8_gram21_left.bind (run row29512Orientation.signs 7 0xa28381302130a284428032808340) = box29512_8_gram22_run0 :=
  box29512_8_gram22_run0_eq

private def box29512_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram22_run0 0 0 4 8 (-126227031093426) false).map Grid.toRows)
private def box29512_8_gram22_left : Option (Grid 12) := box29512_8_gram22_leftRows.map Grid.ofRows
private theorem box29512_8_gram22_left_eq : splitChild? row29512Orientation.signs box29512_8_gram22_run0 0 0 4 8 (-126227031093426) false = box29512_8_gram22_left := by decide +kernel

private def box29512_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram22_run0 0 0 4 8 (-126227031093426) true).map Grid.toRows)
private def box29512_8_gram22_right : Option (Grid 12) := box29512_8_gram22_rightRows.map Grid.ofRows
private theorem box29512_8_gram22_right_eq : splitChild? row29512Orientation.signs box29512_8_gram22_run0 0 0 4 8 (-126227031093426) true = box29512_8_gram22_right := by decide +kernel

private def box29512_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram22_left.bind (run row29512Orientation.signs 32 0x6041617071406487618761a5607460a370826082a6726472768164816381867187618740618761a5a68587a485a3a283a67242a0a740a340a140a084a283643276816381a341a041632061a5a68585a481a4a184a13283408140))).map Grid.toRows)
private def box29512_8_gram23_run0 : Option (Grid 12) := box29512_8_gram23_run0Rows.map Grid.ofRows
private theorem box29512_8_gram23_run0_eq : (box29512_8_gram22_left.bind (run row29512Orientation.signs 32 0x6041617071406487618761a5607460a370826082a6726472768164816381867187618740618761a5a68587a485a3a283a67242a0a740a340a140a084a283643276816381a341a041632061a5a68585a481a4a184a13283408140)) = box29512_8_gram23_run0 := by decide +kernel

private def box29512_8_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram23_run0.bind (run row29512Orientation.signs 13 0x6041617071406487618761a5607460a370826082a67264727681))).map Grid.toRows)
private def box29512_8_gram23_run32 : Option (Grid 12) := box29512_8_gram23_run32Rows.map Grid.ofRows
private theorem box29512_8_gram23_run32_eq : (box29512_8_gram23_run0.bind (run row29512Orientation.signs 13 0x6041617071406487618761a5607460a370826082a67264727681)) = box29512_8_gram23_run32 := by decide +kernel

private theorem box29512_8_gram23_run : box29512_8_gram22_left.bind (run row29512Orientation.signs 45 0x6041617071406487618761a5607460a370826082a6726472768164816381867187618740618761a5a68587a485a3a283a67242a0a740a340a140a084a283643276816381a341a041632061a5a68585a481a4a184a13283408140) = box29512_8_gram23_run32 :=
  run_from_eq row29512Orientation.signs 32 13 0x6041617071406487618761a5607460a370826082a6726472768164816381867187618740618761a5a68587a485a3a283a67242a0a740a340a140a084a283643276816381a341a041632061a5a68585a481a4a184a13283408140 box29512_8_gram23_run0_eq (box29512_8_gram23_run32_eq)

def box29512_8_gram23 : Tree 12 := .close 45 0x6041617071406487618761a5607460a370826082a6726472768164816381867187618740618761a5a68587a485a3a283a67242a0a740a340a140a084a283643276816381a341a041632061a5a68585a481a4a184a13283408140
private theorem box29512_8_gram23_checked : box29512_8_gram23.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram22_left = true :=
  Tree.checkToFrom_close_eq box29512_8_gram23_run (by decide +kernel)

private def box29512_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram22_right.bind (run row29512Orientation.signs 21 0xa651618585a361878374874087a4a740a340a14064a561a5a68585a4a08454a1a041a184a13283408140))).map Grid.toRows)
private def box29512_8_gram24_run0 : Option (Grid 12) := box29512_8_gram24_run0Rows.map Grid.ofRows
private theorem box29512_8_gram24_run0_eq : (box29512_8_gram22_right.bind (run row29512Orientation.signs 21 0xa651618585a361878374874087a4a740a340a14064a561a5a68585a4a08454a1a041a184a13283408140)) = box29512_8_gram24_run0 := by decide +kernel

private theorem box29512_8_gram24_run : box29512_8_gram22_right.bind (run row29512Orientation.signs 21 0xa651618585a361878374874087a4a740a340a14064a561a5a68585a4a08454a1a041a184a13283408140) = box29512_8_gram24_run0 :=
  box29512_8_gram24_run0_eq

private def box29512_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram24_run0 0 0 0 8 (173258075044097) false).map Grid.toRows)
private def box29512_8_gram24_left : Option (Grid 12) := box29512_8_gram24_leftRows.map Grid.ofRows
private theorem box29512_8_gram24_left_eq : splitChild? row29512Orientation.signs box29512_8_gram24_run0 0 0 0 8 (173258075044097) false = box29512_8_gram24_left := by decide +kernel

private def box29512_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram24_run0 0 0 0 8 (173258075044097) true).map Grid.toRows)
private def box29512_8_gram24_right : Option (Grid 12) := box29512_8_gram24_rightRows.map Grid.ofRows
private theorem box29512_8_gram24_right_eq : splitChild? row29512Orientation.signs box29512_8_gram24_run0 0 0 0 8 (173258075044097) true = box29512_8_gram24_right := by decide +kernel

private def box29512_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram24_left.bind (run row29512Orientation.signs 7 0xa165a68461846472768164814280))).map Grid.toRows)
private def box29512_8_gram25_run0 : Option (Grid 12) := box29512_8_gram25_run0Rows.map Grid.ofRows
private theorem box29512_8_gram25_run0_eq : (box29512_8_gram24_left.bind (run row29512Orientation.signs 7 0xa165a68461846472768164814280)) = box29512_8_gram25_run0 := by decide +kernel

private theorem box29512_8_gram25_run : box29512_8_gram24_left.bind (run row29512Orientation.signs 7 0xa165a68461846472768164814280) = box29512_8_gram25_run0 :=
  box29512_8_gram25_run0_eq

def box29512_8_gram25 : Tree 12 := .close 7 0xa165a68461846472768164814280
private theorem box29512_8_gram25_checked : box29512_8_gram25.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram24_left = true :=
  Tree.checkToFrom_close_eq box29512_8_gram25_run (by decide +kernel)

private def box29512_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram24_right.bind (run row29512Orientation.signs 11 0x8310817661a5a165a684618464727681648142808140))).map Grid.toRows)
private def box29512_8_gram26_run0 : Option (Grid 12) := box29512_8_gram26_run0Rows.map Grid.ofRows
private theorem box29512_8_gram26_run0_eq : (box29512_8_gram24_right.bind (run row29512Orientation.signs 11 0x8310817661a5a165a684618464727681648142808140)) = box29512_8_gram26_run0 := by decide +kernel

private theorem box29512_8_gram26_run : box29512_8_gram24_right.bind (run row29512Orientation.signs 11 0x8310817661a5a165a684618464727681648142808140) = box29512_8_gram26_run0 :=
  box29512_8_gram26_run0_eq

def box29512_8_gram26 : Tree 12 := .close 11 0x8310817661a5a165a684618464727681648142808140
private theorem box29512_8_gram26_checked : box29512_8_gram26.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram24_right = true :=
  Tree.checkToFrom_close_eq box29512_8_gram26_run (by decide +kernel)

def box29512_8_gram24 : Tree 12 := .split 21 0xa651618585a361878374874087a4a740a340a14064a561a5a68585a4a08454a1a041a184a13283408140 0 8 (173258075044097) box29512_8_gram25 box29512_8_gram26
private theorem box29512_8_gram24_checked : box29512_8_gram24.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram22_right = true :=
  Tree.checkToFrom_split_eq box29512_8_gram24_run box29512_8_gram24_left_eq box29512_8_gram24_right_eq box29512_8_gram25_checked box29512_8_gram26_checked

def box29512_8_gram22 : Tree 12 := .split 7 0xa28381302130a284428032808340 4 8 (-126227031093426) box29512_8_gram23 box29512_8_gram24
private theorem box29512_8_gram22_checked : box29512_8_gram22.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram21_left = true :=
  Tree.checkToFrom_split_eq box29512_8_gram22_run box29512_8_gram22_left_eq box29512_8_gram22_right_eq box29512_8_gram23_checked box29512_8_gram24_checked

private def box29512_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram21_right.bind (run row29512Orientation.signs 7 0xa283a28442312130328083408320))).map Grid.toRows)
private def box29512_8_gram27_run0 : Option (Grid 12) := box29512_8_gram27_run0Rows.map Grid.ofRows
private theorem box29512_8_gram27_run0_eq : (box29512_8_gram21_right.bind (run row29512Orientation.signs 7 0xa283a28442312130328083408320)) = box29512_8_gram27_run0 := by decide +kernel

private theorem box29512_8_gram27_run : box29512_8_gram21_right.bind (run row29512Orientation.signs 7 0xa283a28442312130328083408320) = box29512_8_gram27_run0 :=
  box29512_8_gram27_run0_eq

private def box29512_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram27_run0 0 0 4 8 (-126227031093426) false).map Grid.toRows)
private def box29512_8_gram27_left : Option (Grid 12) := box29512_8_gram27_leftRows.map Grid.ofRows
private theorem box29512_8_gram27_left_eq : splitChild? row29512Orientation.signs box29512_8_gram27_run0 0 0 4 8 (-126227031093426) false = box29512_8_gram27_left := by decide +kernel

private def box29512_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram27_run0 0 0 4 8 (-126227031093426) true).map Grid.toRows)
private def box29512_8_gram27_right : Option (Grid 12) := box29512_8_gram27_rightRows.map Grid.ofRows
private theorem box29512_8_gram27_right_eq : splitChild? row29512Orientation.signs box29512_8_gram27_run0 0 0 4 8 (-126227031093426) true = box29512_8_gram27_right := by decide +kernel

private def box29512_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram27_left.bind (run row29512Orientation.signs 13 0xa041a18481948532a1329430908452a3a2839481874083408140))).map Grid.toRows)
private def box29512_8_gram28_run0 : Option (Grid 12) := box29512_8_gram28_run0Rows.map Grid.ofRows
private theorem box29512_8_gram28_run0_eq : (box29512_8_gram27_left.bind (run row29512Orientation.signs 13 0xa041a18481948532a1329430908452a3a2839481874083408140)) = box29512_8_gram28_run0 := by decide +kernel

private theorem box29512_8_gram28_run : box29512_8_gram27_left.bind (run row29512Orientation.signs 13 0xa041a18481948532a1329430908452a3a2839481874083408140) = box29512_8_gram28_run0 :=
  box29512_8_gram28_run0_eq

private def box29512_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram28_run0 0 0 0 8 (195827895881971) false).map Grid.toRows)
private def box29512_8_gram28_left : Option (Grid 12) := box29512_8_gram28_leftRows.map Grid.ofRows
private theorem box29512_8_gram28_left_eq : splitChild? row29512Orientation.signs box29512_8_gram28_run0 0 0 0 8 (195827895881971) false = box29512_8_gram28_left := by decide +kernel

private def box29512_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram28_run0 0 0 0 8 (195827895881971) true).map Grid.toRows)
private def box29512_8_gram28_right : Option (Grid 12) := box29512_8_gram28_rightRows.map Grid.ofRows
private theorem box29512_8_gram28_right_eq : splitChild? row29512Orientation.signs box29512_8_gram28_run0 0 0 0 8 (195827895881971) true = box29512_8_gram28_right := by decide +kernel

private def box29512_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram28_left.bind (run row29512Orientation.signs 32 0x6074604370826082768164816381867187618721714063b7648761a5a685a1657082a672867264726172768142318721a740a14021306185a08485a3a2832183a0838791328083408140))).map Grid.toRows)
private def box29512_8_gram29_run0 : Option (Grid 12) := box29512_8_gram29_run0Rows.map Grid.ofRows
private theorem box29512_8_gram29_run0_eq : (box29512_8_gram28_left.bind (run row29512Orientation.signs 32 0x6074604370826082768164816381867187618721714063b7648761a5a685a1657082a672867264726172768142318721a740a14021306185a08485a3a2832183a0838791328083408140)) = box29512_8_gram29_run0 := by decide +kernel

private def box29512_8_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram29_run0.bind (run row29512Orientation.signs 5 0x60746043708260827681))).map Grid.toRows)
private def box29512_8_gram29_run32 : Option (Grid 12) := box29512_8_gram29_run32Rows.map Grid.ofRows
private theorem box29512_8_gram29_run32_eq : (box29512_8_gram29_run0.bind (run row29512Orientation.signs 5 0x60746043708260827681)) = box29512_8_gram29_run32 := by decide +kernel

private theorem box29512_8_gram29_run : box29512_8_gram28_left.bind (run row29512Orientation.signs 37 0x6074604370826082768164816381867187618721714063b7648761a5a685a1657082a672867264726172768142318721a740a14021306185a08485a3a2832183a0838791328083408140) = box29512_8_gram29_run32 :=
  run_from_eq row29512Orientation.signs 32 5 0x6074604370826082768164816381867187618721714063b7648761a5a685a1657082a672867264726172768142318721a740a14021306185a08485a3a2832183a0838791328083408140 box29512_8_gram29_run0_eq (box29512_8_gram29_run32_eq)

def box29512_8_gram29 : Tree 12 := .close 37 0x6074604370826082768164816381867187618721714063b7648761a5a685a1657082a672867264726172768142318721a740a14021306185a08485a3a2832183a0838791328083408140
private theorem box29512_8_gram29_checked : box29512_8_gram29.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram28_left = true :=
  Tree.checkToFrom_close_eq box29512_8_gram29_run (by decide +kernel)

private def box29512_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram28_right.bind (run row29512Orientation.signs 2 0x80438320))).map Grid.toRows)
private def box29512_8_gram30_run0 : Option (Grid 12) := box29512_8_gram30_run0Rows.map Grid.ofRows
private theorem box29512_8_gram30_run0_eq : (box29512_8_gram28_right.bind (run row29512Orientation.signs 2 0x80438320)) = box29512_8_gram30_run0 := by decide +kernel

private theorem box29512_8_gram30_run : box29512_8_gram28_right.bind (run row29512Orientation.signs 2 0x80438320) = box29512_8_gram30_run0 :=
  box29512_8_gram30_run0_eq

def box29512_8_gram30 : Tree 12 := .close 2 0x80438320
private theorem box29512_8_gram30_checked : box29512_8_gram30.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram28_right = true :=
  Tree.checkToFrom_close_eq box29512_8_gram30_run (by decide +kernel)

def box29512_8_gram28 : Tree 12 := .split 13 0xa041a18481948532a1329430908452a3a2839481874083408140 0 8 (195827895881971) box29512_8_gram29 box29512_8_gram30
private theorem box29512_8_gram28_checked : box29512_8_gram28.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram27_left = true :=
  Tree.checkToFrom_split_eq box29512_8_gram28_run box29512_8_gram28_left_eq box29512_8_gram28_right_eq box29512_8_gram29_checked box29512_8_gram30_checked

private theorem box29512_8_gram31_run : box29512_8_gram27_right.bind (run row29512Orientation.signs 0 0x0) = box29512_8_gram27_right :=
  run_from_zero row29512Orientation.signs 0 box29512_8_gram27_right

private def box29512_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram27_right 0 0 0 8 (195827895881971) false).map Grid.toRows)
private def box29512_8_gram31_left : Option (Grid 12) := box29512_8_gram31_leftRows.map Grid.ofRows
private theorem box29512_8_gram31_left_eq : splitChild? row29512Orientation.signs box29512_8_gram27_right 0 0 0 8 (195827895881971) false = box29512_8_gram31_left := by decide +kernel

private def box29512_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram27_right 0 0 0 8 (195827895881971) true).map Grid.toRows)
private def box29512_8_gram31_right : Option (Grid 12) := box29512_8_gram31_rightRows.map Grid.ofRows
private theorem box29512_8_gram31_right_eq : splitChild? row29512Orientation.signs box29512_8_gram27_right 0 0 0 8 (195827895881971) true = box29512_8_gram31_right := by decide +kernel

private def box29512_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram31_left.bind (run row29512Orientation.signs 26 0x70826185618485a353818740a340a08485a364727681a09861a5a685a18490838742a9328532a132928142803280834081408130))).map Grid.toRows)
private def box29512_8_gram32_run0 : Option (Grid 12) := box29512_8_gram32_run0Rows.map Grid.ofRows
private theorem box29512_8_gram32_run0_eq : (box29512_8_gram31_left.bind (run row29512Orientation.signs 26 0x70826185618485a353818740a340a08485a364727681a09861a5a685a18490838742a9328532a132928142803280834081408130)) = box29512_8_gram32_run0 := by decide +kernel

private theorem box29512_8_gram32_run : box29512_8_gram31_left.bind (run row29512Orientation.signs 26 0x70826185618485a353818740a340a08485a364727681a09861a5a685a18490838742a9328532a132928142803280834081408130) = box29512_8_gram32_run0 :=
  box29512_8_gram32_run0_eq

private def box29512_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram32_run0 0 0 4 8 (-120449475721463) false).map Grid.toRows)
private def box29512_8_gram32_left : Option (Grid 12) := box29512_8_gram32_leftRows.map Grid.ofRows
private theorem box29512_8_gram32_left_eq : splitChild? row29512Orientation.signs box29512_8_gram32_run0 0 0 4 8 (-120449475721463) false = box29512_8_gram32_left := by decide +kernel

private def box29512_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram32_run0 0 0 4 8 (-120449475721463) true).map Grid.toRows)
private def box29512_8_gram32_right : Option (Grid 12) := box29512_8_gram32_rightRows.map Grid.ofRows
private theorem box29512_8_gram32_right_eq : splitChild? row29512Orientation.signs box29512_8_gram32_run0 0 0 4 8 (-120449475721463) true = box29512_8_gram32_right := by decide +kernel

private def box29512_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram32_left.bind (run row29512Orientation.signs 25 0x706170416041602171402130718661a5a685a165a6847684a184618460842183708286726472768164814280874083408140))).map Grid.toRows)
private def box29512_8_gram33_run0 : Option (Grid 12) := box29512_8_gram33_run0Rows.map Grid.ofRows
private theorem box29512_8_gram33_run0_eq : (box29512_8_gram32_left.bind (run row29512Orientation.signs 25 0x706170416041602171402130718661a5a685a165a6847684a184618460842183708286726472768164814280874083408140)) = box29512_8_gram33_run0 := by decide +kernel

private theorem box29512_8_gram33_run : box29512_8_gram32_left.bind (run row29512Orientation.signs 25 0x706170416041602171402130718661a5a685a165a6847684a184618460842183708286726472768164814280874083408140) = box29512_8_gram33_run0 :=
  box29512_8_gram33_run0_eq

def box29512_8_gram33 : Tree 12 := .close 25 0x706170416041602171402130718661a5a685a165a6847684a184618460842183708286726472768164814280874083408140
private theorem box29512_8_gram33_checked : box29512_8_gram33.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram32_left = true :=
  Tree.checkToFrom_close_eq box29512_8_gram33_run (by decide +kernel)

private def box29512_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram32_right.bind (run row29512Orientation.signs 12 0xa651a64161a5a685a165a684a18461846472648142808140))).map Grid.toRows)
private def box29512_8_gram34_run0 : Option (Grid 12) := box29512_8_gram34_run0Rows.map Grid.ofRows
private theorem box29512_8_gram34_run0_eq : (box29512_8_gram32_right.bind (run row29512Orientation.signs 12 0xa651a64161a5a685a165a684a18461846472648142808140)) = box29512_8_gram34_run0 := by decide +kernel

private theorem box29512_8_gram34_run : box29512_8_gram32_right.bind (run row29512Orientation.signs 12 0xa651a64161a5a685a165a684a18461846472648142808140) = box29512_8_gram34_run0 :=
  box29512_8_gram34_run0_eq

def box29512_8_gram34 : Tree 12 := .close 12 0xa651a64161a5a685a165a684a18461846472648142808140
private theorem box29512_8_gram34_checked : box29512_8_gram34.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram32_right = true :=
  Tree.checkToFrom_close_eq box29512_8_gram34_run (by decide +kernel)

def box29512_8_gram32 : Tree 12 := .split 26 0x70826185618485a353818740a340a08485a364727681a09861a5a685a18490838742a9328532a132928142803280834081408130 4 8 (-120449475721463) box29512_8_gram33 box29512_8_gram34
private theorem box29512_8_gram32_checked : box29512_8_gram32.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram31_left = true :=
  Tree.checkToFrom_split_eq box29512_8_gram32_run box29512_8_gram32_left_eq box29512_8_gram32_right_eq box29512_8_gram33_checked box29512_8_gram34_checked

private def box29512_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram31_right.bind (run row29512Orientation.signs 32 0x62717621718661a5a165a684a1842183867261727681648187217140813021303210648761a5a16583747082a6728672617276818721a74073407140213032106185a784a184a08470826472872181302130421061a585a3a283a18321838532a1328791328087408340814081308320))).map Grid.toRows)
private def box29512_8_gram35_run0 : Option (Grid 12) := box29512_8_gram35_run0Rows.map Grid.ofRows
private theorem box29512_8_gram35_run0_eq : (box29512_8_gram31_right.bind (run row29512Orientation.signs 32 0x62717621718661a5a165a684a1842183867261727681648187217140813021303210648761a5a16583747082a6728672617276818721a74073407140213032106185a784a184a08470826472872181302130421061a585a3a283a18321838532a1328791328087408340814081308320)) = box29512_8_gram35_run0 := by decide +kernel

private def box29512_8_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram35_run0.bind (run row29512Orientation.signs 24 0x62717621718661a5a165a684a1842183867261727681648187217140813021303210648761a5a16583747082a6728672))).map Grid.toRows)
private def box29512_8_gram35_run32 : Option (Grid 12) := box29512_8_gram35_run32Rows.map Grid.ofRows
private theorem box29512_8_gram35_run32_eq : (box29512_8_gram35_run0.bind (run row29512Orientation.signs 24 0x62717621718661a5a165a684a1842183867261727681648187217140813021303210648761a5a16583747082a6728672)) = box29512_8_gram35_run32 := by decide +kernel

private theorem box29512_8_gram35_run : box29512_8_gram31_right.bind (run row29512Orientation.signs 56 0x62717621718661a5a165a684a1842183867261727681648187217140813021303210648761a5a16583747082a6728672617276818721a74073407140213032106185a784a184a08470826472872181302130421061a585a3a283a18321838532a1328791328087408340814081308320) = box29512_8_gram35_run32 :=
  run_from_eq row29512Orientation.signs 32 24 0x62717621718661a5a165a684a1842183867261727681648187217140813021303210648761a5a16583747082a6728672617276818721a74073407140213032106185a784a184a08470826472872181302130421061a585a3a283a18321838532a1328791328087408340814081308320 box29512_8_gram35_run0_eq (box29512_8_gram35_run32_eq)

def box29512_8_gram35 : Tree 12 := .close 56 0x62717621718661a5a165a684a1842183867261727681648187217140813021303210648761a5a16583747082a6728672617276818721a74073407140213032106185a784a184a08470826472872181302130421061a585a3a283a18321838532a1328791328087408340814081308320
private theorem box29512_8_gram35_checked : box29512_8_gram35.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram31_right = true :=
  Tree.checkToFrom_close_eq box29512_8_gram35_run (by decide +kernel)

def box29512_8_gram31 : Tree 12 := .split 0 0x0 0 8 (195827895881971) box29512_8_gram32 box29512_8_gram35
private theorem box29512_8_gram31_checked : box29512_8_gram31.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram27_right = true :=
  Tree.checkToFrom_split_eq box29512_8_gram31_run box29512_8_gram31_left_eq box29512_8_gram31_right_eq box29512_8_gram32_checked box29512_8_gram35_checked

def box29512_8_gram27 : Tree 12 := .split 7 0xa283a28442312130328083408320 4 8 (-126227031093426) box29512_8_gram28 box29512_8_gram31
private theorem box29512_8_gram27_checked : box29512_8_gram27.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram21_right = true :=
  Tree.checkToFrom_split_eq box29512_8_gram27_run box29512_8_gram27_left_eq box29512_8_gram27_right_eq box29512_8_gram28_checked box29512_8_gram31_checked

def box29512_8_gram21 : Tree 12 := .split 0 0x0 0 8 (184542985463034) box29512_8_gram22 box29512_8_gram27
private theorem box29512_8_gram21_checked : box29512_8_gram21.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram15_right = true :=
  Tree.checkToFrom_split_eq box29512_8_gram21_run box29512_8_gram21_left_eq box29512_8_gram21_right_eq box29512_8_gram22_checked box29512_8_gram27_checked

def box29512_8_gram15 : Tree 12 := .split 1 0x8320 4 8 (-137782141837352) box29512_8_gram16 box29512_8_gram21
private theorem box29512_8_gram15_checked : box29512_8_gram15.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box29512_8_gram15_run box29512_8_gram15_left_eq box29512_8_gram15_right_eq box29512_8_gram16_checked box29512_8_gram21_checked

def box29512_8_gram7 : Tree 12 := .split 0 0x0 0 8 (161973164625161) box29512_8_gram8 box29512_8_gram15
private theorem box29512_8_gram7_checked : box29512_8_gram7.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box29512_8_gram7_run box29512_8_gram7_left_eq box29512_8_gram7_right_eq box29512_8_gram8_checked box29512_8_gram15_checked

def box29512_8_gram5 : Tree 12 := .split 0 0x0 4 8 (-160892363325204) box29512_8_gram6 box29512_8_gram7
private theorem box29512_8_gram5_checked : box29512_8_gram5.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box29512_8_gram5_run box29512_8_gram5_left_eq box29512_8_gram5_right_eq box29512_8_gram6_checked box29512_8_gram7_checked

def box29512_8_gram1 : Tree 12 := .split 0 0x0 0 8 (116833522949415) box29512_8_gram2 box29512_8_gram5
theorem box29512_8_gram1_checked : box29512_8_gram1.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box29512_8_gram1_run box29512_8_gram1_left_eq box29512_8_gram1_right_eq box29512_8_gram2_checked box29512_8_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
