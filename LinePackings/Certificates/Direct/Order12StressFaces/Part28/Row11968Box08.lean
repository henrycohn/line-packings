module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11968Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11968Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11968 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11968_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11968Pattern row11968Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box11968_8_start : Option (Grid 12) := box11968_8_startRows.map Grid.ofRows
private theorem box11968_8_start_eq : (some (angleStart row11968Pattern row11968Cuts (206743370393976, 207112806300908))) = box11968_8_start := by decide +kernel

private def box11968_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_8_start.bind (run row11968Orientation.signs 12 0xb592b37221303276763232766173b2636592b37276323270))).map Grid.toRows)
private def box11968_8_gram0_run0 : Option (Grid 12) := box11968_8_gram0_run0Rows.map Grid.ofRows
private theorem box11968_8_gram0_run0_eq : (box11968_8_start.bind (run row11968Orientation.signs 12 0xb592b37221303276763232766173b2636592b37276323270)) = box11968_8_gram0_run0 := by decide +kernel

private theorem box11968_8_gram0_run : box11968_8_start.bind (run row11968Orientation.signs 12 0xb592b37221303276763232766173b2636592b37276323270) = box11968_8_gram0_run0 :=
  box11968_8_gram0_run0_eq

private def box11968_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_8_gram0_run0 0 0 5 11 (-108769498851532) false).map Grid.toRows)
private def box11968_8_gram0_left : Option (Grid 12) := box11968_8_gram0_leftRows.map Grid.ofRows
private theorem box11968_8_gram0_left_eq : splitChild? row11968Orientation.signs box11968_8_gram0_run0 0 0 5 11 (-108769498851532) false = box11968_8_gram0_left := by decide +kernel

private def box11968_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_8_gram0_run0 0 0 5 11 (-108769498851532) true).map Grid.toRows)
private def box11968_8_gram0_right : Option (Grid 12) := box11968_8_gram0_rightRows.map Grid.ofRows
private theorem box11968_8_gram0_right_eq : splitChild? row11968Orientation.signs box11968_8_gram0_run0 0 0 5 11 (-108769498851532) true = box11968_8_gram0_right := by decide +kernel

private def box11968_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_8_gram0_left.bind (run row11968Orientation.signs 3 0x65b853b853b7))).map Grid.toRows)
private def box11968_8_gram1_run0 : Option (Grid 12) := box11968_8_gram1_run0Rows.map Grid.ofRows
private theorem box11968_8_gram1_run0_eq : (box11968_8_gram0_left.bind (run row11968Orientation.signs 3 0x65b853b853b7)) = box11968_8_gram1_run0 := by decide +kernel

private theorem box11968_8_gram1_run : box11968_8_gram0_left.bind (run row11968Orientation.signs 3 0x65b853b853b7) = box11968_8_gram1_run0 :=
  box11968_8_gram1_run0_eq

private def box11968_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_8_gram1_run0 0 0 5 6 (95463989766735) false).map Grid.toRows)
private def box11968_8_gram1_left : Option (Grid 12) := box11968_8_gram1_leftRows.map Grid.ofRows
private theorem box11968_8_gram1_left_eq : splitChild? row11968Orientation.signs box11968_8_gram1_run0 0 0 5 6 (95463989766735) false = box11968_8_gram1_left := by decide +kernel

private def box11968_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_8_gram1_run0 0 0 5 6 (95463989766735) true).map Grid.toRows)
private def box11968_8_gram1_right : Option (Grid 12) := box11968_8_gram1_rightRows.map Grid.ofRows
private theorem box11968_8_gram1_right_eq : splitChild? row11968Orientation.signs box11968_8_gram1_run0 0 0 5 6 (95463989766735) true = box11968_8_gram1_right := by decide +kernel

private def box11968_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_8_gram1_left.bind (run row11968Orientation.signs 32 0x521051ba51b7b1a5a194516350926172b13251329071903197212130321063982197b2767295a975b375976593659783b173876365929172763270322130a7b86398b5969586538692863285b375936582659783517387636592536287326398b5969286936582655362))).map Grid.toRows)
private def box11968_8_gram2_run0 : Option (Grid 12) := box11968_8_gram2_run0Rows.map Grid.ofRows
private theorem box11968_8_gram2_run0_eq : (box11968_8_gram1_left.bind (run row11968Orientation.signs 32 0x521051ba51b7b1a5a194516350926172b13251329071903197212130321063982197b2767295a975b375976593659783b173876365929172763270322130a7b86398b5969586538692863285b375936582659783517387636592536287326398b5969286936582655362)) = box11968_8_gram2_run0 := by decide +kernel

private def box11968_8_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_8_gram2_run0.bind (run row11968Orientation.signs 21 0x521051ba51b7b1a5a194516350926172b13251329071903197212130321063982197b2767295a975b375))).map Grid.toRows)
private def box11968_8_gram2_run32 : Option (Grid 12) := box11968_8_gram2_run32Rows.map Grid.ofRows
private theorem box11968_8_gram2_run32_eq : (box11968_8_gram2_run0.bind (run row11968Orientation.signs 21 0x521051ba51b7b1a5a194516350926172b13251329071903197212130321063982197b2767295a975b375)) = box11968_8_gram2_run32 := by decide +kernel

private theorem box11968_8_gram2_run : box11968_8_gram1_left.bind (run row11968Orientation.signs 53 0x521051ba51b7b1a5a194516350926172b13251329071903197212130321063982197b2767295a975b375976593659783b173876365929172763270322130a7b86398b5969586538692863285b375936582659783517387636592536287326398b5969286936582655362) = box11968_8_gram2_run32 :=
  run_from_eq row11968Orientation.signs 32 21 0x521051ba51b7b1a5a194516350926172b13251329071903197212130321063982197b2767295a975b375976593659783b173876365929172763270322130a7b86398b5969586538692863285b375936582659783517387636592536287326398b5969286936582655362 box11968_8_gram2_run0_eq (box11968_8_gram2_run32_eq)

def box11968_8_gram2 : Tree 12 := .close 53 0x521051ba51b7b1a5a194516350926172b13251329071903197212130321063982197b2767295a975b375976593659783b173876365929172763270322130a7b86398b5969586538692863285b375936582659783517387636592536287326398b5969286936582655362
private theorem box11968_8_gram2_checked : box11968_8_gram2.checkToFrom row11968Orientation.signs (fun _ => false) box11968_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box11968_8_gram2_run (by decide +kernel)

private def box11968_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_8_gram1_right.bind (run row11968Orientation.signs 32 0x619881a761a787b5a87591a4a194a1726172a952a652a271a231b896a7b5b965a19491729732b596a98695869286a6b57285a875a37593658265875365b853b8b896a7b587b5a2b582b5b9659765b5969586))).map Grid.toRows)
private def box11968_8_gram3_run0 : Option (Grid 12) := box11968_8_gram3_run0Rows.map Grid.ofRows
private theorem box11968_8_gram3_run0_eq : (box11968_8_gram1_right.bind (run row11968Orientation.signs 32 0x619881a761a787b5a87591a4a194a1726172a952a652a271a231b896a7b5b965a19491729732b596a98695869286a6b57285a875a37593658265875365b853b8b896a7b587b5a2b582b5b9659765b5969586)) = box11968_8_gram3_run0 := by decide +kernel

private def box11968_8_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_8_gram3_run0.bind (run row11968Orientation.signs 9 0x619881a761a787b5a87591a4a194a1726172))).map Grid.toRows)
private def box11968_8_gram3_run32 : Option (Grid 12) := box11968_8_gram3_run32Rows.map Grid.ofRows
private theorem box11968_8_gram3_run32_eq : (box11968_8_gram3_run0.bind (run row11968Orientation.signs 9 0x619881a761a787b5a87591a4a194a1726172)) = box11968_8_gram3_run32 := by decide +kernel

private theorem box11968_8_gram3_run : box11968_8_gram1_right.bind (run row11968Orientation.signs 41 0x619881a761a787b5a87591a4a194a1726172a952a652a271a231b896a7b5b965a19491729732b596a98695869286a6b57285a875a37593658265875365b853b8b896a7b587b5a2b582b5b9659765b5969586) = box11968_8_gram3_run32 :=
  run_from_eq row11968Orientation.signs 32 9 0x619881a761a787b5a87591a4a194a1726172a952a652a271a231b896a7b5b965a19491729732b596a98695869286a6b57285a875a37593658265875365b853b8b896a7b587b5a2b582b5b9659765b5969586 box11968_8_gram3_run0_eq (box11968_8_gram3_run32_eq)

def box11968_8_gram3 : Tree 12 := .close 41 0x619881a761a787b5a87591a4a194a1726172a952a652a271a231b896a7b5b965a19491729732b596a98695869286a6b57285a875a37593658265875365b853b8b896a7b587b5a2b582b5b9659765b5969586
private theorem box11968_8_gram3_checked : box11968_8_gram3.checkToFrom row11968Orientation.signs (fun _ => false) box11968_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box11968_8_gram3_run (by decide +kernel)

def box11968_8_gram1 : Tree 12 := .split 3 0x65b853b853b7 5 6 (95463989766735) box11968_8_gram2 box11968_8_gram3
private theorem box11968_8_gram1_checked : box11968_8_gram1.checkToFrom row11968Orientation.signs (fun _ => false) box11968_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box11968_8_gram1_run box11968_8_gram1_left_eq box11968_8_gram1_right_eq box11968_8_gram2_checked box11968_8_gram3_checked

private theorem box11968_8_gram4_run : box11968_8_gram0_right.bind (run row11968Orientation.signs 0 0x0) = box11968_8_gram0_right :=
  run_from_zero row11968Orientation.signs 0 box11968_8_gram0_right

private def box11968_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_8_gram0_right 0 0 5 6 (129366020148848) false).map Grid.toRows)
private def box11968_8_gram4_left : Option (Grid 12) := box11968_8_gram4_leftRows.map Grid.ofRows
private theorem box11968_8_gram4_left_eq : splitChild? row11968Orientation.signs box11968_8_gram0_right 0 0 5 6 (129366020148848) false = box11968_8_gram4_left := by decide +kernel

private def box11968_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_8_gram0_right 0 0 5 6 (129366020148848) true).map Grid.toRows)
private def box11968_8_gram4_right : Option (Grid 12) := box11968_8_gram4_rightRows.map Grid.ofRows
private theorem box11968_8_gram4_right_eq : splitChild? row11968Orientation.signs box11968_8_gram0_right 0 0 5 6 (129366020148848) true = box11968_8_gram4_right := by decide +kernel

private def box11968_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_8_gram4_left.bind (run row11968Orientation.signs 1 0x5362))).map Grid.toRows)
private def box11968_8_gram5_run0 : Option (Grid 12) := box11968_8_gram5_run0Rows.map Grid.ofRows
private theorem box11968_8_gram5_run0_eq : (box11968_8_gram4_left.bind (run row11968Orientation.signs 1 0x5362)) = box11968_8_gram5_run0 := by decide +kernel

private theorem box11968_8_gram5_run : box11968_8_gram4_left.bind (run row11968Orientation.signs 1 0x5362) = box11968_8_gram5_run0 :=
  box11968_8_gram5_run0_eq

private def box11968_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_8_gram5_run0 0 0 5 11 (-65500266624812) false).map Grid.toRows)
private def box11968_8_gram5_left : Option (Grid 12) := box11968_8_gram5_leftRows.map Grid.ofRows
private theorem box11968_8_gram5_left_eq : splitChild? row11968Orientation.signs box11968_8_gram5_run0 0 0 5 11 (-65500266624812) false = box11968_8_gram5_left := by decide +kernel

private def box11968_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_8_gram5_run0 0 0 5 11 (-65500266624812) true).map Grid.toRows)
private def box11968_8_gram5_right : Option (Grid 12) := box11968_8_gram5_rightRows.map Grid.ofRows
private theorem box11968_8_gram5_right_eq : splitChild? row11968Orientation.signs box11968_8_gram5_run0 0 0 5 11 (-65500266624812) true = box11968_8_gram5_right := by decide +kernel

private def box11968_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_8_gram5_left.bind (run row11968Orientation.signs 2 0x936553b8))).map Grid.toRows)
private def box11968_8_gram6_run0 : Option (Grid 12) := box11968_8_gram6_run0Rows.map Grid.ofRows
private theorem box11968_8_gram6_run0_eq : (box11968_8_gram5_left.bind (run row11968Orientation.signs 2 0x936553b8)) = box11968_8_gram6_run0 := by decide +kernel

private theorem box11968_8_gram6_run : box11968_8_gram5_left.bind (run row11968Orientation.signs 2 0x936553b8) = box11968_8_gram6_run0 :=
  box11968_8_gram6_run0_eq

private def box11968_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_8_gram6_run0 0 0 5 6 (90492627072818) false).map Grid.toRows)
private def box11968_8_gram6_left : Option (Grid 12) := box11968_8_gram6_leftRows.map Grid.ofRows
private theorem box11968_8_gram6_left_eq : splitChild? row11968Orientation.signs box11968_8_gram6_run0 0 0 5 6 (90492627072818) false = box11968_8_gram6_left := by decide +kernel

private def box11968_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_8_gram6_run0 0 0 5 6 (90492627072818) true).map Grid.toRows)
private def box11968_8_gram6_right : Option (Grid 12) := box11968_8_gram6_rightRows.map Grid.ofRows
private theorem box11968_8_gram6_right_eq : splitChild? row11968Orientation.signs box11968_8_gram6_run0 0 0 5 6 (90492627072818) true = box11968_8_gram6_right := by decide +kernel

private def box11968_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_8_gram6_left.bind (run row11968Orientation.signs 32 0x5096958660956085509250626532603290719031972121306398219772953285976593658265978387637063659291725362605297327632703250326398538692863286936582659783875395625362))).map Grid.toRows)
private def box11968_8_gram7_run0 : Option (Grid 12) := box11968_8_gram7_run0Rows.map Grid.ofRows
private theorem box11968_8_gram7_run0_eq : (box11968_8_gram6_left.bind (run row11968Orientation.signs 32 0x5096958660956085509250626532603290719031972121306398219772953285976593658265978387637063659291725362605297327632703250326398538692863286936582659783875395625362)) = box11968_8_gram7_run0 := by decide +kernel

private def box11968_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_8_gram7_run0.bind (run row11968Orientation.signs 8 0x50969586609560855092506265326032))).map Grid.toRows)
private def box11968_8_gram7_run32 : Option (Grid 12) := box11968_8_gram7_run32Rows.map Grid.ofRows
private theorem box11968_8_gram7_run32_eq : (box11968_8_gram7_run0.bind (run row11968Orientation.signs 8 0x50969586609560855092506265326032)) = box11968_8_gram7_run32 := by decide +kernel

private theorem box11968_8_gram7_run : box11968_8_gram6_left.bind (run row11968Orientation.signs 40 0x5096958660956085509250626532603290719031972121306398219772953285976593658265978387637063659291725362605297327632703250326398538692863286936582659783875395625362) = box11968_8_gram7_run32 :=
  run_from_eq row11968Orientation.signs 32 8 0x5096958660956085509250626532603290719031972121306398219772953285976593658265978387637063659291725362605297327632703250326398538692863286936582659783875395625362 box11968_8_gram7_run0_eq (box11968_8_gram7_run32_eq)

def box11968_8_gram7 : Tree 12 := .close 40 0x5096958660956085509250626532603290719031972121306398219772953285976593658265978387637063659291725362605297327632703250326398538692863286936582659783875395625362
private theorem box11968_8_gram7_checked : box11968_8_gram7.checkToFrom row11968Orientation.signs (fun _ => false) box11968_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box11968_8_gram7_run (by decide +kernel)

private def box11968_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_8_gram6_right.bind (run row11968Orientation.signs 2 0x87328265))).map Grid.toRows)
private def box11968_8_gram8_run0 : Option (Grid 12) := box11968_8_gram8_run0Rows.map Grid.ofRows
private theorem box11968_8_gram8_run0_eq : (box11968_8_gram6_right.bind (run row11968Orientation.signs 2 0x87328265)) = box11968_8_gram8_run0 := by decide +kernel

private theorem box11968_8_gram8_run : box11968_8_gram6_right.bind (run row11968Orientation.signs 2 0x87328265) = box11968_8_gram8_run0 :=
  box11968_8_gram8_run0_eq

private def box11968_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_8_gram8_run0 0 0 5 11 (-87134882738172) false).map Grid.toRows)
private def box11968_8_gram8_left : Option (Grid 12) := box11968_8_gram8_leftRows.map Grid.ofRows
private theorem box11968_8_gram8_left_eq : splitChild? row11968Orientation.signs box11968_8_gram8_run0 0 0 5 11 (-87134882738172) false = box11968_8_gram8_left := by decide +kernel

private def box11968_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_8_gram8_run0 0 0 5 11 (-87134882738172) true).map Grid.toRows)
private def box11968_8_gram8_right : Option (Grid 12) := box11968_8_gram8_rightRows.map Grid.ofRows
private theorem box11968_8_gram8_right_eq : splitChild? row11968Orientation.signs box11968_8_gram8_run0 0 0 5 11 (-87134882738172) true = box11968_8_gram8_right := by decide +kernel

private def box11968_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_8_gram8_left.bind (run row11968Orientation.signs 3 0xa7b587b5a2b5))).map Grid.toRows)
private def box11968_8_gram9_run0 : Option (Grid 12) := box11968_8_gram9_run0Rows.map Grid.ofRows
private theorem box11968_8_gram9_run0_eq : (box11968_8_gram8_left.bind (run row11968Orientation.signs 3 0xa7b587b5a2b5)) = box11968_8_gram9_run0 := by decide +kernel

private theorem box11968_8_gram9_run : box11968_8_gram8_left.bind (run row11968Orientation.signs 3 0xa7b587b5a2b5) = box11968_8_gram9_run0 :=
  box11968_8_gram9_run0_eq

private def box11968_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_8_gram9_run0 0 0 5 6 (109929323610833) false).map Grid.toRows)
private def box11968_8_gram9_left : Option (Grid 12) := box11968_8_gram9_leftRows.map Grid.ofRows
private theorem box11968_8_gram9_left_eq : splitChild? row11968Orientation.signs box11968_8_gram9_run0 0 0 5 6 (109929323610833) false = box11968_8_gram9_left := by decide +kernel

private def box11968_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_8_gram9_run0 0 0 5 6 (109929323610833) true).map Grid.toRows)
private def box11968_8_gram9_right : Option (Grid 12) := box11968_8_gram9_rightRows.map Grid.ofRows
private theorem box11968_8_gram9_right_eq : splitChild? row11968Orientation.signs box11968_8_gram9_run0 0 0 5 6 (109929323610833) true = box11968_8_gram9_right := by decide +kernel

private def box11968_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_8_gram9_left.bind (run row11968Orientation.signs 25 0x219797b5b97591a4a17297329721213032102197a2857285a975a87597659365978387329586538692868765936582655362))).map Grid.toRows)
private def box11968_8_gram10_run0 : Option (Grid 12) := box11968_8_gram10_run0Rows.map Grid.ofRows
private theorem box11968_8_gram10_run0_eq : (box11968_8_gram9_left.bind (run row11968Orientation.signs 25 0x219797b5b97591a4a17297329721213032102197a2857285a975a87597659365978387329586538692868765936582655362)) = box11968_8_gram10_run0 := by decide +kernel

private theorem box11968_8_gram10_run : box11968_8_gram9_left.bind (run row11968Orientation.signs 25 0x219797b5b97591a4a17297329721213032102197a2857285a975a87597659365978387329586538692868765936582655362) = box11968_8_gram10_run0 :=
  box11968_8_gram10_run0_eq

def box11968_8_gram10 : Tree 12 := .close 25 0x219797b5b97591a4a17297329721213032102197a2857285a975a87597659365978387329586538692868765936582655362
private theorem box11968_8_gram10_checked : box11968_8_gram10.checkToFrom row11968Orientation.signs (fun _ => false) box11968_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box11968_8_gram10_run (by decide +kernel)

private def box11968_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_8_gram9_right.bind (run row11968Orientation.signs 26 0x93212130321021a7219791a4a19497b29372a1729172a95297329721a9869286a6b5b285a2857285a875b9659765876593658265))).map Grid.toRows)
private def box11968_8_gram11_run0 : Option (Grid 12) := box11968_8_gram11_run0Rows.map Grid.ofRows
private theorem box11968_8_gram11_run0_eq : (box11968_8_gram9_right.bind (run row11968Orientation.signs 26 0x93212130321021a7219791a4a19497b29372a1729172a95297329721a9869286a6b5b285a2857285a875b9659765876593658265)) = box11968_8_gram11_run0 := by decide +kernel

private theorem box11968_8_gram11_run : box11968_8_gram9_right.bind (run row11968Orientation.signs 26 0x93212130321021a7219791a4a19497b29372a1729172a95297329721a9869286a6b5b285a2857285a875b9659765876593658265) = box11968_8_gram11_run0 :=
  box11968_8_gram11_run0_eq

def box11968_8_gram11 : Tree 12 := .close 26 0x93212130321021a7219791a4a19497b29372a1729172a95297329721a9869286a6b5b285a2857285a875b9659765876593658265
private theorem box11968_8_gram11_checked : box11968_8_gram11.checkToFrom row11968Orientation.signs (fun _ => false) box11968_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box11968_8_gram11_run (by decide +kernel)

def box11968_8_gram9 : Tree 12 := .split 3 0xa7b587b5a2b5 5 6 (109929323610833) box11968_8_gram10 box11968_8_gram11
private theorem box11968_8_gram9_checked : box11968_8_gram9.checkToFrom row11968Orientation.signs (fun _ => false) box11968_8_gram8_left = true :=
  Tree.checkToFrom_split_eq box11968_8_gram9_run box11968_8_gram9_left_eq box11968_8_gram9_right_eq box11968_8_gram10_checked box11968_8_gram11_checked

private def box11968_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_8_gram8_right.bind (run row11968Orientation.signs 4 0x9783a7b587b5a2b5))).map Grid.toRows)
private def box11968_8_gram12_run0 : Option (Grid 12) := box11968_8_gram12_run0Rows.map Grid.ofRows
private theorem box11968_8_gram12_run0_eq : (box11968_8_gram8_right.bind (run row11968Orientation.signs 4 0x9783a7b587b5a2b5)) = box11968_8_gram12_run0 := by decide +kernel

private theorem box11968_8_gram12_run : box11968_8_gram8_right.bind (run row11968Orientation.signs 4 0x9783a7b587b5a2b5) = box11968_8_gram12_run0 :=
  box11968_8_gram12_run0_eq

private def box11968_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_8_gram12_run0 0 0 5 6 (109929323610833) false).map Grid.toRows)
private def box11968_8_gram12_left : Option (Grid 12) := box11968_8_gram12_leftRows.map Grid.ofRows
private theorem box11968_8_gram12_left_eq : splitChild? row11968Orientation.signs box11968_8_gram12_run0 0 0 5 6 (109929323610833) false = box11968_8_gram12_left := by decide +kernel

private def box11968_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_8_gram12_run0 0 0 5 6 (109929323610833) true).map Grid.toRows)
private def box11968_8_gram12_right : Option (Grid 12) := box11968_8_gram12_rightRows.map Grid.ofRows
private theorem box11968_8_gram12_right_eq : splitChild? row11968Orientation.signs box11968_8_gram12_run0 0 0 5 6 (109929323610833) true = box11968_8_gram12_right := by decide +kernel

private def box11968_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_8_gram12_left.bind (run row11968Orientation.signs 16 0x91a4a172a952a271a19491722197a975978395869286a2b5b285728593658265))).map Grid.toRows)
private def box11968_8_gram13_run0 : Option (Grid 12) := box11968_8_gram13_run0Rows.map Grid.ofRows
private theorem box11968_8_gram13_run0_eq : (box11968_8_gram12_left.bind (run row11968Orientation.signs 16 0x91a4a172a952a271a19491722197a975978395869286a2b5b285728593658265)) = box11968_8_gram13_run0 := by decide +kernel

private theorem box11968_8_gram13_run : box11968_8_gram12_left.bind (run row11968Orientation.signs 16 0x91a4a172a952a271a19491722197a975978395869286a2b5b285728593658265) = box11968_8_gram13_run0 :=
  box11968_8_gram13_run0_eq

def box11968_8_gram13 : Tree 12 := .close 16 0x91a4a172a952a271a19491722197a975978395869286a2b5b285728593658265
private theorem box11968_8_gram13_checked : box11968_8_gram13.checkToFrom row11968Orientation.signs (fun _ => false) box11968_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box11968_8_gram13_run (by decide +kernel)

private def box11968_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_8_gram12_right.bind (run row11968Orientation.signs 24 0x93212130321021a7219791a4a1949783a952a271a19493729172a952972195869286a2857285a8759765876593658265))).map Grid.toRows)
private def box11968_8_gram14_run0 : Option (Grid 12) := box11968_8_gram14_run0Rows.map Grid.ofRows
private theorem box11968_8_gram14_run0_eq : (box11968_8_gram12_right.bind (run row11968Orientation.signs 24 0x93212130321021a7219791a4a1949783a952a271a19493729172a952972195869286a2857285a8759765876593658265)) = box11968_8_gram14_run0 := by decide +kernel

private theorem box11968_8_gram14_run : box11968_8_gram12_right.bind (run row11968Orientation.signs 24 0x93212130321021a7219791a4a1949783a952a271a19493729172a952972195869286a2857285a8759765876593658265) = box11968_8_gram14_run0 :=
  box11968_8_gram14_run0_eq

def box11968_8_gram14 : Tree 12 := .close 24 0x93212130321021a7219791a4a1949783a952a271a19493729172a952972195869286a2857285a8759765876593658265
private theorem box11968_8_gram14_checked : box11968_8_gram14.checkToFrom row11968Orientation.signs (fun _ => false) box11968_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box11968_8_gram14_run (by decide +kernel)

def box11968_8_gram12 : Tree 12 := .split 4 0x9783a7b587b5a2b5 5 6 (109929323610833) box11968_8_gram13 box11968_8_gram14
private theorem box11968_8_gram12_checked : box11968_8_gram12.checkToFrom row11968Orientation.signs (fun _ => false) box11968_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box11968_8_gram12_run box11968_8_gram12_left_eq box11968_8_gram12_right_eq box11968_8_gram13_checked box11968_8_gram14_checked

def box11968_8_gram8 : Tree 12 := .split 2 0x87328265 5 11 (-87134882738172) box11968_8_gram9 box11968_8_gram12
private theorem box11968_8_gram8_checked : box11968_8_gram8.checkToFrom row11968Orientation.signs (fun _ => false) box11968_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box11968_8_gram8_run box11968_8_gram8_left_eq box11968_8_gram8_right_eq box11968_8_gram9_checked box11968_8_gram12_checked

def box11968_8_gram6 : Tree 12 := .split 2 0x936553b8 5 6 (90492627072818) box11968_8_gram7 box11968_8_gram8
private theorem box11968_8_gram6_checked : box11968_8_gram6.checkToFrom row11968Orientation.signs (fun _ => false) box11968_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box11968_8_gram6_run box11968_8_gram6_left_eq box11968_8_gram6_right_eq box11968_8_gram7_checked box11968_8_gram8_checked

private def box11968_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_8_gram5_right.bind (run row11968Orientation.signs 2 0xa5b7a7b5))).map Grid.toRows)
private def box11968_8_gram15_run0 : Option (Grid 12) := box11968_8_gram15_run0Rows.map Grid.ofRows
private theorem box11968_8_gram15_run0_eq : (box11968_8_gram5_right.bind (run row11968Orientation.signs 2 0xa5b7a7b5)) = box11968_8_gram15_run0 := by decide +kernel

private theorem box11968_8_gram15_run : box11968_8_gram5_right.bind (run row11968Orientation.signs 2 0xa5b7a7b5) = box11968_8_gram15_run0 :=
  box11968_8_gram15_run0_eq

def box11968_8_gram15 : Tree 12 := .close 2 0xa5b7a7b5
private theorem box11968_8_gram15_checked : box11968_8_gram15.checkToFrom row11968Orientation.signs (fun _ => false) box11968_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box11968_8_gram15_run (by decide +kernel)

def box11968_8_gram5 : Tree 12 := .split 1 0x5362 5 11 (-65500266624812) box11968_8_gram6 box11968_8_gram15
private theorem box11968_8_gram5_checked : box11968_8_gram5.checkToFrom row11968Orientation.signs (fun _ => false) box11968_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box11968_8_gram5_run box11968_8_gram5_left_eq box11968_8_gram5_right_eq box11968_8_gram6_checked box11968_8_gram15_checked

private def box11968_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_8_gram4_right.bind (run row11968Orientation.signs 1 0x5376))).map Grid.toRows)
private def box11968_8_gram16_run0 : Option (Grid 12) := box11968_8_gram16_run0Rows.map Grid.ofRows
private theorem box11968_8_gram16_run0_eq : (box11968_8_gram4_right.bind (run row11968Orientation.signs 1 0x5376)) = box11968_8_gram16_run0 := by decide +kernel

private theorem box11968_8_gram16_run : box11968_8_gram4_right.bind (run row11968Orientation.signs 1 0x5376) = box11968_8_gram16_run0 :=
  box11968_8_gram16_run0_eq

private def box11968_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_8_gram16_run0 0 0 5 11 (-65500266624812) false).map Grid.toRows)
private def box11968_8_gram16_left : Option (Grid 12) := box11968_8_gram16_leftRows.map Grid.ofRows
private theorem box11968_8_gram16_left_eq : splitChild? row11968Orientation.signs box11968_8_gram16_run0 0 0 5 11 (-65500266624812) false = box11968_8_gram16_left := by decide +kernel

private def box11968_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_8_gram16_run0 0 0 5 11 (-65500266624812) true).map Grid.toRows)
private def box11968_8_gram16_right : Option (Grid 12) := box11968_8_gram16_rightRows.map Grid.ofRows
private theorem box11968_8_gram16_right_eq : splitChild? row11968Orientation.signs box11968_8_gram16_run0 0 0 5 11 (-65500266624812) true = box11968_8_gram16_right := by decide +kernel

private theorem box11968_8_gram17_run : box11968_8_gram16_left.bind (run row11968Orientation.signs 0 0x0) = box11968_8_gram16_left :=
  run_from_zero row11968Orientation.signs 0 box11968_8_gram16_left

private def box11968_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_8_gram16_left 0 0 5 6 (152588133577849) false).map Grid.toRows)
private def box11968_8_gram17_left : Option (Grid 12) := box11968_8_gram17_leftRows.map Grid.ofRows
private theorem box11968_8_gram17_left_eq : splitChild? row11968Orientation.signs box11968_8_gram16_left 0 0 5 6 (152588133577849) false = box11968_8_gram17_left := by decide +kernel

private def box11968_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_8_gram16_left 0 0 5 6 (152588133577849) true).map Grid.toRows)
private def box11968_8_gram17_right : Option (Grid 12) := box11968_8_gram17_rightRows.map Grid.ofRows
private theorem box11968_8_gram17_right_eq : splitChild? row11968Orientation.signs box11968_8_gram16_left 0 0 5 6 (152588133577849) true = box11968_8_gram17_right := by decide +kernel

private def box11968_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_8_gram17_left.bind (run row11968Orientation.signs 5 0x9586b2869286a2858265))).map Grid.toRows)
private def box11968_8_gram18_run0 : Option (Grid 12) := box11968_8_gram18_run0Rows.map Grid.ofRows
private theorem box11968_8_gram18_run0_eq : (box11968_8_gram17_left.bind (run row11968Orientation.signs 5 0x9586b2869286a2858265)) = box11968_8_gram18_run0 := by decide +kernel

private theorem box11968_8_gram18_run : box11968_8_gram17_left.bind (run row11968Orientation.signs 5 0x9586b2869286a2858265) = box11968_8_gram18_run0 :=
  box11968_8_gram18_run0_eq

private def box11968_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_8_gram18_run0 0 0 5 11 (-86023687078377) false).map Grid.toRows)
private def box11968_8_gram18_left : Option (Grid 12) := box11968_8_gram18_leftRows.map Grid.ofRows
private theorem box11968_8_gram18_left_eq : splitChild? row11968Orientation.signs box11968_8_gram18_run0 0 0 5 11 (-86023687078377) false = box11968_8_gram18_left := by decide +kernel

private def box11968_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_8_gram18_run0 0 0 5 11 (-86023687078377) true).map Grid.toRows)
private def box11968_8_gram18_right : Option (Grid 12) := box11968_8_gram18_rightRows.map Grid.ofRows
private theorem box11968_8_gram18_right_eq : splitChild? row11968Orientation.signs box11968_8_gram18_run0 0 0 5 11 (-86023687078377) true = box11968_8_gram18_right := by decide +kernel

private def box11968_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_8_gram18_left.bind (run row11968Orientation.signs 1 0xb065))).map Grid.toRows)
private def box11968_8_gram19_run0 : Option (Grid 12) := box11968_8_gram19_run0Rows.map Grid.ofRows
private theorem box11968_8_gram19_run0_eq : (box11968_8_gram18_left.bind (run row11968Orientation.signs 1 0xb065)) = box11968_8_gram19_run0 := by decide +kernel

private theorem box11968_8_gram19_run : box11968_8_gram18_left.bind (run row11968Orientation.signs 1 0xb065) = box11968_8_gram19_run0 :=
  box11968_8_gram19_run0_eq

def box11968_8_gram19 : Tree 12 := .close 1 0xb065
private theorem box11968_8_gram19_checked : box11968_8_gram19.checkToFrom row11968Orientation.signs (fun _ => false) box11968_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box11968_8_gram19_run (by decide +kernel)

private def box11968_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_8_gram18_right.bind (run row11968Orientation.signs 18 0xa3212130321021a7a194a952a271a375a1949172536297b6a986a7b5a6b576b5a2b5b965))).map Grid.toRows)
private def box11968_8_gram20_run0 : Option (Grid 12) := box11968_8_gram20_run0Rows.map Grid.ofRows
private theorem box11968_8_gram20_run0_eq : (box11968_8_gram18_right.bind (run row11968Orientation.signs 18 0xa3212130321021a7a194a952a271a375a1949172536297b6a986a7b5a6b576b5a2b5b965)) = box11968_8_gram20_run0 := by decide +kernel

private theorem box11968_8_gram20_run : box11968_8_gram18_right.bind (run row11968Orientation.signs 18 0xa3212130321021a7a194a952a271a375a1949172536297b6a986a7b5a6b576b5a2b5b965) = box11968_8_gram20_run0 :=
  box11968_8_gram20_run0_eq

def box11968_8_gram20 : Tree 12 := .close 18 0xa3212130321021a7a194a952a271a375a1949172536297b6a986a7b5a6b576b5a2b5b965
private theorem box11968_8_gram20_checked : box11968_8_gram20.checkToFrom row11968Orientation.signs (fun _ => false) box11968_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box11968_8_gram20_run (by decide +kernel)

def box11968_8_gram18 : Tree 12 := .split 5 0x9586b2869286a2858265 5 11 (-86023687078377) box11968_8_gram19 box11968_8_gram20
private theorem box11968_8_gram18_checked : box11968_8_gram18.checkToFrom row11968Orientation.signs (fun _ => false) box11968_8_gram17_left = true :=
  Tree.checkToFrom_split_eq box11968_8_gram18_run box11968_8_gram18_left_eq box11968_8_gram18_right_eq box11968_8_gram19_checked box11968_8_gram20_checked

private def box11968_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_8_gram17_right.bind (run row11968Orientation.signs 1 0xb065))).map Grid.toRows)
private def box11968_8_gram21_run0 : Option (Grid 12) := box11968_8_gram21_run0Rows.map Grid.ofRows
private theorem box11968_8_gram21_run0_eq : (box11968_8_gram17_right.bind (run row11968Orientation.signs 1 0xb065)) = box11968_8_gram21_run0 := by decide +kernel

private theorem box11968_8_gram21_run : box11968_8_gram17_right.bind (run row11968Orientation.signs 1 0xb065) = box11968_8_gram21_run0 :=
  box11968_8_gram21_run0_eq

def box11968_8_gram21 : Tree 12 := .close 1 0xb065
private theorem box11968_8_gram21_checked : box11968_8_gram21.checkToFrom row11968Orientation.signs (fun _ => false) box11968_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box11968_8_gram21_run (by decide +kernel)

def box11968_8_gram17 : Tree 12 := .split 0 0x0 5 6 (152588133577849) box11968_8_gram18 box11968_8_gram21
private theorem box11968_8_gram17_checked : box11968_8_gram17.checkToFrom row11968Orientation.signs (fun _ => false) box11968_8_gram16_left = true :=
  Tree.checkToFrom_split_eq box11968_8_gram17_run box11968_8_gram17_left_eq box11968_8_gram17_right_eq box11968_8_gram18_checked box11968_8_gram21_checked

private def box11968_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_8_gram16_right.bind (run row11968Orientation.signs 2 0xa5b7a7b5))).map Grid.toRows)
private def box11968_8_gram22_run0 : Option (Grid 12) := box11968_8_gram22_run0Rows.map Grid.ofRows
private theorem box11968_8_gram22_run0_eq : (box11968_8_gram16_right.bind (run row11968Orientation.signs 2 0xa5b7a7b5)) = box11968_8_gram22_run0 := by decide +kernel

private theorem box11968_8_gram22_run : box11968_8_gram16_right.bind (run row11968Orientation.signs 2 0xa5b7a7b5) = box11968_8_gram22_run0 :=
  box11968_8_gram22_run0_eq

def box11968_8_gram22 : Tree 12 := .close 2 0xa5b7a7b5
private theorem box11968_8_gram22_checked : box11968_8_gram22.checkToFrom row11968Orientation.signs (fun _ => false) box11968_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box11968_8_gram22_run (by decide +kernel)

def box11968_8_gram16 : Tree 12 := .split 1 0x5376 5 11 (-65500266624812) box11968_8_gram17 box11968_8_gram22
private theorem box11968_8_gram16_checked : box11968_8_gram16.checkToFrom row11968Orientation.signs (fun _ => false) box11968_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box11968_8_gram16_run box11968_8_gram16_left_eq box11968_8_gram16_right_eq box11968_8_gram17_checked box11968_8_gram22_checked

def box11968_8_gram4 : Tree 12 := .split 0 0x0 5 6 (129366020148848) box11968_8_gram5 box11968_8_gram16
private theorem box11968_8_gram4_checked : box11968_8_gram4.checkToFrom row11968Orientation.signs (fun _ => false) box11968_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box11968_8_gram4_run box11968_8_gram4_left_eq box11968_8_gram4_right_eq box11968_8_gram5_checked box11968_8_gram16_checked

def box11968_8_gram0 : Tree 12 := .split 12 0xb592b37221303276763232766173b2636592b37276323270 5 11 (-108769498851532) box11968_8_gram1 box11968_8_gram4
private theorem box11968_8_gram0_checked : box11968_8_gram0.checkToFrom row11968Orientation.signs (fun _ => false) box11968_8_start = true :=
  Tree.checkToFrom_split_eq box11968_8_gram0_run box11968_8_gram0_left_eq box11968_8_gram0_right_eq box11968_8_gram1_checked box11968_8_gram4_checked

def box11968_8 : CoherenceTree 12 := .box box11968_8_gram0

theorem box11968_8_checked : box11968_8.withAngles row11968Pattern row11968Orientation.signs row11968Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11968Pattern) (s := row11968Orientation.signs) (cuts := row11968Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box11968_8_gram0)
    box11968_8_start_eq box11968_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
