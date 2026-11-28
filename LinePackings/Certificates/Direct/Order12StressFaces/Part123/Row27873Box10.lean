module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27873Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27873Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27873 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27873_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27873Pattern row27873Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box27873_10_start : Option (Grid 12) := box27873_10_startRows.map Grid.ofRows
private theorem box27873_10_start_eq : (some (angleStart row27873Pattern row27873Cuts (207482242207841, 207851678114774))) = box27873_10_start := by decide +kernel

private def box27873_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_10_start.bind (run row27873Orientation.signs 30 0x3210213032102130321071b44351b05185b154b1b7812130321071b4b384b18484b1b78143512130321071b4b18484b154b1b7812130b18484b1a041))).map Grid.toRows)
private def box27873_10_gram0_run0 : Option (Grid 12) := box27873_10_gram0_run0Rows.map Grid.ofRows
private theorem box27873_10_gram0_run0_eq : (box27873_10_start.bind (run row27873Orientation.signs 30 0x3210213032102130321071b44351b05185b154b1b7812130321071b4b384b18484b1b78143512130321071b4b18484b154b1b7812130b18484b1a041)) = box27873_10_gram0_run0 := by decide +kernel

private theorem box27873_10_gram0_run : box27873_10_start.bind (run row27873Orientation.signs 30 0x3210213032102130321071b44351b05185b154b1b7812130321071b4b384b18484b1b78143512130321071b4b18484b154b1b7812130b18484b1a041) = box27873_10_gram0_run0 :=
  box27873_10_gram0_run0_eq

private def box27873_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_10_gram0_run0 0 0 3 4 (136965549480308) false).map Grid.toRows)
private def box27873_10_gram0_left : Option (Grid 12) := box27873_10_gram0_leftRows.map Grid.ofRows
private theorem box27873_10_gram0_left_eq : splitChild? row27873Orientation.signs box27873_10_gram0_run0 0 0 3 4 (136965549480308) false = box27873_10_gram0_left := by decide +kernel

private def box27873_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_10_gram0_run0 0 0 3 4 (136965549480308) true).map Grid.toRows)
private def box27873_10_gram0_right : Option (Grid 12) := box27873_10_gram0_rightRows.map Grid.ofRows
private theorem box27873_10_gram0_right_eq : splitChild? row27873Orientation.signs box27873_10_gram0_run0 0 0 3 4 (136965549480308) true = box27873_10_gram0_right := by decide +kernel

private def box27873_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_10_gram0_left.bind (run row27873Orientation.signs 5 0x5043b3415341b0415431))).map Grid.toRows)
private def box27873_10_gram1_run0 : Option (Grid 12) := box27873_10_gram1_run0Rows.map Grid.ofRows
private theorem box27873_10_gram1_run0_eq : (box27873_10_gram0_left.bind (run row27873Orientation.signs 5 0x5043b3415341b0415431)) = box27873_10_gram1_run0 := by decide +kernel

private theorem box27873_10_gram1_run : box27873_10_gram0_left.bind (run row27873Orientation.signs 5 0x5043b3415341b0415431) = box27873_10_gram1_run0 :=
  box27873_10_gram1_run0_eq

private def box27873_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_10_gram1_run0 0 0 1 7 (-83509731776027) false).map Grid.toRows)
private def box27873_10_gram1_left : Option (Grid 12) := box27873_10_gram1_leftRows.map Grid.ofRows
private theorem box27873_10_gram1_left_eq : splitChild? row27873Orientation.signs box27873_10_gram1_run0 0 0 1 7 (-83509731776027) false = box27873_10_gram1_left := by decide +kernel

private def box27873_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_10_gram1_run0 0 0 1 7 (-83509731776027) true).map Grid.toRows)
private def box27873_10_gram1_right : Option (Grid 12) := box27873_10_gram1_rightRows.map Grid.ofRows
private theorem box27873_10_gram1_right_eq : splitChild? row27873Orientation.signs box27873_10_gram1_run0 0 0 1 7 (-83509731776027) true = box27873_10_gram1_right := by decide +kernel

private def box27873_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_10_gram1_left.bind (run row27873Orientation.signs 1 0x8271))).map Grid.toRows)
private def box27873_10_gram2_run0 : Option (Grid 12) := box27873_10_gram2_run0Rows.map Grid.ofRows
private theorem box27873_10_gram2_run0_eq : (box27873_10_gram1_left.bind (run row27873Orientation.signs 1 0x8271)) = box27873_10_gram2_run0 := by decide +kernel

private theorem box27873_10_gram2_run : box27873_10_gram1_left.bind (run row27873Orientation.signs 1 0x8271) = box27873_10_gram2_run0 :=
  box27873_10_gram2_run0_eq

private def box27873_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_10_gram2_run0 0 0 3 4 (102686000710574) false).map Grid.toRows)
private def box27873_10_gram2_left : Option (Grid 12) := box27873_10_gram2_leftRows.map Grid.ofRows
private theorem box27873_10_gram2_left_eq : splitChild? row27873Orientation.signs box27873_10_gram2_run0 0 0 3 4 (102686000710574) false = box27873_10_gram2_left := by decide +kernel

private def box27873_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_10_gram2_run0 0 0 3 4 (102686000710574) true).map Grid.toRows)
private def box27873_10_gram2_right : Option (Grid 12) := box27873_10_gram2_rightRows.map Grid.ofRows
private theorem box27873_10_gram2_right_eq : splitChild? row27873Orientation.signs box27873_10_gram2_run0 0 0 3 4 (102686000710574) true = box27873_10_gram2_right := by decide +kernel

private def box27873_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_10_gram2_left.bind (run row27873Orientation.signs 32 0x9051913090a4a062a2312150521052a660b4a394a1946084a253a5439143b043804350314031528786b564b5439585b4b394a394b65491537541b34153415431))).map Grid.toRows)
private def box27873_10_gram3_run0 : Option (Grid 12) := box27873_10_gram3_run0Rows.map Grid.ofRows
private theorem box27873_10_gram3_run0_eq : (box27873_10_gram2_left.bind (run row27873Orientation.signs 32 0x9051913090a4a062a2312150521052a660b4a394a1946084a253a5439143b043804350314031528786b564b5439585b4b394a394b65491537541b34153415431)) = box27873_10_gram3_run0 := by decide +kernel

private theorem box27873_10_gram3_run : box27873_10_gram2_left.bind (run row27873Orientation.signs 32 0x9051913090a4a062a2312150521052a660b4a394a1946084a253a5439143b043804350314031528786b564b5439585b4b394a394b65491537541b34153415431) = box27873_10_gram3_run0 :=
  box27873_10_gram3_run0_eq

def box27873_10_gram3 : Tree 12 := .close 32 0x9051913090a4a062a2312150521052a660b4a394a1946084a253a5439143b043804350314031528786b564b5439585b4b394a394b65491537541b34153415431
private theorem box27873_10_gram3_checked : box27873_10_gram3.checkToFrom row27873Orientation.signs (fun _ => false) box27873_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box27873_10_gram3_run (by decide +kernel)

private theorem box27873_10_gram4_run : box27873_10_gram2_right.bind (run row27873Orientation.signs 0 0x0) = box27873_10_gram2_right :=
  run_from_zero row27873Orientation.signs 0 box27873_10_gram2_right

private def box27873_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_10_gram2_right 0 0 1 7 (-107200633190138) false).map Grid.toRows)
private def box27873_10_gram4_left : Option (Grid 12) := box27873_10_gram4_leftRows.map Grid.ofRows
private theorem box27873_10_gram4_left_eq : splitChild? row27873Orientation.signs box27873_10_gram2_right 0 0 1 7 (-107200633190138) false = box27873_10_gram4_left := by decide +kernel

private def box27873_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_10_gram2_right 0 0 1 7 (-107200633190138) true).map Grid.toRows)
private def box27873_10_gram4_right : Option (Grid 12) := box27873_10_gram4_rightRows.map Grid.ofRows
private theorem box27873_10_gram4_right_eq : splitChild? row27873Orientation.signs box27873_10_gram2_right 0 0 1 7 (-107200633190138) true = box27873_10_gram4_right := by decide +kernel

private def box27873_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_10_gram4_left.bind (run row27873Orientation.signs 5 0x21303271734150317184))).map Grid.toRows)
private def box27873_10_gram5_run0 : Option (Grid 12) := box27873_10_gram5_run0Rows.map Grid.ofRows
private theorem box27873_10_gram5_run0_eq : (box27873_10_gram4_left.bind (run row27873Orientation.signs 5 0x21303271734150317184)) = box27873_10_gram5_run0 := by decide +kernel

private theorem box27873_10_gram5_run : box27873_10_gram4_left.bind (run row27873Orientation.signs 5 0x21303271734150317184) = box27873_10_gram5_run0 :=
  box27873_10_gram5_run0_eq

private def box27873_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_10_gram5_run0 0 0 3 4 (119825775095441) false).map Grid.toRows)
private def box27873_10_gram5_left : Option (Grid 12) := box27873_10_gram5_leftRows.map Grid.ofRows
private theorem box27873_10_gram5_left_eq : splitChild? row27873Orientation.signs box27873_10_gram5_run0 0 0 3 4 (119825775095441) false = box27873_10_gram5_left := by decide +kernel

private def box27873_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_10_gram5_run0 0 0 3 4 (119825775095441) true).map Grid.toRows)
private def box27873_10_gram5_right : Option (Grid 12) := box27873_10_gram5_rightRows.map Grid.ofRows
private theorem box27873_10_gram5_right_eq : splitChild? row27873Orientation.signs box27873_10_gram5_run0 0 0 3 4 (119825775095441) true = box27873_10_gram5_right := by decide +kernel

private def box27873_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_10_gram5_left.bind (run row27873Orientation.signs 13 0xa06260a1a231a03121303210a394a19421739143327173413210))).map Grid.toRows)
private def box27873_10_gram6_run0 : Option (Grid 12) := box27873_10_gram6_run0Rows.map Grid.ofRows
private theorem box27873_10_gram6_run0_eq : (box27873_10_gram5_left.bind (run row27873Orientation.signs 13 0xa06260a1a231a03121303210a394a19421739143327173413210)) = box27873_10_gram6_run0 := by decide +kernel

private theorem box27873_10_gram6_run : box27873_10_gram5_left.bind (run row27873Orientation.signs 13 0xa06260a1a231a03121303210a394a19421739143327173413210) = box27873_10_gram6_run0 :=
  box27873_10_gram6_run0_eq

def box27873_10_gram6 : Tree 12 := .close 13 0xa06260a1a231a03121303210a394a19421739143327173413210
private theorem box27873_10_gram6_checked : box27873_10_gram6.checkToFrom row27873Orientation.signs (fun _ => false) box27873_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box27873_10_gram6_run (by decide +kernel)

private def box27873_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_10_gram5_right.bind (run row27873Orientation.signs 14 0xa06560a2a531a231a03121303210a394a19421739143327173413210))).map Grid.toRows)
private def box27873_10_gram7_run0 : Option (Grid 12) := box27873_10_gram7_run0Rows.map Grid.ofRows
private theorem box27873_10_gram7_run0_eq : (box27873_10_gram5_right.bind (run row27873Orientation.signs 14 0xa06560a2a531a231a03121303210a394a19421739143327173413210)) = box27873_10_gram7_run0 := by decide +kernel

private theorem box27873_10_gram7_run : box27873_10_gram5_right.bind (run row27873Orientation.signs 14 0xa06560a2a531a231a03121303210a394a19421739143327173413210) = box27873_10_gram7_run0 :=
  box27873_10_gram7_run0_eq

def box27873_10_gram7 : Tree 12 := .close 14 0xa06560a2a531a231a03121303210a394a19421739143327173413210
private theorem box27873_10_gram7_checked : box27873_10_gram7.checkToFrom row27873Orientation.signs (fun _ => false) box27873_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box27873_10_gram7_run (by decide +kernel)

def box27873_10_gram5 : Tree 12 := .split 5 0x21303271734150317184 3 4 (119825775095441) box27873_10_gram6 box27873_10_gram7
private theorem box27873_10_gram5_checked : box27873_10_gram5.checkToFrom row27873Orientation.signs (fun _ => false) box27873_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box27873_10_gram5_run box27873_10_gram5_left_eq box27873_10_gram5_right_eq box27873_10_gram6_checked box27873_10_gram7_checked

private theorem box27873_10_gram8_run : box27873_10_gram4_right.bind (run row27873Orientation.signs 0 0x0) = box27873_10_gram4_right :=
  run_from_zero row27873Orientation.signs 0 box27873_10_gram4_right

private def box27873_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_10_gram4_right 0 0 3 4 (119825775095441) false).map Grid.toRows)
private def box27873_10_gram8_left : Option (Grid 12) := box27873_10_gram8_leftRows.map Grid.ofRows
private theorem box27873_10_gram8_left_eq : splitChild? row27873Orientation.signs box27873_10_gram4_right 0 0 3 4 (119825775095441) false = box27873_10_gram8_left := by decide +kernel

private def box27873_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_10_gram4_right 0 0 3 4 (119825775095441) true).map Grid.toRows)
private def box27873_10_gram8_right : Option (Grid 12) := box27873_10_gram8_rightRows.map Grid.ofRows
private theorem box27873_10_gram8_right_eq : splitChild? row27873Orientation.signs box27873_10_gram4_right 0 0 3 4 (119825775095441) true = box27873_10_gram8_right := by decide +kernel

private def box27873_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_10_gram8_left.bind (run row27873Orientation.signs 30 0xa0626052a23152a0213052a632a5a253a062503152a6a253321052a6a25352a6a54360a1a531a231a394a194a0942173914390437341534154314031))).map Grid.toRows)
private def box27873_10_gram9_run0 : Option (Grid 12) := box27873_10_gram9_run0Rows.map Grid.ofRows
private theorem box27873_10_gram9_run0_eq : (box27873_10_gram8_left.bind (run row27873Orientation.signs 30 0xa0626052a23152a0213052a632a5a253a062503152a6a253321052a6a25352a6a54360a1a531a231a394a194a0942173914390437341534154314031)) = box27873_10_gram9_run0 := by decide +kernel

private theorem box27873_10_gram9_run : box27873_10_gram8_left.bind (run row27873Orientation.signs 30 0xa0626052a23152a0213052a632a5a253a062503152a6a253321052a6a25352a6a54360a1a531a231a394a194a0942173914390437341534154314031) = box27873_10_gram9_run0 :=
  box27873_10_gram9_run0_eq

def box27873_10_gram9 : Tree 12 := .close 30 0xa0626052a23152a0213052a632a5a253a062503152a6a253321052a6a25352a6a54360a1a531a231a394a194a0942173914390437341534154314031
private theorem box27873_10_gram9_checked : box27873_10_gram9.checkToFrom row27873Orientation.signs (fun _ => false) box27873_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box27873_10_gram9_run (by decide +kernel)

private def box27873_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_10_gram8_right.bind (run row27873Orientation.signs 5 0x60a1a031a394a1949143))).map Grid.toRows)
private def box27873_10_gram10_run0 : Option (Grid 12) := box27873_10_gram10_run0Rows.map Grid.ofRows
private theorem box27873_10_gram10_run0_eq : (box27873_10_gram8_right.bind (run row27873Orientation.signs 5 0x60a1a031a394a1949143)) = box27873_10_gram10_run0 := by decide +kernel

private theorem box27873_10_gram10_run : box27873_10_gram8_right.bind (run row27873Orientation.signs 5 0x60a1a031a394a1949143) = box27873_10_gram10_run0 :=
  box27873_10_gram10_run0_eq

private def box27873_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_10_gram10_run0 0 0 1 7 (-95355182483083) false).map Grid.toRows)
private def box27873_10_gram10_left : Option (Grid 12) := box27873_10_gram10_leftRows.map Grid.ofRows
private theorem box27873_10_gram10_left_eq : splitChild? row27873Orientation.signs box27873_10_gram10_run0 0 0 1 7 (-95355182483083) false = box27873_10_gram10_left := by decide +kernel

private def box27873_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_10_gram10_run0 0 0 1 7 (-95355182483083) true).map Grid.toRows)
private def box27873_10_gram10_right : Option (Grid 12) := box27873_10_gram10_rightRows.map Grid.ofRows
private theorem box27873_10_gram10_right_eq : splitChild? row27873Orientation.signs box27873_10_gram10_run0 0 0 1 7 (-95355182483083) true = box27873_10_gram10_right := by decide +kernel

private def box27873_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_10_gram10_left.bind (run row27873Orientation.signs 14 0xa741a721a1302130a3103210a06232a1a23121303210217332717341))).map Grid.toRows)
private def box27873_10_gram11_run0 : Option (Grid 12) := box27873_10_gram11_run0Rows.map Grid.ofRows
private theorem box27873_10_gram11_run0_eq : (box27873_10_gram10_left.bind (run row27873Orientation.signs 14 0xa741a721a1302130a3103210a06232a1a23121303210217332717341)) = box27873_10_gram11_run0 := by decide +kernel

private theorem box27873_10_gram11_run : box27873_10_gram10_left.bind (run row27873Orientation.signs 14 0xa741a721a1302130a3103210a06232a1a23121303210217332717341) = box27873_10_gram11_run0 :=
  box27873_10_gram11_run0_eq

def box27873_10_gram11 : Tree 12 := .close 14 0xa741a721a1302130a3103210a06232a1a23121303210217332717341
private theorem box27873_10_gram11_checked : box27873_10_gram11.checkToFrom row27873Orientation.signs (fun _ => false) box27873_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box27873_10_gram11_run (by decide +kernel)

private def box27873_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_10_gram10_right.bind (run row27873Orientation.signs 2 0x21737341))).map Grid.toRows)
private def box27873_10_gram12_run0 : Option (Grid 12) := box27873_10_gram12_run0Rows.map Grid.ofRows
private theorem box27873_10_gram12_run0_eq : (box27873_10_gram10_right.bind (run row27873Orientation.signs 2 0x21737341)) = box27873_10_gram12_run0 := by decide +kernel

private theorem box27873_10_gram12_run : box27873_10_gram10_right.bind (run row27873Orientation.signs 2 0x21737341) = box27873_10_gram12_run0 :=
  box27873_10_gram12_run0_eq

private def box27873_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_10_gram12_run0 0 0 3 4 (128395662287874) false).map Grid.toRows)
private def box27873_10_gram12_left : Option (Grid 12) := box27873_10_gram12_leftRows.map Grid.ofRows
private theorem box27873_10_gram12_left_eq : splitChild? row27873Orientation.signs box27873_10_gram12_run0 0 0 3 4 (128395662287874) false = box27873_10_gram12_left := by decide +kernel

private def box27873_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_10_gram12_run0 0 0 3 4 (128395662287874) true).map Grid.toRows)
private def box27873_10_gram12_right : Option (Grid 12) := box27873_10_gram12_rightRows.map Grid.ofRows
private theorem box27873_10_gram12_right_eq : splitChild? row27873Orientation.signs box27873_10_gram12_run0 0 0 3 4 (128395662287874) true = box27873_10_gram12_right := by decide +kernel

private def box27873_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_10_gram12_left.bind (run row27873Orientation.signs 7 0xa06260a1a231a031a394a1949143))).map Grid.toRows)
private def box27873_10_gram13_run0 : Option (Grid 12) := box27873_10_gram13_run0Rows.map Grid.ofRows
private theorem box27873_10_gram13_run0_eq : (box27873_10_gram12_left.bind (run row27873Orientation.signs 7 0xa06260a1a231a031a394a1949143)) = box27873_10_gram13_run0 := by decide +kernel

private theorem box27873_10_gram13_run : box27873_10_gram12_left.bind (run row27873Orientation.signs 7 0xa06260a1a231a031a394a1949143) = box27873_10_gram13_run0 :=
  box27873_10_gram13_run0_eq

def box27873_10_gram13 : Tree 12 := .close 7 0xa06260a1a231a031a394a1949143
private theorem box27873_10_gram13_checked : box27873_10_gram13.checkToFrom row27873Orientation.signs (fun _ => false) box27873_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box27873_10_gram13_run (by decide +kernel)

private def box27873_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_10_gram12_right.bind (run row27873Orientation.signs 12 0xa06260a1a231a394a194a094217391439043734140313210))).map Grid.toRows)
private def box27873_10_gram14_run0 : Option (Grid 12) := box27873_10_gram14_run0Rows.map Grid.ofRows
private theorem box27873_10_gram14_run0_eq : (box27873_10_gram12_right.bind (run row27873Orientation.signs 12 0xa06260a1a231a394a194a094217391439043734140313210)) = box27873_10_gram14_run0 := by decide +kernel

private theorem box27873_10_gram14_run : box27873_10_gram12_right.bind (run row27873Orientation.signs 12 0xa06260a1a231a394a194a094217391439043734140313210) = box27873_10_gram14_run0 :=
  box27873_10_gram14_run0_eq

def box27873_10_gram14 : Tree 12 := .close 12 0xa06260a1a231a394a194a094217391439043734140313210
private theorem box27873_10_gram14_checked : box27873_10_gram14.checkToFrom row27873Orientation.signs (fun _ => false) box27873_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box27873_10_gram14_run (by decide +kernel)

def box27873_10_gram12 : Tree 12 := .split 2 0x21737341 3 4 (128395662287874) box27873_10_gram13 box27873_10_gram14
private theorem box27873_10_gram12_checked : box27873_10_gram12.checkToFrom row27873Orientation.signs (fun _ => false) box27873_10_gram10_right = true :=
  Tree.checkToFrom_split_eq box27873_10_gram12_run box27873_10_gram12_left_eq box27873_10_gram12_right_eq box27873_10_gram13_checked box27873_10_gram14_checked

def box27873_10_gram10 : Tree 12 := .split 5 0x60a1a031a394a1949143 1 7 (-95355182483083) box27873_10_gram11 box27873_10_gram12
private theorem box27873_10_gram10_checked : box27873_10_gram10.checkToFrom row27873Orientation.signs (fun _ => false) box27873_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box27873_10_gram10_run box27873_10_gram10_left_eq box27873_10_gram10_right_eq box27873_10_gram11_checked box27873_10_gram12_checked

def box27873_10_gram8 : Tree 12 := .split 0 0x0 3 4 (119825775095441) box27873_10_gram9 box27873_10_gram10
private theorem box27873_10_gram8_checked : box27873_10_gram8.checkToFrom row27873Orientation.signs (fun _ => false) box27873_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box27873_10_gram8_run box27873_10_gram8_left_eq box27873_10_gram8_right_eq box27873_10_gram9_checked box27873_10_gram10_checked

def box27873_10_gram4 : Tree 12 := .split 0 0x0 1 7 (-107200633190138) box27873_10_gram5 box27873_10_gram8
private theorem box27873_10_gram4_checked : box27873_10_gram4.checkToFrom row27873Orientation.signs (fun _ => false) box27873_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box27873_10_gram4_run box27873_10_gram4_left_eq box27873_10_gram4_right_eq box27873_10_gram5_checked box27873_10_gram8_checked

def box27873_10_gram2 : Tree 12 := .split 1 0x8271 3 4 (102686000710574) box27873_10_gram3 box27873_10_gram4
private theorem box27873_10_gram2_checked : box27873_10_gram2.checkToFrom row27873Orientation.signs (fun _ => false) box27873_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box27873_10_gram2_run box27873_10_gram2_left_eq box27873_10_gram2_right_eq box27873_10_gram3_checked box27873_10_gram4_checked

private theorem box27873_10_gram15_run : box27873_10_gram1_right.bind (run row27873Orientation.signs 0 0x0) = box27873_10_gram1_right :=
  run_from_zero row27873Orientation.signs 0 box27873_10_gram1_right

private def box27873_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_10_gram1_right 0 0 3 4 (102686000710574) false).map Grid.toRows)
private def box27873_10_gram15_left : Option (Grid 12) := box27873_10_gram15_leftRows.map Grid.ofRows
private theorem box27873_10_gram15_left_eq : splitChild? row27873Orientation.signs box27873_10_gram1_right 0 0 3 4 (102686000710574) false = box27873_10_gram15_left := by decide +kernel

private def box27873_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_10_gram1_right 0 0 3 4 (102686000710574) true).map Grid.toRows)
private def box27873_10_gram15_right : Option (Grid 12) := box27873_10_gram15_rightRows.map Grid.ofRows
private theorem box27873_10_gram15_right_eq : splitChild? row27873Orientation.signs box27873_10_gram1_right 0 0 3 4 (102686000710574) true = box27873_10_gram15_right := by decide +kernel

private def box27873_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_10_gram15_left.bind (run row27873Orientation.signs 32 0xa062a231a031215052a660b4a194b654a2539153b4a952a664b5b06560b4b654a253ba43a5435210b4a964b5b394a394ba439143b043503140314395b394b34153415431))).map Grid.toRows)
private def box27873_10_gram16_run0 : Option (Grid 12) := box27873_10_gram16_run0Rows.map Grid.ofRows
private theorem box27873_10_gram16_run0_eq : (box27873_10_gram15_left.bind (run row27873Orientation.signs 32 0xa062a231a031215052a660b4a194b654a2539153b4a952a664b5b06560b4b654a253ba43a5435210b4a964b5b394a394ba439143b043503140314395b394b34153415431)) = box27873_10_gram16_run0 := by decide +kernel

private def box27873_10_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_10_gram16_run0.bind (run row27873Orientation.signs 2 0xa062a231))).map Grid.toRows)
private def box27873_10_gram16_run32 : Option (Grid 12) := box27873_10_gram16_run32Rows.map Grid.ofRows
private theorem box27873_10_gram16_run32_eq : (box27873_10_gram16_run0.bind (run row27873Orientation.signs 2 0xa062a231)) = box27873_10_gram16_run32 := by decide +kernel

private theorem box27873_10_gram16_run : box27873_10_gram15_left.bind (run row27873Orientation.signs 34 0xa062a231a031215052a660b4a194b654a2539153b4a952a664b5b06560b4b654a253ba43a5435210b4a964b5b394a394ba439143b043503140314395b394b34153415431) = box27873_10_gram16_run32 :=
  run_from_eq row27873Orientation.signs 32 2 0xa062a231a031215052a660b4a194b654a2539153b4a952a664b5b06560b4b654a253ba43a5435210b4a964b5b394a394ba439143b043503140314395b394b34153415431 box27873_10_gram16_run0_eq (box27873_10_gram16_run32_eq)

def box27873_10_gram16 : Tree 12 := .close 34 0xa062a231a031215052a660b4a194b654a2539153b4a952a664b5b06560b4b654a253ba43a5435210b4a964b5b394a394ba439143b043503140314395b394b34153415431
private theorem box27873_10_gram16_checked : box27873_10_gram16.checkToFrom row27873Orientation.signs (fun _ => false) box27873_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box27873_10_gram16_run (by decide +kernel)

private def box27873_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_10_gram15_right.bind (run row27873Orientation.signs 4 0xa3949143b0434031))).map Grid.toRows)
private def box27873_10_gram17_run0 : Option (Grid 12) := box27873_10_gram17_run0Rows.map Grid.ofRows
private theorem box27873_10_gram17_run0_eq : (box27873_10_gram15_right.bind (run row27873Orientation.signs 4 0xa3949143b0434031)) = box27873_10_gram17_run0 := by decide +kernel

private theorem box27873_10_gram17_run : box27873_10_gram15_right.bind (run row27873Orientation.signs 4 0xa3949143b0434031) = box27873_10_gram17_run0 :=
  box27873_10_gram17_run0_eq

private def box27873_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_10_gram17_run0 0 0 1 7 (-59818830361916) false).map Grid.toRows)
private def box27873_10_gram17_left : Option (Grid 12) := box27873_10_gram17_leftRows.map Grid.ofRows
private theorem box27873_10_gram17_left_eq : splitChild? row27873Orientation.signs box27873_10_gram17_run0 0 0 1 7 (-59818830361916) false = box27873_10_gram17_left := by decide +kernel

private def box27873_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_10_gram17_run0 0 0 1 7 (-59818830361916) true).map Grid.toRows)
private def box27873_10_gram17_right : Option (Grid 12) := box27873_10_gram17_rightRows.map Grid.ofRows
private theorem box27873_10_gram17_right_eq : splitChild? row27873Orientation.signs box27873_10_gram17_run0 0 0 1 7 (-59818830361916) true = box27873_10_gram17_right := by decide +kernel

private theorem box27873_10_gram18_run : box27873_10_gram17_left.bind (run row27873Orientation.signs 0 0x0) = box27873_10_gram17_left :=
  run_from_zero row27873Orientation.signs 0 box27873_10_gram17_left

private def box27873_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_10_gram17_left 0 0 3 4 (119825775095441) false).map Grid.toRows)
private def box27873_10_gram18_left : Option (Grid 12) := box27873_10_gram18_leftRows.map Grid.ofRows
private theorem box27873_10_gram18_left_eq : splitChild? row27873Orientation.signs box27873_10_gram17_left 0 0 3 4 (119825775095441) false = box27873_10_gram18_left := by decide +kernel

private def box27873_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_10_gram17_left 0 0 3 4 (119825775095441) true).map Grid.toRows)
private def box27873_10_gram18_right : Option (Grid 12) := box27873_10_gram18_rightRows.map Grid.ofRows
private theorem box27873_10_gram18_right_eq : splitChild? row27873Orientation.signs box27873_10_gram17_left 0 0 3 4 (119825775095441) true = box27873_10_gram18_right := by decide +kernel

private def box27873_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_10_gram18_left.bind (run row27873Orientation.signs 29 0xa0626052a23152a0213052a632a5a253503152a6a25352a6a25352a6a25352a6a543a072a741a531a231a031a394a19491435341704154314031))).map Grid.toRows)
private def box27873_10_gram19_run0 : Option (Grid 12) := box27873_10_gram19_run0Rows.map Grid.ofRows
private theorem box27873_10_gram19_run0_eq : (box27873_10_gram18_left.bind (run row27873Orientation.signs 29 0xa0626052a23152a0213052a632a5a253503152a6a25352a6a25352a6a25352a6a543a072a741a531a231a031a394a19491435341704154314031)) = box27873_10_gram19_run0 := by decide +kernel

private theorem box27873_10_gram19_run : box27873_10_gram18_left.bind (run row27873Orientation.signs 29 0xa0626052a23152a0213052a632a5a253503152a6a25352a6a25352a6a25352a6a543a072a741a531a231a031a394a19491435341704154314031) = box27873_10_gram19_run0 :=
  box27873_10_gram19_run0_eq

def box27873_10_gram19 : Tree 12 := .close 29 0xa0626052a23152a0213052a632a5a253503152a6a25352a6a25352a6a25352a6a543a072a741a531a231a031a394a19491435341704154314031
private theorem box27873_10_gram19_checked : box27873_10_gram19.checkToFrom row27873Orientation.signs (fun _ => false) box27873_10_gram18_left = true :=
  Tree.checkToFrom_close_eq box27873_10_gram19_run (by decide +kernel)

private def box27873_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_10_gram18_right.bind (run row27873Orientation.signs 10 0xa0727091a741a231a031a394a194914370414031))).map Grid.toRows)
private def box27873_10_gram20_run0 : Option (Grid 12) := box27873_10_gram20_run0Rows.map Grid.ofRows
private theorem box27873_10_gram20_run0_eq : (box27873_10_gram18_right.bind (run row27873Orientation.signs 10 0xa0727091a741a231a031a394a194914370414031)) = box27873_10_gram20_run0 := by decide +kernel

private theorem box27873_10_gram20_run : box27873_10_gram18_right.bind (run row27873Orientation.signs 10 0xa0727091a741a231a031a394a194914370414031) = box27873_10_gram20_run0 :=
  box27873_10_gram20_run0_eq

def box27873_10_gram20 : Tree 12 := .close 10 0xa0727091a741a231a031a394a194914370414031
private theorem box27873_10_gram20_checked : box27873_10_gram20.checkToFrom row27873Orientation.signs (fun _ => false) box27873_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box27873_10_gram20_run (by decide +kernel)

def box27873_10_gram18 : Tree 12 := .split 0 0x0 3 4 (119825775095441) box27873_10_gram19 box27873_10_gram20
private theorem box27873_10_gram18_checked : box27873_10_gram18.checkToFrom row27873Orientation.signs (fun _ => false) box27873_10_gram17_left = true :=
  Tree.checkToFrom_split_eq box27873_10_gram18_run box27873_10_gram18_left_eq box27873_10_gram18_right_eq box27873_10_gram19_checked box27873_10_gram20_checked

private def box27873_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_10_gram17_right.bind (run row27873Orientation.signs 15 0x9051913090a4a0727051a741a23175b471b470b4a1949174b471b7417541))).map Grid.toRows)
private def box27873_10_gram21_run0 : Option (Grid 12) := box27873_10_gram21_run0Rows.map Grid.ofRows
private theorem box27873_10_gram21_run0_eq : (box27873_10_gram17_right.bind (run row27873Orientation.signs 15 0x9051913090a4a0727051a741a23175b471b470b4a1949174b471b7417541)) = box27873_10_gram21_run0 := by decide +kernel

private theorem box27873_10_gram21_run : box27873_10_gram17_right.bind (run row27873Orientation.signs 15 0x9051913090a4a0727051a741a23175b471b470b4a1949174b471b7417541) = box27873_10_gram21_run0 :=
  box27873_10_gram21_run0_eq

def box27873_10_gram21 : Tree 12 := .close 15 0x9051913090a4a0727051a741a23175b471b470b4a1949174b471b7417541
private theorem box27873_10_gram21_checked : box27873_10_gram21.checkToFrom row27873Orientation.signs (fun _ => false) box27873_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box27873_10_gram21_run (by decide +kernel)

def box27873_10_gram17 : Tree 12 := .split 4 0xa3949143b0434031 1 7 (-59818830361916) box27873_10_gram18 box27873_10_gram21
private theorem box27873_10_gram17_checked : box27873_10_gram17.checkToFrom row27873Orientation.signs (fun _ => false) box27873_10_gram15_right = true :=
  Tree.checkToFrom_split_eq box27873_10_gram17_run box27873_10_gram17_left_eq box27873_10_gram17_right_eq box27873_10_gram18_checked box27873_10_gram21_checked

def box27873_10_gram15 : Tree 12 := .split 0 0x0 3 4 (102686000710574) box27873_10_gram16 box27873_10_gram17
private theorem box27873_10_gram15_checked : box27873_10_gram15.checkToFrom row27873Orientation.signs (fun _ => false) box27873_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box27873_10_gram15_run box27873_10_gram15_left_eq box27873_10_gram15_right_eq box27873_10_gram16_checked box27873_10_gram17_checked

def box27873_10_gram1 : Tree 12 := .split 5 0x5043b3415341b0415431 1 7 (-83509731776027) box27873_10_gram2 box27873_10_gram15
private theorem box27873_10_gram1_checked : box27873_10_gram1.checkToFrom row27873Orientation.signs (fun _ => false) box27873_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27873_10_gram1_run box27873_10_gram1_left_eq box27873_10_gram1_right_eq box27873_10_gram2_checked box27873_10_gram15_checked

private theorem box27873_10_gram22_run : box27873_10_gram0_right.bind (run row27873Orientation.signs 0 0x0) = box27873_10_gram0_right :=
  run_from_zero row27873Orientation.signs 0 box27873_10_gram0_right

private def box27873_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_10_gram0_right 0 0 1 7 (-83509731776027) false).map Grid.toRows)
private def box27873_10_gram22_left : Option (Grid 12) := box27873_10_gram22_leftRows.map Grid.ofRows
private theorem box27873_10_gram22_left_eq : splitChild? row27873Orientation.signs box27873_10_gram0_right 0 0 1 7 (-83509731776027) false = box27873_10_gram22_left := by decide +kernel

private def box27873_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_10_gram0_right 0 0 1 7 (-83509731776027) true).map Grid.toRows)
private def box27873_10_gram22_right : Option (Grid 12) := box27873_10_gram22_rightRows.map Grid.ofRows
private theorem box27873_10_gram22_right_eq : splitChild? row27873Orientation.signs box27873_10_gram0_right 0 0 1 7 (-83509731776027) true = box27873_10_gram22_right := by decide +kernel

private theorem box27873_10_gram23_run : box27873_10_gram22_left.bind (run row27873Orientation.signs 0 0x0) = box27873_10_gram22_left :=
  run_from_zero row27873Orientation.signs 0 box27873_10_gram22_left

private def box27873_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_10_gram22_left 0 0 3 4 (171245098250041) false).map Grid.toRows)
private def box27873_10_gram23_left : Option (Grid 12) := box27873_10_gram23_leftRows.map Grid.ofRows
private theorem box27873_10_gram23_left_eq : splitChild? row27873Orientation.signs box27873_10_gram22_left 0 0 3 4 (171245098250041) false = box27873_10_gram23_left := by decide +kernel

private def box27873_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_10_gram22_left 0 0 3 4 (171245098250041) true).map Grid.toRows)
private def box27873_10_gram23_right : Option (Grid 12) := box27873_10_gram23_rightRows.map Grid.ofRows
private theorem box27873_10_gram23_right_eq : splitChild? row27873Orientation.signs box27873_10_gram22_left 0 0 3 4 (171245098250041) true = box27873_10_gram23_right := by decide +kernel

private theorem box27873_10_gram24_run : box27873_10_gram23_left.bind (run row27873Orientation.signs 0 0x0) = box27873_10_gram23_left :=
  run_from_zero row27873Orientation.signs 0 box27873_10_gram23_left

private def box27873_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_10_gram23_left 0 0 1 7 (-107200633190138) false).map Grid.toRows)
private def box27873_10_gram24_left : Option (Grid 12) := box27873_10_gram24_leftRows.map Grid.ofRows
private theorem box27873_10_gram24_left_eq : splitChild? row27873Orientation.signs box27873_10_gram23_left 0 0 1 7 (-107200633190138) false = box27873_10_gram24_left := by decide +kernel

private def box27873_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_10_gram23_left 0 0 1 7 (-107200633190138) true).map Grid.toRows)
private def box27873_10_gram24_right : Option (Grid 12) := box27873_10_gram24_rightRows.map Grid.ofRows
private theorem box27873_10_gram24_right_eq : splitChild? row27873Orientation.signs box27873_10_gram23_left 0 0 1 7 (-107200633190138) true = box27873_10_gram24_right := by decide +kernel

private def box27873_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_10_gram24_left.bind (run row27873Orientation.signs 18 0x217332102173321021733210217373413210718421738471718432108174217332717341))).map Grid.toRows)
private def box27873_10_gram25_run0 : Option (Grid 12) := box27873_10_gram25_run0Rows.map Grid.ofRows
private theorem box27873_10_gram25_run0_eq : (box27873_10_gram24_left.bind (run row27873Orientation.signs 18 0x217332102173321021733210217373413210718421738471718432108174217332717341)) = box27873_10_gram25_run0 := by decide +kernel

private theorem box27873_10_gram25_run : box27873_10_gram24_left.bind (run row27873Orientation.signs 18 0x217332102173321021733210217373413210718421738471718432108174217332717341) = box27873_10_gram25_run0 :=
  box27873_10_gram25_run0_eq

private def box27873_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_10_gram25_run0 0 0 3 4 (154105323865174) false).map Grid.toRows)
private def box27873_10_gram25_left : Option (Grid 12) := box27873_10_gram25_leftRows.map Grid.ofRows
private theorem box27873_10_gram25_left_eq : splitChild? row27873Orientation.signs box27873_10_gram25_run0 0 0 3 4 (154105323865174) false = box27873_10_gram25_left := by decide +kernel

private def box27873_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_10_gram25_run0 0 0 3 4 (154105323865174) true).map Grid.toRows)
private def box27873_10_gram25_right : Option (Grid 12) := box27873_10_gram25_rightRows.map Grid.ofRows
private theorem box27873_10_gram25_right_eq : splitChild? row27873Orientation.signs box27873_10_gram25_run0 0 0 3 4 (154105323865174) true = box27873_10_gram25_right := by decide +kernel

private def box27873_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_10_gram25_left.bind (run row27873Orientation.signs 21 0xa06560a2a062a2316021213032a1a531a1942173914061403210a394a094217391439043504140313210))).map Grid.toRows)
private def box27873_10_gram26_run0 : Option (Grid 12) := box27873_10_gram26_run0Rows.map Grid.ofRows
private theorem box27873_10_gram26_run0_eq : (box27873_10_gram25_left.bind (run row27873Orientation.signs 21 0xa06560a2a062a2316021213032a1a531a1942173914061403210a394a094217391439043504140313210)) = box27873_10_gram26_run0 := by decide +kernel

private theorem box27873_10_gram26_run : box27873_10_gram25_left.bind (run row27873Orientation.signs 21 0xa06560a2a062a2316021213032a1a531a1942173914061403210a394a094217391439043504140313210) = box27873_10_gram26_run0 :=
  box27873_10_gram26_run0_eq

def box27873_10_gram26 : Tree 12 := .close 21 0xa06560a2a062a2316021213032a1a531a1942173914061403210a394a094217391439043504140313210
private theorem box27873_10_gram26_checked : box27873_10_gram26.checkToFrom row27873Orientation.signs (fun _ => false) box27873_10_gram25_left = true :=
  Tree.checkToFrom_close_eq box27873_10_gram26_run (by decide +kernel)

private def box27873_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_10_gram25_right.bind (run row27873Orientation.signs 32 0x409390737092907292a1928173417041a2312130321097a4a1947184928392732173a74332a19831843191403210a394a1948193217398439143904373414031))).map Grid.toRows)
private def box27873_10_gram27_run0 : Option (Grid 12) := box27873_10_gram27_run0Rows.map Grid.ofRows
private theorem box27873_10_gram27_run0_eq : (box27873_10_gram25_right.bind (run row27873Orientation.signs 32 0x409390737092907292a1928173417041a2312130321097a4a1947184928392732173a74332a19831843191403210a394a1948193217398439143904373414031)) = box27873_10_gram27_run0 := by decide +kernel

private theorem box27873_10_gram27_run : box27873_10_gram25_right.bind (run row27873Orientation.signs 32 0x409390737092907292a1928173417041a2312130321097a4a1947184928392732173a74332a19831843191403210a394a1948193217398439143904373414031) = box27873_10_gram27_run0 :=
  box27873_10_gram27_run0_eq

def box27873_10_gram27 : Tree 12 := .close 32 0x409390737092907292a1928173417041a2312130321097a4a1947184928392732173a74332a19831843191403210a394a1948193217398439143904373414031
private theorem box27873_10_gram27_checked : box27873_10_gram27.checkToFrom row27873Orientation.signs (fun _ => false) box27873_10_gram25_right = true :=
  Tree.checkToFrom_close_eq box27873_10_gram27_run (by decide +kernel)

def box27873_10_gram25 : Tree 12 := .split 18 0x217332102173321021733210217373413210718421738471718432108174217332717341 3 4 (154105323865174) box27873_10_gram26 box27873_10_gram27
private theorem box27873_10_gram25_checked : box27873_10_gram25.checkToFrom row27873Orientation.signs (fun _ => false) box27873_10_gram24_left = true :=
  Tree.checkToFrom_split_eq box27873_10_gram25_run box27873_10_gram25_left_eq box27873_10_gram25_right_eq box27873_10_gram26_checked box27873_10_gram27_checked

private theorem box27873_10_gram28_run : box27873_10_gram24_right.bind (run row27873Orientation.signs 0 0x0) = box27873_10_gram24_right :=
  run_from_zero row27873Orientation.signs 0 box27873_10_gram24_right

private def box27873_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_10_gram24_right 0 0 3 4 (154105323865174) false).map Grid.toRows)
private def box27873_10_gram28_left : Option (Grid 12) := box27873_10_gram28_leftRows.map Grid.ofRows
private theorem box27873_10_gram28_left_eq : splitChild? row27873Orientation.signs box27873_10_gram24_right 0 0 3 4 (154105323865174) false = box27873_10_gram28_left := by decide +kernel

private def box27873_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_10_gram24_right 0 0 3 4 (154105323865174) true).map Grid.toRows)
private def box27873_10_gram28_right : Option (Grid 12) := box27873_10_gram28_rightRows.map Grid.ofRows
private theorem box27873_10_gram28_right_eq : splitChild? row27873Orientation.signs box27873_10_gram24_right 0 0 3 4 (154105323865174) true = box27873_10_gram28_right := by decide +kernel

private def box27873_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_10_gram28_left.bind (run row27873Orientation.signs 10 0xa231a19470919140a394a0949143904373414031))).map Grid.toRows)
private def box27873_10_gram29_run0 : Option (Grid 12) := box27873_10_gram29_run0Rows.map Grid.ofRows
private theorem box27873_10_gram29_run0_eq : (box27873_10_gram28_left.bind (run row27873Orientation.signs 10 0xa231a19470919140a394a0949143904373414031)) = box27873_10_gram29_run0 := by decide +kernel

private theorem box27873_10_gram29_run : box27873_10_gram28_left.bind (run row27873Orientation.signs 10 0xa231a19470919140a394a0949143904373414031) = box27873_10_gram29_run0 :=
  box27873_10_gram29_run0_eq

private def box27873_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_10_gram29_run0 0 0 1 7 (-95355182483083) false).map Grid.toRows)
private def box27873_10_gram29_left : Option (Grid 12) := box27873_10_gram29_leftRows.map Grid.ofRows
private theorem box27873_10_gram29_left_eq : splitChild? row27873Orientation.signs box27873_10_gram29_run0 0 0 1 7 (-95355182483083) false = box27873_10_gram29_left := by decide +kernel

private def box27873_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_10_gram29_run0 0 0 1 7 (-95355182483083) true).map Grid.toRows)
private def box27873_10_gram29_right : Option (Grid 12) := box27873_10_gram29_rightRows.map Grid.ofRows
private theorem box27873_10_gram29_right_eq : splitChild? row27873Orientation.signs box27873_10_gram29_run0 0 0 1 7 (-95355182483083) true = box27873_10_gram29_right := by decide +kernel

private def box27873_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_10_gram29_left.bind (run row27873Orientation.signs 9 0x913090a4a072a273a2313270a74173417041))).map Grid.toRows)
private def box27873_10_gram30_run0 : Option (Grid 12) := box27873_10_gram30_run0Rows.map Grid.ofRows
private theorem box27873_10_gram30_run0_eq : (box27873_10_gram29_left.bind (run row27873Orientation.signs 9 0x913090a4a072a273a2313270a74173417041)) = box27873_10_gram30_run0 := by decide +kernel

private theorem box27873_10_gram30_run : box27873_10_gram29_left.bind (run row27873Orientation.signs 9 0x913090a4a072a273a2313270a74173417041) = box27873_10_gram30_run0 :=
  box27873_10_gram30_run0_eq

def box27873_10_gram30 : Tree 12 := .close 9 0x913090a4a072a273a2313270a74173417041
private theorem box27873_10_gram30_checked : box27873_10_gram30.checkToFrom row27873Orientation.signs (fun _ => false) box27873_10_gram29_left = true :=
  Tree.checkToFrom_close_eq box27873_10_gram30_run (by decide +kernel)

private def box27873_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_10_gram29_right.bind (run row27873Orientation.signs 5 0x90a440a3a072a7417031))).map Grid.toRows)
private def box27873_10_gram31_run0 : Option (Grid 12) := box27873_10_gram31_run0Rows.map Grid.ofRows
private theorem box27873_10_gram31_run0_eq : (box27873_10_gram29_right.bind (run row27873Orientation.signs 5 0x90a440a3a072a7417031)) = box27873_10_gram31_run0 := by decide +kernel

private theorem box27873_10_gram31_run : box27873_10_gram29_right.bind (run row27873Orientation.signs 5 0x90a440a3a072a7417031) = box27873_10_gram31_run0 :=
  box27873_10_gram31_run0_eq

def box27873_10_gram31 : Tree 12 := .close 5 0x90a440a3a072a7417031
private theorem box27873_10_gram31_checked : box27873_10_gram31.checkToFrom row27873Orientation.signs (fun _ => false) box27873_10_gram29_right = true :=
  Tree.checkToFrom_close_eq box27873_10_gram31_run (by decide +kernel)

def box27873_10_gram29 : Tree 12 := .split 10 0xa231a19470919140a394a0949143904373414031 1 7 (-95355182483083) box27873_10_gram30 box27873_10_gram31
private theorem box27873_10_gram29_checked : box27873_10_gram29.checkToFrom row27873Orientation.signs (fun _ => false) box27873_10_gram28_left = true :=
  Tree.checkToFrom_split_eq box27873_10_gram29_run box27873_10_gram29_left_eq box27873_10_gram29_right_eq box27873_10_gram30_checked box27873_10_gram31_checked

private def box27873_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_10_gram28_right.bind (run row27873Orientation.signs 12 0x913090a4a0727041a731a2317031a394a194914373414031))).map Grid.toRows)
private def box27873_10_gram32_run0 : Option (Grid 12) := box27873_10_gram32_run0Rows.map Grid.ofRows
private theorem box27873_10_gram32_run0_eq : (box27873_10_gram28_right.bind (run row27873Orientation.signs 12 0x913090a4a0727041a731a2317031a394a194914373414031)) = box27873_10_gram32_run0 := by decide +kernel

private theorem box27873_10_gram32_run : box27873_10_gram28_right.bind (run row27873Orientation.signs 12 0x913090a4a0727041a731a2317031a394a194914373414031) = box27873_10_gram32_run0 :=
  box27873_10_gram32_run0_eq

def box27873_10_gram32 : Tree 12 := .close 12 0x913090a4a0727041a731a2317031a394a194914373414031
private theorem box27873_10_gram32_checked : box27873_10_gram32.checkToFrom row27873Orientation.signs (fun _ => false) box27873_10_gram28_right = true :=
  Tree.checkToFrom_close_eq box27873_10_gram32_run (by decide +kernel)

def box27873_10_gram28 : Tree 12 := .split 0 0x0 3 4 (154105323865174) box27873_10_gram29 box27873_10_gram32
private theorem box27873_10_gram28_checked : box27873_10_gram28.checkToFrom row27873Orientation.signs (fun _ => false) box27873_10_gram24_right = true :=
  Tree.checkToFrom_split_eq box27873_10_gram28_run box27873_10_gram28_left_eq box27873_10_gram28_right_eq box27873_10_gram29_checked box27873_10_gram32_checked

def box27873_10_gram24 : Tree 12 := .split 0 0x0 1 7 (-107200633190138) box27873_10_gram25 box27873_10_gram28
private theorem box27873_10_gram24_checked : box27873_10_gram24.checkToFrom row27873Orientation.signs (fun _ => false) box27873_10_gram23_left = true :=
  Tree.checkToFrom_split_eq box27873_10_gram24_run box27873_10_gram24_left_eq box27873_10_gram24_right_eq box27873_10_gram25_checked box27873_10_gram28_checked

private def box27873_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_10_gram23_right.bind (run row27873Orientation.signs 1 0x4183))).map Grid.toRows)
private def box27873_10_gram33_run0 : Option (Grid 12) := box27873_10_gram33_run0Rows.map Grid.ofRows
private theorem box27873_10_gram33_run0_eq : (box27873_10_gram23_right.bind (run row27873Orientation.signs 1 0x4183)) = box27873_10_gram33_run0 := by decide +kernel

private theorem box27873_10_gram33_run : box27873_10_gram23_right.bind (run row27873Orientation.signs 1 0x4183) = box27873_10_gram33_run0 :=
  box27873_10_gram33_run0_eq

def box27873_10_gram33 : Tree 12 := .close 1 0x4183
private theorem box27873_10_gram33_checked : box27873_10_gram33.checkToFrom row27873Orientation.signs (fun _ => false) box27873_10_gram23_right = true :=
  Tree.checkToFrom_close_eq box27873_10_gram33_run (by decide +kernel)

def box27873_10_gram23 : Tree 12 := .split 0 0x0 3 4 (171245098250041) box27873_10_gram24 box27873_10_gram33
private theorem box27873_10_gram23_checked : box27873_10_gram23.checkToFrom row27873Orientation.signs (fun _ => false) box27873_10_gram22_left = true :=
  Tree.checkToFrom_split_eq box27873_10_gram23_run box27873_10_gram23_left_eq box27873_10_gram23_right_eq box27873_10_gram24_checked box27873_10_gram33_checked

private def box27873_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_10_gram22_right.bind (run row27873Orientation.signs 1 0x9174))).map Grid.toRows)
private def box27873_10_gram34_run0 : Option (Grid 12) := box27873_10_gram34_run0Rows.map Grid.ofRows
private theorem box27873_10_gram34_run0_eq : (box27873_10_gram22_right.bind (run row27873Orientation.signs 1 0x9174)) = box27873_10_gram34_run0 := by decide +kernel

private theorem box27873_10_gram34_run : box27873_10_gram22_right.bind (run row27873Orientation.signs 1 0x9174) = box27873_10_gram34_run0 :=
  box27873_10_gram34_run0_eq

private def box27873_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_10_gram34_run0 0 0 3 4 (171245098250041) false).map Grid.toRows)
private def box27873_10_gram34_left : Option (Grid 12) := box27873_10_gram34_leftRows.map Grid.ofRows
private theorem box27873_10_gram34_left_eq : splitChild? row27873Orientation.signs box27873_10_gram34_run0 0 0 3 4 (171245098250041) false = box27873_10_gram34_left := by decide +kernel

private def box27873_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_10_gram34_run0 0 0 3 4 (171245098250041) true).map Grid.toRows)
private def box27873_10_gram34_right : Option (Grid 12) := box27873_10_gram34_rightRows.map Grid.ofRows
private theorem box27873_10_gram34_right_eq : splitChild? row27873Orientation.signs box27873_10_gram34_run0 0 0 3 4 (171245098250041) true = box27873_10_gram34_right := by decide +kernel

private def box27873_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_10_gram34_left.bind (run row27873Orientation.signs 14 0x40a990a4a072709197a47094a741a2319031a394a194719491434031))).map Grid.toRows)
private def box27873_10_gram35_run0 : Option (Grid 12) := box27873_10_gram35_run0Rows.map Grid.ofRows
private theorem box27873_10_gram35_run0_eq : (box27873_10_gram34_left.bind (run row27873Orientation.signs 14 0x40a990a4a072709197a47094a741a2319031a394a194719491434031)) = box27873_10_gram35_run0 := by decide +kernel

private theorem box27873_10_gram35_run : box27873_10_gram34_left.bind (run row27873Orientation.signs 14 0x40a990a4a072709197a47094a741a2319031a394a194719491434031) = box27873_10_gram35_run0 :=
  box27873_10_gram35_run0_eq

def box27873_10_gram35 : Tree 12 := .close 14 0x40a990a4a072709197a47094a741a2319031a394a194719491434031
private theorem box27873_10_gram35_checked : box27873_10_gram35.checkToFrom row27873Orientation.signs (fun _ => false) box27873_10_gram34_left = true :=
  Tree.checkToFrom_close_eq box27873_10_gram35_run (by decide +kernel)

private def box27873_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_10_gram34_right.bind (run row27873Orientation.signs 1 0x4183))).map Grid.toRows)
private def box27873_10_gram36_run0 : Option (Grid 12) := box27873_10_gram36_run0Rows.map Grid.ofRows
private theorem box27873_10_gram36_run0_eq : (box27873_10_gram34_right.bind (run row27873Orientation.signs 1 0x4183)) = box27873_10_gram36_run0 := by decide +kernel

private theorem box27873_10_gram36_run : box27873_10_gram34_right.bind (run row27873Orientation.signs 1 0x4183) = box27873_10_gram36_run0 :=
  box27873_10_gram36_run0_eq

def box27873_10_gram36 : Tree 12 := .close 1 0x4183
private theorem box27873_10_gram36_checked : box27873_10_gram36.checkToFrom row27873Orientation.signs (fun _ => false) box27873_10_gram34_right = true :=
  Tree.checkToFrom_close_eq box27873_10_gram36_run (by decide +kernel)

def box27873_10_gram34 : Tree 12 := .split 1 0x9174 3 4 (171245098250041) box27873_10_gram35 box27873_10_gram36
private theorem box27873_10_gram34_checked : box27873_10_gram34.checkToFrom row27873Orientation.signs (fun _ => false) box27873_10_gram22_right = true :=
  Tree.checkToFrom_split_eq box27873_10_gram34_run box27873_10_gram34_left_eq box27873_10_gram34_right_eq box27873_10_gram35_checked box27873_10_gram36_checked

def box27873_10_gram22 : Tree 12 := .split 0 0x0 1 7 (-83509731776027) box27873_10_gram23 box27873_10_gram34
private theorem box27873_10_gram22_checked : box27873_10_gram22.checkToFrom row27873Orientation.signs (fun _ => false) box27873_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27873_10_gram22_run box27873_10_gram22_left_eq box27873_10_gram22_right_eq box27873_10_gram23_checked box27873_10_gram34_checked

def box27873_10_gram0 : Tree 12 := .split 30 0x3210213032102130321071b44351b05185b154b1b7812130321071b4b384b18484b1b78143512130321071b4b18484b154b1b7812130b18484b1a041 3 4 (136965549480308) box27873_10_gram1 box27873_10_gram22
private theorem box27873_10_gram0_checked : box27873_10_gram0.checkToFrom row27873Orientation.signs (fun _ => false) box27873_10_start = true :=
  Tree.checkToFrom_split_eq box27873_10_gram0_run box27873_10_gram0_left_eq box27873_10_gram0_right_eq box27873_10_gram1_checked box27873_10_gram22_checked

def box27873_10 : CoherenceTree 12 := .box box27873_10_gram0

theorem box27873_10_checked : box27873_10.withAngles row27873Pattern row27873Orientation.signs row27873Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27873Pattern) (s := row27873Orientation.signs) (cuts := row27873Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27873_10_gram0)
    box27873_10_start_eq box27873_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
