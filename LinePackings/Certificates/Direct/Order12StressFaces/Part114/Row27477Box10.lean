module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27477Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27477Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27477 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27477_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27477Pattern row27477Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box27477_10_start : Option (Grid 12) := box27477_10_startRows.map Grid.ofRows
private theorem box27477_10_start_eq : (some (angleStart row27477Pattern row27477Cuts (207482242207841, 207851678114774))) = box27477_10_start := by decide +kernel

private def box27477_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_10_start.bind (run row27477Orientation.signs 9 0x216565216021502132102165652121656521))).map Grid.toRows)
private def box27477_10_gram0_run0 : Option (Grid 12) := box27477_10_gram0_run0Rows.map Grid.ofRows
private theorem box27477_10_gram0_run0_eq : (box27477_10_start.bind (run row27477Orientation.signs 9 0x216565216021502132102165652121656521)) = box27477_10_gram0_run0 := by decide +kernel

private theorem box27477_10_gram0_run : box27477_10_start.bind (run row27477Orientation.signs 9 0x216565216021502132102165652121656521) = box27477_10_gram0_run0 :=
  box27477_10_gram0_run0_eq

private def box27477_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_10_gram0_run0 0 0 1 7 (-116517989087227) false).map Grid.toRows)
private def box27477_10_gram0_left : Option (Grid 12) := box27477_10_gram0_leftRows.map Grid.ofRows
private theorem box27477_10_gram0_left_eq : splitChild? row27477Orientation.signs box27477_10_gram0_run0 0 0 1 7 (-116517989087227) false = box27477_10_gram0_left := by decide +kernel

private def box27477_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_10_gram0_run0 0 0 1 7 (-116517989087227) true).map Grid.toRows)
private def box27477_10_gram0_right : Option (Grid 12) := box27477_10_gram0_rightRows.map Grid.ofRows
private theorem box27477_10_gram0_right_eq : splitChild? row27477Orientation.signs box27477_10_gram0_run0 0 0 1 7 (-116517989087227) true = box27477_10_gram0_right := by decide +kernel

private def box27477_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_10_gram0_left.bind (run row27477Orientation.signs 12 0x765363727321602171309173765363723271704176217321))).map Grid.toRows)
private def box27477_10_gram1_run0 : Option (Grid 12) := box27477_10_gram1_run0Rows.map Grid.ofRows
private theorem box27477_10_gram1_run0_eq : (box27477_10_gram0_left.bind (run row27477Orientation.signs 12 0x765363727321602171309173765363723271704176217321)) = box27477_10_gram1_run0 := by decide +kernel

private theorem box27477_10_gram1_run : box27477_10_gram0_left.bind (run row27477Orientation.signs 12 0x765363727321602171309173765363723271704176217321) = box27477_10_gram1_run0 :=
  box27477_10_gram1_run0_eq

private def box27477_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_10_gram1_run0 0 0 0 7 (80767212439993) false).map Grid.toRows)
private def box27477_10_gram1_left : Option (Grid 12) := box27477_10_gram1_leftRows.map Grid.ofRows
private theorem box27477_10_gram1_left_eq : splitChild? row27477Orientation.signs box27477_10_gram1_run0 0 0 0 7 (80767212439993) false = box27477_10_gram1_left := by decide +kernel

private def box27477_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_10_gram1_run0 0 0 0 7 (80767212439993) true).map Grid.toRows)
private def box27477_10_gram1_right : Option (Grid 12) := box27477_10_gram1_rightRows.map Grid.ofRows
private theorem box27477_10_gram1_right_eq : splitChild? row27477Orientation.signs box27477_10_gram1_run0 0 0 0 7 (80767212439993) true = box27477_10_gram1_right := by decide +kernel

private def box27477_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_10_gram1_left.bind (run row27477Orientation.signs 4 0x6094547196707130))).map Grid.toRows)
private def box27477_10_gram2_run0 : Option (Grid 12) := box27477_10_gram2_run0Rows.map Grid.ofRows
private theorem box27477_10_gram2_run0_eq : (box27477_10_gram1_left.bind (run row27477Orientation.signs 4 0x6094547196707130)) = box27477_10_gram2_run0 := by decide +kernel

private theorem box27477_10_gram2_run : box27477_10_gram1_left.bind (run row27477Orientation.signs 4 0x6094547196707130) = box27477_10_gram2_run0 :=
  box27477_10_gram2_run0_eq

private def box27477_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_10_gram2_run0 0 0 0 7 (52586465652121) false).map Grid.toRows)
private def box27477_10_gram2_left : Option (Grid 12) := box27477_10_gram2_leftRows.map Grid.ofRows
private theorem box27477_10_gram2_left_eq : splitChild? row27477Orientation.signs box27477_10_gram2_run0 0 0 0 7 (52586465652121) false = box27477_10_gram2_left := by decide +kernel

private def box27477_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_10_gram2_run0 0 0 0 7 (52586465652121) true).map Grid.toRows)
private def box27477_10_gram2_right : Option (Grid 12) := box27477_10_gram2_rightRows.map Grid.ofRows
private theorem box27477_10_gram2_right_eq : splitChild? row27477Orientation.signs box27477_10_gram2_run0 0 0 0 7 (52586465652121) true = box27477_10_gram2_right := by decide +kernel

private def box27477_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_10_gram2_left.bind (run row27477Orientation.signs 32 0x91629652953291326132639592656593957392735273965365216321532195707350321063959265976495735273907396537653632150219570537073502130732032105321502195402130957350736352547195413270974071307320))).map Grid.toRows)
private def box27477_10_gram3_run0 : Option (Grid 12) := box27477_10_gram3_run0Rows.map Grid.ofRows
private theorem box27477_10_gram3_run0_eq : (box27477_10_gram2_left.bind (run row27477Orientation.signs 32 0x91629652953291326132639592656593957392735273965365216321532195707350321063959265976495735273907396537653632150219570537073502130732032105321502195402130957350736352547195413270974071307320)) = box27477_10_gram3_run0 := by decide +kernel

private def box27477_10_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_10_gram3_run0.bind (run row27477Orientation.signs 15 0x916296529532913261326395926565939573927352739653652163215321))).map Grid.toRows)
private def box27477_10_gram3_run32 : Option (Grid 12) := box27477_10_gram3_run32Rows.map Grid.ofRows
private theorem box27477_10_gram3_run32_eq : (box27477_10_gram3_run0.bind (run row27477Orientation.signs 15 0x916296529532913261326395926565939573927352739653652163215321)) = box27477_10_gram3_run32 := by decide +kernel

private theorem box27477_10_gram3_run : box27477_10_gram2_left.bind (run row27477Orientation.signs 47 0x91629652953291326132639592656593957392735273965365216321532195707350321063959265976495735273907396537653632150219570537073502130732032105321502195402130957350736352547195413270974071307320) = box27477_10_gram3_run32 :=
  run_from_eq row27477Orientation.signs 32 15 0x91629652953291326132639592656593957392735273965365216321532195707350321063959265976495735273907396537653632150219570537073502130732032105321502195402130957350736352547195413270974071307320 box27477_10_gram3_run0_eq (box27477_10_gram3_run32_eq)

def box27477_10_gram3 : Tree 12 := .close 47 0x91629652953291326132639592656593957392735273965365216321532195707350321063959265976495735273907396537653632150219570537073502130732032105321502195402130957350736352547195413270974071307320
private theorem box27477_10_gram3_checked : box27477_10_gram3.checkToFrom row27477Orientation.signs (fun _ => false) box27477_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box27477_10_gram3_run (by decide +kernel)

private def box27477_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_10_gram2_right.bind (run row27477Orientation.signs 10 0x9264502196707620426595736072954171307310))).map Grid.toRows)
private def box27477_10_gram4_run0 : Option (Grid 12) := box27477_10_gram4_run0Rows.map Grid.ofRows
private theorem box27477_10_gram4_run0_eq : (box27477_10_gram2_right.bind (run row27477Orientation.signs 10 0x9264502196707620426595736072954171307310)) = box27477_10_gram4_run0 := by decide +kernel

private theorem box27477_10_gram4_run : box27477_10_gram2_right.bind (run row27477Orientation.signs 10 0x9264502196707620426595736072954171307310) = box27477_10_gram4_run0 :=
  box27477_10_gram4_run0_eq

private def box27477_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_10_gram4_run0 0 0 1 7 (-131582990913105) false).map Grid.toRows)
private def box27477_10_gram4_left : Option (Grid 12) := box27477_10_gram4_leftRows.map Grid.ofRows
private theorem box27477_10_gram4_left_eq : splitChild? row27477Orientation.signs box27477_10_gram4_run0 0 0 1 7 (-131582990913105) false = box27477_10_gram4_left := by decide +kernel

private def box27477_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_10_gram4_run0 0 0 1 7 (-131582990913105) true).map Grid.toRows)
private def box27477_10_gram4_right : Option (Grid 12) := box27477_10_gram4_rightRows.map Grid.ofRows
private theorem box27477_10_gram4_right_eq : splitChild? row27477Orientation.signs box27477_10_gram4_run0 0 0 1 7 (-131582990913105) true = box27477_10_gram4_right := by decide +kernel

private def box27477_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_10_gram4_left.bind (run row27477Orientation.signs 27 0x976076206094907360727062405140315021769096704350213076207310321060949764907350736072547143713271703176217310))).map Grid.toRows)
private def box27477_10_gram5_run0 : Option (Grid 12) := box27477_10_gram5_run0Rows.map Grid.ofRows
private theorem box27477_10_gram5_run0_eq : (box27477_10_gram4_left.bind (run row27477Orientation.signs 27 0x976076206094907360727062405140315021769096704350213076207310321060949764907350736072547143713271703176217310)) = box27477_10_gram5_run0 := by decide +kernel

private theorem box27477_10_gram5_run : box27477_10_gram4_left.bind (run row27477Orientation.signs 27 0x976076206094907360727062405140315021769096704350213076207310321060949764907350736072547143713271703176217310) = box27477_10_gram5_run0 :=
  box27477_10_gram5_run0_eq

def box27477_10_gram5 : Tree 12 := .close 27 0x976076206094907360727062405140315021769096704350213076207310321060949764907350736072547143713271703176217310
private theorem box27477_10_gram5_checked : box27477_10_gram5.checkToFrom row27477Orientation.signs (fun _ => false) box27477_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box27477_10_gram5_run (by decide +kernel)

private def box27477_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_10_gram4_right.bind (run row27477Orientation.signs 12 0x609440314350506192534251534143509540426554714371))).map Grid.toRows)
private def box27477_10_gram6_run0 : Option (Grid 12) := box27477_10_gram6_run0Rows.map Grid.ofRows
private theorem box27477_10_gram6_run0_eq : (box27477_10_gram4_right.bind (run row27477Orientation.signs 12 0x609440314350506192534251534143509540426554714371)) = box27477_10_gram6_run0 := by decide +kernel

private theorem box27477_10_gram6_run : box27477_10_gram4_right.bind (run row27477Orientation.signs 12 0x609440314350506192534251534143509540426554714371) = box27477_10_gram6_run0 :=
  box27477_10_gram6_run0_eq

private def box27477_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_10_gram6_run0 0 0 0 7 (66676839046057) false).map Grid.toRows)
private def box27477_10_gram6_left : Option (Grid 12) := box27477_10_gram6_leftRows.map Grid.ofRows
private theorem box27477_10_gram6_left_eq : splitChild? row27477Orientation.signs box27477_10_gram6_run0 0 0 0 7 (66676839046057) false = box27477_10_gram6_left := by decide +kernel

private def box27477_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_10_gram6_run0 0 0 0 7 (66676839046057) true).map Grid.toRows)
private def box27477_10_gram6_right : Option (Grid 12) := box27477_10_gram6_rightRows.map Grid.ofRows
private theorem box27477_10_gram6_right_eq : splitChild? row27477Orientation.signs box27477_10_gram6_run0 0 0 0 7 (66676839046057) true = box27477_10_gram6_right := by decide +kernel

private def box27477_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_10_gram6_left.bind (run row27477Orientation.signs 32 0x21939173739292709130321097649073907292702130762032106094917497649264907396729072425176212130617497649264967092704270327076207310))).map Grid.toRows)
private def box27477_10_gram7_run0 : Option (Grid 12) := box27477_10_gram7_run0Rows.map Grid.ofRows
private theorem box27477_10_gram7_run0_eq : (box27477_10_gram6_left.bind (run row27477Orientation.signs 32 0x21939173739292709130321097649073907292702130762032106094917497649264907396729072425176212130617497649264967092704270327076207310)) = box27477_10_gram7_run0 := by decide +kernel

private theorem box27477_10_gram7_run : box27477_10_gram6_left.bind (run row27477Orientation.signs 32 0x21939173739292709130321097649073907292702130762032106094917497649264907396729072425176212130617497649264967092704270327076207310) = box27477_10_gram7_run0 :=
  box27477_10_gram7_run0_eq

def box27477_10_gram7 : Tree 12 := .close 32 0x21939173739292709130321097649073907292702130762032106094917497649264907396729072425176212130617497649264967092704270327076207310
private theorem box27477_10_gram7_checked : box27477_10_gram7.checkToFrom row27477Orientation.signs (fun _ => false) box27477_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box27477_10_gram7_run (by decide +kernel)

private def box27477_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_10_gram6_right.bind (run row27477Orientation.signs 8 0x70966094976490736072967076207310))).map Grid.toRows)
private def box27477_10_gram8_run0 : Option (Grid 12) := box27477_10_gram8_run0Rows.map Grid.ofRows
private theorem box27477_10_gram8_run0_eq : (box27477_10_gram6_right.bind (run row27477Orientation.signs 8 0x70966094976490736072967076207310)) = box27477_10_gram8_run0 := by decide +kernel

private theorem box27477_10_gram8_run : box27477_10_gram6_right.bind (run row27477Orientation.signs 8 0x70966094976490736072967076207310) = box27477_10_gram8_run0 :=
  box27477_10_gram8_run0_eq

def box27477_10_gram8 : Tree 12 := .close 8 0x70966094976490736072967076207310
private theorem box27477_10_gram8_checked : box27477_10_gram8.checkToFrom row27477Orientation.signs (fun _ => false) box27477_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box27477_10_gram8_run (by decide +kernel)

def box27477_10_gram6 : Tree 12 := .split 12 0x609440314350506192534251534143509540426554714371 0 7 (66676839046057) box27477_10_gram7 box27477_10_gram8
private theorem box27477_10_gram6_checked : box27477_10_gram6.checkToFrom row27477Orientation.signs (fun _ => false) box27477_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box27477_10_gram6_run box27477_10_gram6_left_eq box27477_10_gram6_right_eq box27477_10_gram7_checked box27477_10_gram8_checked

def box27477_10_gram4 : Tree 12 := .split 10 0x9264502196707620426595736072954171307310 1 7 (-131582990913105) box27477_10_gram5 box27477_10_gram6
private theorem box27477_10_gram4_checked : box27477_10_gram4.checkToFrom row27477Orientation.signs (fun _ => false) box27477_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box27477_10_gram4_run box27477_10_gram4_left_eq box27477_10_gram4_right_eq box27477_10_gram5_checked box27477_10_gram6_checked

def box27477_10_gram2 : Tree 12 := .split 4 0x6094547196707130 0 7 (52586465652121) box27477_10_gram3 box27477_10_gram4
private theorem box27477_10_gram2_checked : box27477_10_gram2.checkToFrom row27477Orientation.signs (fun _ => false) box27477_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box27477_10_gram2_run box27477_10_gram2_left_eq box27477_10_gram2_right_eq box27477_10_gram3_checked box27477_10_gram4_checked

private def box27477_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_10_gram1_right.bind (run row27477Orientation.signs 19 0x7062769096709760965095407620609495739073607254715071954170319670547071307310))).map Grid.toRows)
private def box27477_10_gram9_run0 : Option (Grid 12) := box27477_10_gram9_run0Rows.map Grid.ofRows
private theorem box27477_10_gram9_run0_eq : (box27477_10_gram1_right.bind (run row27477Orientation.signs 19 0x7062769096709760965095407620609495739073607254715071954170319670547071307310)) = box27477_10_gram9_run0 := by decide +kernel

private theorem box27477_10_gram9_run : box27477_10_gram1_right.bind (run row27477Orientation.signs 19 0x7062769096709760965095407620609495739073607254715071954170319670547071307310) = box27477_10_gram9_run0 :=
  box27477_10_gram9_run0_eq

def box27477_10_gram9 : Tree 12 := .close 19 0x7062769096709760965095407620609495739073607254715071954170319670547071307310
private theorem box27477_10_gram9_checked : box27477_10_gram9.checkToFrom row27477Orientation.signs (fun _ => false) box27477_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box27477_10_gram9_run (by decide +kernel)

def box27477_10_gram1 : Tree 12 := .split 12 0x765363727321602171309173765363723271704176217321 0 7 (80767212439993) box27477_10_gram2 box27477_10_gram9
private theorem box27477_10_gram1_checked : box27477_10_gram1.checkToFrom row27477Orientation.signs (fun _ => false) box27477_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27477_10_gram1_run box27477_10_gram1_left_eq box27477_10_gram1_right_eq box27477_10_gram2_checked box27477_10_gram9_checked

private def box27477_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_10_gram0_right.bind (run row27477Orientation.signs 4 0x6094967191747651))).map Grid.toRows)
private def box27477_10_gram10_run0 : Option (Grid 12) := box27477_10_gram10_run0Rows.map Grid.ofRows
private theorem box27477_10_gram10_run0_eq : (box27477_10_gram0_right.bind (run row27477Orientation.signs 4 0x6094967191747651)) = box27477_10_gram10_run0 := by decide +kernel

private theorem box27477_10_gram10_run : box27477_10_gram0_right.bind (run row27477Orientation.signs 4 0x6094967191747651) = box27477_10_gram10_run0 :=
  box27477_10_gram10_run0_eq

private def box27477_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_10_gram10_run0 0 0 0 7 (85183485785961) false).map Grid.toRows)
private def box27477_10_gram10_left : Option (Grid 12) := box27477_10_gram10_leftRows.map Grid.ofRows
private theorem box27477_10_gram10_left_eq : splitChild? row27477Orientation.signs box27477_10_gram10_run0 0 0 0 7 (85183485785961) false = box27477_10_gram10_left := by decide +kernel

private def box27477_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_10_gram10_run0 0 0 0 7 (85183485785961) true).map Grid.toRows)
private def box27477_10_gram10_right : Option (Grid 12) := box27477_10_gram10_rightRows.map Grid.ofRows
private theorem box27477_10_gram10_right_eq : splitChild? row27477Orientation.signs box27477_10_gram10_run0 0 0 0 7 (85183485785961) true = box27477_10_gram10_right := by decide +kernel

private def box27477_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_10_gram10_left.bind (run row27477Orientation.signs 2 0x60949670))).map Grid.toRows)
private def box27477_10_gram11_run0 : Option (Grid 12) := box27477_10_gram11_run0Rows.map Grid.ofRows
private theorem box27477_10_gram11_run0_eq : (box27477_10_gram10_left.bind (run row27477Orientation.signs 2 0x60949670)) = box27477_10_gram11_run0 := by decide +kernel

private theorem box27477_10_gram11_run : box27477_10_gram10_left.bind (run row27477Orientation.signs 2 0x60949670) = box27477_10_gram11_run0 :=
  box27477_10_gram11_run0_eq

private def box27477_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_10_gram11_run0 0 0 1 7 (-79975246924372) false).map Grid.toRows)
private def box27477_10_gram11_left : Option (Grid 12) := box27477_10_gram11_leftRows.map Grid.ofRows
private theorem box27477_10_gram11_left_eq : splitChild? row27477Orientation.signs box27477_10_gram11_run0 0 0 1 7 (-79975246924372) false = box27477_10_gram11_left := by decide +kernel

private def box27477_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_10_gram11_run0 0 0 1 7 (-79975246924372) true).map Grid.toRows)
private def box27477_10_gram11_right : Option (Grid 12) := box27477_10_gram11_rightRows.map Grid.ofRows
private theorem box27477_10_gram11_right_eq : splitChild? row27477Orientation.signs box27477_10_gram11_run0 0 0 1 7 (-79975246924372) true = box27477_10_gram11_right := by decide +kernel

private def box27477_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_10_gram11_left.bind (run row27477Orientation.signs 2 0x42655471))).map Grid.toRows)
private def box27477_10_gram12_run0 : Option (Grid 12) := box27477_10_gram12_run0Rows.map Grid.ofRows
private theorem box27477_10_gram12_run0_eq : (box27477_10_gram11_left.bind (run row27477Orientation.signs 2 0x42655471)) = box27477_10_gram12_run0 := by decide +kernel

private theorem box27477_10_gram12_run : box27477_10_gram11_left.bind (run row27477Orientation.signs 2 0x42655471) = box27477_10_gram12_run0 :=
  box27477_10_gram12_run0_eq

private def box27477_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_10_gram12_run0 0 0 0 7 (54794602325105) false).map Grid.toRows)
private def box27477_10_gram12_left : Option (Grid 12) := box27477_10_gram12_leftRows.map Grid.ofRows
private theorem box27477_10_gram12_left_eq : splitChild? row27477Orientation.signs box27477_10_gram12_run0 0 0 0 7 (54794602325105) false = box27477_10_gram12_left := by decide +kernel

private def box27477_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_10_gram12_run0 0 0 0 7 (54794602325105) true).map Grid.toRows)
private def box27477_10_gram12_right : Option (Grid 12) := box27477_10_gram12_rightRows.map Grid.ofRows
private theorem box27477_10_gram12_right_eq : splitChild? row27477Orientation.signs box27477_10_gram12_run0 0 0 0 7 (54794602325105) true = box27477_10_gram12_right := by decide +kernel

private def box27477_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_10_gram12_left.bind (run row27477Orientation.signs 12 0x517071307320321050715021213050733270713073207310))).map Grid.toRows)
private def box27477_10_gram13_run0 : Option (Grid 12) := box27477_10_gram13_run0Rows.map Grid.ofRows
private theorem box27477_10_gram13_run0_eq : (box27477_10_gram12_left.bind (run row27477Orientation.signs 12 0x517071307320321050715021213050733270713073207310)) = box27477_10_gram13_run0 := by decide +kernel

private theorem box27477_10_gram13_run : box27477_10_gram12_left.bind (run row27477Orientation.signs 12 0x517071307320321050715021213050733270713073207310) = box27477_10_gram13_run0 :=
  box27477_10_gram13_run0_eq

def box27477_10_gram13 : Tree 12 := .close 12 0x517071307320321050715021213050733270713073207310
private theorem box27477_10_gram13_checked : box27477_10_gram13.checkToFrom row27477Orientation.signs (fun _ => false) box27477_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box27477_10_gram13_run (by decide +kernel)

private def box27477_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_10_gram12_right.bind (run row27477Orientation.signs 2 0x96703270))).map Grid.toRows)
private def box27477_10_gram14_run0 : Option (Grid 12) := box27477_10_gram14_run0Rows.map Grid.ofRows
private theorem box27477_10_gram14_run0_eq : (box27477_10_gram12_right.bind (run row27477Orientation.signs 2 0x96703270)) = box27477_10_gram14_run0 := by decide +kernel

private theorem box27477_10_gram14_run : box27477_10_gram12_right.bind (run row27477Orientation.signs 2 0x96703270) = box27477_10_gram14_run0 :=
  box27477_10_gram14_run0_eq

private def box27477_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_10_gram14_run0 0 0 1 7 (-98246618005800) false).map Grid.toRows)
private def box27477_10_gram14_left : Option (Grid 12) := box27477_10_gram14_leftRows.map Grid.ofRows
private theorem box27477_10_gram14_left_eq : splitChild? row27477Orientation.signs box27477_10_gram14_run0 0 0 1 7 (-98246618005800) false = box27477_10_gram14_left := by decide +kernel

private def box27477_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_10_gram14_run0 0 0 1 7 (-98246618005800) true).map Grid.toRows)
private def box27477_10_gram14_right : Option (Grid 12) := box27477_10_gram14_rightRows.map Grid.ofRows
private theorem box27477_10_gram14_right_eq : splitChild? row27477Orientation.signs box27477_10_gram14_run0 0 0 1 7 (-98246618005800) true = box27477_10_gram14_right := by decide +kernel

private def box27477_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_10_gram14_left.bind (run row27477Orientation.signs 6 0x926492534251954192645471))).map Grid.toRows)
private def box27477_10_gram15_run0 : Option (Grid 12) := box27477_10_gram15_run0Rows.map Grid.ofRows
private theorem box27477_10_gram15_run0_eq : (box27477_10_gram14_left.bind (run row27477Orientation.signs 6 0x926492534251954192645471)) = box27477_10_gram15_run0 := by decide +kernel

private theorem box27477_10_gram15_run : box27477_10_gram14_left.bind (run row27477Orientation.signs 6 0x926492534251954192645471) = box27477_10_gram15_run0 :=
  box27477_10_gram15_run0_eq

private def box27477_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_10_gram15_run0 0 0 0 7 (69989044055533) false).map Grid.toRows)
private def box27477_10_gram15_left : Option (Grid 12) := box27477_10_gram15_leftRows.map Grid.ofRows
private theorem box27477_10_gram15_left_eq : splitChild? row27477Orientation.signs box27477_10_gram15_run0 0 0 0 7 (69989044055533) false = box27477_10_gram15_left := by decide +kernel

private def box27477_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_10_gram15_run0 0 0 0 7 (69989044055533) true).map Grid.toRows)
private def box27477_10_gram15_right : Option (Grid 12) := box27477_10_gram15_rightRows.map Grid.ofRows
private theorem box27477_10_gram15_right_eq : splitChild? row27477Orientation.signs box27477_10_gram15_run0 0 0 0 7 (69989044055533) true = box27477_10_gram15_right := by decide +kernel

private def box27477_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_10_gram15_left.bind (run row27477Orientation.signs 32 0x913232619231913021303210639790769175617497649264607295324261326142709640764021307620732061205310321063956094906495325271405195416521602150219670954021306320531032106174926450715061427091702170213076206094407132707310))).map Grid.toRows)
private def box27477_10_gram16_run0 : Option (Grid 12) := box27477_10_gram16_run0Rows.map Grid.ofRows
private theorem box27477_10_gram16_run0_eq : (box27477_10_gram15_left.bind (run row27477Orientation.signs 32 0x913232619231913021303210639790769175617497649264607295324261326142709640764021307620732061205310321063956094906495325271405195416521602150219670954021306320531032106174926450715061427091702170213076206094407132707310)) = box27477_10_gram16_run0 := by decide +kernel

private def box27477_10_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_10_gram16_run0.bind (run row27477Orientation.signs 22 0x9132326192319130213032106397907691756174976492646072953242613261427096407640213076207320))).map Grid.toRows)
private def box27477_10_gram16_run32 : Option (Grid 12) := box27477_10_gram16_run32Rows.map Grid.ofRows
private theorem box27477_10_gram16_run32_eq : (box27477_10_gram16_run0.bind (run row27477Orientation.signs 22 0x9132326192319130213032106397907691756174976492646072953242613261427096407640213076207320)) = box27477_10_gram16_run32 := by decide +kernel

private theorem box27477_10_gram16_run : box27477_10_gram15_left.bind (run row27477Orientation.signs 54 0x913232619231913021303210639790769175617497649264607295324261326142709640764021307620732061205310321063956094906495325271405195416521602150219670954021306320531032106174926450715061427091702170213076206094407132707310) = box27477_10_gram16_run32 :=
  run_from_eq row27477Orientation.signs 32 22 0x913232619231913021303210639790769175617497649264607295324261326142709640764021307620732061205310321063956094906495325271405195416521602150219670954021306320531032106174926450715061427091702170213076206094407132707310 box27477_10_gram16_run0_eq (box27477_10_gram16_run32_eq)

def box27477_10_gram16 : Tree 12 := .close 54 0x913232619231913021303210639790769175617497649264607295324261326142709640764021307620732061205310321063956094906495325271405195416521602150219670954021306320531032106174926450715061427091702170213076206094407132707310
private theorem box27477_10_gram16_checked : box27477_10_gram16.checkToFrom row27477Orientation.signs (fun _ => false) box27477_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box27477_10_gram16_run (by decide +kernel)

private def box27477_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_10_gram15_right.bind (run row27477Orientation.signs 12 0x976276909270976076407620609496729072607292707640))).map Grid.toRows)
private def box27477_10_gram17_run0 : Option (Grid 12) := box27477_10_gram17_run0Rows.map Grid.ofRows
private theorem box27477_10_gram17_run0_eq : (box27477_10_gram15_right.bind (run row27477Orientation.signs 12 0x976276909270976076407620609496729072607292707640)) = box27477_10_gram17_run0 := by decide +kernel

private theorem box27477_10_gram17_run : box27477_10_gram15_right.bind (run row27477Orientation.signs 12 0x976276909270976076407620609496729072607292707640) = box27477_10_gram17_run0 :=
  box27477_10_gram17_run0_eq

def box27477_10_gram17 : Tree 12 := .close 12 0x976276909270976076407620609496729072607292707640
private theorem box27477_10_gram17_checked : box27477_10_gram17.checkToFrom row27477Orientation.signs (fun _ => false) box27477_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box27477_10_gram17_run (by decide +kernel)

def box27477_10_gram15 : Tree 12 := .split 6 0x926492534251954192645471 0 7 (69989044055533) box27477_10_gram16 box27477_10_gram17
private theorem box27477_10_gram15_checked : box27477_10_gram15.checkToFrom row27477Orientation.signs (fun _ => false) box27477_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box27477_10_gram15_run box27477_10_gram15_left_eq box27477_10_gram15_right_eq box27477_10_gram16_checked box27477_10_gram17_checked

private def box27477_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_10_gram14_right.bind (run row27477Orientation.signs 32 0x60546593953252619231632195405310321091763295216563946574617495649264427150715461526150617651502163504350764095406395426521656094657461745064765454714371407176419541))).map Grid.toRows)
private def box27477_10_gram18_run0 : Option (Grid 12) := box27477_10_gram18_run0Rows.map Grid.ofRows
private theorem box27477_10_gram18_run0_eq : (box27477_10_gram14_right.bind (run row27477Orientation.signs 32 0x60546593953252619231632195405310321091763295216563946574617495649264427150715461526150617651502163504350764095406395426521656094657461745064765454714371407176419541)) = box27477_10_gram18_run0 := by decide +kernel

private def box27477_10_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_10_gram18_run0.bind (run row27477Orientation.signs 9 0x605465939532526192316321954053103210))).map Grid.toRows)
private def box27477_10_gram18_run32 : Option (Grid 12) := box27477_10_gram18_run32Rows.map Grid.ofRows
private theorem box27477_10_gram18_run32_eq : (box27477_10_gram18_run0.bind (run row27477Orientation.signs 9 0x605465939532526192316321954053103210)) = box27477_10_gram18_run32 := by decide +kernel

private theorem box27477_10_gram18_run : box27477_10_gram14_right.bind (run row27477Orientation.signs 41 0x60546593953252619231632195405310321091763295216563946574617495649264427150715461526150617651502163504350764095406395426521656094657461745064765454714371407176419541) = box27477_10_gram18_run32 :=
  run_from_eq row27477Orientation.signs 32 9 0x60546593953252619231632195405310321091763295216563946574617495649264427150715461526150617651502163504350764095406395426521656094657461745064765454714371407176419541 box27477_10_gram18_run0_eq (box27477_10_gram18_run32_eq)

def box27477_10_gram18 : Tree 12 := .close 41 0x60546593953252619231632195405310321091763295216563946574617495649264427150715461526150617651502163504350764095406395426521656094657461745064765454714371407176419541
private theorem box27477_10_gram18_checked : box27477_10_gram18.checkToFrom row27477Orientation.signs (fun _ => false) box27477_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box27477_10_gram18_run (by decide +kernel)

def box27477_10_gram14 : Tree 12 := .split 2 0x96703270 1 7 (-98246618005800) box27477_10_gram15 box27477_10_gram18
private theorem box27477_10_gram14_checked : box27477_10_gram14.checkToFrom row27477Orientation.signs (fun _ => false) box27477_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box27477_10_gram14_run box27477_10_gram14_left_eq box27477_10_gram14_right_eq box27477_10_gram15_checked box27477_10_gram18_checked

def box27477_10_gram12 : Tree 12 := .split 2 0x42655471 0 7 (54794602325105) box27477_10_gram13 box27477_10_gram14
private theorem box27477_10_gram12_checked : box27477_10_gram12.checkToFrom row27477Orientation.signs (fun _ => false) box27477_10_gram11_left = true :=
  Tree.checkToFrom_split_eq box27477_10_gram12_run box27477_10_gram12_left_eq box27477_10_gram12_right_eq box27477_10_gram13_checked box27477_10_gram14_checked

private def box27477_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_10_gram11_right.bind (run row27477Orientation.signs 2 0x60545471))).map Grid.toRows)
private def box27477_10_gram19_run0 : Option (Grid 12) := box27477_10_gram19_run0Rows.map Grid.ofRows
private theorem box27477_10_gram19_run0_eq : (box27477_10_gram11_right.bind (run row27477Orientation.signs 2 0x60545471)) = box27477_10_gram19_run0 := by decide +kernel

private theorem box27477_10_gram19_run : box27477_10_gram11_right.bind (run row27477Orientation.signs 2 0x60545471) = box27477_10_gram19_run0 :=
  box27477_10_gram19_run0_eq

def box27477_10_gram19 : Tree 12 := .close 2 0x60545471
private theorem box27477_10_gram19_checked : box27477_10_gram19.checkToFrom row27477Orientation.signs (fun _ => false) box27477_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box27477_10_gram19_run (by decide +kernel)

def box27477_10_gram11 : Tree 12 := .split 2 0x60949670 1 7 (-79975246924372) box27477_10_gram12 box27477_10_gram19
private theorem box27477_10_gram11_checked : box27477_10_gram11.checkToFrom row27477Orientation.signs (fun _ => false) box27477_10_gram10_left = true :=
  Tree.checkToFrom_split_eq box27477_10_gram11_run box27477_10_gram11_left_eq box27477_10_gram11_right_eq box27477_10_gram12_checked box27477_10_gram19_checked

private def box27477_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_10_gram10_right.bind (run row27477Orientation.signs 5 0x97607620607270627640))).map Grid.toRows)
private def box27477_10_gram20_run0 : Option (Grid 12) := box27477_10_gram20_run0Rows.map Grid.ofRows
private theorem box27477_10_gram20_run0_eq : (box27477_10_gram10_right.bind (run row27477Orientation.signs 5 0x97607620607270627640)) = box27477_10_gram20_run0 := by decide +kernel

private theorem box27477_10_gram20_run : box27477_10_gram10_right.bind (run row27477Orientation.signs 5 0x97607620607270627640) = box27477_10_gram20_run0 :=
  box27477_10_gram20_run0_eq

def box27477_10_gram20 : Tree 12 := .close 5 0x97607620607270627640
private theorem box27477_10_gram20_checked : box27477_10_gram20.checkToFrom row27477Orientation.signs (fun _ => false) box27477_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box27477_10_gram20_run (by decide +kernel)

def box27477_10_gram10 : Tree 12 := .split 4 0x6094967191747651 0 7 (85183485785961) box27477_10_gram11 box27477_10_gram20
private theorem box27477_10_gram10_checked : box27477_10_gram10.checkToFrom row27477Orientation.signs (fun _ => false) box27477_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27477_10_gram10_run box27477_10_gram10_left_eq box27477_10_gram10_right_eq box27477_10_gram11_checked box27477_10_gram20_checked

def box27477_10_gram0 : Tree 12 := .split 9 0x216565216021502132102165652121656521 1 7 (-116517989087227) box27477_10_gram1 box27477_10_gram10
private theorem box27477_10_gram0_checked : box27477_10_gram0.checkToFrom row27477Orientation.signs (fun _ => false) box27477_10_start = true :=
  Tree.checkToFrom_split_eq box27477_10_gram0_run box27477_10_gram0_left_eq box27477_10_gram0_right_eq box27477_10_gram1_checked box27477_10_gram10_checked

def box27477_10 : CoherenceTree 12 := .box box27477_10_gram0

theorem box27477_10_checked : box27477_10.withAngles row27477Pattern row27477Orientation.signs row27477Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27477Pattern) (s := row27477Orientation.signs) (cuts := row27477Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27477_10_gram0)
    box27477_10_start_eq box27477_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
