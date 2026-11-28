module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

/-! # Gram checks for row 36647 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_14_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram353_right.bind (run row36647Orientation.signs 3 0x42a6a2655062))).map Grid.toRows)
private def box36647_14_gram365_run0 : Option (Grid 11) := box36647_14_gram365_run0Rows.map Grid.ofRows
private theorem box36647_14_gram365_run0_eq : (box36647_14_gram353_right.bind (run row36647Orientation.signs 3 0x42a6a2655062)) = box36647_14_gram365_run0 := by decide +kernel

private theorem box36647_14_gram365_run : box36647_14_gram353_right.bind (run row36647Orientation.signs 3 0x42a6a2655062) = box36647_14_gram365_run0 :=
  box36647_14_gram365_run0_eq

private def box36647_14_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram365_run0 0 0 4 5 (15741129565987) false).map Grid.toRows)
private def box36647_14_gram365_left : Option (Grid 11) := box36647_14_gram365_leftRows.map Grid.ofRows
private theorem box36647_14_gram365_left_eq : splitChild? row36647Orientation.signs box36647_14_gram365_run0 0 0 4 5 (15741129565987) false = box36647_14_gram365_left := by decide +kernel

private def box36647_14_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram365_run0 0 0 4 5 (15741129565987) true).map Grid.toRows)
private def box36647_14_gram365_right : Option (Grid 11) := box36647_14_gram365_rightRows.map Grid.ofRows
private theorem box36647_14_gram365_right_eq : splitChild? row36647Orientation.signs box36647_14_gram365_run0 0 0 4 5 (15741129565987) true = box36647_14_gram365_right := by decide +kernel

private def box36647_14_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram365_left.bind (run row36647Orientation.signs 5 0x915443a8a46560525041))).map Grid.toRows)
private def box36647_14_gram366_run0 : Option (Grid 11) := box36647_14_gram366_run0Rows.map Grid.ofRows
private theorem box36647_14_gram366_run0_eq : (box36647_14_gram365_left.bind (run row36647Orientation.signs 5 0x915443a8a46560525041)) = box36647_14_gram366_run0 := by decide +kernel

private theorem box36647_14_gram366_run : box36647_14_gram365_left.bind (run row36647Orientation.signs 5 0x915443a8a46560525041) = box36647_14_gram366_run0 :=
  box36647_14_gram366_run0_eq

private def box36647_14_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram366_run0 0 0 4 6 (-188337404563329) false).map Grid.toRows)
private def box36647_14_gram366_left : Option (Grid 11) := box36647_14_gram366_leftRows.map Grid.ofRows
private theorem box36647_14_gram366_left_eq : splitChild? row36647Orientation.signs box36647_14_gram366_run0 0 0 4 6 (-188337404563329) false = box36647_14_gram366_left := by decide +kernel

private def box36647_14_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram366_run0 0 0 4 6 (-188337404563329) true).map Grid.toRows)
private def box36647_14_gram366_right : Option (Grid 11) := box36647_14_gram366_rightRows.map Grid.ofRows
private theorem box36647_14_gram366_right_eq : splitChild? row36647Orientation.signs box36647_14_gram366_run0 0 0 4 6 (-188337404563329) true = box36647_14_gram366_right := by decide +kernel

private def box36647_14_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram366_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a686a486946194))).map Grid.toRows)
private def box36647_14_gram367_run0 : Option (Grid 11) := box36647_14_gram367_run0Rows.map Grid.ofRows
private theorem box36647_14_gram367_run0_eq : (box36647_14_gram366_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a686a486946194)) = box36647_14_gram367_run0 := by decide +kernel

private def box36647_14_gram367_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram367_run0.bind (run row36647Orientation.signs 6 0x85a6865485a6865485a68654))).map Grid.toRows)
private def box36647_14_gram367_run8 : Option (Grid 11) := box36647_14_gram367_run8Rows.map Grid.ofRows
private theorem box36647_14_gram367_run8_eq : (box36647_14_gram367_run0.bind (run row36647Orientation.signs 6 0x85a6865485a6865485a68654)) = box36647_14_gram367_run8 := by decide +kernel

private theorem box36647_14_gram367_run : box36647_14_gram366_left.bind (run row36647Orientation.signs 14 0x85a6865485a6865485a6865485a6865485a6865485a686a486946194) = box36647_14_gram367_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x85a6865485a6865485a6865485a6865485a6865485a686a486946194 box36647_14_gram367_run0_eq (box36647_14_gram367_run8_eq)

private def box36647_14_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram367_run8 0 0 5 6 (139024183135517) false).map Grid.toRows)
private def box36647_14_gram367_left : Option (Grid 11) := box36647_14_gram367_leftRows.map Grid.ofRows
private theorem box36647_14_gram367_left_eq : splitChild? row36647Orientation.signs box36647_14_gram367_run8 0 0 5 6 (139024183135517) false = box36647_14_gram367_left := by decide +kernel

private def box36647_14_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram367_run8 0 0 5 6 (139024183135517) true).map Grid.toRows)
private def box36647_14_gram367_right : Option (Grid 11) := box36647_14_gram367_rightRows.map Grid.ofRows
private theorem box36647_14_gram367_right_eq : splitChild? row36647Orientation.signs box36647_14_gram367_run8 0 0 5 6 (139024183135517) true = box36647_14_gram367_right := by decide +kernel

private def box36647_14_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram367_left.bind (run row36647Orientation.signs 8 0x1053508253423280821085a682a6508621658065819486549154815443826052821085a682a621a65086a265426580659564856486548154))).map Grid.toRows)
private def box36647_14_gram368_run0 : Option (Grid 11) := box36647_14_gram368_run0Rows.map Grid.ofRows
private theorem box36647_14_gram368_run0_eq : (box36647_14_gram367_left.bind (run row36647Orientation.signs 8 0x1053508253423280821085a682a6508621658065819486549154815443826052821085a682a621a65086a265426580659564856486548154)) = box36647_14_gram368_run0 := by decide +kernel

private def box36647_14_gram368_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram368_run0.bind (run row36647Orientation.signs 8 0x1053508253423280821085a682a6508621658065819486549154815443826052821085a682a621a6))).map Grid.toRows)
private def box36647_14_gram368_run8 : Option (Grid 11) := box36647_14_gram368_run8Rows.map Grid.ofRows
private theorem box36647_14_gram368_run8_eq : (box36647_14_gram368_run0.bind (run row36647Orientation.signs 8 0x1053508253423280821085a682a6508621658065819486549154815443826052821085a682a621a6)) = box36647_14_gram368_run8 := by decide +kernel

private def box36647_14_gram368_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram368_run8.bind (run row36647Orientation.signs 8 0x1053508253423280821085a682a650862165806581948654))).map Grid.toRows)
private def box36647_14_gram368_run16 : Option (Grid 11) := box36647_14_gram368_run16Rows.map Grid.ofRows
private theorem box36647_14_gram368_run16_eq : (box36647_14_gram368_run8.bind (run row36647Orientation.signs 8 0x1053508253423280821085a682a650862165806581948654)) = box36647_14_gram368_run16 := by decide +kernel

private def box36647_14_gram368_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram368_run16.bind (run row36647Orientation.signs 4 0x1053508253423280))).map Grid.toRows)
private def box36647_14_gram368_run24 : Option (Grid 11) := box36647_14_gram368_run24Rows.map Grid.ofRows
private theorem box36647_14_gram368_run24_eq : (box36647_14_gram368_run16.bind (run row36647Orientation.signs 4 0x1053508253423280)) = box36647_14_gram368_run24 := by decide +kernel

private theorem box36647_14_gram368_run : box36647_14_gram367_left.bind (run row36647Orientation.signs 28 0x1053508253423280821085a682a6508621658065819486549154815443826052821085a682a621a65086a265426580659564856486548154) = box36647_14_gram368_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x1053508253423280821085a682a6508621658065819486549154815443826052821085a682a621a65086a265426580659564856486548154 box36647_14_gram368_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x1053508253423280821085a682a6508621658065819486549154815443826052821085a682a621a6 box36647_14_gram368_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x1053508253423280821085a682a650862165806581948654 box36647_14_gram368_run16_eq (box36647_14_gram368_run24_eq)))

def box36647_14_gram368 : Tree 11 := .close 28 0x1053508253423280821085a682a6508621658065819486549154815443826052821085a682a621a65086a265426580659564856486548154
private theorem box36647_14_gram368_checked : box36647_14_gram368.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram367_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram368_run (by decide +kernel)

private def box36647_14_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram367_right.bind (run row36647Orientation.signs 8 0x82313280218081603160215063208210508680656384825481546052318085a650868065865421546052506185a682a64265815461545062))).map Grid.toRows)
private def box36647_14_gram369_run0 : Option (Grid 11) := box36647_14_gram369_run0Rows.map Grid.ofRows
private theorem box36647_14_gram369_run0_eq : (box36647_14_gram367_right.bind (run row36647Orientation.signs 8 0x82313280218081603160215063208210508680656384825481546052318085a650868065865421546052506185a682a64265815461545062)) = box36647_14_gram369_run0 := by decide +kernel

private def box36647_14_gram369_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram369_run0.bind (run row36647Orientation.signs 8 0x82313280218081603160215063208210508680656384825481546052318085a65086806586542154))).map Grid.toRows)
private def box36647_14_gram369_run8 : Option (Grid 11) := box36647_14_gram369_run8Rows.map Grid.ofRows
private theorem box36647_14_gram369_run8_eq : (box36647_14_gram369_run0.bind (run row36647Orientation.signs 8 0x82313280218081603160215063208210508680656384825481546052318085a65086806586542154)) = box36647_14_gram369_run8 := by decide +kernel

private def box36647_14_gram369_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram369_run8.bind (run row36647Orientation.signs 8 0x823132802180816031602150632082105086806563848254))).map Grid.toRows)
private def box36647_14_gram369_run16 : Option (Grid 11) := box36647_14_gram369_run16Rows.map Grid.ofRows
private theorem box36647_14_gram369_run16_eq : (box36647_14_gram369_run8.bind (run row36647Orientation.signs 8 0x823132802180816031602150632082105086806563848254)) = box36647_14_gram369_run16 := by decide +kernel

private def box36647_14_gram369_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram369_run16.bind (run row36647Orientation.signs 4 0x8231328021808160))).map Grid.toRows)
private def box36647_14_gram369_run24 : Option (Grid 11) := box36647_14_gram369_run24Rows.map Grid.ofRows
private theorem box36647_14_gram369_run24_eq : (box36647_14_gram369_run16.bind (run row36647Orientation.signs 4 0x8231328021808160)) = box36647_14_gram369_run24 := by decide +kernel

private theorem box36647_14_gram369_run : box36647_14_gram367_right.bind (run row36647Orientation.signs 28 0x82313280218081603160215063208210508680656384825481546052318085a650868065865421546052506185a682a64265815461545062) = box36647_14_gram369_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x82313280218081603160215063208210508680656384825481546052318085a650868065865421546052506185a682a64265815461545062 box36647_14_gram369_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x82313280218081603160215063208210508680656384825481546052318085a65086806586542154 box36647_14_gram369_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x823132802180816031602150632082105086806563848254 box36647_14_gram369_run16_eq (box36647_14_gram369_run24_eq)))

def box36647_14_gram369 : Tree 11 := .close 28 0x82313280218081603160215063208210508680656384825481546052318085a650868065865421546052506185a682a64265815461545062
private theorem box36647_14_gram369_checked : box36647_14_gram369.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram367_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram369_run (by decide +kernel)

def box36647_14_gram367 : Tree 11 := .split 14 0x85a6865485a6865485a6865485a6865485a6865485a686a486946194 5 6 (139024183135517) box36647_14_gram368 box36647_14_gram369
private theorem box36647_14_gram367_checked : box36647_14_gram367.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram366_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram367_run box36647_14_gram367_left_eq box36647_14_gram367_right_eq box36647_14_gram368_checked box36647_14_gram369_checked

private def box36647_14_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram366_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a621a686a46194))).map Grid.toRows)
private def box36647_14_gram370_run0 : Option (Grid 11) := box36647_14_gram370_run0Rows.map Grid.ofRows
private theorem box36647_14_gram370_run0_eq : (box36647_14_gram366_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a621a686a46194)) = box36647_14_gram370_run0 := by decide +kernel

private def box36647_14_gram370_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram370_run0.bind (run row36647Orientation.signs 4 0x85a6865485a68654))).map Grid.toRows)
private def box36647_14_gram370_run8 : Option (Grid 11) := box36647_14_gram370_run8Rows.map Grid.ofRows
private theorem box36647_14_gram370_run8_eq : (box36647_14_gram370_run0.bind (run row36647Orientation.signs 4 0x85a6865485a68654)) = box36647_14_gram370_run8 := by decide +kernel

private theorem box36647_14_gram370_run : box36647_14_gram366_right.bind (run row36647Orientation.signs 12 0x85a6865485a6865485a6865485a6865485a621a686a46194) = box36647_14_gram370_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x85a6865485a6865485a6865485a6865485a621a686a46194 box36647_14_gram370_run0_eq (box36647_14_gram370_run8_eq)

private def box36647_14_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram370_run8 0 0 5 6 (139024183135517) false).map Grid.toRows)
private def box36647_14_gram370_left : Option (Grid 11) := box36647_14_gram370_leftRows.map Grid.ofRows
private theorem box36647_14_gram370_left_eq : splitChild? row36647Orientation.signs box36647_14_gram370_run8 0 0 5 6 (139024183135517) false = box36647_14_gram370_left := by decide +kernel

private def box36647_14_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram370_run8 0 0 5 6 (139024183135517) true).map Grid.toRows)
private def box36647_14_gram370_right : Option (Grid 11) := box36647_14_gram370_rightRows.map Grid.ofRows
private theorem box36647_14_gram370_right_eq : splitChild? row36647Orientation.signs box36647_14_gram370_run8 0 0 5 6 (139024183135517) true = box36647_14_gram370_right := by decide +kernel

private def box36647_14_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram370_left.bind (run row36647Orientation.signs 8 0x857387535342327087208210539785a682a6806586548154708393824382605287428542821085a682a6508680658194865492549154815485a67495a26542652165986495648654))).map Grid.toRows)
private def box36647_14_gram371_run0 : Option (Grid 11) := box36647_14_gram371_run0Rows.map Grid.ofRows
private theorem box36647_14_gram371_run0_eq : (box36647_14_gram370_left.bind (run row36647Orientation.signs 8 0x857387535342327087208210539785a682a6806586548154708393824382605287428542821085a682a6508680658194865492549154815485a67495a26542652165986495648654)) = box36647_14_gram371_run0 := by decide +kernel

private def box36647_14_gram371_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram371_run0.bind (run row36647Orientation.signs 8 0x857387535342327087208210539785a682a6806586548154708393824382605287428542821085a682a65086806581948654925491548154))).map Grid.toRows)
private def box36647_14_gram371_run8 : Option (Grid 11) := box36647_14_gram371_run8Rows.map Grid.ofRows
private theorem box36647_14_gram371_run8_eq : (box36647_14_gram371_run0.bind (run row36647Orientation.signs 8 0x857387535342327087208210539785a682a6806586548154708393824382605287428542821085a682a65086806581948654925491548154)) = box36647_14_gram371_run8 := by decide +kernel

private def box36647_14_gram371_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram371_run8.bind (run row36647Orientation.signs 8 0x857387535342327087208210539785a682a6806586548154708393824382605287428542821085a6))).map Grid.toRows)
private def box36647_14_gram371_run16 : Option (Grid 11) := box36647_14_gram371_run16Rows.map Grid.ofRows
private theorem box36647_14_gram371_run16_eq : (box36647_14_gram371_run8.bind (run row36647Orientation.signs 8 0x857387535342327087208210539785a682a6806586548154708393824382605287428542821085a6)) = box36647_14_gram371_run16 := by decide +kernel

private def box36647_14_gram371_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram371_run16.bind (run row36647Orientation.signs 8 0x857387535342327087208210539785a682a6806586548154))).map Grid.toRows)
private def box36647_14_gram371_run24 : Option (Grid 11) := box36647_14_gram371_run24Rows.map Grid.ofRows
private theorem box36647_14_gram371_run24_eq : (box36647_14_gram371_run16.bind (run row36647Orientation.signs 8 0x857387535342327087208210539785a682a6806586548154)) = box36647_14_gram371_run24 := by decide +kernel

private def box36647_14_gram371_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram371_run24.bind (run row36647Orientation.signs 4 0x8573875353423270))).map Grid.toRows)
private def box36647_14_gram371_run32 : Option (Grid 11) := box36647_14_gram371_run32Rows.map Grid.ofRows
private theorem box36647_14_gram371_run32_eq : (box36647_14_gram371_run24.bind (run row36647Orientation.signs 4 0x8573875353423270)) = box36647_14_gram371_run32 := by decide +kernel

private theorem box36647_14_gram371_run : box36647_14_gram370_left.bind (run row36647Orientation.signs 36 0x857387535342327087208210539785a682a6806586548154708393824382605287428542821085a682a6508680658194865492549154815485a67495a26542652165986495648654) = box36647_14_gram371_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x857387535342327087208210539785a682a6806586548154708393824382605287428542821085a682a6508680658194865492549154815485a67495a26542652165986495648654 box36647_14_gram371_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x857387535342327087208210539785a682a6806586548154708393824382605287428542821085a682a65086806581948654925491548154 box36647_14_gram371_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x857387535342327087208210539785a682a6806586548154708393824382605287428542821085a6 box36647_14_gram371_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x857387535342327087208210539785a682a6806586548154 box36647_14_gram371_run24_eq (box36647_14_gram371_run32_eq))))

def box36647_14_gram371 : Tree 11 := .close 36 0x857387535342327087208210539785a682a6806586548154708393824382605287428542821085a682a6508680658194865492549154815485a67495a26542652165986495648654
private theorem box36647_14_gram371_checked : box36647_14_gram371.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram370_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram371_run (by decide +kernel)

private def box36647_14_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram370_right.bind (run row36647Orientation.signs 8 0x432121a0328031606320a098a9869086806563849854865490544382a0626052405285429041821085a650868654825481546052405285a6508621658065865485a682a621a6a26542659564865450626052))).map Grid.toRows)
private def box36647_14_gram372_run0 : Option (Grid 11) := box36647_14_gram372_run0Rows.map Grid.ofRows
private theorem box36647_14_gram372_run0_eq : (box36647_14_gram370_right.bind (run row36647Orientation.signs 8 0x432121a0328031606320a098a9869086806563849854865490544382a0626052405285429041821085a650868654825481546052405285a6508621658065865485a682a621a6a26542659564865450626052)) = box36647_14_gram372_run0 := by decide +kernel

private def box36647_14_gram372_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram372_run0.bind (run row36647Orientation.signs 8 0x432121a0328031606320a098a9869086806563849854865490544382a0626052405285429041821085a650868654825481546052405285a6508621658065865485a6))).map Grid.toRows)
private def box36647_14_gram372_run8 : Option (Grid 11) := box36647_14_gram372_run8Rows.map Grid.ofRows
private theorem box36647_14_gram372_run8_eq : (box36647_14_gram372_run0.bind (run row36647Orientation.signs 8 0x432121a0328031606320a098a9869086806563849854865490544382a0626052405285429041821085a650868654825481546052405285a6508621658065865485a6)) = box36647_14_gram372_run8 := by decide +kernel

private def box36647_14_gram372_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram372_run8.bind (run row36647Orientation.signs 8 0x432121a0328031606320a098a9869086806563849854865490544382a0626052405285429041821085a65086865482548154))).map Grid.toRows)
private def box36647_14_gram372_run16 : Option (Grid 11) := box36647_14_gram372_run16Rows.map Grid.ofRows
private theorem box36647_14_gram372_run16_eq : (box36647_14_gram372_run8.bind (run row36647Orientation.signs 8 0x432121a0328031606320a098a9869086806563849854865490544382a0626052405285429041821085a65086865482548154)) = box36647_14_gram372_run16 := by decide +kernel

private def box36647_14_gram372_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram372_run16.bind (run row36647Orientation.signs 8 0x432121a0328031606320a098a9869086806563849854865490544382a06260524052))).map Grid.toRows)
private def box36647_14_gram372_run24 : Option (Grid 11) := box36647_14_gram372_run24Rows.map Grid.ofRows
private theorem box36647_14_gram372_run24_eq : (box36647_14_gram372_run16.bind (run row36647Orientation.signs 8 0x432121a0328031606320a098a9869086806563849854865490544382a06260524052)) = box36647_14_gram372_run24 := by decide +kernel

private def box36647_14_gram372_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram372_run24.bind (run row36647Orientation.signs 8 0x432121a0328031606320a098a98690868065))).map Grid.toRows)
private def box36647_14_gram372_run32 : Option (Grid 11) := box36647_14_gram372_run32Rows.map Grid.ofRows
private theorem box36647_14_gram372_run32_eq : (box36647_14_gram372_run24.bind (run row36647Orientation.signs 8 0x432121a0328031606320a098a98690868065)) = box36647_14_gram372_run32 := by decide +kernel

private def box36647_14_gram372_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram372_run32.bind (run row36647Orientation.signs 1 0x4321))).map Grid.toRows)
private def box36647_14_gram372_run40 : Option (Grid 11) := box36647_14_gram372_run40Rows.map Grid.ofRows
private theorem box36647_14_gram372_run40_eq : (box36647_14_gram372_run32.bind (run row36647Orientation.signs 1 0x4321)) = box36647_14_gram372_run40 := by decide +kernel

private theorem box36647_14_gram372_run : box36647_14_gram370_right.bind (run row36647Orientation.signs 41 0x432121a0328031606320a098a9869086806563849854865490544382a0626052405285429041821085a650868654825481546052405285a6508621658065865485a682a621a6a26542659564865450626052) = box36647_14_gram372_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x432121a0328031606320a098a9869086806563849854865490544382a0626052405285429041821085a650868654825481546052405285a6508621658065865485a682a621a6a26542659564865450626052 box36647_14_gram372_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x432121a0328031606320a098a9869086806563849854865490544382a0626052405285429041821085a650868654825481546052405285a6508621658065865485a6 box36647_14_gram372_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x432121a0328031606320a098a9869086806563849854865490544382a0626052405285429041821085a65086865482548154 box36647_14_gram372_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x432121a0328031606320a098a9869086806563849854865490544382a06260524052 box36647_14_gram372_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x432121a0328031606320a098a98690868065 box36647_14_gram372_run32_eq (box36647_14_gram372_run40_eq)))))

def box36647_14_gram372 : Tree 11 := .close 41 0x432121a0328031606320a098a9869086806563849854865490544382a0626052405285429041821085a650868654825481546052405285a6508621658065865485a682a621a6a26542659564865450626052
private theorem box36647_14_gram372_checked : box36647_14_gram372.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram370_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram372_run (by decide +kernel)

def box36647_14_gram370 : Tree 11 := .split 12 0x85a6865485a6865485a6865485a6865485a621a686a46194 5 6 (139024183135517) box36647_14_gram371 box36647_14_gram372
private theorem box36647_14_gram370_checked : box36647_14_gram370.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram366_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram370_run box36647_14_gram370_left_eq box36647_14_gram370_right_eq box36647_14_gram371_checked box36647_14_gram372_checked

def box36647_14_gram366 : Tree 11 := .split 5 0x915443a8a46560525041 4 6 (-188337404563329) box36647_14_gram367 box36647_14_gram370
private theorem box36647_14_gram366_checked : box36647_14_gram366.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram365_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram366_run box36647_14_gram366_left_eq box36647_14_gram366_right_eq box36647_14_gram367_checked box36647_14_gram370_checked

private theorem box36647_14_gram373_run : box36647_14_gram365_right.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram365_right :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram365_right

private def box36647_14_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram365_right 0 0 4 6 (-188337404563329) false).map Grid.toRows)
private def box36647_14_gram373_left : Option (Grid 11) := box36647_14_gram373_leftRows.map Grid.ofRows
private theorem box36647_14_gram373_left_eq : splitChild? row36647Orientation.signs box36647_14_gram365_right 0 0 4 6 (-188337404563329) false = box36647_14_gram373_left := by decide +kernel

private def box36647_14_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram365_right 0 0 4 6 (-188337404563329) true).map Grid.toRows)
private def box36647_14_gram373_right : Option (Grid 11) := box36647_14_gram373_rightRows.map Grid.ofRows
private theorem box36647_14_gram373_right_eq : splitChild? row36647Orientation.signs box36647_14_gram365_right 0 0 4 6 (-188337404563329) true = box36647_14_gram373_right := by decide +kernel

private def box36647_14_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram373_left.bind (run row36647Orientation.signs 5 0x21a66194915486949564))).map Grid.toRows)
private def box36647_14_gram374_run0 : Option (Grid 11) := box36647_14_gram374_run0Rows.map Grid.ofRows
private theorem box36647_14_gram374_run0_eq : (box36647_14_gram373_left.bind (run row36647Orientation.signs 5 0x21a66194915486949564)) = box36647_14_gram374_run0 := by decide +kernel

private theorem box36647_14_gram374_run : box36647_14_gram373_left.bind (run row36647Orientation.signs 5 0x21a66194915486949564) = box36647_14_gram374_run0 :=
  box36647_14_gram374_run0_eq

private def box36647_14_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram374_run0 0 0 5 6 (139024183135517) false).map Grid.toRows)
private def box36647_14_gram374_left : Option (Grid 11) := box36647_14_gram374_leftRows.map Grid.ofRows
private theorem box36647_14_gram374_left_eq : splitChild? row36647Orientation.signs box36647_14_gram374_run0 0 0 5 6 (139024183135517) false = box36647_14_gram374_left := by decide +kernel

private def box36647_14_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram374_run0 0 0 5 6 (139024183135517) true).map Grid.toRows)
private def box36647_14_gram374_right : Option (Grid 11) := box36647_14_gram374_rightRows.map Grid.ofRows
private theorem box36647_14_gram374_right_eq : splitChild? row36647Orientation.signs box36647_14_gram374_run0 0 0 5 6 (139024183135517) true = box36647_14_gram374_right := by decide +kernel

private def box36647_14_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram374_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a68654506185a686546052506185a66154619486549154615285a6a265216595646154))).map Grid.toRows)
private def box36647_14_gram375_run0 : Option (Grid 11) := box36647_14_gram375_run0Rows.map Grid.ofRows
private theorem box36647_14_gram375_run0_eq : (box36647_14_gram374_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a68654506185a686546052506185a66154619486549154615285a6a265216595646154)) = box36647_14_gram375_run0 := by decide +kernel

private def box36647_14_gram375_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram375_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a68654506185a686546052506185a661546194))).map Grid.toRows)
private def box36647_14_gram375_run8 : Option (Grid 11) := box36647_14_gram375_run8Rows.map Grid.ofRows
private theorem box36647_14_gram375_run8_eq : (box36647_14_gram375_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a68654506185a686546052506185a661546194)) = box36647_14_gram375_run8 := by decide +kernel

private def box36647_14_gram375_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram375_run8.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a68654))).map Grid.toRows)
private def box36647_14_gram375_run16 : Option (Grid 11) := box36647_14_gram375_run16Rows.map Grid.ofRows
private theorem box36647_14_gram375_run16_eq : (box36647_14_gram375_run8.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a68654)) = box36647_14_gram375_run16 := by decide +kernel

private theorem box36647_14_gram375_run : box36647_14_gram374_left.bind (run row36647Orientation.signs 24 0x85a6865485a6865485a6865485a68654506185a686546052506185a66154619486549154615285a6a265216595646154) = box36647_14_gram375_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x85a6865485a6865485a6865485a68654506185a686546052506185a66154619486549154615285a6a265216595646154 box36647_14_gram375_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x85a6865485a6865485a6865485a68654506185a686546052506185a661546194 box36647_14_gram375_run8_eq (box36647_14_gram375_run16_eq))

private def box36647_14_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram375_run16 0 0 4 5 (21905282244463) false).map Grid.toRows)
private def box36647_14_gram375_left : Option (Grid 11) := box36647_14_gram375_leftRows.map Grid.ofRows
private theorem box36647_14_gram375_left_eq : splitChild? row36647Orientation.signs box36647_14_gram375_run16 0 0 4 5 (21905282244463) false = box36647_14_gram375_left := by decide +kernel

private def box36647_14_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram375_run16 0 0 4 5 (21905282244463) true).map Grid.toRows)
private def box36647_14_gram375_right : Option (Grid 11) := box36647_14_gram375_rightRows.map Grid.ofRows
private theorem box36647_14_gram375_right_eq : splitChild? row36647Orientation.signs box36647_14_gram375_run16 0 0 4 5 (21905282244463) true = box36647_14_gram375_right := by decide +kernel

private def box36647_14_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram375_left.bind (run row36647Orientation.signs 8 0x40a8a0658065a08450846052504240815061812082a681a6a4654265a16580658654815461544051))).map Grid.toRows)
private def box36647_14_gram376_run0 : Option (Grid 11) := box36647_14_gram376_run0Rows.map Grid.ofRows
private theorem box36647_14_gram376_run0_eq : (box36647_14_gram375_left.bind (run row36647Orientation.signs 8 0x40a8a0658065a08450846052504240815061812082a681a6a4654265a16580658654815461544051)) = box36647_14_gram376_run0 := by decide +kernel

private def box36647_14_gram376_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram376_run0.bind (run row36647Orientation.signs 8 0x40a8a0658065a08450846052504240815061812082a681a6))).map Grid.toRows)
private def box36647_14_gram376_run8 : Option (Grid 11) := box36647_14_gram376_run8Rows.map Grid.ofRows
private theorem box36647_14_gram376_run8_eq : (box36647_14_gram376_run0.bind (run row36647Orientation.signs 8 0x40a8a0658065a08450846052504240815061812082a681a6)) = box36647_14_gram376_run8 := by decide +kernel

private def box36647_14_gram376_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram376_run8.bind (run row36647Orientation.signs 4 0x40a8a0658065a084))).map Grid.toRows)
private def box36647_14_gram376_run16 : Option (Grid 11) := box36647_14_gram376_run16Rows.map Grid.ofRows
private theorem box36647_14_gram376_run16_eq : (box36647_14_gram376_run8.bind (run row36647Orientation.signs 4 0x40a8a0658065a084)) = box36647_14_gram376_run16 := by decide +kernel

private theorem box36647_14_gram376_run : box36647_14_gram375_left.bind (run row36647Orientation.signs 20 0x40a8a0658065a08450846052504240815061812082a681a6a4654265a16580658654815461544051) = box36647_14_gram376_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x40a8a0658065a08450846052504240815061812082a681a6a4654265a16580658654815461544051 box36647_14_gram376_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x40a8a0658065a08450846052504240815061812082a681a6 box36647_14_gram376_run8_eq (box36647_14_gram376_run16_eq))

def box36647_14_gram376 : Tree 11 := .close 20 0x40a8a0658065a08450846052504240815061812082a681a6a4654265a16580658654815461544051
private theorem box36647_14_gram376_checked : box36647_14_gram376.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram375_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram376_run (by decide +kernel)

private def box36647_14_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram375_right.bind (run row36647Orientation.signs 8 0x40a84085a06580654065a084508460525042408140515021812050848254215440818061405150218120821085a682a681a6a4654265a16521658065865481546154))).map Grid.toRows)
private def box36647_14_gram377_run0 : Option (Grid 11) := box36647_14_gram377_run0Rows.map Grid.ofRows
private theorem box36647_14_gram377_run0_eq : (box36647_14_gram375_right.bind (run row36647Orientation.signs 8 0x40a84085a06580654065a084508460525042408140515021812050848254215440818061405150218120821085a682a681a6a4654265a16521658065865481546154)) = box36647_14_gram377_run0 := by decide +kernel

private def box36647_14_gram377_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram377_run0.bind (run row36647Orientation.signs 8 0x40a84085a06580654065a084508460525042408140515021812050848254215440818061405150218120821085a682a681a6))).map Grid.toRows)
private def box36647_14_gram377_run8 : Option (Grid 11) := box36647_14_gram377_run8Rows.map Grid.ofRows
private theorem box36647_14_gram377_run8_eq : (box36647_14_gram377_run0.bind (run row36647Orientation.signs 8 0x40a84085a06580654065a084508460525042408140515021812050848254215440818061405150218120821085a682a681a6)) = box36647_14_gram377_run8 := by decide +kernel

private def box36647_14_gram377_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram377_run8.bind (run row36647Orientation.signs 8 0x40a84085a06580654065a08450846052504240814051502181205084825421544081))).map Grid.toRows)
private def box36647_14_gram377_run16 : Option (Grid 11) := box36647_14_gram377_run16Rows.map Grid.ofRows
private theorem box36647_14_gram377_run16_eq : (box36647_14_gram377_run8.bind (run row36647Orientation.signs 8 0x40a84085a06580654065a08450846052504240814051502181205084825421544081)) = box36647_14_gram377_run16 := by decide +kernel

private def box36647_14_gram377_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram377_run16.bind (run row36647Orientation.signs 8 0x40a84085a06580654065a084508460525042))).map Grid.toRows)
private def box36647_14_gram377_run24 : Option (Grid 11) := box36647_14_gram377_run24Rows.map Grid.ofRows
private theorem box36647_14_gram377_run24_eq : (box36647_14_gram377_run16.bind (run row36647Orientation.signs 8 0x40a84085a06580654065a084508460525042)) = box36647_14_gram377_run24 := by decide +kernel

private def box36647_14_gram377_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram377_run24.bind (run row36647Orientation.signs 1 0x40a8))).map Grid.toRows)
private def box36647_14_gram377_run32 : Option (Grid 11) := box36647_14_gram377_run32Rows.map Grid.ofRows
private theorem box36647_14_gram377_run32_eq : (box36647_14_gram377_run24.bind (run row36647Orientation.signs 1 0x40a8)) = box36647_14_gram377_run32 := by decide +kernel

private theorem box36647_14_gram377_run : box36647_14_gram375_right.bind (run row36647Orientation.signs 33 0x40a84085a06580654065a084508460525042408140515021812050848254215440818061405150218120821085a682a681a6a4654265a16521658065865481546154) = box36647_14_gram377_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x40a84085a06580654065a084508460525042408140515021812050848254215440818061405150218120821085a682a681a6a4654265a16521658065865481546154 box36647_14_gram377_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x40a84085a06580654065a084508460525042408140515021812050848254215440818061405150218120821085a682a681a6 box36647_14_gram377_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x40a84085a06580654065a08450846052504240814051502181205084825421544081 box36647_14_gram377_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x40a84085a06580654065a084508460525042 box36647_14_gram377_run24_eq (box36647_14_gram377_run32_eq))))

def box36647_14_gram377 : Tree 11 := .close 33 0x40a84085a06580654065a084508460525042408140515021812050848254215440818061405150218120821085a682a681a6a4654265a16521658065865481546154
private theorem box36647_14_gram377_checked : box36647_14_gram377.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram375_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram377_run (by decide +kernel)

def box36647_14_gram375 : Tree 11 := .split 24 0x85a6865485a6865485a6865485a68654506185a686546052506185a66154619486549154615285a6a265216595646154 4 5 (21905282244463) box36647_14_gram376 box36647_14_gram377
private theorem box36647_14_gram375_checked : box36647_14_gram375.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram374_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram375_run box36647_14_gram375_left_eq box36647_14_gram375_right_eq box36647_14_gram376_checked box36647_14_gram377_checked

private def box36647_14_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram374_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a686a49276a465a265956450627652a052))).map Grid.toRows)
private def box36647_14_gram378_run0 : Option (Grid 11) := box36647_14_gram378_run0Rows.map Grid.ofRows
private theorem box36647_14_gram378_run0_eq : (box36647_14_gram374_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a686a49276a465a265956450627652a052)) = box36647_14_gram378_run0 := by decide +kernel

private def box36647_14_gram378_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram378_run0.bind (run row36647Orientation.signs 7 0x85a6865485a6865485a6865485a6))).map Grid.toRows)
private def box36647_14_gram378_run8 : Option (Grid 11) := box36647_14_gram378_run8Rows.map Grid.ofRows
private theorem box36647_14_gram378_run8_eq : (box36647_14_gram378_run0.bind (run row36647Orientation.signs 7 0x85a6865485a6865485a6865485a6)) = box36647_14_gram378_run8 := by decide +kernel

private theorem box36647_14_gram378_run : box36647_14_gram374_right.bind (run row36647Orientation.signs 15 0x85a6865485a6865485a6865485a686a49276a465a265956450627652a052) = box36647_14_gram378_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x85a6865485a6865485a6865485a686a49276a465a265956450627652a052 box36647_14_gram378_run0_eq (box36647_14_gram378_run8_eq)

private def box36647_14_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram378_run8 0 0 4 5 (21905282244463) false).map Grid.toRows)
private def box36647_14_gram378_left : Option (Grid 11) := box36647_14_gram378_leftRows.map Grid.ofRows
private theorem box36647_14_gram378_left_eq : splitChild? row36647Orientation.signs box36647_14_gram378_run8 0 0 4 5 (21905282244463) false = box36647_14_gram378_left := by decide +kernel

private def box36647_14_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram378_run8 0 0 4 5 (21905282244463) true).map Grid.toRows)
private def box36647_14_gram378_right : Option (Grid 11) := box36647_14_gram378_rightRows.map Grid.ofRows
private theorem box36647_14_gram378_right_eq : splitChild? row36647Orientation.signs box36647_14_gram378_run8 0 0 4 5 (21905282244463) true = box36647_14_gram378_right := by decide +kernel

private def box36647_14_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram378_left.bind (run row36647Orientation.signs 8 0x40a84085a0654065a0845084605250424081806150618120821085a681a62165806586548254615485a66194865491546052506185a682a6a46542656194956486549154815461544051))).map Grid.toRows)
private def box36647_14_gram379_run0 : Option (Grid 11) := box36647_14_gram379_run0Rows.map Grid.ofRows
private theorem box36647_14_gram379_run0_eq : (box36647_14_gram378_left.bind (run row36647Orientation.signs 8 0x40a84085a0654065a0845084605250424081806150618120821085a681a62165806586548254615485a66194865491546052506185a682a6a46542656194956486549154815461544051)) = box36647_14_gram379_run0 := by decide +kernel

private def box36647_14_gram379_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram379_run0.bind (run row36647Orientation.signs 8 0x40a84085a0654065a0845084605250424081806150618120821085a681a62165806586548254615485a66194865491546052506185a682a6a465))).map Grid.toRows)
private def box36647_14_gram379_run8 : Option (Grid 11) := box36647_14_gram379_run8Rows.map Grid.ofRows
private theorem box36647_14_gram379_run8_eq : (box36647_14_gram379_run0.bind (run row36647Orientation.signs 8 0x40a84085a0654065a0845084605250424081806150618120821085a681a62165806586548254615485a66194865491546052506185a682a6a465)) = box36647_14_gram379_run8 := by decide +kernel

private def box36647_14_gram379_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram379_run8.bind (run row36647Orientation.signs 8 0x40a84085a0654065a0845084605250424081806150618120821085a681a62165806586548254615485a6))).map Grid.toRows)
private def box36647_14_gram379_run16 : Option (Grid 11) := box36647_14_gram379_run16Rows.map Grid.ofRows
private theorem box36647_14_gram379_run16_eq : (box36647_14_gram379_run8.bind (run row36647Orientation.signs 8 0x40a84085a0654065a0845084605250424081806150618120821085a681a62165806586548254615485a6)) = box36647_14_gram379_run16 := by decide +kernel

private def box36647_14_gram379_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram379_run16.bind (run row36647Orientation.signs 8 0x40a84085a0654065a08450846052504240818061506181208210))).map Grid.toRows)
private def box36647_14_gram379_run24 : Option (Grid 11) := box36647_14_gram379_run24Rows.map Grid.ofRows
private theorem box36647_14_gram379_run24_eq : (box36647_14_gram379_run16.bind (run row36647Orientation.signs 8 0x40a84085a0654065a08450846052504240818061506181208210)) = box36647_14_gram379_run24 := by decide +kernel

private def box36647_14_gram379_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram379_run24.bind (run row36647Orientation.signs 5 0x40a84085a0654065a084))).map Grid.toRows)
private def box36647_14_gram379_run32 : Option (Grid 11) := box36647_14_gram379_run32Rows.map Grid.ofRows
private theorem box36647_14_gram379_run32_eq : (box36647_14_gram379_run24.bind (run row36647Orientation.signs 5 0x40a84085a0654065a084)) = box36647_14_gram379_run32 := by decide +kernel

private theorem box36647_14_gram379_run : box36647_14_gram378_left.bind (run row36647Orientation.signs 37 0x40a84085a0654065a0845084605250424081806150618120821085a681a62165806586548254615485a66194865491546052506185a682a6a46542656194956486549154815461544051) = box36647_14_gram379_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x40a84085a0654065a0845084605250424081806150618120821085a681a62165806586548254615485a66194865491546052506185a682a6a46542656194956486549154815461544051 box36647_14_gram379_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x40a84085a0654065a0845084605250424081806150618120821085a681a62165806586548254615485a66194865491546052506185a682a6a465 box36647_14_gram379_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x40a84085a0654065a0845084605250424081806150618120821085a681a62165806586548254615485a6 box36647_14_gram379_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x40a84085a0654065a08450846052504240818061506181208210 box36647_14_gram379_run24_eq (box36647_14_gram379_run32_eq))))

def box36647_14_gram379 : Tree 11 := .close 37 0x40a84085a0654065a0845084605250424081806150618120821085a681a62165806586548254615485a66194865491546052506185a682a6a46542656194956486549154815461544051
private theorem box36647_14_gram379_checked : box36647_14_gram379.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram378_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram379_run (by decide +kernel)

private def box36647_14_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram378_right.bind (run row36647Orientation.signs 8 0x50415021402121a0a098a08490544081405190418041812090a1a0615061405180418120821082a9806598546052a961506140515021821085a681a6a1658065865492549154615421546052506185a6a986426521656194956498548654915481546154))).map Grid.toRows)
private def box36647_14_gram380_run0 : Option (Grid 11) := box36647_14_gram380_run0Rows.map Grid.ofRows
private theorem box36647_14_gram380_run0_eq : (box36647_14_gram378_right.bind (run row36647Orientation.signs 8 0x50415021402121a0a098a08490544081405190418041812090a1a0615061405180418120821082a9806598546052a961506140515021821085a681a6a1658065865492549154615421546052506185a6a986426521656194956498548654915481546154)) = box36647_14_gram380_run0 := by decide +kernel

private def box36647_14_gram380_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram380_run0.bind (run row36647Orientation.signs 8 0x50415021402121a0a098a08490544081405190418041812090a1a0615061405180418120821082a9806598546052a961506140515021821085a681a6a1658065865492549154615421546052506185a6a9864265))).map Grid.toRows)
private def box36647_14_gram380_run8 : Option (Grid 11) := box36647_14_gram380_run8Rows.map Grid.ofRows
private theorem box36647_14_gram380_run8_eq : (box36647_14_gram380_run0.bind (run row36647Orientation.signs 8 0x50415021402121a0a098a08490544081405190418041812090a1a0615061405180418120821082a9806598546052a961506140515021821085a681a6a1658065865492549154615421546052506185a6a9864265)) = box36647_14_gram380_run8 := by decide +kernel

private def box36647_14_gram380_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram380_run8.bind (run row36647Orientation.signs 8 0x50415021402121a0a098a08490544081405190418041812090a1a0615061405180418120821082a9806598546052a961506140515021821085a681a6a165806586549254))).map Grid.toRows)
private def box36647_14_gram380_run16 : Option (Grid 11) := box36647_14_gram380_run16Rows.map Grid.ofRows
private theorem box36647_14_gram380_run16_eq : (box36647_14_gram380_run8.bind (run row36647Orientation.signs 8 0x50415021402121a0a098a08490544081405190418041812090a1a0615061405180418120821082a9806598546052a961506140515021821085a681a6a165806586549254)) = box36647_14_gram380_run16 := by decide +kernel

private def box36647_14_gram380_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram380_run16.bind (run row36647Orientation.signs 8 0x50415021402121a0a098a08490544081405190418041812090a1a0615061405180418120821082a9806598546052a96150614051))).map Grid.toRows)
private def box36647_14_gram380_run24 : Option (Grid 11) := box36647_14_gram380_run24Rows.map Grid.ofRows
private theorem box36647_14_gram380_run24_eq : (box36647_14_gram380_run16.bind (run row36647Orientation.signs 8 0x50415021402121a0a098a08490544081405190418041812090a1a0615061405180418120821082a9806598546052a96150614051)) = box36647_14_gram380_run24 := by decide +kernel

private def box36647_14_gram380_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram380_run24.bind (run row36647Orientation.signs 8 0x50415021402121a0a098a08490544081405190418041812090a1a0615061405180418120))).map Grid.toRows)
private def box36647_14_gram380_run32 : Option (Grid 11) := box36647_14_gram380_run32Rows.map Grid.ofRows
private theorem box36647_14_gram380_run32_eq : (box36647_14_gram380_run24.bind (run row36647Orientation.signs 8 0x50415021402121a0a098a08490544081405190418041812090a1a0615061405180418120)) = box36647_14_gram380_run32 := by decide +kernel

private def box36647_14_gram380_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram380_run32.bind (run row36647Orientation.signs 8 0x50415021402121a0a098a0849054408140519041))).map Grid.toRows)
private def box36647_14_gram380_run40 : Option (Grid 11) := box36647_14_gram380_run40Rows.map Grid.ofRows
private theorem box36647_14_gram380_run40_eq : (box36647_14_gram380_run32.bind (run row36647Orientation.signs 8 0x50415021402121a0a098a0849054408140519041)) = box36647_14_gram380_run40 := by decide +kernel

private def box36647_14_gram380_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram380_run40.bind (run row36647Orientation.signs 2 0x50415021))).map Grid.toRows)
private def box36647_14_gram380_run48 : Option (Grid 11) := box36647_14_gram380_run48Rows.map Grid.ofRows
private theorem box36647_14_gram380_run48_eq : (box36647_14_gram380_run40.bind (run row36647Orientation.signs 2 0x50415021)) = box36647_14_gram380_run48 := by decide +kernel

private theorem box36647_14_gram380_run : box36647_14_gram378_right.bind (run row36647Orientation.signs 50 0x50415021402121a0a098a08490544081405190418041812090a1a0615061405180418120821082a9806598546052a961506140515021821085a681a6a1658065865492549154615421546052506185a6a986426521656194956498548654915481546154) = box36647_14_gram380_run48 :=
  run_from_eq row36647Orientation.signs 8 42 0x50415021402121a0a098a08490544081405190418041812090a1a0615061405180418120821082a9806598546052a961506140515021821085a681a6a1658065865492549154615421546052506185a6a986426521656194956498548654915481546154 box36647_14_gram380_run0_eq (run_from_eq row36647Orientation.signs 8 34 0x50415021402121a0a098a08490544081405190418041812090a1a0615061405180418120821082a9806598546052a961506140515021821085a681a6a1658065865492549154615421546052506185a6a9864265 box36647_14_gram380_run8_eq (run_from_eq row36647Orientation.signs 8 26 0x50415021402121a0a098a08490544081405190418041812090a1a0615061405180418120821082a9806598546052a961506140515021821085a681a6a165806586549254 box36647_14_gram380_run16_eq (run_from_eq row36647Orientation.signs 8 18 0x50415021402121a0a098a08490544081405190418041812090a1a0615061405180418120821082a9806598546052a96150614051 box36647_14_gram380_run24_eq (run_from_eq row36647Orientation.signs 8 10 0x50415021402121a0a098a08490544081405190418041812090a1a0615061405180418120 box36647_14_gram380_run32_eq (run_from_eq row36647Orientation.signs 8 2 0x50415021402121a0a098a0849054408140519041 box36647_14_gram380_run40_eq (box36647_14_gram380_run48_eq))))))

def box36647_14_gram380 : Tree 11 := .close 50 0x50415021402121a0a098a08490544081405190418041812090a1a0615061405180418120821082a9806598546052a961506140515021821085a681a6a1658065865492549154615421546052506185a6a986426521656194956498548654915481546154
private theorem box36647_14_gram380_checked : box36647_14_gram380.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram378_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram380_run (by decide +kernel)

def box36647_14_gram378 : Tree 11 := .split 15 0x85a6865485a6865485a6865485a686a49276a465a265956450627652a052 4 5 (21905282244463) box36647_14_gram379 box36647_14_gram380
private theorem box36647_14_gram378_checked : box36647_14_gram378.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram374_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram378_run box36647_14_gram378_left_eq box36647_14_gram378_right_eq box36647_14_gram379_checked box36647_14_gram380_checked

def box36647_14_gram374 : Tree 11 := .split 5 0x21a66194915486949564 5 6 (139024183135517) box36647_14_gram375 box36647_14_gram378
private theorem box36647_14_gram374_checked : box36647_14_gram374.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram373_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram374_run box36647_14_gram374_left_eq box36647_14_gram374_right_eq box36647_14_gram375_checked box36647_14_gram378_checked

private def box36647_14_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram373_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6425121a686a46194915443a8a46598649564))).map Grid.toRows)
private def box36647_14_gram381_run0 : Option (Grid 11) := box36647_14_gram381_run0Rows.map Grid.ofRows
private theorem box36647_14_gram381_run0_eq : (box36647_14_gram373_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6425121a686a46194915443a8a46598649564)) = box36647_14_gram381_run0 := by decide +kernel

private def box36647_14_gram381_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram381_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a64251))).map Grid.toRows)
private def box36647_14_gram381_run8 : Option (Grid 11) := box36647_14_gram381_run8Rows.map Grid.ofRows
private theorem box36647_14_gram381_run8_eq : (box36647_14_gram381_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a64251)) = box36647_14_gram381_run8 := by decide +kernel

private def box36647_14_gram381_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram381_run8.bind (run row36647Orientation.signs 4 0x85a6865485a68654))).map Grid.toRows)
private def box36647_14_gram381_run16 : Option (Grid 11) := box36647_14_gram381_run16Rows.map Grid.ofRows
private theorem box36647_14_gram381_run16_eq : (box36647_14_gram381_run8.bind (run row36647Orientation.signs 4 0x85a6865485a68654)) = box36647_14_gram381_run16 := by decide +kernel

private theorem box36647_14_gram381_run : box36647_14_gram373_right.bind (run row36647Orientation.signs 20 0x85a6865485a6865485a6865485a6865485a6865485a6425121a686a46194915443a8a46598649564) = box36647_14_gram381_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x85a6865485a6865485a6865485a6865485a6865485a6425121a686a46194915443a8a46598649564 box36647_14_gram381_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x85a6865485a6865485a6865485a6865485a6865485a64251 box36647_14_gram381_run8_eq (box36647_14_gram381_run16_eq))

private def box36647_14_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram381_run16 0 0 5 6 (139024183135517) false).map Grid.toRows)
private def box36647_14_gram381_left : Option (Grid 11) := box36647_14_gram381_leftRows.map Grid.ofRows
private theorem box36647_14_gram381_left_eq : splitChild? row36647Orientation.signs box36647_14_gram381_run16 0 0 5 6 (139024183135517) false = box36647_14_gram381_left := by decide +kernel

private def box36647_14_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram381_run16 0 0 5 6 (139024183135517) true).map Grid.toRows)
private def box36647_14_gram381_right : Option (Grid 11) := box36647_14_gram381_rightRows.map Grid.ofRows
private theorem box36647_14_gram381_right_eq : splitChild? row36647Orientation.signs box36647_14_gram381_run16 0 0 5 6 (139024183135517) true = box36647_14_gram381_right := by decide +kernel

private def box36647_14_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram381_left.bind (run row36647Orientation.signs 8 0xa86286528230321085a682a686a532544382854282303120539793543254438232708210539785a682a6806586549354325470834382874285425342506132708210539785a682a68065865493547083438260528742506132708210539785a682a680658654708393826052874250613270821085a682a68065985486547083605287425061821085a682a681a6806586546052506185a692a68194a96486549254915460525061502185a67495a465a265426521659564865461546152))).map Grid.toRows)
private def box36647_14_gram382_run0 : Option (Grid 11) := box36647_14_gram382_run0Rows.map Grid.ofRows
private theorem box36647_14_gram382_run0_eq : (box36647_14_gram381_left.bind (run row36647Orientation.signs 8 0xa86286528230321085a682a686a532544382854282303120539793543254438232708210539785a682a6806586549354325470834382874285425342506132708210539785a682a68065865493547083438260528742506132708210539785a682a680658654708393826052874250613270821085a682a68065985486547083605287425061821085a682a681a6806586546052506185a692a68194a96486549254915460525061502185a67495a465a265426521659564865461546152)) = box36647_14_gram382_run0 := by decide +kernel

private def box36647_14_gram382_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram382_run0.bind (run row36647Orientation.signs 8 0xa86286528230321085a682a686a532544382854282303120539793543254438232708210539785a682a6806586549354325470834382874285425342506132708210539785a682a68065865493547083438260528742506132708210539785a682a680658654708393826052874250613270821085a682a68065985486547083605287425061821085a682a681a6806586546052506185a692a68194a96486549254915460525061502185a67495))).map Grid.toRows)
private def box36647_14_gram382_run8 : Option (Grid 11) := box36647_14_gram382_run8Rows.map Grid.ofRows
private theorem box36647_14_gram382_run8_eq : (box36647_14_gram382_run0.bind (run row36647Orientation.signs 8 0xa86286528230321085a682a686a532544382854282303120539793543254438232708210539785a682a6806586549354325470834382874285425342506132708210539785a682a68065865493547083438260528742506132708210539785a682a680658654708393826052874250613270821085a682a68065985486547083605287425061821085a682a681a6806586546052506185a692a68194a96486549254915460525061502185a67495)) = box36647_14_gram382_run8 := by decide +kernel

private def box36647_14_gram382_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram382_run8.bind (run row36647Orientation.signs 8 0xa86286528230321085a682a686a532544382854282303120539793543254438232708210539785a682a6806586549354325470834382874285425342506132708210539785a682a68065865493547083438260528742506132708210539785a682a680658654708393826052874250613270821085a682a68065985486547083605287425061821085a682a681a6806586546052506185a692a68194a964))).map Grid.toRows)
private def box36647_14_gram382_run16 : Option (Grid 11) := box36647_14_gram382_run16Rows.map Grid.ofRows
private theorem box36647_14_gram382_run16_eq : (box36647_14_gram382_run8.bind (run row36647Orientation.signs 8 0xa86286528230321085a682a686a532544382854282303120539793543254438232708210539785a682a6806586549354325470834382874285425342506132708210539785a682a68065865493547083438260528742506132708210539785a682a680658654708393826052874250613270821085a682a68065985486547083605287425061821085a682a681a6806586546052506185a692a68194a964)) = box36647_14_gram382_run16 := by decide +kernel

private def box36647_14_gram382_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram382_run16.bind (run row36647Orientation.signs 8 0xa86286528230321085a682a686a532544382854282303120539793543254438232708210539785a682a6806586549354325470834382874285425342506132708210539785a682a68065865493547083438260528742506132708210539785a682a680658654708393826052874250613270821085a682a68065985486547083605287425061821085a682a681a6))).map Grid.toRows)
private def box36647_14_gram382_run24 : Option (Grid 11) := box36647_14_gram382_run24Rows.map Grid.ofRows
private theorem box36647_14_gram382_run24_eq : (box36647_14_gram382_run16.bind (run row36647Orientation.signs 8 0xa86286528230321085a682a686a532544382854282303120539793543254438232708210539785a682a6806586549354325470834382874285425342506132708210539785a682a68065865493547083438260528742506132708210539785a682a680658654708393826052874250613270821085a682a68065985486547083605287425061821085a682a681a6)) = box36647_14_gram382_run24 := by decide +kernel

private def box36647_14_gram382_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram382_run24.bind (run row36647Orientation.signs 8 0xa86286528230321085a682a686a532544382854282303120539793543254438232708210539785a682a6806586549354325470834382874285425342506132708210539785a682a68065865493547083438260528742506132708210539785a682a680658654708393826052874250613270821085a682a6806598548654))).map Grid.toRows)
private def box36647_14_gram382_run32 : Option (Grid 11) := box36647_14_gram382_run32Rows.map Grid.ofRows
private theorem box36647_14_gram382_run32_eq : (box36647_14_gram382_run24.bind (run row36647Orientation.signs 8 0xa86286528230321085a682a686a532544382854282303120539793543254438232708210539785a682a6806586549354325470834382874285425342506132708210539785a682a68065865493547083438260528742506132708210539785a682a680658654708393826052874250613270821085a682a6806598548654)) = box36647_14_gram382_run32 := by decide +kernel

private def box36647_14_gram382_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram382_run32.bind (run row36647Orientation.signs 8 0xa86286528230321085a682a686a532544382854282303120539793543254438232708210539785a682a6806586549354325470834382874285425342506132708210539785a682a68065865493547083438260528742506132708210539785a682a6806586547083938260528742))).map Grid.toRows)
private def box36647_14_gram382_run40 : Option (Grid 11) := box36647_14_gram382_run40Rows.map Grid.ofRows
private theorem box36647_14_gram382_run40_eq : (box36647_14_gram382_run32.bind (run row36647Orientation.signs 8 0xa86286528230321085a682a686a532544382854282303120539793543254438232708210539785a682a6806586549354325470834382874285425342506132708210539785a682a68065865493547083438260528742506132708210539785a682a6806586547083938260528742)) = box36647_14_gram382_run40 := by decide +kernel

private def box36647_14_gram382_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram382_run40.bind (run row36647Orientation.signs 8 0xa86286528230321085a682a686a532544382854282303120539793543254438232708210539785a682a6806586549354325470834382874285425342506132708210539785a682a680658654935470834382605287425061327082105397))).map Grid.toRows)
private def box36647_14_gram382_run48 : Option (Grid 11) := box36647_14_gram382_run48Rows.map Grid.ofRows
private theorem box36647_14_gram382_run48_eq : (box36647_14_gram382_run40.bind (run row36647Orientation.signs 8 0xa86286528230321085a682a686a532544382854282303120539793543254438232708210539785a682a6806586549354325470834382874285425342506132708210539785a682a680658654935470834382605287425061327082105397)) = box36647_14_gram382_run48 := by decide +kernel

private def box36647_14_gram382_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram382_run48.bind (run row36647Orientation.signs 8 0xa86286528230321085a682a686a532544382854282303120539793543254438232708210539785a682a6806586549354325470834382874285425342506132708210539785a682a6806586549354))).map Grid.toRows)
private def box36647_14_gram382_run56 : Option (Grid 11) := box36647_14_gram382_run56Rows.map Grid.ofRows
private theorem box36647_14_gram382_run56_eq : (box36647_14_gram382_run48.bind (run row36647Orientation.signs 8 0xa86286528230321085a682a686a532544382854282303120539793543254438232708210539785a682a6806586549354325470834382874285425342506132708210539785a682a6806586549354)) = box36647_14_gram382_run56 := by decide +kernel

private def box36647_14_gram382_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram382_run56.bind (run row36647Orientation.signs 8 0xa86286528230321085a682a686a532544382854282303120539793543254438232708210539785a682a68065865493543254708343828742854253425061))).map Grid.toRows)
private def box36647_14_gram382_run64 : Option (Grid 11) := box36647_14_gram382_run64Rows.map Grid.ofRows
private theorem box36647_14_gram382_run64_eq : (box36647_14_gram382_run56.bind (run row36647Orientation.signs 8 0xa86286528230321085a682a686a532544382854282303120539793543254438232708210539785a682a68065865493543254708343828742854253425061)) = box36647_14_gram382_run64 := by decide +kernel

private def box36647_14_gram382_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram382_run64.bind (run row36647Orientation.signs 8 0xa86286528230321085a682a686a532544382854282303120539793543254438232708210539785a682a680658654))).map Grid.toRows)
private def box36647_14_gram382_run72 : Option (Grid 11) := box36647_14_gram382_run72Rows.map Grid.ofRows
private theorem box36647_14_gram382_run72_eq : (box36647_14_gram382_run64.bind (run row36647Orientation.signs 8 0xa86286528230321085a682a686a532544382854282303120539793543254438232708210539785a682a680658654)) = box36647_14_gram382_run72 := by decide +kernel

private def box36647_14_gram382_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram382_run72.bind (run row36647Orientation.signs 8 0xa86286528230321085a682a686a532544382854282303120539793543254))).map Grid.toRows)
private def box36647_14_gram382_run80 : Option (Grid 11) := box36647_14_gram382_run80Rows.map Grid.ofRows
private theorem box36647_14_gram382_run80_eq : (box36647_14_gram382_run72.bind (run row36647Orientation.signs 8 0xa86286528230321085a682a686a532544382854282303120539793543254)) = box36647_14_gram382_run80 := by decide +kernel

private def box36647_14_gram382_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram382_run80.bind (run row36647Orientation.signs 7 0xa86286528230321085a682a686a5))).map Grid.toRows)
private def box36647_14_gram382_run88 : Option (Grid 11) := box36647_14_gram382_run88Rows.map Grid.ofRows
private theorem box36647_14_gram382_run88_eq : (box36647_14_gram382_run80.bind (run row36647Orientation.signs 7 0xa86286528230321085a682a686a5)) = box36647_14_gram382_run88 := by decide +kernel

private theorem box36647_14_gram382_run : box36647_14_gram381_left.bind (run row36647Orientation.signs 95 0xa86286528230321085a682a686a532544382854282303120539793543254438232708210539785a682a6806586549354325470834382874285425342506132708210539785a682a68065865493547083438260528742506132708210539785a682a680658654708393826052874250613270821085a682a68065985486547083605287425061821085a682a681a6806586546052506185a692a68194a96486549254915460525061502185a67495a465a265426521659564865461546152) = box36647_14_gram382_run88 :=
  run_from_eq row36647Orientation.signs 8 87 0xa86286528230321085a682a686a532544382854282303120539793543254438232708210539785a682a6806586549354325470834382874285425342506132708210539785a682a68065865493547083438260528742506132708210539785a682a680658654708393826052874250613270821085a682a68065985486547083605287425061821085a682a681a6806586546052506185a692a68194a96486549254915460525061502185a67495a465a265426521659564865461546152 box36647_14_gram382_run0_eq (run_from_eq row36647Orientation.signs 8 79 0xa86286528230321085a682a686a532544382854282303120539793543254438232708210539785a682a6806586549354325470834382874285425342506132708210539785a682a68065865493547083438260528742506132708210539785a682a680658654708393826052874250613270821085a682a68065985486547083605287425061821085a682a681a6806586546052506185a692a68194a96486549254915460525061502185a67495 box36647_14_gram382_run8_eq (run_from_eq row36647Orientation.signs 8 71 0xa86286528230321085a682a686a532544382854282303120539793543254438232708210539785a682a6806586549354325470834382874285425342506132708210539785a682a68065865493547083438260528742506132708210539785a682a680658654708393826052874250613270821085a682a68065985486547083605287425061821085a682a681a6806586546052506185a692a68194a964 box36647_14_gram382_run16_eq (run_from_eq row36647Orientation.signs 8 63 0xa86286528230321085a682a686a532544382854282303120539793543254438232708210539785a682a6806586549354325470834382874285425342506132708210539785a682a68065865493547083438260528742506132708210539785a682a680658654708393826052874250613270821085a682a68065985486547083605287425061821085a682a681a6 box36647_14_gram382_run24_eq (run_from_eq row36647Orientation.signs 8 55 0xa86286528230321085a682a686a532544382854282303120539793543254438232708210539785a682a6806586549354325470834382874285425342506132708210539785a682a68065865493547083438260528742506132708210539785a682a680658654708393826052874250613270821085a682a6806598548654 box36647_14_gram382_run32_eq (run_from_eq row36647Orientation.signs 8 47 0xa86286528230321085a682a686a532544382854282303120539793543254438232708210539785a682a6806586549354325470834382874285425342506132708210539785a682a68065865493547083438260528742506132708210539785a682a6806586547083938260528742 box36647_14_gram382_run40_eq (run_from_eq row36647Orientation.signs 8 39 0xa86286528230321085a682a686a532544382854282303120539793543254438232708210539785a682a6806586549354325470834382874285425342506132708210539785a682a680658654935470834382605287425061327082105397 box36647_14_gram382_run48_eq (run_from_eq row36647Orientation.signs 8 31 0xa86286528230321085a682a686a532544382854282303120539793543254438232708210539785a682a6806586549354325470834382874285425342506132708210539785a682a6806586549354 box36647_14_gram382_run56_eq (run_from_eq row36647Orientation.signs 8 23 0xa86286528230321085a682a686a532544382854282303120539793543254438232708210539785a682a68065865493543254708343828742854253425061 box36647_14_gram382_run64_eq (run_from_eq row36647Orientation.signs 8 15 0xa86286528230321085a682a686a532544382854282303120539793543254438232708210539785a682a680658654 box36647_14_gram382_run72_eq (run_from_eq row36647Orientation.signs 8 7 0xa86286528230321085a682a686a532544382854282303120539793543254 box36647_14_gram382_run80_eq (box36647_14_gram382_run88_eq)))))))))))

def box36647_14_gram382 : Tree 11 := .close 95 0xa86286528230321085a682a686a532544382854282303120539793543254438232708210539785a682a6806586549354325470834382874285425342506132708210539785a682a68065865493547083438260528742506132708210539785a682a680658654708393826052874250613270821085a682a68065985486547083605287425061821085a682a681a6806586546052506185a692a68194a96486549254915460525061502185a67495a465a265426521659564865461546152
private theorem box36647_14_gram382_checked : box36647_14_gram382.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram381_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram382_run (by decide +kernel)

private def box36647_14_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram381_right.bind (run row36647Orientation.signs 8 0x85a68654506185a686546052506185a68654615285a621658654615485a66194a9649154a26542659564a0626052))).map Grid.toRows)
private def box36647_14_gram383_run0 : Option (Grid 11) := box36647_14_gram383_run0Rows.map Grid.ofRows
private theorem box36647_14_gram383_run0_eq : (box36647_14_gram381_right.bind (run row36647Orientation.signs 8 0x85a68654506185a686546052506185a68654615285a621658654615485a66194a9649154a26542659564a0626052)) = box36647_14_gram383_run0 := by decide +kernel

private def box36647_14_gram383_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram383_run0.bind (run row36647Orientation.signs 8 0x85a68654506185a686546052506185a68654615285a621658654615485a6))).map Grid.toRows)
private def box36647_14_gram383_run8 : Option (Grid 11) := box36647_14_gram383_run8Rows.map Grid.ofRows
private theorem box36647_14_gram383_run8_eq : (box36647_14_gram383_run0.bind (run row36647Orientation.signs 8 0x85a68654506185a686546052506185a68654615285a621658654615485a6)) = box36647_14_gram383_run8 := by decide +kernel

private def box36647_14_gram383_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram383_run8.bind (run row36647Orientation.signs 7 0x85a68654506185a6865460525061))).map Grid.toRows)
private def box36647_14_gram383_run16 : Option (Grid 11) := box36647_14_gram383_run16Rows.map Grid.ofRows
private theorem box36647_14_gram383_run16_eq : (box36647_14_gram383_run8.bind (run row36647Orientation.signs 7 0x85a68654506185a6865460525061)) = box36647_14_gram383_run16 := by decide +kernel

private theorem box36647_14_gram383_run : box36647_14_gram381_right.bind (run row36647Orientation.signs 23 0x85a68654506185a686546052506185a68654615285a621658654615485a66194a9649154a26542659564a0626052) = box36647_14_gram383_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x85a68654506185a686546052506185a68654615285a621658654615485a66194a9649154a26542659564a0626052 box36647_14_gram383_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x85a68654506185a686546052506185a68654615285a621658654615485a6 box36647_14_gram383_run8_eq (box36647_14_gram383_run16_eq))

private def box36647_14_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram383_run16 0 0 4 5 (21905282244463) false).map Grid.toRows)
private def box36647_14_gram383_left : Option (Grid 11) := box36647_14_gram383_leftRows.map Grid.ofRows
private theorem box36647_14_gram383_left_eq : splitChild? row36647Orientation.signs box36647_14_gram383_run16 0 0 4 5 (21905282244463) false = box36647_14_gram383_left := by decide +kernel

private def box36647_14_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram383_run16 0 0 4 5 (21905282244463) true).map Grid.toRows)
private def box36647_14_gram383_right : Option (Grid 11) := box36647_14_gram383_rightRows.map Grid.ofRows
private theorem box36647_14_gram383_right_eq : splitChild? row36647Orientation.signs box36647_14_gram383_run16 0 0 4 5 (21905282244463) true = box36647_14_gram383_right := by decide +kernel

private def box36647_14_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram383_left.bind (run row36647Orientation.signs 8 0xa054a482821081a6a165806586548254815485425061821085a682a681a6426580658654815461544251))).map Grid.toRows)
private def box36647_14_gram384_run0 : Option (Grid 11) := box36647_14_gram384_run0Rows.map Grid.ofRows
private theorem box36647_14_gram384_run0_eq : (box36647_14_gram383_left.bind (run row36647Orientation.signs 8 0xa054a482821081a6a165806586548254815485425061821085a682a681a6426580658654815461544251)) = box36647_14_gram384_run0 := by decide +kernel

private def box36647_14_gram384_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram384_run0.bind (run row36647Orientation.signs 8 0xa054a482821081a6a165806586548254815485425061821085a6))).map Grid.toRows)
private def box36647_14_gram384_run8 : Option (Grid 11) := box36647_14_gram384_run8Rows.map Grid.ofRows
private theorem box36647_14_gram384_run8_eq : (box36647_14_gram384_run0.bind (run row36647Orientation.signs 8 0xa054a482821081a6a165806586548254815485425061821085a6)) = box36647_14_gram384_run8 := by decide +kernel

private def box36647_14_gram384_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram384_run8.bind (run row36647Orientation.signs 5 0xa054a482821081a6a165))).map Grid.toRows)
private def box36647_14_gram384_run16 : Option (Grid 11) := box36647_14_gram384_run16Rows.map Grid.ofRows
private theorem box36647_14_gram384_run16_eq : (box36647_14_gram384_run8.bind (run row36647Orientation.signs 5 0xa054a482821081a6a165)) = box36647_14_gram384_run16 := by decide +kernel

private theorem box36647_14_gram384_run : box36647_14_gram383_left.bind (run row36647Orientation.signs 21 0xa054a482821081a6a165806586548254815485425061821085a682a681a6426580658654815461544251) = box36647_14_gram384_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0xa054a482821081a6a165806586548254815485425061821085a682a681a6426580658654815461544251 box36647_14_gram384_run0_eq (run_from_eq row36647Orientation.signs 8 5 0xa054a482821081a6a165806586548254815485425061821085a6 box36647_14_gram384_run8_eq (box36647_14_gram384_run16_eq))

def box36647_14_gram384 : Tree 11 := .close 21 0xa054a482821081a6a165806586548254815485425061821085a682a681a6426580658654815461544251
private theorem box36647_14_gram384_checked : box36647_14_gram384.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram383_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram384_run (by decide +kernel)

private def box36647_14_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram383_right.bind (run row36647Orientation.signs 8 0x40a84085508485424081804150418120821082a940a88065985481548542a961a06150614051821082a985a680659854865492549154a452615260525061821085a681a64265a1658065956486548154615421544251))).map Grid.toRows)
private def box36647_14_gram385_run0 : Option (Grid 11) := box36647_14_gram385_run0Rows.map Grid.ofRows
private theorem box36647_14_gram385_run0_eq : (box36647_14_gram383_right.bind (run row36647Orientation.signs 8 0x40a84085508485424081804150418120821082a940a88065985481548542a961a06150614051821082a985a680659854865492549154a452615260525061821085a681a64265a1658065956486548154615421544251)) = box36647_14_gram385_run0 := by decide +kernel

private def box36647_14_gram385_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram385_run0.bind (run row36647Orientation.signs 8 0x40a84085508485424081804150418120821082a940a88065985481548542a961a06150614051821082a985a680659854865492549154a452615260525061821085a681a64265))).map Grid.toRows)
private def box36647_14_gram385_run8 : Option (Grid 11) := box36647_14_gram385_run8Rows.map Grid.ofRows
private theorem box36647_14_gram385_run8_eq : (box36647_14_gram385_run0.bind (run row36647Orientation.signs 8 0x40a84085508485424081804150418120821082a940a88065985481548542a961a06150614051821082a985a680659854865492549154a452615260525061821085a681a64265)) = box36647_14_gram385_run8 := by decide +kernel

private def box36647_14_gram385_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram385_run8.bind (run row36647Orientation.signs 8 0x40a84085508485424081804150418120821082a940a88065985481548542a961a06150614051821082a985a680659854865492549154))).map Grid.toRows)
private def box36647_14_gram385_run16 : Option (Grid 11) := box36647_14_gram385_run16Rows.map Grid.ofRows
private theorem box36647_14_gram385_run16_eq : (box36647_14_gram385_run8.bind (run row36647Orientation.signs 8 0x40a84085508485424081804150418120821082a940a88065985481548542a961a06150614051821082a985a680659854865492549154)) = box36647_14_gram385_run16 := by decide +kernel

private def box36647_14_gram385_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram385_run16.bind (run row36647Orientation.signs 8 0x40a84085508485424081804150418120821082a940a88065985481548542a961a06150614051))).map Grid.toRows)
private def box36647_14_gram385_run24 : Option (Grid 11) := box36647_14_gram385_run24Rows.map Grid.ofRows
private theorem box36647_14_gram385_run24_eq : (box36647_14_gram385_run16.bind (run row36647Orientation.signs 8 0x40a84085508485424081804150418120821082a940a88065985481548542a961a06150614051)) = box36647_14_gram385_run24 := by decide +kernel

private def box36647_14_gram385_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram385_run24.bind (run row36647Orientation.signs 8 0x40a84085508485424081804150418120821082a940a8))).map Grid.toRows)
private def box36647_14_gram385_run32 : Option (Grid 11) := box36647_14_gram385_run32Rows.map Grid.ofRows
private theorem box36647_14_gram385_run32_eq : (box36647_14_gram385_run24.bind (run row36647Orientation.signs 8 0x40a84085508485424081804150418120821082a940a8)) = box36647_14_gram385_run32 := by decide +kernel

private def box36647_14_gram385_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram385_run32.bind (run row36647Orientation.signs 3 0x40a840855084))).map Grid.toRows)
private def box36647_14_gram385_run40 : Option (Grid 11) := box36647_14_gram385_run40Rows.map Grid.ofRows
private theorem box36647_14_gram385_run40_eq : (box36647_14_gram385_run32.bind (run row36647Orientation.signs 3 0x40a840855084)) = box36647_14_gram385_run40 := by decide +kernel

private theorem box36647_14_gram385_run : box36647_14_gram383_right.bind (run row36647Orientation.signs 43 0x40a84085508485424081804150418120821082a940a88065985481548542a961a06150614051821082a985a680659854865492549154a452615260525061821085a681a64265a1658065956486548154615421544251) = box36647_14_gram385_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x40a84085508485424081804150418120821082a940a88065985481548542a961a06150614051821082a985a680659854865492549154a452615260525061821085a681a64265a1658065956486548154615421544251 box36647_14_gram385_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x40a84085508485424081804150418120821082a940a88065985481548542a961a06150614051821082a985a680659854865492549154a452615260525061821085a681a64265 box36647_14_gram385_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x40a84085508485424081804150418120821082a940a88065985481548542a961a06150614051821082a985a680659854865492549154 box36647_14_gram385_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x40a84085508485424081804150418120821082a940a88065985481548542a961a06150614051 box36647_14_gram385_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x40a84085508485424081804150418120821082a940a8 box36647_14_gram385_run32_eq (box36647_14_gram385_run40_eq)))))

def box36647_14_gram385 : Tree 11 := .close 43 0x40a84085508485424081804150418120821082a940a88065985481548542a961a06150614051821082a985a680659854865492549154a452615260525061821085a681a64265a1658065956486548154615421544251
private theorem box36647_14_gram385_checked : box36647_14_gram385.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram383_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram385_run (by decide +kernel)

def box36647_14_gram383 : Tree 11 := .split 23 0x85a68654506185a686546052506185a68654615285a621658654615485a66194a9649154a26542659564a0626052 4 5 (21905282244463) box36647_14_gram384 box36647_14_gram385
private theorem box36647_14_gram383_checked : box36647_14_gram383.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram381_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram383_run box36647_14_gram383_left_eq box36647_14_gram383_right_eq box36647_14_gram384_checked box36647_14_gram385_checked

def box36647_14_gram381 : Tree 11 := .split 20 0x85a6865485a6865485a6865485a6865485a6865485a6425121a686a46194915443a8a46598649564 5 6 (139024183135517) box36647_14_gram382 box36647_14_gram383
private theorem box36647_14_gram381_checked : box36647_14_gram381.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram373_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram381_run box36647_14_gram381_left_eq box36647_14_gram381_right_eq box36647_14_gram382_checked box36647_14_gram383_checked

def box36647_14_gram373 : Tree 11 := .split 0 0x0 4 6 (-188337404563329) box36647_14_gram374 box36647_14_gram381
private theorem box36647_14_gram373_checked : box36647_14_gram373.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram365_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram373_run box36647_14_gram373_left_eq box36647_14_gram373_right_eq box36647_14_gram374_checked box36647_14_gram381_checked

def box36647_14_gram365 : Tree 11 := .split 3 0x42a6a2655062 4 5 (15741129565987) box36647_14_gram366 box36647_14_gram373
theorem box36647_14_gram365_checked : box36647_14_gram365.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram353_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram365_run box36647_14_gram365_left_eq box36647_14_gram365_right_eq box36647_14_gram366_checked box36647_14_gram373_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
