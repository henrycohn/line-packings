module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box15.Bounds

/-! # Gram checks for row 11434 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11434_15_gram20_run : box11434_15_gram4_right.bind (run row11434Orientation.signs 0 0x0) = box11434_15_gram4_right :=
  run_from_zero row11434Orientation.signs 0 box11434_15_gram4_right

private def box11434_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_15_gram4_right 0 0 5 6 (91078737204371) false).map Grid.toRows)
private def box11434_15_gram20_left : Option (Grid 12) := box11434_15_gram20_leftRows.map Grid.ofRows
private theorem box11434_15_gram20_left_eq : splitChild? row11434Orientation.signs box11434_15_gram4_right 0 0 5 6 (91078737204371) false = box11434_15_gram20_left := by decide +kernel

private def box11434_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_15_gram4_right 0 0 5 6 (91078737204371) true).map Grid.toRows)
private def box11434_15_gram20_right : Option (Grid 12) := box11434_15_gram20_rightRows.map Grid.ofRows
private theorem box11434_15_gram20_right_eq : splitChild? row11434Orientation.signs box11434_15_gram4_right 0 0 5 6 (91078737204371) true = box11434_15_gram20_right := by decide +kernel

private def box11434_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram20_left.bind (run row11434Orientation.signs 5 0x4031937243717465a265))).map Grid.toRows)
private def box11434_15_gram21_run0 : Option (Grid 12) := box11434_15_gram21_run0Rows.map Grid.ofRows
private theorem box11434_15_gram21_run0_eq : (box11434_15_gram20_left.bind (run row11434Orientation.signs 5 0x4031937243717465a265)) = box11434_15_gram21_run0 := by decide +kernel

private theorem box11434_15_gram21_run : box11434_15_gram20_left.bind (run row11434Orientation.signs 5 0x4031937243717465a265) = box11434_15_gram21_run0 :=
  box11434_15_gram21_run0_eq

private def box11434_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_15_gram21_run0 0 0 5 9 (81911822795831) false).map Grid.toRows)
private def box11434_15_gram21_left : Option (Grid 12) := box11434_15_gram21_leftRows.map Grid.ofRows
private theorem box11434_15_gram21_left_eq : splitChild? row11434Orientation.signs box11434_15_gram21_run0 0 0 5 9 (81911822795831) false = box11434_15_gram21_left := by decide +kernel

private def box11434_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_15_gram21_run0 0 0 5 9 (81911822795831) true).map Grid.toRows)
private def box11434_15_gram21_right : Option (Grid 12) := box11434_15_gram21_rightRows.map Grid.ofRows
private theorem box11434_15_gram21_right_eq : splitChild? row11434Orientation.signs box11434_15_gram21_run0 0 0 5 9 (81911822795831) true = box11434_15_gram21_right := by decide +kernel

private def box11434_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram21_left.bind (run row11434Orientation.signs 32 0x32412130432082ba32414031213043203241403121304320b2763241403121304320324140312130432032414031213043203241403121304320324140314320429542a664959265))).map Grid.toRows)
private def box11434_15_gram22_run0 : Option (Grid 12) := box11434_15_gram22_run0Rows.map Grid.ofRows
private theorem box11434_15_gram22_run0_eq : (box11434_15_gram21_left.bind (run row11434Orientation.signs 32 0x32412130432082ba32414031213043203241403121304320b2763241403121304320324140312130432032414031213043203241403121304320324140314320429542a664959265)) = box11434_15_gram22_run0 := by decide +kernel

private def box11434_15_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram22_run0.bind (run row11434Orientation.signs 4 0x32412130432082ba))).map Grid.toRows)
private def box11434_15_gram22_run32 : Option (Grid 12) := box11434_15_gram22_run32Rows.map Grid.ofRows
private theorem box11434_15_gram22_run32_eq : (box11434_15_gram22_run0.bind (run row11434Orientation.signs 4 0x32412130432082ba)) = box11434_15_gram22_run32 := by decide +kernel

private theorem box11434_15_gram22_run : box11434_15_gram21_left.bind (run row11434Orientation.signs 36 0x32412130432082ba32414031213043203241403121304320b2763241403121304320324140312130432032414031213043203241403121304320324140314320429542a664959265) = box11434_15_gram22_run32 :=
  run_from_eq row11434Orientation.signs 32 4 0x32412130432082ba32414031213043203241403121304320b2763241403121304320324140312130432032414031213043203241403121304320324140314320429542a664959265 box11434_15_gram22_run0_eq (box11434_15_gram22_run32_eq)

private def box11434_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_15_gram22_run32 0 0 5 6 (80878342995909) false).map Grid.toRows)
private def box11434_15_gram22_left : Option (Grid 12) := box11434_15_gram22_leftRows.map Grid.ofRows
private theorem box11434_15_gram22_left_eq : splitChild? row11434Orientation.signs box11434_15_gram22_run32 0 0 5 6 (80878342995909) false = box11434_15_gram22_left := by decide +kernel

private def box11434_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_15_gram22_run32 0 0 5 6 (80878342995909) true).map Grid.toRows)
private def box11434_15_gram22_right : Option (Grid 12) := box11434_15_gram22_rightRows.map Grid.ofRows
private theorem box11434_15_gram22_right_eq : splitChild? row11434Orientation.signs box11434_15_gram22_run32 0 0 5 6 (80878342995909) true = box11434_15_gram22_right := by decide +kernel

private def box11434_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram22_left.bind (run row11434Orientation.signs 32 0xa286869586a285a2865282312130321021838592324121304320321082bab2654265218381728732324140312130432082baba96b596b276769564954295a965a265926597323241403121304320))).map Grid.toRows)
private def box11434_15_gram23_run0 : Option (Grid 12) := box11434_15_gram23_run0Rows.map Grid.ofRows
private theorem box11434_15_gram23_run0_eq : (box11434_15_gram22_left.bind (run row11434Orientation.signs 32 0xa286869586a285a2865282312130321021838592324121304320321082bab2654265218381728732324140312130432082baba96b596b276769564954295a965a265926597323241403121304320)) = box11434_15_gram23_run0 := by decide +kernel

private def box11434_15_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram23_run0.bind (run row11434Orientation.signs 7 0xa286869586a285a2865282312130))).map Grid.toRows)
private def box11434_15_gram23_run32 : Option (Grid 12) := box11434_15_gram23_run32Rows.map Grid.ofRows
private theorem box11434_15_gram23_run32_eq : (box11434_15_gram23_run0.bind (run row11434Orientation.signs 7 0xa286869586a285a2865282312130)) = box11434_15_gram23_run32 := by decide +kernel

private theorem box11434_15_gram23_run : box11434_15_gram22_left.bind (run row11434Orientation.signs 39 0xa286869586a285a2865282312130321021838592324121304320321082bab2654265218381728732324140312130432082baba96b596b276769564954295a965a265926597323241403121304320) = box11434_15_gram23_run32 :=
  run_from_eq row11434Orientation.signs 32 7 0xa286869586a285a2865282312130321021838592324121304320321082bab2654265218381728732324140312130432082baba96b596b276769564954295a965a265926597323241403121304320 box11434_15_gram23_run0_eq (box11434_15_gram23_run32_eq)

def box11434_15_gram23 : Tree 12 := .close 39 0xa286869586a285a2865282312130321021838592324121304320321082bab2654265218381728732324140312130432082baba96b596b276769564954295a965a265926597323241403121304320
private theorem box11434_15_gram23_checked : box11434_15_gram23.checkToFrom row11434Orientation.signs (fun _ => false) box11434_15_gram22_left = true :=
  Tree.checkToFrom_close_eq box11434_15_gram23_run (by decide +kernel)

private def box11434_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram22_right.bind (run row11434Orientation.signs 32 0x219882a686a591a486a285a28592a982a152913281323241823121304320321082baa198b27676955194218393829132813232418231403121304320321082bab27697b57695a465426521839382817297328732324140312130432082ba92a6ba96b596b2768695769564954295a965a2659265879297324031))).map Grid.toRows)
private def box11434_15_gram24_run0 : Option (Grid 12) := box11434_15_gram24_run0Rows.map Grid.ofRows
private theorem box11434_15_gram24_run0_eq : (box11434_15_gram22_right.bind (run row11434Orientation.signs 32 0x219882a686a591a486a285a28592a982a152913281323241823121304320321082baa198b27676955194218393829132813232418231403121304320321082bab27697b57695a465426521839382817297328732324140312130432082ba92a6ba96b596b2768695769564954295a965a2659265879297324031)) = box11434_15_gram24_run0 := by decide +kernel

private def box11434_15_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram24_run0.bind (run row11434Orientation.signs 29 0x219882a686a591a486a285a28592a982a152913281323241823121304320321082baa198b2767695519421839382913281323241823140312130))).map Grid.toRows)
private def box11434_15_gram24_run32 : Option (Grid 12) := box11434_15_gram24_run32Rows.map Grid.ofRows
private theorem box11434_15_gram24_run32_eq : (box11434_15_gram24_run0.bind (run row11434Orientation.signs 29 0x219882a686a591a486a285a28592a982a152913281323241823121304320321082baa198b2767695519421839382913281323241823140312130)) = box11434_15_gram24_run32 := by decide +kernel

private theorem box11434_15_gram24_run : box11434_15_gram22_right.bind (run row11434Orientation.signs 61 0x219882a686a591a486a285a28592a982a152913281323241823121304320321082baa198b27676955194218393829132813232418231403121304320321082bab27697b57695a465426521839382817297328732324140312130432082ba92a6ba96b596b2768695769564954295a965a2659265879297324031) = box11434_15_gram24_run32 :=
  run_from_eq row11434Orientation.signs 32 29 0x219882a686a591a486a285a28592a982a152913281323241823121304320321082baa198b27676955194218393829132813232418231403121304320321082bab27697b57695a465426521839382817297328732324140312130432082ba92a6ba96b596b2768695769564954295a965a2659265879297324031 box11434_15_gram24_run0_eq (box11434_15_gram24_run32_eq)

def box11434_15_gram24 : Tree 12 := .close 61 0x219882a686a591a486a285a28592a982a152913281323241823121304320321082baa198b27676955194218393829132813232418231403121304320321082bab27697b57695a465426521839382817297328732324140312130432082ba92a6ba96b596b2768695769564954295a965a2659265879297324031
private theorem box11434_15_gram24_checked : box11434_15_gram24.checkToFrom row11434Orientation.signs (fun _ => false) box11434_15_gram22_right = true :=
  Tree.checkToFrom_close_eq box11434_15_gram24_run (by decide +kernel)

def box11434_15_gram22 : Tree 12 := .split 36 0x32412130432082ba32414031213043203241403121304320b2763241403121304320324140312130432032414031213043203241403121304320324140314320429542a664959265 5 6 (80878342995909) box11434_15_gram23 box11434_15_gram24
private theorem box11434_15_gram22_checked : box11434_15_gram22.checkToFrom row11434Orientation.signs (fun _ => false) box11434_15_gram21_left = true :=
  Tree.checkToFrom_split_eq box11434_15_gram22_run box11434_15_gram22_left_eq box11434_15_gram22_right_eq box11434_15_gram23_checked box11434_15_gram24_checked

private def box11434_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram21_right.bind (run row11434Orientation.signs 2 0x21303295))).map Grid.toRows)
private def box11434_15_gram25_run0 : Option (Grid 12) := box11434_15_gram25_run0Rows.map Grid.ofRows
private theorem box11434_15_gram25_run0_eq : (box11434_15_gram21_right.bind (run row11434Orientation.signs 2 0x21303295)) = box11434_15_gram25_run0 := by decide +kernel

private theorem box11434_15_gram25_run : box11434_15_gram21_right.bind (run row11434Orientation.signs 2 0x21303295) = box11434_15_gram25_run0 :=
  box11434_15_gram25_run0_eq

private def box11434_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_15_gram25_run0 0 0 5 6 (80878342995909) false).map Grid.toRows)
private def box11434_15_gram25_left : Option (Grid 12) := box11434_15_gram25_leftRows.map Grid.ofRows
private theorem box11434_15_gram25_left_eq : splitChild? row11434Orientation.signs box11434_15_gram25_run0 0 0 5 6 (80878342995909) false = box11434_15_gram25_left := by decide +kernel

private def box11434_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_15_gram25_run0 0 0 5 6 (80878342995909) true).map Grid.toRows)
private def box11434_15_gram25_right : Option (Grid 12) := box11434_15_gram25_rightRows.map Grid.ofRows
private theorem box11434_15_gram25_right_eq : splitChild? row11434Orientation.signs box11434_15_gram25_run0 0 0 5 6 (80878342995909) true = box11434_15_gram25_right := by decide +kernel

private def box11434_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram25_left.bind (run row11434Orientation.signs 32 0x32855394935485a2859253929382853232418231213043203210539421839382324140312130432032102183324140312130432081728732324140312130432082bab276324140312130432076b997b54265879232414031432042a6ba96b5966495a9659765a465a2659265))).map Grid.toRows)
private def box11434_15_gram26_run0 : Option (Grid 12) := box11434_15_gram26_run0Rows.map Grid.ofRows
private theorem box11434_15_gram26_run0_eq : (box11434_15_gram25_left.bind (run row11434Orientation.signs 32 0x32855394935485a2859253929382853232418231213043203210539421839382324140312130432032102183324140312130432081728732324140312130432082bab276324140312130432076b997b54265879232414031432042a6ba96b5966495a9659765a465a2659265)) = box11434_15_gram26_run0 := by decide +kernel

private def box11434_15_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram26_run0.bind (run row11434Orientation.signs 22 0x32855394935485a2859253929382853232418231213043203210539421839382324140312130432032102183))).map Grid.toRows)
private def box11434_15_gram26_run32 : Option (Grid 12) := box11434_15_gram26_run32Rows.map Grid.ofRows
private theorem box11434_15_gram26_run32_eq : (box11434_15_gram26_run0.bind (run row11434Orientation.signs 22 0x32855394935485a2859253929382853232418231213043203210539421839382324140312130432032102183)) = box11434_15_gram26_run32 := by decide +kernel

private theorem box11434_15_gram26_run : box11434_15_gram25_left.bind (run row11434Orientation.signs 54 0x32855394935485a2859253929382853232418231213043203210539421839382324140312130432032102183324140312130432081728732324140312130432082bab276324140312130432076b997b54265879232414031432042a6ba96b5966495a9659765a465a2659265) = box11434_15_gram26_run32 :=
  run_from_eq row11434Orientation.signs 32 22 0x32855394935485a2859253929382853232418231213043203210539421839382324140312130432032102183324140312130432081728732324140312130432082bab276324140312130432076b997b54265879232414031432042a6ba96b5966495a9659765a465a2659265 box11434_15_gram26_run0_eq (box11434_15_gram26_run32_eq)

def box11434_15_gram26 : Tree 12 := .close 54 0x32855394935485a2859253929382853232418231213043203210539421839382324140312130432032102183324140312130432081728732324140312130432082bab276324140312130432076b997b54265879232414031432042a6ba96b5966495a9659765a465a2659265
private theorem box11434_15_gram26_checked : box11434_15_gram26.checkToFrom row11434Orientation.signs (fun _ => false) box11434_15_gram25_left = true :=
  Tree.checkToFrom_close_eq box11434_15_gram26_run (by decide +kernel)

private def box11434_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram25_right.bind (run row11434Orientation.signs 32 0x82ba76b997b6324140312130432076b997b6324140312130432076b997b6324140312130432076b997b632414031432076b997b6b27640312130432076b997b6324140312130432076b997b632414031432076b997b64265879276b942a69765a465a265))).map Grid.toRows)
private def box11434_15_gram27_run0 : Option (Grid 12) := box11434_15_gram27_run0Rows.map Grid.ofRows
private theorem box11434_15_gram27_run0_eq : (box11434_15_gram25_right.bind (run row11434Orientation.signs 32 0x82ba76b997b6324140312130432076b997b6324140312130432076b997b6324140312130432076b997b632414031432076b997b6b27640312130432076b997b6324140312130432076b997b632414031432076b997b64265879276b942a69765a465a265)) = box11434_15_gram27_run0 := by decide +kernel

private def box11434_15_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram27_run0.bind (run row11434Orientation.signs 18 0x82ba76b997b6324140312130432076b997b6324140312130432076b997b6324140312130))).map Grid.toRows)
private def box11434_15_gram27_run32 : Option (Grid 12) := box11434_15_gram27_run32Rows.map Grid.ofRows
private theorem box11434_15_gram27_run32_eq : (box11434_15_gram27_run0.bind (run row11434Orientation.signs 18 0x82ba76b997b6324140312130432076b997b6324140312130432076b997b6324140312130)) = box11434_15_gram27_run32 := by decide +kernel

private theorem box11434_15_gram27_run : box11434_15_gram25_right.bind (run row11434Orientation.signs 50 0x82ba76b997b6324140312130432076b997b6324140312130432076b997b6324140312130432076b997b632414031432076b997b6b27640312130432076b997b6324140312130432076b997b632414031432076b997b64265879276b942a69765a465a265) = box11434_15_gram27_run32 :=
  run_from_eq row11434Orientation.signs 32 18 0x82ba76b997b6324140312130432076b997b6324140312130432076b997b6324140312130432076b997b632414031432076b997b6b27640312130432076b997b6324140312130432076b997b632414031432076b997b64265879276b942a69765a465a265 box11434_15_gram27_run0_eq (box11434_15_gram27_run32_eq)

private def box11434_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_15_gram27_run32 0 0 5 9 (90584397936202) false).map Grid.toRows)
private def box11434_15_gram27_left : Option (Grid 12) := box11434_15_gram27_leftRows.map Grid.ofRows
private theorem box11434_15_gram27_left_eq : splitChild? row11434Orientation.signs box11434_15_gram27_run32 0 0 5 9 (90584397936202) false = box11434_15_gram27_left := by decide +kernel

private def box11434_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_15_gram27_run32 0 0 5 9 (90584397936202) true).map Grid.toRows)
private def box11434_15_gram27_right : Option (Grid 12) := box11434_15_gram27_rightRows.map Grid.ofRows
private theorem box11434_15_gram27_right_eq : splitChild? row11434Orientation.signs box11434_15_gram27_run32 0 0 5 9 (90584397936202) true = box11434_15_gram27_right := by decide +kernel

private def box11434_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram27_left.bind (run row11434Orientation.signs 27 0x318281323241823121304320321082bab2762183324140312130432082ba76b997b6ba96b2764295a965926581723241403121304320))).map Grid.toRows)
private def box11434_15_gram28_run0 : Option (Grid 12) := box11434_15_gram28_run0Rows.map Grid.ofRows
private theorem box11434_15_gram28_run0_eq : (box11434_15_gram27_left.bind (run row11434Orientation.signs 27 0x318281323241823121304320321082bab2762183324140312130432082ba76b997b6ba96b2764295a965926581723241403121304320)) = box11434_15_gram28_run0 := by decide +kernel

private theorem box11434_15_gram28_run : box11434_15_gram27_left.bind (run row11434Orientation.signs 27 0x318281323241823121304320321082bab2762183324140312130432082ba76b997b6ba96b2764295a965926581723241403121304320) = box11434_15_gram28_run0 :=
  box11434_15_gram28_run0_eq

def box11434_15_gram28 : Tree 12 := .close 27 0x318281323241823121304320321082bab2762183324140312130432082ba76b997b6ba96b2764295a965926581723241403121304320
private theorem box11434_15_gram28_checked : box11434_15_gram28.checkToFrom row11434Orientation.signs (fun _ => false) box11434_15_gram27_left = true :=
  Tree.checkToFrom_close_eq box11434_15_gram28_run (by decide +kernel)

private def box11434_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram27_right.bind (run row11434Orientation.signs 32 0xa198a1759175a76551949754915451838592a15274329132813271323241823121304320321082ba76b997b6b27672a5a76553942183a79253929382324140312130432082ba76b997b6ba96b276769582954295a965976592658172))).map Grid.toRows)
private def box11434_15_gram29_run0 : Option (Grid 12) := box11434_15_gram29_run0Rows.map Grid.ofRows
private theorem box11434_15_gram29_run0_eq : (box11434_15_gram27_right.bind (run row11434Orientation.signs 32 0xa198a1759175a76551949754915451838592a15274329132813271323241823121304320321082ba76b997b6b27672a5a76553942183a79253929382324140312130432082ba76b997b6ba96b276769582954295a965976592658172)) = box11434_15_gram29_run0 := by decide +kernel

private def box11434_15_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram29_run0.bind (run row11434Orientation.signs 14 0xa198a1759175a76551949754915451838592a1527432913281327132))).map Grid.toRows)
private def box11434_15_gram29_run32 : Option (Grid 12) := box11434_15_gram29_run32Rows.map Grid.ofRows
private theorem box11434_15_gram29_run32_eq : (box11434_15_gram29_run0.bind (run row11434Orientation.signs 14 0xa198a1759175a76551949754915451838592a1527432913281327132)) = box11434_15_gram29_run32 := by decide +kernel

private theorem box11434_15_gram29_run : box11434_15_gram27_right.bind (run row11434Orientation.signs 46 0xa198a1759175a76551949754915451838592a15274329132813271323241823121304320321082ba76b997b6b27672a5a76553942183a79253929382324140312130432082ba76b997b6ba96b276769582954295a965976592658172) = box11434_15_gram29_run32 :=
  run_from_eq row11434Orientation.signs 32 14 0xa198a1759175a76551949754915451838592a15274329132813271323241823121304320321082ba76b997b6b27672a5a76553942183a79253929382324140312130432082ba76b997b6ba96b276769582954295a965976592658172 box11434_15_gram29_run0_eq (box11434_15_gram29_run32_eq)

def box11434_15_gram29 : Tree 12 := .close 46 0xa198a1759175a76551949754915451838592a15274329132813271323241823121304320321082ba76b997b6b27672a5a76553942183a79253929382324140312130432082ba76b997b6ba96b276769582954295a965976592658172
private theorem box11434_15_gram29_checked : box11434_15_gram29.checkToFrom row11434Orientation.signs (fun _ => false) box11434_15_gram27_right = true :=
  Tree.checkToFrom_close_eq box11434_15_gram29_run (by decide +kernel)

def box11434_15_gram27 : Tree 12 := .split 50 0x82ba76b997b6324140312130432076b997b6324140312130432076b997b6324140312130432076b997b632414031432076b997b6b27640312130432076b997b6324140312130432076b997b632414031432076b997b64265879276b942a69765a465a265 5 9 (90584397936202) box11434_15_gram28 box11434_15_gram29
private theorem box11434_15_gram27_checked : box11434_15_gram27.checkToFrom row11434Orientation.signs (fun _ => false) box11434_15_gram25_right = true :=
  Tree.checkToFrom_split_eq box11434_15_gram27_run box11434_15_gram27_left_eq box11434_15_gram27_right_eq box11434_15_gram28_checked box11434_15_gram29_checked

def box11434_15_gram25 : Tree 12 := .split 2 0x21303295 5 6 (80878342995909) box11434_15_gram26 box11434_15_gram27
private theorem box11434_15_gram25_checked : box11434_15_gram25.checkToFrom row11434Orientation.signs (fun _ => false) box11434_15_gram21_right = true :=
  Tree.checkToFrom_split_eq box11434_15_gram25_run box11434_15_gram25_left_eq box11434_15_gram25_right_eq box11434_15_gram26_checked box11434_15_gram27_checked

def box11434_15_gram21 : Tree 12 := .split 5 0x4031937243717465a265 5 9 (81911822795831) box11434_15_gram22 box11434_15_gram25
private theorem box11434_15_gram21_checked : box11434_15_gram21.checkToFrom row11434Orientation.signs (fun _ => false) box11434_15_gram20_left = true :=
  Tree.checkToFrom_split_eq box11434_15_gram21_run box11434_15_gram21_left_eq box11434_15_gram21_right_eq box11434_15_gram22_checked box11434_15_gram25_checked

private def box11434_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram20_right.bind (run row11434Orientation.signs 16 0x97b676b997b676b997b6403176b997b69372437176b997b697657465a2657654))).map Grid.toRows)
private def box11434_15_gram30_run0 : Option (Grid 12) := box11434_15_gram30_run0Rows.map Grid.ofRows
private theorem box11434_15_gram30_run0_eq : (box11434_15_gram20_right.bind (run row11434Orientation.signs 16 0x97b676b997b676b997b6403176b997b69372437176b997b697657465a2657654)) = box11434_15_gram30_run0 := by decide +kernel

private theorem box11434_15_gram30_run : box11434_15_gram20_right.bind (run row11434Orientation.signs 16 0x97b676b997b676b997b6403176b997b69372437176b997b697657465a2657654) = box11434_15_gram30_run0 :=
  box11434_15_gram30_run0_eq

private def box11434_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_15_gram30_run0 0 0 5 9 (81911822795831) false).map Grid.toRows)
private def box11434_15_gram30_left : Option (Grid 12) := box11434_15_gram30_leftRows.map Grid.ofRows
private theorem box11434_15_gram30_left_eq : splitChild? row11434Orientation.signs box11434_15_gram30_run0 0 0 5 9 (81911822795831) false = box11434_15_gram30_left := by decide +kernel

private def box11434_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_15_gram30_run0 0 0 5 9 (81911822795831) true).map Grid.toRows)
private def box11434_15_gram30_right : Option (Grid 12) := box11434_15_gram30_rightRows.map Grid.ofRows
private theorem box11434_15_gram30_right_eq : splitChild? row11434Orientation.signs box11434_15_gram30_run0 0 0 5 9 (81911822795831) true = box11434_15_gram30_right := by decide +kernel

private def box11434_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram30_left.bind (run row11434Orientation.signs 2 0x21303295))).map Grid.toRows)
private def box11434_15_gram31_run0 : Option (Grid 12) := box11434_15_gram31_run0Rows.map Grid.ofRows
private theorem box11434_15_gram31_run0_eq : (box11434_15_gram30_left.bind (run row11434Orientation.signs 2 0x21303295)) = box11434_15_gram31_run0 := by decide +kernel

private theorem box11434_15_gram31_run : box11434_15_gram30_left.bind (run row11434Orientation.signs 2 0x21303295) = box11434_15_gram31_run0 :=
  box11434_15_gram31_run0_eq

private def box11434_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_15_gram31_run0 0 0 5 6 (101279131412832) false).map Grid.toRows)
private def box11434_15_gram31_left : Option (Grid 12) := box11434_15_gram31_leftRows.map Grid.ofRows
private theorem box11434_15_gram31_left_eq : splitChild? row11434Orientation.signs box11434_15_gram31_run0 0 0 5 6 (101279131412832) false = box11434_15_gram31_left := by decide +kernel

private def box11434_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_15_gram31_run0 0 0 5 6 (101279131412832) true).map Grid.toRows)
private def box11434_15_gram31_right : Option (Grid 12) := box11434_15_gram31_rightRows.map Grid.ofRows
private theorem box11434_15_gram31_right_eq : splitChild? row11434Orientation.signs box11434_15_gram31_run0 0 0 5 6 (101279131412832) true = box11434_15_gram31_right := by decide +kernel

private def box11434_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram31_left.bind (run row11434Orientation.signs 32 0x91855194914385a2859293829182913281328231213043203210218381723241213043204295879232414031432082ba92a6ba96b2764295a9654265a9b276b942a6b276a465a2659265))).map Grid.toRows)
private def box11434_15_gram32_run0 : Option (Grid 12) := box11434_15_gram32_run0Rows.map Grid.ofRows
private theorem box11434_15_gram32_run0_eq : (box11434_15_gram31_left.bind (run row11434Orientation.signs 32 0x91855194914385a2859293829182913281328231213043203210218381723241213043204295879232414031432082ba92a6ba96b2764295a9654265a9b276b942a6b276a465a2659265)) = box11434_15_gram32_run0 := by decide +kernel

private def box11434_15_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram32_run0.bind (run row11434Orientation.signs 5 0x91855194914385a28592))).map Grid.toRows)
private def box11434_15_gram32_run32 : Option (Grid 12) := box11434_15_gram32_run32Rows.map Grid.ofRows
private theorem box11434_15_gram32_run32_eq : (box11434_15_gram32_run0.bind (run row11434Orientation.signs 5 0x91855194914385a28592)) = box11434_15_gram32_run32 := by decide +kernel

private theorem box11434_15_gram32_run : box11434_15_gram31_left.bind (run row11434Orientation.signs 37 0x91855194914385a2859293829182913281328231213043203210218381723241213043204295879232414031432082ba92a6ba96b2764295a9654265a9b276b942a6b276a465a2659265) = box11434_15_gram32_run32 :=
  run_from_eq row11434Orientation.signs 32 5 0x91855194914385a2859293829182913281328231213043203210218381723241213043204295879232414031432082ba92a6ba96b2764295a9654265a9b276b942a6b276a465a2659265 box11434_15_gram32_run0_eq (box11434_15_gram32_run32_eq)

def box11434_15_gram32 : Tree 12 := .close 37 0x91855194914385a2859293829182913281328231213043203210218381723241213043204295879232414031432082ba92a6ba96b2764295a9654265a9b276b942a6b276a465a2659265
private theorem box11434_15_gram32_checked : box11434_15_gram32.checkToFrom row11434Orientation.signs (fun _ => false) box11434_15_gram31_left = true :=
  Tree.checkToFrom_close_eq box11434_15_gram32_run (by decide +kernel)

private def box11434_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram31_right.bind (run row11434Orientation.signs 24 0x31828132823121308120321082ba2187ba96b276a965a9b28792817282ba76b997b682a6b276869576959765a2659265))).map Grid.toRows)
private def box11434_15_gram33_run0 : Option (Grid 12) := box11434_15_gram33_run0Rows.map Grid.ofRows
private theorem box11434_15_gram33_run0_eq : (box11434_15_gram31_right.bind (run row11434Orientation.signs 24 0x31828132823121308120321082ba2187ba96b276a965a9b28792817282ba76b997b682a6b276869576959765a2659265)) = box11434_15_gram33_run0 := by decide +kernel

private theorem box11434_15_gram33_run : box11434_15_gram31_right.bind (run row11434Orientation.signs 24 0x31828132823121308120321082ba2187ba96b276a965a9b28792817282ba76b997b682a6b276869576959765a2659265) = box11434_15_gram33_run0 :=
  box11434_15_gram33_run0_eq

def box11434_15_gram33 : Tree 12 := .close 24 0x31828132823121308120321082ba2187ba96b276a965a9b28792817282ba76b997b682a6b276869576959765a2659265
private theorem box11434_15_gram33_checked : box11434_15_gram33.checkToFrom row11434Orientation.signs (fun _ => false) box11434_15_gram31_right = true :=
  Tree.checkToFrom_close_eq box11434_15_gram33_run (by decide +kernel)

def box11434_15_gram31 : Tree 12 := .split 2 0x21303295 5 6 (101279131412832) box11434_15_gram32 box11434_15_gram33
private theorem box11434_15_gram31_checked : box11434_15_gram31.checkToFrom row11434Orientation.signs (fun _ => false) box11434_15_gram30_left = true :=
  Tree.checkToFrom_split_eq box11434_15_gram31_run box11434_15_gram31_left_eq box11434_15_gram31_right_eq box11434_15_gram32_checked box11434_15_gram33_checked

private def box11434_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram30_right.bind (run row11434Orientation.signs 32 0x3182813282312130321082baba96b2762183a9b22130321082ba76b997b6ba96b2762183a9b22130321082ba76b9b2a9218797b6ba96b2767265a9b287922130321082ba76b9b2a9218797b6b276879281728732213082ba76b997b68796b276769582953295a9659765))).map Grid.toRows)
private def box11434_15_gram34_run0 : Option (Grid 12) := box11434_15_gram34_run0Rows.map Grid.ofRows
private theorem box11434_15_gram34_run0_eq : (box11434_15_gram30_right.bind (run row11434Orientation.signs 32 0x3182813282312130321082baba96b2762183a9b22130321082ba76b997b6ba96b2762183a9b22130321082ba76b9b2a9218797b6ba96b2767265a9b287922130321082ba76b9b2a9218797b6b276879281728732213082ba76b997b68796b276769582953295a9659765)) = box11434_15_gram34_run0 := by decide +kernel

private def box11434_15_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram34_run0.bind (run row11434Orientation.signs 21 0x3182813282312130321082baba96b2762183a9b22130321082ba76b997b6ba96b2762183a9b221303210))).map Grid.toRows)
private def box11434_15_gram34_run32 : Option (Grid 12) := box11434_15_gram34_run32Rows.map Grid.ofRows
private theorem box11434_15_gram34_run32_eq : (box11434_15_gram34_run0.bind (run row11434Orientation.signs 21 0x3182813282312130321082baba96b2762183a9b22130321082ba76b997b6ba96b2762183a9b221303210)) = box11434_15_gram34_run32 := by decide +kernel

private theorem box11434_15_gram34_run : box11434_15_gram30_right.bind (run row11434Orientation.signs 53 0x3182813282312130321082baba96b2762183a9b22130321082ba76b997b6ba96b2762183a9b22130321082ba76b9b2a9218797b6ba96b2767265a9b287922130321082ba76b9b2a9218797b6b276879281728732213082ba76b997b68796b276769582953295a9659765) = box11434_15_gram34_run32 :=
  run_from_eq row11434Orientation.signs 32 21 0x3182813282312130321082baba96b2762183a9b22130321082ba76b997b6ba96b2762183a9b22130321082ba76b9b2a9218797b6ba96b2767265a9b287922130321082ba76b9b2a9218797b6b276879281728732213082ba76b997b68796b276769582953295a9659765 box11434_15_gram34_run0_eq (box11434_15_gram34_run32_eq)

def box11434_15_gram34 : Tree 12 := .close 53 0x3182813282312130321082baba96b2762183a9b22130321082ba76b997b6ba96b2762183a9b22130321082ba76b9b2a9218797b6ba96b2767265a9b287922130321082ba76b9b2a9218797b6b276879281728732213082ba76b997b68796b276769582953295a9659765
private theorem box11434_15_gram34_checked : box11434_15_gram34.checkToFrom row11434Orientation.signs (fun _ => false) box11434_15_gram30_right = true :=
  Tree.checkToFrom_close_eq box11434_15_gram34_run (by decide +kernel)

def box11434_15_gram30 : Tree 12 := .split 16 0x97b676b997b676b997b6403176b997b69372437176b997b697657465a2657654 5 9 (81911822795831) box11434_15_gram31 box11434_15_gram34
private theorem box11434_15_gram30_checked : box11434_15_gram30.checkToFrom row11434Orientation.signs (fun _ => false) box11434_15_gram20_right = true :=
  Tree.checkToFrom_split_eq box11434_15_gram30_run box11434_15_gram30_left_eq box11434_15_gram30_right_eq box11434_15_gram31_checked box11434_15_gram34_checked

def box11434_15_gram20 : Tree 12 := .split 0 0x0 5 6 (91078737204371) box11434_15_gram21 box11434_15_gram30
theorem box11434_15_gram20_checked : box11434_15_gram20.checkToFrom row11434Orientation.signs (fun _ => false) box11434_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box11434_15_gram20_run box11434_15_gram20_left_eq box11434_15_gram20_right_eq box11434_15_gram21_checked box11434_15_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
