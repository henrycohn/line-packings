module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_16_gram1331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1283_right.bind (run row27686Orientation.signs 2 0xa0727031))).map Grid.toRows)
private def box27686_16_gram1331_run0 : Option (Grid 12) := box27686_16_gram1331_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1331_run0_eq : (box27686_16_gram1283_right.bind (run row27686Orientation.signs 2 0xa0727031)) = box27686_16_gram1331_run0 := by decide +kernel

private theorem box27686_16_gram1331_run : box27686_16_gram1283_right.bind (run row27686Orientation.signs 2 0xa0727031) = box27686_16_gram1331_run0 :=
  box27686_16_gram1331_run0_eq

private def box27686_16_gram1331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1331_run0 0 0 1 10 (137666693116435) false).map Grid.toRows)
private def box27686_16_gram1331_left : Option (Grid 12) := box27686_16_gram1331_leftRows.map Grid.ofRows
private theorem box27686_16_gram1331_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1331_run0 0 0 1 10 (137666693116435) false = box27686_16_gram1331_left := by decide +kernel

private def box27686_16_gram1331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1331_run0 0 0 1 10 (137666693116435) true).map Grid.toRows)
private def box27686_16_gram1331_right : Option (Grid 12) := box27686_16_gram1331_rightRows.map Grid.ofRows
private theorem box27686_16_gram1331_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1331_run0 0 0 1 10 (137666693116435) true = box27686_16_gram1331_right := by decide +kernel

private def box27686_16_gram1332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1331_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_16_gram1332_run0 : Option (Grid 12) := box27686_16_gram1332_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1332_run0_eq : (box27686_16_gram1331_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_16_gram1332_run0 := by decide +kernel

private theorem box27686_16_gram1332_run : box27686_16_gram1331_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_16_gram1332_run0 :=
  box27686_16_gram1332_run0_eq

private def box27686_16_gram1332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1332_run0 0 0 3 7 (75615993679327) false).map Grid.toRows)
private def box27686_16_gram1332_left : Option (Grid 12) := box27686_16_gram1332_leftRows.map Grid.ofRows
private theorem box27686_16_gram1332_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1332_run0 0 0 3 7 (75615993679327) false = box27686_16_gram1332_left := by decide +kernel

private def box27686_16_gram1332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1332_run0 0 0 3 7 (75615993679327) true).map Grid.toRows)
private def box27686_16_gram1332_right : Option (Grid 12) := box27686_16_gram1332_rightRows.map Grid.ofRows
private theorem box27686_16_gram1332_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1332_run0 0 0 3 7 (75615993679327) true = box27686_16_gram1332_right := by decide +kernel

private def box27686_16_gram1333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1332_left.bind (run row27686Orientation.signs 8 0x321021732130321043a72173a3713270))).map Grid.toRows)
private def box27686_16_gram1333_run0 : Option (Grid 12) := box27686_16_gram1333_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1333_run0_eq : (box27686_16_gram1332_left.bind (run row27686Orientation.signs 8 0x321021732130321043a72173a3713270)) = box27686_16_gram1333_run0 := by decide +kernel

private theorem box27686_16_gram1333_run : box27686_16_gram1332_left.bind (run row27686Orientation.signs 8 0x321021732130321043a72173a3713270) = box27686_16_gram1333_run0 :=
  box27686_16_gram1333_run0_eq

private def box27686_16_gram1333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1333_run0 0 0 1 7 (-33774600269927) false).map Grid.toRows)
private def box27686_16_gram1333_left : Option (Grid 12) := box27686_16_gram1333_leftRows.map Grid.ofRows
private theorem box27686_16_gram1333_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1333_run0 0 0 1 7 (-33774600269927) false = box27686_16_gram1333_left := by decide +kernel

private def box27686_16_gram1333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1333_run0 0 0 1 7 (-33774600269927) true).map Grid.toRows)
private def box27686_16_gram1333_right : Option (Grid 12) := box27686_16_gram1333_rightRows.map Grid.ofRows
private theorem box27686_16_gram1333_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1333_run0 0 0 1 7 (-33774600269927) true = box27686_16_gram1333_right := by decide +kernel

private def box27686_16_gram1334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1333_left.bind (run row27686Orientation.signs 11 0x632021739731403132709143a0726072537143717031))).map Grid.toRows)
private def box27686_16_gram1334_run0 : Option (Grid 12) := box27686_16_gram1334_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1334_run0_eq : (box27686_16_gram1333_left.bind (run row27686Orientation.signs 11 0x632021739731403132709143a0726072537143717031)) = box27686_16_gram1334_run0 := by decide +kernel

private theorem box27686_16_gram1334_run : box27686_16_gram1333_left.bind (run row27686Orientation.signs 11 0x632021739731403132709143a0726072537143717031) = box27686_16_gram1334_run0 :=
  box27686_16_gram1334_run0_eq

private def box27686_16_gram1334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1334_run0 0 0 1 10 (126123127244601) false).map Grid.toRows)
private def box27686_16_gram1334_left : Option (Grid 12) := box27686_16_gram1334_leftRows.map Grid.ofRows
private theorem box27686_16_gram1334_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1334_run0 0 0 1 10 (126123127244601) false = box27686_16_gram1334_left := by decide +kernel

private def box27686_16_gram1334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1334_run0 0 0 1 10 (126123127244601) true).map Grid.toRows)
private def box27686_16_gram1334_right : Option (Grid 12) := box27686_16_gram1334_rightRows.map Grid.ofRows
private theorem box27686_16_gram1334_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1334_run0 0 0 1 10 (126123127244601) true = box27686_16_gram1334_right := by decide +kernel

private def box27686_16_gram1335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1334_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b66175967186717621984096b861758173217387a18621762184a03270984061a582738173a073807370515031a62161a553419731a62184a761a55073a65376539143635287a15471537143a787a3a273527375a1a471a371))).map Grid.toRows)
private def box27686_16_gram1335_run0 : Option (Grid 12) := box27686_16_gram1335_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1335_run0_eq : (box27686_16_gram1334_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b66175967186717621984096b861758173217387a18621762184a03270984061a582738173a073807370515031a62161a553419731a62184a761a55073a65376539143635287a15471537143a787a3a273527375a1a471a371)) = box27686_16_gram1335_run0 := by decide +kernel

private def box27686_16_gram1335_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1335_run0.bind (run row27686Orientation.signs 18 0x70627681608186b996b898b66175967186717621984096b861758173217387a186217621))).map Grid.toRows)
private def box27686_16_gram1335_run32 : Option (Grid 12) := box27686_16_gram1335_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1335_run32_eq : (box27686_16_gram1335_run0.bind (run row27686Orientation.signs 18 0x70627681608186b996b898b66175967186717621984096b861758173217387a186217621)) = box27686_16_gram1335_run32 := by decide +kernel

private theorem box27686_16_gram1335_run : box27686_16_gram1334_left.bind (run row27686Orientation.signs 50 0x70627681608186b996b898b66175967186717621984096b861758173217387a18621762184a03270984061a582738173a073807370515031a62161a553419731a62184a761a55073a65376539143635287a15471537143a787a3a273527375a1a471a371) = box27686_16_gram1335_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x70627681608186b996b898b66175967186717621984096b861758173217387a18621762184a03270984061a582738173a073807370515031a62161a553419731a62184a761a55073a65376539143635287a15471537143a787a3a273527375a1a471a371 box27686_16_gram1335_run0_eq (box27686_16_gram1335_run32_eq)

def box27686_16_gram1335 : Tree 12 := .close 50 0x70627681608186b996b898b66175967186717621984096b861758173217387a18621762184a03270984061a582738173a073807370515031a62161a553419731a62184a761a55073a65376539143635287a15471537143a787a3a273527375a1a471a371
private theorem box27686_16_gram1335_checked : box27686_16_gram1335.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1334_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1335_run (by decide +kernel)

private def box27686_16_gram1336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1334_right.bind (run row27686Orientation.signs 32 0x71a3a382826132a086b996b898b6617582a3a273217396718671762198a032a0a940617581732173807387a1a05170515031762132a061a5a27382738173217350739753a653765395436352957154715371954132a087a3a2735273a07387a175a1a471a371))).map Grid.toRows)
private def box27686_16_gram1336_run0 : Option (Grid 12) := box27686_16_gram1336_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1336_run0_eq : (box27686_16_gram1334_right.bind (run row27686Orientation.signs 32 0x71a3a382826132a086b996b898b6617582a3a273217396718671762198a032a0a940617581732173807387a1a05170515031762132a061a5a27382738173217350739753a653765395436352957154715371954132a087a3a2735273a07387a175a1a471a371)) = box27686_16_gram1336_run0 := by decide +kernel

private def box27686_16_gram1336_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1336_run0.bind (run row27686Orientation.signs 19 0x71a3a382826132a086b996b898b6617582a3a273217396718671762198a032a0a94061758173))).map Grid.toRows)
private def box27686_16_gram1336_run32 : Option (Grid 12) := box27686_16_gram1336_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1336_run32_eq : (box27686_16_gram1336_run0.bind (run row27686Orientation.signs 19 0x71a3a382826132a086b996b898b6617582a3a273217396718671762198a032a0a94061758173)) = box27686_16_gram1336_run32 := by decide +kernel

private theorem box27686_16_gram1336_run : box27686_16_gram1334_right.bind (run row27686Orientation.signs 51 0x71a3a382826132a086b996b898b6617582a3a273217396718671762198a032a0a940617581732173807387a1a05170515031762132a061a5a27382738173217350739753a653765395436352957154715371954132a087a3a2735273a07387a175a1a471a371) = box27686_16_gram1336_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x71a3a382826132a086b996b898b6617582a3a273217396718671762198a032a0a940617581732173807387a1a05170515031762132a061a5a27382738173217350739753a653765395436352957154715371954132a087a3a2735273a07387a175a1a471a371 box27686_16_gram1336_run0_eq (box27686_16_gram1336_run32_eq)

def box27686_16_gram1336 : Tree 12 := .close 51 0x71a3a382826132a086b996b898b6617582a3a273217396718671762198a032a0a940617581732173807387a1a05170515031762132a061a5a27382738173217350739753a653765395436352957154715371954132a087a3a2735273a07387a175a1a471a371
private theorem box27686_16_gram1336_checked : box27686_16_gram1336.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1334_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1336_run (by decide +kernel)

def box27686_16_gram1334 : Tree 12 := .split 11 0x632021739731403132709143a0726072537143717031 1 10 (126123127244601) box27686_16_gram1335 box27686_16_gram1336
private theorem box27686_16_gram1334_checked : box27686_16_gram1334.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1333_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1334_run box27686_16_gram1334_left_eq box27686_16_gram1334_right_eq box27686_16_gram1335_checked box27686_16_gram1336_checked

private def box27686_16_gram1337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1333_right.bind (run row27686Orientation.signs 32 0x3210762121303210a072213032106175a27376212130321061a5a6537653914363529541403121306320321043a787a3527321739143607275a15471a371537143717031))).map Grid.toRows)
private def box27686_16_gram1337_run0 : Option (Grid 12) := box27686_16_gram1337_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1337_run0_eq : (box27686_16_gram1333_right.bind (run row27686Orientation.signs 32 0x3210762121303210a072213032106175a27376212130321061a5a6537653914363529541403121306320321043a787a3527321739143607275a15471a371537143717031)) = box27686_16_gram1337_run0 := by decide +kernel

private def box27686_16_gram1337_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1337_run0.bind (run row27686Orientation.signs 2 0x32107621))).map Grid.toRows)
private def box27686_16_gram1337_run32 : Option (Grid 12) := box27686_16_gram1337_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1337_run32_eq : (box27686_16_gram1337_run0.bind (run row27686Orientation.signs 2 0x32107621)) = box27686_16_gram1337_run32 := by decide +kernel

private theorem box27686_16_gram1337_run : box27686_16_gram1333_right.bind (run row27686Orientation.signs 34 0x3210762121303210a072213032106175a27376212130321061a5a6537653914363529541403121306320321043a787a3527321739143607275a15471a371537143717031) = box27686_16_gram1337_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x3210762121303210a072213032106175a27376212130321061a5a6537653914363529541403121306320321043a787a3527321739143607275a15471a371537143717031 box27686_16_gram1337_run0_eq (box27686_16_gram1337_run32_eq)

private def box27686_16_gram1337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1337_run32 0 0 1 10 (126123127244601) false).map Grid.toRows)
private def box27686_16_gram1337_left : Option (Grid 12) := box27686_16_gram1337_leftRows.map Grid.ofRows
private theorem box27686_16_gram1337_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1337_run32 0 0 1 10 (126123127244601) false = box27686_16_gram1337_left := by decide +kernel

private def box27686_16_gram1337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1337_run32 0 0 1 10 (126123127244601) true).map Grid.toRows)
private def box27686_16_gram1337_right : Option (Grid 12) := box27686_16_gram1337_rightRows.map Grid.ofRows
private theorem box27686_16_gram1337_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1337_run32 0 0 1 10 (126123127244601) true = box27686_16_gram1337_right := by decide +kernel

private def box27686_16_gram1338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1337_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967597838671984086b996b898b687a184a18671984096b884a798b68173807387a18671984096b898b69675957481738073975387a196718671637153719541984084a7617587a380a38173a0738073975387a175a154a1a471a371))).map Grid.toRows)
private def box27686_16_gram1338_run0 : Option (Grid 12) := box27686_16_gram1338_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1338_run0_eq : (box27686_16_gram1337_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967597838671984086b996b898b687a184a18671984096b884a798b68173807387a18671984096b898b69675957481738073975387a196718671637153719541984084a7617587a380a38173a0738073975387a175a154a1a471a371)) = box27686_16_gram1338_run0 := by decide +kernel

private def box27686_16_gram1338_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1338_run0.bind (run row27686Orientation.signs 18 0x63b996b8b39898b6967597838671984086b996b898b687a184a18671984096b884a798b6))).map Grid.toRows)
private def box27686_16_gram1338_run32 : Option (Grid 12) := box27686_16_gram1338_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1338_run32_eq : (box27686_16_gram1338_run0.bind (run row27686Orientation.signs 18 0x63b996b8b39898b6967597838671984086b996b898b687a184a18671984096b884a798b6)) = box27686_16_gram1338_run32 := by decide +kernel

private theorem box27686_16_gram1338_run : box27686_16_gram1337_left.bind (run row27686Orientation.signs 50 0x63b996b8b39898b6967597838671984086b996b898b687a184a18671984096b884a798b68173807387a18671984096b898b69675957481738073975387a196718671637153719541984084a7617587a380a38173a0738073975387a175a154a1a471a371) = box27686_16_gram1338_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x63b996b8b39898b6967597838671984086b996b898b687a184a18671984096b884a798b68173807387a18671984096b898b69675957481738073975387a196718671637153719541984084a7617587a380a38173a0738073975387a175a154a1a471a371 box27686_16_gram1338_run0_eq (box27686_16_gram1338_run32_eq)

def box27686_16_gram1338 : Tree 12 := .close 50 0x63b996b8b39898b6967597838671984086b996b898b687a184a18671984096b884a798b68173807387a18671984096b898b69675957481738073975387a196718671637153719541984084a7617587a380a38173a0738073975387a175a154a1a471a371
private theorem box27686_16_gram1338_checked : box27686_16_gram1338.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1337_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1338_run (by decide +kernel)

private def box27686_16_gram1339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1337_right.bind (run row27686Orientation.signs 32 0x7632768132a086b963b996b8b39898b6617587a3a2738173a37287a186716371762132a09840964086b996b884a721a798b6967564756175957487a3a2738173217380739753a372605287a186716471a051954197315031762132a09840964084a721a7617587a3a273527381732173a073807350739143a372a0725371645153414031762132a02130321043a721a7617587a3a273a07387a175a154a1a371))).map Grid.toRows)
private def box27686_16_gram1339_run0 : Option (Grid 12) := box27686_16_gram1339_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1339_run0_eq : (box27686_16_gram1337_right.bind (run row27686Orientation.signs 32 0x7632768132a086b963b996b8b39898b6617587a3a2738173a37287a186716371762132a09840964086b996b884a721a798b6967564756175957487a3a2738173217380739753a372605287a186716471a051954197315031762132a09840964084a721a7617587a3a273527381732173a073807350739143a372a0725371645153414031762132a02130321043a721a7617587a3a273a07387a175a154a1a371)) = box27686_16_gram1339_run0 := by decide +kernel

private def box27686_16_gram1339_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1339_run0.bind (run row27686Orientation.signs 32 0x7632768132a086b963b996b8b39898b6617587a3a2738173a37287a186716371762132a09840964086b996b884a721a798b6967564756175957487a3a2738173217380739753a372605287a186716471a051954197315031762132a098409640))).map Grid.toRows)
private def box27686_16_gram1339_run32 : Option (Grid 12) := box27686_16_gram1339_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1339_run32_eq : (box27686_16_gram1339_run0.bind (run row27686Orientation.signs 32 0x7632768132a086b963b996b8b39898b6617587a3a2738173a37287a186716371762132a09840964086b996b884a721a798b6967564756175957487a3a2738173217380739753a372605287a186716471a051954197315031762132a098409640)) = box27686_16_gram1339_run32 := by decide +kernel

private def box27686_16_gram1339_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1339_run32.bind (run row27686Orientation.signs 16 0x7632768132a086b963b996b8b39898b6617587a3a2738173a37287a186716371))).map Grid.toRows)
private def box27686_16_gram1339_run64 : Option (Grid 12) := box27686_16_gram1339_run64Rows.map Grid.ofRows
private theorem box27686_16_gram1339_run64_eq : (box27686_16_gram1339_run32.bind (run row27686Orientation.signs 16 0x7632768132a086b963b996b8b39898b6617587a3a2738173a37287a186716371)) = box27686_16_gram1339_run64 := by decide +kernel

private theorem box27686_16_gram1339_run : box27686_16_gram1337_right.bind (run row27686Orientation.signs 80 0x7632768132a086b963b996b8b39898b6617587a3a2738173a37287a186716371762132a09840964086b996b884a721a798b6967564756175957487a3a2738173217380739753a372605287a186716471a051954197315031762132a09840964084a721a7617587a3a273527381732173a073807350739143a372a0725371645153414031762132a02130321043a721a7617587a3a273a07387a175a154a1a371) = box27686_16_gram1339_run64 :=
  run_from_eq row27686Orientation.signs 32 48 0x7632768132a086b963b996b8b39898b6617587a3a2738173a37287a186716371762132a09840964086b996b884a721a798b6967564756175957487a3a2738173217380739753a372605287a186716471a051954197315031762132a09840964084a721a7617587a3a273527381732173a073807350739143a372a0725371645153414031762132a02130321043a721a7617587a3a273a07387a175a154a1a371 box27686_16_gram1339_run0_eq (run_from_eq row27686Orientation.signs 32 16 0x7632768132a086b963b996b8b39898b6617587a3a2738173a37287a186716371762132a09840964086b996b884a721a798b6967564756175957487a3a2738173217380739753a372605287a186716471a051954197315031762132a098409640 box27686_16_gram1339_run32_eq (box27686_16_gram1339_run64_eq))

def box27686_16_gram1339 : Tree 12 := .close 80 0x7632768132a086b963b996b8b39898b6617587a3a2738173a37287a186716371762132a09840964086b996b884a721a798b6967564756175957487a3a2738173217380739753a372605287a186716471a051954197315031762132a09840964084a721a7617587a3a273527381732173a073807350739143a372a0725371645153414031762132a02130321043a721a7617587a3a273a07387a175a154a1a371
private theorem box27686_16_gram1339_checked : box27686_16_gram1339.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1337_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1339_run (by decide +kernel)

def box27686_16_gram1337 : Tree 12 := .split 34 0x3210762121303210a072213032106175a27376212130321061a5a6537653914363529541403121306320321043a787a3527321739143607275a15471a371537143717031 1 10 (126123127244601) box27686_16_gram1338 box27686_16_gram1339
private theorem box27686_16_gram1337_checked : box27686_16_gram1337.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1333_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1337_run box27686_16_gram1337_left_eq box27686_16_gram1337_right_eq box27686_16_gram1338_checked box27686_16_gram1339_checked

def box27686_16_gram1333 : Tree 12 := .split 8 0x321021732130321043a72173a3713270 1 7 (-33774600269927) box27686_16_gram1334 box27686_16_gram1337
private theorem box27686_16_gram1333_checked : box27686_16_gram1333.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1332_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1333_run box27686_16_gram1333_left_eq box27686_16_gram1333_right_eq box27686_16_gram1334_checked box27686_16_gram1337_checked

private def box27686_16_gram1340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1332_right.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_16_gram1340_run0 : Option (Grid 12) := box27686_16_gram1340_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1340_run0_eq : (box27686_16_gram1332_right.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_16_gram1340_run0 := by decide +kernel

private theorem box27686_16_gram1340_run : box27686_16_gram1332_right.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_16_gram1340_run0 :=
  box27686_16_gram1340_run0_eq

private def box27686_16_gram1340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1340_run0 0 0 1 7 (-33774600269927) false).map Grid.toRows)
private def box27686_16_gram1340_left : Option (Grid 12) := box27686_16_gram1340_leftRows.map Grid.ofRows
private theorem box27686_16_gram1340_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1340_run0 0 0 1 7 (-33774600269927) false = box27686_16_gram1340_left := by decide +kernel

private def box27686_16_gram1340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1340_run0 0 0 1 7 (-33774600269927) true).map Grid.toRows)
private def box27686_16_gram1340_right : Option (Grid 12) := box27686_16_gram1340_rightRows.map Grid.ofRows
private theorem box27686_16_gram1340_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1340_run0 0 0 1 7 (-33774600269927) true = box27686_16_gram1340_right := by decide +kernel

private def box27686_16_gram1341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1340_left.bind (run row27686Orientation.signs 11 0x63204031327087a39143a0726072a371537143717031))).map Grid.toRows)
private def box27686_16_gram1341_run0 : Option (Grid 12) := box27686_16_gram1341_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1341_run0_eq : (box27686_16_gram1340_left.bind (run row27686Orientation.signs 11 0x63204031327087a39143a0726072a371537143717031)) = box27686_16_gram1341_run0 := by decide +kernel

private theorem box27686_16_gram1341_run : box27686_16_gram1340_left.bind (run row27686Orientation.signs 11 0x63204031327087a39143a0726072a371537143717031) = box27686_16_gram1341_run0 :=
  box27686_16_gram1341_run0_eq

private def box27686_16_gram1341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1341_run0 0 0 1 10 (126123127244601) false).map Grid.toRows)
private def box27686_16_gram1341_left : Option (Grid 12) := box27686_16_gram1341_leftRows.map Grid.ofRows
private theorem box27686_16_gram1341_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1341_run0 0 0 1 10 (126123127244601) false = box27686_16_gram1341_left := by decide +kernel

private def box27686_16_gram1341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1341_run0 0 0 1 10 (126123127244601) true).map Grid.toRows)
private def box27686_16_gram1341_right : Option (Grid 12) := box27686_16_gram1341_rightRows.map Grid.ofRows
private theorem box27686_16_gram1341_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1341_run0 0 0 1 10 (126123127244601) true = box27686_16_gram1341_right := by decide +kernel

private def box27686_16_gram1342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1341_left.bind (run row27686Orientation.signs 22 0x87a1984081938073705150319840914354715371403184a084a743a787a3a0738073507387a175a1a471a371))).map Grid.toRows)
private def box27686_16_gram1342_run0 : Option (Grid 12) := box27686_16_gram1342_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1342_run0_eq : (box27686_16_gram1341_left.bind (run row27686Orientation.signs 22 0x87a1984081938073705150319840914354715371403184a084a743a787a3a0738073507387a175a1a471a371)) = box27686_16_gram1342_run0 := by decide +kernel

private theorem box27686_16_gram1342_run : box27686_16_gram1341_left.bind (run row27686Orientation.signs 22 0x87a1984081938073705150319840914354715371403184a084a743a787a3a0738073507387a175a1a471a371) = box27686_16_gram1342_run0 :=
  box27686_16_gram1342_run0_eq

private def box27686_16_gram1342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1342_run0 0 0 3 7 (81584725255150) false).map Grid.toRows)
private def box27686_16_gram1342_left : Option (Grid 12) := box27686_16_gram1342_leftRows.map Grid.ofRows
private theorem box27686_16_gram1342_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1342_run0 0 0 3 7 (81584725255150) false = box27686_16_gram1342_left := by decide +kernel

private def box27686_16_gram1342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1342_run0 0 0 3 7 (81584725255150) true).map Grid.toRows)
private def box27686_16_gram1342_right : Option (Grid 12) := box27686_16_gram1342_rightRows.map Grid.ofRows
private theorem box27686_16_gram1342_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1342_run0 0 0 3 7 (81584725255150) true = box27686_16_gram1342_right := by decide +kernel

private def box27686_16_gram1343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1342_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759783975396718671957195417621984061a521738073a65376539143635287a18471403184a0327043a787a3849381935273a07380739143a072a37153714371973170313270))).map Grid.toRows)
private def box27686_16_gram1343_run0 : Option (Grid 12) := box27686_16_gram1343_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1343_run0_eq : (box27686_16_gram1342_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759783975396718671957195417621984061a521738073a65376539143635287a18471403184a0327043a787a3849381935273a07380739143a072a37153714371973170313270)) = box27686_16_gram1343_run0 := by decide +kernel

private def box27686_16_gram1343_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1343_run0.bind (run row27686Orientation.signs 9 0x63b996b8b39898b696756375978397539671))).map Grid.toRows)
private def box27686_16_gram1343_run32 : Option (Grid 12) := box27686_16_gram1343_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1343_run32_eq : (box27686_16_gram1343_run0.bind (run row27686Orientation.signs 9 0x63b996b8b39898b696756375978397539671)) = box27686_16_gram1343_run32 := by decide +kernel

private theorem box27686_16_gram1343_run : box27686_16_gram1342_left.bind (run row27686Orientation.signs 41 0x63b996b8b39898b6967563759783975396718671957195417621984061a521738073a65376539143635287a18471403184a0327043a787a3849381935273a07380739143a072a37153714371973170313270) = box27686_16_gram1343_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x63b996b8b39898b6967563759783975396718671957195417621984061a521738073a65376539143635287a18471403184a0327043a787a3849381935273a07380739143a072a37153714371973170313270 box27686_16_gram1343_run0_eq (box27686_16_gram1343_run32_eq)

def box27686_16_gram1343 : Tree 12 := .close 41 0x63b996b8b39898b6967563759783975396718671957195417621984061a521738073a65376539143635287a18471403184a0327043a787a3849381935273a07380739143a072a37153714371973170313270
private theorem box27686_16_gram1343_checked : box27686_16_gram1343.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1342_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1343_run (by decide +kernel)

private def box27686_16_gram1344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1342_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675867597838573975387a1967195719541854186217621984021a761a5849381939783a273827321738073a653765391436352403184a0327043a787a35273a0738073a072a371537170313270))).map Grid.toRows)
private def box27686_16_gram1344_run0 : Option (Grid 12) := box27686_16_gram1344_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1344_run0_eq : (box27686_16_gram1342_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675867597838573975387a1967195719541854186217621984021a761a5849381939783a273827321738073a653765391436352403184a0327043a787a35273a0738073a072a371537170313270)) = box27686_16_gram1344_run0 := by decide +kernel

private def box27686_16_gram1344_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1344_run0.bind (run row27686Orientation.signs 10 0x86b996b898b69675867597838573975387a19671))).map Grid.toRows)
private def box27686_16_gram1344_run32 : Option (Grid 12) := box27686_16_gram1344_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1344_run32_eq : (box27686_16_gram1344_run0.bind (run row27686Orientation.signs 10 0x86b996b898b69675867597838573975387a19671)) = box27686_16_gram1344_run32 := by decide +kernel

private theorem box27686_16_gram1344_run : box27686_16_gram1342_right.bind (run row27686Orientation.signs 42 0x86b996b898b69675867597838573975387a1967195719541854186217621984021a761a5849381939783a273827321738073a653765391436352403184a0327043a787a35273a0738073a072a371537170313270) = box27686_16_gram1344_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x86b996b898b69675867597838573975387a1967195719541854186217621984021a761a5849381939783a273827321738073a653765391436352403184a0327043a787a35273a0738073a072a371537170313270 box27686_16_gram1344_run0_eq (box27686_16_gram1344_run32_eq)

def box27686_16_gram1344 : Tree 12 := .close 42 0x86b996b898b69675867597838573975387a1967195719541854186217621984021a761a5849381939783a273827321738073a653765391436352403184a0327043a787a35273a0738073a072a371537170313270
private theorem box27686_16_gram1344_checked : box27686_16_gram1344.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1342_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1344_run (by decide +kernel)

def box27686_16_gram1342 : Tree 12 := .split 22 0x87a1984081938073705150319840914354715371403184a084a743a787a3a0738073507387a175a1a471a371 3 7 (81584725255150) box27686_16_gram1343 box27686_16_gram1344
private theorem box27686_16_gram1342_checked : box27686_16_gram1342.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1341_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1342_run box27686_16_gram1342_left_eq box27686_16_gram1342_right_eq box27686_16_gram1343_checked box27686_16_gram1344_checked

private def box27686_16_gram1345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1341_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718671762186b9967561758193217396719571762198a032a0a940974021a761a5a273217380739753a051705195415031a62132a021a761a5a27321735073a653765363525471537132a087a3a2735273a07387a175a1a471a371))).map Grid.toRows)
private def box27686_16_gram1345_run0 : Option (Grid 12) := box27686_16_gram1345_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1345_run0_eq : (box27686_16_gram1341_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718671762186b9967561758193217396719571762198a032a0a940974021a761a5a273217380739753a051705195415031a62132a021a761a5a27321735073a653765363525471537132a087a3a2735273a07387a175a1a471a371)) = box27686_16_gram1345_run0 := by decide +kernel

private def box27686_16_gram1345_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1345_run0.bind (run row27686Orientation.signs 17 0x86b996b898b696718671762186b9967561758193217396719571762198a032a0a940))).map Grid.toRows)
private def box27686_16_gram1345_run32 : Option (Grid 12) := box27686_16_gram1345_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1345_run32_eq : (box27686_16_gram1345_run0.bind (run row27686Orientation.signs 17 0x86b996b898b696718671762186b9967561758193217396719571762198a032a0a940)) = box27686_16_gram1345_run32 := by decide +kernel

private theorem box27686_16_gram1345_run : box27686_16_gram1341_right.bind (run row27686Orientation.signs 49 0x86b996b898b696718671762186b9967561758193217396719571762198a032a0a940974021a761a5a273217380739753a051705195415031a62132a021a761a5a27321735073a653765363525471537132a087a3a2735273a07387a175a1a471a371) = box27686_16_gram1345_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x86b996b898b696718671762186b9967561758193217396719571762198a032a0a940974021a761a5a273217380739753a051705195415031a62132a021a761a5a27321735073a653765363525471537132a087a3a2735273a07387a175a1a471a371 box27686_16_gram1345_run0_eq (box27686_16_gram1345_run32_eq)

def box27686_16_gram1345 : Tree 12 := .close 49 0x86b996b898b696718671762186b9967561758193217396719571762198a032a0a940974021a761a5a273217380739753a051705195415031a62132a021a761a5a27321735073a653765363525471537132a087a3a2735273a07387a175a1a471a371
private theorem box27686_16_gram1345_checked : box27686_16_gram1345.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1341_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1345_run (by decide +kernel)

def box27686_16_gram1341 : Tree 12 := .split 11 0x63204031327087a39143a0726072a371537143717031 1 10 (126123127244601) box27686_16_gram1342 box27686_16_gram1345
private theorem box27686_16_gram1341_checked : box27686_16_gram1341.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1340_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1341_run box27686_16_gram1341_left_eq box27686_16_gram1341_right_eq box27686_16_gram1342_checked box27686_16_gram1345_checked

private def box27686_16_gram1346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1340_right.bind (run row27686Orientation.signs 23 0x63525273217332a0a27332a097406320a273914353714031327043a7a073a072607275a15471a371437176517031))).map Grid.toRows)
private def box27686_16_gram1346_run0 : Option (Grid 12) := box27686_16_gram1346_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1346_run0_eq : (box27686_16_gram1340_right.bind (run row27686Orientation.signs 23 0x63525273217332a0a27332a097406320a273914353714031327043a7a073a072607275a15471a371437176517031)) = box27686_16_gram1346_run0 := by decide +kernel

private theorem box27686_16_gram1346_run : box27686_16_gram1340_right.bind (run row27686Orientation.signs 23 0x63525273217332a0a27332a097406320a273914353714031327043a7a073a072607275a15471a371437176517031) = box27686_16_gram1346_run0 :=
  box27686_16_gram1346_run0_eq

private def box27686_16_gram1346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1346_run0 0 0 1 10 (126123127244601) false).map Grid.toRows)
private def box27686_16_gram1346_left : Option (Grid 12) := box27686_16_gram1346_leftRows.map Grid.ofRows
private theorem box27686_16_gram1346_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1346_run0 0 0 1 10 (126123127244601) false = box27686_16_gram1346_left := by decide +kernel

private def box27686_16_gram1346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1346_run0 0 0 1 10 (126123127244601) true).map Grid.toRows)
private def box27686_16_gram1346_right : Option (Grid 12) := box27686_16_gram1346_rightRows.map Grid.ofRows
private theorem box27686_16_gram1346_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1346_run0 0 0 1 10 (126123127244601) true = box27686_16_gram1346_right := by decide +kernel

private def box27686_16_gram1347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1346_left.bind (run row27686Orientation.signs 32 0x8176617587a376a375a381a371a3a683a673a653a3827632826186b963b996b8b39821a798b696756175a2738273867163717621984096b884a798b69675617581732173807387a196718671762132a0984084a721a76175a27381732173807387a1762132a061a5a273817321739753765353719541a62132a021a761a587a3a273a073a65387a175a154a1a371))).map Grid.toRows)
private def box27686_16_gram1347_run0 : Option (Grid 12) := box27686_16_gram1347_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1347_run0_eq : (box27686_16_gram1346_left.bind (run row27686Orientation.signs 32 0x8176617587a376a375a381a371a3a683a673a653a3827632826186b963b996b8b39821a798b696756175a2738273867163717621984096b884a798b69675617581732173807387a196718671762132a0984084a721a76175a27381732173807387a1762132a061a5a273817321739753765353719541a62132a021a761a587a3a273a073a65387a175a154a1a371)) = box27686_16_gram1347_run0 := by decide +kernel

private def box27686_16_gram1347_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1347_run0.bind (run row27686Orientation.signs 32 0x8176617587a376a375a381a371a3a683a673a653a3827632826186b963b996b8b39821a798b696756175a2738273867163717621984096b884a798b69675617581732173807387a1967186717621))).map Grid.toRows)
private def box27686_16_gram1347_run32 : Option (Grid 12) := box27686_16_gram1347_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1347_run32_eq : (box27686_16_gram1347_run0.bind (run row27686Orientation.signs 32 0x8176617587a376a375a381a371a3a683a673a653a3827632826186b963b996b8b39821a798b696756175a2738273867163717621984096b884a798b69675617581732173807387a1967186717621)) = box27686_16_gram1347_run32 := by decide +kernel

private def box27686_16_gram1347_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1347_run32.bind (run row27686Orientation.signs 7 0x8176617587a376a375a381a371a3))).map Grid.toRows)
private def box27686_16_gram1347_run64 : Option (Grid 12) := box27686_16_gram1347_run64Rows.map Grid.ofRows
private theorem box27686_16_gram1347_run64_eq : (box27686_16_gram1347_run32.bind (run row27686Orientation.signs 7 0x8176617587a376a375a381a371a3)) = box27686_16_gram1347_run64 := by decide +kernel

private theorem box27686_16_gram1347_run : box27686_16_gram1346_left.bind (run row27686Orientation.signs 71 0x8176617587a376a375a381a371a3a683a673a653a3827632826186b963b996b8b39821a798b696756175a2738273867163717621984096b884a798b69675617581732173807387a196718671762132a0984084a721a76175a27381732173807387a1762132a061a5a273817321739753765353719541a62132a021a761a587a3a273a073a65387a175a154a1a371) = box27686_16_gram1347_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x8176617587a376a375a381a371a3a683a673a653a3827632826186b963b996b8b39821a798b696756175a2738273867163717621984096b884a798b69675617581732173807387a196718671762132a0984084a721a76175a27381732173807387a1762132a061a5a273817321739753765353719541a62132a021a761a587a3a273a073a65387a175a154a1a371 box27686_16_gram1347_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x8176617587a376a375a381a371a3a683a673a653a3827632826186b963b996b8b39821a798b696756175a2738273867163717621984096b884a798b69675617581732173807387a1967186717621 box27686_16_gram1347_run32_eq (box27686_16_gram1347_run64_eq))

def box27686_16_gram1347 : Tree 12 := .close 71 0x8176617587a376a375a381a371a3a683a673a653a3827632826186b963b996b8b39821a798b696756175a2738273867163717621984096b884a798b69675617581732173807387a196718671762132a0984084a721a76175a27381732173807387a1762132a061a5a273817321739753765353719541a62132a021a761a587a3a273a073a65387a175a154a1a371
private theorem box27686_16_gram1347_checked : box27686_16_gram1347.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1346_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1347_run (by decide +kernel)

private def box27686_16_gram1348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1346_right.bind (run row27686Orientation.signs 32 0x2186817686a561a587a385a382a38573a273a382a3728132a671a27182618541862176212130321084a721a7617582a3a27382738173a372762132a02130321032a721a761a587a3a65387a175a154a1a471a371))).map Grid.toRows)
private def box27686_16_gram1348_run0 : Option (Grid 12) := box27686_16_gram1348_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1348_run0_eq : (box27686_16_gram1346_right.bind (run row27686Orientation.signs 32 0x2186817686a561a587a385a382a38573a273a382a3728132a671a27182618541862176212130321084a721a7617582a3a27382738173a372762132a02130321032a721a761a587a3a65387a175a154a1a471a371)) = box27686_16_gram1348_run0 := by decide +kernel

private def box27686_16_gram1348_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1348_run0.bind (run row27686Orientation.signs 10 0x2186817686a561a587a385a382a38573a273a382))).map Grid.toRows)
private def box27686_16_gram1348_run32 : Option (Grid 12) := box27686_16_gram1348_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1348_run32_eq : (box27686_16_gram1348_run0.bind (run row27686Orientation.signs 10 0x2186817686a561a587a385a382a38573a273a382)) = box27686_16_gram1348_run32 := by decide +kernel

private theorem box27686_16_gram1348_run : box27686_16_gram1346_right.bind (run row27686Orientation.signs 42 0x2186817686a561a587a385a382a38573a273a382a3728132a671a27182618541862176212130321084a721a7617582a3a27382738173a372762132a02130321032a721a761a587a3a65387a175a154a1a471a371) = box27686_16_gram1348_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x2186817686a561a587a385a382a38573a273a382a3728132a671a27182618541862176212130321084a721a7617582a3a27382738173a372762132a02130321032a721a761a587a3a65387a175a154a1a471a371 box27686_16_gram1348_run0_eq (box27686_16_gram1348_run32_eq)

def box27686_16_gram1348 : Tree 12 := .close 42 0x2186817686a561a587a385a382a38573a273a382a3728132a671a27182618541862176212130321084a721a7617582a3a27382738173a372762132a02130321032a721a761a587a3a65387a175a154a1a471a371
private theorem box27686_16_gram1348_checked : box27686_16_gram1348.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1346_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1348_run (by decide +kernel)

def box27686_16_gram1346 : Tree 12 := .split 23 0x63525273217332a0a27332a097406320a273914353714031327043a7a073a072607275a15471a371437176517031 1 10 (126123127244601) box27686_16_gram1347 box27686_16_gram1348
private theorem box27686_16_gram1346_checked : box27686_16_gram1346.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1340_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1346_run box27686_16_gram1346_left_eq box27686_16_gram1346_right_eq box27686_16_gram1347_checked box27686_16_gram1348_checked

def box27686_16_gram1340 : Tree 12 := .split 2 0x43a7a371 1 7 (-33774600269927) box27686_16_gram1341 box27686_16_gram1346
private theorem box27686_16_gram1340_checked : box27686_16_gram1340.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1332_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1340_run box27686_16_gram1340_left_eq box27686_16_gram1340_right_eq box27686_16_gram1341_checked box27686_16_gram1346_checked

def box27686_16_gram1332 : Tree 12 := .split 2 0x75a1a471 3 7 (75615993679327) box27686_16_gram1333 box27686_16_gram1340
private theorem box27686_16_gram1332_checked : box27686_16_gram1332.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1331_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1332_run box27686_16_gram1332_left_eq box27686_16_gram1332_right_eq box27686_16_gram1333_checked box27686_16_gram1340_checked

private def box27686_16_gram1349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1331_right.bind (run row27686Orientation.signs 10 0x32a0a27332a0a273a03187a175a154a1a471a371))).map Grid.toRows)
private def box27686_16_gram1349_run0 : Option (Grid 12) := box27686_16_gram1349_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1349_run0_eq : (box27686_16_gram1331_right.bind (run row27686Orientation.signs 10 0x32a0a27332a0a273a03187a175a154a1a471a371)) = box27686_16_gram1349_run0 := by decide +kernel

private theorem box27686_16_gram1349_run : box27686_16_gram1331_right.bind (run row27686Orientation.signs 10 0x32a0a27332a0a273a03187a175a154a1a471a371) = box27686_16_gram1349_run0 :=
  box27686_16_gram1349_run0_eq

private def box27686_16_gram1349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1349_run0 0 0 3 7 (75615993679327) false).map Grid.toRows)
private def box27686_16_gram1349_left : Option (Grid 12) := box27686_16_gram1349_leftRows.map Grid.ofRows
private theorem box27686_16_gram1349_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1349_run0 0 0 3 7 (75615993679327) false = box27686_16_gram1349_left := by decide +kernel

private def box27686_16_gram1349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1349_run0 0 0 3 7 (75615993679327) true).map Grid.toRows)
private def box27686_16_gram1349_right : Option (Grid 12) := box27686_16_gram1349_rightRows.map Grid.ofRows
private theorem box27686_16_gram1349_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1349_run0 0 0 3 7 (75615993679327) true = box27686_16_gram1349_right := by decide +kernel

private def box27686_16_gram1350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1349_left.bind (run row27686Orientation.signs 16 0x6372a031a273a37232a043a7a273a37232a0a27332a0a273a073a072a3717031))).map Grid.toRows)
private def box27686_16_gram1350_run0 : Option (Grid 12) := box27686_16_gram1350_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1350_run0_eq : (box27686_16_gram1349_left.bind (run row27686Orientation.signs 16 0x6372a031a273a37232a043a7a273a37232a0a27332a0a273a073a072a3717031)) = box27686_16_gram1350_run0 := by decide +kernel

private theorem box27686_16_gram1350_run : box27686_16_gram1349_left.bind (run row27686Orientation.signs 16 0x6372a031a273a37232a043a7a273a37232a0a27332a0a273a073a072a3717031) = box27686_16_gram1350_run0 :=
  box27686_16_gram1350_run0_eq

private def box27686_16_gram1350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1350_run0 0 0 1 7 (-33774600269927) false).map Grid.toRows)
private def box27686_16_gram1350_left : Option (Grid 12) := box27686_16_gram1350_leftRows.map Grid.ofRows
private theorem box27686_16_gram1350_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1350_run0 0 0 1 7 (-33774600269927) false = box27686_16_gram1350_left := by decide +kernel

private def box27686_16_gram1350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1350_run0 0 0 1 7 (-33774600269927) true).map Grid.toRows)
private def box27686_16_gram1350_right : Option (Grid 12) := box27686_16_gram1350_rightRows.map Grid.ofRows
private theorem box27686_16_gram1350_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1350_run0 0 0 1 7 (-33774600269927) true = box27686_16_gram1350_right := by decide +kernel

private def box27686_16_gram1351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1350_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984084a721a7617587a375a382a380a3a273827381732173a073a372762132a021a761a587a3a2732173a0739753a6537653a372635280a15371954153419731403132a0a2735273a0739143a372a07275a15471a37153714371703132a0))).map Grid.toRows)
private def box27686_16_gram1351_run0 : Option (Grid 12) := box27686_16_gram1351_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1351_run0_eq : (box27686_16_gram1350_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984084a721a7617587a375a382a380a3a273827381732173a073a372762132a021a761a587a3a2732173a0739753a6537653a372635280a15371954153419731403132a0a2735273a0739143a372a07275a15471a37153714371703132a0)) = box27686_16_gram1351_run0 := by decide +kernel

private def box27686_16_gram1351_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1351_run0.bind (run row27686Orientation.signs 21 0x86b996b898b6967186217621984084a721a7617587a375a382a380a3a273827381732173a073a3727621))).map Grid.toRows)
private def box27686_16_gram1351_run32 : Option (Grid 12) := box27686_16_gram1351_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1351_run32_eq : (box27686_16_gram1351_run0.bind (run row27686Orientation.signs 21 0x86b996b898b6967186217621984084a721a7617587a375a382a380a3a273827381732173a073a3727621)) = box27686_16_gram1351_run32 := by decide +kernel

private theorem box27686_16_gram1351_run : box27686_16_gram1350_left.bind (run row27686Orientation.signs 53 0x86b996b898b6967186217621984084a721a7617587a375a382a380a3a273827381732173a073a372762132a021a761a587a3a2732173a0739753a6537653a372635280a15371954153419731403132a0a2735273a0739143a372a07275a15471a37153714371703132a0) = box27686_16_gram1351_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x86b996b898b6967186217621984084a721a7617587a375a382a380a3a273827381732173a073a372762132a021a761a587a3a2732173a0739753a6537653a372635280a15371954153419731403132a0a2735273a0739143a372a07275a15471a37153714371703132a0 box27686_16_gram1351_run0_eq (box27686_16_gram1351_run32_eq)

def box27686_16_gram1351 : Tree 12 := .close 53 0x86b996b898b6967186217621984084a721a7617587a375a382a380a3a273827381732173a073a372762132a021a761a587a3a2732173a0739753a6537653a372635280a15371954153419731403132a0a2735273a0739143a372a07275a15471a37153714371703132a0
private theorem box27686_16_gram1351_checked : box27686_16_gram1351.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1350_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1351_run (by decide +kernel)

private def box27686_16_gram1352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1350_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371))).map Grid.toRows)
private def box27686_16_gram1352_run0 : Option (Grid 12) := box27686_16_gram1352_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1352_run0_eq : (box27686_16_gram1350_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371)) = box27686_16_gram1352_run0 := by decide +kernel

private theorem box27686_16_gram1352_run : box27686_16_gram1350_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371) = box27686_16_gram1352_run0 :=
  box27686_16_gram1352_run0_eq

def box27686_16_gram1352 : Tree 12 := .close 5 0x312032a721a7a273a371
private theorem box27686_16_gram1352_checked : box27686_16_gram1352.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1350_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1352_run (by decide +kernel)

def box27686_16_gram1350 : Tree 12 := .split 16 0x6372a031a273a37232a043a7a273a37232a0a27332a0a273a073a072a3717031 1 7 (-33774600269927) box27686_16_gram1351 box27686_16_gram1352
private theorem box27686_16_gram1350_checked : box27686_16_gram1350.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1349_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1350_run box27686_16_gram1350_left_eq box27686_16_gram1350_right_eq box27686_16_gram1351_checked box27686_16_gram1352_checked

private def box27686_16_gram1353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1349_right.bind (run row27686Orientation.signs 24 0x321032a721a7a273a372a3212130321021a7a273a3722130321021a7a273a37232a0213032a7a273a073a072a3717031))).map Grid.toRows)
private def box27686_16_gram1353_run0 : Option (Grid 12) := box27686_16_gram1353_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1353_run0_eq : (box27686_16_gram1349_right.bind (run row27686Orientation.signs 24 0x321032a721a7a273a372a3212130321021a7a273a3722130321021a7a273a37232a0213032a7a273a073a072a3717031)) = box27686_16_gram1353_run0 := by decide +kernel

private theorem box27686_16_gram1353_run : box27686_16_gram1349_right.bind (run row27686Orientation.signs 24 0x321032a721a7a273a372a3212130321021a7a273a3722130321021a7a273a37232a0213032a7a273a073a072a3717031) = box27686_16_gram1353_run0 :=
  box27686_16_gram1353_run0_eq

def box27686_16_gram1353 : Tree 12 := .close 24 0x321032a721a7a273a372a3212130321021a7a273a3722130321021a7a273a37232a0213032a7a273a073a072a3717031
private theorem box27686_16_gram1353_checked : box27686_16_gram1353.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1349_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1353_run (by decide +kernel)

def box27686_16_gram1349 : Tree 12 := .split 10 0x32a0a27332a0a273a03187a175a154a1a471a371 3 7 (75615993679327) box27686_16_gram1350 box27686_16_gram1353
private theorem box27686_16_gram1349_checked : box27686_16_gram1349.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1331_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1349_run box27686_16_gram1349_left_eq box27686_16_gram1349_right_eq box27686_16_gram1350_checked box27686_16_gram1353_checked

def box27686_16_gram1331 : Tree 12 := .split 2 0xa0727031 1 10 (137666693116435) box27686_16_gram1332 box27686_16_gram1349
theorem box27686_16_gram1331_checked : box27686_16_gram1331.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1283_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1331_run box27686_16_gram1331_left_eq box27686_16_gram1331_right_eq box27686_16_gram1332_checked box27686_16_gram1349_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
