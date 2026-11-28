module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_14_gram1201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1161_right.bind (run row27686Orientation.signs 2 0xa0727031))).map Grid.toRows)
private def box27686_14_gram1201_run0 : Option (Grid 12) := box27686_14_gram1201_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1201_run0_eq : (box27686_14_gram1161_right.bind (run row27686Orientation.signs 2 0xa0727031)) = box27686_14_gram1201_run0 := by decide +kernel

private theorem box27686_14_gram1201_run : box27686_14_gram1161_right.bind (run row27686Orientation.signs 2 0xa0727031) = box27686_14_gram1201_run0 :=
  box27686_14_gram1201_run0_eq

private def box27686_14_gram1201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1201_run0 0 0 1 10 (137029133327610) false).map Grid.toRows)
private def box27686_14_gram1201_left : Option (Grid 12) := box27686_14_gram1201_leftRows.map Grid.ofRows
private theorem box27686_14_gram1201_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1201_run0 0 0 1 10 (137029133327610) false = box27686_14_gram1201_left := by decide +kernel

private def box27686_14_gram1201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1201_run0 0 0 1 10 (137029133327610) true).map Grid.toRows)
private def box27686_14_gram1201_right : Option (Grid 12) := box27686_14_gram1201_rightRows.map Grid.ofRows
private theorem box27686_14_gram1201_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1201_run0 0 0 1 10 (137029133327610) true = box27686_14_gram1201_right := by decide +kernel

private def box27686_14_gram1202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1201_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_14_gram1202_run0 : Option (Grid 12) := box27686_14_gram1202_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1202_run0_eq : (box27686_14_gram1201_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_14_gram1202_run0 := by decide +kernel

private theorem box27686_14_gram1202_run : box27686_14_gram1201_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_14_gram1202_run0 :=
  box27686_14_gram1202_run0_eq

private def box27686_14_gram1202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1202_run0 0 0 3 7 (74934844523091) false).map Grid.toRows)
private def box27686_14_gram1202_left : Option (Grid 12) := box27686_14_gram1202_leftRows.map Grid.ofRows
private theorem box27686_14_gram1202_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1202_run0 0 0 3 7 (74934844523091) false = box27686_14_gram1202_left := by decide +kernel

private def box27686_14_gram1202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1202_run0 0 0 3 7 (74934844523091) true).map Grid.toRows)
private def box27686_14_gram1202_right : Option (Grid 12) := box27686_14_gram1202_rightRows.map Grid.ofRows
private theorem box27686_14_gram1202_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1202_run0 0 0 3 7 (74934844523091) true = box27686_14_gram1202_right := by decide +kernel

private def box27686_14_gram1203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1202_left.bind (run row27686Orientation.signs 9 0x765321306320321043a721736072a3713270))).map Grid.toRows)
private def box27686_14_gram1203_run0 : Option (Grid 12) := box27686_14_gram1203_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1203_run0_eq : (box27686_14_gram1202_left.bind (run row27686Orientation.signs 9 0x765321306320321043a721736072a3713270)) = box27686_14_gram1203_run0 := by decide +kernel

private theorem box27686_14_gram1203_run : box27686_14_gram1202_left.bind (run row27686Orientation.signs 9 0x765321306320321043a721736072a3713270) = box27686_14_gram1203_run0 :=
  box27686_14_gram1203_run0_eq

private def box27686_14_gram1203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1203_run0 0 0 1 7 (-32734854658264) false).map Grid.toRows)
private def box27686_14_gram1203_left : Option (Grid 12) := box27686_14_gram1203_leftRows.map Grid.ofRows
private theorem box27686_14_gram1203_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1203_run0 0 0 1 7 (-32734854658264) false = box27686_14_gram1203_left := by decide +kernel

private def box27686_14_gram1203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1203_run0 0 0 1 7 (-32734854658264) true).map Grid.toRows)
private def box27686_14_gram1203_right : Option (Grid 12) := box27686_14_gram1203_rightRows.map Grid.ofRows
private theorem box27686_14_gram1203_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1203_run0 0 0 1 7 (-32734854658264) true = box27686_14_gram1203_right := by decide +kernel

private def box27686_14_gram1204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1203_left.bind (run row27686Orientation.signs 21 0x5273217332102173321021733210217332102173537140316320321021739143a072607275a143717031))).map Grid.toRows)
private def box27686_14_gram1204_run0 : Option (Grid 12) := box27686_14_gram1204_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1204_run0_eq : (box27686_14_gram1203_left.bind (run row27686Orientation.signs 21 0x5273217332102173321021733210217332102173537140316320321021739143a072607275a143717031)) = box27686_14_gram1204_run0 := by decide +kernel

private theorem box27686_14_gram1204_run : box27686_14_gram1203_left.bind (run row27686Orientation.signs 21 0x5273217332102173321021733210217332102173537140316320321021739143a072607275a143717031) = box27686_14_gram1204_run0 :=
  box27686_14_gram1204_run0_eq

private def box27686_14_gram1204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1204_run0 0 0 1 10 (125440880142127) false).map Grid.toRows)
private def box27686_14_gram1204_left : Option (Grid 12) := box27686_14_gram1204_leftRows.map Grid.ofRows
private theorem box27686_14_gram1204_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1204_run0 0 0 1 10 (125440880142127) false = box27686_14_gram1204_left := by decide +kernel

private def box27686_14_gram1204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1204_run0 0 0 1 10 (125440880142127) true).map Grid.toRows)
private def box27686_14_gram1204_right : Option (Grid 12) := box27686_14_gram1204_rightRows.map Grid.ofRows
private theorem box27686_14_gram1204_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1204_run0 0 0 1 10 (125440880142127) true = box27686_14_gram1204_right := by decide +kernel

private def box27686_14_gram1205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1204_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671867163717621984086b996b8617597838173807387a196717051503186217621984061a5849397838273817380739753765387a195415341a62184a0984084a761a5817380735073914387a1547153714031a62143a761a587a3a2732173a073a653635275a1a471a3713210))).map Grid.toRows)
private def box27686_14_gram1205_run0 : Option (Grid 12) := box27686_14_gram1205_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1205_run0_eq : (box27686_14_gram1204_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671867163717621984086b996b8617597838173807387a196717051503186217621984061a5849397838273817380739753765387a195415341a62184a0984084a761a5817380735073914387a1547153714031a62143a761a587a3a2732173a073a653635275a1a471a3713210)) = box27686_14_gram1205_run0 := by decide +kernel

private def box27686_14_gram1205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1205_run0.bind (run row27686Orientation.signs 27 0x63b996b8b39898b69671867163717621984086b996b8617597838173807387a196717051503186217621984061a58493978382738173))).map Grid.toRows)
private def box27686_14_gram1205_run32 : Option (Grid 12) := box27686_14_gram1205_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1205_run32_eq : (box27686_14_gram1205_run0.bind (run row27686Orientation.signs 27 0x63b996b8b39898b69671867163717621984086b996b8617597838173807387a196717051503186217621984061a58493978382738173)) = box27686_14_gram1205_run32 := by decide +kernel

private theorem box27686_14_gram1205_run : box27686_14_gram1204_left.bind (run row27686Orientation.signs 59 0x63b996b8b39898b69671867163717621984086b996b8617597838173807387a196717051503186217621984061a5849397838273817380739753765387a195415341a62184a0984084a761a5817380735073914387a1547153714031a62143a761a587a3a2732173a073a653635275a1a471a3713210) = box27686_14_gram1205_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x63b996b8b39898b69671867163717621984086b996b8617597838173807387a196717051503186217621984061a5849397838273817380739753765387a195415341a62184a0984084a761a5817380735073914387a1547153714031a62143a761a587a3a2732173a073a653635275a1a471a3713210 box27686_14_gram1205_run0_eq (box27686_14_gram1205_run32_eq)

def box27686_14_gram1205 : Tree 12 := .close 59 0x63b996b8b39898b69671867163717621984086b996b8617597838173807387a196717051503186217621984061a5849397838273817380739753765387a195415341a62184a0984084a761a5817380735073914387a1547153714031a62143a761a587a3a2732173a073a653635275a1a471a3713210
private theorem box27686_14_gram1205_checked : box27686_14_gram1205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1204_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1205_run (by decide +kernel)

private def box27686_14_gram1206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1204_right.bind (run row27686Orientation.signs 32 0x826186b996b898b6617582a396718671762198a032a0a94061758173807387a1a05170515031762161a58273217350739753a6537653954363525371954132a087a3a2735273a07375a154a1a471a371))).map Grid.toRows)
private def box27686_14_gram1206_run0 : Option (Grid 12) := box27686_14_gram1206_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1206_run0_eq : (box27686_14_gram1204_right.bind (run row27686Orientation.signs 32 0x826186b996b898b6617582a396718671762198a032a0a94061758173807387a1a05170515031762161a58273217350739753a6537653954363525371954132a087a3a2735273a07375a154a1a471a371)) = box27686_14_gram1206_run0 := by decide +kernel

private def box27686_14_gram1206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1206_run0.bind (run row27686Orientation.signs 8 0x826186b996b898b6617582a396718671))).map Grid.toRows)
private def box27686_14_gram1206_run32 : Option (Grid 12) := box27686_14_gram1206_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1206_run32_eq : (box27686_14_gram1206_run0.bind (run row27686Orientation.signs 8 0x826186b996b898b6617582a396718671)) = box27686_14_gram1206_run32 := by decide +kernel

private theorem box27686_14_gram1206_run : box27686_14_gram1204_right.bind (run row27686Orientation.signs 40 0x826186b996b898b6617582a396718671762198a032a0a94061758173807387a1a05170515031762161a58273217350739753a6537653954363525371954132a087a3a2735273a07375a154a1a471a371) = box27686_14_gram1206_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x826186b996b898b6617582a396718671762198a032a0a94061758173807387a1a05170515031762161a58273217350739753a6537653954363525371954132a087a3a2735273a07375a154a1a471a371 box27686_14_gram1206_run0_eq (box27686_14_gram1206_run32_eq)

def box27686_14_gram1206 : Tree 12 := .close 40 0x826186b996b898b6617582a396718671762198a032a0a94061758173807387a1a05170515031762161a58273217350739753a6537653954363525371954132a087a3a2735273a07375a154a1a471a371
private theorem box27686_14_gram1206_checked : box27686_14_gram1206.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1204_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1206_run (by decide +kernel)

def box27686_14_gram1204 : Tree 12 := .split 21 0x5273217332102173321021733210217332102173537140316320321021739143a072607275a143717031 1 10 (125440880142127) box27686_14_gram1205 box27686_14_gram1206
private theorem box27686_14_gram1204_checked : box27686_14_gram1204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1203_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1204_run box27686_14_gram1204_left_eq box27686_14_gram1204_right_eq box27686_14_gram1205_checked box27686_14_gram1206_checked

private def box27686_14_gram1207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1203_right.bind (run row27686Orientation.signs 32 0x64a5a671967176212130321061754273a0727621213032106175a27382739731503176212130321061a59753a65376539143635253719541403121306320321043a787a352732173914375a15471a371537143717031))).map Grid.toRows)
private def box27686_14_gram1207_run0 : Option (Grid 12) := box27686_14_gram1207_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1207_run0_eq : (box27686_14_gram1203_right.bind (run row27686Orientation.signs 32 0x64a5a671967176212130321061754273a0727621213032106175a27382739731503176212130321061a59753a65376539143635253719541403121306320321043a787a352732173914375a15471a371537143717031)) = box27686_14_gram1207_run0 := by decide +kernel

private def box27686_14_gram1207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1207_run0.bind (run row27686Orientation.signs 11 0x64a5a671967176212130321061754273a07276212130))).map Grid.toRows)
private def box27686_14_gram1207_run32 : Option (Grid 12) := box27686_14_gram1207_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1207_run32_eq : (box27686_14_gram1207_run0.bind (run row27686Orientation.signs 11 0x64a5a671967176212130321061754273a07276212130)) = box27686_14_gram1207_run32 := by decide +kernel

private theorem box27686_14_gram1207_run : box27686_14_gram1203_right.bind (run row27686Orientation.signs 43 0x64a5a671967176212130321061754273a0727621213032106175a27382739731503176212130321061a59753a65376539143635253719541403121306320321043a787a352732173914375a15471a371537143717031) = box27686_14_gram1207_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x64a5a671967176212130321061754273a0727621213032106175a27382739731503176212130321061a59753a65376539143635253719541403121306320321043a787a352732173914375a15471a371537143717031 box27686_14_gram1207_run0_eq (box27686_14_gram1207_run32_eq)

private def box27686_14_gram1207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1207_run32 0 0 1 10 (125440880142127) false).map Grid.toRows)
private def box27686_14_gram1207_left : Option (Grid 12) := box27686_14_gram1207_leftRows.map Grid.ofRows
private theorem box27686_14_gram1207_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1207_run32 0 0 1 10 (125440880142127) false = box27686_14_gram1207_left := by decide +kernel

private def box27686_14_gram1207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1207_run32 0 0 1 10 (125440880142127) true).map Grid.toRows)
private def box27686_14_gram1207_right : Option (Grid 12) := box27686_14_gram1207_rightRows.map Grid.ofRows
private theorem box27686_14_gram1207_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1207_run32 0 0 1 10 (125440880142127) true = box27686_14_gram1207_right := by decide +kernel

private def box27686_14_gram1208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1207_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b686719840964096b898b696756475957481738073975384a2605287a164a1a6718671647163715371826195418621984084a742a7617587a382a380a3a27352738173a0738073507387a175a154a1a471a371))).map Grid.toRows)
private def box27686_14_gram1208_run0 : Option (Grid 12) := box27686_14_gram1208_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1208_run0_eq : (box27686_14_gram1207_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b686719840964096b898b696756475957481738073975384a2605287a164a1a6718671647163715371826195418621984084a742a7617587a382a380a3a27352738173a0738073507387a175a154a1a471a371)) = box27686_14_gram1208_run0 := by decide +kernel

private def box27686_14_gram1208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1208_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b686719840964096b898b69675647595748173))).map Grid.toRows)
private def box27686_14_gram1208_run32 : Option (Grid 12) := box27686_14_gram1208_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1208_run32_eq : (box27686_14_gram1208_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b686719840964096b898b69675647595748173)) = box27686_14_gram1208_run32 := by decide +kernel

private theorem box27686_14_gram1208_run : box27686_14_gram1207_left.bind (run row27686Orientation.signs 45 0x63b996b8b39898b686719840964096b898b696756475957481738073975384a2605287a164a1a6718671647163715371826195418621984084a742a7617587a382a380a3a27352738173a0738073507387a175a154a1a471a371) = box27686_14_gram1208_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x63b996b8b39898b686719840964096b898b696756475957481738073975384a2605287a164a1a6718671647163715371826195418621984084a742a7617587a382a380a3a27352738173a0738073507387a175a154a1a471a371 box27686_14_gram1208_run0_eq (box27686_14_gram1208_run32_eq)

def box27686_14_gram1208 : Tree 12 := .close 45 0x63b996b8b39898b686719840964096b898b696756475957481738073975384a2605287a164a1a6718671647163715371826195418621984084a742a7617587a382a380a3a27352738173a0738073507387a175a154a1a471a371
private theorem box27686_14_gram1208_checked : box27686_14_gram1208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1207_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1208_run (by decide +kernel)

private def box27686_14_gram1209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1207_right.bind (run row27686Orientation.signs 32 0x8162826186b996b821a798b6617582a3a27381738671762132a098409640213084a787a3a2738173a0738073a372647140317621602132a02130321043a721a76475617587a3a273a07387a175a164a154a1a371))).map Grid.toRows)
private def box27686_14_gram1209_run0 : Option (Grid 12) := box27686_14_gram1209_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1209_run0_eq : (box27686_14_gram1207_right.bind (run row27686Orientation.signs 32 0x8162826186b996b821a798b6617582a3a27381738671762132a098409640213084a787a3a2738173a0738073a372647140317621602132a02130321043a721a76475617587a3a273a07387a175a164a154a1a371)) = box27686_14_gram1209_run0 := by decide +kernel

private def box27686_14_gram1209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1209_run0.bind (run row27686Orientation.signs 10 0x8162826186b996b821a798b6617582a3a2738173))).map Grid.toRows)
private def box27686_14_gram1209_run32 : Option (Grid 12) := box27686_14_gram1209_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1209_run32_eq : (box27686_14_gram1209_run0.bind (run row27686Orientation.signs 10 0x8162826186b996b821a798b6617582a3a2738173)) = box27686_14_gram1209_run32 := by decide +kernel

private theorem box27686_14_gram1209_run : box27686_14_gram1207_right.bind (run row27686Orientation.signs 42 0x8162826186b996b821a798b6617582a3a27381738671762132a098409640213084a787a3a2738173a0738073a372647140317621602132a02130321043a721a76475617587a3a273a07387a175a164a154a1a371) = box27686_14_gram1209_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x8162826186b996b821a798b6617582a3a27381738671762132a098409640213084a787a3a2738173a0738073a372647140317621602132a02130321043a721a76475617587a3a273a07387a175a164a154a1a371 box27686_14_gram1209_run0_eq (box27686_14_gram1209_run32_eq)

def box27686_14_gram1209 : Tree 12 := .close 42 0x8162826186b996b821a798b6617582a3a27381738671762132a098409640213084a787a3a2738173a0738073a372647140317621602132a02130321043a721a76475617587a3a273a07387a175a164a154a1a371
private theorem box27686_14_gram1209_checked : box27686_14_gram1209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1207_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1209_run (by decide +kernel)

def box27686_14_gram1207 : Tree 12 := .split 43 0x64a5a671967176212130321061754273a0727621213032106175a27382739731503176212130321061a59753a65376539143635253719541403121306320321043a787a352732173914375a15471a371537143717031 1 10 (125440880142127) box27686_14_gram1208 box27686_14_gram1209
private theorem box27686_14_gram1207_checked : box27686_14_gram1207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1203_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1207_run box27686_14_gram1207_left_eq box27686_14_gram1207_right_eq box27686_14_gram1208_checked box27686_14_gram1209_checked

def box27686_14_gram1203 : Tree 12 := .split 9 0x765321306320321043a721736072a3713270 1 7 (-32734854658264) box27686_14_gram1204 box27686_14_gram1207
private theorem box27686_14_gram1203_checked : box27686_14_gram1203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1202_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1203_run box27686_14_gram1203_left_eq box27686_14_gram1203_right_eq box27686_14_gram1204_checked box27686_14_gram1207_checked

private def box27686_14_gram1210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1202_right.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_14_gram1210_run0 : Option (Grid 12) := box27686_14_gram1210_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1210_run0_eq : (box27686_14_gram1202_right.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_14_gram1210_run0 := by decide +kernel

private theorem box27686_14_gram1210_run : box27686_14_gram1202_right.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_14_gram1210_run0 :=
  box27686_14_gram1210_run0_eq

private def box27686_14_gram1210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1210_run0 0 0 1 7 (-32734854658264) false).map Grid.toRows)
private def box27686_14_gram1210_left : Option (Grid 12) := box27686_14_gram1210_leftRows.map Grid.ofRows
private theorem box27686_14_gram1210_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1210_run0 0 0 1 7 (-32734854658264) false = box27686_14_gram1210_left := by decide +kernel

private def box27686_14_gram1210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1210_run0 0 0 1 7 (-32734854658264) true).map Grid.toRows)
private def box27686_14_gram1210_right : Option (Grid 12) := box27686_14_gram1210_rightRows.map Grid.ofRows
private theorem box27686_14_gram1210_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1210_run0 0 0 1 7 (-32734854658264) true = box27686_14_gram1210_right := by decide +kernel

private def box27686_14_gram1211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1210_left.bind (run row27686Orientation.signs 9 0x6320403132709143a0726072537143717031))).map Grid.toRows)
private def box27686_14_gram1211_run0 : Option (Grid 12) := box27686_14_gram1211_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1211_run0_eq : (box27686_14_gram1210_left.bind (run row27686Orientation.signs 9 0x6320403132709143a0726072537143717031)) = box27686_14_gram1211_run0 := by decide +kernel

private theorem box27686_14_gram1211_run : box27686_14_gram1210_left.bind (run row27686Orientation.signs 9 0x6320403132709143a0726072537143717031) = box27686_14_gram1211_run0 :=
  box27686_14_gram1211_run0_eq

private def box27686_14_gram1211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1211_run0 0 0 1 10 (125440880142127) false).map Grid.toRows)
private def box27686_14_gram1211_left : Option (Grid 12) := box27686_14_gram1211_leftRows.map Grid.ofRows
private theorem box27686_14_gram1211_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1211_run0 0 0 1 10 (125440880142127) false = box27686_14_gram1211_left := by decide +kernel

private def box27686_14_gram1211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1211_run0 0 0 1 10 (125440880142127) true).map Grid.toRows)
private def box27686_14_gram1211_right : Option (Grid 12) := box27686_14_gram1211_rightRows.map Grid.ofRows
private theorem box27686_14_gram1211_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1211_run0 0 0 1 10 (125440880142127) true = box27686_14_gram1211_right := by decide +kernel

private def box27686_14_gram1212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1211_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967596718671762196b861a5a621862161a5a62161a576539571a621984082a761a59783a273827321738073a653635287a184a132708493819370519541503184a098405273807350739753914354715371954184a743a787a3a07387a175a154a1a471a371))).map Grid.toRows)
private def box27686_14_gram1212_run0 : Option (Grid 12) := box27686_14_gram1212_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1212_run0_eq : (box27686_14_gram1211_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967596718671762196b861a5a621862161a5a62161a576539571a621984082a761a59783a273827321738073a653635287a184a132708493819370519541503184a098405273807350739753914354715371954184a743a787a3a07387a175a154a1a471a371)) = box27686_14_gram1212_run0 := by decide +kernel

private def box27686_14_gram1212_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1212_run0.bind (run row27686Orientation.signs 22 0x86b996b898b6967596718671762196b861a5a621862161a5a62161a576539571a621984082a761a59783a273))).map Grid.toRows)
private def box27686_14_gram1212_run32 : Option (Grid 12) := box27686_14_gram1212_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1212_run32_eq : (box27686_14_gram1212_run0.bind (run row27686Orientation.signs 22 0x86b996b898b6967596718671762196b861a5a621862161a5a62161a576539571a621984082a761a59783a273)) = box27686_14_gram1212_run32 := by decide +kernel

private theorem box27686_14_gram1212_run : box27686_14_gram1211_left.bind (run row27686Orientation.signs 54 0x86b996b898b6967596718671762196b861a5a621862161a5a62161a576539571a621984082a761a59783a273827321738073a653635287a184a132708493819370519541503184a098405273807350739753914354715371954184a743a787a3a07387a175a154a1a471a371) = box27686_14_gram1212_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x86b996b898b6967596718671762196b861a5a621862161a5a62161a576539571a621984082a761a59783a273827321738073a653635287a184a132708493819370519541503184a098405273807350739753914354715371954184a743a787a3a07387a175a154a1a471a371 box27686_14_gram1212_run0_eq (box27686_14_gram1212_run32_eq)

def box27686_14_gram1212 : Tree 12 := .close 54 0x86b996b898b6967596718671762196b861a5a621862161a5a62161a576539571a621984082a761a59783a273827321738073a653635287a184a132708493819370519541503184a098405273807350739753914354715371954184a743a787a3a07387a175a154a1a471a371
private theorem box27686_14_gram1212_checked : box27686_14_gram1212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1211_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1212_run (by decide +kernel)

private def box27686_14_gram1213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1211_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718671762198a0a9406175a05150317621974021a761a5a2738173217380739753a653765395436352547153717051954132a087a3a2735273a073507387a175a154a1a471a371))).map Grid.toRows)
private def box27686_14_gram1213_run0 : Option (Grid 12) := box27686_14_gram1213_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1213_run0_eq : (box27686_14_gram1211_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718671762198a0a9406175a05150317621974021a761a5a2738173217380739753a653765395436352547153717051954132a087a3a2735273a073507387a175a154a1a471a371)) = box27686_14_gram1213_run0 := by decide +kernel

private def box27686_14_gram1213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1213_run0.bind (run row27686Orientation.signs 7 0x86b996b898b696718671762198a0))).map Grid.toRows)
private def box27686_14_gram1213_run32 : Option (Grid 12) := box27686_14_gram1213_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1213_run32_eq : (box27686_14_gram1213_run0.bind (run row27686Orientation.signs 7 0x86b996b898b696718671762198a0)) = box27686_14_gram1213_run32 := by decide +kernel

private theorem box27686_14_gram1213_run : box27686_14_gram1211_right.bind (run row27686Orientation.signs 39 0x86b996b898b696718671762198a0a9406175a05150317621974021a761a5a2738173217380739753a653765395436352547153717051954132a087a3a2735273a073507387a175a154a1a471a371) = box27686_14_gram1213_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x86b996b898b696718671762198a0a9406175a05150317621974021a761a5a2738173217380739753a653765395436352547153717051954132a087a3a2735273a073507387a175a154a1a471a371 box27686_14_gram1213_run0_eq (box27686_14_gram1213_run32_eq)

def box27686_14_gram1213 : Tree 12 := .close 39 0x86b996b898b696718671762198a0a9406175a05150317621974021a761a5a2738173217380739753a653765395436352547153717051954132a087a3a2735273a073507387a175a154a1a471a371
private theorem box27686_14_gram1213_checked : box27686_14_gram1213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1211_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1213_run (by decide +kernel)

def box27686_14_gram1211 : Tree 12 := .split 9 0x6320403132709143a0726072537143717031 1 10 (125440880142127) box27686_14_gram1212 box27686_14_gram1213
private theorem box27686_14_gram1211_checked : box27686_14_gram1211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1210_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1211_run box27686_14_gram1211_left_eq box27686_14_gram1211_right_eq box27686_14_gram1212_checked box27686_14_gram1213_checked

private def box27686_14_gram1214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1210_right.bind (run row27686Orientation.signs 31 0x61a52173a6537653635232a0a2738273527332a0a273a07232a097406320a2739143a07253714031327043a787a3a073607275a15471a371437176517031))).map Grid.toRows)
private def box27686_14_gram1214_run0 : Option (Grid 12) := box27686_14_gram1214_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1214_run0_eq : (box27686_14_gram1210_right.bind (run row27686Orientation.signs 31 0x61a52173a6537653635232a0a2738273527332a0a273a07232a097406320a2739143a07253714031327043a787a3a073607275a15471a371437176517031)) = box27686_14_gram1214_run0 := by decide +kernel

private theorem box27686_14_gram1214_run : box27686_14_gram1210_right.bind (run row27686Orientation.signs 31 0x61a52173a6537653635232a0a2738273527332a0a273a07232a097406320a2739143a07253714031327043a787a3a073607275a15471a371437176517031) = box27686_14_gram1214_run0 :=
  box27686_14_gram1214_run0_eq

private def box27686_14_gram1214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1214_run0 0 0 1 10 (125440880142127) false).map Grid.toRows)
private def box27686_14_gram1214_left : Option (Grid 12) := box27686_14_gram1214_leftRows.map Grid.ofRows
private theorem box27686_14_gram1214_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1214_run0 0 0 1 10 (125440880142127) false = box27686_14_gram1214_left := by decide +kernel

private def box27686_14_gram1214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1214_run0 0 0 1 10 (125440880142127) true).map Grid.toRows)
private def box27686_14_gram1214_right : Option (Grid 12) := box27686_14_gram1214_rightRows.map Grid.ofRows
private theorem box27686_14_gram1214_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1214_run0 0 0 1 10 (125440880142127) true = box27686_14_gram1214_right := by decide +kernel

private def box27686_14_gram1215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1214_left.bind (run row27686Orientation.signs 32 0x218686a561a5a685617585a375a382a381a371a38573a2732173a382a6718261854132a0849086b996b898b696756175a2738273817387a196718671762132a0984084a721a76175a2738173217380739753a07287a153719541762132a021a761a587a3a2738173a07387a175a154a1a371a621))).map Grid.toRows)
private def box27686_14_gram1215_run0 : Option (Grid 12) := box27686_14_gram1215_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1215_run0_eq : (box27686_14_gram1214_left.bind (run row27686Orientation.signs 32 0x218686a561a5a685617585a375a382a381a371a38573a2732173a382a6718261854132a0849086b996b898b696756175a2738273817387a196718671762132a0984084a721a76175a2738173217380739753a07287a153719541762132a021a761a587a3a2738173a07387a175a154a1a371a621)) = box27686_14_gram1215_run0 := by decide +kernel

private def box27686_14_gram1215_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1215_run0.bind (run row27686Orientation.signs 26 0x218686a561a5a685617585a375a382a381a371a38573a2732173a382a6718261854132a0849086b996b898b696756175a2738273))).map Grid.toRows)
private def box27686_14_gram1215_run32 : Option (Grid 12) := box27686_14_gram1215_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1215_run32_eq : (box27686_14_gram1215_run0.bind (run row27686Orientation.signs 26 0x218686a561a5a685617585a375a382a381a371a38573a2732173a382a6718261854132a0849086b996b898b696756175a2738273)) = box27686_14_gram1215_run32 := by decide +kernel

private theorem box27686_14_gram1215_run : box27686_14_gram1214_left.bind (run row27686Orientation.signs 58 0x218686a561a5a685617585a375a382a381a371a38573a2732173a382a6718261854132a0849086b996b898b696756175a2738273817387a196718671762132a0984084a721a76175a2738173217380739753a07287a153719541762132a021a761a587a3a2738173a07387a175a154a1a371a621) = box27686_14_gram1215_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x218686a561a5a685617585a375a382a381a371a38573a2732173a382a6718261854132a0849086b996b898b696756175a2738273817387a196718671762132a0984084a721a76175a2738173217380739753a07287a153719541762132a021a761a587a3a2738173a07387a175a154a1a371a621 box27686_14_gram1215_run0_eq (box27686_14_gram1215_run32_eq)

def box27686_14_gram1215 : Tree 12 := .close 58 0x218686a561a5a685617585a375a382a381a371a38573a2732173a382a6718261854132a0849086b996b898b696756175a2738273817387a196718671762132a0984084a721a76175a2738173217380739753a07287a153719541762132a021a761a587a3a2738173a07387a175a154a1a371a621
private theorem box27686_14_gram1215_checked : box27686_14_gram1215.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1214_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1215_run (by decide +kernel)

private def box27686_14_gram1216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1214_right.bind (run row27686Orientation.signs 32 0x8162813282612130321086b996b821a798b696758675617587a385a382a38573a2739753a3725371a271954185418621762198a032a0a9402130321084a732a721a761a580a3a273a07387a175a154a1a371a451))).map Grid.toRows)
private def box27686_14_gram1216_run0 : Option (Grid 12) := box27686_14_gram1216_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1216_run0_eq : (box27686_14_gram1214_right.bind (run row27686Orientation.signs 32 0x8162813282612130321086b996b821a798b696758675617587a385a382a38573a2739753a3725371a271954185418621762198a032a0a9402130321084a732a721a761a580a3a273a07387a175a154a1a371a451)) = box27686_14_gram1216_run0 := by decide +kernel

private def box27686_14_gram1216_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1216_run0.bind (run row27686Orientation.signs 10 0x8162813282612130321086b996b821a798b69675))).map Grid.toRows)
private def box27686_14_gram1216_run32 : Option (Grid 12) := box27686_14_gram1216_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1216_run32_eq : (box27686_14_gram1216_run0.bind (run row27686Orientation.signs 10 0x8162813282612130321086b996b821a798b69675)) = box27686_14_gram1216_run32 := by decide +kernel

private theorem box27686_14_gram1216_run : box27686_14_gram1214_right.bind (run row27686Orientation.signs 42 0x8162813282612130321086b996b821a798b696758675617587a385a382a38573a2739753a3725371a271954185418621762198a032a0a9402130321084a732a721a761a580a3a273a07387a175a154a1a371a451) = box27686_14_gram1216_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x8162813282612130321086b996b821a798b696758675617587a385a382a38573a2739753a3725371a271954185418621762198a032a0a9402130321084a732a721a761a580a3a273a07387a175a154a1a371a451 box27686_14_gram1216_run0_eq (box27686_14_gram1216_run32_eq)

def box27686_14_gram1216 : Tree 12 := .close 42 0x8162813282612130321086b996b821a798b696758675617587a385a382a38573a2739753a3725371a271954185418621762198a032a0a9402130321084a732a721a761a580a3a273a07387a175a154a1a371a451
private theorem box27686_14_gram1216_checked : box27686_14_gram1216.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1214_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1216_run (by decide +kernel)

def box27686_14_gram1214 : Tree 12 := .split 31 0x61a52173a6537653635232a0a2738273527332a0a273a07232a097406320a2739143a07253714031327043a787a3a073607275a15471a371437176517031 1 10 (125440880142127) box27686_14_gram1215 box27686_14_gram1216
private theorem box27686_14_gram1214_checked : box27686_14_gram1214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1210_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1214_run box27686_14_gram1214_left_eq box27686_14_gram1214_right_eq box27686_14_gram1215_checked box27686_14_gram1216_checked

def box27686_14_gram1210 : Tree 12 := .split 2 0x43a7a371 1 7 (-32734854658264) box27686_14_gram1211 box27686_14_gram1214
private theorem box27686_14_gram1210_checked : box27686_14_gram1210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1202_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1210_run box27686_14_gram1210_left_eq box27686_14_gram1210_right_eq box27686_14_gram1211_checked box27686_14_gram1214_checked

def box27686_14_gram1202 : Tree 12 := .split 2 0x75a1a471 3 7 (74934844523091) box27686_14_gram1203 box27686_14_gram1210
private theorem box27686_14_gram1202_checked : box27686_14_gram1202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1201_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1202_run box27686_14_gram1202_left_eq box27686_14_gram1202_right_eq box27686_14_gram1203_checked box27686_14_gram1210_checked

private def box27686_14_gram1217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1201_right.bind (run row27686Orientation.signs 18 0x21a7a2732130321021a7a273213032a0a2735371a03132a061a5a27375a1a471a371a031))).map Grid.toRows)
private def box27686_14_gram1217_run0 : Option (Grid 12) := box27686_14_gram1217_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1217_run0_eq : (box27686_14_gram1201_right.bind (run row27686Orientation.signs 18 0x21a7a2732130321021a7a273213032a0a2735371a03132a061a5a27375a1a471a371a031)) = box27686_14_gram1217_run0 := by decide +kernel

private theorem box27686_14_gram1217_run : box27686_14_gram1201_right.bind (run row27686Orientation.signs 18 0x21a7a2732130321021a7a273213032a0a2735371a03132a061a5a27375a1a471a371a031) = box27686_14_gram1217_run0 :=
  box27686_14_gram1217_run0_eq

private def box27686_14_gram1217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1217_run0 0 0 3 7 (74934844523091) false).map Grid.toRows)
private def box27686_14_gram1217_left : Option (Grid 12) := box27686_14_gram1217_leftRows.map Grid.ofRows
private theorem box27686_14_gram1217_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1217_run0 0 0 3 7 (74934844523091) false = box27686_14_gram1217_left := by decide +kernel

private def box27686_14_gram1217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1217_run0 0 0 3 7 (74934844523091) true).map Grid.toRows)
private def box27686_14_gram1217_right : Option (Grid 12) := box27686_14_gram1217_rightRows.map Grid.ofRows
private theorem box27686_14_gram1217_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1217_run0 0 0 3 7 (74934844523091) true = box27686_14_gram1217_right := by decide +kernel

private def box27686_14_gram1218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1217_left.bind (run row27686Orientation.signs 16 0x43a721a7a273a37232a021306320a27332a0a273a073a0726072a37170313210))).map Grid.toRows)
private def box27686_14_gram1218_run0 : Option (Grid 12) := box27686_14_gram1218_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1218_run0_eq : (box27686_14_gram1217_left.bind (run row27686Orientation.signs 16 0x43a721a7a273a37232a021306320a27332a0a273a073a0726072a37170313210)) = box27686_14_gram1218_run0 := by decide +kernel

private theorem box27686_14_gram1218_run : box27686_14_gram1217_left.bind (run row27686Orientation.signs 16 0x43a721a7a273a37232a021306320a27332a0a273a073a0726072a37170313210) = box27686_14_gram1218_run0 :=
  box27686_14_gram1218_run0_eq

private def box27686_14_gram1218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1218_run0 0 0 1 7 (-32734854658264) false).map Grid.toRows)
private def box27686_14_gram1218_left : Option (Grid 12) := box27686_14_gram1218_leftRows.map Grid.ofRows
private theorem box27686_14_gram1218_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1218_run0 0 0 1 7 (-32734854658264) false = box27686_14_gram1218_left := by decide +kernel

private def box27686_14_gram1218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1218_run0 0 0 1 7 (-32734854658264) true).map Grid.toRows)
private def box27686_14_gram1218_right : Option (Grid 12) := box27686_14_gram1218_rightRows.map Grid.ofRows
private theorem box27686_14_gram1218_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1218_run0 0 0 1 7 (-32734854658264) true = box27686_14_gram1218_right := by decide +kernel

private def box27686_14_gram1219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1218_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186217621632132a0984084a721a7617587a375a382a3a2738273817321738073a372762132a021a761a587a3a2732173a073a6537653a372635280a1537153419731403132a0a2735273a0739143a372a07275a15471a3715371437170313210))).map Grid.toRows)
private def box27686_14_gram1219_run0 : Option (Grid 12) := box27686_14_gram1219_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1219_run0_eq : (box27686_14_gram1218_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186217621632132a0984084a721a7617587a375a382a3a2738273817321738073a372762132a021a761a587a3a2732173a073a6537653a372635280a1537153419731403132a0a2735273a0739143a372a07275a15471a3715371437170313210)) = box27686_14_gram1219_run0 := by decide +kernel

private def box27686_14_gram1219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1219_run0.bind (run row27686Orientation.signs 21 0x63b996b8b39898b6967186217621632132a0984084a721a7617587a375a382a3a2738273817321738073))).map Grid.toRows)
private def box27686_14_gram1219_run32 : Option (Grid 12) := box27686_14_gram1219_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1219_run32_eq : (box27686_14_gram1219_run0.bind (run row27686Orientation.signs 21 0x63b996b8b39898b6967186217621632132a0984084a721a7617587a375a382a3a2738273817321738073)) = box27686_14_gram1219_run32 := by decide +kernel

private theorem box27686_14_gram1219_run : box27686_14_gram1218_left.bind (run row27686Orientation.signs 53 0x63b996b8b39898b6967186217621632132a0984084a721a7617587a375a382a3a2738273817321738073a372762132a021a761a587a3a2732173a073a6537653a372635280a1537153419731403132a0a2735273a0739143a372a07275a15471a3715371437170313210) = box27686_14_gram1219_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x63b996b8b39898b6967186217621632132a0984084a721a7617587a375a382a3a2738273817321738073a372762132a021a761a587a3a2732173a073a6537653a372635280a1537153419731403132a0a2735273a0739143a372a07275a15471a3715371437170313210 box27686_14_gram1219_run0_eq (box27686_14_gram1219_run32_eq)

def box27686_14_gram1219 : Tree 12 := .close 53 0x63b996b8b39898b6967186217621632132a0984084a721a7617587a375a382a3a2738273817321738073a372762132a021a761a587a3a2732173a073a6537653a372635280a1537153419731403132a0a2735273a0739143a372a07275a15471a3715371437170313210
private theorem box27686_14_gram1219_checked : box27686_14_gram1219.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1218_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1219_run (by decide +kernel)

private def box27686_14_gram1220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1218_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371))).map Grid.toRows)
private def box27686_14_gram1220_run0 : Option (Grid 12) := box27686_14_gram1220_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1220_run0_eq : (box27686_14_gram1218_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371)) = box27686_14_gram1220_run0 := by decide +kernel

private theorem box27686_14_gram1220_run : box27686_14_gram1218_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371) = box27686_14_gram1220_run0 :=
  box27686_14_gram1220_run0_eq

def box27686_14_gram1220 : Tree 12 := .close 5 0x312032a721a7a273a371
private theorem box27686_14_gram1220_checked : box27686_14_gram1220.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1218_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1220_run (by decide +kernel)

def box27686_14_gram1218 : Tree 12 := .split 16 0x43a721a7a273a37232a021306320a27332a0a273a073a0726072a37170313210 1 7 (-32734854658264) box27686_14_gram1219 box27686_14_gram1220
private theorem box27686_14_gram1218_checked : box27686_14_gram1218.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1217_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1218_run box27686_14_gram1218_left_eq box27686_14_gram1218_right_eq box27686_14_gram1219_checked box27686_14_gram1220_checked

private def box27686_14_gram1221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1217_right.bind (run row27686Orientation.signs 32 0x218681a58675617587a385a375a382a371a38573a273a37286217621a32182a02130321032a721a761a587a380a3a273a372a621a3212130321021a7a273a37232a02130321032a721a7a273a073a072a371703121303210))).map Grid.toRows)
private def box27686_14_gram1221_run0 : Option (Grid 12) := box27686_14_gram1221_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1221_run0_eq : (box27686_14_gram1217_right.bind (run row27686Orientation.signs 32 0x218681a58675617587a385a375a382a371a38573a273a37286217621a32182a02130321032a721a761a587a380a3a273a372a621a3212130321021a7a273a37232a02130321032a721a7a273a073a072a371703121303210)) = box27686_14_gram1221_run0 := by decide +kernel

private def box27686_14_gram1221_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1221_run0.bind (run row27686Orientation.signs 12 0x218681a58675617587a385a375a382a371a38573a273a372))).map Grid.toRows)
private def box27686_14_gram1221_run32 : Option (Grid 12) := box27686_14_gram1221_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1221_run32_eq : (box27686_14_gram1221_run0.bind (run row27686Orientation.signs 12 0x218681a58675617587a385a375a382a371a38573a273a372)) = box27686_14_gram1221_run32 := by decide +kernel

private theorem box27686_14_gram1221_run : box27686_14_gram1217_right.bind (run row27686Orientation.signs 44 0x218681a58675617587a385a375a382a371a38573a273a37286217621a32182a02130321032a721a761a587a380a3a273a372a621a3212130321021a7a273a37232a02130321032a721a7a273a073a072a371703121303210) = box27686_14_gram1221_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x218681a58675617587a385a375a382a371a38573a273a37286217621a32182a02130321032a721a761a587a380a3a273a372a621a3212130321021a7a273a37232a02130321032a721a7a273a073a072a371703121303210 box27686_14_gram1221_run0_eq (box27686_14_gram1221_run32_eq)

def box27686_14_gram1221 : Tree 12 := .close 44 0x218681a58675617587a385a375a382a371a38573a273a37286217621a32182a02130321032a721a761a587a380a3a273a372a621a3212130321021a7a273a37232a02130321032a721a7a273a073a072a371703121303210
private theorem box27686_14_gram1221_checked : box27686_14_gram1221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1217_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1221_run (by decide +kernel)

def box27686_14_gram1217 : Tree 12 := .split 18 0x21a7a2732130321021a7a273213032a0a2735371a03132a061a5a27375a1a471a371a031 3 7 (74934844523091) box27686_14_gram1218 box27686_14_gram1221
private theorem box27686_14_gram1217_checked : box27686_14_gram1217.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1201_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1217_run box27686_14_gram1217_left_eq box27686_14_gram1217_right_eq box27686_14_gram1218_checked box27686_14_gram1221_checked

def box27686_14_gram1201 : Tree 12 := .split 2 0xa0727031 1 10 (137029133327610) box27686_14_gram1202 box27686_14_gram1217
theorem box27686_14_gram1201_checked : box27686_14_gram1201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1161_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1201_run box27686_14_gram1201_left_eq box27686_14_gram1201_right_eq box27686_14_gram1202_checked box27686_14_gram1217_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
